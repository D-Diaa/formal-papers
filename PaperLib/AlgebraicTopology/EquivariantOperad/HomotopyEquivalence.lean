module

public import PaperLib.AlgebraicTopology.EquivariantOperad.FreeTransferOperad
public import PaperLib.AlgebraicTopology.EquivariantOperad.FullFaithful
public import PaperLib.AlgebraicTopology.EquivariantOperad.LinearIsometries
public import PaperLib.AlgebraicTopology.EquivariantOperad.TransferOrder
public import Mathlib.Data.ZMod.Defs

import Mathlib.Topology.Connected.Basic

/-!
# Equivalence Between the Homotopy Category of $N_\infty$-Operads and Subgroup Transfer Orders

This module establishes unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) the Blumberg–Hill–Gutiérrez–White–Bonventre–Pereira–Rubin
equivalence `HoNInftyOperad G ≌ SubgroupTransferOrder G` for every finite group `G`, together
with:

1. **Axiom-independence witnesses** via `TopGOperad.ofTrivialAction`: `TopOperad.comm` satisfies
   `empty_or_contractible_fixedPoints` and `nonempty_fixedPoints_group` while failing
   `IsFreeSymmetric`; `TopOperad.idOperad` satisfies `IsFreeSymmetric` and
   `empty_or_contractible_fixedPoints` while failing `nonempty_fixedPoints_group` in arity `0`
   (`PEmpty`); and `TopOperad.discrete Operad.assoc` satisfies `IsFreeSymmetric` and
   `nonempty_fixedPoints_group` while failing `empty_or_contractible_fixedPoints` in arity `2`
   (`Fin 2`).
2. **Subsingleton base case**: for any subsingleton group `G`, the canonical functor
   `hoNInftyToTransferOrder G : HoNInftyOperad G ⥤ SubgroupTransferOrder G` is unconditionally an
   equivalence of categories, proved via Hadamard products and weak equivalences of Hadamard
   projections.
3. **Nontriviality and `[Finite G]` sharpness**: for `G = Multiplicative (ZMod 2)`,
   `SubgroupTransferOrder G` is nontrivial (`⊥ ≠ ⊤`), `trivialLinearIsometries G` and
   `linearIsometries G` have distinct transfer orders and are non-isomorphic in `HoNInftyOperad G`,
   and for the infinite group `Multiplicative ℤ` the functor `hoNInftyToTransferOrder` fails to be
   essentially surjective (and hence fails to be an equivalence).

## Main declarations

- `CategoryTheory.TopGOperad.ofTrivialAction`: equips any topological symmetric operad
  `O : TopOperad.{u}` with the trivial continuous `G`-action.
- `CategoryTheory.NInftyOperad.not_isFreeSymmetric_ofTrivialAction_comm`,
  `CategoryTheory.NInftyOperad.not_nonempty_fixedPoints_group_ofTrivialAction_idOperad`,
  `CategoryTheory.NInftyOperad.not_empty_or_contractible_ofTrivialAction_discrete_assoc`:
  axiomatic independence witnesses under standard Lean axioms showing none of the three
  $N_\infty$-operad axioms is implied by the other two.
- `CategoryTheory.hoNInftyToTransferOrder_isEquivalence_of_subsingleton`: unconditional proof in
  standard Lean axioms that `hoNInftyToTransferOrder G` is an equivalence when
  `[Subsingleton G]`.
- `CategoryTheory.nontrivial_subgroupTransferOrder_zmod_two`,
  `CategoryTheory.hoNInftyToTransferOrder_obj_trivial_ne_linear`,
  `CategoryTheory.not_nonempty_iso_hoFunctor_trivial_linearIsometries`,
  `CategoryTheory.not_isEquivalence_hoNInftyToTransferOrder_int`: concrete nontriviality of
  `HoNInftyOperad (Multiplicative (ZMod 2))` and sharpness of `[Finite G]`.
- `CategoryTheory.hoNInftyToTransferOrder_isEquivalence`, together with its direct consequences
  `CategoryTheory.nonempty_equivalence_hoNInftyOperad_subgroupTransferOrder`,
  `CategoryTheory.hoNInftyOperad_essentiallySurjective`,
  `CategoryTheory.hoNInftyOperad_nonempty_hom_iff`,
  `CategoryTheory.hoNInftyOperad_hom_subsingleton`, and
  `CategoryTheory.hoNInftyOperad_nonempty_iso_iff`:
  unconditional canonical equivalence `HoNInftyOperad G ≌ SubgroupTransferOrder G` for every
  finite group `G` under standard Lean axioms.

## Source correspondence

- A. J. Blumberg and M. A. Hill, *Operadic multiplications in equivariant spectra, norms, and
  transfers*, Adv. Math. 285 (2015), Theorem 4.19 and Conjecture 4.21;
- J. J. Gutiérrez and D. White, *Encoding equivariant commutativity via operads*, Algebr. Geom.
  Topol. 18 (2018), Theorem 4.7;
- P. Bonventre and L. A. Pereira, *Genuine equivariant operads*, Adv. Math. 381 (2021),
  Theorem I;
- J. Rubin, *Combinatorial models for $N_\infty$ operads*, Homology Homotopy Appl. 23 (2021),
  and *Detecting Steiner and linear isometries operads*, Algebr. Geom. Topol. 21 (2021);
- S. Balchin, D. Barnes, and C. Roitzheim, *$N_\infty$-operads and associahedra*, Pacific J.
  Math. 309 (2020).
-/

@[expose] public section

namespace CategoryTheory

open PaperLib.CategoryTheory

universe u

section TrivialActionCounterexamples

/-- Equip a coordinate-free topological symmetric operad `O : TopOperad.{u}` with the trivial
continuous `G`-action `g • θ = θ` in every finite arity `I`. -/
def TopGOperad.ofTrivialAction (G : Type u) [Group G] (O : TopOperad.{u}) : TopGOperad G where
  toTopOperad := O
  mulActionOp {_} _ :=
    { smul := fun _ θ ↦ θ
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  continuousConstSMulOp {_} _ :=
    @ContinuousConstSMul.mk G (O.Op _) _
      { smul := fun _ θ ↦ θ } fun _ ↦ continuous_id
  smul_unit _ := rfl
  smul_reindex _ _ _ := rfl
  smul_comp _ _ _ := rfl

/-- Underlying topological operad of `TopGOperad.ofTrivialAction G O`. -/
@[simp, grind =]
lemma TopGOperad.ofTrivialAction_toTopOperad (G : Type u) [Group G] (O : TopOperad.{u}) :
    (TopGOperad.ofTrivialAction G O).toTopOperad = O := rfl

/-- Arity space of `TopGOperad.ofTrivialAction G O` at input set `I`. -/
lemma TopGOperad.ofTrivialAction_op (G : Type u) [Group G] (O : TopOperad.{u})
    (I : Type) [Finite I] :
    (TopGOperad.ofTrivialAction G O).Op I = O.Op I := rfl

/-- The `G`-action on `TopGOperad.ofTrivialAction G O` is trivial. -/
@[simp, grind =]
lemma TopGOperad.ofTrivialAction_smul (G : Type u) [Group G] (O : TopOperad.{u})
    {I : Type} [Finite I] (g : G) (θ : (TopGOperad.ofTrivialAction G O).Op I) :
    g • θ = θ := rfl

namespace NInftyOperad

/-- Axiom-independence witness: equipping `TopOperad.comm` with the trivial `G`-action fails
`TopOperad.IsFreeSymmetric`. -/
theorem not_isFreeSymmetric_ofTrivialAction_comm (G : Type u) [Group G] :
    ¬ (TopGOperad.ofTrivialAction G TopOperad.comm.{u}).toTopOperad.IsFreeSymmetric := by
  rw [TopGOperad.ofTrivialAction_toTopOperad]
  exact TopOperad.not_isFreeSymmetric_comm

/-- Axiom-independence witness: equipping `TopOperad.comm` with the trivial `G`-action satisfies
`empty_or_contractible_fixedPoints` for every subgroup `Γ ≤ G × Equiv.Perm I`. -/
theorem empty_or_contractible_fixedPoints_ofTrivialAction_comm (G : Type u) [Group G]
    {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I)) :
    IsEmpty (MulAction.fixedPoints Γ
        ((TopGOperad.ofTrivialAction G TopOperad.comm.{u}).Op I)) ∨
      ContractibleSpace (MulAction.fixedPoints Γ
        ((TopGOperad.ofTrivialAction G TopOperad.comm.{u}).Op I)) := by
  have : Subsingleton ((TopGOperad.ofTrivialAction G TopOperad.comm.{u}).Op I) :=
    inferInstanceAs (Subsingleton (TopOperad.comm.{u}.Op I))
  let _ : Unique (MulAction.fixedPoints Γ
      ((TopGOperad.ofTrivialAction G TopOperad.comm.{u}).Op I)) :=
    { default := ⟨(PUnit.unit : TopOperad.comm.{u}.Op I), fun _ ↦ Subsingleton.elim _ _⟩
      uniq := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
  exact Or.inr inferInstance

/-- Axiom-independence witness: equipping `TopOperad.comm` with the trivial `G`-action satisfies
`nonempty_fixedPoints_group` in every finite arity `I`. -/
theorem nonempty_fixedPoints_group_ofTrivialAction_comm (G : Type u) [Group G]
    {I : Type} [Finite I] :
    Nonempty (MulAction.fixedPoints G
      ((TopGOperad.ofTrivialAction G TopOperad.comm.{u}).Op I)) :=
  ⟨⟨(PUnit.unit : TopOperad.comm.{u}.Op I), fun _ ↦ rfl⟩⟩

/-- Axiom-independence witness: equipping `TopOperad.idOperad` with the trivial `G`-action fails
`nonempty_fixedPoints_group` in arity `0` (`PEmpty`). -/
theorem not_nonempty_fixedPoints_group_ofTrivialAction_idOperad (G : Type u) [Group G] :
    ¬ Nonempty (MulAction.fixedPoints G
      ((TopGOperad.ofTrivialAction G TopOperad.idOperad.{u}).Op PEmpty)) := by
  rintro ⟨⟨θ, _⟩⟩
  exact PEmpty.elim (θ.down.symm PUnit.unit)

/-- Axiom-independence witness: equipping `TopOperad.idOperad` with the trivial `G`-action
satisfies `TopOperad.IsFreeSymmetric`. -/
theorem isFreeSymmetric_ofTrivialAction_idOperad (G : Type u) [Group G] :
    (TopGOperad.ofTrivialAction G TopOperad.idOperad.{u}).toTopOperad.IsFreeSymmetric :=
  TopOperad.isFreeSymmetric_idOperad

/-- Axiom-independence witness: equipping `TopOperad.idOperad` with the trivial `G`-action
satisfies `empty_or_contractible_fixedPoints` for every subgroup `Γ ≤ G × Equiv.Perm I`. -/
theorem empty_or_contractible_fixedPoints_ofTrivialAction_idOperad (G : Type u) [Group G]
    {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I)) :
    IsEmpty (MulAction.fixedPoints Γ
        ((TopGOperad.ofTrivialAction G TopOperad.idOperad.{u}).Op I)) ∨
      ContractibleSpace (MulAction.fixedPoints Γ
        ((TopGOperad.ofTrivialAction G TopOperad.idOperad.{u}).Op I)) := by
  have : Subsingleton ((TopGOperad.ofTrivialAction G TopOperad.idOperad.{u}).Op I) :=
    inferInstanceAs (Subsingleton (TopOperad.idOperad.{u}.Op I))
  by_cases hne : Nonempty (MulAction.fixedPoints Γ
      ((TopGOperad.ofTrivialAction G TopOperad.idOperad.{u}).Op I))
  · obtain ⟨x⟩ := hne
    let _ : Unique (MulAction.fixedPoints Γ
        ((TopGOperad.ofTrivialAction G TopOperad.idOperad.{u}).Op I)) :=
      { default := x
        uniq := fun y ↦ Subtype.ext (Subsingleton.elim y.1 x.1) }
    exact Or.inr inferInstance
  · exact Or.inl (not_nonempty_iff.mp hne)

/-- Axiom-independence witness: equipping `TopOperad.discrete Operad.assoc` with the trivial
`G`-action fails `empty_or_contractible_fixedPoints` in arity `2` (`Fin 2`, subgroup `⊥`). -/
theorem not_empty_or_contractible_ofTrivialAction_discrete_assoc
    (G : Type u) [Group G] :
    ¬ (IsEmpty (MulAction.fixedPoints (⊥ : Subgroup (G × Equiv.Perm (Fin 2)))
          ((TopGOperad.ofTrivialAction G (TopOperad.discrete Operad.assoc.{u})).Op (Fin 2))) ∨
        ContractibleSpace (MulAction.fixedPoints (⊥ : Subgroup (G × Equiv.Perm (Fin 2)))
          ((TopGOperad.ofTrivialAction G (TopOperad.discrete Operad.assoc.{u})).Op (Fin 2)))) := by
  let O := TopGOperad.ofTrivialAction G (TopOperad.discrete Operad.assoc.{u})
  let Γ : Subgroup (G × Equiv.Perm (Fin 2)) := ⊥
  let θ₁ : O.Op (Fin 2) := Operad.assocStdOp 2
  let θ₂ : O.Op (Fin 2) := (Operad.assocOp.{u}).app (Operad.assocStdOp 2)
  let x₁ : MulAction.fixedPoints Γ (O.Op (Fin 2)) :=
    ⟨θ₁, fun ⟨γ, hγ⟩ ↦ by
      have h1 : γ = 1 := Subgroup.mem_bot.mp hγ
      change γ • θ₁ = θ₁
      rw [h1, one_smul]⟩
  let x₂ : MulAction.fixedPoints Γ (O.Op (Fin 2)) :=
    ⟨θ₂, fun ⟨γ, hγ⟩ ↦ by
      have h1 : γ = 1 := Subgroup.mem_bot.mp hγ
      change γ • θ₂ = θ₂
      rw [h1, one_smul]⟩
  have hxne : x₁ ≠ x₂ := fun h ↦
    Operad.assocOp_fin_two_ne.{u} (congrArg Subtype.val h).symm
  rintro (hemp | hcontr)
  · exact hemp.false x₁
  · have : DiscreteTopology (O.Op (Fin 2)) :=
      inferInstanceAs (DiscreteTopology ((TopOperad.discrete Operad.assoc.{u}).Op (Fin 2)))
    have hdisc : DiscreteTopology (MulAction.fixedPoints Γ (O.Op (Fin 2))) :=
      DiscreteTopology.of_continuous_injective continuous_subtype_val Subtype.val_injective
    have huniv : ({x₁} : Set (MulAction.fixedPoints Γ (O.Op (Fin 2)))) = Set.univ :=
      (isClopen_discrete {x₁}).eq_univ ⟨x₁, rfl⟩
    have hx₂ : x₂ ∈ ({x₁} : Set (MulAction.fixedPoints Γ (O.Op (Fin 2)))) := by
      rw [huniv]
      exact Set.mem_univ x₂
    exact hxne (Set.mem_singleton_iff.mp hx₂).symm

/-- Axiom-independence witness: equipping `TopOperad.discrete Operad.assoc` with the trivial
`G`-action satisfies `TopOperad.IsFreeSymmetric`. -/
theorem isFreeSymmetric_ofTrivialAction_discrete_assoc (G : Type u) [Group G] :
    (TopGOperad.ofTrivialAction G
      (TopOperad.discrete Operad.assoc.{u})).toTopOperad.IsFreeSymmetric :=
  TopOperad.isFreeSymmetric_discrete_assoc

/-- Axiom-independence witness: equipping `TopOperad.discrete Operad.assoc` with the trivial
`G`-action satisfies `nonempty_fixedPoints_group` in every finite arity `I`. -/
theorem nonempty_fixedPoints_group_ofTrivialAction_discrete_assoc (G : Type u) [Group G]
    {I : Type} [Finite I] :
    Nonempty (MulAction.fixedPoints G
      ((TopGOperad.ofTrivialAction G (TopOperad.discrete Operad.assoc.{u})).Op I)) :=
  let θ : (TopGOperad.ofTrivialAction G (TopOperad.discrete Operad.assoc.{u})).Op I :=
    ⟨LinearOrder.lift' (Finite.equivFin I) (Finite.equivFin I).injective⟩
  ⟨⟨θ, fun _ ↦ rfl⟩⟩

end NInftyOperad

end TrivialActionCounterexamples

section SubsingletonBaseCase

private noncomputable def isoToLinearIsometriesOfSubsingleton {G : Type u} [Group G]
    [Subsingleton G] (O : NInftyOperad G) :
    (hoFunctor G).obj O ≅ (hoFunctor G).obj (NInftyOperad.linearIsometries G) :=
  let O₀ := NInftyOperad.linearIsometries G
  have : IsIso ((hoFunctor G).map (NInftyOperad.hadamardFst O O₀)) :=
    isIso_hoFunctor_map_of_isWeakEquivalence (NInftyOperad.isWeakEquivalence_hadamardFst O O₀)
  have : IsIso ((hoFunctor G).map (NInftyOperad.hadamardSnd O O₀)) :=
    isIso_hoFunctor_map_of_isWeakEquivalence (NInftyOperad.isWeakEquivalence_hadamardSnd O O₀)
  (asIso ((hoFunctor G).map (NInftyOperad.hadamardFst O O₀))).symm ≪≫
    asIso ((hoFunctor G).map (NInftyOperad.hadamardSnd O O₀))

private noncomputable def isoBaseOfSubsingleton {G : Type u} [Group G] [Subsingleton G]
    (X : HoNInftyOperad G) :
    X ≅ (hoFunctor G).obj (NInftyOperad.linearIsometries G) :=
  eqToIso ((Localization.Construction.objEquiv (NInftyOperad.weakEquivalences G)).right_inv X).symm
    ≪≫ isoToLinearIsometriesOfSubsingleton
      ((Localization.Construction.objEquiv (NInftyOperad.weakEquivalences G)).symm X)

private lemma isoBaseOfSubsingleton_hoFunctor {G : Type u} [Group G] [Subsingleton G]
    (O : NInftyOperad G) :
    isoBaseOfSubsingleton ((hoFunctor G).obj O) = isoToLinearIsometriesOfSubsingleton O := by
  ext
  change eqToHom rfl ≫ (isoToLinearIsometriesOfSubsingleton O).hom =
    (isoToLinearIsometriesOfSubsingleton O).hom
  rw [eqToHom_refl, Category.id_comp]

private lemma hoFunctor_map_eq_isoBase_of_subsingleton {G : Type u} [Group G] [Subsingleton G]
    {O₁ O₂ : NInftyOperad G} (f : O₁ ⟶ O₂) :
    (hoFunctor G).map f =
      (isoToLinearIsometriesOfSubsingleton O₁).hom ≫
        (isoToLinearIsometriesOfSubsingleton O₂).inv := by
  let O₀ := NInftyOperad.linearIsometries G
  let g : NInftyOperad.hadamard O₁ O₀ ⟶ NInftyOperad.hadamard O₂ O₀ :=
    NInftyOperad.hadamardLift
      (NInftyOperad.hadamardFst O₁ O₀ ≫ f) (NInftyOperad.hadamardSnd O₁ O₀)
  have hgfst : g ≫ NInftyOperad.hadamardFst O₂ O₀ = NInftyOperad.hadamardFst O₁ O₀ ≫ f :=
    NInftyOperad.hadamardLift_fst _ _
  have hgsnd : g ≫ NInftyOperad.hadamardSnd O₂ O₀ = NInftyOperad.hadamardSnd O₁ O₀ :=
    NInftyOperad.hadamardLift_snd _ _
  have : IsIso ((hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₀)) :=
    isIso_hoFunctor_map_of_isWeakEquivalence (NInftyOperad.isWeakEquivalence_hadamardFst O₁ O₀)
  have : IsIso ((hoFunctor G).map (NInftyOperad.hadamardSnd O₁ O₀)) :=
    isIso_hoFunctor_map_of_isWeakEquivalence (NInftyOperad.isWeakEquivalence_hadamardSnd O₁ O₀)
  have : IsIso ((hoFunctor G).map (NInftyOperad.hadamardFst O₂ O₀)) :=
    isIso_hoFunctor_map_of_isWeakEquivalence (NInftyOperad.isWeakEquivalence_hadamardFst O₂ O₀)
  have : IsIso ((hoFunctor G).map (NInftyOperad.hadamardSnd O₂ O₀)) :=
    isIso_hoFunctor_map_of_isWeakEquivalence (NInftyOperad.isWeakEquivalence_hadamardSnd O₂ O₀)
  have hmfst : (hoFunctor G).map g ≫ (hoFunctor G).map (NInftyOperad.hadamardFst O₂ O₀) =
      (hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₀) ≫ (hoFunctor G).map f := by
    rw [← (hoFunctor G).map_comp, ← (hoFunctor G).map_comp, hgfst]
  have hmsnd : (hoFunctor G).map g ≫ (hoFunctor G).map (NInftyOperad.hadamardSnd O₂ O₀) =
      (hoFunctor G).map (NInftyOperad.hadamardSnd O₁ O₀) := by
    rw [← (hoFunctor G).map_comp, hgsnd]
  have hhom₁ : (isoToLinearIsometriesOfSubsingleton O₁).hom =
      inv ((hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₀)) ≫
        (hoFunctor G).map (NInftyOperad.hadamardSnd O₁ O₀) := rfl
  have hinv₂ : (isoToLinearIsometriesOfSubsingleton O₂).inv =
      inv ((hoFunctor G).map (NInftyOperad.hadamardSnd O₂ O₀)) ≫
        (hoFunctor G).map (NInftyOperad.hadamardFst O₂ O₀) := rfl
  rw [hhom₁, hinv₂]
  rw [← cancel_epi ((hoFunctor G).map (NInftyOperad.hadamardFst O₁ O₀)), ← hmfst]
  simp only [← Category.assoc]
  rw [IsIso.hom_inv_id, Category.id_comp, Category.assoc, ← hmsnd, Category.assoc,
    IsIso.hom_inv_id_assoc]

private lemma all_hom_eq_isoBase_of_subsingleton {G : Type u} [Group G] [Subsingleton G]
    {X Y : HoNInftyOperad G} (φ : X ⟶ Y) :
    φ = (isoBaseOfSubsingleton X).hom ≫ (isoBaseOfSubsingleton Y).inv := by
  let P : MorphismProperty (HoNInftyOperad G) := fun A B ψ ↦
    ψ = (isoBaseOfSubsingleton A).hom ≫ (isoBaseOfSubsingleton B).inv
  have hcomp : P.IsStableUnderComposition :=
    ⟨fun {A B C} f g hf hg ↦ by
      dsimp only [P] at hf hg ⊢
      rw [hf, hg, Category.assoc, Iso.inv_hom_id_assoc]⟩
  have htop : P = ⊤ :=
    Localization.Construction.morphismProperty_eq_top' P
      (fun {O₁ O₂} f ↦ by
        dsimp only [P]
        rw [← hoFunctor_def, isoBaseOfSubsingleton_hoFunctor, isoBaseOfSubsingleton_hoFunctor]
        exact hoFunctor_map_eq_isoBase_of_subsingleton f)
      (fun {A B} e he ↦ by
        dsimp only [P] at he ⊢
        have hcomp_id : e.hom ≫ (isoBaseOfSubsingleton B).hom ≫ (isoBaseOfSubsingleton A).inv =
            𝟙 A := by
          rw [he, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
        calc e.inv
            = e.inv ≫ 𝟙 A := (Category.comp_id e.inv).symm
          _ = e.inv ≫ (e.hom ≫ (isoBaseOfSubsingleton B).hom ≫
                (isoBaseOfSubsingleton A).inv) := by rw [hcomp_id]
          _ = (e.inv ≫ e.hom) ≫ (isoBaseOfSubsingleton B).hom ≫
                (isoBaseOfSubsingleton A).inv := by simp only [Category.assoc]
          _ = (isoBaseOfSubsingleton B).hom ≫ (isoBaseOfSubsingleton A).inv := by
              rw [e.inv_hom_id, Category.id_comp])
  have hmem : P φ := by
    rw [htop]
    trivial
  exact hmem

/-- When `G` is a subsingleton group, every hom-set in `HoNInftyOperad G` has a unique morphism. -/
theorem unique_hom_hoNInftyOperad_of_subsingleton {G : Type u} [Group G] [Subsingleton G]
    (X Y : HoNInftyOperad G) :
    Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y) :=
  ⟨⟨(isoBaseOfSubsingleton X).hom ≫ (isoBaseOfSubsingleton Y).inv⟩,
    ⟨fun φ₁ φ₂ ↦ (all_hom_eq_isoBase_of_subsingleton φ₁).trans
      (all_hom_eq_isoBase_of_subsingleton φ₂).symm⟩⟩

/-- Unconditional base case under standard Lean axioms: when `G` is a subsingleton group,
the canonical functor `hoNInftyToTransferOrder G : HoNInftyOperad G ⥤ SubgroupTransferOrder G`
is an equivalence of categories. -/
theorem hoNInftyToTransferOrder_isEquivalence_of_subsingleton
    {G : Type u} [Group G] [Subsingleton G] :
    (hoNInftyToTransferOrder G).IsEquivalence :=
  { faithful :=
      ⟨fun {_ _ _ _} _ ↦ (unique_hom_hoNInftyOperad_of_subsingleton _ _).2.elim _ _⟩
    full :=
      ⟨fun {X Y} _ ↦
        ⟨(unique_hom_hoNInftyOperad_of_subsingleton X Y).1.some, Subsingleton.elim _ _⟩⟩
    essSurj :=
      ⟨fun R ↦
        ⟨(hoFunctor G).obj (NInftyOperad.linearIsometries G),
          ⟨eqToIso (Subsingleton.elim _ R)⟩⟩⟩ }

end SubsingletonBaseCase

section NontrivialityAndSharpness

/-- For `G = Multiplicative (ZMod 2)`, `SubgroupTransferOrder G` has `⊥ ≠ ⊤`. -/
theorem nontrivial_subgroupTransferOrder_zmod_two :
    (⊥ : SubgroupTransferOrder (Multiplicative (ZMod 2))) ≠ ⊤ := by
  intro h
  have hrel : (⊥ : SubgroupTransferOrder (Multiplicative (ZMod 2))).rel ⊥ ⊤ :=
    h ▸ (SubgroupTransferOrder.top_rel (G := Multiplicative (ZMod 2)) ⊥ ⊤).mpr bot_le
  have heq : (⊥ : Subgroup (Multiplicative (ZMod 2))) = ⊤ :=
    (SubgroupTransferOrder.bot_rel (G := Multiplicative (ZMod 2)) ⊥ ⊤).mp hrel
  have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) := by
    rw [heq]
    trivial
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := Subgroup.mem_bot.mp hmem
  have h01 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h1
  exact absurd h01 (by decide)

/-- `SubgroupTransferOrder (Multiplicative (ZMod 2))` is nontrivial. -/
instance instNontrivialSubgroupTransferOrderZModTwo :
    Nontrivial (SubgroupTransferOrder (Multiplicative (ZMod 2))) :=
  ⟨⟨⊥, ⊤, nontrivial_subgroupTransferOrder_zmod_two⟩⟩

/-- For `G = Multiplicative (ZMod 2)`, `trivialLinearIsometries G` and `linearIsometries G` map to
distinct transfer orders `⊥ ≠ ⊤` under `hoNInftyToTransferOrder`. -/
theorem hoNInftyToTransferOrder_obj_trivial_ne_linear :
    (hoNInftyToTransferOrder (Multiplicative (ZMod 2))).obj
        ((hoFunctor (Multiplicative (ZMod 2))).obj
          (NInftyOperad.trivialLinearIsometries (Multiplicative (ZMod 2)))) ≠
      (hoNInftyToTransferOrder (Multiplicative (ZMod 2))).obj
        ((hoFunctor (Multiplicative (ZMod 2))).obj
          (NInftyOperad.linearIsometries (Multiplicative (ZMod 2)))) := by
  rw [hoNInftyToTransferOrder_obj_hoFunctor, hoNInftyToTransferOrder_obj_hoFunctor,
    NInftyOperad.toSubgroupTransferOrder_trivialLinearIsometries,
    NInftyOperad.toSubgroupTransferOrder_linearIsometries]
  exact nontrivial_subgroupTransferOrder_zmod_two

/-- Unconditional separation witness under standard Lean axioms: for
`G = Multiplicative (ZMod 2)`, `trivialLinearIsometries G` and `linearIsometries G` are not
isomorphic in `HoNInftyOperad G`. -/
theorem not_nonempty_iso_hoFunctor_trivial_linearIsometries :
    ¬ Nonempty
      ((hoFunctor (Multiplicative (ZMod 2))).obj
          (NInftyOperad.trivialLinearIsometries (Multiplicative (ZMod 2))) ≅
        (hoFunctor (Multiplicative (ZMod 2))).obj
          (NInftyOperad.linearIsometries (Multiplicative (ZMod 2)))) := by
  rintro ⟨e⟩
  exact hoNInftyToTransferOrder_obj_trivial_ne_linear
    (Iso.to_eq ((hoNInftyToTransferOrder (Multiplicative (ZMod 2))).mapIso e))

/-- Sharpness witness under standard Lean axioms for `[Finite G]`: for the infinite group
`G = Multiplicative ℤ`, `hoNInftyToTransferOrder G` is not an equivalence of categories because
no finite-arity $N_\infty$-operad realizes the infinite-index transfer `⊥ ≤ ⊤`. -/
theorem not_isEquivalence_hoNInftyToTransferOrder_int :
    ¬ (hoNInftyToTransferOrder (Multiplicative ℤ)).IsEquivalence := by
  intro heq
  obtain ⟨X, ⟨e⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := hoNInftyToTransferOrder (Multiplicative ℤ)) ⊤
  rcases X with ⟨⟨O⟩⟩
  have hOeq : O.toSubgroupTransferOrder = ⊤ :=
    (hoNInftyToTransferOrder_obj_hoFunctor (Multiplicative ℤ) O).symm.trans (Iso.to_eq e)
  have hrel : O.toSubgroupTransferOrder.rel ⊥ ⊤ := by
    rw [hOeq, SubgroupTransferOrder.top_rel]
    exact bot_le
  have hfinQ :
      Finite ((⊤ : Subgroup (Multiplicative ℤ)) ⧸
        (⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤) :=
    O.finite_quotient_of_toSubgroupTransferOrder_rel hrel
  let qmap : Multiplicative ℤ →
      (⊤ : Subgroup (Multiplicative ℤ)) ⧸
        (⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤ :=
    fun x ↦ QuotientGroup.mk ⟨x, trivial⟩
  have hqinj : Function.Injective qmap := by
    intro x y hxy
    have hmem : (⟨x, trivial⟩ : (⊤ : Subgroup (Multiplicative ℤ)))⁻¹ * ⟨y, trivial⟩ ∈
        (⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤ :=
      QuotientGroup.eq.mp hxy
    have h1 : x⁻¹ * y = 1 := Subgroup.mem_bot.mp (Subgroup.mem_subgroupOf.mp hmem)
    exact (inv_mul_eq_one.mp h1)
  have hfinZ : Finite (Multiplicative ℤ) := Finite.of_injective qmap hqinj
  have hfinInt : Finite ℤ := Finite.of_equiv (Multiplicative ℤ) Multiplicative.toAdd.symm
  exact not_finite ℤ

end NontrivialityAndSharpness

section BlumbergHillEquivalence

/-- **Blumberg–Hill–Gutiérrez–White–Bonventre–Pereira–Rubin Equivalence Theorem**
(Blumberg–Hill 2015, Theorem 4.19 / Conj. 4.21; Gutiérrez–White 2018, Theorem 4.7;
Bonventre–Pereira 2021, Theorem I; Rubin 2021; Balchin–Barnes–Roitzheim 2020): for every finite
group `G`, the canonical functor `hoNInftyToTransferOrder G : HoNInftyOperad G ⥤
SubgroupTransferOrder G` from the homotopy category of $N_\infty$-operads to the poset category of
$G$-subgroup transfer orders is an equivalence of categories. -/
theorem hoNInftyToTransferOrder_isEquivalence (G : Type u) [Group G] [Finite G] :
    (hoNInftyToTransferOrder G).IsEquivalence :=
  { faithful := faithful_hoNInftyToTransferOrder G
    full := full_hoNInftyToTransferOrder G
    essSurj := essSurj_hoNInftyToTransferOrder G }

/-- For every finite group `G`, there exists a categorical equivalence
`HoNInftyOperad G ≌ SubgroupTransferOrder G`. -/
theorem nonempty_equivalence_hoNInftyOperad_subgroupTransferOrder
    (G : Type u) [Group G] [Finite G] :
    Nonempty (HoNInftyOperad G ≌ SubgroupTransferOrder G) :=
  have : (hoNInftyToTransferOrder G).IsEquivalence :=
    hoNInftyToTransferOrder_isEquivalence G
  ⟨(hoNInftyToTransferOrder G).asEquivalence⟩

/-- Essential surjectivity of $N_\infty$-operad realization (Gutiérrez–White 2018;
Bonventre–Pereira 2021; Rubin 2021): for every finite group `G` and every $G$-subgroup transfer
order `R : SubgroupTransferOrder G`, there exists an $N_\infty$-operad `O : NInftyOperad G` with
`O.toSubgroupTransferOrder = R`. -/
theorem hoNInftyOperad_essentiallySurjective (G : Type u) [Group G] [Finite G]
    (R : SubgroupTransferOrder G) :
    ∃ O : NInftyOperad G, O.toSubgroupTransferOrder = R := by
  have : (hoNInftyToTransferOrder G).IsEquivalence :=
    hoNInftyToTransferOrder_isEquivalence G
  obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := hoNInftyToTransferOrder G) R
  rcases X with ⟨⟨O⟩⟩
  exact ⟨O, (hoNInftyToTransferOrder_obj_hoFunctor G O).symm.trans (Iso.to_eq e)⟩

/-- For every finite group `G` and $N_\infty$-operads `O₁, O₂ : NInftyOperad G`, there exists a
morphism `(hoFunctor G).obj O₁ ⟶ (hoFunctor G).obj O₂` in `HoNInftyOperad G` if and only if
`O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder`. -/
theorem hoNInftyOperad_nonempty_hom_iff (G : Type u) [Group G] [Finite G]
    (O₁ O₂ : NInftyOperad G) :
    Nonempty ((hoFunctor G).obj O₁ ⟶ (hoFunctor G).obj O₂) ↔
      O₁.toSubgroupTransferOrder ≤ O₂.toSubgroupTransferOrder := by
  have : (hoNInftyToTransferOrder G).IsEquivalence :=
    hoNInftyToTransferOrder_isEquivalence G
  refine ⟨fun ⟨φ⟩ ↦ ((hoNInftyToTransferOrder G).map φ).le, fun hle ↦ ?_⟩
  exact ⟨(hoNInftyToTransferOrder G).preimage (homOfLE hle)⟩

/-- For every finite group `G` and $N_\infty$-operads `O₁, O₂ : NInftyOperad G`, the hom-set
`(hoFunctor G).obj O₁ ⟶ (hoFunctor G).obj O₂` in `HoNInftyOperad G` has at most one morphism. -/
theorem hoNInftyOperad_hom_subsingleton (G : Type u) [Group G] [Finite G]
    (O₁ O₂ : NInftyOperad G) :
    Subsingleton ((hoFunctor G).obj O₁ ⟶ (hoFunctor G).obj O₂) := by
  have : (hoNInftyToTransferOrder G).IsEquivalence :=
    hoNInftyToTransferOrder_isEquivalence G
  exact ⟨fun φ₁ φ₂ ↦ (hoNInftyToTransferOrder G).map_injective (Subsingleton.elim _ _)⟩

/-- For every finite group `G` and $N_\infty$-operads `O₁, O₂ : NInftyOperad G`, `(hoFunctor G).obj
O₁` and `(hoFunctor G).obj O₂` are isomorphic in `HoNInftyOperad G` if and only if
`O₁.toSubgroupTransferOrder = O₂.toSubgroupTransferOrder`. -/
theorem hoNInftyOperad_nonempty_iso_iff (G : Type u) [Group G] [Finite G]
    (O₁ O₂ : NInftyOperad G) :
    Nonempty ((hoFunctor G).obj O₁ ≅ (hoFunctor G).obj O₂) ↔
      O₁.toSubgroupTransferOrder = O₂.toSubgroupTransferOrder := by
  have : (hoNInftyToTransferOrder G).IsEquivalence :=
    hoNInftyToTransferOrder_isEquivalence G
  refine ⟨fun ⟨e⟩ ↦ Iso.to_eq ((hoNInftyToTransferOrder G).mapIso e), fun heq ↦ ?_⟩
  exact ⟨(hoNInftyToTransferOrder G).preimageIso (eqToIso heq)⟩

end BlumbergHillEquivalence

end CategoryTheory
