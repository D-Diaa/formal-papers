module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.CohomologicalInvariant.Basic
public import PaperLib.AlgebraicGeometry.Scheme.ReductiveGroupTorsor.HopfGaloisTorsor.Basic
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKMod.Operations
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Reductive Pushforward Comparison, Order-2 Rigidity, and Canonical Milnor $K$-Theory Witnesses

Builds on `CohomologicalInvariant.Basic` to establish:

1. **Contravariant pullback and Baek's reductive pushforward comparison diagram**: pullback
   homomorphisms `pullbackInvHom`, `pullbackNormHom`, `pullbackIndHom`, and
   `pullbackSdecQuotDecHom` along a torsor functor morphism $\varphi : T_H \to T_G$, preservation
   and reflection of $\mathrm{Dec}$ and $\mathrm{Sdec}$ under surjectivity of $\varphi$ and
   degree-2 normalized pullback, commutativity of the comparison square, and exactness of the
   comparison row (`ker_comp_pullbackIndHom_eq_range`).
2. **Under standard Lean axioms, exact-sequence equivalences and order-2
   ($\mathbb{Z}/2\mathbb{Z}$) rigidity**:
   short-exact-sequence bijectivity and injectivity criteria, finite cardinality collapse, and
   isomorphism rigidity `addEquivZModTwoOfInjectiveOfNontrivial` for nontrivial subgroups of
   $\mathbb{Z}/2\mathbb{Z}$.
3. **Canonical instantiations and genuinely non-zero witnesses**: the Hopf–Galois torsor functor
   `hopfTorsorFunctor`, the mod-$m$ Milnor $K$-theory cohomology functor
   `milnorKModCohomologyFunctor` with graded cup-product pairing `milnorKModCup`, non-zero cup
   products over $\mathbb{R}$ and $\mathbb{Q}$, and genuinely non-zero normalized witnesses
   separating $\mathrm{Sdec}$, $\mathrm{Dec}$, and general normalized invariants (using genuinely
   non-zero cup-product pairings throughout).

## Main declarations

- **Pullback along torsor morphisms and reductive comparison diagram**:
  `AlgebraicGeometry.pullbackInvHom`, `AlgebraicGeometry.pullbackNormHom`,
  `AlgebraicGeometry.pullbackInvHom_injective_of_surjective`,
  `AlgebraicGeometry.pullbackNormHom_injective_of_surjective`,
  `AlgebraicGeometry.pullbackNormHom_mem_decInvariants`,
  `AlgebraicGeometry.pullbackNormHom_mem_sdecInvariants`,
  `AlgebraicGeometry.map_decInvariants_eq`,
  `AlgebraicGeometry.mem_decInvariants_iff_pullback_mem`,
  `AlgebraicGeometry.mem_sdecInvariants_iff_pullback_mem`,
  `AlgebraicGeometry.pullbackIndHom`, `AlgebraicGeometry.pullbackIndHom_injective`,
  `AlgebraicGeometry.pullbackSdecQuotDecHom`,
  `AlgebraicGeometry.pullbackSdecQuotDecHom_injective`,
  `AlgebraicGeometry.pullbackIndHom_comp_sdecQuotDecToIndHom`,
  `AlgebraicGeometry.ker_comp_pullbackIndHom_eq_range`.
- **Under standard Lean axioms, exact-sequence equivalences and order-2 rigidity**:
  `AlgebraicGeometry.subsingleton_iff_bijective_of_exact`,
  `AlgebraicGeometry.addEquivOfExactSubsingleton`,
  `AlgebraicGeometry.injective_iff_subsingleton_of_exact`,
  `AlgebraicGeometry.subsingleton_of_exact_of_natCard_eq`,
  `AlgebraicGeometry.addEquivZModTwoOfInjectiveOfNontrivial`.
- **Canonical instantiations and non-zero witnesses**:
  `AlgebraicGeometry.hopfTorsorFunctor`,
  `AlgebraicGeometry.hopfTorsorFunctor_normalized_eval_eq_zero_of_isSepClosed`,
  `AlgebraicGeometry.milnorKModCohomologyFunctor`,
  `AlgebraicGeometry.milnorKModCup`, `AlgebraicGeometry.milnorKModCup_real_one_one_two_ne_zero`,
  `AlgebraicGeometry.milnorKModCup_rat_one_one_two_ne_zero`,
  `AlgebraicGeometry.exists_nonzero_normalized_sdec_invariant`,
  `AlgebraicGeometry.exists_nonzero_normalized_sdec_not_dec_invariant`,
  `AlgebraicGeometry.exists_nonzero_normalized_not_sdec_invariant`.
-/

@[expose] public section

universe u v w

namespace AlgebraicGeometry

/-! ### 1. Pullback Along Torsor Morphisms and Reductive Pushforward Comparison -/

section PullbackComparison

variable {F : Type u} [Field F] {T_H T_G T₁ T₂ T₃ : PointedFieldFunctor.{u, v} F}
  {H H₂ H₁ H₃ : CohomologyFunctor.{u, w} F}

/-- Contravariant pullback of cohomological invariants along `φ : TorsorFunctorMorphism T₁ T₂`. -/
def pullbackInvHom (φ : TorsorFunctorMorphism T₁ T₂) :
    CohomologicalInvariant T₂ H →+ CohomologicalInvariant T₁ H where
  toFun α :=
    { eval := fun K _ _ z ↦ α.eval K (φ.app K z)
      map_eval := fun σ z ↦ by rw [φ.naturality, α.map_eval] }
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of the evaluation map of `pullbackInvHom`. -/
theorem pullbackInvHom_def (φ : TorsorFunctorMorphism T₁ T₂) (α : CohomologicalInvariant T₂ H) :
    (pullbackInvHom φ α).eval = fun K [Field K] [Algebra F K] z ↦ α.eval K (φ.app K z) := rfl

/-- Evaluation of a pulled-back cohomological invariant at `z : T₁.obj K`. -/
@[simp, grind =]
theorem pullbackInvHom_eval (φ : TorsorFunctorMorphism T₁ T₂) (α : CohomologicalInvariant T₂ H)
    (K : Type u) [Field K] [Algebra F K] (z : T₁.obj K) :
    (pullbackInvHom φ α).eval K z = α.eval K (φ.app K z) := rfl

/-- Pullback along the identity torsor functor morphism is the identity homomorphism. -/
@[simp]
theorem pullbackInvHom_id (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F) :
    pullbackInvHom (H := H) (TorsorFunctorMorphism.id T) =
      AddMonoidHom.id (CohomologicalInvariant T H) := rfl

/-- Functoriality of `pullbackInvHom` under composition of torsor functor morphisms. -/
theorem pullbackInvHom_comp (ψ : TorsorFunctorMorphism T₂ T₃) (φ : TorsorFunctorMorphism T₁ T₂) :
    pullbackInvHom (H := H) (ψ.comp φ) = (pullbackInvHom φ).comp (pullbackInvHom ψ) := rfl

/-- Contravariant pullback on normalized cohomological invariants. -/
def pullbackNormHom (φ : TorsorFunctorMorphism T₁ T₂) :
    normalizedInvariants T₂ H →+ normalizedInvariants T₁ H where
  toFun α := ⟨pullbackInvHom φ α.1, by simp [isNormalizedInvariant_iff]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Definitional unfolding of the underlying invariant of `pullbackNormHom`. -/
theorem pullbackNormHom_def (φ : TorsorFunctorMorphism T₁ T₂) (α : normalizedInvariants T₂ H) :
    (pullbackNormHom φ α : CohomologicalInvariant T₁ H) = pullbackInvHom φ α.1 := rfl

/-- Coercion of `pullbackNormHom φ α` to `CohomologicalInvariant T₁ H`. -/
@[simp, grind =]
theorem coe_pullbackNormHom (φ : TorsorFunctorMorphism T₁ T₂) (α : normalizedInvariants T₂ H) :
    (pullbackNormHom φ α : CohomologicalInvariant T₁ H) = pullbackInvHom φ α.1 := rfl

/-- Evaluation of a pulled-back normalized invariant at `z : T₁.obj K`. -/
@[simp, grind =]
theorem pullbackNormHom_eval (φ : TorsorFunctorMorphism T₁ T₂) (α : normalizedInvariants T₂ H)
    (K : Type u) [Field K] [Algebra F K] (z : T₁.obj K) :
    (pullbackNormHom φ α).1.eval K z = α.1.eval K (φ.app K z) := rfl

/-- Pullback of normalized invariants along the identity morphism is the identity homomorphism. -/
@[simp]
theorem pullbackNormHom_id (T : PointedFieldFunctor.{u, v} F) (H : CohomologyFunctor.{u, w} F) :
    pullbackNormHom (H := H) (TorsorFunctorMorphism.id T) =
      AddMonoidHom.id (normalizedInvariants T H) := rfl

/-- Functoriality of `pullbackNormHom` under composition of torsor functor morphisms. -/
theorem pullbackNormHom_comp (ψ : TorsorFunctorMorphism T₂ T₃) (φ : TorsorFunctorMorphism T₁ T₂) :
    pullbackNormHom (H := H) (ψ.comp φ) = (pullbackNormHom φ).comp (pullbackNormHom ψ) := rfl

/-- Normalized pullback commutes with `cupConstInvariant`. -/
@[simp]
theorem pullbackNormHom_cupConstInvariant (φ : TorsorFunctorMorphism T₁ T₂)
    (P : CohomologyCupPairing H₂ H₁ H₃) (β : normalizedInvariants T₂ H₂) (x : H₁.obj F) :
    pullbackNormHom φ (cupConstInvariant P β x) =
      cupConstInvariant P (pullbackNormHom φ β) x := rfl

/-- Componentwise surjectivity of `φ` implies injectivity of `pullbackInvHom φ`. -/
theorem pullbackInvHom_injective_of_surjective (φ : TorsorFunctorMorphism T₁ T₂)
    (hSurj : ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K)) :
    Function.Injective (pullbackInvHom (H := H) φ) := by
  intro α β hEq
  refine CohomologicalInvariant.ext_eval fun K _ _ y ↦ ?_
  obtain ⟨z, rfl⟩ := hSurj K y
  exact congrArg (fun γ : CohomologicalInvariant T₁ H ↦ γ.eval K z) hEq

/-- Componentwise surjectivity of `φ` implies injectivity of `pullbackNormHom φ`. -/
theorem pullbackNormHom_injective_of_surjective (φ : TorsorFunctorMorphism T₁ T₂)
    (hSurj : ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K)) :
    Function.Injective (pullbackNormHom (H := H) φ) := fun _ _ hEq ↦
  Subtype.ext (pullbackInvHom_injective_of_surjective φ hSurj (congrArg Subtype.val hEq))

/-- Pullback along any `TorsorFunctorMorphism` preserves decomposability. -/
theorem pullbackNormHom_mem_decInvariants (φ : TorsorFunctorMorphism T₁ T₂)
    (P : CohomologyCupPairing H₂ H₁ H₃) {α : normalizedInvariants T₂ H₃}
    (hα : α ∈ decInvariants T₂ P) : pullbackNormHom φ α ∈ decInvariants T₁ P := by
  induction hα using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨⟨β, x⟩, rfl⟩ := hy
    exact cupConstInvariant_mem_decInvariants P (pullbackNormHom φ β) x
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | neg x _ ihx => rw [map_neg]; exact neg_mem ihx

/-- Pullback along any `TorsorFunctorMorphism` preserves semi-decomposability. -/
theorem pullbackNormHom_mem_sdecInvariants (φ : TorsorFunctorMorphism T₁ T₂)
    (P : CohomologyCupPairing H₂ H₁ H₃) {α : normalizedInvariants T₂ H₃}
    (hα : α ∈ sdecInvariants T₂ P) : pullbackNormHom φ α ∈ sdecInvariants T₁ P := by
  intro K _ _ z
  have hle : localCupSubgroup T₂ P K (φ.app K z) ≤ localCupSubgroup T₁ P K z := by
    refine (AddSubgroup.closure_le (localCupSubgroup T₁ P K z)).mpr ?_
    rintro _ ⟨β, c, rfl⟩
    exact AddSubgroup.subset_closure ⟨pullbackNormHom φ β, c, rfl⟩
  exact hle (hα K (φ.app K z))

/-- Under componentwise surjectivity of `φ` and surjectivity of degree-2 normalized pullback,
`pullbackNormHom φ` maps `decInvariants T_G P` onto `decInvariants T_H P`. -/
theorem map_decInvariants_eq (φ : TorsorFunctorMorphism T_H T_G)
    (P : CohomologyCupPairing H₂ H₁ H₃)
    (hSurj2 : Function.Surjective (pullbackNormHom φ (H := H₂))) :
    (decInvariants T_G P).map (pullbackNormHom φ) = decInvariants T_H P := by
  apply le_antisymm
  · rintro _ ⟨α, hα, rfl⟩
    exact pullbackNormHom_mem_decInvariants φ P hα
  · refine (AddSubgroup.closure_le ((decInvariants T_G P).map (pullbackNormHom φ))).mpr ?_
    rintro _ ⟨⟨β, x⟩, rfl⟩
    obtain ⟨γ, rfl⟩ := hSurj2 β
    exact ⟨cupConstInvariant P γ x, cupConstInvariant_mem_decInvariants P γ x, rfl⟩

/-- Under componentwise surjectivity of `φ` and surjectivity of degree-2 normalized pullback, a
normalized invariant of `T_G` is decomposable iff its pullback to `T_H` is decomposable. -/
theorem mem_decInvariants_iff_pullback_mem (φ : TorsorFunctorMorphism T_H T_G)
    (P : CohomologyCupPairing H₂ H₁ H₃)
    (hSurj : ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K))
    (hSurj2 : Function.Surjective (pullbackNormHom φ (H := H₂)))
    (α : normalizedInvariants T_G H₃) :
    α ∈ decInvariants T_G P ↔ pullbackNormHom φ α ∈ decInvariants T_H P := by
  refine ⟨pullbackNormHom_mem_decInvariants φ P, fun hα ↦ ?_⟩
  rw [← map_decInvariants_eq φ P hSurj2] at hα
  obtain ⟨α', hα', hEq⟩ := hα
  rwa [← pullbackNormHom_injective_of_surjective φ hSurj hEq]

/-- Under componentwise surjectivity of `φ` and surjectivity of degree-2 normalized pullback,
$\mathrm{Sdec}(G) = \mathrm{Sdec}(H) \cap \mathrm{Inv}^3(G)$: a normalized invariant of `T_G` is
semi-decomposable iff its pullback to `T_H` is semi-decomposable. -/
theorem mem_sdecInvariants_iff_pullback_mem (φ : TorsorFunctorMorphism T_H T_G)
    (P : CohomologyCupPairing H₂ H₁ H₃)
    (hSurj : ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K))
    (hSurj2 : Function.Surjective (pullbackNormHom φ (H := H₂)))
    (α : normalizedInvariants T_G H₃) :
    α ∈ sdecInvariants T_G P ↔ pullbackNormHom φ α ∈ sdecInvariants T_H P := by
  refine ⟨pullbackNormHom_mem_sdecInvariants φ P, fun hα K _ _ y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hSurj K y
  have hle : localCupSubgroup T_H P K z ≤ localCupSubgroup T_G P K (φ.app K z) := by
    refine (AddSubgroup.closure_le (localCupSubgroup T_G P K (φ.app K z))).mpr ?_
    rintro _ ⟨β, c, rfl⟩
    obtain ⟨γ, hγ⟩ := hSurj2 β
    have hval : γ.1.eval K (φ.app K z) = β.1.eval K z :=
      congrArg (fun δ : normalizedInvariants T_H H₂ ↦ δ.1.eval K z) hγ
    exact AddSubgroup.subset_closure ⟨γ, c, by rw [hval]⟩
  exact hle (hα K z)

/-- Induced pullback homomorphism `IndInv3 T₂ P →+ IndInv3 T₁ P` on indecomposable invariants. -/
def pullbackIndHom (φ : TorsorFunctorMorphism T₁ T₂) (P : CohomologyCupPairing H₂ H₁ H₃) :
    IndInv3 T₂ P →+ IndInv3 T₁ P :=
  QuotientAddGroup.map (decInvariants T₂ P) (decInvariants T₁ P) (pullbackNormHom φ)
    fun _ hα ↦ pullbackNormHom_mem_decInvariants φ P hα

/-- Definitional unfolding of `pullbackIndHom`. -/
theorem pullbackIndHom_def (φ : TorsorFunctorMorphism T₁ T₂) (P : CohomologyCupPairing H₂ H₁ H₃) :
    pullbackIndHom φ P = QuotientAddGroup.map (decInvariants T₂ P) (decInvariants T₁ P)
      (pullbackNormHom φ) (fun _ hα ↦ pullbackNormHom_mem_decInvariants φ P hα) := rfl

/-- Action of `pullbackIndHom` on cosets `QuotientAddGroup.mk α`. -/
@[simp, grind =]
theorem pullbackIndHom_mk (φ : TorsorFunctorMorphism T₁ T₂) (P : CohomologyCupPairing H₂ H₁ H₃)
    (α : normalizedInvariants T₂ H₃) :
    pullbackIndHom φ P (QuotientAddGroup.mk α) = QuotientAddGroup.mk (pullbackNormHom φ α) := rfl

/-- Pullback on indecomposable invariants along the identity morphism is the identity. -/
@[simp]
theorem pullbackIndHom_id (T : PointedFieldFunctor.{u, v} F) (P : CohomologyCupPairing H₂ H₁ H₃) :
    pullbackIndHom (TorsorFunctorMorphism.id T) P = AddMonoidHom.id (IndInv3 T P) := by
  ext α
  rfl

/-- Functoriality of `pullbackIndHom` under composition of torsor functor morphisms. -/
theorem pullbackIndHom_comp (ψ : TorsorFunctorMorphism T₂ T₃) (φ : TorsorFunctorMorphism T₁ T₂)
    (P : CohomologyCupPairing H₂ H₁ H₃) :
    pullbackIndHom (ψ.comp φ) P = (pullbackIndHom φ P).comp (pullbackIndHom ψ P) := by
  ext α
  rfl

/-- Injectivity of `pullbackIndHom φ P : IndInv3 T_G P →+ IndInv3 T_H P` under componentwise
surjectivity of `φ` and surjectivity of degree-2 normalized pullback. -/
theorem pullbackIndHom_injective (φ : TorsorFunctorMorphism T_H T_G)
    (P : CohomologyCupPairing H₂ H₁ H₃)
    (hSurj : ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K))
    (hSurj2 : Function.Surjective (pullbackNormHom φ (H := H₂))) :
    Function.Injective (pullbackIndHom φ P) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using QuotientAddGroup.induction_on with
  | H α =>
    rw [pullbackIndHom_mk, QuotientAddGroup.eq_zero_iff] at hq
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      ((mem_decInvariants_iff_pullback_mem φ P hSurj hSurj2 α).mpr hq)

/-- Induced pullback homomorphism `SdecQuotDec T₂ P →+ SdecQuotDec T₁ P`. -/
def pullbackSdecQuotDecHom (φ : TorsorFunctorMorphism T₁ T₂) (P : CohomologyCupPairing H₂ H₁ H₃) :
    SdecQuotDec T₂ P →+ SdecQuotDec T₁ P :=
  QuotientAddGroup.map ((decInvariants T₂ P).addSubgroupOf (sdecInvariants T₂ P))
    ((decInvariants T₁ P).addSubgroupOf (sdecInvariants T₁ P))
    (((pullbackNormHom φ).comp (sdecInvariants T₂ P).subtype).codRestrict (sdecInvariants T₁ P)
      fun α ↦ pullbackNormHom_mem_sdecInvariants φ P α.2)
    fun _ hα ↦ pullbackNormHom_mem_decInvariants φ P hα

/-- Definitional unfolding of `pullbackSdecQuotDecHom`. -/
theorem pullbackSdecQuotDecHom_def (φ : TorsorFunctorMorphism T₁ T₂)
    (P : CohomologyCupPairing H₂ H₁ H₃) :
    pullbackSdecQuotDecHom φ P =
      QuotientAddGroup.map ((decInvariants T₂ P).addSubgroupOf (sdecInvariants T₂ P))
        ((decInvariants T₁ P).addSubgroupOf (sdecInvariants T₁ P))
        (((pullbackNormHom φ).comp (sdecInvariants T₂ P).subtype).codRestrict (sdecInvariants T₁ P)
          fun α ↦ pullbackNormHom_mem_sdecInvariants φ P α.2)
        (fun _ hα ↦ pullbackNormHom_mem_decInvariants φ P hα) := rfl

/-- Action of `pullbackSdecQuotDecHom` on cosets `QuotientAddGroup.mk α`. -/
@[simp, grind =]
theorem pullbackSdecQuotDecHom_mk (φ : TorsorFunctorMorphism T₁ T₂)
    (P : CohomologyCupPairing H₂ H₁ H₃) (α : sdecInvariants T₂ P) :
    pullbackSdecQuotDecHom φ P (QuotientAddGroup.mk α) =
      QuotientAddGroup.mk ⟨pullbackNormHom φ α.1,
        pullbackNormHom_mem_sdecInvariants φ P α.2⟩ := rfl

/-- Pullback on `SdecQuotDec` along the identity morphism is the identity homomorphism. -/
@[simp]
theorem pullbackSdecQuotDecHom_id (T : PointedFieldFunctor.{u, v} F)
    (P : CohomologyCupPairing H₂ H₁ H₃) :
    pullbackSdecQuotDecHom (TorsorFunctorMorphism.id T) P = AddMonoidHom.id (SdecQuotDec T P) := by
  ext α
  rfl

/-- Functoriality of `pullbackSdecQuotDecHom` under composition of torsor functor morphisms. -/
theorem pullbackSdecQuotDecHom_comp (ψ : TorsorFunctorMorphism T₂ T₃)
    (φ : TorsorFunctorMorphism T₁ T₂) (P : CohomologyCupPairing H₂ H₁ H₃) :
    pullbackSdecQuotDecHom (ψ.comp φ) P =
      (pullbackSdecQuotDecHom φ P).comp (pullbackSdecQuotDecHom ψ P) := by
  ext α
  rfl

/-- Injectivity of `pullbackSdecQuotDecHom φ P : SdecQuotDec T_G P →+ SdecQuotDec T_H P`. -/
theorem pullbackSdecQuotDecHom_injective (φ : TorsorFunctorMorphism T_H T_G)
    (P : CohomologyCupPairing H₂ H₁ H₃)
    (hSurj : ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K))
    (hSurj2 : Function.Surjective (pullbackNormHom φ (H := H₂))) :
    Function.Injective (pullbackSdecQuotDecHom φ P) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using QuotientAddGroup.induction_on with
  | H α =>
    rw [pullbackSdecQuotDecHom_mk, QuotientAddGroup.eq_zero_iff] at hq
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      ((mem_decInvariants_iff_pullback_mem φ P hSurj hSurj2 α.1).mpr hq)

/-- Commutativity of the left comparison square:
`pullbackIndHom φ P ∘ sdecQuotDecToIndHom = sdecQuotDecToIndHom ∘ pullbackSdecQuotDecHom φ P`. -/
theorem pullbackIndHom_comp_sdecQuotDecToIndHom (φ : TorsorFunctorMorphism T_H T_G)
    (P : CohomologyCupPairing H₂ H₁ H₃) :
    (pullbackIndHom φ P).comp (sdecQuotDecToIndHom T_G P) =
      (sdecQuotDecToIndHom T_H P).comp (pullbackSdecQuotDecHom φ P) := by
  ext α
  rfl

/-- **Exactness of the reductive comparison row**: given `Φ : IndInv3 T_H P →+ C` with
`Φ.ker = (sdecQuotDecToIndHom T_H P).range`, the kernel of `Φ.comp (pullbackIndHom φ P)` equals
`(sdecQuotDecToIndHom T_G P).range`. -/
theorem ker_comp_pullbackIndHom_eq_range (φ : TorsorFunctorMorphism T_H T_G)
    (P : CohomologyCupPairing H₂ H₁ H₃) {C : Type*} [AddCommGroup C]
    (Φ : IndInv3 T_H P →+ C) (hExact : Φ.ker = (sdecQuotDecToIndHom T_H P).range)
    (hSurj : ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K))
    (hSurj2 : Function.Surjective (pullbackNormHom φ (H := H₂))) :
    (Φ.comp (pullbackIndHom φ P)).ker = (sdecQuotDecToIndHom T_G P).range := by
  ext q
  induction q using QuotientAddGroup.induction_on with
  | H α =>
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, pullbackIndHom_mk, ← AddMonoidHom.mem_ker,
      hExact, mem_range_sdecQuotDecToIndHom_iff,
      ← mem_sdecInvariants_iff_pullback_mem φ P hSurj hSurj2 α,
      mem_range_sdecQuotDecToIndHom_iff]

end PullbackComparison

/-! ### 2. standard Lean axioms Exact-Sequence Equivalences and Order-2 Rigidity -/

section ExactOrderTwo

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- In a short exact sequence `0 → A →f B →g C → 0`, `C` is subsingleton iff `f` is bijective. -/
theorem subsingleton_iff_bijective_of_exact {f : A →+ B} {g : B →+ C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : g.ker = f.range) :
    Subsingleton C ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ ⟨hf, fun b ↦ ?_⟩, fun hbij ↦ (subsingleton_iff_forall_eq 0).mpr fun c ↦ ?_⟩
  · have hb : b ∈ g.ker := Subsingleton.elim (g b) 0
    rwa [hex] at hb
  · obtain ⟨b, rfl⟩ := hg c
    obtain ⟨a, rfl⟩ := hbij.2 b
    have hmem : f a ∈ g.ker := by rw [hex]; exact ⟨a, rfl⟩
    exact hmem

/-- Canonical additive equivalence `A ≃+ B` from an exact sequence `0 → A →f B →g C` with
`Subsingleton C`. -/
noncomputable def addEquivOfExactSubsingleton {f : A →+ B} {g : B →+ C} [Subsingleton C]
    (hf : Function.Injective f) (hex : g.ker = f.range) : A ≃+ B :=
  AddEquiv.ofBijective f ⟨hf, fun b ↦ by
    have hb : b ∈ g.ker := Subsingleton.elim (g b) 0
    rwa [hex] at hb⟩

/-- Evaluation of the forward map of `addEquivOfExactSubsingleton`. -/
@[simp, grind =]
theorem addEquivOfExactSubsingleton_apply {f : A →+ B} {g : B →+ C} [Subsingleton C]
    (hf : Function.Injective f) (hex : g.ker = f.range) (a : A) :
    addEquivOfExactSubsingleton hf hex a = f a := rfl

/-- Left-inverse cancellation for `addEquivOfExactSubsingleton`. -/
@[simp, grind =]
theorem addEquivOfExactSubsingleton_symm_apply {f : A →+ B} {g : B →+ C} [Subsingleton C]
    (hf : Function.Injective f) (hex : g.ker = f.range) (a : A) :
    (addEquivOfExactSubsingleton hf hex).symm (f a) = a :=
  (addEquivOfExactSubsingleton hf hex).symm_apply_apply a

/-- In an exact sequence `0 → A →f B →g C`, `g` is injective iff `A` is subsingleton. -/
theorem injective_iff_subsingleton_of_exact {f : A →+ B} {g : B →+ C}
    (hf : Function.Injective f) (hex : g.ker = f.range) :
    Function.Injective g ↔ Subsingleton A := by
  rw [← AddMonoidHom.ker_eq_bot_iff, hex, eq_bot_iff]
  refine ⟨fun h ↦ (subsingleton_iff_forall_eq 0).mpr fun a ↦ hf ?_, fun _ b hb ↦ ?_⟩
  · rw [map_zero]
    exact h ⟨a, rfl⟩
  · obtain ⟨a, rfl⟩ := hb
    rw [Subsingleton.elim a 0, map_zero]
    rfl

/-- In a short exact sequence `0 → A →f B →g C → 0` with `Finite B`, equality of cardinalities
`Nat.card B = Nat.card C` forces `Subsingleton A`. -/
theorem subsingleton_of_exact_of_natCard_eq [Finite B] {f : A →+ B} {g : B →+ C}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : g.ker = f.range)
    (hCard : Nat.card B = Nat.card C) : Subsingleton A := by
  have hB : Nat.card B ≠ 0 := Nat.card_pos.ne'
  have hC : Nat.card C ≠ 0 := hCard ▸ hB
  let e : B ≃ C :=
    (Nat.equivFinOfCardPos hB).trans ((Equiv.cast (congrArg Fin hCard)).trans
      (Nat.equivFinOfCardPos hC).symm)
  have hInj : Function.Injective g := (Finite.injective_iff_surjective_of_equiv e).mpr hg
  exact (injective_iff_subsingleton_of_exact hf hex).mp hInj

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

/-- Any injective additive homomorphism `f : A →+ ZMod 2` from a group possessing a non-zero
element is an additive equivalence `A ≃+ ZMod 2`. -/
noncomputable def addEquivZModTwoOfInjectiveOfNontrivial (f : A →+ ZMod 2)
    (hf : Function.Injective f) (hnt : ∃ a : A, a ≠ 0) : A ≃+ ZMod 2 :=
  AddEquiv.ofBijective f ⟨hf, fun y ↦ by
    rcases zmodTwo_eq_zero_or_one y with rfl | rfl
    · exact ⟨0, map_zero f⟩
    · obtain ⟨a, ha⟩ := hnt
      have hne : f a ≠ 0 := fun h ↦ ha (hf (h.trans (map_zero f).symm))
      rcases zmodTwo_eq_zero_or_one (f a) with h0 | h1
      · exact absurd h0 hne
      · exact ⟨a, h1⟩⟩

/-- Evaluation of the forward map of `addEquivZModTwoOfInjectiveOfNontrivial`. -/
@[simp, grind =]
theorem addEquivZModTwoOfInjectiveOfNontrivial_apply (f : A →+ ZMod 2)
    (hf : Function.Injective f) (hnt : ∃ a : A, a ≠ 0) (a : A) :
    addEquivZModTwoOfInjectiveOfNontrivial f hf hnt a = f a := rfl

/-- Left-inverse cancellation for `addEquivZModTwoOfInjectiveOfNontrivial`. -/
@[simp, grind =]
theorem addEquivZModTwoOfInjectiveOfNontrivial_symm_apply (f : A →+ ZMod 2)
    (hf : Function.Injective f) (hnt : ∃ a : A, a ≠ 0) (a : A) :
    (addEquivZModTwoOfInjectiveOfNontrivial f hf hnt).symm (f a) = a :=
  (addEquivZModTwoOfInjectiveOfNontrivial f hf hnt).symm_apply_apply a

end ExactOrderTwo

/-! ### 3. Canonical Instantiations and Genuine Non-Zero Witnesses -/

section CanonicalInstantiations

open PaperLib

/-- The pointed fppf torsor cohomology functor $K \mapsto H^1_{\mathrm{fppf}}(K, \mathrm{Spec}\,H)$
on `PaperLib.AlgebraicGeometry.HopfTorsorClass F H` for a commutative Hopf `F`-algebra `H`. -/
noncomputable def hopfTorsorFunctor (F H : Type u) [Field F] [CommRing H] [HopfAlgebra F H] :
    PointedFieldFunctor.{u, u + 1} F where
  obj K _ _ := PaperLib.AlgebraicGeometry.HopfTorsorClass F H K
  triv _ _ _ := 1
  map σ := PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange σ
  map_triv σ := PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_one σ
  map_id _ _ _ := PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_id
  map_comp τ σ := PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_comp σ τ

/-- Definitional unfolding of the fiber family of `hopfTorsorFunctor`. -/
theorem hopfTorsorFunctor_def (F H : Type u) [Field F] [CommRing H] [HopfAlgebra F H] :
    (hopfTorsorFunctor F H).obj =
      fun K [Field K] [Algebra F K] ↦ PaperLib.AlgebraicGeometry.HopfTorsorClass F H K := rfl

/-- Fiber of `hopfTorsorFunctor F H` at a field extension `K / F`. -/
@[simp, grind =]
theorem hopfTorsorFunctor_obj (F H : Type u) [Field F] [CommRing H] [HopfAlgebra F H]
    (K : Type u) [Field K] [Algebra F K] :
    (hopfTorsorFunctor F H).obj K = PaperLib.AlgebraicGeometry.HopfTorsorClass F H K := rfl

/-- Distinguished trivial class of `hopfTorsorFunctor F H` over `K`. -/
@[simp, grind =]
theorem hopfTorsorFunctor_triv (F H : Type u) [Field F] [CommRing H] [HopfAlgebra F H]
    (K : Type u) [Field K] [Algebra F K] :
    (hopfTorsorFunctor F H).triv K =
      (1 : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) := rfl

/-- Scalar-extension map of `hopfTorsorFunctor F H` along `σ : K →ₐ[F] L`. -/
@[simp, grind =]
theorem hopfTorsorFunctor_map (F H : Type u) [Field F] [CommRing H] [HopfAlgebra F H]
    {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L]
    (σ : K →ₐ[F] L) (z : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) :
    (hopfTorsorFunctor F H).map σ z =
      PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange σ z := rfl

/-- Over a separably closed field extension `K / F`, every normalized invariant of
`hopfTorsorFunctor F H` for a smooth finite commutative Hopf algebra `H` vanishes on all
`K`-torsor classes. -/
theorem hopfTorsorFunctor_normalized_eval_eq_zero_of_isSepClosed {F H : Type u} [Field F]
    [CommRing H] [HopfAlgebra F H] [PaperLib.HopfAlgebra.IsSmoothFinite F H]
    {A : CohomologyFunctor.{u, w} F} (α : normalizedInvariants (hopfTorsorFunctor F H) A)
    (K : Type u) [Field K] [Algebra F K] [IsSepClosed K]
    (z : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) :
    α.1.eval K z = 0 := by
  have hz : z = (hopfTorsorFunctor F H).triv K := Subsingleton.elim z 1
  rw [hz]
  exact normalizedInvariants_eval_triv α K

/-- The mod-$m$ Milnor $K$-theory cohomology functor $K \mapsto K_n^{\mathrm{M}}(K) / m$ over a
base field `F`. -/
noncomputable def milnorKModCohomologyFunctor (F : Type u) [Field F] (n m : ℕ) :
    CohomologyFunctor.{u, u} F where
  obj K _ _ := MilnorKTheory.MilnorKGroupMod K n m
  map σ := MilnorKTheory.MilnorKGroupMod.map σ.toRingHom n m
  map_id K _ _ x := by
    change MilnorKTheory.MilnorKGroupMod.map (RingHom.id K) n m x = x
    rw [MilnorKTheory.MilnorKGroupMod.map_id, AddMonoidHom.id_apply]
  map_comp τ σ x := by
    change MilnorKTheory.MilnorKGroupMod.map (τ.toRingHom.comp σ.toRingHom) n m x = _
    rw [MilnorKTheory.MilnorKGroupMod.map_comp, AddMonoidHom.comp_apply]

/-- Definitional unfolding of the fiber family of `milnorKModCohomologyFunctor`. -/
theorem milnorKModCohomologyFunctor_def (F : Type u) [Field F] (n m : ℕ) :
    (milnorKModCohomologyFunctor F n m).obj =
      fun K [Field K] [Algebra F K] ↦ MilnorKTheory.MilnorKGroupMod K n m := rfl

/-- Fiber of `milnorKModCohomologyFunctor F n m` at a field extension `K / F`. -/
@[grind =]
theorem milnorKModCohomologyFunctor_obj (F : Type u) [Field F] (n m : ℕ)
    (K : Type u) [Field K] [Algebra F K] :
    (milnorKModCohomologyFunctor F n m).obj K = MilnorKTheory.MilnorKGroupMod K n m := rfl

/-- Scalar-extension map of `milnorKModCohomologyFunctor F n m` along `σ : K →ₐ[F] L`. -/
@[simp, grind =]
theorem milnorKModCohomologyFunctor_map (F : Type u) [Field F] (n m : ℕ)
    {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L]
    (σ : K →ₐ[F] L) (x : MilnorKTheory.MilnorKGroupMod K n m) :
    (milnorKModCohomologyFunctor F n m).map σ x =
      MilnorKTheory.MilnorKGroupMod.map σ.toRingHom n m x := rfl

/-- The graded multiplication cup-product pairing
$K_p^{\mathrm{M}}(-)/m \times K_q^{\mathrm{M}}(-)/m \to K_{p+q}^{\mathrm{M}}(-)/m$
on `milnorKModCohomologyFunctor`. -/
noncomputable def milnorKModCup (F : Type u) [Field F] (p q m : ℕ) :
    CohomologyCupPairing (milnorKModCohomologyFunctor F p m)
      (milnorKModCohomologyFunctor F q m) (milnorKModCohomologyFunctor F (p + q) m) where
  cup K _ _ := MilnorKTheory.MilnorKGroupMod.mul
  map_cup {K L} _ _ _ _ σ x y := by
    obtain ⟨a, rfl⟩ := MilnorKTheory.toMilnorKGroupMod_surjective K p m x
    obtain ⟨b, rfl⟩ := MilnorKTheory.toMilnorKGroupMod_surjective K q m y
    change MilnorKTheory.MilnorKGroupMod.mul
        (MilnorKTheory.MilnorKGroupMod.map σ.toRingHom p m
          (MilnorKTheory.toMilnorKGroupMod K p m a))
        (MilnorKTheory.MilnorKGroupMod.map σ.toRingHom q m
          (MilnorKTheory.toMilnorKGroupMod K q m b)) =
      MilnorKTheory.MilnorKGroupMod.map σ.toRingHom (p + q) m
        (MilnorKTheory.MilnorKGroupMod.mul (MilnorKTheory.toMilnorKGroupMod K p m a)
          (MilnorKTheory.toMilnorKGroupMod K q m b))
    rw [MilnorKTheory.MilnorKGroupMod.map_mk, MilnorKTheory.MilnorKGroupMod.map_mk,
      MilnorKTheory.MilnorKGroupMod.mul_mk, MilnorKTheory.MilnorKGroupMod.mul_mk,
      MilnorKTheory.MilnorKGroupMod.map_mk]
    congr 1
    apply Subtype.ext
    rw [MilnorKTheory.MilnorKGroup.coe_mul, MilnorKTheory.MilnorKGroup.coe_map,
      MilnorKTheory.MilnorKGroup.coe_map, MilnorKTheory.MilnorKGroup.coe_map,
      MilnorKTheory.MilnorKGroup.coe_mul, map_mul]

/-- Evaluation of the cup product `milnorKModCup` as mod-$m$ Milnor $K$-theory multiplication. -/
@[simp, grind =]
theorem milnorKModCup_cup (F : Type u) [Field F] (p q m : ℕ)
    (K : Type u) [Field K] [Algebra F K]
    (x : MilnorKTheory.MilnorKGroupMod K p m) (y : MilnorKTheory.MilnorKGroupMod K q m) :
    (milnorKModCup F p q m).cup K x y = MilnorKTheory.MilnorKGroupMod.mul x y := rfl

/-- Concrete non-zero cup product over `ℝ`:
`milnorKModCup ℝ 1 1 2` evaluated on `{-1} mod 2` and `{-1} mod 2` is non-zero in
$K_2^{\mathrm{M}}(\mathbb{R})/2$. -/
theorem milnorKModCup_real_one_one_two_ne_zero :
    (milnorKModCup ℝ 1 1 2).cup ℝ
      (MilnorKTheory.toMilnorKGroupMod ℝ 1 2 (MilnorKTheory.symbol₁ (-1 : ℝˣ)))
      (MilnorKTheory.toMilnorKGroupMod ℝ 1 2 (MilnorKTheory.symbol₁ (-1 : ℝˣ))) ≠ 0 := by
  intro h0
  change MilnorKTheory.MilnorKGroupMod.mul
      (MilnorKTheory.toMilnorKGroupMod ℝ 1 2 (MilnorKTheory.symbol₁ (-1 : ℝˣ)))
      (MilnorKTheory.toMilnorKGroupMod ℝ 1 2 (MilnorKTheory.symbol₁ (-1 : ℝˣ))) = 0 at h0
  rw [MilnorKTheory.MilnorKGroupMod.mul_mk] at h0
  have hsym : MilnorKTheory.MilnorKGroup.mul
      (MilnorKTheory.symbol₁ (-1 : ℝˣ)) (MilnorKTheory.symbol₁ (-1 : ℝˣ)) =
      MilnorKTheory.symbol (fun _ : Fin 2 ↦ (-1 : ℝˣ)) := by
    apply Subtype.ext
    rw [MilnorKTheory.MilnorKGroup.coe_mul, MilnorKTheory.coe_symbol₁, MilnorKTheory.coe_symbol]
    simp
  rw [hsym] at h0
  have hev := congrArg
    (MilnorKTheory.milnorKGroupModRealEvenAddEquivZMod2 even_two (by decide) (by decide)) h0
  rw [MilnorKTheory.milnorKGroupModRealEvenAddEquivZMod2_mk_neg_one, map_zero] at hev
  exact one_ne_zero hev

/-- Concrete non-zero cup product over `ℚ`:
`milnorKModCup ℚ 1 1 2` evaluated on `{-1} mod 2` and `{-1} mod 2` is non-zero in
$K_2^{\mathrm{M}}(\mathbb{Q})/2$. -/
theorem milnorKModCup_rat_one_one_two_ne_zero :
    (milnorKModCup ℚ 1 1 2).cup ℚ
      (MilnorKTheory.toMilnorKGroupMod ℚ 1 2 (MilnorKTheory.symbol₁ (-1 : ℚˣ)))
      (MilnorKTheory.toMilnorKGroupMod ℚ 1 2 (MilnorKTheory.symbol₁ (-1 : ℚˣ))) ≠ 0 := by
  intro h0
  let ι : ℚ →ₐ[ℚ] ℝ := Algebra.ofId ℚ ℝ
  have hR := congrArg ((milnorKModCohomologyFunctor ℚ 2 2).map ι) h0
  rw [map_zero] at hR
  have hcup := (milnorKModCup ℚ 1 1 2).map_cup ι
    (MilnorKTheory.toMilnorKGroupMod ℚ 1 2 (MilnorKTheory.symbol₁ (-1 : ℚˣ)))
    (MilnorKTheory.toMilnorKGroupMod ℚ 1 2 (MilnorKTheory.symbol₁ (-1 : ℚˣ)))
  have hR' : (milnorKModCup ℚ 1 1 2).cup ℝ
      ((milnorKModCohomologyFunctor ℚ 1 2).map ι
        (MilnorKTheory.toMilnorKGroupMod ℚ 1 2 (MilnorKTheory.symbol₁ (-1 : ℚˣ))))
      ((milnorKModCohomologyFunctor ℚ 1 2).map ι
        (MilnorKTheory.toMilnorKGroupMod ℚ 1 2 (MilnorKTheory.symbol₁ (-1 : ℚˣ)))) = 0 :=
    hcup.trans hR
  have hunit : Units.map (ι.toRingHom : ℚ →* ℝ) (-1 : ℚˣ) = (-1 : ℝˣ) := Units.ext (by simp)
  have h1 : (milnorKModCohomologyFunctor ℚ 1 2).map ι
      (MilnorKTheory.toMilnorKGroupMod ℚ 1 2 (MilnorKTheory.symbol₁ (-1 : ℚˣ))) =
      MilnorKTheory.toMilnorKGroupMod ℝ 1 2 (MilnorKTheory.symbol₁ (-1 : ℝˣ)) := by
    rw [milnorKModCohomologyFunctor_map, MilnorKTheory.MilnorKGroupMod.map_mk,
      MilnorKTheory.MilnorKGroup.map_symbol₁, hunit]
  rw [h1] at hR'
  exact milnorKModCup_real_one_one_two_ne_zero hR'

private noncomputable def milnorKModPairFunctor (F : Type u) [Field F] (p q m : ℕ) :
    PointedFieldFunctor.{u, u} F where
  obj K _ _ := MilnorKTheory.MilnorKGroupMod K p m × MilnorKTheory.MilnorKGroupMod K q m
  triv _ _ _ := (0, 0)
  map σ z :=
    (MilnorKTheory.MilnorKGroupMod.map σ.toRingHom p m z.1,
     MilnorKTheory.MilnorKGroupMod.map σ.toRingHom q m z.2)
  map_triv σ := Prod.ext (map_zero _) (map_zero _)
  map_id K _ _ z := by
    ext <;> exact DFunLike.congr_fun (MilnorKTheory.MilnorKGroupMod.map_id (R := K) _ _) _
  map_comp τ σ z := by
    ext <;> exact DFunLike.congr_fun
      (MilnorKTheory.MilnorKGroupMod.map_comp τ.toRingHom σ.toRingHom _ _) _

private noncomputable def milnorPairFstInv (F : Type u) [Field F] (p q m : ℕ) :
    normalizedInvariants (milnorKModPairFunctor F p q m) (milnorKModCohomologyFunctor F p m) :=
  ⟨{ eval := fun _ _ _ z ↦ z.1
     map_eval := fun _ _ ↦ rfl }, rfl⟩

private noncomputable def milnorPairCupInv (F : Type u) [Field F] (p q m : ℕ) :
    normalizedInvariants (milnorKModPairFunctor F p q m)
      (milnorKModCohomologyFunctor F (p + q) m) :=
  ⟨{ eval := fun K _ _ z ↦ (milnorKModCup F p q m).cup K z.1 z.2
     map_eval := fun σ z ↦ (milnorKModCup F p q m).map_cup σ z.1 z.2 },
    by
      rw [mem_normalizedInvariants_iff, isNormalizedInvariant_iff]
      change MilnorKTheory.MilnorKGroupMod.mul (0 : MilnorKTheory.MilnorKGroupMod F p m)
        (0 : MilnorKTheory.MilnorKGroupMod F q m) = 0
      exact map_zero _⟩

private lemma milnorPairCupInv_mem_sdec (F : Type u) [Field F] (p q m : ℕ) :
    milnorPairCupInv F p q m ∈
      sdecInvariants (milnorKModPairFunctor F p q m) (milnorKModCup F p q m) :=
  fun _ _ _ z ↦ AddSubgroup.subset_closure ⟨milnorPairFstInv F p q m, z.2, rfl⟩

/-- Genuine non-zero witness of a normalized semi-decomposable invariant on real field extensions:
`(x, y) ↦ x ∪ y` on $K_1^{\mathrm{M}}(-)/2 \times K_1^{\mathrm{M}}(-)/2 \to K_2^{\mathrm{M}}(-)/2$
over `ℚ` is normalized, semi-decomposable, and non-zero at `({-1}, {-1})`. -/
theorem exists_nonzero_normalized_sdec_invariant :
    ∃ (T : PointedFieldFunctor.{0, 0} ℚ)
      (α : normalizedInvariants T (milnorKModCohomologyFunctor ℚ 2 2)),
      α ≠ 0 ∧ α ∈ sdecInvariants T (milnorKModCup ℚ 1 1 2) := by
  refine ⟨milnorKModPairFunctor ℚ 1 1 2, milnorPairCupInv ℚ 1 1 2, ?_,
    milnorPairCupInv_mem_sdec ℚ 1 1 2⟩
  intro h0
  let u := MilnorKTheory.toMilnorKGroupMod ℚ 1 2 (MilnorKTheory.symbol₁ (-1 : ℚˣ))
  have hval := congrArg (fun γ : normalizedInvariants (milnorKModPairFunctor ℚ 1 1 2)
    (milnorKModCohomologyFunctor ℚ 2 2) ↦ γ.1.eval ℚ (u, u)) h0
  exact milnorKModCup_rat_one_one_two_ne_zero hval

/-- Genuine non-zero witness separating semi-decomposable from decomposable invariants using the
canonical cup product `milnorKModCup ℚ 0 1 2` and `not_mem_decInvariants_of_eval_ne_zero` over
`RatFunc (AlgebraicClosure ℚ)`: `(a, b) ↦ a ∪ b` is non-zero and semi-decomposable, yet not
decomposable because $K_1^{\mathrm{M}}(\overline{\mathbb{Q}})/2 = 0$ kills base $H^1$ over
$\overline{\mathbb{Q}}(t)$ while $\{t\} \bmod 2 \neq 0$. -/
theorem exists_nonzero_normalized_sdec_not_dec_invariant :
    ∃ (T : PointedFieldFunctor.{0, 0} ℚ)
      (α : normalizedInvariants T (milnorKModCohomologyFunctor ℚ 1 2)),
      α ≠ 0 ∧
        α ∈ sdecInvariants T (milnorKModCup ℚ 0 1 2) ∧
        α ∉ decInvariants T (milnorKModCup ℚ 0 1 2) := by
  let L := RatFunc (AlgebraicClosure ℚ)
  have hKill : (milnorKModCohomologyFunctor ℚ 1 2).map (Algebra.ofId ℚ L) = 0 := by
    ext x
    have hFactor : Algebra.ofId ℚ L =
        (IsScalarTower.toAlgHom ℚ (AlgebraicClosure ℚ) L).comp
          (Algebra.ofId ℚ (AlgebraicClosure ℚ)) := by ext
    rw [hFactor, (milnorKModCohomologyFunctor ℚ 1 2).map_comp]
    have h2 : IsUnit ((2 : ℕ) : AlgebraicClosure ℚ) := by norm_num
    have hSub : Subsingleton (MilnorKTheory.MilnorKGroupMod (AlgebraicClosure ℚ) 1 2) :=
      MilnorKTheory.subsingleton_milnorKGroupMod_of_isSepClosed h2 le_rfl
    have hZero :
        (milnorKModCohomologyFunctor ℚ 1 2).map (Algebra.ofId ℚ (AlgebraicClosure ℚ)) x = 0 :=
      @Subsingleton.elim _ hSub _ _
    rw [hZero, map_zero, AddMonoidHom.zero_apply]
  have hX0 : (RatFunc.X : L) ≠ 0 := fun h0 ↦ by
    have hdeg := congrArg RatFunc.intDegree h0
    rw [RatFunc.intDegree_X, RatFunc.intDegree_zero] at hdeg
    exact one_ne_zero hdeg
  let xU : Lˣ := Units.mk0 (RatFunc.X : L) hX0
  let one0 : MilnorKTheory.MilnorKGroupMod L 0 2 :=
    MilnorKTheory.toMilnorKGroupMod L 0 2 ⟨1, SetLike.GradedOne.one_mem⟩
  let x1 : MilnorKTheory.MilnorKGroupMod L 1 2 :=
    MilnorKTheory.toMilnorKGroupMod L 1 2 (MilnorKTheory.symbol₁ xU)
  have hEval : (milnorPairCupInv ℚ 0 1 2).1.eval L (one0, x1) = x1 := by
    change MilnorKTheory.MilnorKGroupMod.mul one0 x1 = x1
    rw [MilnorKTheory.MilnorKGroupMod.mul_mk]
    congr 1
    apply Subtype.ext
    rw [MilnorKTheory.MilnorKGroup.coe_mul, MilnorKTheory.coe_symbol₁]
    exact one_mul _
  have hx1_ne : x1 ≠ 0 := by
    intro h0
    rw [MilnorKTheory.toMilnorKGroupMod_eq_zero_iff] at h0
    obtain ⟨y, hy⟩ := h0
    obtain ⟨u, rfl⟩ := (MilnorKTheory.degreeOneAddEquiv L).surjective y
    rw [MilnorKTheory.degreeOneAddEquiv_apply] at hy
    have hpow : MilnorKTheory.symbol₁ ((Additive.toMul u) ^ 2) = MilnorKTheory.symbol₁ xU := by
      have hsq : MilnorKTheory.symbol₁ ((Additive.toMul u) ^ 2) =
          2 • MilnorKTheory.symbol₁ (Additive.toMul u) := by
        apply Subtype.ext
        rw [MilnorKTheory.coe_symbol₁, MilnorKTheory.ofUnit_pow, AddSubmonoidClass.coe_nsmul,
          MilnorKTheory.coe_symbol₁]
      exact hsq.trans hy
    have huEq : (Additive.toMul u) ^ 2 = xU := by
      have h' := congrArg (MilnorKTheory.degreeOneAddEquiv L).symm hpow
      rw [MilnorKTheory.degreeOneAddEquiv_symm_symbol₁,
        MilnorKTheory.degreeOneAddEquiv_symm_symbol₁] at h'
      exact Additive.ofMul.injective h'
    have hval : ((Additive.toMul u : Lˣ) : L) ^ 2 = (RatFunc.X : L) := by
      simpa [xU] using congrArg Units.val huEq
    have hdeg := congrArg RatFunc.intDegree hval
    rw [sq, RatFunc.intDegree_mul (Additive.toMul u).ne_zero (Additive.toMul u).ne_zero,
      RatFunc.intDegree_X] at hdeg
    omega
  have hne : (milnorPairCupInv ℚ 0 1 2).1.eval L (one0, x1) ≠ 0 := by
    rwa [hEval]
  refine ⟨milnorKModPairFunctor ℚ 0 1 2, milnorPairCupInv ℚ 0 1 2,
    fun h0 ↦ hne (congrArg (fun γ ↦ γ.1.eval L (one0, x1)) h0),
    milnorPairCupInv_mem_sdec ℚ 0 1 2,
    not_mem_decInvariants_of_eval_ne_zero L hKill hne⟩

/-- Genuine non-zero witness of a normalized invariant that is *not* semi-decomposable, with a
genuinely non-zero cup-product pairing `(x, y) ↦ (x ∪ y, 0)` into
$K_2^{\mathrm{M}}(-)/2 \times K_0^{\mathrm{M}}(-)/2$ over `ℚ`. -/
theorem exists_nonzero_normalized_not_sdec_invariant :
    ∃ (T : PointedFieldFunctor.{0, 0} ℚ)
      (H₂ H₁ H₃ : CohomologyFunctor.{0, 0} ℚ) (P : CohomologyCupPairing H₂ H₁ H₃)
      (α : normalizedInvariants T H₃),
      (∃ (x : H₂.obj ℚ) (y : H₁.obj ℚ), P.cup ℚ x y ≠ 0) ∧
        α ≠ 0 ∧ α ∉ sdecInvariants T P := by
  let H₁ := milnorKModCohomologyFunctor ℚ 1 2
  let H₂ := milnorKModCohomologyFunctor ℚ 2 2
  let H₀ := milnorKModCohomologyFunctor ℚ 0 2
  let H₃ : CohomologyFunctor.{0, 0} ℚ :=
    { obj := fun K _ _ ↦ H₂.obj K × H₀.obj K
      map := fun σ ↦ (H₂.map σ).prodMap (H₀.map σ)
      map_id := fun K _ _ p ↦ Prod.ext (H₂.map_id K p.1) (H₀.map_id K p.2)
      map_comp := fun τ σ p ↦ Prod.ext (H₂.map_comp τ σ p.1) (H₀.map_comp τ σ p.2) }
  let P : CohomologyCupPairing H₁ H₁ H₃ :=
    { cup := fun K _ _ ↦
        { toFun := fun x ↦ (AddMonoidHom.inl (H₂.obj K) (H₀.obj K)).comp
            ((milnorKModCup ℚ 1 1 2).cup K x)
          map_zero' := by
            ext y
            · change (milnorKModCup ℚ 1 1 2).cup K 0 y = 0
              rw [map_zero, AddMonoidHom.zero_apply]
            · rfl
          map_add' := fun x₁ x₂ ↦ by
            ext y
            · change (milnorKModCup ℚ 1 1 2).cup K (x₁ + x₂) y =
                (milnorKModCup ℚ 1 1 2).cup K x₁ y + (milnorKModCup ℚ 1 1 2).cup K x₂ y
              rw [map_add, AddMonoidHom.add_apply]
            · exact (add_zero 0).symm }
      map_cup := fun σ x y ↦ Prod.ext ((milnorKModCup ℚ 1 1 2).map_cup σ x y)
        (map_zero (H₀.map σ)).symm }
  let T : PointedFieldFunctor.{0, 0} ℚ :=
    { obj := fun K _ _ ↦ H₀.obj K
      triv := fun _ _ _ ↦ 0
      map := fun σ ↦ H₀.map σ
      map_triv := fun σ ↦ map_zero _
      map_id := fun K _ _ ↦ H₀.map_id K
      map_comp := fun τ σ ↦ H₀.map_comp τ σ }
  let α : normalizedInvariants T H₃ :=
    ⟨{ eval := fun _ _ _ z ↦ (0, z)
       map_eval := fun σ z ↦ Prod.ext (map_zero (H₂.map σ)).symm rfl }, rfl⟩
  let u := MilnorKTheory.toMilnorKGroupMod ℚ 1 2 (MilnorKTheory.symbol₁ (-1 : ℚˣ))
  let one0 : MilnorKTheory.MilnorKGroupMod ℚ 0 2 :=
    (MilnorKTheory.milnorKGroupModZeroAddEquiv ℚ 2).symm (1 : ZMod 2)
  have hone0 : one0 ≠ 0 := fun h ↦ by
    have h1 := congrArg (MilnorKTheory.milnorKGroupModZeroAddEquiv ℚ 2) h
    rw [AddEquiv.apply_symm_apply, map_zero] at h1
    exact one_ne_zero h1
  refine ⟨T, H₁, H₁, H₃, P, α, ?_, ?_, ?_⟩
  · refine ⟨u, u, fun h0 ↦ milnorKModCup_rat_one_one_two_ne_zero (congrArg Prod.fst h0)⟩
  · intro h0
    exact hone0 (congrArg (fun γ : normalizedInvariants T H₃ ↦ (γ.1.eval ℚ one0).2) h0)
  · intro hsdec
    have hle : localCupSubgroup T P ℚ one0 ≤ (AddMonoidHom.snd (H₂.obj ℚ) (H₀.obj ℚ)).ker := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨_, _, rfl⟩
      rfl
    exact hone0 (hle (hsdec ℚ one0))

end CanonicalInstantiations

end AlgebraicGeometry
