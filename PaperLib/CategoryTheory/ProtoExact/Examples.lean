module

public import PaperLib.CategoryTheory.Presentable.Algebraic
public import PaperLib.CategoryTheory.ProtoExact.Basic
public import TauCeti.CategoryTheory.Category.Pointed.Limits
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.Bicartesian

/-!
# Canonical Proto-Exact Categories: Pointed Sets, Quillen Exact Categories, and Separation

This module constructs the canonical examples of Dyckerhoff–Kapranov proto-exact categories
(*Higher Segal Spaces*, Lecture Notes in Mathematics, vol. 2244, Springer, 2019, Examples 2.4.3 and
2.4.4) and establishes strict separation between proto-exact categories and Quillen exact
categories under standard Lean axioms:

1. **Pointed sets `Pointed.{u}` and finite pointed sets**:
   - Zero object (`Pointed.instHasZeroObject`) and zero morphisms (`Pointed.instHasZeroMorphisms`)
     on `Pointed.{u}`.
   - Pointed inflations `Pointed.protoInflations` (injective pointed maps) and pointed deflations
     `Pointed.protoDeflations` (surjective pointed maps that are injective outside the basepoint
     fiber $p^{-1}(\{z_0\})$).
   - `Pointed.protoExactStructure`: the Dyckerhoff–Kapranov proto-exact structure on `Pointed.{u}`,
     together with explicit set-theoretic characterizations of admissible bi-Cartesian squares and
     admissible conflations, and its restriction `Pointed.finProtoExactStructure` to the full
     subcategory `(isFinitelyPresentable.{u} Pointed.{u}).FullSubcategory` of finite pointed sets
     (identified via `Pointed.equivUnderPUnit` and `Pointed.isFinitelyPresentable_iff_finite`).
2. **Quillen exact and abelian categories**:
   - `TauCeti.ExactStructure.toProtoExactStructure`: every Quillen exact structure `E` on an
     additive category induces a canonical proto-exact structure whose inflations, deflations, and
     admissible conflations coincide with those of `E`.
   - `CategoryTheory.ProtoExactStructure.abelian`: every abelian category `A` carries a canonical
     proto-exact structure whose inflations are `Mono`, whose deflations are `Epi`, and whose
     admissible conflations are short exact sequences.
3. **Non-additive separation**:
   - Direct proof via Hom-set cardinalities (`|End(S⁰)| = 2`, `|Hom(S⁰, W₃)| = 3`) that neither
     `Pointed.{u}` nor `(isFinitelyPresentable.{u} Pointed.{u}).FullSubcategory` admits a
     `Preadditive` structure, rigorously separating proto-exact categories from Quillen exact
     categories.

## Main declarations

- `Pointed.instHasZeroObject`, `Pointed.instHasZeroMorphisms`: canonical pointed-category instances
  on `Pointed.{u}`.
- `Pointed.protoInflations`, `Pointed.protoDeflations`, `Pointed.protoExactStructure`: the
  Dyckerhoff–Kapranov proto-exact structure on `Pointed.{u}`.
- `Pointed.protoExactStructure_isConflation_iff`: explicit exactness characterization
  ($i$ injective, $p$ surjective and injective outside $p^{-1}(\{z_0\})$, and
  $\mathrm{im}(i) = p^{-1}(\{z_0\})$).
- `Pointed.finProtoExactStructure`: restricted proto-exact structure on the full subcategory of
  finitely presentable (equivalently finite) pointed sets.
- `TauCeti.ExactStructure.toProtoExactStructure`,
  `TauCeti.ExactStructure.toProtoExactStructure_isConflation_iff`: canonical forgetful construction
  from Quillen exact structures to proto-exact structures.
- `CategoryTheory.ProtoExactStructure.abelian`,
  `CategoryTheory.ProtoExactStructure.abelian_isConflation_iff`: canonical proto-exact structure on
  an abelian category.
- `Pointed.not_nonempty_preadditive`, `Pointed.isEmpty_preadditive_finFullSubcategory`,
  `CategoryTheory.ProtoExactStructure.exists_nonPreadditive_locallyFinitelyPresentable`: strict
  non-preadditive separation witnesses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

universe v u

/-! ### 1. Proto-exact structure on pointed sets `Pointed.{u}` and finite pointed sets -/

namespace Pointed

/-- Every one-element pointed type `Pointed.of PUnit.unit` is a zero object of `Pointed.{u}`. -/
theorem isZero_of_punit : IsZero (Pointed.of PUnit.unit.{u + 1}) where
  unique_to Y := ⟨⟨⟨⟨fun _ ↦ Y.point, rfl⟩⟩, fun f ↦ Hom.ext (funext fun ⟨⟩ ↦ f.map_point)⟩⟩
  unique_from _ := ⟨⟨⟨⟨fun _ ↦ PUnit.unit, rfl⟩⟩, fun _ ↦ Hom.ext (funext fun _ ↦ rfl)⟩⟩

/-- A pointed set `Z : Pointed.{u}` is a zero object if and only if its underlying type is a
subsingleton. -/
@[simp, grind =]
theorem isZero_iff_subsingleton (Z : Pointed.{u}) : IsZero Z ↔ Subsingleton Z := by
  refine ⟨fun hZ ↦ ⟨fun z₁ z₂ ↦ ?_⟩, fun _ ↦ ?_⟩
  · let B : Pointed.{u} := Pointed.of (ULift.up false : ULift.{u} Bool)
    let f₁ : B ⟶ Z := ⟨fun b ↦ if b.down then z₁ else Z.point, rfl⟩
    let f₂ : B ⟶ Z := ⟨fun b ↦ if b.down then z₂ else Z.point, rfl⟩
    simpa [f₁, f₂] using
      congrArg (fun k : B ⟶ Z ↦ k.toFun (ULift.up true)) (hZ.eq_of_tgt f₁ f₂)
  · exact
      { unique_to := fun Y ↦ ⟨⟨⟨⟨fun _ ↦ Y.point, rfl⟩⟩, fun f ↦
          Hom.ext (funext fun z ↦ by
            change f.toFun z = Y.point
            rw [Subsingleton.elim z Z.point, f.map_point])⟩⟩
        unique_from := fun X ↦ ⟨⟨⟨⟨fun _ ↦ Z.point, rfl⟩⟩, fun f ↦
          Hom.ext (funext fun x ↦ Subsingleton.elim (f.toFun x) Z.point)⟩⟩ }

/-- The category `Pointed.{u}` of pointed sets has a zero object. -/
scoped instance instHasZeroObject : HasZeroObject Pointed.{u} :=
  ⟨⟨Pointed.of PUnit.unit.{u + 1}, isZero_of_punit⟩⟩

/-- Zero morphisms in `Pointed.{u}` send every element to the codomain basepoint. -/
scoped instance instHasZeroMorphisms : HasZeroMorphisms Pointed.{u} where
  zero _ Y := ⟨fun _ ↦ Y.point, rfl⟩
  zero_comp _ {_ _} f := Hom.ext (funext fun _ ↦ f.map_point)
  comp_zero _ _ := rfl

@[simp, grind =]
theorem zero_toFun (X Y : Pointed.{u}) (x : X) : (0 : X ⟶ Y).toFun x = Y.point :=
  rfl

/-- **Pointed inflations** $\mathfrak{M}_\bullet$: morphisms in `Pointed.{u}` whose underlying
function is injective. -/
def protoInflations : MorphismProperty Pointed.{u} :=
  fun _ _ i ↦ Function.Injective i.toFun

theorem protoInflations_def :
    protoInflations.{u} = fun _ _ i ↦ Function.Injective i.toFun :=
  rfl

@[simp, grind =]
theorem protoInflations_iff {X Y : Pointed.{u}} (i : X ⟶ Y) :
    protoInflations i ↔ Function.Injective i.toFun :=
  Iff.rfl

/-- **Pointed deflations** $\mathfrak{E}_\bullet$: morphisms `p : Y ⟶ Z` in `Pointed.{u}` whose
underlying function is surjective and injective outside the kernel fiber $p^{-1}(\{z_0\})$. -/
def protoDeflations : MorphismProperty Pointed.{u} :=
  fun Y Z p ↦ Function.Surjective p.toFun ∧
    ∀ ⦃y₁ y₂ : Y⦄, p.toFun y₁ = p.toFun y₂ → p.toFun y₁ ≠ Z.point → y₁ = y₂

theorem protoDeflations_def :
    protoDeflations.{u} =
      (fun (Y Z : Pointed.{u}) (p : Y ⟶ Z) ↦ Function.Surjective p.toFun ∧
        ∀ ⦃y₁ y₂ : Y⦄, p.toFun y₁ = p.toFun y₂ → p.toFun y₁ ≠ Z.point → y₁ = y₂) :=
  rfl

@[simp, grind =]
theorem protoDeflations_iff {Y Z : Pointed.{u}} (p : Y ⟶ Z) :
    protoDeflations p ↔ Function.Surjective p.toFun ∧
      ∀ ⦃y₁ y₂ : Y⦄, p.toFun y₁ = p.toFun y₂ → p.toFun y₁ ≠ Z.point → y₁ = y₂ :=
  Iff.rfl

/-- `Pointed.protoInflations` is closed under composition. -/
instance instIsStableUnderCompositionProtoInflations :
    protoInflations.{u}.IsStableUnderComposition where
  comp_mem _ _ hf hg := hg.comp hf

/-- `Pointed.protoDeflations` is closed under composition. -/
instance instIsStableUnderCompositionProtoDeflations :
    protoDeflations.{u}.IsStableUnderComposition where
  comp_mem {X Y Z} f g hf hg := by
    refine ⟨hg.1.comp hf.1, fun x₁ x₂ hgx hne ↦ ?_⟩
    have hfy₁ : f.toFun x₁ ≠ Y.point := fun h0 ↦ hne (by dsimp; rw [h0, g.map_point])
    exact hf.2 (hg.2 hgx hne) hfy₁

private lemma isIso_iff_bijective_toFun {X Y : Pointed.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.toFun := by
  refine ⟨fun _ ↦ (CategoryTheory.isIso_iff_bijective ((forget Pointed.{u}).map f)).mp
    inferInstance, fun hbij ↦ ?_⟩
  exact (Iso.mk (Equiv.ofBijective f.toFun hbij) f.map_point).isIso_hom

/-- Explicit pullback characterization for commutative squares in `Pointed.{u}` with injective
horizontal maps: `i ≫ j' = j ≫ i'` is a pullback square in `Pointed.{u}` if and only if every
`n : N` with `j'(n) ∈ Set.range i'` lies in `Set.range i`. -/
theorem isPullback_proto_iff {M N M' N' : Pointed.{u}}
    {i : M ⟶ N} {j : M ⟶ M'} {j' : N ⟶ N'} {i' : M' ⟶ N'}
    (hi : protoInflations i) (hi' : protoInflations i') :
    IsPullback i j j' i' ↔
      i ≫ j' = j ≫ i' ∧ ∀ n : N, j'.toFun n ∈ Set.range i'.toFun → n ∈ Set.range i.toFun := by
  refine ⟨fun hpb ↦ ⟨hpb.w, fun n ⟨m', hm'⟩ ↦ ?_⟩, fun ⟨hw, hrange⟩ ↦ ?_⟩
  · let B : Pointed.{u} := Pointed.of (ULift.up false : ULift.{u} Bool)
    let a : B ⟶ N := ⟨fun b ↦ if b.down then n else N.point, rfl⟩
    let c : B ⟶ M' := ⟨fun b ↦ if b.down then m' else M'.point, rfl⟩
    have hac : a ≫ j' = c ≫ i' := by
      apply Hom.ext
      funext ⟨b⟩
      cases b
      · exact j'.map_point.trans i'.map_point.symm
      · exact hm'.symm
    obtain ⟨l, hl₁, _⟩ := hpb.exists_lift a c hac
    exact ⟨l.toFun (ULift.up true),
      congrArg (fun k : B ⟶ N ↦ k.toFun (ULift.up true)) hl₁⟩
  · classical
    refine IsPullback.mk' hw (fun T φ φ' h₁ _ ↦ Hom.ext (funext fun t ↦ hi
      (congrArg (fun k : T ⟶ N ↦ k.toFun t) h₁))) (fun T a b hab ↦ ?_)
    have hmem (t : T) : a.toFun t ∈ Set.range i.toFun :=
      hrange (a.toFun t) ⟨b.toFun t,
        (congrArg (fun k : T ⟶ N' ↦ k.toFun t) hab).symm⟩
    let lFun (t : T) : M := (hmem t).choose
    have hlFun (t : T) : i.toFun (lFun t) = a.toFun t := (hmem t).choose_spec
    have hl_pt : lFun T.point = M.point :=
      hi ((hlFun T.point).trans (a.map_point.trans i.map_point.symm))
    refine ⟨⟨lFun, hl_pt⟩, Hom.ext (funext hlFun), Hom.ext (funext fun t ↦ hi' ?_)⟩
    calc
      i'.toFun (j.toFun (lFun t)) = j'.toFun (i.toFun (lFun t)) :=
        (congrArg (fun k : M ⟶ N' ↦ k.toFun (lFun t)) hw).symm
      _ = j'.toFun (a.toFun t) := by rw [hlFun t]
      _ = i'.toFun (b.toFun t) := congrArg (fun k : T ⟶ N' ↦ k.toFun t) hab

private def protoPullbackObj {M' N N' : Pointed.{u}} (i' : M' ⟶ N') (j' : N ⟶ N') :
    Pointed.{u} :=
  ⟨{ p : N × M' // j'.toFun p.1 = i'.toFun p.2 },
    ⟨(N.point, M'.point), j'.map_point.trans i'.map_point.symm⟩⟩

private theorem exists_protoPullback {M' N N' : Pointed.{u}} (i' : M' ⟶ N') (j' : N ⟶ N')
    (hi' : protoInflations i') (hj' : protoDeflations j') :
    ∃ (M : Pointed.{u}) (i : M ⟶ N) (j : M ⟶ M'),
      protoInflations i ∧ protoDeflations j ∧ IsPullback i j j' i' := by
  let M := protoPullbackObj i' j'
  let i : M ⟶ N := ⟨fun p ↦ p.1.1, rfl⟩
  let j : M ⟶ M' := ⟨fun p ↦ p.1.2, rfl⟩
  have hi : protoInflations i := fun p₁ p₂ hp ↦ by
    apply Subtype.ext
    apply Prod.ext hp
    exact hi' (p₁.2.symm.trans ((congrArg j'.toFun hp).trans p₂.2))
  have hj : protoDeflations j := by
    refine ⟨fun m' ↦ ?_, fun p₁ p₂ hp hne ↦ ?_⟩
    · obtain ⟨n, hn⟩ := hj'.1 (i'.toFun m')
      exact ⟨⟨(n, m'), hn⟩, rfl⟩
    · apply Subtype.ext
      refine Prod.ext ?_ hp
      have hij : j'.toFun p₁.1.1 = j'.toFun p₂.1.1 :=
        p₁.2.trans ((congrArg i'.toFun hp).trans p₂.2.symm)
      have hne' : j'.toFun p₁.1.1 ≠ N'.point := by
        rw [p₁.2]
        intro h0
        exact hne (hi' (h0.trans i'.map_point.symm))
      exact hj'.2 hij hne'
  have hw : i ≫ j' = j ≫ i' := Hom.ext (funext fun p ↦ p.2)
  have hpb : IsPullback i j j' i' :=
    (isPullback_proto_iff hi hi').mpr ⟨hw, fun n ⟨m', hm'⟩ ↦ ⟨⟨(n, m'), hm'.symm⟩, rfl⟩⟩
  exact ⟨M, i, j, hi, hj, hpb⟩

private def protoPushoutObj {M N M' : Pointed.{u}} (i : M ⟶ N) (_j : M ⟶ M') : Pointed.{u} :=
  ⟨M' ⊕ { n : N // ¬ ∃ m : M, i.toFun m = n }, Sum.inl M'.point⟩

private noncomputable def protoPushoutInlFun {M N M' : Pointed.{u}} (i : M ⟶ N) (j : M ⟶ M')
    (n : N) : M' ⊕ { n : N // ¬ ∃ m : M, i.toFun m = n } :=
  @dite _ (∃ m : M, i.toFun m = n) (Classical.propDecidable _)
    (fun hn ↦ Sum.inl (j.toFun hn.choose))
    (fun hn ↦ Sum.inr ⟨n, hn⟩)

private lemma protoPushoutInlFun_of_mem {M N M' : Pointed.{u}} (i : M ⟶ N) (j : M ⟶ M')
    (hi : protoInflations i) (m : M) :
    protoPushoutInlFun i j (i.toFun m) = Sum.inl (j.toFun m) := by
  have hmem : ∃ m₀ : M, i.toFun m₀ = i.toFun m := ⟨m, rfl⟩
  have hd : protoPushoutInlFun i j (i.toFun m) = Sum.inl (j.toFun hmem.choose) :=
    dite_eq_left_of_eq_true (eq_true hmem)
  exact hd.trans (congrArg (fun x ↦ Sum.inl (j.toFun x)) (hi hmem.choose_spec))

private lemma protoPushoutInlFun_of_notMem {M N M' : Pointed.{u}} (i : M ⟶ N) (j : M ⟶ M')
    {n : N} (hn : ¬ ∃ m : M, i.toFun m = n) :
    protoPushoutInlFun i j n = Sum.inr ⟨n, hn⟩ :=
  dite_eq_right_of_eq_false (eq_false hn)

private noncomputable def protoPushoutInl {M N M' : Pointed.{u}} (i : M ⟶ N) (j : M ⟶ M')
    (hi : protoInflations i) : N ⟶ protoPushoutObj i j where
  toFun := protoPushoutInlFun i j
  map_point := by
    change protoPushoutInlFun i j N.point = Sum.inl M'.point
    rw [← i.map_point, protoPushoutInlFun_of_mem i j hi M.point, j.map_point]

private def protoPushoutInr {M N M' : Pointed.{u}} (i : M ⟶ N) (j : M ⟶ M') :
    M' ⟶ protoPushoutObj i j where
  toFun := Sum.inl
  map_point := rfl

private lemma protoPushoutInl_of_mem_range {M N M' : Pointed.{u}} {i : M ⟶ N} {j : M ⟶ M'}
    (hi : protoInflations i) (m : M) :
    (protoPushoutInl i j hi).toFun (i.toFun m) = Sum.inl (j.toFun m) :=
  protoPushoutInlFun_of_mem i j hi m

private lemma protoPushoutInl_of_notMem_range {M N M' : Pointed.{u}} {i : M ⟶ N} {j : M ⟶ M'}
    (hi : protoInflations i) {n : N} (hn : ¬ ∃ m : M, i.toFun m = n) :
    (protoPushoutInl i j hi).toFun n = Sum.inr ⟨n, hn⟩ :=
  protoPushoutInlFun_of_notMem i j hn

private lemma isPushout_protoPushout {M N M' : Pointed.{u}} {i : M ⟶ N} {j : M ⟶ M'}
    (hi : protoInflations i) :
    IsPushout i j (protoPushoutInl i j hi) (protoPushoutInr i j) := by
  have hw : i ≫ protoPushoutInl i j hi = j ≫ protoPushoutInr i j :=
    Hom.ext (funext fun m ↦ protoPushoutInl_of_mem_range hi m)
  refine IsPushout.mk' hw (fun T φ φ' h₁ h₂ ↦ ?_) (fun T a b hab ↦ ?_)
  · apply Hom.ext
    funext q
    rcases q with m' | ⟨n, hn⟩
    · exact congrArg (fun k : M' ⟶ T ↦ k.toFun m') h₂
    · have hval := congrArg (fun k : N ⟶ T ↦ k.toFun n) h₁
      dsimp at hval
      rwa [protoPushoutInl_of_notMem_range hi hn] at hval
  · refine ⟨⟨fun q ↦ Sum.elim b.toFun (fun n ↦ a.toFun n.1) q, b.map_point⟩, ?_, Hom.ext rfl⟩
    apply Hom.ext
    funext n
    by_cases hn : ∃ m : M, i.toFun m = n
    · rcases hn with ⟨m, rfl⟩
      dsimp
      rw [protoPushoutInl_of_mem_range hi m]
      exact (congrArg (fun k : M ⟶ T ↦ k.toFun m) hab).symm
    · dsimp
      rw [protoPushoutInl_of_notMem_range hi hn]
      rfl

private lemma protoDeflations_protoPushoutInl {M N M' : Pointed.{u}} {i : M ⟶ N} {j : M ⟶ M'}
    (hi : protoInflations i) (hj : protoDeflations j) :
    protoDeflations (protoPushoutInl i j hi) := by
  refine ⟨fun q ↦ ?_, fun n₁ n₂ heq hne ↦ ?_⟩
  · rcases q with m' | ⟨n, hn⟩
    · obtain ⟨m, rfl⟩ := hj.1 m'
      exact ⟨i.toFun m, protoPushoutInl_of_mem_range hi m⟩
    · exact ⟨n, protoPushoutInl_of_notMem_range hi hn⟩
  · by_cases hn₁ : ∃ m : M, i.toFun m = n₁
    · rcases hn₁ with ⟨m₁, rfl⟩
      rw [protoPushoutInl_of_mem_range hi m₁] at heq hne
      have hjm₁ : j.toFun m₁ ≠ M'.point := fun h0 ↦ hne (congrArg Sum.inl h0)
      by_cases hn₂ : ∃ m : M, i.toFun m = n₂
      · rcases hn₂ with ⟨m₂, rfl⟩
        rw [protoPushoutInl_of_mem_range hi m₂] at heq
        exact congrArg i.toFun (hj.2 (Sum.inl.inj heq) hjm₁)
      · rw [protoPushoutInl_of_notMem_range hi hn₂] at heq
        exact False.elim (Sum.inl_ne_inr heq)
    · rw [protoPushoutInl_of_notMem_range hi hn₁] at heq
      by_cases hn₂ : ∃ m : M, i.toFun m = n₂
      · rcases hn₂ with ⟨m₂, rfl⟩
        rw [protoPushoutInl_of_mem_range hi m₂] at heq
        exact False.elim (Sum.inr_ne_inl heq)
      · rw [protoPushoutInl_of_notMem_range hi hn₂] at heq
        exact congrArg Subtype.val (Sum.inr.inj heq)

private lemma isPullback_protoPushout {M N M' : Pointed.{u}} {i : M ⟶ N} {j : M ⟶ M'}
    (hi : protoInflations i) :
    IsPullback i j (protoPushoutInl i j hi) (protoPushoutInr i j) := by
  have hi' : protoInflations (protoPushoutInr i j) := Sum.inl_injective
  refine (isPullback_proto_iff hi hi').mpr
    ⟨Hom.ext (funext fun m ↦ protoPushoutInl_of_mem_range hi m), fun n ⟨m', hm'⟩ ↦ ?_⟩
  by_contra hn
  rw [protoPushoutInl_of_notMem_range hi hn] at hm'
  exact Sum.inl_ne_inr hm'

private theorem exists_protoPushout {M N M' : Pointed.{u}} (i : M ⟶ N) (j : M ⟶ M')
    (hi : protoInflations i) (hj : protoDeflations j) :
    ∃ (N' : Pointed.{u}) (j' : N ⟶ N') (i' : M' ⟶ N'),
      protoInflations i' ∧ protoDeflations j' ∧ IsPushout i j j' i' :=
  ⟨protoPushoutObj i j, protoPushoutInl i j hi, protoPushoutInr i j,
    Sum.inl_injective, protoDeflations_protoPushoutInl hi hj, isPushout_protoPushout hi⟩

/-- **Dyckerhoff–Kapranov proto-exact structure on pointed sets `Pointed.{u}`**, with injective
pointed maps as inflations and surjective subset-collapsing pointed maps as deflations. -/
noncomputable def protoExactStructure : ProtoExactStructure Pointed.{u} where
  inflations := protoInflations
  deflations := protoDeflations
  zero_to_mem_inflations {Z _} _ hZ := by
    have _ : Subsingleton Z := (isZero_iff_subsingleton Z).mp hZ
    exact fun z₁ z₂ _ ↦ Subsingleton.elim z₁ z₂
  to_zero_mem_deflations {M Z} f hZ := by
    have _ : Subsingleton Z := (isZero_iff_subsingleton Z).mp hZ
    exact ⟨fun z ↦ ⟨M.point, Subsingleton.elim _ z⟩,
      fun _ _ _ hne ↦ absurd (Subsingleton.elim _ Z.point) hne⟩
  of_isIso_mem_inflations f _ := by
    exact ((isIso_iff_bijective_toFun f).mp inferInstance).1
  of_isIso_mem_deflations f _ := by
    obtain ⟨hinj, hsurj⟩ := (isIso_iff_bijective_toFun f).mp inferInstance
    exact ⟨hsurj, fun _ _ heq _ ↦ hinj heq⟩
  isPullback_iff_isPushout {M N M' N' i j j' i'} hi hi' hj hj' := by
    let Q := protoPushoutObj i j
    let j'₀ := protoPushoutInl i j hi
    let i'₀ := protoPushoutInr i j
    have hpo₀ : IsPushout i j j'₀ i'₀ := isPushout_protoPushout hi
    have hpb₀ : IsPullback i j j'₀ i'₀ := isPullback_protoPushout hi
    have hj'₀ : protoDeflations j'₀ := protoDeflations_protoPushoutInl hi hj
    refine ⟨fun hpb ↦ ?_, fun hpo ↦ ?_⟩
    · obtain ⟨hw, hrange⟩ := (isPullback_proto_iff hi hi').mp hpb
      let φ : Q ⟶ N' := hpo₀.desc j' i' hw
      have hφ_inl : j'₀ ≫ φ = j' := hpo₀.inl_desc j' i' hw
      have hφ_inr : i'₀ ≫ φ = i' := hpo₀.inr_desc j' i' hw
      have hφ_surj : Function.Surjective φ.toFun := fun n' ↦ by
        obtain ⟨n, rfl⟩ := hj'.1 n'
        exact ⟨j'₀.toFun n, congrArg (fun k : N ⟶ N' ↦ k.toFun n) hφ_inl⟩
      have hφ_inj : Function.Injective φ.toFun := fun q₁ q₂ hφeq ↦ by
        obtain ⟨n₁, rfl⟩ := hj'₀.1 q₁
        obtain ⟨n₂, rfl⟩ := hj'₀.1 q₂
        have hj'eq : j'.toFun n₁ = j'.toFun n₂ := by
          have h1 := congrArg (fun k : N ⟶ N' ↦ k.toFun n₁) hφ_inl
          have h2 := congrArg (fun k : N ⟶ N' ↦ k.toFun n₂) hφ_inl
          dsimp at h1 h2
          exact h1.symm.trans (hφeq.trans h2)
        by_cases h0 : j'.toFun n₁ = N'.point
        · obtain ⟨m₁, rfl⟩ := hrange n₁ ⟨M'.point, i'.map_point.trans h0.symm⟩
          obtain ⟨m₂, rfl⟩ := hrange n₂ ⟨M'.point, i'.map_point.trans (hj'eq.symm.trans h0).symm⟩
          have hjm₁ : j.toFun m₁ = M'.point := hi' <| by
            calc
              i'.toFun (j.toFun m₁) = j'.toFun (i.toFun m₁) :=
                (congrArg (fun k : M ⟶ N' ↦ k.toFun m₁) hw).symm
              _ = N'.point := h0
              _ = i'.toFun M'.point := i'.map_point.symm
          have hjm₂ : j.toFun m₂ = M'.point := hi' <| by
            calc
              i'.toFun (j.toFun m₂) = j'.toFun (i.toFun m₂) :=
                (congrArg (fun k : M ⟶ N' ↦ k.toFun m₂) hw).symm
              _ = N'.point := hj'eq.symm.trans h0
              _ = i'.toFun M'.point := i'.map_point.symm
          change (protoPushoutInl i j hi).toFun (i.toFun m₁) =
            (protoPushoutInl i j hi).toFun (i.toFun m₂)
          rw [protoPushoutInl_of_mem_range hi m₁, protoPushoutInl_of_mem_range hi m₂, hjm₁, hjm₂]
        · rw [hj'.2 hj'eq h0]
      have _ : IsIso φ := (isIso_iff_bijective_toFun φ).mpr ⟨hφ_inj, hφ_surj⟩
      exact hpo₀.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso φ)
        (by simp) (by simp) (by simpa using hφ_inl) (by simpa using hφ_inr)
    · let e : Q ≅ N' := hpo₀.isoIsPushout N M' hpo
      exact hpb₀.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
        (by simp) (by simp) (by simp [e]) (by simp [e])
  exists_isPullback i' j' hi' hj' := by exact exists_protoPullback i' j' hi' hj'
  exists_isPushout i j hi hj := by exact exists_protoPushout i j hi hj

@[simp, grind =]
theorem protoExactStructure_inflations :
    protoExactStructure.{u}.inflations = protoInflations.{u} :=
  rfl

@[simp, grind =]
theorem protoExactStructure_deflations :
    protoExactStructure.{u}.deflations = protoDeflations.{u} :=
  rfl

theorem protoExactStructure_isInflation_iff {X Y : Pointed.{u}} (i : X ⟶ Y) :
    protoExactStructure.IsInflation i ↔ Function.Injective i.toFun :=
  Iff.rfl

theorem protoExactStructure_isDeflation_iff {Y Z : Pointed.{u}} (p : Y ⟶ Z) :
    protoExactStructure.IsDeflation p ↔
      Function.Surjective p.toFun ∧
        ∀ ⦃y₁ y₂ : Y⦄, p.toFun y₁ = p.toFun y₂ → p.toFun y₁ ≠ Z.point → y₁ = y₂ :=
  Iff.rfl

/-- Explicit set-theoretic characterization of admissible conflations in
`Pointed.protoExactStructure`: `X ⟶ Y ⟶ Z` is an admissible conflation if and only if `i` is
injective, `p` is surjective and injective outside $p^{-1}(\{z_0\})$, and
$\mathrm{im}(i) = p^{-1}(\{z_0\})$. -/
theorem protoExactStructure_isConflation_iff {X Y Z : Pointed.{u}} (i : X ⟶ Y) (p : Y ⟶ Z) :
    protoExactStructure.IsConflation i p ↔
      Function.Injective i.toFun ∧
      Function.Surjective p.toFun ∧
      (∀ ⦃y₁ y₂ : Y⦄, p.toFun y₁ = p.toFun y₂ → p.toFun y₁ ≠ Z.point → y₁ = y₂) ∧
      Set.range i.toFun = { y : Y | p.toFun y = Z.point } := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hsurj, hinjOut, hexact⟩ ↦ ?_⟩
  · have hi : protoInflations i := h.isInflation
    have hp : protoDeflations p := h.isDeflation
    have h0 : protoInflations (0 : (0 : Pointed.{u}) ⟶ Z) :=
      protoExactStructure.zero_isInflation Z
    obtain ⟨hw, hrange⟩ := (isPullback_proto_iff hi h0).mp h.isPullback
    refine ⟨hi, hp.1, hp.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact congrArg (fun k : X ⟶ Z ↦ k.toFun x) hw
    · intro y hy
      exact hrange y ⟨(0 : Pointed.{u}).point, hy.symm⟩
  · have hi' : protoExactStructure.IsInflation i := hi
    have hp' : protoExactStructure.IsDeflation p := ⟨hsurj, hinjOut⟩
    have h0 : protoInflations (0 : (0 : Pointed.{u}) ⟶ Z) :=
      protoExactStructure.zero_isInflation Z
    have hw : i ≫ p = (0 : X ⟶ 0) ≫ (0 : 0 ⟶ Z) := by
      apply Hom.ext
      funext x
      have hx : i.toFun x ∈ { y : Y | p.toFun y = Z.point } := hexact ▸ ⟨x, rfl⟩
      exact hx
    have hpb : IsPullback i (0 : X ⟶ 0) p (0 : 0 ⟶ Z) :=
      (isPullback_proto_iff hi h0).mpr ⟨hw, fun y ⟨_, hy⟩ ↦ by
        rw [hexact]
        exact hy.symm⟩
    exact protoExactStructure.isConflation_of_isPullback hi' hp' hpb

/-- Concrete non-degenerate conflation witness in `Pointed.{u}`: the inclusion of a two-element
pointed set into a three-element pointed set followed by collapsing the image to the basepoint. -/
theorem exists_nontrivial_isConflation :
    ∃ (X Y Z : Pointed.{u}) (i : X ⟶ Y) (p : Y ⟶ Z),
      Nontrivial X ∧ Nontrivial Y ∧ Nontrivial Z ∧ ¬ IsIso i ∧ ¬ IsIso p ∧
      protoExactStructure.IsConflation i p := by
  let X : Pointed.{u} := Pointed.of (ULift.up false : ULift.{u} Bool)
  let Y : Pointed.{u} := Pointed.of (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3))
  let Z : Pointed.{u} := Pointed.of (ULift.up false : ULift.{u} Bool)
  let i : X ⟶ Y := ⟨fun b ↦ ULift.up (if b.down then 1 else 0), rfl⟩
  let p : Y ⟶ Z := ⟨fun y ↦ ULift.up (decide (y.down = 2)), rfl⟩
  have hX : Nontrivial X :=
    ⟨ULift.up false, ULift.up true, fun h ↦ Bool.noConfusion (ULift.up.inj h)⟩
  have hY : Nontrivial Y := ⟨ULift.up 0, ULift.up 1, fun h ↦ by cases ULift.up.inj h⟩
  have hZ : Nontrivial Z := hX
  have hni : ¬ IsIso i := fun hiso ↦ by
    obtain ⟨_, hsurj⟩ := (isIso_iff_bijective_toFun i).mp hiso
    obtain ⟨⟨b⟩, hb⟩ := hsurj (ULift.up 2)
    cases b <;> cases ULift.up.inj hb
  have hnp : ¬ IsIso p := fun hiso ↦ by
    obtain ⟨hinj, _⟩ := (isIso_iff_bijective_toFun p).mp hiso
    have heq : p.toFun (ULift.up 0) = p.toFun (ULift.up 1) := rfl
    cases ULift.up.inj (hinj heq)
  have hconf : protoExactStructure.IsConflation i p := by
    rw [protoExactStructure_isConflation_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨b₁⟩ ⟨b₂⟩ h
      cases b₁ <;> cases b₂ <;> first | rfl | cases ULift.up.inj h
    · rintro ⟨b⟩
      cases b
      · exact ⟨ULift.up 0, rfl⟩
      · exact ⟨ULift.up 2, rfl⟩
    · rintro ⟨y₁⟩ ⟨y₂⟩ heq hne
      fin_cases y₁ <;> fin_cases y₂ <;>
        first | rfl | exact absurd rfl hne | cases ULift.up.inj heq
    · ext ⟨y⟩
      fin_cases y
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨ULift.up false, rfl⟩⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨ULift.up true, rfl⟩⟩
      · refine ⟨fun hmem ↦ ?_, fun hy ↦ ?_⟩
        · rcases hmem with ⟨⟨b⟩, hb⟩
          cases b <;> cases ULift.up.inj hb
        · cases ULift.up.inj hy
  exact ⟨X, Y, Z, i, p, hX, hY, hZ, hni, hnp, hconf⟩

/-- The object property `ObjectProperty.isFinitelyPresentable.{u} Pointed.{u}` (equivalently finite
pointed sets) contains the zero object of `Pointed.{u}`. -/
scoped instance instContainsZeroIsFinitelyPresentable :
    (ObjectProperty.isFinitelyPresentable.{u} Pointed.{u}).ContainsZero := by
  refine ProtoExactStructure.containsZero_of_prop_zero _ ?_
  have _ : Subsingleton (0 : Pointed.{u}) := (isZero_iff_subsingleton _).mp (isZero_zero _)
  change IsFinitelyPresentable.{u} (0 : Pointed.{u})
  rw [isFinitelyPresentable_iff_finite]
  infer_instance

/-- **Restricted proto-exact structure on finite pointed sets**
`(ObjectProperty.isFinitelyPresentable.{u} Pointed.{u}).FullSubcategory`. -/
noncomputable def finProtoExactStructure :
    ProtoExactStructure (ObjectProperty.isFinitelyPresentable.{u} Pointed.{u}).FullSubcategory :=
  protoExactStructure.fullSubcategoryOfSubobjectQuotient
    (ObjectProperty.isFinitelyPresentable.{u} Pointed.{u})
    (fun {X Y} i hi hY ↦ by
      change IsFinitelyPresentable.{u} Y at hY
      change IsFinitelyPresentable.{u} X
      rw [isFinitelyPresentable_iff_finite] at hY ⊢
      exact Finite.of_injective i.toFun hi)
    (fun {X Y} p hp hX ↦ by
      change IsFinitelyPresentable.{u} X at hX
      change IsFinitelyPresentable.{u} Y
      rw [isFinitelyPresentable_iff_finite] at hX ⊢
      exact Finite.of_surjective p.toFun hp.1)

end Pointed

/-! ### 2. Canonical proto-exact structure of a Quillen exact or abelian category -/

namespace TauCeti.ExactStructure

section QuillenToProtoExact

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- **Every Quillen exact structure induces a Dyckerhoff–Kapranov proto-exact structure** with the
same inflations, deflations, and admissible conflations. -/
noncomputable def toProtoExactStructure (E : ExactStructure C) : ProtoExactStructure C where
  inflations := E.inflations
  deflations := E.deflations
  zero_to_mem_inflations {Z M} f hZ := by
    have hf : hZ.isoZero.hom ≫ (0 : (0 : C) ⟶ M) = f := hZ.eq_of_src _ _
    rw [← hf]
    exact MorphismProperty.RespectsIso.precomp E.inflations hZ.isoZero.hom (0 : (0 : C) ⟶ M)
      (E.toConflationClass.isInflation_f (E.conflation_zero_id M))
  to_zero_mem_deflations {M Z} f hZ := by
    have hf : (0 : M ⟶ (0 : C)) ≫ hZ.isoZero.inv = f := hZ.eq_of_tgt _ _
    rw [← hf]
    exact MorphismProperty.RespectsIso.postcomp E.deflations hZ.isoZero.inv (0 : M ⟶ (0 : C))
      (E.toConflationClass.isDeflation_g (E.conflation_id_zero M))
  of_isIso_mem_inflations f _ := by
    simpa using MorphismProperty.RespectsIso.postcomp E.inflations f (𝟙 _) (E.isInflation_id _)
  of_isIso_mem_deflations f _ := by
    simpa using MorphismProperty.RespectsIso.postcomp E.deflations f (𝟙 _) (E.isDeflation_id _)
  isPullback_iff_isPushout hi _ _ hj' :=
    ⟨E.isPushout_of_isPullback_of_isDeflation hj', E.isPullback_of_isPushout_of_isInflation hi⟩
  exists_isPullback {M' N N'} i' j' hi' hj' := by
    obtain ⟨Q', p', h0', hS'⟩ := (ConflationClass.isInflation_iff E.toConflationClass i').mp hi'
    have hpair' := E.isKernelCokernelPair _ hS'
    have hpj : E.IsDeflation (j' ≫ p') := E.isDeflation_comp j' p' hj'
      (E.toConflationClass.isDeflation_g hS')
    obtain ⟨M, i, h0, hSM⟩ := (ConflationClass.isDeflation_iff E.toConflationClass (j' ≫ p')).mp hpj
    have hpairM := E.isKernelCokernelPair _ hSM
    have hi_inf : E.IsInflation i := E.toConflationClass.isInflation_f hSM
    have hij0 : (i ≫ j') ≫ p' = 0 := by rw [Category.assoc, h0]
    let j : M ⟶ M' := hpair'.lift (i ≫ j') hij0
    have hw : i ≫ j' = j ≫ i' := (hpair'.lift_f (i ≫ j') hij0).symm
    have hpb : IsPullback i j j' i' := by
      refine IsPullback.mk' hw (fun T φ φ' h₁ _ ↦ ?_) (fun T a b hab ↦ ?_)
      · have _ : Mono i := hpairM.mono_f
        exact (cancel_mono i).mp h₁
      · have ha0 : a ≫ (j' ≫ p') = 0 := by
          rw [← Category.assoc, hab, Category.assoc, h0', comp_zero]
        let l : T ⟶ M := hpairM.lift a ha0
        have hl₁ : l ≫ i = a := hpairM.lift_f a ha0
        have hl₂ : l ≫ j = b := by
          have _ : Mono i' := hpair'.mono_f
          apply (cancel_mono i').mp
          rw [Category.assoc, ← hw, ← Category.assoc, hl₁, hab]
        exact ⟨l, hl₁, hl₂⟩
    have hj_def : E.IsDeflation j := E.isStableUnderBaseChange_deflations.of_isPullback hpb hj'
    exact ⟨M, i, j, hi_inf, hj_def, hpb⟩
  exists_isPushout {M N M'} i j hi hj := by
    obtain ⟨K, k, h0, hSK⟩ := (ConflationClass.isDeflation_iff E.toConflationClass j).mp hj
    have hpairK := E.isKernelCokernelPair _ hSK
    have hki : E.IsInflation (k ≫ i) := E.isInflation_comp k i
      (E.toConflationClass.isInflation_f hSK) hi
    obtain ⟨N', j', h0', hSN⟩ :=
      (ConflationClass.isInflation_iff E.toConflationClass (k ≫ i)).mp hki
    have hpairN := E.isKernelCokernelPair _ hSN
    have hj'_def : E.IsDeflation j' := E.toConflationClass.isDeflation_g hSN
    have hkj0 : k ≫ (i ≫ j') = 0 := by rw [← Category.assoc, h0']
    let i' : M' ⟶ N' := hpairK.desc (i ≫ j') hkj0
    have hw : i ≫ j' = j ≫ i' := (hpairK.g_desc (i ≫ j') hkj0).symm
    have hpo : IsPushout i j j' i' := by
      refine IsPushout.mk' hw (fun T φ φ' h₁ _ ↦ ?_) (fun T a b hab ↦ ?_)
      · have _ : Epi j' := hpairN.epi_g
        exact (cancel_epi j').mp h₁
      · have ha0 : (k ≫ i) ≫ a = 0 := by
          rw [Category.assoc, hab, ← Category.assoc, h0, zero_comp]
        let d : N' ⟶ T := hpairN.desc a ha0
        have hd₁ : j' ≫ d = a := hpairN.g_desc a ha0
        have hd₂ : i' ≫ d = b := by
          have _ : Epi j := hpairK.epi_g
          apply (cancel_epi j).mp
          rw [← Category.assoc, ← hw, Category.assoc, hd₁, hab]
        exact ⟨d, hd₁, hd₂⟩
    have hi'_inf : E.IsInflation i' :=
      E.isStableUnderCobaseChange_inflations.of_isPushout hpo.flip hi
    exact ⟨N', j', i', hi'_inf, hj'_def, hpo⟩

@[simp, grind =]
theorem toProtoExactStructure_inflations (E : ExactStructure C) :
    E.toProtoExactStructure.inflations = E.inflations :=
  rfl

@[simp, grind =]
theorem toProtoExactStructure_deflations (E : ExactStructure C) :
    E.toProtoExactStructure.deflations = E.deflations :=
  rfl

theorem toProtoExactStructure_isInflation_iff (E : ExactStructure C) {X Y : C} (i : X ⟶ Y) :
    E.toProtoExactStructure.IsInflation i ↔ E.IsInflation i :=
  Iff.rfl

theorem toProtoExactStructure_isDeflation_iff (E : ExactStructure C) {Y Z : C} (p : Y ⟶ Z) :
    E.toProtoExactStructure.IsDeflation p ↔ E.IsDeflation p :=
  Iff.rfl

/-- A composable pair `i : X ⟶ Y`, `p : Y ⟶ Z` is an admissible conflation in
`E.toProtoExactStructure` if and only if `i ≫ p = 0` and `ShortComplex.mk i p h0` is a conflation
of `E`. -/
theorem toProtoExactStructure_isConflation_iff (E : ExactStructure C) {X Y Z : C}
    (i : X ⟶ Y) (p : Y ⟶ Z) :
    E.toProtoExactStructure.IsConflation i p ↔
      ∃ (h0 : i ≫ p = 0), E.Conflation (ShortComplex.mk i p h0) := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, hS⟩ ↦ ?_⟩
  · exact ⟨h.comp_eq_zero,
      E.toConflationClass.conflation_of_isLimit_of_isDeflation h.isLimitKernelFork h.isDeflation⟩
  · have hpair := E.isKernelCokernelPair _ hS
    exact E.toProtoExactStructure.isConflation_of_isLimit_kernelFork
      (E.toConflationClass.isInflation_f hS) (E.toConflationClass.isDeflation_g hS)
      hpair.fIsKernel

end QuillenToProtoExact

end TauCeti.ExactStructure

namespace CategoryTheory.ProtoExactStructure

section Abelian

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- **Every abelian category `A` carries a canonical Dyckerhoff–Kapranov proto-exact structure**
obtained from its canonical Quillen exact structure `TauCeti.ExactStructure.abelian A`. -/
noncomputable def abelian : ProtoExactStructure A :=
  (TauCeti.ExactStructure.abelian A).toProtoExactStructure

variable {A}

/-- In `ProtoExactStructure.abelian A`, the inflations are precisely the monomorphisms. -/
theorem abelian_isInflation_iff {X Y : A} (i : X ⟶ Y) :
    (abelian A).IsInflation i ↔ Mono i :=
  TauCeti.ExactStructure.abelian_isInflation_iff i

/-- In `ProtoExactStructure.abelian A`, the deflations are precisely the epimorphisms. -/
theorem abelian_isDeflation_iff {Y Z : A} (p : Y ⟶ Z) :
    (abelian A).IsDeflation p ↔ Epi p :=
  TauCeti.ExactStructure.abelian_isDeflation_iff p

/-- In `ProtoExactStructure.abelian A`, the admissible conflations are precisely the short exact
sequences `X ⟶ Y ⟶ Z`. -/
theorem abelian_isConflation_iff {X Y Z : A} (i : X ⟶ Y) (p : Y ⟶ Z) :
    (abelian A).IsConflation i p ↔
      ∃ (h0 : i ≫ p = 0), (ShortComplex.mk i p h0).ShortExact := by
  rw [abelian, TauCeti.ExactStructure.toProtoExactStructure_isConflation_iff]
  refine exists_congr fun h0 ↦ TauCeti.ExactStructure.abelian_conflation (ShortComplex.mk i p h0)

end Abelian

end CategoryTheory.ProtoExactStructure

/-! ### 3. Non-preadditivity separation for `Pointed.{u}` and finite pointed sets -/

namespace Pointed

private lemma false_of_preadditive_two_three {D : Type*} [Category* D] [Preadditive D]
    (S0 W : D) (c₀ : S0 ⟶ S0) (hend : ∀ e : S0 ⟶ S0, e = c₀ ∨ e = 𝟙 S0)
    (mkHom : Fin 3 → (S0 ⟶ W)) (hmk_inj : Function.Injective mkHom)
    (hmk_surj : Function.Surjective mkHom) : False := by
  have hid_add_id : (𝟙 S0 : S0 ⟶ S0) + 𝟙 S0 = 0 := by
    by_cases hid0 : (𝟙 S0 : S0 ⟶ S0) = 0
    · rw [hid0, add_zero]
    · have hc₀ : c₀ = 0 := by
        rcases hend 0 with h | h
        · exact h.symm
        · exact absurd h.symm hid0
      rcases hend (𝟙 S0 + 𝟙 S0) with h | h
      · exact h.trans hc₀
      · exact absurd (add_left_cancel (h.trans (add_zero (𝟙 S0)).symm)) hid0
  have htwo (f : S0 ⟶ W) : f + f = 0 := by
    calc
      f + f = 𝟙 S0 ≫ f + 𝟙 S0 ≫ f := by rw [Category.id_comp]
      _ = (𝟙 S0 + 𝟙 S0) ≫ f := (Preadditive.add_comp S0 S0 W (𝟙 S0) (𝟙 S0) f).symm
      _ = (0 : S0 ⟶ S0) ≫ f := by rw [hid_add_id]
      _ = 0 := zero_comp
  have hfin_cover : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  have hfin_ne₁₂ : ∀ a : Fin 3, a + 2 ≠ a + 1 := by decide
  have hfin_ne₂₀ : ∀ a : Fin 3, a + 2 ≠ a := by decide
  have hfin_ne₁₀ : ∀ a : Fin 3, a + 1 ≠ a := by decide
  obtain ⟨k₀, hk₀⟩ := hmk_surj (0 : S0 ⟶ W)
  let u : S0 ⟶ W := mkHom (k₀ + 1)
  let v : S0 ⟶ W := mkHom (k₀ + 2)
  obtain ⟨ks, hks⟩ := hmk_surj (u + v)
  rcases hfin_cover k₀ ks with hks₀ | hks₁ | hks₂
  · rw [hks₀] at hks
    have huv0 : u + v = 0 := hks.symm.trans hk₀
    have hvu : v = u := by
      calc
        v = 0 + v := (zero_add v).symm
        _ = (u + u) + v := by rw [htwo u]
        _ = u + (u + v) := add_assoc u u v
        _ = u + 0 := by rw [huv0]
        _ = u := add_zero u
    exact hfin_ne₁₂ k₀ (hmk_inj hvu)
  · rw [hks₁] at hks
    have hv0 : v = mkHom k₀ :=
      (add_left_cancel (hks.symm.trans (add_zero u).symm)).trans hk₀.symm
    exact hfin_ne₂₀ k₀ (hmk_inj hv0)
  · rw [hks₂] at hks
    have hu0 : u = mkHom k₀ :=
      (add_right_cancel (hks.symm.trans (zero_add v).symm)).trans hk₀.symm
    exact hfin_ne₁₀ k₀ (hmk_inj hu0)

/-- **No-preadditive-structure theorem for finite pointed sets**: the full subcategory
`(ObjectProperty.isFinitelyPresentable.{u} Pointed.{u}).FullSubcategory` admits no `Preadditive`
enrichment, because `|End(S⁰)| = 2` would force `id + id = 0` and hence exponent dividing `2` on
`Hom(S⁰, W₃)`, contradicting `|Hom(S⁰, W₃)| = 3`. -/
theorem isEmpty_preadditive_finFullSubcategory :
    IsEmpty
      (Preadditive (ObjectProperty.isFinitelyPresentable.{u} Pointed.{u}).FullSubcategory) :=
  ⟨fun hP ↦ by
    let P := ObjectProperty.isFinitelyPresentable.{u} Pointed.{u}
    have hS0_obj : P (Pointed.of (ULift.up false : ULift.{u} Bool)) := by
      change IsFinitelyPresentable.{u} (Pointed.of (ULift.up false : ULift.{u} Bool))
      rw [isFinitelyPresentable_iff_finite]
      infer_instance
    have hW_obj : P (Pointed.of (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3))) := by
      change IsFinitelyPresentable.{u} (Pointed.of (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3)))
      rw [isFinitelyPresentable_iff_finite]
      infer_instance
    let S0 : P.FullSubcategory := ⟨Pointed.of (ULift.up false : ULift.{u} Bool), hS0_obj⟩
    let W : P.FullSubcategory := ⟨Pointed.of (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3)), hW_obj⟩
    let c₀ : S0 ⟶ S0 := P.homMk ⟨fun _ ↦ ULift.up false, rfl⟩
    have hend (e : S0 ⟶ S0) : e = c₀ ∨ e = 𝟙 S0 := by
      cases hval : e.hom.toFun (ULift.up true) with | up b =>
      cases b
      · left
        apply P.hom_ext
        apply Hom.ext
        funext ⟨x⟩
        cases x
        · exact e.hom.map_point
        · exact hval
      · right
        apply P.hom_ext
        apply Hom.ext
        funext ⟨x⟩
        cases x
        · exact e.hom.map_point
        · exact hval
    let mkHom (k : Fin 3) : S0 ⟶ W :=
      P.homMk ⟨fun b ↦ ULift.up (if b.down then k else 0), rfl⟩
    have hmk_inj : Function.Injective mkHom := fun k₁ k₂ h ↦
      ULift.up.inj (congrArg (fun f : S0 ⟶ W ↦ f.hom.toFun (ULift.up true)) h)
    have hmk_surj : Function.Surjective mkHom := fun f ↦
      ⟨(f.hom.toFun (ULift.up true)).down, by
        apply P.hom_ext
        apply Hom.ext
        funext ⟨b⟩
        cases b
        · exact f.hom.map_point.symm
        · rfl⟩
    exact @false_of_preadditive_two_three P.FullSubcategory _ hP S0 W c₀ hend
      mkHom hmk_inj hmk_surj⟩

/-- **No-preadditive-structure theorem for `Pointed.{u}`**: the category of pointed sets admits no
`Preadditive` enrichment. -/
theorem not_nonempty_preadditive : ¬ Nonempty (Preadditive Pointed.{u}) := fun ⟨hP⟩ ↦ by
  let S0 : Pointed.{u} := Pointed.of (ULift.up false : ULift.{u} Bool)
  let W : Pointed.{u} := Pointed.of (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3))
  let c₀ : S0 ⟶ S0 := ⟨fun _ ↦ ULift.up false, rfl⟩
  have hend (e : S0 ⟶ S0) : e = c₀ ∨ e = 𝟙 S0 := by
    cases hval : e.toFun (ULift.up true) with | up b =>
    cases b
    · left
      apply Hom.ext
      funext ⟨x⟩
      cases x
      · exact e.map_point
      · exact hval
    · right
      apply Hom.ext
      funext ⟨x⟩
      cases x
      · exact e.map_point
      · exact hval
  let mkHom (k : Fin 3) : S0 ⟶ W := ⟨fun b ↦ ULift.up (if b.down then k else 0), rfl⟩
  have hmk_inj : Function.Injective mkHom := fun k₁ k₂ h ↦
    ULift.up.inj (congrArg (fun f : S0 ⟶ W ↦ f.toFun (ULift.up true)) h)
  have hmk_surj : Function.Surjective mkHom := fun f ↦
    ⟨(f.toFun (ULift.up true)).down, by
      apply Hom.ext
      funext ⟨b⟩
      cases b
      · exact f.map_point.symm
      · rfl⟩
  exact @false_of_preadditive_two_three Pointed.{u} _ hP S0 W c₀ hend mkHom hmk_inj hmk_surj

end Pointed

namespace CategoryTheory.ProtoExactStructure

section NonAdditiveSeparation

open scoped Pointed

/-- **Non-additive separation theorem**: there exists a locally finitely presentable pointed
category carrying a non-degenerate Dyckerhoff–Kapranov proto-exact structure (with a genuine
non-isomorphic conflation on nontrivial objects) whose underlying category admits no `Preadditive`
enrichment (and hence no Quillen exact structure). -/
theorem exists_nonPreadditive_locallyFinitelyPresentable :
    ∃ (C : Type (u + 1)) (_ : LargeCategory C) (_ : HasZeroMorphisms C) (_ : HasZeroObject C)
      (_ : IsLocallyFinitelyPresentable.{u} C) (E : ProtoExactStructure C),
      IsEmpty (Preadditive C) ∧
      ∃ (X Y Z : C) (i : X ⟶ Y) (p : Y ⟶ Z),
        ¬ IsIso i ∧ ¬ IsIso p ∧ E.IsConflation i p := by
  refine ⟨Pointed.{u}, inferInstance, inferInstance, inferInstance, inferInstance,
    Pointed.protoExactStructure, ⟨fun h ↦ Pointed.not_nonempty_preadditive ⟨h⟩⟩, ?_⟩
  obtain ⟨X, Y, Z, i, p, _, _, _, hni, hnp, hconf⟩ := Pointed.exists_nontrivial_isConflation.{u}
  exact ⟨X, Y, Z, i, p, hni, hnp, hconf⟩

end NonAdditiveSeparation

end CategoryTheory.ProtoExactStructure
