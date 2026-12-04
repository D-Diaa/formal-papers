module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.RingTheory.FinitePresentation

/-!
# Filtered Finitely Presented Colimits Preserving Syzygies

Expresses any `P₁`-algebra `S` and its quotient `S ⧸ (g₁, …, gₘ)` as filtered colimits of
finitely presented `P₁`-algebras `E(α)` and `E(α) ⧸ (g̃_α)` carrying lifts `g̃_α`, `L̃_α`
satisfying the syzygy equations `∑ i, g̃_α i * L̃_α i j = 0`, and deduces that
`Spec (S ⧸ (g))` is the cofiltered limit of affine schemes `Spec (E(α) ⧸ (g̃_α))`.

## Main declarations

- `TauCeti.AlgebraicGeometry.finsetIncl`: inclusion map between subtypes of nested finite sets.
- `TauCeti.AlgebraicGeometry.FPAlgIndex`: `u`-small filtered preorder indexing finitely presented
  `P₁`-algebras mapping into `S` with lifts of `g` and `L` preserving the syzygies.
- `TauCeti.AlgebraicGeometry.FPAlgIndex.mkGens`, `TauCeti.AlgebraicGeometry.FPAlgIndex.mkWith`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.join`: constructors and upper bounds yielding the
  `Preorder`, `Nonempty`, `IsDirectedOrder`, and `IsFiltered` instances on `FPAlgIndex`.
- `TauCeti.AlgebraicGeometry.FPAlgIndex.alg`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.finitePresentation_alg`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.gLift`, `TauCeti.AlgebraicGeometry.FPAlgIndex.LLift`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.sum_gLift_mul_LLift`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.toTarget`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.transMap`: finitely presented `P₁`-algebras `E(α)` with
  lifted generators/syzygies, target homomorphisms into `S`, and transition maps.
- `TauCeti.AlgebraicGeometry.FPAlgIndex.algDiagram`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.algCocone`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.isColimitAlgCocone`: presentation `S ≅ colim_α E(α)` in
  `CommRingCat.{u}`.
- `TauCeti.AlgebraicGeometry.FPAlgIndex.quot`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.quotTransMap`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.quotToTarget`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.quotDiagram`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.quotCocone`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.isColimitQuotCocone`: presentation
  `S ⧸ (g) ≅ colim_α (E(α) ⧸ (g̃_α))` in `CommRingCat.{u}`.
- `TauCeti.AlgebraicGeometry.FPAlgIndex.specQuotDiagram`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.specQuotCone`,
  `TauCeti.AlgebraicGeometry.FPAlgIndex.isLimitSpecQuotCone`: dual cofiltered limit presentation
  `Spec (S ⧸ (g)) ≅ lim_α Spec (E(α) ⧸ (g̃_α))` in `AlgebraicGeometry.Scheme.{u}`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry

section FilteredFPColimit

/-- Helper inclusion map between subtypes of nested finite sets. -/
def finsetIncl {α : Type*} {s t : Finset α} (h : s ⊆ t) : s → t :=
  fun x ↦ ⟨x.1, h x.2⟩

/-- `u`-small directed poset indexing finitely presented `P₁`-algebras mapping into `S`
that carry lifts of generators `g : Fin m → S` and syzygies `L : Fin m → Fin s → S`
satisfying `∑ i, g̃_i * L̃_{i,j} = 0`. -/
structure FPAlgIndex (P₁ : Type u) {S : Type u} [CommRing P₁] [CommRing S] [Algebra P₁ S]
    {m s : ℕ} (g : Fin m → S) (L : Fin m → Fin s → S)
    (hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0) : Type u where
  /-- Finite set of elements of `S` chosen as generators. -/
  gens : Finset S
  /-- Finite set of polynomial relations vanishing in `S`. -/
  rels : Finset (MvPolynomial gens P₁)
  /-- All `g i` are included among the generators. -/
  hg_mem : ∀ i : Fin m, g i ∈ gens
  /-- All `L i j` are included among the generators. -/
  hL_mem : ∀ (i : Fin m) (j : Fin s), L i j ∈ gens
  /-- Every relation vanishes under evaluation `X x ↦ x`. -/
  hrels_ker : ∀ r ∈ rels, MvPolynomial.aeval (R := P₁) (Subtype.val : gens → S) r = 0
  /-- Every syzygy equation `∑ i, X(g i) * X(L i j)` is included among the relations. -/
  hsyz_mem : ∀ j : Fin s,
    (∑ i : Fin m, MvPolynomial.X (R := P₁) (⟨g i, hg_mem i⟩ : gens) *
      MvPolynomial.X (R := P₁) (⟨L i j, hL_mem i j⟩ : gens)) ∈ rels

namespace FPAlgIndex

variable {S : Type u} [CommRing S] {m s : ℕ}

section ImplicitP₁

variable {P₁ : Type u} [CommRing P₁] [Algebra P₁ S]
  {g : Fin m → S} {L : Fin m → Fin s → S}
  {hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0}

/-- Order on `FPAlgIndex`: `α ≤ β` if `α.gens ⊆ β.gens` and every relation of `α` pushes
forward into `β.rels`. -/
instance : LE (FPAlgIndex P₁ g L hgL) where
  le α β := ∃ h : α.gens ⊆ β.gens,
    ∀ r ∈ α.rels, MvPolynomial.rename (finsetIncl h) r ∈ β.rels

/-- `FPAlgIndex` forms a preorder under inclusion of generator sets and pushforward of
polynomial relations. -/
instance : Preorder (FPAlgIndex P₁ g L hgL) where
  le_refl α := ⟨Finset.Subset.refl _, fun r hr ↦ by
    have hid : finsetIncl (Finset.Subset.refl α.gens) = id := by ext x; rfl
    simpa [hid, MvPolynomial.rename_id] using hr⟩
  le_trans α β γ h₁ h₂ := by
    rcases h₁ with ⟨h₁g, h₁r⟩
    rcases h₂ with ⟨h₂g, h₂r⟩
    refine ⟨h₁g.trans h₂g, fun r hr ↦ ?_⟩
    have hcomp : finsetIncl (h₁g.trans h₂g) =
        finsetIncl h₂g ∘ finsetIncl h₁g := by ext x; rfl
    rw [hcomp, ← MvPolynomial.rename_rename]
    exact h₂r _ (h₁r r hr)

end ImplicitP₁

/-- Standard generator set containing `g`, `L`, and an extra finite set `T`. -/
noncomputable def mkGens (g : Fin m → S) (L : Fin m → Fin s → S) (T : Finset S) : Finset S := by
  classical
  exact (Finset.univ.image g ∪ Finset.univ.biUnion fun i ↦ Finset.univ.image (L i)) ∪ T

omit [CommRing S] in
/-- Every generator `g i` belongs to `mkGens g L T`. -/
lemma mem_mkGens_g (g : Fin m → S) (L : Fin m → Fin s → S) (T : Finset S) (i : Fin m) :
    g i ∈ mkGens g L T := by
  classical
  dsimp only [mkGens]
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem g (Finset.mem_univ i)))

omit [CommRing S] in
/-- Every syzygy entry `L i j` belongs to `mkGens g L T`. -/
lemma mem_mkGens_L (g : Fin m → S) (L : Fin m → Fin s → S) (T : Finset S)
    (i : Fin m) (j : Fin s) : L i j ∈ mkGens g L T := by
  classical
  dsimp only [mkGens]
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image_of_mem (L i) (Finset.mem_univ j)⟩))

omit [CommRing S] in
/-- Every element of the auxiliary set `T` belongs to `mkGens g L T`. -/
lemma mem_mkGens_right (g : Fin m → S) (L : Fin m → Fin s → S) {T : Finset S} {x : S}
    (hx : x ∈ T) : x ∈ mkGens g L T := by
  classical
  dsimp only [mkGens]
  exact Finset.mem_union_right _ hx

/-- Build an index containing an extra finite set of generators `T` and an extra finite set
of relations `R_extra` on `mkGens g L T`. -/
noncomputable def mkWith (P₁ : Type u) [CommRing P₁] [Algebra P₁ S]
    (g : Fin m → S) (L : Fin m → Fin s → S)
    (hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0)
    (T : Finset S) (R_extra : Finset (MvPolynomial (mkGens g L T) P₁))
    (hR : ∀ r ∈ R_extra,
      MvPolynomial.aeval (R := P₁) (Subtype.val : mkGens g L T → S) r = 0) :
    FPAlgIndex P₁ g L hgL := by
  classical
  let gens := mkGens g L T
  have hg_mem : ∀ i : Fin m, g i ∈ gens := mem_mkGens_g g L T
  have hL_mem : ∀ (i : Fin m) (j : Fin s), L i j ∈ gens := mem_mkGens_L g L T
  let syzRels : Finset (MvPolynomial gens P₁) :=
    Finset.univ.image fun j : Fin s ↦
      ∑ i : Fin m, MvPolynomial.X (R := P₁) (⟨g i, hg_mem i⟩ : gens) *
        MvPolynomial.X (R := P₁) (⟨L i j, hL_mem i j⟩ : gens)
  refine
    { gens := gens
      rels := syzRels ∪ R_extra
      hg_mem := hg_mem
      hL_mem := hL_mem
      hrels_ker := fun r hr ↦ ?_
      hsyz_mem := fun j ↦ Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)) }
  rcases Finset.mem_union.mp hr with hr1 | hr2
  · rcases Finset.mem_image.mp hr1 with ⟨j, _, rfl⟩
    simp only [map_sum, map_mul, MvPolynomial.aeval_X]
    exact hgL j
  · exact hR r hr2

section ImplicitP₁Alg

variable {P₁ : Type u} [CommRing P₁] [Algebra P₁ S]
  {g : Fin m → S} {L : Fin m → Fin s → S}
  {hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0}

/-- `FPAlgIndex` is nonempty, witnessed by the minimal index with generators `g`, `L` and
only the syzygy relations. -/
instance : Nonempty (FPAlgIndex P₁ g L hgL) :=
  ⟨mkWith P₁ g L hgL ∅ ∅ (fun _ hr ↦ (Finset.notMem_empty _ hr).elim)⟩

/-- Upper bound of two indices `α` and `β`. -/
noncomputable def join (α β : FPAlgIndex P₁ g L hgL) : FPAlgIndex P₁ g L hgL := by
  classical
  let gens := α.gens ∪ β.gens
  let hα : α.gens ⊆ gens := Finset.subset_union_left
  let hβ : β.gens ⊆ gens := Finset.subset_union_right
  let rels := α.rels.image (MvPolynomial.rename (finsetIncl hα)) ∪
    β.rels.image (MvPolynomial.rename (finsetIncl hβ))
  refine
    { gens := gens
      rels := rels
      hg_mem := fun i ↦ hα (α.hg_mem i)
      hL_mem := fun i j ↦ hα (α.hL_mem i j)
      hrels_ker := fun r hr ↦ ?_
      hsyz_mem := fun j ↦ ?_ }
  · rcases Finset.mem_union.mp hr with hr1 | hr2
    · rcases Finset.mem_image.mp hr1 with ⟨q, hq, rfl⟩
      rw [MvPolynomial.aeval_rename]
      exact α.hrels_ker q hq
    · rcases Finset.mem_image.mp hr2 with ⟨q, hq, rfl⟩
      rw [MvPolynomial.aeval_rename]
      exact β.hrels_ker q hq
  · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, α.hsyz_mem j, ?_⟩)
    simp [map_sum, map_mul, MvPolynomial.rename_X, finsetIncl]

/-- Left index inequality `α ≤ join α β`. -/
lemma le_join_left (α β : FPAlgIndex P₁ g L hgL) : α ≤ join α β := by
  classical
  refine ⟨Finset.subset_union_left, fun r hr ↦ ?_⟩
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr)

/-- Right index inequality `β ≤ join α β`. -/
lemma le_join_right (α β : FPAlgIndex P₁ g L hgL) : β ≤ join α β := by
  classical
  refine ⟨Finset.subset_union_right, fun r hr ↦ ?_⟩
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)

/-- `FPAlgIndex` is directed, with common upper bounds given by `join`. -/
instance : IsDirectedOrder (FPAlgIndex P₁ g L hgL) where
  directed α β := ⟨join α β, le_join_left α β, le_join_right α β⟩

/-- `FPAlgIndex` is a filtered category as a nonempty directed preorder. -/
instance : IsFiltered (FPAlgIndex P₁ g L hgL) := inferInstance

/-- The finitely presented `P₁`-algebra `E(α) = P₁[α.gens] ⧸ (α.rels)`. -/
abbrev alg (α : FPAlgIndex P₁ g L hgL) : Type u :=
  MvPolynomial α.gens P₁ ⧸ Ideal.span (α.rels : Set (MvPolynomial α.gens P₁))

/-- Every algebra `α.alg = P₁[α.gens] ⧸ (α.rels)` is finitely presented over `P₁`. -/
instance finitePresentation_alg (α : FPAlgIndex P₁ g L hgL) :
    Algebra.FinitePresentation P₁ α.alg := by
  classical
  let e : α.gens ≃ Fin α.gens.card := Fintype.equivFinOfCardEq (Fintype.card_coe α.gens)
  let ePoly : MvPolynomial (Fin α.gens.card) P₁ ≃ₐ[P₁] MvPolynomial α.gens P₁ :=
    MvPolynomial.renameEquiv P₁ e.symm
  let π : MvPolynomial (Fin α.gens.card) P₁ →ₐ[P₁] α.alg :=
    (Ideal.Quotient.mkₐ P₁ (Ideal.span (α.rels : Set (MvPolynomial α.gens P₁)))).comp
      ePoly.toAlgHom
  have hsurj : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp ePoly.surjective
  have hker : (RingHom.ker π.toRingHom).FG := by
    have hker_eq : RingHom.ker π.toRingHom =
        Ideal.span (ePoly.symm.toRingHom '' (α.rels : Set (MvPolynomial α.gens P₁))) := by
      ext p
      simp only [RingHom.mem_ker, π, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [← Ideal.map_span (f := ePoly.symm.toRingHom),
        Ideal.mem_map_iff_of_surjective ePoly.symm.toRingHom ePoly.symm.surjective]
      constructor
      · intro hp
        exact ⟨ePoly p, hp, by simp⟩
      · rintro ⟨q, hq, hqp⟩
        have heq : ePoly p = q := by
          have := congrArg ePoly hqp
          simpa using this.symm
        change ePoly p ∈ Ideal.span (α.rels : Set (MvPolynomial α.gens P₁))
        rwa [heq]
    rw [hker_eq]
    exact Submodule.fg_span (α.rels.finite_toSet.image ePoly.symm.toRingHom)
  exact Algebra.FinitePresentation.of_surjective hsurj hker

/-- The lifted generator `g̃_α i ∈ E(α)`. -/
noncomputable def gLift (α : FPAlgIndex P₁ g L hgL) (i : Fin m) : α.alg :=
  Ideal.Quotient.mk _ (MvPolynomial.X ⟨g i, α.hg_mem i⟩)

/-- The lifted syzygy entry `L̃_α i j ∈ E(α)`. -/
noncomputable def LLift (α : FPAlgIndex P₁ g L hgL) (i : Fin m) (j : Fin s) : α.alg :=
  Ideal.Quotient.mk _ (MvPolynomial.X ⟨L i j, α.hL_mem i j⟩)

/-- The lifted syzygy equations hold identically in `E(α)`. -/
theorem sum_gLift_mul_LLift (α : FPAlgIndex P₁ g L hgL) (j : Fin s) :
    ∑ i : Fin m, α.gLift i * α.LLift i j = 0 := by
  have h : ∑ i : Fin m, α.gLift i * α.LLift i j =
      Ideal.Quotient.mk (Ideal.span (α.rels : Set (MvPolynomial α.gens P₁)))
        (∑ i : Fin m, MvPolynomial.X (R := P₁) (⟨g i, α.hg_mem i⟩ : α.gens) *
          MvPolynomial.X (R := P₁) (⟨L i j, α.hL_mem i j⟩ : α.gens)) := by
    simp only [gLift, LLift, map_sum, map_mul]
  rw [h, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (α.hsyz_mem j)

/-- The canonical `P₁`-algebra homomorphism `E(α) →ₐ[P₁] S`. -/
noncomputable def toTarget (α : FPAlgIndex P₁ g L hgL) : α.alg →ₐ[P₁] S :=
  Ideal.Quotient.liftₐ (Ideal.span (α.rels : Set (MvPolynomial α.gens P₁)))
    (MvPolynomial.aeval (R := P₁) (Subtype.val : α.gens → S))
    (fun r hr ↦ by
      have hle : Ideal.span (α.rels : Set (MvPolynomial α.gens P₁)) ≤
          RingHom.ker (MvPolynomial.aeval (R := P₁) (Subtype.val : α.gens → S)).toRingHom := by
        rw [Ideal.span_le]
        exact α.hrels_ker
      exact hle hr)

/-- Applying `α.toTarget` to a quotient class `Ideal.Quotient.mk _ p` evaluates `p` at
`Subtype.val : α.gens → S`. -/
@[simp, grind =] theorem toTarget_mk (α : FPAlgIndex P₁ g L hgL) (p : MvPolynomial α.gens P₁) :
    α.toTarget (Ideal.Quotient.mk _ p) =
      MvPolynomial.aeval (R := P₁) (Subtype.val : α.gens → S) p :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

/-- `α.toTarget` sends the lifted generator `α.gLift i` to `g i`. -/
@[simp, grind =] theorem toTarget_gLift (α : FPAlgIndex P₁ g L hgL) (i : Fin m) :
    α.toTarget (α.gLift i) = g i := by
  simp [gLift]

/-- `α.toTarget` sends the lifted syzygy entry `α.LLift i j` to `L i j`. -/
@[simp, grind =] theorem toTarget_LLift (α : FPAlgIndex P₁ g L hgL) (i : Fin m) (j : Fin s) :
    α.toTarget (α.LLift i j) = L i j := by
  simp [LLift]

/-- Transition map `E(α) →ₐ[P₁] E(β)` for `α ≤ β`. -/
noncomputable def transMap {α β : FPAlgIndex P₁ g L hgL} (h : α ≤ β) : α.alg →ₐ[P₁] β.alg :=
  Ideal.Quotient.liftₐ (Ideal.span (α.rels : Set (MvPolynomial α.gens P₁)))
    ((Ideal.Quotient.mkₐ P₁ (Ideal.span (β.rels : Set (MvPolynomial β.gens P₁)))).comp
      (MvPolynomial.rename (finsetIncl h.choose)))
    (fun r hr ↦ by
      have hle : Ideal.span (α.rels : Set (MvPolynomial α.gens P₁)) ≤
          RingHom.ker ((Ideal.Quotient.mkₐ P₁
            (Ideal.span (β.rels : Set (MvPolynomial β.gens P₁)))).comp
              (MvPolynomial.rename (finsetIncl h.choose))).toRingHom := by
        rw [Ideal.span_le]
        intro q hq
        change Ideal.Quotient.mk _ (MvPolynomial.rename (finsetIncl h.choose) q) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (h.choose_spec q hq)
      exact hle hr)

/-- Applying `transMap h` to a quotient class `Ideal.Quotient.mk _ p` renames variables along
`finsetIncl h.choose`. -/
@[simp, grind =] theorem transMap_mk {α β : FPAlgIndex P₁ g L hgL} (h : α ≤ β)
    (p : MvPolynomial α.gens P₁) :
    transMap h (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.rename (finsetIncl h.choose) p) :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

/-- Transition maps send the lifted generator `α.gLift i` to `β.gLift i`. -/
@[simp, grind =] theorem transMap_gLift {α β : FPAlgIndex P₁ g L hgL} (h : α ≤ β) (i : Fin m) :
    transMap h (α.gLift i) = β.gLift i := by
  simp [gLift, finsetIncl]

/-- Transition maps are compatible with the target homomorphisms `toTarget`. -/
@[simp, grind =] theorem toTarget_transMap {α β : FPAlgIndex P₁ g L hgL} (h : α ≤ β) (x : α.alg) :
    β.toTarget (transMap h x) = α.toTarget x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [transMap_mk, toTarget_mk, MvPolynomial.aeval_rename]
  rfl

end ImplicitP₁Alg

/-- Diagram `α ↦ E(α)` in `CommRingCat.{u}`. -/
noncomputable def algDiagram (P₁ : Type u) [CommRing P₁] [Algebra P₁ S]
    (g : Fin m → S) (L : Fin m → Fin s → S)
    (hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0) :
    FPAlgIndex P₁ g L hgL ⥤ CommRingCat.{u} where
  obj α := CommRingCat.of α.alg
  map {α β} f := CommRingCat.ofHom (transMap (leOfHom f)).toRingHom
  map_id α := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro x; simp [finsetIncl]
  map_comp {α β γ} f₁ f₂ := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro x; simp [finsetIncl]

/-- Cocone from `algDiagram` to `CommRingCat.of S`. -/
noncomputable def algCocone (P₁ : Type u) [CommRing P₁] [Algebra P₁ S]
    (g : Fin m → S) (L : Fin m → Fin s → S)
    (hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0) :
    Cocone (algDiagram P₁ g L hgL) where
  pt := CommRingCat.of S
  ι :=
    { app := fun α ↦ CommRingCat.ofHom α.toTarget.toRingHom
      naturality := fun {α β} f ↦ by
        dsimp only [algDiagram, Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.comp_id]
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        exact toTarget_transMap (leOfHom f) x }

/-- `algCocone` is a colimit cocone in `CommRingCat.{u}`: `S ≅ colim_α E(α)`. -/
noncomputable def isColimitAlgCocone (P₁ : Type u) [CommRing P₁] [Algebra P₁ S]
    (g : Fin m → S) (L : Fin m → Fin s → S)
    (hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0) :
    IsColimit (algCocone P₁ g L hgL) := by
  classical
  let appHom (c : Cocone (algDiagram P₁ g L hgL)) (α : FPAlgIndex P₁ g L hgL) : α.alg →+* c.pt :=
    (c.ι.app α).hom
  have happ_nat : ∀ (c : Cocone (algDiagram P₁ g L hgL)) {α β : FPAlgIndex P₁ g L hgL}
      (h : α ≤ β) (a : α.alg), appHom c β (transMap h a) = appHom c α a := by
    intro c α β h a
    have hnat := c.ι.naturality (homOfLE h)
    dsimp only [algDiagram, Functor.const_obj_obj, Functor.const_obj_map] at hnat
    rw [Category.comp_id] at hnat
    exact ConcreteCategory.congr_hom hnat a
  have hwell : ∀ (c : Cocone (algDiagram P₁ g L hgL)) (α β : FPAlgIndex P₁ g L hgL)
      (x : S) (hxα : x ∈ α.gens) (hxβ : x ∈ β.gens),
      appHom c α (Ideal.Quotient.mk _ (MvPolynomial.X ⟨x, hxα⟩)) =
        appHom c β (Ideal.Quotient.mk _ (MvPolynomial.X ⟨x, hxβ⟩)) := by
    intro c α β x hxα hxβ
    let γ := join α β
    have hα : α ≤ γ := le_join_left α β
    have hβ : β ≤ γ := le_join_right α β
    have h1 := happ_nat c hα (Ideal.Quotient.mk _ (MvPolynomial.X ⟨x, hxα⟩))
    have h2 := happ_nat c hβ (Ideal.Quotient.mk _ (MvPolynomial.X ⟨x, hxβ⟩))
    rw [transMap_mk, MvPolynomial.rename_X] at h1 h2
    exact h1.symm.trans h2
  let idxOf (x : S) : FPAlgIndex P₁ g L hgL :=
    mkWith P₁ g L hgL {x} ∅ (fun _ hr ↦ (Finset.notMem_empty _ hr).elim)
  have hmem_idxOf : ∀ x : S, x ∈ (idxOf x).gens := fun x ↦
    mem_mkGens_right g L (Finset.mem_singleton_self x)
  let descAlg (c : Cocone (algDiagram P₁ g L hgL)) : S →+* c.pt :=
    { toFun := fun x ↦
        appHom c (idxOf x) (Ideal.Quotient.mk _ (MvPolynomial.X ⟨x, hmem_idxOf x⟩))
      map_one' := by
        let gens := mkGens g L {1}
        have h1 : (1 : S) ∈ gens := mem_mkGens_right g L (Finset.mem_singleton_self 1)
        let rel : MvPolynomial gens P₁ := MvPolynomial.X ⟨1, h1⟩ - 1
        let α := mkWith P₁ g L hgL {1} {rel} (fun r hr ↦ by
          rcases Finset.mem_singleton.mp hr with rfl
          simp [rel])
        have h1α : (1 : S) ∈ α.gens := h1
        rw [hwell c (idxOf 1) α 1 (hmem_idxOf 1) h1α]
        have hEq : Ideal.Quotient.mk (Ideal.span (α.rels : Set (MvPolynomial α.gens P₁)))
            (MvPolynomial.X ⟨1, h1α⟩) = 1 := by
          rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
          exact Ideal.subset_span (Finset.mem_union_right _ (Finset.mem_singleton_self rel))
        rw [hEq, map_one]
      map_mul' := fun x y ↦ by
        let T : Finset S := {x, y, x * y}
        let gens := mkGens g L T
        have hx : x ∈ gens := mem_mkGens_right g L (by simp [T])
        have hy : y ∈ gens := mem_mkGens_right g L (by simp [T])
        have hxy : x * y ∈ gens := mem_mkGens_right g L (by simp [T])
        let rel : MvPolynomial gens P₁ :=
          MvPolynomial.X ⟨x * y, hxy⟩ - MvPolynomial.X ⟨x, hx⟩ * MvPolynomial.X ⟨y, hy⟩
        let α := mkWith P₁ g L hgL T {rel} (fun r hr ↦ by
          rcases Finset.mem_singleton.mp hr with rfl
          simp [rel])
        have hxα : x ∈ α.gens := hx
        have hyα : y ∈ α.gens := hy
        have hxyα : x * y ∈ α.gens := hxy
        rw [hwell c (idxOf (x * y)) α (x * y) (hmem_idxOf _) hxyα,
          hwell c (idxOf x) α x (hmem_idxOf _) hxα,
          hwell c (idxOf y) α y (hmem_idxOf _) hyα]
        have hEq : Ideal.Quotient.mk (Ideal.span (α.rels : Set (MvPolynomial α.gens P₁)))
            (MvPolynomial.X ⟨x * y, hxyα⟩) =
            Ideal.Quotient.mk _ (MvPolynomial.X ⟨x, hxα⟩) *
              Ideal.Quotient.mk _ (MvPolynomial.X ⟨y, hyα⟩) := by
          rw [← map_mul, Ideal.Quotient.eq]
          exact Ideal.subset_span (Finset.mem_union_right _ (Finset.mem_singleton_self rel))
        rw [hEq, map_mul]
      map_zero' := by
        let gens := mkGens g L {0}
        have h0 : (0 : S) ∈ gens := mem_mkGens_right g L (Finset.mem_singleton_self 0)
        let rel : MvPolynomial gens P₁ := MvPolynomial.X ⟨0, h0⟩
        let α := mkWith P₁ g L hgL {0} {rel} (fun r hr ↦ by
          rcases Finset.mem_singleton.mp hr with rfl
          simp [rel])
        have h0α : (0 : S) ∈ α.gens := h0
        rw [hwell c (idxOf 0) α 0 (hmem_idxOf 0) h0α]
        have hEq : Ideal.Quotient.mk (Ideal.span (α.rels : Set (MvPolynomial α.gens P₁)))
            (MvPolynomial.X ⟨0, h0α⟩) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Finset.mem_union_right _ (Finset.mem_singleton_self rel))
        rw [hEq, map_zero]
      map_add' := fun x y ↦ by
        let T : Finset S := {x, y, x + y}
        let gens := mkGens g L T
        have hx : x ∈ gens := mem_mkGens_right g L (by simp [T])
        have hy : y ∈ gens := mem_mkGens_right g L (by simp [T])
        have hxy : x + y ∈ gens := mem_mkGens_right g L (by simp [T])
        let rel : MvPolynomial gens P₁ :=
          MvPolynomial.X ⟨x + y, hxy⟩ - (MvPolynomial.X ⟨x, hx⟩ + MvPolynomial.X ⟨y, hy⟩)
        let α := mkWith P₁ g L hgL T {rel} (fun r hr ↦ by
          rcases Finset.mem_singleton.mp hr with rfl
          simp [rel])
        have hxα : x ∈ α.gens := hx
        have hyα : y ∈ α.gens := hy
        have hxyα : x + y ∈ α.gens := hxy
        rw [hwell c (idxOf (x + y)) α (x + y) (hmem_idxOf _) hxyα,
          hwell c (idxOf x) α x (hmem_idxOf _) hxα,
          hwell c (idxOf y) α y (hmem_idxOf _) hyα]
        have hEq : Ideal.Quotient.mk (Ideal.span (α.rels : Set (MvPolynomial α.gens P₁)))
            (MvPolynomial.X ⟨x + y, hxyα⟩) =
            Ideal.Quotient.mk _ (MvPolynomial.X ⟨x, hxα⟩) +
              Ideal.Quotient.mk _ (MvPolynomial.X ⟨y, hyα⟩) := by
          rw [← map_add, Ideal.Quotient.eq]
          exact Ideal.subset_span (Finset.mem_union_right _ (Finset.mem_singleton_self rel))
        rw [hEq, map_add] }
  refine
    { desc := fun c ↦ CommRingCat.ofHom (descAlg c)
      fac := fun c α ↦ by
        dsimp only [algCocone]
        apply CommRingCat.hom_ext
        apply Ideal.Quotient.ringHom_ext
        apply MvPolynomial.ringHom_ext
        · intro r
          let gens := mkGens g L {algebraMap P₁ S r}
          have hr : algebraMap P₁ S r ∈ gens :=
            mem_mkGens_right g L (Finset.mem_singleton_self _)
          let rel : MvPolynomial gens P₁ :=
            MvPolynomial.X ⟨algebraMap P₁ S r, hr⟩ - MvPolynomial.C r
          let β := mkWith P₁ g L hgL {algebraMap P₁ S r} {rel} (fun q hq ↦ by
            rcases Finset.mem_singleton.mp hq with rfl
            simp [rel])
          have hrβ : algebraMap P₁ S r ∈ β.gens := hr
          have h1 := happ_nat c (le_join_left α β) (Ideal.Quotient.mk _ (MvPolynomial.C r))
          have h2 := happ_nat c (le_join_right α β) (Ideal.Quotient.mk _ (MvPolynomial.C r))
          rw [transMap_mk, MvPolynomial.rename_C] at h1 h2
          change descAlg c (α.toTarget (Ideal.Quotient.mk _ (MvPolynomial.C r))) =
            appHom c α (Ideal.Quotient.mk _ (MvPolynomial.C r))
          rw [toTarget_mk, MvPolynomial.aeval_C]
          change appHom c (idxOf (algebraMap P₁ S r)) _ =
            appHom c α (Ideal.Quotient.mk _ (MvPolynomial.C r))
          rw [hwell c (idxOf (algebraMap P₁ S r)) β _ (hmem_idxOf _) hrβ]
          have hEq : Ideal.Quotient.mk (Ideal.span (β.rels : Set (MvPolynomial β.gens P₁)))
              (MvPolynomial.X ⟨algebraMap P₁ S r, hrβ⟩) =
              Ideal.Quotient.mk _ (MvPolynomial.C r) := by
            rw [Ideal.Quotient.eq]
            exact Ideal.subset_span (Finset.mem_union_right _ (Finset.mem_singleton_self rel))
          rw [hEq, ← h2, h1]
        · intro x
          change descAlg c (α.toTarget (Ideal.Quotient.mk _ (MvPolynomial.X x))) =
            appHom c α (Ideal.Quotient.mk _ (MvPolynomial.X x))
          rw [toTarget_mk, MvPolynomial.aeval_X]
          change appHom c (idxOf x.1) _ = appHom c α (Ideal.Quotient.mk _ (MvPolynomial.X x))
          exact hwell c (idxOf x.1) α x.1 (hmem_idxOf x.1) x.2
      uniq := fun c m hm ↦ by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        have h := ConcreteCategory.congr_hom (hm (idxOf x))
          (Ideal.Quotient.mk _ (MvPolynomial.X ⟨x, hmem_idxOf x⟩))
        change m.hom ((idxOf x).toTarget
          (Ideal.Quotient.mk _ (MvPolynomial.X ⟨x, hmem_idxOf x⟩))) = descAlg c x at h
        rw [toTarget_mk, MvPolynomial.aeval_X] at h
        exact h }

section ImplicitP₁Quot

variable {P₁ : Type u} [CommRing P₁] [Algebra P₁ S]
  {g : Fin m → S} {L : Fin m → Fin s → S}
  {hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0}

/-- The quotient ring `Q(α) = E(α) ⧸ (g̃_α)`. -/
abbrev quot (α : FPAlgIndex P₁ g L hgL) : Type u :=
  α.alg ⧸ Ideal.span (Set.range α.gLift)

/-- Transition map `Q(α) →+* Q(β)` for `α ≤ β`. -/
noncomputable def quotTransMap {α β : FPAlgIndex P₁ g L hgL} (h : α ≤ β) : α.quot →+* β.quot :=
  Ideal.quotientMap (Ideal.span (Set.range β.gLift)) (transMap h).toRingHom (by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    change transMap h (α.gLift i) ∈ Ideal.span (Set.range β.gLift)
    rw [transMap_gLift h i]
    exact Ideal.subset_span ⟨i, rfl⟩)

/-- Projection `Q(α) →+* S ⧸ (g)`. -/
noncomputable def quotToTarget (α : FPAlgIndex P₁ g L hgL) :
    α.quot →+* (S ⧸ Ideal.span (Set.range g)) :=
  Ideal.quotientMap (Ideal.span (Set.range g)) α.toTarget.toRingHom (by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    change α.toTarget (α.gLift i) ∈ Ideal.span (Set.range g)
    rw [toTarget_gLift α i]
    exact Ideal.subset_span ⟨i, rfl⟩)

end ImplicitP₁Quot

/-- Diagram `α ↦ E(α) ⧸ (g̃_α)` in `CommRingCat.{u}`. -/
noncomputable def quotDiagram (P₁ : Type u) [CommRing P₁] [Algebra P₁ S]
    (g : Fin m → S) (L : Fin m → Fin s → S)
    (hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0) :
    FPAlgIndex P₁ g L hgL ⥤ CommRingCat.{u} where
  obj α := CommRingCat.of α.quot
  map {α β} f := CommRingCat.ofHom (quotTransMap (leOfHom f))
  map_id α := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp [quotTransMap]
    · intro x; simp [quotTransMap, finsetIncl]
  map_comp {α β γ} f₁ f₂ := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp [quotTransMap]
    · intro x; simp [quotTransMap, finsetIncl]

/-- Cocone from `quotDiagram` to `CommRingCat.of (S ⧸ Ideal.span (Set.range g))`. -/
noncomputable def quotCocone (P₁ : Type u) [CommRing P₁] [Algebra P₁ S]
    (g : Fin m → S) (L : Fin m → Fin s → S)
    (hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0) :
    Cocone (quotDiagram P₁ g L hgL) where
  pt := CommRingCat.of (S ⧸ Ideal.span (Set.range g))
  ι :=
    { app := fun α ↦ CommRingCat.ofHom α.quotToTarget
      naturality := fun {α β} f ↦ by
        dsimp only [quotDiagram, Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.comp_id]
        apply CommRingCat.hom_ext
        apply Ideal.Quotient.ringHom_ext
        apply RingHom.ext
        intro x
        change β.quotToTarget (quotTransMap (leOfHom f) (Ideal.Quotient.mk _ x)) =
          α.quotToTarget (Ideal.Quotient.mk _ x)
        simp only [quotTransMap, quotToTarget, Ideal.quotientMap_mk]
        exact congrArg (Ideal.Quotient.mk _) (toTarget_transMap (leOfHom f) x) }

/-- `quotCocone` is a colimit cocone in `CommRingCat.{u}`: `S ⧸ (g) ≅ colim_α (E(α) ⧸ (g̃_α))`. -/
noncomputable def isColimitQuotCocone (P₁ : Type u) [CommRing P₁] [Algebra P₁ S]
    (g : Fin m → S) (L : Fin m → Fin s → S)
    (hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0) :
    IsColimit (quotCocone P₁ g L hgL) := by
  let hcE := isColimitAlgCocone P₁ g L hgL
  let mkAlg (α : FPAlgIndex P₁ g L hgL) :
      (algDiagram P₁ g L hgL).obj α ⟶ (quotDiagram P₁ g L hgL).obj α :=
    CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range α.gLift)))
  let liftCocone (c : Cocone (quotDiagram P₁ g L hgL)) : Cocone (algDiagram P₁ g L hgL) :=
    { pt := c.pt
      ι :=
        { app := fun α ↦ mkAlg α ≫ c.ι.app α
          naturality := fun {α β} f ↦ by
            have hnat := c.ι.naturality f
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map] at hnat ⊢
            rw [Category.comp_id] at hnat ⊢
            have hsq : (algDiagram P₁ g L hgL).map f ≫ mkAlg β =
                mkAlg α ≫ (quotDiagram P₁ g L hgL).map f := by
              apply CommRingCat.hom_ext
              apply RingHom.ext
              intro x
              rfl
            rw [← hnat, ← Category.assoc, ← Category.assoc, hsq] } }
  let appQ (c : Cocone (quotDiagram P₁ g L hgL)) (α : FPAlgIndex P₁ g L hgL) : α.quot →+* c.pt :=
    (c.ι.app α).hom
  let descE (c : Cocone (quotDiagram P₁ g L hgL)) : S →+* c.pt :=
    (hcE.desc (liftCocone c)).hom
  let descQ (c : Cocone (quotDiagram P₁ g L hgL)) : (S ⧸ Ideal.span (Set.range g)) →+* c.pt :=
    Ideal.Quotient.lift (Ideal.span (Set.range g)) (descE c) (fun x hx ↦ by
      have hle : Ideal.span (Set.range g) ≤ RingHom.ker (descE c) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        let α₀ : FPAlgIndex P₁ g L hgL := Classical.arbitrary _
        have hfac := ConcreteCategory.congr_hom (hcE.fac (liftCocone c) α₀) (α₀.gLift i)
        change descE c (α₀.toTarget (α₀.gLift i)) =
          appQ c α₀ (Ideal.Quotient.mk _ (α₀.gLift i)) at hfac
        rw [toTarget_gLift] at hfac
        rw [SetLike.mem_coe, RingHom.mem_ker, hfac]
        have h0 : Ideal.Quotient.mk (Ideal.span (Set.range α₀.gLift)) (α₀.gLift i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
        rw [h0, map_zero]
      exact hle hx)
  refine
    { desc := fun c ↦ CommRingCat.ofHom (descQ c)
      fac := fun c α ↦ by
        dsimp only [quotCocone]
        apply CommRingCat.hom_ext
        apply Ideal.Quotient.ringHom_ext
        apply RingHom.ext
        intro x
        have hfac := ConcreteCategory.congr_hom (hcE.fac (liftCocone c) α) x
        change descE c (α.toTarget x) = appQ c α (Ideal.Quotient.mk _ x) at hfac
        change descQ c (Ideal.Quotient.mk _ (α.toTarget x)) = appQ c α (Ideal.Quotient.mk _ x)
        dsimp only [descQ]
        rw [Ideal.Quotient.lift_mk]
        exact hfac
      uniq := fun c m hm ↦ by
        apply CommRingCat.hom_ext
        apply Ideal.Quotient.ringHom_ext
        let mE : (algCocone P₁ g L hgL).pt ⟶ c.pt :=
          CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range g))) ≫ m
        have hmE : mE = hcE.desc (liftCocone c) := by
          refine hcE.uniq (liftCocone c) mE fun α ↦ ?_
          apply CommRingCat.hom_ext
          apply RingHom.ext
          intro x
          exact ConcreteCategory.congr_hom (hm α)
            (Ideal.Quotient.mk (Ideal.span (Set.range α.gLift)) (x : α.alg))
        apply RingHom.ext
        intro x
        have h := ConcreteCategory.congr_hom hmE x
        change m.hom (Ideal.Quotient.mk (Ideal.span (Set.range g)) x) = descE c x at h
        change m.hom (Ideal.Quotient.mk (Ideal.span (Set.range g)) x) =
          descQ c (Ideal.Quotient.mk (Ideal.span (Set.range g)) x)
        dsimp only [descQ]
        rw [Ideal.Quotient.lift_mk]
        exact h }

/-- Cofiltered affine scheme diagram `α ↦ Spec (E(α) ⧸ (g̃_α))`. -/
noncomputable def specQuotDiagram (P₁ : Type u) [CommRing P₁] [Algebra P₁ S]
    (g : Fin m → S) (L : Fin m → Fin s → S)
    (hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0) :
    (FPAlgIndex P₁ g L hgL)ᵒᵖ ⥤ _root_.AlgebraicGeometry.Scheme.{u} :=
  (quotDiagram P₁ g L hgL).op ⋙ _root_.AlgebraicGeometry.Scheme.Spec

/-- Limit cone `Spec (S ⧸ (g)) ⟶ Spec (E(α) ⧸ (g̃_α))`. -/
noncomputable def specQuotCone (P₁ : Type u) [CommRing P₁] [Algebra P₁ S]
    (g : Fin m → S) (L : Fin m → Fin s → S)
    (hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0) :
    Cone (specQuotDiagram P₁ g L hgL) :=
  _root_.AlgebraicGeometry.Scheme.Spec.mapCone (quotCocone P₁ g L hgL).op

/-- `specQuotCone` is a limit cone in `Scheme.{u}`:
`Spec (S ⧸ (g)) ≅ lim_α Spec (E(α) ⧸ (g̃_α))`. -/
noncomputable def isLimitSpecQuotCone (P₁ : Type u) [CommRing P₁] [Algebra P₁ S]
    (g : Fin m → S) (L : Fin m → Fin s → S)
    (hgL : ∀ j : Fin s, ∑ i : Fin m, g i * L i j = 0) :
    IsLimit (specQuotCone P₁ g L hgL) :=
  isLimitOfPreserves _root_.AlgebraicGeometry.Scheme.Spec (isColimitQuotCocone P₁ g L hgL).op

end FPAlgIndex

end FilteredFPColimit

end TauCeti.AlgebraicGeometry
