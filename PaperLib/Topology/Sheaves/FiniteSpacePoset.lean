module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Order.Category.FinPartOrd
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Specialization

/-!
# Finite $T_0$ Spaces, Alexandrov--McCord Equivalence, and Poset Cohomology

This module develops the Alexandrov--McCord equivalence between finite $T_0$ topological spaces
and finite posets, together with the standard-resolution cochain complex and explicit cohomology
of a partial order with coefficients in an associative unital ring `R`.

## Main declarations

- `TopCat.t0Space_withUpperSet`, `TopCat.continuousMapWithUpperSetEquivOrderHom`: the upper-set
  topology on a partial order is $T_0$, and continuous maps correspond bijectively to monotone maps.
- `TopCat.FinT0Top`, `TopCat.finT0TopToFinPartOrd`, `TopCat.finPartOrdToFinT0Top`,
  `TopCat.finT0TopEquivFinPartOrd`: the equivalence of categories between finite $T_0$ topological
  spaces and finite partial orders.
- `TopCat.PosetStrictChain`, `TopCat.PosetCochain`, `TopCat.posetCoboundary`,
  `TopCat.posetCochainComplex`, `TopCat.PosetCohomology`, `TopCat.posetCohomologyIsoHomology`:
  the strict-chain cochain complex and explicit cohomology of a poset with coefficients in `R`.
- `TopCat.posetCochainMap`, `TopCat.posetCochainComplexMap`, `TopCat.posetCohomologyMap`,
  `TopCat.posetCohomologyEquivOfOrderIso`: contravariant functoriality for monotone maps and
  invariance under order isomorphisms.
- `TopCat.posetCoboundary_exact_of_orderBot`, `TopCat.posetCohomologyZeroEquivOfOrderBot`,
  `TopCat.subsingleton_posetCohomology_succ_of_orderBot`: acyclicity of posets with a bottom
  element.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology

universe u v w

namespace TopCat

/-! ### Part 1: Finite $T_0$ spaces and the Alexandrov--McCord equivalence -/

section AlexandrovEquivalence

/-- The upper-set topology on any partial order is $T_0$. -/
theorem t0Space_withUpperSet (P : Type u) [PartialOrder P] : T0Space (WithUpperSet P) where
  t0 x y hxy := by
    have h1 : WithUpperSet.ofUpperSet y ≤ WithUpperSet.ofUpperSet x :=
      WithUpperSet.ofUpperSet_le_ofUpperSet.mpr hxy.specializes
    have h2 : WithUpperSet.ofUpperSet x ≤ WithUpperSet.ofUpperSet y :=
      WithUpperSet.ofUpperSet_le_ofUpperSet.mpr hxy.symm.specializes
    exact WithUpperSet.ofUpperSet.injective (le_antisymm h2 h1)

/-- Continuous maps between preorders equipped with their upper-set topologies correspond
bijectively to monotone maps. -/
def continuousMapWithUpperSetEquivOrderHom (P : Type u) [Preorder P] (Q : Type v) [Preorder Q] :
    C(WithUpperSet P, WithUpperSet Q) ≃ (P →o Q) where
  toFun f :=
    { toFun := WithUpperSet.ofUpperSet ∘ f ∘ WithUpperSet.toUpperSet
      monotone' := fun _ _ hab ↦ by
        have hmon : Monotone f := IsUpperSet.monotone_iff_continuous.mpr f.continuous
        exact hmon hab }
  invFun g := WithUpperSet.map g
  left_inv f := by ext x; rfl
  right_inv g := by ext x; rfl

@[simp]
lemma continuousMapWithUpperSetEquivOrderHom_apply {P : Type u} [Preorder P] {Q : Type v}
    [Preorder Q] (f : C(WithUpperSet P, WithUpperSet Q)) (p : P) :
    continuousMapWithUpperSetEquivOrderHom P Q f p =
      WithUpperSet.ofUpperSet (f (WithUpperSet.toUpperSet p)) := by
  rfl

@[simp]
lemma continuousMapWithUpperSetEquivOrderHom_symm_apply {P : Type u} [Preorder P] {Q : Type v}
    [Preorder Q] (g : P →o Q) (x : WithUpperSet P) :
    (continuousMapWithUpperSetEquivOrderHom P Q).symm g x =
      WithUpperSet.toUpperSet (g (WithUpperSet.ofUpperSet x)) := by
  rfl

/-- The category of finite $T_0$ topological spaces and continuous maps. -/
structure FinT0Top extends TopCat where
  [isFintype : Fintype toTopCat]
  [isT0Space : T0Space toTopCat]

namespace FinT0Top

instance instCoeSort : CoeSort FinT0Top Type* :=
  ⟨fun X ↦ X.toTopCat⟩

instance instTopologicalSpace (X : FinT0Top) : TopologicalSpace X :=
  X.toTopCat.str

attribute [instance] FinT0Top.isFintype FinT0Top.isT0Space

instance instAlexandrovDiscrete (X : FinT0Top) : AlexandrovDiscrete X :=
  Finite.toAlexandrovDiscrete

/-- Bundle a finite $T_0$ topological space into `FinT0Top`. -/
abbrev of (α : Type u) [TopologicalSpace α] [Fintype α] [T0Space α] : FinT0Top.{u} where
  toTopCat := TopCat.of α

instance instInhabited : Inhabited FinT0Top :=
  ⟨of PUnit⟩

instance instLargeCategory : LargeCategory FinT0Top :=
  inferInstanceAs <| Category (InducedCategory _ toTopCat)

instance instConcreteCategory : ConcreteCategory FinT0Top (fun X Y ↦ C(X, Y)) :=
  inferInstanceAs <| ConcreteCategory (InducedCategory _ toTopCat) _

instance instHasForgetToTopCat : HasForget₂ FinT0Top TopCat :=
  inferInstanceAs <| HasForget₂ (InducedCategory _ toTopCat) _

/-- Turn a continuous map into a morphism in `FinT0Top`. -/
abbrev ofHom {X Y : Type u} [TopologicalSpace X] [Fintype X] [T0Space X]
    [TopologicalSpace Y] [Fintype Y] [T0Space Y] (f : C(X, Y)) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := FinT0Top) f

@[simp]
lemma hom_hom_id {X : FinT0Top} : (𝟙 X : X ⟶ X).hom.hom = ContinuousMap.id X := by
  rfl

@[simp]
lemma hom_hom_comp {X Y Z : FinT0Top} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom.hom = g.hom.hom.comp f.hom.hom := by
  rfl

@[ext]
lemma hom_ext {X Y : FinT0Top} {f g : X ⟶ Y} (hf : f.hom.hom = g.hom.hom) : f = g :=
  InducedCategory.hom_ext (TopCat.ext fun x ↦ congrArg (fun h : C(X, Y) ↦ h x) hf)

@[simp]
lemma hom_hom_ofHom {X Y : Type u} [TopologicalSpace X] [Fintype X] [T0Space X]
    [TopologicalSpace Y] [Fintype Y] [T0Space Y] (f : C(X, Y)) :
    (ofHom f).hom.hom = f := by
  rfl

/-- Construct an isomorphism in `FinT0Top` from a homeomorphism. -/
@[expose] def Iso.mk {X Y : FinT0Top.{u}} (e : X ≃ₜ Y) : X ≅ Y where
  hom := ofHom ⟨e, e.continuous⟩
  inv := ofHom ⟨e.symm, e.symm.continuous⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

@[simp]
lemma Iso.mk_hom {X Y : FinT0Top.{u}} (e : X ≃ₜ Y) :
    (Iso.mk e).hom = ofHom ⟨e, e.continuous⟩ := by
  rfl

@[simp]
lemma Iso.mk_inv {X Y : FinT0Top.{u}} (e : X ≃ₜ Y) :
    (Iso.mk e).inv = ofHom ⟨e.symm, e.symm.continuous⟩ := by
  rfl

end FinT0Top

/-- The specialization order of a finite type is finite. -/
local instance instFintypeSpecialization (α : Type u) [Fintype α] :
    Fintype (Specialization α) :=
  Fintype.ofEquiv α Specialization.toEquiv

/-- The upper-set topology wrapper of a finite type is finite. -/
local instance instFintypeWithUpperSet (α : Type u) [Fintype α] :
    Fintype (WithUpperSet α) :=
  Fintype.ofEquiv α WithUpperSet.toUpperSet

/-- The upper-set topology on a partial order is $T_0$. -/
local instance instT0SpaceWithUpperSet (P : Type u) [PartialOrder P] :
    T0Space (WithUpperSet P) :=
  t0Space_withUpperSet P

/-- The functor sending a finite $T_0$ space to its specialization partial order. -/
@[expose] def finT0TopToFinPartOrd : FinT0Top.{u} ⥤ FinPartOrd.{u} where
  obj X := FinPartOrd.of (Specialization X)
  map f := FinPartOrd.ofHom (Specialization.map f.hom.hom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The functor equipping a finite partial order with its upper-set (Alexandrov) topology. -/
@[expose] def finPartOrdToFinT0Top : FinPartOrd.{u} ⥤ FinT0Top.{u} where
  obj P := FinT0Top.of (WithUpperSet P)
  map f := FinT0Top.ofHom (WithUpperSet.map f.hom.hom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp]
lemma finT0TopToFinPartOrd_obj_carrier (X : FinT0Top.{u}) :
    (finT0TopToFinPartOrd.obj X : Type u) = Specialization X := by
  rfl

@[simp]
lemma finPartOrdToFinT0Top_obj_carrier (P : FinPartOrd.{u}) :
    (finPartOrdToFinT0Top.obj P : Type u) = WithUpperSet P := by
  rfl

/-- **Alexandrov--McCord equivalence**: the category of finite $T_0$ topological spaces is
equivalent to the category of finite partial orders. -/
def finT0TopEquivFinPartOrd : FinT0Top.{u} ≌ FinPartOrd.{u} where
  functor := finT0TopToFinPartOrd
  inverse := finPartOrdToFinT0Top
  unitIso :=
    NatIso.ofComponents
      (fun X ↦ FinT0Top.Iso.mk (homeoWithUpperSetTopologyorderIso X))
      (fun f ↦ by
        apply FinT0Top.hom_ext
        ext x
        rfl)
  counitIso :=
    NatIso.ofComponents
      (fun P ↦ FinPartOrd.Iso.mk (orderIsoSpecializationWithUpperSetTopology P).symm)
      (fun f ↦ by
        apply FinPartOrd.hom_ext
        ext p
        rfl)
  functor_unitIso_comp X := by
    apply FinPartOrd.hom_ext
    ext x
    rfl

end AlexandrovEquivalence

/-! ### Part 2: Poset standard-resolution cochain complex and cohomology -/

section PosetCohomology

/-- A strict `n`-chain in a partial order `P` is a strictly increasing sequence
`c 0 < c 1 < ... < c n`, represented as an order embedding `Fin (n + 1) ↪o P`. -/
abbrev PosetStrictChain (P : Type u) [PartialOrder P] (n : ℕ) : Type u :=
  Fin (n + 1) ↪o P

/-- The `i`-th face of a strict `(n + 1)`-chain, obtained by omitting index `i`. -/
@[expose] def PosetStrictChain.face {P : Type u} [PartialOrder P] {n : ℕ}
    (c : PosetStrictChain P (n + 1)) (i : Fin (n + 2)) : PosetStrictChain P n :=
  (Fin.succAboveOrderEmb i).trans c

@[simp]
lemma PosetStrictChain.face_apply {P : Type u} [PartialOrder P] {n : ℕ}
    (c : PosetStrictChain P (n + 1)) (i : Fin (n + 2)) (k : Fin (n + 1)) :
    c.face i k = c (i.succAbove k) := by
  rfl

private lemma succAbove_succ_comp_succAbove {n : ℕ} (i j : Fin (n + 2)) (k : Fin (n + 1))
    (hij : i ≤ j) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  rcases lt_or_ge k.castSucc i with hki | hik
  · have hkj : k.castSucc < j := lt_of_lt_of_le hki hij
    have h1 : i.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt i k hki
    have h2 : j.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt j k hkj
    rw [h1, h2]
    have hkj' : k.castSucc.castSucc < j.succ := by
      exact lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hkj) j.castSucc_lt_succ
    have hki' : k.castSucc.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hki
    rw [Fin.succAbove_of_castSucc_lt j.succ k.castSucc hkj',
      Fin.succAbove_of_castSucc_lt i.castSucc k.castSucc hki']
  · have h1 : i.succAbove k = k.succ := Fin.succAbove_of_le_castSucc i k hik
    rw [h1]
    rcases lt_or_ge k.castSucc j with hkj | hjk
    · have h2 : j.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt j k hkj
      rw [h2]
      have hkj' : k.succ.castSucc < j.succ := by
        change k.val + 1 < j.val + 1
        exact Nat.succ_lt_succ hkj
      have hik' : i.castSucc ≤ k.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr hik
      rw [Fin.succAbove_of_castSucc_lt j.succ k.succ hkj',
        Fin.succAbove_of_le_castSucc i.castSucc k.castSucc hik']
      rfl
    · have h2 : j.succAbove k = k.succ := Fin.succAbove_of_le_castSucc j k hjk
      rw [h2]
      have hjk' : j.succ ≤ k.succ.castSucc := by
        change j.val + 1 ≤ k.val + 1
        exact Nat.succ_le_succ hjk
      have hik' : i.castSucc ≤ k.succ.castSucc := by
        exact le_trans (Fin.castSucc_le_castSucc_iff.mpr hik)
          (le_of_lt (Fin.castSucc_lt_castSucc_iff.mpr k.castSucc_lt_succ))
      rw [Fin.succAbove_of_le_castSucc j.succ k.succ hjk',
        Fin.succAbove_of_le_castSucc i.castSucc k.succ hik']

/-- Simplicial face identity: for `i ≤ j`, omitting `j.succ` then `i` agrees with omitting
`i.castSucc` then `j`. -/
lemma PosetStrictChain.face_face_of_le {P : Type u} [PartialOrder P] {n : ℕ}
    (c : PosetStrictChain P (n + 2)) (i : Fin (n + 2)) (j : Fin (n + 2)) (hij : i ≤ j) :
    (c.face j.succ).face i = (c.face i.castSucc).face j := by
  ext k
  simp only [face_apply]
  congr 1
  exact succAbove_succ_comp_succAbove i j k hij

/-- An `n`-cochain on a partial order `P` with coefficients in `R`. -/
abbrev PosetCochain (P : Type u) [PartialOrder P] (R : Type v) (n : ℕ) :
    Type (max u v) :=
  PosetStrictChain P n → R

/-- The coboundary operator `δⁿ : Cⁿ(P, R) →ₗ[R] Cⁿ⁺¹(P, R)` of the poset standard cochain
complex, given by `(δⁿ x) c = ∑ i, (-1)^i * x (c.face i)`. -/
def posetCoboundary (P : Type u) [PartialOrder P] (R : Type v) [Ring R] (n : ℕ) :
    PosetCochain P R n →ₗ[R] PosetCochain P R (n + 1) where
  toFun x c := ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * x (c.face i)
  map_add' x y := by
    ext c
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm : (-1 : R) ^ (i : ℕ) * r = r * (-1 : R) ^ (i : ℕ) :=
      (Commute.neg_one_left r).pow_left (i : ℕ)
    rw [← mul_assoc, hcomm, mul_assoc]

@[simp]
lemma posetCoboundary_apply (P : Type u) [PartialOrder P] (R : Type v) [Ring R] (n : ℕ)
    (x : PosetCochain P R n) (c : PosetStrictChain P (n + 1)) :
    posetCoboundary P R n x c = ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * x (c.face i) := by
  rfl

/-- The coboundary operator squares to zero: `δⁿ⁺¹ ∘ δⁿ = 0`. -/
theorem posetCoboundary_comp_posetCoboundary (P : Type u) [PartialOrder P] (R : Type v)
    [Ring R] (n : ℕ) :
    (posetCoboundary P R (n + 1)).comp (posetCoboundary P R n) = 0 := by
  ext x c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, posetCoboundary_apply,
    Finset.mul_sum]
  let f : Fin (n + 3) → Fin (n + 2) → R :=
    fun j i ↦ (-1 : R) ^ (j : ℕ) * ((-1 : R) ^ (i : ℕ) * x ((c.face j).face i))
  change ∑ j : Fin (n + 3), ∑ i : Fin (n + 2), f j i = 0
  rw [← Fintype.sum_prod_type']
  let s₁ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter fun p ↦ p.2.castSucc < p.1
  let s₂ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter fun p ↦ ¬ (p.2.castSucc < p.1)
  have hpart :
      ∑ p : Fin (n + 3) × Fin (n + 2), f p.1 p.2 =
        (∑ p ∈ s₁, f p.1 p.2) + (∑ p ∈ s₂, f p.1 p.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (n + 3) × Fin (n + 2) ↦
      p.2.castSucc < p.1)]
  rw [hpart]
  have hne0 : ∀ p ∈ s₁, p.1 ≠ 0 := by
    intro p hp h0
    have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
    rw [h0] at hlt
    exact Fin.not_lt_zero _ hlt
  have hbij : ∑ p ∈ s₁, f p.1 p.2 = -(∑ p ∈ s₂, f p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp ↦ (p.2.castSucc, p.1.pred (hne0 p hp))) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [not_lt]
      have h1 : p.2.val ≤ (p.1.pred (hne0 p hp)).val := by
        rw [Fin.val_pred]
        exact Nat.le_sub_one_of_lt hlt
      exact h1
    · intro p₁ hp₁ p₂ hp₂ heq
      have hfst : p₁.2 = p₂.2 := Fin.castSucc_injective _ (congrArg Prod.fst heq)
      have hsnd : p₁.1.pred (hne0 p₁ hp₁) = p₂.1.pred (hne0 p₂ hp₂) := congrArg Prod.snd heq
      have h1 : p₁.1 = p₂.1 := by
        rw [← Fin.succ_pred p₁.1 (hne0 p₁ hp₁), ← Fin.succ_pred p₂.1 (hne0 p₂ hp₂), hsnd]
      exact Prod.ext h1 hfst
    · intro q hq
      have hle : q.1 ≤ q.2.castSucc := not_lt.mp (Finset.mem_filter.mp hq).2
      have hq1_lt : q.1.val < n + 2 := lt_of_le_of_lt hle q.2.isLt
      let i : Fin (n + 2) := ⟨q.1.val, hq1_lt⟩
      refine ⟨(q.2.succ, i), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change q.1.val < q.2.val + 1
        exact Nat.lt_succ_of_le hle
      · ext
        · rfl
        · simp [Fin.pred_succ]
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      set j : Fin (n + 2) := p.1.pred (hne0 p hp)
      have hp1 : p.1 = j.succ := (Fin.succ_pred p.1 (hne0 p hp)).symm
      have hij : p.2 ≤ j := by
        change p.2.val ≤ j.val
        have : p.2.val < j.val + 1 := by simpa [hp1] using hlt
        exact Nat.lt_succ_iff.mp this
      have hface : (c.face p.1).face p.2 = (c.face p.2.castSucc).face j := by
        rw [hp1]
        exact c.face_face_of_le p.2 j hij
      dsimp only [f]
      rw [hface, hp1]
      simp only [Fin.val_succ, Fin.val_castSucc, pow_succ, ← mul_assoc]
      have hsign : (-1 : R) ^ (j : ℕ) * (-1 : R) * (-1 : R) ^ (p.2 : ℕ) =
          -((-1 : R) ^ (p.2 : ℕ) * (-1 : R) ^ (j : ℕ)) := by
        rw [← pow_succ, ← pow_add, ← pow_add, add_right_comm, Nat.add_comm (j : ℕ) (p.2 : ℕ),
          pow_succ, mul_neg_one]
      rw [hsign, neg_mul]
  rw [hbij, neg_add_cancel]

/-- The poset standard-resolution cochain complex in `ModuleCat.{max u v} R`. -/
@[expose] def posetCochainComplex (P : Type u) [PartialOrder P] (R : Type v) [Ring R] :
    CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of R (PosetCochain P R n))
    (fun n ↦ ModuleCat.ofHom (posetCoboundary P R n))
    (fun n ↦ by
      ext x
      exact congrFun (congrArg (fun f : _ →ₗ[R] _ ↦ f x)
        (posetCoboundary_comp_posetCoboundary P R n)) _)

@[simp]
lemma posetCochainComplex_X (P : Type u) [PartialOrder P] (R : Type v) [Ring R] (n : ℕ) :
    (posetCochainComplex P R).X n = ModuleCat.of R (PosetCochain P R n) := by
  rfl

@[simp]
lemma posetCochainComplex_d (P : Type u) [PartialOrder P] (R : Type v) [Ring R] (n : ℕ) :
    (posetCochainComplex P R).d n (n + 1) = ModuleCat.ofHom (posetCoboundary P R n) := by
  simp [posetCochainComplex]

/-- The `R`-submodule of `n`-cocycles `ker δⁿ ⊆ Cⁿ(P, R)`. -/
@[expose] def posetCocycles (P : Type u) [PartialOrder P] (R : Type v) [Ring R] (n : ℕ) :
    Submodule R (PosetCochain P R n) :=
  LinearMap.ker (posetCoboundary P R n)

/-- The `R`-submodule of `n`-coboundaries (`⊥` for `n = 0`, `range δⁿ⁻¹` for `n ≥ 1`). -/
@[expose] def posetCoboundaries (P : Type u) [PartialOrder P] (R : Type v) [Ring R] :
    (n : ℕ) → Submodule R (PosetCochain P R n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (posetCoboundary P R n)

/-- Definitional unfolding of `posetCocycles`. -/
lemma posetCocycles_def (P : Type u) [PartialOrder P] (R : Type v) [Ring R] (n : ℕ) :
    posetCocycles P R n = LinearMap.ker (posetCoboundary P R n) := rfl

/-- In degree `0`, `posetCoboundaries` is `⊥`. -/
@[simp] lemma posetCoboundaries_zero (P : Type u) [PartialOrder P] (R : Type v) [Ring R] :
    posetCoboundaries P R 0 = ⊥ := rfl

/-- In degree `n + 1`, `posetCoboundaries` is `range δⁿ`. -/
@[simp] lemma posetCoboundaries_succ (P : Type u) [PartialOrder P] (R : Type v) [Ring R] (n : ℕ) :
    posetCoboundaries P R (n + 1) = LinearMap.range (posetCoboundary P R n) := rfl

/-- Every `n`-coboundary is an `n`-cocycle. -/
lemma posetCoboundaries_le_posetCocycles (P : Type u) [PartialOrder P] (R : Type v) [Ring R]
    (n : ℕ) :
    posetCoboundaries P R n ≤ posetCocycles P R n := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨x, rfl⟩
    change (posetCoboundary P R (n + 1)).comp (posetCoboundary P R n) x = 0
    rw [posetCoboundary_comp_posetCoboundary]
    rfl

/-- Explicit `n`-th poset cohomology `Hⁿ(P, R) = ker δⁿ ⧸ im δⁿ⁻¹`. -/
abbrev PosetCohomology (P : Type u) [PartialOrder P] (R : Type v) [Ring R] (n : ℕ) :
    Type (max u v) :=
  posetCocycles P R n ⧸ (posetCoboundaries P R n).comap (posetCocycles P R n).subtype

/-- Explicit identification of degree-`0` poset cohomology with `ker δ⁰`. -/
def posetCohomologyZeroEquiv (P : Type u) [PartialOrder P] (R : Type v) [Ring R] :
    PosetCohomology P R 0 ≃ₗ[R] LinearMap.ker (posetCoboundary P R 0) :=
  Submodule.quotEquivOfEqBot _ (by simp [posetCoboundaries])

/-- Canonical isomorphism between explicit `PosetCohomology P R n` and the categorical homology
`(posetCochainComplex P R).homology n`. -/
noncomputable def posetCohomologyIsoHomology (P : Type u) [PartialOrder P] (R : Type v) [Ring R]
    (n : ℕ) :
    ModuleCat.of R (PosetCohomology P R n) ≅ (posetCochainComplex P R).homology n := by
  cases n with
  | zero =>
    let S := (posetCochainComplex P R).sc' 0 0 1
    have hg : S.g = ModuleCat.ofHom (posetCoboundary P R 0) := posetCochainComplex_d P R 0
    have hf : S.f = 0 := (posetCochainComplex P R).shape 0 0 (by simp)
    let eker : posetCocycles P R 0 ≃ₗ[R] LinearMap.ker S.g.hom :=
      { toFun := fun x ↦ ⟨x.1, by
          change S.g x.1 = 0
          rw [hg]
          exact x.2⟩
        invFun := fun x ↦ ⟨x.1, by
          let v : PosetCochain P R 0 := x.1
          have hx : S.g v = 0 := x.2
          rwa [hg] at hx⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrange : LinearMap.range S.moduleCatToCycles = ⊥ := by
      ext ⟨z, hz⟩
      simp only [LinearMap.mem_range, Submodule.mem_bot]
      constructor
      · rintro ⟨x, hx⟩
        ext
        have := congrArg Subtype.val hx
        simpa [ShortComplex.moduleCatToCycles, hf] using this.symm
      · intro hz0
        refine ⟨0, ?_⟩
        ext
        simpa [ShortComplex.moduleCatToCycles, hf] using (congrArg Subtype.val hz0).symm
    let e : PosetCohomology P R 0 ≃ₗ[R]
        LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles :=
      (posetCohomologyZeroEquiv P R).trans
        (eker.trans (Submodule.quotEquivOfEqBot _ hrange).symm)
    exact e.toModuleIso ≪≫ S.moduleCatHomologyIso.symm ≪≫
      ((posetCochainComplex P R).homologyIsoSc' 0 0 1 (by simp) (by simp)).symm
  | succ m =>
    let S := (posetCochainComplex P R).sc' m (m + 1) (m + 2)
    have hg : S.g = ModuleCat.ofHom (posetCoboundary P R (m + 1)) :=
      posetCochainComplex_d P R (m + 1)
    have hf : S.f = ModuleCat.ofHom (posetCoboundary P R m) := posetCochainComplex_d P R m
    let eker : posetCocycles P R (m + 1) ≃ₗ[R] LinearMap.ker S.g.hom :=
      { toFun := fun x ↦ ⟨x.1, by
          change S.g x.1 = 0
          rw [hg]
          exact x.2⟩
        invFun := fun x ↦ ⟨x.1, by
          let v : PosetCochain P R (m + 1) := x.1
          have hx : S.g v = 0 := x.2
          rwa [hg] at hx⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hmap : ((posetCoboundaries P R (m + 1)).comap (posetCocycles P R (m + 1)).subtype).map
        eker.toLinearMap = LinearMap.range S.moduleCatToCycles := by
      ext ⟨z, hz⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
        posetCoboundaries, LinearMap.mem_range]
      constructor
      · rintro ⟨⟨w, _⟩, ⟨x, hxw⟩, hweq⟩
        have hwz : w = z := congrArg Subtype.val hweq
        refine ⟨x, ?_⟩
        ext
        change S.f x = z
        rw [hf]
        exact hxw.trans hwz
      · rintro ⟨x, hx⟩
        have hxz : posetCoboundary P R m x = z := by
          have hx' : S.f x = z := congrArg Subtype.val hx
          rwa [hf] at hx'
        have hz' : posetCoboundary P R (m + 1) z = 0 := by
          have hz0 : S.g z = 0 := hz
          rwa [hg] at hz0
        exact ⟨⟨z, hz'⟩, ⟨x, hxz⟩, rfl⟩
    let equot : PosetCohomology P R (m + 1) ≃ₗ[R]
        LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles :=
      Submodule.Quotient.equiv _ _ eker hmap
    exact equot.toModuleIso ≪≫ S.moduleCatHomologyIso.symm ≪≫
      ((posetCochainComplex P R).homologyIsoSc' m (m + 1) (m + 2) (by simp) (by simp)).symm

/-- Linear equivalence between explicit `PosetCohomology P R n` and
`(posetCochainComplex P R).homology n`. -/
noncomputable def posetCohomologyEquivHomology (P : Type u) [PartialOrder P] (R : Type v)
    [Ring R] (n : ℕ) :
    PosetCohomology P R n ≃ₗ[R] (posetCochainComplex P R).homology n :=
  (posetCohomologyIsoHomology P R n).toLinearEquiv

/-- A monotone map `f : P →o Q` preserves strict monotonicity of a strict chain `c` if and only
if `f` does not identify any two consecutive vertices of `c`. -/
lemma strictMono_comp_orderEmb_iff {P : Type u} [PartialOrder P] {Q : Type w} [PartialOrder Q]
    {n : ℕ} (f : P →o Q) (c : PosetStrictChain P n) :
    StrictMono (f ∘ c) ↔ ∀ i : Fin n, f (c i.castSucc) ≠ f (c i.succ) := by
  constructor
  · intro h i
    exact ne_of_lt (h i.castSucc_lt_succ)
  · intro h
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    exact lt_of_le_of_ne (f.monotone (c.monotone (le_of_lt i.castSucc_lt_succ))) (h i)

/-- Contravariant pullback of poset cochains along a monotone map `f : P →o Q`. -/
noncomputable def posetCochainMap (R : Type v) [Ring R] {P : Type u} [PartialOrder P]
    {Q : Type w} [PartialOrder Q] (f : P →o Q) (n : ℕ) :
    PosetCochain Q R n →ₗ[R] PosetCochain P R n where
  toFun y c := by
    classical
    exact if h : StrictMono (f ∘ c) then y (OrderEmbedding.ofStrictMono (f ∘ c) h) else 0
  map_add' y₁ y₂ := by
    classical
    ext c
    by_cases h : StrictMono (f ∘ c) <;> simp [h]
  map_smul' r y := by
    classical
    ext c
    by_cases h : StrictMono (f ∘ c) <;> simp [h]

@[simp]
lemma posetCochainMap_apply_of_strictMono (R : Type v) [Ring R] {P : Type u} [PartialOrder P]
    {Q : Type w} [PartialOrder Q] (f : P →o Q) (n : ℕ) (y : PosetCochain Q R n)
    (c : PosetStrictChain P n) (h : StrictMono (f ∘ c)) :
    posetCochainMap R f n y c = y (OrderEmbedding.ofStrictMono (f ∘ c) h) := by
  classical
  change (if h' : StrictMono (f ∘ c) then y (OrderEmbedding.ofStrictMono (f ∘ c) h') else 0) = _
  simp only [h, ↓reduceDIte]

@[simp]
lemma posetCochainMap_apply_of_not_strictMono (R : Type v) [Ring R] {P : Type u} [PartialOrder P]
    {Q : Type w} [PartialOrder Q] (f : P →o Q) (n : ℕ) (y : PosetCochain Q R n)
    (c : PosetStrictChain P n) (h : ¬ StrictMono (f ∘ c)) :
    posetCochainMap R f n y c = 0 := by
  classical
  change (if h' : StrictMono (f ∘ c) then y (OrderEmbedding.ofStrictMono (f ∘ c) h') else 0) = _
  simp only [h, ↓reduceDIte]

/-- Pullback of cochains along the identity monotone map is the identity. -/
@[simp]
lemma posetCochainMap_id (P : Type u) [PartialOrder P] (R : Type v) [Ring R] (n : ℕ) :
    posetCochainMap R (OrderHom.id : P →o P) n = LinearMap.id := by
  ext y c
  have h : StrictMono ((OrderHom.id : P →o P) ∘ c) := c.strictMono
  rw [posetCochainMap_apply_of_strictMono R _ n y c h]
  rfl

/-- Pullback of cochains is contravariantly functorial in monotone maps. -/
lemma posetCochainMap_comp (R : Type v) [Ring R] {P : Type u} [PartialOrder P]
    {Q : Type w} [PartialOrder Q] {S : Type*} [PartialOrder S]
    (g : Q →o S) (f : P →o Q) (n : ℕ) :
    posetCochainMap R (g.comp f) n = (posetCochainMap R f n).comp (posetCochainMap R g n) := by
  ext z c
  simp only [LinearMap.comp_apply]
  by_cases hgf : StrictMono ((g.comp f) ∘ c)
  · have hf : StrictMono (f ∘ c) := by
      intro i j hij
      refine lt_of_le_of_ne (f.monotone (c.monotone (le_of_lt hij))) ?_
      intro heq
      have hlt : g (f (c i)) < g (f (c j)) := hgf hij
      have heq' : f (c i) = f (c j) := heq
      rw [heq'] at hlt
      exact lt_irrefl _ hlt
    have hg : StrictMono (g ∘ (OrderEmbedding.ofStrictMono (f ∘ c) hf)) := hgf
    rw [posetCochainMap_apply_of_strictMono R (g.comp f) n z c hgf,
      posetCochainMap_apply_of_strictMono R f n _ c hf,
      posetCochainMap_apply_of_strictMono R g n z _ hg]
    congr 1
  · rw [posetCochainMap_apply_of_not_strictMono R (g.comp f) n z c hgf]
    by_cases hf : StrictMono (f ∘ c)
    · have hg : ¬ StrictMono (g ∘ (OrderEmbedding.ofStrictMono (f ∘ c) hf)) := hgf
      rw [posetCochainMap_apply_of_strictMono R f n _ c hf,
        posetCochainMap_apply_of_not_strictMono R g n z _ hg]
    · rw [posetCochainMap_apply_of_not_strictMono R f n _ c hf]

/-- Pullback of cochains along a monotone map commutes with the coboundary operator. -/
theorem posetCoboundary_comp_posetCochainMap (R : Type v) [Ring R] {P : Type u} [PartialOrder P]
    {Q : Type w} [PartialOrder Q] (f : P →o Q) (n : ℕ) :
    (posetCoboundary P R n).comp (posetCochainMap R f n) =
      (posetCochainMap R f (n + 1)).comp (posetCoboundary Q R n) := by
  classical
  ext y c
  simp only [LinearMap.comp_apply, posetCoboundary_apply]
  by_cases h : StrictMono (f ∘ c)
  · rw [posetCochainMap_apply_of_strictMono R f (n + 1) _ c h, posetCoboundary_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : StrictMono (f ∘ c.face j) := h.comp (Fin.succAboveOrderEmb j).strictMono
    rw [posetCochainMap_apply_of_strictMono R f n y (c.face j) hj]
    congr 2
  · rw [posetCochainMap_apply_of_not_strictMono R f (n + 1) _ c h]
    have hnot : ¬ ∀ i : Fin (n + 1), f (c i.castSucc) ≠ f (c i.succ) :=
      fun hall ↦ h ((strictMono_comp_orderEmb_iff f c).mpr hall)
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin (n + 2))),
        j ∉ ({k.castSucc, k.succ} : Finset (Fin (n + 2))) →
        (-1 : R) ^ (j : ℕ) * posetCochainMap R f n y (c.face j) = 0 := by
      intro j _ hjmem
      have hne1 : j ≠ k.castSucc := fun h1 ↦ hjmem (by simp [h1])
      have hne2 : j ≠ k.succ := fun h2 ↦ hjmem (by simp [h2])
      have hnot_sm : ¬ StrictMono (f ∘ c.face j) := by
        intro hsm
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne1.symm
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hne2.symm
        have hab : a ≠ b := by
          intro h'
          rw [h', hb] at ha
          exact (ne_of_lt k.castSucc_lt_succ) ha.symm
        have heq : (f ∘ c.face j) a = (f ∘ c.face j) b := by
          simp only [Function.comp_apply, PosetStrictChain.face_apply, ha, hb]
          exact hk
        exact hab (hsm.injective heq)
      rw [posetCochainMap_apply_of_not_strictMono R f n y (c.face j) hnot_sm, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ ({k.castSucc, k.succ} : Finset (Fin (n + 2))))
      hzero]
    rw [Finset.sum_pair (ne_of_lt k.castSucc_lt_succ)]
    have hface_eq : (f ∘ c.face k.castSucc : Fin (n + 1) → Q) = f ∘ c.face k.succ := by
      funext m
      simp only [Function.comp_apply, PosetStrictChain.face_apply]
      rcases lt_trichotomy m k with hlt | rfl | hgt
      · have h1 : m.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
        have h2 : m.castSucc < k.succ := lt_trans h1 k.castSucc_lt_succ
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
      · rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
          Fin.succAbove_of_castSucc_lt _ _ m.castSucc_lt_succ]
        exact hk.symm
      · have h1 : k.castSucc ≤ m.castSucc := Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hgt)
        have h2 : k.succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
    have hval_eq :
        posetCochainMap R f n y (c.face k.castSucc) = posetCochainMap R f n y (c.face k.succ) := by
      by_cases h1 : StrictMono (f ∘ c.face k.castSucc)
      · have h2 : StrictMono (f ∘ c.face k.succ) := hface_eq ▸ h1
        rw [posetCochainMap_apply_of_strictMono R f n y _ h1,
          posetCochainMap_apply_of_strictMono R f n y _ h2]
        congr 1
        ext m
        exact congrFun hface_eq m
      · have h2 : ¬ StrictMono (f ∘ c.face k.succ) := fun h2' ↦ h1 (hface_eq.symm ▸ h2')
        rw [posetCochainMap_apply_of_not_strictMono R f n y _ h1,
          posetCochainMap_apply_of_not_strictMono R f n y _ h2]
    rw [hval_eq]
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, add_neg_cancel]

/-- The cochain complex morphism induced by a monotone map `f : P →o Q`. -/
noncomputable def posetCochainComplexMap (R : Type v) [Ring R] {P Q : Type u}
    [PartialOrder P] [PartialOrder Q] (f : P →o Q) :
    posetCochainComplex Q R ⟶ posetCochainComplex P R where
  f n := ModuleCat.ofHom (posetCochainMap R f n)
  comm' n m hnm := by
    have hm : n + 1 = m := hnm
    subst hm
    rw [posetCochainComplex_d, posetCochainComplex_d]
    apply ModuleCat.hom_ext
    exact posetCoboundary_comp_posetCochainMap R f n

/-- Induced contravariant linear map on explicit poset cohomology for a monotone map
`f : P →o Q`. -/
noncomputable def posetCohomologyMap (R : Type v) [Ring R] {P : Type u} [PartialOrder P]
    {Q : Type w} [PartialOrder Q] (f : P →o Q) (n : ℕ) :
    PosetCohomology Q R n →ₗ[R] PosetCohomology P R n :=
  Submodule.mapQ
    ((posetCoboundaries Q R n).comap (posetCocycles Q R n).subtype)
    ((posetCoboundaries P R n).comap (posetCocycles P R n).subtype)
    (LinearMap.restrict (posetCochainMap R f n) (p := posetCocycles Q R n)
      (q := posetCocycles P R n) fun y hy ↦ by
        change posetCoboundary P R n (posetCochainMap R f n y) = 0
        have h := congrArg (fun g : _ →ₗ[R] _ ↦ g y)
          (posetCoboundary_comp_posetCochainMap R f n)
        simp only [LinearMap.comp_apply] at h
        rw [h, LinearMap.mem_ker.mp hy, map_zero])
    (by
      intro y hy
      cases n with
      | zero =>
        simp only [Submodule.mem_comap, Submodule.subtype_apply, posetCoboundaries,
          Submodule.mem_bot] at hy ⊢
        simp [hy]
      | succ m =>
        simp only [Submodule.mem_comap, Submodule.subtype_apply, posetCoboundaries,
          LinearMap.mem_range] at hy ⊢
        obtain ⟨x, hx⟩ := hy
        refine ⟨posetCochainMap R f m x, ?_⟩
        have h := congrArg (fun g : _ →ₗ[R] _ ↦ g x)
          (posetCoboundary_comp_posetCochainMap R f m)
        simp only [LinearMap.comp_apply] at h
        simpa [hx] using h)

/-- Evaluation of `posetCohomologyMap` on a cocycle cohomology class. -/
lemma posetCohomologyMap_mk (R : Type v) [Ring R] {P : Type u} [PartialOrder P]
    {Q : Type w} [PartialOrder Q] (f : P →o Q) (n : ℕ) (x : posetCocycles Q R n) :
    posetCohomologyMap R f n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨posetCochainMap R f n x.1, by
          change posetCoboundary P R n (posetCochainMap R f n x.1) = 0
          have h := congrArg (fun g : _ →ₗ[R] _ ↦ g x.1)
            (posetCoboundary_comp_posetCochainMap R f n)
          simp only [LinearMap.comp_apply] at h
          rw [h, LinearMap.mem_ker.mp x.2, map_zero]⟩ := by
  rfl

@[simp]
lemma posetCohomologyMap_id (P : Type u) [PartialOrder P] (R : Type v) [Ring R] (n : ℕ) :
    posetCohomologyMap R (OrderHom.id : P →o P) n = LinearMap.id := by
  apply Submodule.linearMap_qext
  ext y
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, posetCohomologyMap, Submodule.mapQ_apply,
    LinearMap.id_apply]
  congr 1
  ext c
  simp [posetCochainMap_id]

lemma posetCohomologyMap_comp (R : Type v) [Ring R] {P : Type u} [PartialOrder P]
    {Q : Type w} [PartialOrder Q] {S : Type*} [PartialOrder S]
    (g : Q →o S) (f : P →o Q) (n : ℕ) :
    posetCohomologyMap R (g.comp f) n =
      (posetCohomologyMap R f n).comp (posetCohomologyMap R g n) := by
  apply Submodule.linearMap_qext
  ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, posetCohomologyMap, Submodule.mapQ_apply]
  congr 1
  ext c
  simp [posetCochainMap_comp]

/-- An order isomorphism `e : P ≃o Q` induces an `R`-linear isomorphism on poset cohomology in
every degree. -/
noncomputable def posetCohomologyEquivOfOrderIso (R : Type v) [Ring R] {P : Type u}
    [PartialOrder P] {Q : Type w} [PartialOrder Q] (e : P ≃o Q) (n : ℕ) :
    PosetCohomology Q R n ≃ₗ[R] PosetCohomology P R n :=
  LinearEquiv.ofLinearMap
    (posetCohomologyMap R (e : P →o Q) n)
    (posetCohomologyMap R (e.symm : Q →o P) n)
    (by
      rw [← posetCohomologyMap_comp]
      have h : (e.symm : Q →o P).comp (e : P →o Q) = OrderHom.id := by
        ext x
        exact e.symm_apply_apply x
      rw [h, posetCohomologyMap_id])
    (by
      rw [← posetCohomologyMap_comp]
      have h : (e : P →o Q).comp (e.symm : Q →o P) = OrderHom.id := by
        ext x
        exact e.apply_symm_apply x
      rw [h, posetCohomologyMap_id])

/-- Prepend the bottom element `⊥` to a strict `n`-chain whose first entry is strictly above `⊥`. -/
private def PosetStrictChain.prependBot {P : Type u} [PartialOrder P] [OrderBot P] {n : ℕ}
    (c : PosetStrictChain P n) (h0 : ⊥ < c 0) : PosetStrictChain P (n + 1) :=
  OrderEmbedding.ofStrictMono (Fin.cons ⊥ c) (by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    refine Fin.cases ?_ ?_ i
    · simpa using h0
    · intro j
      simp [c.strictMono j.castSucc_lt_succ])

private lemma PosetStrictChain.prependBot_face_zero {P : Type u} [PartialOrder P] [OrderBot P]
    {n : ℕ} (c : PosetStrictChain P n) (h0 : ⊥ < c 0) :
    (c.prependBot h0).face 0 = c := by
  ext k
  simp [PosetStrictChain.face_apply, PosetStrictChain.prependBot]

private lemma PosetStrictChain.prependBot_face_succ {P : Type u} [PartialOrder P] [OrderBot P]
    {n : ℕ} (c : PosetStrictChain P (n + 1)) (h0 : ⊥ < c 0) (j : Fin (n + 2)) :
    (c.prependBot h0).face j.succ =
      (c.face j).prependBot (lt_of_lt_of_le h0 (c.monotone (Fin.zero_le _))) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [PosetStrictChain.face_apply, PosetStrictChain.prependBot]
  · intro m
    simp [PosetStrictChain.face_apply, PosetStrictChain.prependBot]

/-- If `P` has a least element `⊥`, then every positive-degree cocycle is a coboundary
(`ker δⁿ⁺¹ = range δⁿ`). -/
theorem posetCoboundary_exact_of_orderBot (P : Type u) [PartialOrder P] [OrderBot P] (R : Type v)
    [Ring R] (n : ℕ) (x : PosetCochain P R (n + 1)) (hx : posetCoboundary P R (n + 1) x = 0) :
    ∃ y : PosetCochain P R n, posetCoboundary P R n y = x := by
  classical
  let h : PosetCochain P R (n + 1) → PosetCochain P R n :=
    fun z c ↦ if h0 : ⊥ < c 0 then z (c.prependBot h0) else 0
  refine ⟨h x, ?_⟩
  ext c
  rw [posetCoboundary_apply]
  rcases eq_or_lt_of_le (bot_le : (⊥ : P) ≤ c 0) with hc0 | hc0
  · rw [Fin.sum_univ_succ]
    have h0 : ⊥ < (c.face 0) 0 := by
      simp only [PosetStrictChain.face_apply, Fin.succAbove_zero]
      rw [hc0]
      exact c.strictMono Fin.zero_lt_one
    have hpre : (c.face 0).prependBot h0 = c := by
      ext k
      refine Fin.cases ?_ ?_ k
      · simpa [PosetStrictChain.prependBot] using hc0
      · intro m
        simp [PosetStrictChain.prependBot, PosetStrictChain.face_apply]
    have hfirst : (-1 : R) ^ ((0 : Fin (n + 2)) : ℕ) * h x (c.face 0) = x c := by
      simp only [h, h0, ↓reduceDIte, hpre, Fin.val_zero, pow_zero, one_mul]
    have hrest : ∀ j : Fin (n + 1),
        (-1 : R) ^ (j.succ : ℕ) * h x (c.face j.succ) = 0 := by
      intro j
      have hnot : ¬ (⊥ < (c.face j.succ) 0) := by
        have hzero : j.succ.succAbove (0 : Fin (n + 1)) = 0 :=
          Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)
        rw [PosetStrictChain.face_apply, hzero, ← hc0]
        exact lt_irrefl _
      simp only [h, hnot, ↓reduceDIte, mul_zero]
    rw [hfirst, Finset.sum_eq_zero (fun j _ ↦ hrest j), add_zero]
  · have hdx := congrFun hx (c.prependBot hc0)
    rw [posetCoboundary_apply, Fin.sum_univ_succ] at hdx
    simp only [Fin.val_zero, pow_zero, one_mul, PosetStrictChain.prependBot_face_zero,
      Pi.zero_apply] at hdx
    have hsum : ∑ j : Fin (n + 2), (-1 : R) ^ (j.succ : ℕ) * x ((c.prependBot hc0).face j.succ) =
        -(∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) * h x (c.face j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ⊥ < (c.face j) 0 := lt_of_lt_of_le hc0 (c.monotone (Fin.zero_le _))
      rw [PosetStrictChain.prependBot_face_succ c hc0 j]
      have hhj : h x (c.face j) = x ((c.face j).prependBot hj) := by
        simp only [h, hj, ↓reduceDIte]
      rw [hhj]
      simp [Fin.val_succ, pow_succ, neg_mul]
    rw [hsum] at hdx
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hdx)).symm

/-- For a poset `P` with a bottom element `⊥`, a `0`-cochain lies in `ker δ⁰` if and only if it is
constant. -/
theorem mem_ker_posetCoboundary_zero_iff_of_orderBot (P : Type u) [PartialOrder P] [OrderBot P]
    (R : Type v) [Ring R] (x : PosetCochain P R 0) :
    x ∈ LinearMap.ker (posetCoboundary P R 0) ↔ ∃ r : R, x = fun _ ↦ r := by
  constructor
  · intro hx
    let cBot : PosetStrictChain P 0 :=
      OrderEmbedding.ofStrictMono (fun _ ↦ (⊥ : P)) (fun i j hij ↦ by omega)
    refine ⟨x cBot, ?_⟩
    ext c
    rcases eq_or_lt_of_le (bot_le : (⊥ : P) ≤ c 0) with hc0 | hc0
    · congr 1
      ext k
      fin_cases k
      exact hc0.symm
    · let c1 : PosetStrictChain P 1 := c.prependBot hc0
      have hdx := congrFun (LinearMap.mem_ker.mp hx) c1
      rw [posetCoboundary_apply, Fin.sum_univ_two] at hdx
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
        Pi.zero_apply] at hdx
      have hf0 : c1.face 0 = c := PosetStrictChain.prependBot_face_zero c hc0
      have hf1 : c1.face 1 = cBot := by
        ext k
        fin_cases k
        rfl
      rw [hf0, hf1] at hdx
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hdx)
  · rintro ⟨r, rfl⟩
    rw [LinearMap.mem_ker]
    ext c
    rw [posetCoboundary_apply, Fin.sum_univ_two]
    simp

/-- For a poset `P` with a bottom element `⊥`, `H⁰(P, R) ≃ₗ[R] R`. -/
noncomputable def posetCohomologyZeroEquivOfOrderBot (P : Type u) [PartialOrder P] [OrderBot P]
    (R : Type v) [Ring R] :
    PosetCohomology P R 0 ≃ₗ[R] R :=
  let cBot : PosetStrictChain P 0 :=
    OrderEmbedding.ofStrictMono (fun _ ↦ (⊥ : P)) (fun _ _ h ↦ by omega)
  (posetCohomologyZeroEquiv P R).trans
    (LinearEquiv.ofBijective
      { toFun := fun x ↦ x.1 cBot
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun x y hxy ↦ by
        obtain ⟨rx, hrx⟩ := (mem_ker_posetCoboundary_zero_iff_of_orderBot P R x.1).mp x.2
        obtain ⟨ry, hry⟩ := (mem_ker_posetCoboundary_zero_iff_of_orderBot P R y.1).mp y.2
        have hxy' : x.1 cBot = y.1 cBot := hxy
        have hrr : rx = ry := by
          simpa [hrx, hry] using hxy'
        ext c
        simp [hrx, hry, hrr],
       fun r ↦ ⟨⟨fun _ ↦ r, (mem_ker_posetCoboundary_zero_iff_of_orderBot P R _).mpr ⟨r, rfl⟩⟩,
         rfl⟩⟩)

/-- For a poset `P` with a bottom element `⊥`, all positive-degree poset cohomology modules
`Hⁿ⁺¹(P, R)` vanish. -/
theorem subsingleton_posetCohomology_succ_of_orderBot (P : Type u) [PartialOrder P] [OrderBot P]
    (R : Type v) [Ring R] (n : ℕ) :
    Subsingleton (PosetCohomology P R (n + 1)) := by
  refine Subsingleton.intro fun a b ↦ ?_
  induction a using Submodule.Quotient.induction_on with
  | H a =>
    induction b using Submodule.Quotient.induction_on with
    | H b =>
      rw [Submodule.Quotient.eq]
      simp only [Submodule.mem_comap, Submodule.subtype_apply, posetCoboundaries,
        LinearMap.mem_range]
      exact posetCoboundary_exact_of_orderBot P R n (a.1 - b.1) (by
        rw [map_sub, LinearMap.mem_ker.mp a.2, LinearMap.mem_ker.mp b.2, sub_self])

end PosetCohomology

end TopCat
