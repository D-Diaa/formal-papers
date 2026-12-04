module

public import PaperLib.GroupTheory.Braid.HurwitzAction.Basic

/-!
# Hurwitz Equivalence, Orbit Quotients, and Separation Witnesses

Building on the Hurwitz braid action and monodromy invariants in
`PaperLib.GroupTheory.Braid.HurwitzAction.Basic`, this module constructs the Hurwitz equivalence
relation `HurwitzEquiv` and its generator-step characterization `HurwitzGeneratorStep`, the orbit
quotient `HurwitzOrbit` with descended invariants (`monodromyProd`, `generatedSubgroup`,
`conjClassMultiset`) and functorial maps (`HurwitzOrbit.map`, `HurwitzOrbit.mapEquiv`), and the
coarser diagonal-conjugation relation `HurwitzEquivUpToConj`.

We then establish low-degree ($n \le 2$) orbit characterizations, local $3$-cycle transitivity and
order-$3$ periodicity on adjacent sharing transpositions, and nontrivial positive, negative, and
strict separation witnesses over `Equiv.Perm (Fin 3)`.

## Main declarations

All public declarations live in `PaperLib.GroupTheory.Braid.HurwitzAction`:

* `HurwitzEquiv`, `HurwitzGeneratorStep`, `hurwitzEquiv_iff_eqvGen`, `hurwitzSetoid`,
  `HurwitzOrbit`, `HurwitzEquivUpToConj`, `hurwitzUpToConjSetoid`: Hurwitz equivalence,
  generator-step characterization, the orbit quotient with descended invariants and functorial maps
  (`HurwitzOrbit.map`, `HurwitzOrbit.mapEquiv`), and equivalence up to simultaneous conjugation.
* `hurwitzEquiv_iff_eq_of_le_one`, `hurwitzEquivUpToConj_iff_isConj_of_one`,
  `hurwitzEquiv_conjTuple_monodromyProd_two`,
  `exists_pow_lt_three_hurwitzHom_pair_eq_of_sharing`,
  `hurwitzHom_sigma_pow_three_eq_of_sharing`,
  `hurwitzEquiv_swap01_swap12_swap02_swap01`,
  `not_hurwitzEquivUpToConj_swap01_swap12_one`,
  `hurwitzEquivUpToConj_const_swap01_swap02`,
  `not_hurwitzEquiv_const_swap01_swap02`,
  `exists_hurwitzEquiv_perm_fin3_ne`,
  `exists_not_hurwitzEquiv_perm_fin3`,
  `exists_not_hurwitzEquivUpToConj_perm_fin3`,
  `exists_hurwitzEquivUpToConj_and_not_hurwitzEquiv_perm_fin3`:
  low-degree triviality, local $3$-cycle transitivity on sharing transpositions, and concrete and
  existential separation witnesses over `Equiv.Perm (Fin 3)`.

## References

* A. Hurwitz, *Ueber Riemann'sche Flächen mit gegebenen Verzweigungspunkten*,
  Math. Ann. **39** (1891), 1–60, doi:10.1007/bf01199469.
* M. D. Fried and H. Völklein, *The inverse Galois problem and rational points on moduli spaces*,
  Math. Ann. **290** (1991), 771–800, doi:10.1007/bf01459271.
* H. Völklein, *Groups as Galois Groups*, Cambridge Studies in Advanced Mathematics **53**,
  Cambridge University Press, 1996, doi:10.1017/cbo9780511471117.
-/

public section

namespace PaperLib.GroupTheory.Braid.HurwitzAction

open TauCeti (BraidGroup)
open TauCeti.BraidGroup

/-! ### 1. Hurwitz Equivalence, Orbit Quotient, and Conjugation Equivalence -/

section HurwitzEquivRelation

variable {n : ℕ} {G : Type*} [Group G]

/-- Two tuples `t₁ t₂ : Fin n → G` are **Hurwitz equivalent** if some braid in `BraidGroup n`
carries `t₁` to `t₂` under `hurwitzHom`. -/
def HurwitzEquiv (t₁ t₂ : Fin n → G) : Prop :=
  ∃ b : BraidGroup n, hurwitzHom n G b t₁ = t₂

/-- Definitional characterization of `HurwitzEquiv t₁ t₂`. -/
@[grind =]
theorem hurwitzEquiv_iff {t₁ t₂ : Fin n → G} :
    HurwitzEquiv t₁ t₂ ↔ ∃ b : BraidGroup n, hurwitzHom n G b t₁ = t₂ := Iff.rfl

/-- `HurwitzEquiv` is reflexive. -/
@[refl]
theorem HurwitzEquiv.refl (t : Fin n → G) : HurwitzEquiv t t := ⟨1, by simp⟩

/-- `HurwitzEquiv` is symmetric. -/
@[symm]
theorem HurwitzEquiv.symm {t₁ t₂ : Fin n → G} (h : HurwitzEquiv t₁ t₂) : HurwitzEquiv t₂ t₁ := by
  rcases h with ⟨b, rfl⟩
  refine ⟨b⁻¹, ?_⟩
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]

/-- `HurwitzEquiv` is transitive. -/
@[trans]
theorem HurwitzEquiv.trans {t₁ t₂ t₃ : Fin n → G} (h₁₂ : HurwitzEquiv t₁ t₂)
    (h₂₃ : HurwitzEquiv t₂ t₃) : HurwitzEquiv t₁ t₃ := by
  rcases h₁₂ with ⟨b₁, rfl⟩; rcases h₂₃ with ⟨b₂, rfl⟩
  exact ⟨b₂ * b₁, by rw [map_mul, Equiv.Perm.mul_apply]⟩

variable (n G) in
/-- `HurwitzEquiv` is an equivalence relation on `Fin n → G`. -/
theorem equivalence_hurwitzEquiv : Equivalence (HurwitzEquiv (n := n) (G := G)) :=
  ⟨HurwitzEquiv.refl, HurwitzEquiv.symm, HurwitzEquiv.trans⟩

/-- Acting on the left argument by any braid preserves `HurwitzEquiv`. -/
theorem hurwitzEquiv_hurwitzHom_left (b : BraidGroup n) (t₁ t₂ : Fin n → G) :
    HurwitzEquiv (hurwitzHom n G b t₁) t₂ ↔ HurwitzEquiv t₁ t₂ :=
  ⟨fun h ↦ HurwitzEquiv.trans ⟨b, rfl⟩ h, fun h ↦ (HurwitzEquiv.symm ⟨b, rfl⟩).trans h⟩

/-- Acting on the right argument by any braid preserves `HurwitzEquiv`. -/
theorem hurwitzEquiv_hurwitzHom_right (b : BraidGroup n) (t₁ t₂ : Fin n → G) :
    HurwitzEquiv t₁ (hurwitzHom n G b t₂) ↔ HurwitzEquiv t₁ t₂ :=
  ⟨fun h ↦ h.trans (HurwitzEquiv.symm ⟨b, rfl⟩), fun h ↦ h.trans ⟨b, rfl⟩⟩

/-- Hurwitz-equivalent tuples have equal monodromy products. -/
theorem HurwitzEquiv.monodromyProd_eq {t₁ t₂ : Fin n → G} (h : HurwitzEquiv t₁ t₂) :
    monodromyProd t₁ = monodromyProd t₂ := by
  rcases h with ⟨b, rfl⟩; exact (monodromyProd_hurwitzHom b t₁).symm

/-- Hurwitz-equivalent tuples generate the same subgroup of `G`. -/
theorem HurwitzEquiv.closure_range_eq {t₁ t₂ : Fin n → G} (h : HurwitzEquiv t₁ t₂) :
    Subgroup.closure (Set.range t₁) = Subgroup.closure (Set.range t₂) := by
  rcases h with ⟨b, rfl⟩; exact (closure_range_hurwitzHom b t₁).symm

/-- Hurwitz-equivalent tuples share the same multiset of coordinate conjugacy classes. -/
theorem HurwitzEquiv.conjClassMultiset_eq {t₁ t₂ : Fin n → G} (h : HurwitzEquiv t₁ t₂) :
    conjClassMultiset t₁ = conjClassMultiset t₂ := by
  rcases h with ⟨b, rfl⟩; exact (conjClassMultiset_hurwitzHom b t₁).symm

/-- Simultaneous conjugation preserves `HurwitzEquiv`. -/
theorem HurwitzEquiv.conjTuple (c : G) {t₁ t₂ : Fin n → G} (h : HurwitzEquiv t₁ t₂) :
    HurwitzEquiv (PaperLib.GroupTheory.Braid.HurwitzAction.conjTuple c t₁)
      (PaperLib.GroupTheory.Braid.HurwitzAction.conjTuple c t₂) := by
  rcases h with ⟨b, rfl⟩; exact ⟨b, (conjTuple_hurwitzHom c b t₁).symm⟩

/-- Appending a common final entry via `Fin.snoc` preserves `HurwitzEquiv`. -/
theorem HurwitzEquiv.snoc {t₁ t₂ : Fin (n + 1) → G} (h : HurwitzEquiv t₁ t₂) (g : G) :
    HurwitzEquiv (Fin.snoc t₁ g) (Fin.snoc t₂ g) := by
  rcases h with ⟨b, rfl⟩; exact ⟨strandIncl b, hurwitzHom_strandIncl_snoc b t₁ g⟩

/-- Single elementary Hurwitz generator move (`hurwitzGenFun` or `hurwitzGenInvFun`) between tuples
in `Fin n → G`. -/
inductive HurwitzGeneratorStep : (Fin n → G) → (Fin n → G) → Prop
  /-- Forward elementary Hurwitz move at index `i`. -/
  | sigma (i : Fin (n - 1)) (t : Fin n → G) : HurwitzGeneratorStep t (hurwitzGenFun i t)
  /-- Inverse elementary Hurwitz move at index `i`. -/
  | invSigma (i : Fin (n - 1)) (t : Fin n → G) : HurwitzGeneratorStep t (hurwitzGenInvFun i t)

/-- Two tuples are Hurwitz equivalent if and only if they are joined by a sequence of elementary
Hurwitz generator steps. -/
theorem hurwitzEquiv_iff_eqvGen {t₁ t₂ : Fin n → G} :
    HurwitzEquiv t₁ t₂ ↔ Relation.EqvGen HurwitzGeneratorStep t₁ t₂ := by
  constructor
  · rintro ⟨b, rfl⟩
    have key : ∀ (b : BraidGroup n) (t : Fin n → G),
        Relation.EqvGen HurwitzGeneratorStep t (hurwitzHom n G b t) := by
      intro b
      induction b using sigma_induction_on with
      | sigma i => intro t; rw [hurwitzHom_sigma_apply]; exact Relation.EqvGen.rel _ _ (.sigma i t)
      | one => intro t; simpa using Relation.EqvGen.refl t
      | mul b₁ b₂ hb₁ hb₂ =>
        intro t
        rw [map_mul, Equiv.Perm.mul_apply]
        exact Relation.EqvGen.trans _ _ _ (hb₂ t) (hb₁ (hurwitzHom n G b₂ t))
      | inv b hb =>
        intro t
        have h := hb (hurwitzHom n G b⁻¹ t)
        have hcancel : hurwitzHom n G b (hurwitzHom n G b⁻¹ t) = t := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
        rw [hcancel] at h
        exact h.symm
    exact key b t₁
  · intro h
    induction h with
    | rel x _ hs =>
      cases hs with
      | sigma i => exact ⟨sigma i, hurwitzHom_sigma_apply i x⟩
      | invSigma i => exact ⟨(sigma i)⁻¹, hurwitzHom_inv_sigma_apply i x⟩
    | refl x => exact HurwitzEquiv.refl x
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (n G) in
/-- Canonical `Setoid` on `Fin n → G` defined by `HurwitzEquiv`. -/
@[expose]
def hurwitzSetoid : Setoid (Fin n → G) := ⟨HurwitzEquiv, equivalence_hurwitzEquiv n G⟩

/-- The underlying relation of `hurwitzSetoid n G` is `HurwitzEquiv`. -/
@[simp, grind =]
theorem hurwitzSetoid_r {t₁ t₂ : Fin n → G} :
    (hurwitzSetoid n G).r t₁ t₂ ↔ HurwitzEquiv t₁ t₂ := Iff.rfl

variable (n G) in
/-- The **Hurwitz orbit quotient** `(Fin n → G) / BraidGroup n` of $n$-tuples modulo Hurwitz
equivalence. -/
def HurwitzOrbit : Type _ := Quotient (hurwitzSetoid n G)

end HurwitzEquivRelation

section HurwitzEquivMap

variable {n : ℕ} {G H : Type*} [Group G] [Group H]

/-- Post-composing Hurwitz-equivalent tuples with a group homomorphism preserves `HurwitzEquiv`. -/
theorem HurwitzEquiv.comp (φ : G →* H) {t₁ t₂ : Fin n → G} (h : HurwitzEquiv t₁ t₂) :
    HurwitzEquiv (φ ∘ t₁) (φ ∘ t₂) := by
  rcases h with ⟨b, rfl⟩; exact ⟨b, (comp_hurwitzHom φ b t₁).symm⟩

end HurwitzEquivMap

namespace HurwitzOrbit

section OrbitInvariants

variable {n : ℕ} {G : Type*} [Group G]

/-- Quotient projection sending a tuple `t : Fin n → G` to its Hurwitz orbit in
`HurwitzOrbit n G`. -/
def mk (t : Fin n → G) : HurwitzOrbit n G := Quotient.mk (hurwitzSetoid n G) t

/-- Two tuples have the same Hurwitz orbit if and only if they are Hurwitz equivalent. -/
@[simp, grind =]
theorem mk_eq_mk_iff {t₁ t₂ : Fin n → G} : mk t₁ = mk t₂ ↔ HurwitzEquiv t₁ t₂ := Quotient.eq

/-- Quotient induction principle for `HurwitzOrbit n G`. -/
@[elab_as_elim]
theorem inductionOn {motive : HurwitzOrbit n G → Prop} (x : HurwitzOrbit n G)
    (mk : ∀ t : Fin n → G, motive (mk t)) : motive x :=
  Quotient.inductionOn x mk

variable (n G) in
/-- `HurwitzOrbit.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (n := n) (G := G)) := Quotient.mk_surjective

/-- Acting on a tuple by any braid preserves its Hurwitz orbit. -/
@[simp, grind =]
theorem mk_hurwitzHom (b : BraidGroup n) (t : Fin n → G) : mk (hurwitzHom n G b t) = mk t :=
  mk_eq_mk_iff.mpr ((hurwitzEquiv_hurwitzHom_left b t t).mpr (HurwitzEquiv.refl t))

/-- Ordered monodromy product descended to `HurwitzOrbit n G`. -/
def monodromyProd : HurwitzOrbit n G → G :=
  Quotient.lift PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd
    fun _ _ h ↦ h.monodromyProd_eq

/-- Evaluation of `HurwitzOrbit.monodromyProd` on a representative tuple `mk t`. -/
@[simp, grind =]
theorem monodromyProd_mk (t : Fin n → G) :
    (mk t).monodromyProd = PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd t := by rfl

/-- Subgroup generated by tuple coordinates, descended to `HurwitzOrbit n G`. -/
def generatedSubgroup : HurwitzOrbit n G → Subgroup G :=
  Quotient.lift (fun t : Fin n → G ↦ Subgroup.closure (Set.range t))
    fun _ _ h ↦ h.closure_range_eq

/-- Evaluation of `HurwitzOrbit.generatedSubgroup` on a representative tuple `mk t`. -/
@[simp, grind =]
theorem generatedSubgroup_mk (t : Fin n → G) :
    (mk t).generatedSubgroup = Subgroup.closure (Set.range t) := by rfl

/-- Multiset of coordinate conjugacy classes descended to `HurwitzOrbit n G`. -/
def conjClassMultiset : HurwitzOrbit n G → Multiset (ConjClasses G) :=
  Quotient.lift PaperLib.GroupTheory.Braid.HurwitzAction.conjClassMultiset
    fun _ _ h ↦ h.conjClassMultiset_eq

/-- Evaluation of `HurwitzOrbit.conjClassMultiset` on a representative tuple `mk t`. -/
@[simp, grind =]
theorem conjClassMultiset_mk (t : Fin n → G) :
    (mk t).conjClassMultiset = PaperLib.GroupTheory.Braid.HurwitzAction.conjClassMultiset t := by
  rfl

/-- The descended conjugacy-class multiset of any orbit in `HurwitzOrbit n G` has cardinality
`n`. -/
@[simp, grind =]
theorem card_conjClassMultiset (x : HurwitzOrbit n G) : x.conjClassMultiset.card = n :=
  inductionOn x PaperLib.GroupTheory.Braid.HurwitzAction.card_conjClassMultiset

end OrbitInvariants

section OrbitFunctoriality

variable {n : ℕ} {G H K : Type*} [Group G] [Group H] [Group K]

/-- Functorial map on Hurwitz orbit spaces induced by a group homomorphism `φ : G →* H`. -/
def map (φ : G →* H) : HurwitzOrbit n G → HurwitzOrbit n H :=
  Quotient.lift (fun t : Fin n → G ↦ mk (φ ∘ t)) fun _ _ h ↦ mk_eq_mk_iff.mpr (h.comp φ)

/-- Evaluation of `HurwitzOrbit.map φ` on a representative orbit `mk t`. -/
@[simp, grind =]
theorem map_mk (φ : G →* H) (t : Fin n → G) : map φ (mk t) = mk (φ ∘ t) := by rfl

/-- `HurwitzOrbit.map` sends the identity homomorphism `MonoidHom.id G` to the identity map. -/
@[simp, grind =]
theorem map_id (x : HurwitzOrbit n G) : map (MonoidHom.id G) x = x :=
  inductionOn x fun _ ↦ rfl

/-- `HurwitzOrbit.map` preserves composition of group homomorphisms. -/
@[simp, grind =]
theorem map_comp (ψ : H →* K) (φ : G →* H) (x : HurwitzOrbit n G) :
    map (ψ.comp φ) x = map ψ (map φ x) :=
  inductionOn x fun _ ↦ rfl

/-- `HurwitzOrbit.map φ` intertwines `HurwitzOrbit.monodromyProd` with `φ`. -/
theorem monodromyProd_map (φ : G →* H) (x : HurwitzOrbit n G) :
    (map φ x).monodromyProd = φ x.monodromyProd :=
  inductionOn x fun t ↦ (map_monodromyProd φ t).symm

/-- Equivalence of Hurwitz orbit spaces induced by a group isomorphism `e : G ≃* H`. -/
def mapEquiv (e : G ≃* H) : HurwitzOrbit n G ≃ HurwitzOrbit n H where
  toFun := map e.toMonoidHom
  invFun := map e.symm.toMonoidHom
  left_inv x := by
    rw [← map_comp]
    have he : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by ext; simp
    rw [he, map_id]
  right_inv y := by
    rw [← map_comp]
    have he : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H := by ext; simp
    rw [he, map_id]

/-- Applying `HurwitzOrbit.mapEquiv e` evaluates `HurwitzOrbit.map e.toMonoidHom`. -/
@[simp, grind =]
theorem mapEquiv_apply (e : G ≃* H) (x : HurwitzOrbit n G) : mapEquiv e x = map e.toMonoidHom x :=
  by rfl

/-- Applying `(HurwitzOrbit.mapEquiv e).symm` evaluates `HurwitzOrbit.map e.symm.toMonoidHom`. -/
@[simp, grind =]
theorem mapEquiv_symm_apply (e : G ≃* H) (y : HurwitzOrbit n H) :
    (mapEquiv e).symm y = map e.symm.toMonoidHom y := by rfl

/-- Symmetry of `HurwitzOrbit.mapEquiv` commutes with `MulEquiv.symm`. -/
theorem mapEquiv_symm (e : G ≃* H) : (mapEquiv (n := n) e).symm = mapEquiv e.symm :=
  Equiv.ext fun _ ↦ rfl

/-- `HurwitzOrbit.mapEquiv` sends `MulEquiv.refl G` to `Equiv.refl (HurwitzOrbit n G)`. -/
@[simp, grind =]
theorem mapEquiv_refl : mapEquiv (MulEquiv.refl G) = Equiv.refl (HurwitzOrbit n G) :=
  Equiv.ext map_id

variable (n) in
/-- `HurwitzOrbit.mapEquiv` preserves composition of group isomorphisms. -/
@[simp, grind =]
theorem mapEquiv_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    mapEquiv (n := n) (e₁.trans e₂) = (mapEquiv (n := n) e₁).trans (mapEquiv (n := n) e₂) :=
  Equiv.ext (map_comp e₂.toMonoidHom e₁.toMonoidHom)

end OrbitFunctoriality

end HurwitzOrbit

section HurwitzEquivUpToConj

variable {n : ℕ} {G : Type*} [Group G]

/-- Two tuples `t₁ t₂ : Fin n → G` are **Hurwitz equivalent up to simultaneous conjugation** if
some braid `b : BraidGroup n` and group element `c : G` satisfy
`conjTuple c (hurwitzHom n G b t₁) = t₂`. -/
def HurwitzEquivUpToConj (t₁ t₂ : Fin n → G) : Prop :=
  ∃ (b : BraidGroup n) (c : G), conjTuple c (hurwitzHom n G b t₁) = t₂

/-- Definitional characterization of `HurwitzEquivUpToConj t₁ t₂`. -/
@[grind =]
theorem hurwitzEquivUpToConj_iff {t₁ t₂ : Fin n → G} :
    HurwitzEquivUpToConj t₁ t₂ ↔
      ∃ (b : BraidGroup n) (c : G), conjTuple c (hurwitzHom n G b t₁) = t₂ := Iff.rfl

/-- `HurwitzEquivUpToConj t₁ t₂` holds if and only if some diagonal conjugate of `t₁` is Hurwitz
equivalent to `t₂`. -/
theorem hurwitzEquivUpToConj_iff_exists_hurwitzEquiv {t₁ t₂ : Fin n → G} :
    HurwitzEquivUpToConj t₁ t₂ ↔ ∃ c : G, HurwitzEquiv (conjTuple c t₁) t₂ := by
  constructor
  · rintro ⟨b, c, rfl⟩; exact ⟨c, b, (conjTuple_hurwitzHom c b t₁).symm⟩
  · rintro ⟨c, b, rfl⟩; exact ⟨b, c, conjTuple_hurwitzHom c b t₁⟩

/-- `HurwitzEquiv` implies `HurwitzEquivUpToConj` via conjugation by `1`. -/
theorem HurwitzEquiv.hurwitzEquivUpToConj {t₁ t₂ : Fin n → G} (h : HurwitzEquiv t₁ t₂) :
    HurwitzEquivUpToConj t₁ t₂ := by
  rcases h with ⟨b, rfl⟩; exact ⟨b, 1, conjTuple_one _⟩

/-- `HurwitzEquivUpToConj` is reflexive. -/
@[refl]
theorem HurwitzEquivUpToConj.refl (t : Fin n → G) : HurwitzEquivUpToConj t t :=
  (HurwitzEquiv.refl t).hurwitzEquivUpToConj

/-- `HurwitzEquivUpToConj` is symmetric. -/
@[symm]
theorem HurwitzEquivUpToConj.symm {t₁ t₂ : Fin n → G} (h : HurwitzEquivUpToConj t₁ t₂) :
    HurwitzEquivUpToConj t₂ t₁ := by
  rcases h with ⟨b, c, rfl⟩
  refine ⟨b⁻¹, c⁻¹, ?_⟩
  rw [← conjTuple_hurwitzHom, conjTuple_inv_conjTuple, ← Equiv.Perm.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Equiv.Perm.one_apply]

/-- `HurwitzEquivUpToConj` is transitive. -/
@[trans]
theorem HurwitzEquivUpToConj.trans {t₁ t₂ t₃ : Fin n → G} (h₁₂ : HurwitzEquivUpToConj t₁ t₂)
    (h₂₃ : HurwitzEquivUpToConj t₂ t₃) : HurwitzEquivUpToConj t₁ t₃ := by
  rcases h₁₂ with ⟨b₁, c₁, rfl⟩; rcases h₂₃ with ⟨b₂, c₂, rfl⟩
  refine ⟨b₂ * b₁, c₂ * c₁, ?_⟩
  rw [conjTuple_mul, map_mul, Equiv.Perm.mul_apply, conjTuple_hurwitzHom]

variable (n G) in
/-- `HurwitzEquivUpToConj` is an equivalence relation on `Fin n → G`. -/
theorem equivalence_hurwitzEquivUpToConj :
    Equivalence (HurwitzEquivUpToConj (n := n) (G := G)) :=
  ⟨HurwitzEquivUpToConj.refl, HurwitzEquivUpToConj.symm, HurwitzEquivUpToConj.trans⟩

variable (n G) in
/-- Canonical `Setoid` on `Fin n → G` induced by `HurwitzEquivUpToConj`. -/
@[expose]
def hurwitzUpToConjSetoid : Setoid (Fin n → G) :=
  ⟨HurwitzEquivUpToConj, equivalence_hurwitzEquivUpToConj n G⟩

/-- Tuples that are Hurwitz equivalent up to simultaneous conjugation have conjugate monodromy
products. -/
theorem HurwitzEquivUpToConj.isConj_monodromyProd {t₁ t₂ : Fin n → G}
    (h : HurwitzEquivUpToConj t₁ t₂) : IsConj (monodromyProd t₁) (monodromyProd t₂) := by
  rcases h with ⟨b, c, rfl⟩
  rw [monodromyProd_conjTuple, monodromyProd_hurwitzHom]
  exact isConj_iff.mpr ⟨c, rfl⟩

/-- Tuples that are Hurwitz equivalent up to simultaneous conjugation have identical coordinate
conjugacy-class multisets. -/
theorem HurwitzEquivUpToConj.conjClassMultiset_eq {t₁ t₂ : Fin n → G}
    (h : HurwitzEquivUpToConj t₁ t₂) : conjClassMultiset t₁ = conjClassMultiset t₂ := by
  rcases h with ⟨b, c, rfl⟩
  rw [conjClassMultiset_conjTuple, conjClassMultiset_hurwitzHom]

end HurwitzEquivUpToConj

/-! ### 2. Low-Degree Orbits, Local Sharing Transpositions, and Separation Witnesses -/

section LowDegreeOrbits

variable {n : ℕ} {G : Type*} [Group G]

/-- On at most one strand ($n \le 1$), Hurwitz equivalence reduces to equality of tuples. -/
theorem hurwitzEquiv_iff_eq_of_le_one (hn : n ≤ 1) {t₁ t₂ : Fin n → G} :
    HurwitzEquiv t₁ t₂ ↔ t₁ = t₂ :=
  ⟨fun ⟨b, h⟩ ↦ (hurwitzHom_eq_self_of_le_one hn b t₁).symm.trans h,
    fun h ↦ h ▸ HurwitzEquiv.refl t₁⟩

/-- On one strand ($n = 1$), `HurwitzEquivUpToConj` reduces to conjugacy of the sole coordinate. -/
theorem hurwitzEquivUpToConj_iff_isConj_of_one {t₁ t₂ : Fin 1 → G} :
    HurwitzEquivUpToConj t₁ t₂ ↔ IsConj (t₁ 0) (t₂ 0) := by
  rw [hurwitzEquivUpToConj_iff_exists_hurwitzEquiv]
  constructor
  · rintro ⟨c, h⟩
    have hc := congrFun ((hurwitzEquiv_iff_eq_of_le_one le_rfl).mp h) 0
    rw [conjTuple_apply] at hc
    exact isConj_iff.mpr ⟨c, hc⟩
  · intro h
    rcases isConj_iff.mp h with ⟨c, hc⟩
    refine ⟨c, (hurwitzEquiv_iff_eq_of_le_one le_rfl).mpr (funext fun k ↦ ?_)⟩
    rw [Fin.eq_zero k, conjTuple_apply, hc]

/-- Every $2$-tuple `t : Fin 2 → G` is Hurwitz equivalent to its diagonal conjugate by
`monodromyProd t`. -/
theorem hurwitzEquiv_conjTuple_monodromyProd_two (t : Fin 2 → G) :
    HurwitzEquiv t (conjTuple (monodromyProd t) t) :=
  ⟨sigma 0 ^ 2, hurwitzHom_two_sigma_sq t⟩

end LowDegreeOrbits

section SharingSwaps

variable {n : ℕ} {α : Type*} [DecidableEq α]

private lemma swap_mul_swap_mul_swap_of_ne {a b c : α} (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
  rw [Equiv.swap_comm a b, Equiv.swap_comm b c, Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm]

/-- One elementary Hurwitz move on adjacent transpositions `(Equiv.swap a b, Equiv.swap b c)`
sharing `b` ($b \neq c$, $a \neq c$) produces `(Equiv.swap a c, Equiv.swap a b)`. -/
theorem hurwitzGenPerm_pair_eq_of_sharing (i : Fin (n - 1)) {t : Fin n → Equiv.Perm α}
    {a b c : α} (hbc : b ≠ c) (hac : a ≠ c) (h₁ : t (strand i) = Equiv.swap a b)
    (h₂ : t (strandSucc i) = Equiv.swap b c) :
    (hurwitzGenPerm i t (strand i), hurwitzGenPerm i t (strandSucc i)) =
      (Equiv.swap a c, Equiv.swap a b) :=
  Prod.ext
    (by rw [hurwitzGenPerm_apply, hurwitzGenFun_strand, h₁, h₂, Equiv.swap_inv,
      swap_mul_swap_mul_swap_of_ne hbc hac])
    (by rw [hurwitzGenPerm_apply, hurwitzGenFun_strandSucc, h₁])

/-- Two elementary Hurwitz moves on adjacent sharing transpositions
`(Equiv.swap a b, Equiv.swap b c)` ($a, b, c$ pairwise distinct) produce
`(Equiv.swap b c, Equiv.swap a c)`. -/
theorem hurwitzGenPerm_twice_pair_eq_of_sharing (i : Fin (n - 1)) {t : Fin n → Equiv.Perm α}
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (h₁ : t (strand i) = Equiv.swap a b)
    (h₂ : t (strandSucc i) = Equiv.swap b c) :
    ((hurwitzGenPerm i)^[2] t (strand i), (hurwitzGenPerm i)^[2] t (strandSucc i)) =
      (Equiv.swap b c, Equiv.swap a c) := by
  have step1 := hurwitzGenPerm_pair_eq_of_sharing i hbc hac h₁ h₂
  have step2 := hurwitzGenPerm_pair_eq_of_sharing i hab hbc.symm
    ((Prod.mk.inj step1).1.trans (Equiv.swap_comm a c)) (Prod.mk.inj step1).2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [step2, Equiv.swap_comm c b, Equiv.swap_comm c a]

/-- Three elementary Hurwitz moves on adjacent sharing transpositions
`(Equiv.swap a b, Equiv.swap b c)` ($a, b, c$ pairwise distinct) restore the pair. -/
theorem hurwitzGenPerm_thrice_pair_eq_of_sharing (i : Fin (n - 1)) {t : Fin n → Equiv.Perm α}
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (h₁ : t (strand i) = Equiv.swap a b)
    (h₂ : t (strandSucc i) = Equiv.swap b c) :
    ((hurwitzGenPerm i)^[3] t (strand i), (hurwitzGenPerm i)^[3] t (strandSucc i)) =
      (Equiv.swap a b, Equiv.swap b c) := by
  have step2 := hurwitzGenPerm_twice_pair_eq_of_sharing i hab hbc hac h₁ h₂
  have step3 := hurwitzGenPerm_pair_eq_of_sharing i hac.symm hab.symm
    (Prod.mk.inj step2).1 ((Prod.mk.inj step2).2.trans (Equiv.swap_comm a c))
  rw [Function.iterate_succ_apply' (hurwitzGenPerm i) 2 t, step3, Equiv.swap_comm b a]

/-- **Local Hurwitz $3$-cycle transitivity**: for pairwise distinct `a, b, c : α`, powers
`sigma i ^ k` ($k < 3$) transitively realize all three transposition factorizations
`((a b), (b c))`, `((b c), (a c))`, and `((a c), (a b))` of the $3$-cycle `(a b c)` at
`(strand i, strandSucc i)`. -/
theorem exists_pow_lt_three_hurwitzHom_pair_eq_of_sharing (i : Fin (n - 1))
    {t : Fin n → Equiv.Perm α} {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h₁ : t (strand i) = Equiv.swap a b) (h₂ : t (strandSucc i) = Equiv.swap b c)
    {σ₁ σ₂ : Equiv.Perm α}
    (horb : (σ₁, σ₂) = (Equiv.swap a b, Equiv.swap b c) ∨
      (σ₁, σ₂) = (Equiv.swap b c, Equiv.swap a c) ∨
      (σ₁, σ₂) = (Equiv.swap a c, Equiv.swap a b)) :
    ∃ k < 3,
      (hurwitzHom n (Equiv.Perm α) (sigma i ^ k) t (strand i),
        hurwitzHom n (Equiv.Perm α) (sigma i ^ k) t (strandSucc i)) = (σ₁, σ₂) := by
  rcases horb with h0 | h1 | h2
  · refine ⟨0, by decide, ?_⟩
    simp only [pow_zero, map_one, Equiv.Perm.one_apply]
    exact (Prod.ext h₁ h₂).trans h0.symm
  · refine ⟨2, by decide, ?_⟩
    rw [hurwitzHom_sigma_pow_apply]
    exact (hurwitzGenPerm_twice_pair_eq_of_sharing i hab hbc hac h₁ h₂).trans h1.symm
  · refine ⟨1, by decide, ?_⟩
    rw [pow_one, hurwitzHom_sigma]
    exact (hurwitzGenPerm_pair_eq_of_sharing i hbc hac h₁ h₂).trans h2.symm

/-- Acting by `sigma i ^ 3` restores a pair of adjacent sharing transpositions at
`(strand i, strandSucc i)`. -/
theorem hurwitzHom_sigma_pow_three_pair_eq_of_sharing (i : Fin (n - 1))
    {t : Fin n → Equiv.Perm α} {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h₁ : t (strand i) = Equiv.swap a b) (h₂ : t (strandSucc i) = Equiv.swap b c) :
    (hurwitzHom n (Equiv.Perm α) (sigma i ^ 3) t (strand i),
      hurwitzHom n (Equiv.Perm α) (sigma i ^ 3) t (strandSucc i)) =
      (Equiv.swap a b, Equiv.swap b c) := by
  rw [hurwitzHom_sigma_pow_apply]
  exact hurwitzGenPerm_thrice_pair_eq_of_sharing i hab hbc hac h₁ h₂

/-- Full-tuple order-$3$ periodicity: `sigma i ^ 3` fixes the entire tuple `t` whenever `t` carries
sharing transpositions `(Equiv.swap a b, Equiv.swap b c)` at `(strand i, strandSucc i)`. -/
theorem hurwitzHom_sigma_pow_three_eq_of_sharing (i : Fin (n - 1))
    {t : Fin n → Equiv.Perm α} {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h₁ : t (strand i) = Equiv.swap a b) (h₂ : t (strandSucc i) = Equiv.swap b c) :
    hurwitzHom n (Equiv.Perm α) (sigma i ^ 3) t = t := by
  have hpair := hurwitzHom_sigma_pow_three_pair_eq_of_sharing i hab hbc hac h₁ h₂
  ext k x
  by_cases hk₁ : k = strand i
  · rw [hk₁, (Prod.mk.inj hpair).1, h₁]
  · by_cases hk₂ : k = strandSucc i
    · rw [hk₂, (Prod.mk.inj hpair).2, h₂]
    · rw [hurwitzHom_sigma_pow_apply_of_ne i 3 t hk₁ hk₂]

end SharingSwaps

section PermFin3Witnesses

/-- The elementary Hurwitz move `hurwitzGenFun 0` maps `((0 1), (1 2))` in
`Fin 2 → Equiv.Perm (Fin 3)` to `((0 2), (0 1))`. -/
theorem hurwitzGenFun_zero_swap01_swap12 :
    hurwitzGenFun (0 : Fin 1) ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] =
      ![Equiv.swap (0 : Fin 3) 2, Equiv.swap 0 1] := by
  have hs : strand (0 : Fin 1) = (0 : Fin 2) := Fin.ext (by simp)
  have hss : strandSucc (0 : Fin 1) = (1 : Fin 2) := Fin.ext (by simp)
  have hpair := hurwitzGenPerm_pair_eq_of_sharing (0 : Fin 1)
    (t := ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2])
    (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) (by decide)
    (by rw [hs]; rfl) (by rw [hss]; rfl)
  rw [hurwitzGenPerm_apply, hs, hss] at hpair
  funext k
  fin_cases k
  · exact (Prod.mk.inj hpair).1
  · exact (Prod.mk.inj hpair).2

/-- The $2$-tuples `((0 1), (1 2))` and `((0 2), (0 1))` in `Fin 2 → Equiv.Perm (Fin 3)` are
distinct. -/
theorem swap01_swap12_ne_swap02_swap01 :
    (![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] : Fin 2 → Equiv.Perm (Fin 3)) ≠
      ![Equiv.swap (0 : Fin 3) 2, Equiv.swap 0 1] := by
  intro h
  have h10 := Equiv.Perm.ext_iff.mp (congrFun h 1) 0
  revert h10
  decide

/-- Positive witness in `Fin 2 → Equiv.Perm (Fin 3)`: `((0 1), (1 2))` and `((0 2), (0 1))` are
Hurwitz equivalent via `sigma 0`. -/
theorem hurwitzEquiv_swap01_swap12_swap02_swap01 :
    HurwitzEquiv (![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] : Fin 2 → Equiv.Perm (Fin 3))
      ![Equiv.swap (0 : Fin 3) 2, Equiv.swap 0 1] :=
  ⟨sigma 0, (hurwitzHom_sigma_apply 0 _).trans hurwitzGenFun_zero_swap01_swap12⟩

/-- Positive witness in `Fin 2 → Equiv.Perm (Fin 3)`: `((0 1), (1 2))` and `((0 2), (0 1))` are
Hurwitz equivalent up to simultaneous conjugation. -/
theorem hurwitzEquivUpToConj_swap01_swap12_swap02_swap01 :
    HurwitzEquivUpToConj
      (![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] : Fin 2 → Equiv.Perm (Fin 3))
      ![Equiv.swap (0 : Fin 3) 2, Equiv.swap 0 1] :=
  hurwitzEquiv_swap01_swap12_swap02_swap01.hurwitzEquivUpToConj

/-- Negative witness in `Fin 2 → Equiv.Perm (Fin 3)`: `((0 1), (1 2))` is not Hurwitz equivalent up
to simultaneous conjugation to the trivial tuple `(1, 1)`. -/
theorem not_hurwitzEquivUpToConj_swap01_swap12_one :
    ¬ HurwitzEquivUpToConj
      (![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] : Fin 2 → Equiv.Perm (Fin 3))
      (fun _ ↦ 1) := by
  intro h
  rcases isConj_iff.mp h.isConj_monodromyProd with ⟨c, hc⟩
  have heq : c * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * c⁻¹ = 1 := by
    simpa [monodromyProd_two] using hc
  have h0 := Equiv.Perm.ext_iff.mp
    ((MulAut.conj c).injective (heq.trans (map_one (MulAut.conj c)).symm)) 0
  revert h0
  decide

/-- Negative witness in `Fin 2 → Equiv.Perm (Fin 3)`: `((0 1), (1 2))` is not Hurwitz equivalent to
the trivial tuple `(1, 1)`. -/
theorem not_hurwitzEquiv_swap01_swap12_one :
    ¬ HurwitzEquiv
      (![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] : Fin 2 → Equiv.Perm (Fin 3))
      (fun _ ↦ 1) :=
  fun h ↦ not_hurwitzEquivUpToConj_swap01_swap12_one h.hurwitzEquivUpToConj

/-- Simultaneous diagonal conjugation of `((0 1), (0 1))` by `(1 2)` in
`Fin 2 → Equiv.Perm (Fin 3)` equals `((0 2), (0 2))`. -/
theorem conjTuple_swap12_const_swap01 :
    conjTuple (Equiv.swap (1 : Fin 3) 2) (fun _ : Fin 2 ↦ Equiv.swap (0 : Fin 3) 1) =
      fun _ : Fin 2 ↦ Equiv.swap (0 : Fin 3) 2 := by
  funext k
  rw [conjTuple_apply]
  exact Equiv.Perm.ext fun x ↦ by revert x; decide

/-- The constant tuples `((0 1), (0 1))` and `((0 2), (0 2))` in `Fin 2 → Equiv.Perm (Fin 3)` are
Hurwitz equivalent up to simultaneous conjugation. -/
theorem hurwitzEquivUpToConj_const_swap01_swap02 :
    HurwitzEquivUpToConj (fun _ : Fin 2 ↦ Equiv.swap (0 : Fin 3) 1)
      (fun _ : Fin 2 ↦ Equiv.swap (0 : Fin 3) 2) :=
  ⟨1, Equiv.swap 1 2, by simpa using conjTuple_swap12_const_swap01⟩

/-- The constant tuples `((0 1), (0 1))` and `((0 2), (0 2))` in `Fin 2 → Equiv.Perm (Fin 3)` are
not Hurwitz equivalent, proving that `HurwitzEquivUpToConj` is strictly coarser than
`HurwitzEquiv`. -/
theorem not_hurwitzEquiv_const_swap01_swap02 :
    ¬ HurwitzEquiv (fun _ : Fin 2 ↦ Equiv.swap (0 : Fin 3) 1)
      (fun _ : Fin 2 ↦ Equiv.swap (0 : Fin 3) 2) := by
  intro h
  have hle : Subgroup.closure (Set.range fun _ : Fin 2 ↦ Equiv.swap (0 : Fin 3) 1) ≤
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨_, rfl⟩
    change Equiv.swap (0 : Fin 3) 1 2 = 2
    decide
  have hmem : Equiv.swap (0 : Fin 3) 2 ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) :=
    hle (h.closure_range_eq.symm ▸
      Subgroup.subset_closure (Set.mem_range_self (f := fun _ : Fin 2 ↦ Equiv.swap 0 2) 0))
  have h2 : (Equiv.swap (0 : Fin 3) 2) 2 = 2 := hmem
  revert h2
  decide

/-- Non-vacuity witness: there exist distinct $2$-tuples in `Fin 2 → Equiv.Perm (Fin 3)` that are
Hurwitz equivalent. -/
theorem exists_hurwitzEquiv_perm_fin3_ne :
    ∃ t₁ t₂ : Fin 2 → Equiv.Perm (Fin 3), t₁ ≠ t₂ ∧ HurwitzEquiv t₁ t₂ :=
  ⟨_, _, swap01_swap12_ne_swap02_swap01, hurwitzEquiv_swap01_swap12_swap02_swap01⟩

/-- Non-vacuity witness: there exist distinct $2$-tuples in `Fin 2 → Equiv.Perm (Fin 3)` that are
Hurwitz equivalent up to simultaneous conjugation. -/
theorem exists_hurwitzEquivUpToConj_perm_fin3_ne :
    ∃ t₁ t₂ : Fin 2 → Equiv.Perm (Fin 3), t₁ ≠ t₂ ∧ HurwitzEquivUpToConj t₁ t₂ :=
  ⟨_, _, swap01_swap12_ne_swap02_swap01, hurwitzEquivUpToConj_swap01_swap12_swap02_swap01⟩

/-- Non-tautology witness: there exist $2$-tuples in `Fin 2 → Equiv.Perm (Fin 3)` that are not
Hurwitz equivalent even up to simultaneous conjugation. -/
theorem exists_not_hurwitzEquivUpToConj_perm_fin3 :
    ∃ t₁ t₂ : Fin 2 → Equiv.Perm (Fin 3), ¬ HurwitzEquivUpToConj t₁ t₂ :=
  ⟨_, _, not_hurwitzEquivUpToConj_swap01_swap12_one⟩

/-- Non-tautology witness: there exist $2$-tuples in `Fin 2 → Equiv.Perm (Fin 3)` that are not
Hurwitz equivalent. -/
theorem exists_not_hurwitzEquiv_perm_fin3 :
    ∃ t₁ t₂ : Fin 2 → Equiv.Perm (Fin 3), ¬ HurwitzEquiv t₁ t₂ :=
  ⟨_, _, not_hurwitzEquiv_swap01_swap12_one⟩

/-- Strict separation witness: there exist $2$-tuples in `Fin 2 → Equiv.Perm (Fin 3)` that are
Hurwitz equivalent up to simultaneous conjugation (`HurwitzEquivUpToConj`) yet not Hurwitz
equivalent (`¬ HurwitzEquiv`), distinguished by `Subgroup.closure (Set.range t)`. -/
theorem exists_hurwitzEquivUpToConj_and_not_hurwitzEquiv_perm_fin3 :
    ∃ t₁ t₂ : Fin 2 → Equiv.Perm (Fin 3), HurwitzEquivUpToConj t₁ t₂ ∧ ¬ HurwitzEquiv t₁ t₂ :=
  ⟨_, _, hurwitzEquivUpToConj_const_swap01_swap02, not_hurwitzEquiv_const_swap01_swap02⟩

end PermFin3Witnesses

end PaperLib.GroupTheory.Braid.HurwitzAction
