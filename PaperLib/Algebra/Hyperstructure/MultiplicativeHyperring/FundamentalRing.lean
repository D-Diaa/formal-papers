module

public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Hyperideal
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.RingTheory.Ideal.Defs

import Mathlib.Algebra.Ring.Int.Defs

/-!
# Fundamental Equivalence $\gamma^*$ and the Fundamental Ring $R/\gamma^*$

This module develops Koskas–Vougiouklis's fundamental relation $\gamma^*$ and the fundamental
ordinary ring $R/\gamma^*$ of any multiplicative hyperring $R$ on top of
`PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Hyperideal`:

1. **Finite sums of finite hyperproducts (`gammaTermSet`)**: the family $\mathfrak{U}$ of finite
   Minkowski sums of nonempty finite hyperproducts `hmulList₁ r l`, together with closure of
   $\mathfrak{U}$ under addition, negation, and left/right elementwise hypermultiplication.
2. **Fundamental relation (`gammaRel`, `gammaStar`)**: the relation `a γ b` (`∃ U ∈ 𝔘, a, b ∈ U`),
   its equivalence/transitive closure $\gamma^*$ (`gammaStar`), and additive/multiplicative
   congruence laws.
3. **Fundamental ring (`FundamentalRing R`)**: the quotient `R / γ*`, endowed unconditionally with
   `NonUnitalRing` (and `NonUnitalCommRing` when `R` is commutative, and `Ring`/`CommRing` when `R`
   carries a weak identity `1`), the canonical projection `FundamentalRing.mk`, the universal
   factorization theorem `FundamentalRing.nonUnitalRingHomOf` / `FundamentalRing.ringHomOf`, and the
   projected ideal `Hyperideal.toFundamentalIdeal` ($I / \gamma^*$).

## Main definitions

- `PaperLib.Hyperring.gammaTermSet`, `PaperLib.Hyperring.gammaRel`,
  `PaperLib.Hyperring.gammaStar`, `PaperLib.Hyperring.gammaStarSetoid`: finite sum-product sets
  $\mathfrak{U}$ and the fundamental equivalence relation $\gamma^*$.
- `PaperLib.Hyperring.FundamentalRing`, `PaperLib.Hyperring.FundamentalRing.mk`,
  `PaperLib.Hyperring.FundamentalRing.instNonUnitalRing`,
  `PaperLib.Hyperring.FundamentalRing.instNonUnitalCommRing`,
  `PaperLib.Hyperring.FundamentalRing.instRing`,
  `PaperLib.Hyperring.FundamentalRing.instCommRing`: the fundamental ring $R/\gamma^*$ and its
  algebraic hierarchy.
- `PaperLib.Hyperring.FundamentalRing.nonUnitalRingHomOf`,
  `PaperLib.Hyperring.FundamentalRing.ringHomOf`: universal property of the fundamental ring.
- `PaperLib.Hyperring.Hyperideal.toFundamentalIdeal`: projected ideal $I / \gamma^*$ in
  $R / \gamma^*$.

## Main results

- `PaperLib.Hyperring.gammaStar_add`, `PaperLib.Hyperring.gammaStar_neg`,
  `PaperLib.Hyperring.gammaStar_hmul`: congruence laws for $\gamma^*$.
- `PaperLib.Hyperring.FundamentalRing.mk_mul_of_mem`: multiplication rule
  `mk a * mk b = mk z` for `z ∈ a ∘ b`.
- `PaperLib.Hyperring.FundamentalRing.nonUnitalRingHomOf_mk`,
  `PaperLib.Hyperring.FundamentalRing.ringHomOf_mk`: factorization of additive-multiplicative
  maps through `FundamentalRing.mk`.
- `PaperLib.Hyperring.Hyperideal.mem_toFundamentalIdeal_iff`,
  `PaperLib.Hyperring.Hyperideal.mk_mem_toFundamentalIdeal_iff`: membership characterizations for
  the projected ideal $I / \gamma^*$.

## References

- M. Koskas, *Groupoïdes, demi-hypergroupes et hypergroupes*, J. Math. Pures Appl. (9) **49**
  (1970), 155–192.
- T. Vougiouklis, *Hyperstructures and Their Representations*, Hadronic Press, 1994.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- U. Dasgupta, *On prime and primary hyperideals of a multiplicative hyperring*,
  An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) **58** (2012), no. 1, 19–37,
  `doi:10.2478/v10157-011-0039-7`.
-/

public section

namespace PaperLib.Hyperring

open scoped Pointwise

/-! ### Section 1: Finite Sums of Finite Hyperproducts and the Fundamental Relation $\gamma^*$ -/

section GammaRelation
variable {R : Type*} [AddCommGroup R] [HyperMul R]

/-- Finite Minkowski sum of nonempty finite hyperproducts in `R`, representing a general element
$U = \sum_{j=0}^m \bigl(r_j \circ l_{j,1} \circ \dots \circ l_{j,k_j}\bigr) \in \mathfrak{U}$. -/
@[expose] def gammaTermSet : R × List R → List (R × List R) → Set R
  | (r, l), [] => hmulList₁ r l
  | (r, l), t :: ts => hmulList₁ r l + gammaTermSet t ts

@[simp, grind =] lemma gammaTermSet_nil (r : R) (l : List R) :
    gammaTermSet (r, l) [] = hmulList₁ r l := rfl

@[simp, grind =] lemma gammaTermSet_cons (r : R) (l : List R) (t : R × List R)
    (ts : List (R × List R)) :
    gammaTermSet (r, l) (t :: ts) = hmulList₁ r l + gammaTermSet t ts := rfl

/-- Concatenation of `gammaTermSet` sums: `gammaTermSet t₁ ts₁ + gammaTermSet t₂ ts₂ =
gammaTermSet t₁ (ts₁ ++ t₂ :: ts₂)`. -/
theorem gammaTermSet_add (t₁ t₂ : R × List R) (ts₁ ts₂ : List (R × List R)) :
    gammaTermSet t₁ ts₁ + gammaTermSet t₂ ts₂ = gammaTermSet t₁ (ts₁ ++ t₂ :: ts₂) := by
  induction ts₁ generalizing t₁ with
  | nil => rfl
  | cons u us ih =>
    rw [List.cons_append, gammaTermSet_cons, gammaTermSet_cons, add_assoc, ih u]

/-- Raw relation `a γ b` (`∃ U ∈ 𝔘, a ∈ U ∧ b ∈ U`). -/
@[expose] def gammaRel (a b : R) : Prop :=
  ∃ (t : R × List R) (ts : List (R × List R)),
    a ∈ gammaTermSet t ts ∧ b ∈ gammaTermSet t ts

lemma gammaRel_refl (a : R) : gammaRel a a :=
  ⟨(a, []), [], rfl, rfl⟩

lemma gammaRel_symm {a b : R} (h : gammaRel a b) : gammaRel b a := by
  rcases h with ⟨t, ts, ha, hb⟩
  exact ⟨t, ts, hb, ha⟩

lemma mem_hmul_gammaRel {x y u v : R} (hu : u ∈ HyperMul.hmul x y) (hv : v ∈ HyperMul.hmul x y) :
    gammaRel u v :=
  ⟨(x, [y]), [], by simpa using hu, by simpa using hv⟩

/-- Fundamental equivalence relation $\gamma^*$ as the equivalence (transitive) closure of
`gammaRel`. -/
@[expose] def gammaStar (a b : R) : Prop := Relation.EqvGen gammaRel a b

end GammaRelation

/-- Equivalence `Setoid` on `R` induced by `gammaStar`. -/
@[expose] def gammaStarSetoid (R : Type*) [AddCommGroup R] [HyperMul R] : Setoid R where
  r := gammaStar
  iseqv := Relation.EqvGen.is_equivalence gammaRel

section GammaCongruence
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

private lemma hmulList₁_neg_left (r : R) (l : List R) :
    -hmulList₁ r l = hmulList₁ (-r) l := by
  induction l generalizing r with
  | nil => ext z; simp
  | cons x xs _ =>
    rw [hmulList₁_cons, hmulList₁_cons, ← hmulSet_singleton_left, ← hmulSet_singleton_left,
      ← Set.neg_singleton, MultiplicativeHyperring.hmulSet_neg_left]

private lemma neg_gammaTermSet (t : R × List R) (ts : List (R × List R)) :
    -gammaTermSet t ts =
      gammaTermSet (-t.1, t.2) (ts.map fun p ↦ (-p.1, p.2)) := by
  induction ts generalizing t with
  | nil =>
    rcases t with ⟨r, l⟩
    exact hmulList₁_neg_left r l
  | cons u us ih =>
    rcases t with ⟨r, l⟩
    simp only [gammaTermSet_cons, List.map_cons]
    have hneg : -(hmulList₁ r l + gammaTermSet u us) =
        -hmulList₁ r l + -gammaTermSet u us := by
      ext z
      simp only [Set.mem_neg, Set.mem_add]
      constructor
      · rintro ⟨a, ha, b, hb, hab⟩
        refine ⟨-a, by simpa using ha, -b, by simpa using hb, ?_⟩
        calc
          -a + -b = -(a + b) := by rw [neg_add_rev, add_comm]
          _ = -(-z) := congrArg Neg.neg hab
          _ = z := neg_neg z
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨-a, ha, -b, hb, by rw [neg_add_rev, add_comm]⟩
    rw [hneg, hmulList₁_neg_left r l, ih u]

private lemma hmulLeft_gammaTermSet_subset (c : R) (t : R × List R) (ts : List (R × List R)) :
    hmulLeft c (gammaTermSet t ts) ⊆
      gammaTermSet (c, t.1 :: t.2) (ts.map fun p ↦ (c, p.1 :: p.2)) := by
  induction ts generalizing t with
  | nil =>
    rcases t with ⟨r, l⟩
    rfl
  | cons u us ih =>
    rcases t with ⟨r, l⟩
    intro z hz
    simp only [gammaTermSet_cons, List.map_cons] at hz ⊢
    rcases (MultiplicativeHyperring.hmulLeft_add_subset c _ _) hz with ⟨x, hx, y, hy, rfl⟩
    exact Set.add_mem_add hx (ih u hy)

private lemma hmulRight_gammaTermSet_subset (t : R × List R) (ts : List (R × List R)) (c : R) :
    hmulRight (gammaTermSet t ts) c ⊆
      gammaTermSet (t.1, t.2 ++ [c]) (ts.map fun p ↦ (p.1, p.2 ++ [c])) := by
  induction ts generalizing t with
  | nil =>
    rcases t with ⟨r, l⟩
    intro z hz
    dsimp only at hz ⊢
    rw [gammaTermSet_nil, ← hmulSet_singleton_right] at hz
    rw [List.map_nil, gammaTermSet_nil,
      ← show hmulSet (hmulList₁ r l) {c} = hmulList₁ r (l ++ [c]) by
        simpa [hmulList₁_nil] using hmulSet_hmulList₁ r c l []]
    exact hz
  | cons u us ih =>
    rcases t with ⟨r, l⟩
    intro z hz
    simp only [gammaTermSet_cons, List.map_cons] at hz ⊢
    rcases (MultiplicativeHyperring.hmulRight_add_subset _ _ c) hz with ⟨x, hx, y, hy, rfl⟩
    have hx' : x ∈ hmulList₁ r (l ++ [c]) := by
      rw [← show hmulSet (hmulList₁ r l) {c} = hmulList₁ r (l ++ [c]) by
        simpa [hmulList₁_nil] using hmulSet_hmulList₁ r c l [], hmulSet_singleton_right]
      exact hx
    exact Set.add_mem_add hx' (ih u hy)

lemma gammaRel_add_right {a b : R} (c : R) (h : gammaRel a b) : gammaRel (a + c) (b + c) := by
  rcases h with ⟨t, ts, ha, hb⟩
  refine ⟨t, ts ++ [(c, [])], ?_, ?_⟩
  · rw [← gammaTermSet_add, gammaTermSet_nil, hmulList₁_nil]
    exact Set.add_mem_add ha rfl
  · rw [← gammaTermSet_add, gammaTermSet_nil, hmulList₁_nil]
    exact Set.add_mem_add hb rfl

lemma gammaRel_add_left (c : R) {a b : R} (h : gammaRel a b) : gammaRel (c + a) (c + b) := by
  simpa [add_comm] using gammaRel_add_right c h

lemma gammaRel_neg {a b : R} (h : gammaRel a b) : gammaRel (-a) (-b) := by
  rcases h with ⟨t, ts, ha, hb⟩
  refine ⟨(-t.1, t.2), ts.map fun p ↦ (-p.1, p.2), ?_, ?_⟩
  · rw [← neg_gammaTermSet]; exact Set.neg_mem_neg.mpr ha
  · rw [← neg_gammaTermSet]; exact Set.neg_mem_neg.mpr hb

lemma gammaRel_hmul_right {a b : R} (c : R) {u v : R} (hu : u ∈ HyperMul.hmul a c)
    (hv : v ∈ HyperMul.hmul b c) (h : gammaRel a b) : gammaRel u v := by
  rcases h with ⟨t, ts, ha, hb⟩
  refine ⟨(t.1, t.2 ++ [c]), ts.map fun p ↦ (p.1, p.2 ++ [c]), ?_, ?_⟩
  · exact hmulRight_gammaTermSet_subset t ts c (mem_hmulRight_iff.mpr ⟨a, ha, hu⟩)
  · exact hmulRight_gammaTermSet_subset t ts c (mem_hmulRight_iff.mpr ⟨b, hb, hv⟩)

lemma gammaRel_hmul_left (c : R) {a b u v : R} (hu : u ∈ HyperMul.hmul c a)
    (hv : v ∈ HyperMul.hmul c b) (h : gammaRel a b) : gammaRel u v := by
  rcases h with ⟨t, ts, ha, hb⟩
  refine ⟨(c, t.1 :: t.2), ts.map fun p ↦ (c, p.1 :: p.2), ?_, ?_⟩
  · exact hmulLeft_gammaTermSet_subset c t ts (mem_hmulLeft_iff.mpr ⟨a, ha, hu⟩)
  · exact hmulLeft_gammaTermSet_subset c t ts (mem_hmulLeft_iff.mpr ⟨b, hb, hv⟩)

/-- Compatibility of `gammaStar` with addition. -/
theorem gammaStar_add {a₁ a₂ b₁ b₂ : R} (ha : gammaStar a₁ a₂) (hb : gammaStar b₁ b₂) :
    gammaStar (a₁ + b₁) (a₂ + b₂) := by
  have h1 : gammaStar (a₁ + b₁) (a₂ + b₁) := by
    clear hb
    induction ha with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ (gammaRel_add_right b₁ h)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have h2 : gammaStar (a₂ + b₁) (a₂ + b₂) := by
    clear h1 ha
    induction hb with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ (gammaRel_add_left a₂ h)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  exact Relation.EqvGen.trans _ _ _ h1 h2

/-- Compatibility of `gammaStar` with negation. -/
theorem gammaStar_neg {a b : R} (h : gammaStar a b) : gammaStar (-a) (-b) := by
  induction h with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ (gammaRel_neg h)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma gammaStar_hmul_right {a₁ a₂ : R} (ha : gammaStar a₁ a₂) (c : R) :
    ∀ {u w : R}, u ∈ HyperMul.hmul a₁ c → w ∈ HyperMul.hmul a₂ c → gammaStar u w := by
  induction ha with
  | rel _ _ h => exact fun hu hw ↦ Relation.EqvGen.rel _ _ (gammaRel_hmul_right c hu hw h)
  | refl _ => exact fun hu hw ↦ Relation.EqvGen.rel _ _ (mem_hmul_gammaRel hu hw)
  | symm _ _ _ ih => exact fun hu hw ↦ Relation.EqvGen.symm _ _ (ih hw hu)
  | trans _ y _ _ _ ih1 ih2 =>
    intro u w hu hw
    obtain ⟨m, hm⟩ := MultiplicativeHyperring.hmul_nonempty y c
    exact Relation.EqvGen.trans _ _ _ (ih1 hu hm) (ih2 hm hw)

private lemma gammaStar_hmul_left (c : R) {b₁ b₂ : R} (hb : gammaStar b₁ b₂) :
    ∀ {w v : R}, w ∈ HyperMul.hmul c b₁ → v ∈ HyperMul.hmul c b₂ → gammaStar w v := by
  induction hb with
  | rel _ _ h => exact fun hw hv ↦ Relation.EqvGen.rel _ _ (gammaRel_hmul_left c hw hv h)
  | refl _ => exact fun hw hv ↦ Relation.EqvGen.rel _ _ (mem_hmul_gammaRel hw hv)
  | symm _ _ _ ih => exact fun hw hv ↦ Relation.EqvGen.symm _ _ (ih hv hw)
  | trans _ y _ _ _ ih1 ih2 =>
    intro w v hw hv
    obtain ⟨m, hm⟩ := MultiplicativeHyperring.hmul_nonempty c y
    exact Relation.EqvGen.trans _ _ _ (ih1 hw hm) (ih2 hm hv)

/-- Compatibility of `gammaStar` with hypermultiplication. -/
theorem gammaStar_hmul {a₁ a₂ b₁ b₂ u v : R} (ha : gammaStar a₁ a₂) (hb : gammaStar b₁ b₂)
    (hu : u ∈ HyperMul.hmul a₁ b₁) (hv : v ∈ HyperMul.hmul a₂ b₂) : gammaStar u v := by
  obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty a₂ b₁
  exact Relation.EqvGen.trans _ _ _ (gammaStar_hmul_right ha b₁ hu hw)
    (gammaStar_hmul_left a₂ hb hw hv)

end GammaCongruence

/-! ### Section 2: Fundamental Ring $R/\gamma^*$ and Universal Property -/

/-- Fundamental ring `R / γ*` of a multiplicative hyperring `R`. -/
@[expose] def FundamentalRing (R : Type*) [AddCommGroup R] [HyperMul R] : Type _ :=
  Quotient (gammaStarSetoid R)

namespace FundamentalRing

section Basic
variable {R : Type*} [AddCommGroup R] [HyperMul R]

/-- Canonical projection `R → FundamentalRing R`. -/
@[expose] def mk (x : R) : FundamentalRing R := Quotient.mk (gammaStarSetoid R) x

lemma mk_surjective : Function.Surjective (mk (R := R)) := Quotient.mk_surjective

@[elab_as_elim]
lemma induction_on {motive : FundamentalRing R → Prop} (q : FundamentalRing R)
    (h : ∀ x : R, motive (mk x)) : motive q := Quotient.inductionOn q h

@[simp, grind =] lemma mk_eq_iff {x y : R} : (mk x = mk y) ↔ gammaStar x y :=
  Quotient.eq (r := gammaStarSetoid R)

end Basic

section NonUnitalRing
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

instance instZero : Zero (FundamentalRing R) := ⟨mk 0⟩

instance instAdd : Add (FundamentalRing R) where
  add := Quotient.lift₂ (fun a b ↦ mk (a + b)) fun _ _ _ _ ha hb ↦
    Quotient.sound (gammaStar_add ha hb)

instance instNeg : Neg (FundamentalRing R) where
  neg := Quotient.lift (fun a ↦ mk (-a)) fun _ _ ha ↦ Quotient.sound (gammaStar_neg ha)

instance instSub : Sub (FundamentalRing R) where
  sub x y := x + -y

@[simp, grind =] lemma mk_zero : mk (0 : R) = (0 : FundamentalRing R) := rfl

@[simp, grind =] lemma mk_add (a b : R) : mk (a + b) = mk a + mk b := rfl

@[simp, grind =] lemma mk_neg (a : R) : mk (-a) = -mk a := rfl

@[simp, grind =] lemma mk_sub (a b : R) : mk (a - b) = mk a - mk b := by
  rw [sub_eq_add_neg, mk_add, mk_neg]
  rfl

/-- Additive abelian group structure on `FundamentalRing R`. -/
instance instAddCommGroup : AddCommGroup (FundamentalRing R) where
  add_assoc a b c := by
    induction a using induction_on with | h x =>
    induction b using induction_on with | h y =>
    induction c using induction_on with | h z =>
    exact congrArg mk (add_assoc x y z)
  zero_add a := by
    induction a using induction_on with | h x =>
    exact congrArg mk (zero_add x)
  add_zero a := by
    induction a using induction_on with | h x =>
    exact congrArg mk (add_zero x)
  nsmul := nsmulRec
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using induction_on with | h x =>
    exact congrArg mk (neg_add_cancel x)
  add_comm a b := by
    induction a using induction_on with | h x =>
    induction b using induction_on with | h y =>
    exact congrArg mk (add_comm x y)

noncomputable instance instMul : Mul (FundamentalRing R) where
  mul := Quotient.lift₂
    (fun a b ↦ mk (Classical.choose (MultiplicativeHyperring.hmul_nonempty a b)))
    fun _ _ _ _ ha hb ↦ Quotient.sound (gammaStar_hmul ha hb
      (Classical.choose_spec (MultiplicativeHyperring.hmul_nonempty _ _))
      (Classical.choose_spec (MultiplicativeHyperring.hmul_nonempty _ _)))

/-- For every `z ∈ a ∘ b`, `mk a * mk b = mk z` in `FundamentalRing R`. -/
theorem mk_mul_of_mem {a b z : R} (hz : z ∈ HyperMul.hmul a b) : mk a * mk b = mk z :=
  Quotient.sound (gammaStar_hmul (Relation.EqvGen.refl a) (Relation.EqvGen.refl b)
    (Classical.choose_spec (MultiplicativeHyperring.hmul_nonempty a b)) hz)

private lemma mul_add_aux (a b c : FundamentalRing R) : a * (b + c) = a * b + a * c := by
  induction a using induction_on with | h x =>
  induction b using induction_on with | h y =>
  induction c using induction_on with | h z =>
  obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty x (y + z)
  rcases MultiplicativeHyperring.hmul_add_subset x y z hw with ⟨u, hu, v, hv, rfl⟩
  rw [← mk_add y z, mk_mul_of_mem hw, mk_mul_of_mem hu, mk_mul_of_mem hv, mk_add]

private lemma add_mul_aux (a b c : FundamentalRing R) : (a + b) * c = a * c + b * c := by
  induction a using induction_on with | h x =>
  induction b using induction_on with | h y =>
  induction c using induction_on with | h z =>
  obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty (x + y) z
  rcases MultiplicativeHyperring.add_hmul_subset z x y hw with ⟨u, hu, v, hv, rfl⟩
  rw [← mk_add x y, mk_mul_of_mem hw, mk_mul_of_mem hu, mk_mul_of_mem hv, mk_add]

/-- Unconditional `NonUnitalRing` structure on `FundamentalRing R`. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (FundamentalRing R) where
  left_distrib a b c := by exact mul_add_aux a b c
  right_distrib a b c := by exact add_mul_aux a b c
  zero_mul a := by
    have h : (0 : FundamentalRing R) * a + 0 * a = 0 * a := by
      calc
        (0 : FundamentalRing R) * a + 0 * a = ((0 : FundamentalRing R) + 0) * a :=
          (add_mul_aux 0 0 a).symm
        _ = 0 * a := by rw [zero_add]
    have h2 := congrArg (· + -(0 * a)) h
    simpa [add_assoc] using h2
  mul_zero a := by
    have h : a * (0 : FundamentalRing R) + a * 0 = a * 0 := by
      calc
        a * (0 : FundamentalRing R) + a * 0 = a * ((0 : FundamentalRing R) + 0) :=
          (mul_add_aux a 0 0).symm
        _ = a * 0 := by rw [zero_add]
    have h2 := congrArg (· + -(a * 0)) h
    simpa [add_assoc] using h2
  mul_assoc a b c := by
    induction a using induction_on with | h x =>
    induction b using induction_on with | h y =>
    induction c using induction_on with | h z =>
    obtain ⟨u, hu⟩ := MultiplicativeHyperring.hmul_nonempty x y
    obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty u z
    have hw' : w ∈ hmulRight (HyperMul.hmul x y) z := mem_hmulRight_iff.mpr ⟨u, hu, hw⟩
    rw [hmulRight_def, MultiplicativeHyperring.hmul_assoc, ← hmulLeft_def] at hw'
    rcases mem_hmulLeft_iff.mp hw' with ⟨v, hv, hwv⟩
    rw [mk_mul_of_mem hu, mk_mul_of_mem hw, mk_mul_of_mem hv, mk_mul_of_mem hwv]

variable (R) in
/-- Canonical additive homomorphism `R →+ FundamentalRing R`. -/
@[expose] def mkAddMonoidHom : R →+ FundamentalRing R where
  toFun := mk
  map_zero' := rfl
  map_add' _ _ := rfl

variable (R) in
@[simp, grind =] lemma coe_mkAddMonoidHom : ⇑(mkAddMonoidHom R) = mk := rfl

private def evalHmulList₁ {A : Type*} [Mul A] (f : R → A) : R → List R → A
  | r, [] => f r
  | r, x :: xs => f r * evalHmulList₁ f x xs

private lemma map_hmulList₁_eq {A : Type*} [NonUnitalRing A] (f : R →+ A)
    (hmul : ∀ x y z : R, z ∈ HyperMul.hmul x y → f z = f x * f y) (r : R) (l : List R) :
    ∀ z ∈ hmulList₁ r l, f z = evalHmulList₁ f r l := by
  induction l generalizing r with
  | nil =>
    intro z hz
    rw [hmulList₁_nil, Set.mem_singleton_iff] at hz
    rw [hz]; rfl
  | cons x xs ih =>
    intro z hz
    rw [hmulList₁_cons, mem_hmulLeft_iff] at hz
    rcases hz with ⟨y, hy, hzy⟩
    rw [hmul r y z hzy, ih x y hy]; rfl

private def evalGammaTerm {A : Type*} [Add A] [Mul A] (f : R → A) :
    R × List R → List (R × List R) → A
  | (r, l), [] => evalHmulList₁ f r l
  | (r, l), t :: ts => evalHmulList₁ f r l + evalGammaTerm f t ts

private lemma map_gammaTermSet_eq {A : Type*} [NonUnitalRing A] (f : R →+ A)
    (hmul : ∀ x y z : R, z ∈ HyperMul.hmul x y → f z = f x * f y)
    (t : R × List R) (ts : List (R × List R)) :
    ∀ z ∈ gammaTermSet t ts, f z = evalGammaTerm f t ts := by
  induction ts generalizing t with
  | nil =>
    rcases t with ⟨r, l⟩
    exact map_hmulList₁_eq f hmul r l
  | cons u us ih =>
    rcases t with ⟨r, l⟩
    intro z hz
    rw [gammaTermSet_cons, Set.mem_add] at hz
    rcases hz with ⟨a, ha, b, hb, rfl⟩
    rw [f.map_add, map_hmulList₁_eq f hmul r l a ha, ih u b hb]; rfl

/-- Universal property of `FundamentalRing R`: any additive homomorphism `f : R →+ A` into a
non-unital ring satisfying `f z = f x * f y` for all `z ∈ x ∘ y` factors uniquely through
`FundamentalRing.mk` as a `NonUnitalRingHom`. -/
@[expose] def nonUnitalRingHomOf {A : Type*} [NonUnitalRing A] (f : R →+ A)
    (hmul : ∀ x y z : R, z ∈ HyperMul.hmul x y → f z = f x * f y) :
    FundamentalRing R →ₙ+* A where
  toFun := Quotient.lift f fun a b hab ↦ by
    induction hab with
    | rel _ _ h =>
      rcases h with ⟨t, ts, ha, hb⟩
      exact (map_gammaTermSet_eq f hmul t ts _ ha).trans
        (map_gammaTermSet_eq f hmul t ts _ hb).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  map_zero' := f.map_zero
  map_add' x y := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    exact f.map_add a b
  map_mul' x y := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmul_nonempty a b
    rw [mk_mul_of_mem hz]
    exact hmul a b z hz

@[simp, grind =] lemma nonUnitalRingHomOf_mk {A : Type*} [NonUnitalRing A] (f : R →+ A)
    (hmul : ∀ x y z : R, z ∈ HyperMul.hmul x y → f z = f x * f y) (x : R) :
    nonUnitalRingHomOf f hmul (mk x) = f x := rfl

end NonUnitalRing

section CommNonUnital
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

/-- When `R` is commutative, `FundamentalRing R` is a `NonUnitalCommRing`. -/
noncomputable instance instNonUnitalCommRing : NonUnitalCommRing (FundamentalRing R) where
  mul_comm a b := by
    induction a using induction_on with | h x =>
    induction b using induction_on with | h y =>
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmul_nonempty x y
    have hz' : z ∈ HyperMul.hmul y x := by rwa [CommMultiplicativeHyperring.hmul_comm]
    rw [mk_mul_of_mem hz, mk_mul_of_mem hz']

end CommNonUnital

section UnitalRing
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R] [One R] [IsHyperringIdentity R]

/-- Multiplicative identity `1 := mk 1` in `FundamentalRing R`. -/
instance instOne : One (FundamentalRing R) := ⟨mk 1⟩

omit [IsHyperringIdentity R] in
@[simp, grind =] lemma mk_one : mk (1 : R) = (1 : FundamentalRing R) := rfl

/-- When `R` has a weak identity `1`, `FundamentalRing R` is a unital `Ring`. -/
noncomputable instance instRing : Ring (FundamentalRing R) where
  __ := instNonUnitalRing
  one := 1
  one_mul a := by
    induction a using induction_on with | h x =>
    exact mk_mul_of_mem (IsHyperringIdentity.one_mem_hmul x)
  mul_one a := by
    induction a using induction_on with | h x =>
    exact mk_mul_of_mem (IsHyperringIdentity.mem_hmul_one x)

/-- Universal property of `FundamentalRing R` into a unital ring `A`. -/
@[expose] def ringHomOf {A : Type*} [Ring A] (f : R →+ A)
    (hmul : ∀ x y z : R, z ∈ HyperMul.hmul x y → f z = f x * f y) (hone : f 1 = 1) :
    FundamentalRing R →+* A where
  __ := nonUnitalRingHomOf f hmul
  map_one' := hone

@[simp, grind =] lemma ringHomOf_mk {A : Type*} [Ring A] (f : R →+ A)
    (hmul : ∀ x y z : R, z ∈ HyperMul.hmul x y → f z = f x * f y) (hone : f 1 = 1) (x : R) :
    ringHomOf f hmul hone (mk x) = f x := rfl

end UnitalRing

section CommRing
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R] [One R] [IsHyperringIdentity
    R]

/-- When `R` is commutative with weak identity `1`, `FundamentalRing R` is a `CommRing`. -/
noncomputable instance instCommRing : CommRing (FundamentalRing R) where
  __ := instRing
  mul_comm := instNonUnitalCommRing.mul_comm

end CommRing

end FundamentalRing

namespace Hyperideal

/-- The ideal `I / γ*` of `FundamentalRing R` generated by the image of a hyperideal `I`. -/
@[expose] def toFundamentalIdeal {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R] [One R]
    [IsHyperringIdentity R] (I : Hyperideal R) : Ideal (FundamentalRing R) where
  carrier := {q : FundamentalRing R | ∃ x ∈ I, FundamentalRing.mk x = q}
  zero_mem' := ⟨0, I.zero_mem, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, I.add_mem ha hb, rfl⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := FundamentalRing.mk_surjective c
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmul_nonempty r x
    refine ⟨z, I.hmul_subset_left r hx hz, ?_⟩
    change FundamentalRing.mk z = FundamentalRing.mk r * FundamentalRing.mk x
    exact (FundamentalRing.mk_mul_of_mem hz).symm

@[grind =] lemma mem_toFundamentalIdeal_iff {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]
    [One R]
    [IsHyperringIdentity R] {I : Hyperideal R} {q : FundamentalRing R} :
    q ∈ I.toFundamentalIdeal ↔ ∃ x ∈ I, FundamentalRing.mk x = q := Iff.rfl

/-- If `I` is $\gamma^*$-saturated (`gammaStar x y → x ∈ I → y ∈ I`), then
`mk x ∈ I / γ* ↔ x ∈ I`. -/
lemma mk_mem_toFundamentalIdeal_iff {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R] [One R]
    [IsHyperringIdentity R] {I : Hyperideal R}
    (hsat : ∀ a b : R, gammaStar a b → a ∈ I → b ∈ I) {x : R} :
    FundamentalRing.mk x ∈ I.toFundamentalIdeal ↔ x ∈ I :=
  ⟨fun ⟨y, hy, hyx⟩ ↦ hsat y x (FundamentalRing.mk_eq_iff.mp hyx) hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

end Hyperideal

end PaperLib.Hyperring
