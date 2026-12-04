module

public import PaperLib.Algebra.Hyperstructure.KrasnerNaryHyperring.Hyperideal

import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn

/-!
# Multiplicative Subsets and Krasner $(m, n)$-Hyperrings of Fractions

This module develops localization theory for commutative Krasner $(m, n)$-hyperrings
($m, n \ge 2$) on top of `PaperLib.Algebra.Hyperstructure.KrasnerNaryHyperring.Hyperideal`:

1. **$n$-ary multiplicative subsets (`NaryMulSubset`)**: nonempty subsets closed under `mulN`,
   unitality mixin `NaryMulSubset.IsUnital` (`1 ∈ S`), closure under `mul₂`, `mul₂Pow`,
   `listProd₂`, and `mulNIter`, direct products `NaryMulSubset.prod`, and automatic disjointness
   from the nilradical when disjoint from a hyperideal.
2. **Hyperring of fractions (`NaryLocalization S`)**: fraction quotient $S^{-1}H$ for any unital
   $n$-ary multiplicative subset $S$, common-denominator reduction for finite tuples, canonical
   `CanonicalNaryHypergroup m (NaryLocalization S)` and
   `CommKrasnerNaryHyperring m n (NaryLocalization S)` instances, and evaluation formulas for
   `haddN`, `pairSum`, `mulN`, `mul₂`, `mul₂Pow`, `0`, `1`, and negation.
3. **Extended and contracted hyperideals (`extIdeal`, `contractIdeal`)**: Galois connection
   between `NaryHyperideal m n H` and `NaryHyperideal m n (NaryLocalization S)`, exact membership
   characterizations, properness via disjointness from $S$, preservation of infima and primality,
   and localized multiplicative subsets `mapMulSubset` with unit inversion on `mapMulSubset S S`.
4. **Radical and nilradical localization**: exact commutation
   `radical (extIdeal S I) = extIdeal S (radical I)` and
   `nilradical m n (NaryLocalization S) = extIdeal S (nilradical m n H)`, plus a concrete
   multivalued $(3, 2)$-example localizing `NaryKrasner 3 2 NatSignHyper` at the odd elements.

## Main declarations

- `NaryMulSubset`, `NaryMulSubset.IsUnital`, `NaryMulSubset.prod`, `NaryMulSubset.one_mem`,
  `NaryMulSubset.mul₂_mem`, `NaryMulSubset.mul₂Pow_mem`, `NaryMulSubset.mulN_mem`,
  `NaryMulSubset.listProd₂_mem`, `NaryMulSubset.disjoint_nilradical_of_disjoint_hyperideal`.
- `NaryLocalization`, `NaryLocalization.mk`, `NaryLocalization.ind`,
  `NaryLocalization.mk_eq_mk_iff`, `NaryLocalization.instCanonicalNaryHypergroup`,
  `NaryLocalization.instCommKrasnerNaryHyperring`, `NaryLocalization.haddN_mk_same_denom`,
  `NaryLocalization.mulN_mk`, `NaryLocalization.mul₂_mk`, `NaryLocalization.mul₂Pow_mk`,
  `NaryLocalization.one_eq_mk`, `NaryLocalization.zero_eq_mk`, `NaryLocalization.mk_eq_zero_iff`.
- `NaryLocalization.extIdeal`, `NaryLocalization.mem_extIdeal_iff`,
  `NaryLocalization.mk_mem_extIdeal_iff`, `NaryLocalization.extIdeal_mono`,
  `NaryLocalization.extIdeal_bot`, `NaryLocalization.extIdeal_eq_top_iff`,
  `NaryLocalization.contractIdeal`, `NaryLocalization.mem_contractIdeal_iff`,
  `NaryLocalization.mem_contractIdeal_iff_exists`, `NaryLocalization.le_contractIdeal_extIdeal`,
  `NaryLocalization.extIdeal_contractIdeal`.
- `NaryLocalization.mapMulSubset`, `NaryLocalization.mem_mapMulSubset_iff`,
  `NaryLocalization.mk_mem_mapMulSubset_of_mem`,
  `NaryLocalization.isInvertible_of_mem_mapMulSubset_self`,
  `NaryLocalization.disjoint_mapMulSubset_extIdeal`.
- `NaryLocalization.radical_extIdeal`, `NaryLocalization.nilradical_eq_extIdeal`,
  `NaryLocalization.not_mem_nilradical_of_mk_not_mem`,
  `NaryLocalization.exists_multivalued_nontrivial_localization`.

## References

- R. Ameri, M. Norouzi, *Eur. J. Combin.* **34** (2013), 379–390 (`10.1016/j.ejc.2012.08.002`).
- S. Mirvakili, B. Davvaz, *Eur. J. Combin.* **31** (2010), 790–802 (`10.1016/j.ejc.2009.07.006`).
- B. Davvaz, *Polygroup Theory and Related Systems*, World Scientific (2012) (`10.1142/8593`).
-/

public section

namespace PaperLib.KrasnerNaryHyperring

open CanonicalNaryHypergroup CommKrasnerNaryHyperring NaryHyperop

/-! ### Section 1: $n$-ary Multiplicative Subsets (`NaryMulSubset`) -/

/-- An $n$-ary multiplicative subset of a commutative Krasner $(m, n)$-hyperring `H`: a nonempty
subset closed under the $n$-ary multiplication `HyperMulN.mulN`. -/
@[ext]
structure NaryMulSubset (m n : ℕ) (H : Type*) [Zero H] [Neg H] [One H]
    [CommKrasnerNaryHyperring m n H] where
  /-- Underlying subset of elements. -/
  carrier : Set H
  /-- Nonemptiness witness. -/
  nonempty' : carrier.Nonempty
  /-- Closure under $n$-ary multiplication. -/
  mulN_mem' : ∀ {t : Fin n → H}, (∀ i, t i ∈ carrier) → HyperMulN.mulN t ∈ carrier

namespace NaryMulSubset

section Basic
variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]

/-- Coercion from `NaryMulSubset m n H` to `Set H`. -/
instance instSetLike : SetLike (NaryMulSubset m n H) H where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

/-- Inclusion partial order on `NaryMulSubset m n H`. -/
instance instPartialOrder : PartialOrder (NaryMulSubset m n H) := PartialOrder.ofSetLike _

@[grind =]
theorem mem_carrier {S : NaryMulSubset m n H} {x : H} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

/-- Every $n$-ary multiplicative subset is nonempty. -/
theorem nonempty (S : NaryMulSubset m n H) : (S : Set H).Nonempty := S.nonempty'

/-- Closure of an $n$-ary multiplicative subset under `HyperMulN.mulN`. -/
theorem mulN_mem (S : NaryMulSubset m n H) {t : Fin n → H} (ht : ∀ i, t i ∈ S) :
    HyperMulN.mulN t ∈ S := S.mulN_mem' ht

/-- Closure of an $n$-ary multiplicative subset under iterated multiplication `mulNIter`. -/
theorem mulNIter_mem (S : NaryMulSubset m n H) :
    ∀ (l : ℕ) {t : Fin (l * (n - 1) + 1) → H}, (∀ i, t i ∈ S) → mulNIter (n := n) l t ∈ S
  | 0, _, ht => ht ⟨0, by simp⟩
  | l + 1, t, ht => by
    rw [mulNIter_succ]
    refine S.mulN_mem fun j ↦ ?_
    split_ifs
    · exact S.mulNIter_mem l fun i ↦ ht _
    · exact ht _

/-- Mixin asserting that an $n$-ary multiplicative subset contains the scalar identity `1`. -/
class IsUnital (S : NaryMulSubset m n H) : Prop where
  /-- Membership of the scalar identity `1` in `S`. -/
  one_mem' : (1 : H) ∈ S

@[grind =]
theorem isUnital_iff {S : NaryMulSubset m n H} : S.IsUnital ↔ (1 : H) ∈ S :=
  ⟨fun h ↦ h.one_mem', fun h ↦ ⟨h⟩⟩

/-- Membership of `1` in a unital $n$-ary multiplicative subset. -/
@[simp]
theorem one_mem (S : NaryMulSubset m n H) [S.IsUnital] : (1 : H) ∈ S := IsUnital.one_mem'

/-- Any $n$-ary multiplicative subset containing a unital one is unital. -/
theorem isUnital_of_le {S S' : NaryMulSubset m n H} [S.IsUnital] (h : S ≤ S') : S'.IsUnital :=
  ⟨h S.one_mem⟩

/-- Closure of a unital $n$-ary multiplicative subset under the induced binary product `mul₂`. -/
theorem mul₂_mem (S : NaryMulSubset m n H) [S.IsUnital] {a b : H} (ha : a ∈ S) (hb : b ∈ S) :
    mul₂ a b ∈ S := by
  refine S.mulN_mem (t := pairTuple (k := n) a b (1 : H)) fun i ↦ ?_
  simp only [pairTuple_apply]
  split_ifs
  · exact ha
  · exact hb
  · exact S.one_mem

/-- Closure of a unital $n$-ary multiplicative subset under binary powers `mul₂Pow`. -/
theorem mul₂Pow_mem (S : NaryMulSubset m n H) [S.IsUnital] {a : H} (ha : a ∈ S) :
    ∀ k : ℕ, mul₂Pow a k ∈ S
  | 0 => S.one_mem
  | k + 1 => S.mul₂_mem ha (S.mul₂Pow_mem ha k)

/-- Closure of a unital $n$-ary multiplicative subset under finite `mul₂`-products `listProd₂`. -/
theorem listProd₂_mem (S : NaryMulSubset m n H) [S.IsUnital] :
    ∀ {l : List H}, (∀ x ∈ l, x ∈ S) → listProd₂ l ∈ S
  | [], _ => S.one_mem
  | a :: _, hl =>
    S.mul₂_mem (hl a List.mem_cons_self)
      (S.listProd₂_mem fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

/-- Any unital $n$-ary multiplicative subset disjoint from a hyperideal is disjoint from the
nilradical. -/
theorem disjoint_nilradical_of_disjoint_hyperideal (S : NaryMulSubset m n H) [S.IsUnital]
    {I : NaryHyperideal m n H} (hdisj : Disjoint (I : Set H) (S : Set H)) :
    Disjoint (NaryHyperideal.nilradical m n H : Set H) (S : Set H) := by
  refine Set.disjoint_left.mpr fun x hxnil hxS ↦ ?_
  rcases NaryHyperideal.mem_nilradical_iff_mul₂Pow.mp hxnil with ⟨k, hk⟩
  have h0S : (0 : H) ∈ S := hk ▸ S.mul₂Pow_mem hxS k
  exact Set.disjoint_left.mp hdisj I.zero_mem h0S

/-- Fraction equivalence relation on `H × S`: `(a, s) ~ (b, t)` iff some `u ∈ S` satisfies
`mul₂ u (mul₂ a t) = mul₂ u (mul₂ b s)`. -/
def locRel (S : NaryMulSubset m n H) (p q : H × S) : Prop :=
  ∃ u ∈ S, mul₂ u (mul₂ p.1 q.2.1) = mul₂ u (mul₂ q.1 p.2.1)

@[grind =]
theorem locRel_iff {S : NaryMulSubset m n H} {p q : H × S} :
    S.locRel p q ↔ ∃ u ∈ S, mul₂ u (mul₂ p.1 q.2.1) = mul₂ u (mul₂ q.1 p.2.1) := Iff.rfl

private lemma mul₂_loc_lhs (u v a b c : H) :
    mul₂ (mul₂ (mul₂ u v) b) (mul₂ a c) = mul₂ (mul₂ u v) (mul₂ a (mul₂ b c)) := by
  calc
    mul₂ (mul₂ (mul₂ u v) b) (mul₂ a c)
      = mul₂ (mul₂ u v) (mul₂ b (mul₂ a c)) := mul₂_assoc _ _ _
    _ = mul₂ (mul₂ u v) (mul₂ a (mul₂ b c)) := by
          rw [← mul₂_assoc b a c, mul₂_comm b a, mul₂_assoc a b c]

private lemma mul₂_loc_norm (u v a b c : H) :
    mul₂ (mul₂ v c) (mul₂ u (mul₂ a b)) = mul₂ (mul₂ u v) (mul₂ a (mul₂ b c)) := by
  calc
    mul₂ (mul₂ v c) (mul₂ u (mul₂ a b))
      = mul₂ v (mul₂ c (mul₂ u (mul₂ a b))) := mul₂_assoc _ _ _
    _ = mul₂ v (mul₂ u (mul₂ c (mul₂ a b))) := by
          rw [← mul₂_assoc c u, mul₂_comm c u, mul₂_assoc u c]
    _ = mul₂ (mul₂ u v) (mul₂ c (mul₂ a b)) := by
          rw [← mul₂_assoc v u, mul₂_comm v u]
    _ = mul₂ (mul₂ u v) (mul₂ a (mul₂ b c)) := by
          rw [mul₂_comm c (mul₂ a b), mul₂_assoc a b c, mul₂_comm b c, mul₂_comm c b]

/-- Setoid induced by `locRel S` on `H × S` for any unital $n$-ary multiplicative subset `S`. -/
@[expose]
def locSetoid (S : NaryMulSubset m n H) [S.IsUnital] : Setoid (H × S) where
  r := S.locRel
  iseqv :=
    { refl := fun _ ↦ locRel_iff.mpr ⟨1, S.one_mem, rfl⟩
      symm := fun h ↦ let ⟨u, hu, heq⟩ := locRel_iff.mp h; locRel_iff.mpr ⟨u, hu, heq.symm⟩
      trans := fun {p q r} h1 h2 ↦ by
        rcases locRel_iff.mp h1 with ⟨u, hu, h1⟩
        rcases locRel_iff.mp h2 with ⟨v, hv, h2⟩
        refine locRel_iff.mpr
          ⟨mul₂ (mul₂ u v) q.2.1, S.mul₂_mem (S.mul₂_mem hu hv) q.2.2, ?_⟩
        calc
          mul₂ (mul₂ (mul₂ u v) q.2.1) (mul₂ p.1 r.2.1)
            = mul₂ (mul₂ v r.2.1) (mul₂ u (mul₂ p.1 q.2.1)) := by
                rw [mul₂_loc_lhs, ← mul₂_loc_norm]
          _ = mul₂ (mul₂ v r.2.1) (mul₂ u (mul₂ q.1 p.2.1)) := by rw [h1]
          _ = mul₂ (mul₂ u p.2.1) (mul₂ v (mul₂ q.1 r.2.1)) := by
                rw [mul₂_loc_norm u v q.1 p.2.1 r.2.1, mul₂_loc_norm v u q.1 r.2.1 p.2.1,
                  mul₂_comm v u, mul₂_comm p.2.1 r.2.1]
          _ = mul₂ (mul₂ u p.2.1) (mul₂ v (mul₂ r.1 q.2.1)) := by rw [h2]
          _ = mul₂ (mul₂ (mul₂ u v) q.2.1) (mul₂ r.1 p.2.1) := by
                rw [mul₂_loc_norm v u r.1 q.2.1 p.2.1, mul₂_loc_lhs u v r.1 q.2.1 p.2.1,
                  mul₂_comm v u] }

end Basic

section Prod
variable {m n : ℕ} {H₁ H₂ : Type*} [Zero H₁] [Neg H₁] [One H₁] [Zero H₂] [Neg H₂] [One H₂]
  [CommKrasnerNaryHyperring m n H₁] [CommKrasnerNaryHyperring m n H₂]

/-- Direct product `S₁.prod S₂` of two $n$-ary multiplicative subsets in `H₁ × H₂`. -/
def prod (S₁ : NaryMulSubset m n H₁) (S₂ : NaryMulSubset m n H₂) :
    NaryMulSubset m n (H₁ × H₂) where
  carrier := {p : H₁ × H₂ | p.1 ∈ S₁ ∧ p.2 ∈ S₂}
  nonempty' := let ⟨a, ha⟩ := S₁.nonempty; let ⟨b, hb⟩ := S₂.nonempty; ⟨(a, b), ha, hb⟩
  mulN_mem' {t} ht := by
    rw [prod_mulN_eq]
    exact ⟨S₁.mulN_mem fun i ↦ (ht i).1, S₂.mulN_mem fun i ↦ (ht i).2⟩

@[simp, grind =]
theorem mem_prod {S₁ : NaryMulSubset m n H₁} {S₂ : NaryMulSubset m n H₂} {p : H₁ × H₂} :
    p ∈ prod S₁ S₂ ↔ p.1 ∈ S₁ ∧ p.2 ∈ S₂ := Iff.rfl

/-- Product of two unital $n$-ary multiplicative subsets is unital. -/
instance instIsUnitalProd (S₁ : NaryMulSubset m n H₁) (S₂ : NaryMulSubset m n H₂)
    [S₁.IsUnital] [S₂.IsUnital] : (prod S₁ S₂).IsUnital :=
  ⟨⟨S₁.one_mem, S₂.one_mem⟩⟩

end Prod

end NaryMulSubset

/-! ### Section 2: Krasner $(m, n)$-Hyperring of Fractions (`NaryLocalization`) -/

/-- The Krasner $(m, n)$-hyperring of fractions $S^{-1}H$ associated with a unital $n$-ary
multiplicative subset `S` of a commutative Krasner $(m, n)$-hyperring `H`. -/
@[expose]
def NaryLocalization {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H]
    [CommKrasnerNaryHyperring m n H] (S : NaryMulSubset m n H) [S.IsUnital] : Type _ :=
  Quotient (NaryMulSubset.locSetoid S)

namespace NaryLocalization

section Algebra
variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]
variable {S : NaryMulSubset m n H} [S.IsUnital]

/-- Construct a fraction `a / s` in `NaryLocalization S`. -/
@[expose]
def mk (S : NaryMulSubset m n H) [S.IsUnital] (a : H) (s : S) : NaryLocalization S :=
  Quotient.mk (NaryMulSubset.locSetoid S) (a, s)

/-- Induction principle on `NaryLocalization S` via fraction representatives `mk S a s`. -/
@[elab_as_elim]
theorem ind {p : NaryLocalization S → Prop} (h : ∀ (a : H) (s : S), p (mk S a s))
    (q : NaryLocalization S) : p q :=
  Quotient.inductionOn q (fun ⟨a, s⟩ ↦ h a s)

/-- Every element of `NaryLocalization S` is a fraction `mk S a s`. -/
theorem exists_rep (q : NaryLocalization S) : ∃ (a : H) (s : S), q = mk S a s :=
  ind (fun a s ↦ ⟨a, s, rfl⟩) q

/-- Equality criterion for fractions in `NaryLocalization S`. -/
@[grind =]
theorem mk_eq_mk_iff {a b : H} {s t : S} :
    mk S a s = mk S b t ↔ ∃ u ∈ S, mul₂ u (mul₂ a t.1) = mul₂ u (mul₂ b s.1) :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- Fraction equality from cross-multiplication equality `mul₂ a t = mul₂ b s`. -/
theorem mk_eq_of_mul₂_eq {a b : H} {s t : S} (h : mul₂ a t.1 = mul₂ b s.1) :
    mk S a s = mk S b t :=
  mk_eq_mk_iff.mpr ⟨1, S.one_mem, by rw [h]⟩

/-- Common-denominator equality criterion in `NaryLocalization S`. -/
theorem mk_eq_mk_of_same_denom {a b : H} {s : S} :
    mk S a s = mk S b s ↔ ∃ u ∈ S, mul₂ u a = mul₂ u b := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨mul₂ v s.1, S.mul₂_mem hv s.2, ?_⟩
    calc
      mul₂ (mul₂ v s.1) a = mul₂ v (mul₂ a s.1) := by rw [mul₂_assoc, mul₂_comm s.1 a]
      _ = mul₂ v (mul₂ b s.1) := h
      _ = mul₂ (mul₂ v s.1) b := by rw [mul₂_comm b s.1, ← mul₂_assoc]
  · rintro ⟨u, hu, h⟩
    refine ⟨u, hu, ?_⟩
    rw [← mul₂_assoc, h, mul₂_assoc]

/-- Left cancellation of a common factor from `S` in numerator and denominator. -/
theorem mk_mul₂_cancel (u : S) (a : H) (s : S) :
    mk S (mul₂ u.1 a) ⟨mul₂ u.1 s.1, S.mul₂_mem u.2 s.2⟩ = mk S a s :=
  mk_eq_of_mul₂_eq (by rw [mul₂_assoc, mul₂_comm a s.1, ← mul₂_assoc, mul₂_comm (mul₂ u.1 s.1)])

/-- Right cancellation of a common factor from `S` in numerator and denominator. -/
theorem mk_mul₂_cancel_right (a : H) (s u : S) :
    mk S (mul₂ a u.1) ⟨mul₂ s.1 u.1, S.mul₂_mem s.2 u.2⟩ = mk S a s := by
  have h1 : (⟨mul₂ s.1 u.1, S.mul₂_mem s.2 u.2⟩ : S) = ⟨mul₂ u.1 s.1, S.mul₂_mem u.2 s.2⟩ :=
    Subtype.ext (mul₂_comm s.1 u.1)
  rw [mul₂_comm a u.1, h1]
  exact mk_mul₂_cancel u a s

private lemma mul₂_listProd₂_update_one :
    ∀ {k : ℕ} (f : Fin k → H) (i : Fin k),
      mul₂ (f i) (listProd₂ (List.ofFn (Function.update f i 1))) = listProd₂ (List.ofFn f)
  | 0, _, i => Fin.elim0 i
  | k + 1, f, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hupd : (fun t : Fin k ↦ Function.update f 0 1 t.succ) = fun t ↦ f t.succ := by
        ext t; simp [Fin.succ_ne_zero]
      rw [List.ofFn_succ, List.ofFn_succ, listProd₂_cons, listProd₂_cons, Function.update_self,
        hupd, one_mul₂]
    · have hupd : (fun t : Fin k ↦ Function.update f j.succ 1 t.succ) =
          Function.update (fun t : Fin k ↦ f t.succ) j 1 := by
        ext t; simp only [Function.update_apply, Fin.succ_inj]
      rw [List.ofFn_succ, List.ofFn_succ, listProd₂_cons, listProd₂_cons,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, hupd, ← mul₂_assoc,
        mul₂_comm (f j.succ) (f 0), mul₂_assoc,
        mul₂_listProd₂_update_one (fun t ↦ f t.succ) j]

/-- Common-denominator representation for any finite tuple of fractions in
`NaryLocalization S`. -/
theorem exists_common_denom {k : ℕ} (q : Fin k → NaryLocalization S) :
    ∃ (d : S) (a : Fin k → H), ∀ i : Fin k, q i = mk S (a i) d := by
  classical
  choose b t hbt using fun i ↦ exists_rep (q i)
  let tVal : Fin k → H := fun i ↦ (t i).1
  let dVal : H := listProd₂ (List.ofFn tVal)
  have hd : dVal ∈ S := S.listProd₂_mem fun x hx ↦ by
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    exact (t i).2
  let d : S := ⟨dVal, hd⟩
  let hat : Fin k → H := fun i ↦ listProd₂ (List.ofFn (Function.update tVal i 1))
  have hhat_mem : ∀ i : Fin k, hat i ∈ S := fun i ↦ S.listProd₂_mem fun x hx ↦ by
    rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using S.one_mem
    · rw [Function.update_of_ne hji]; exact (t j).2
  refine ⟨d, fun i ↦ mul₂ (b i) (hat i), fun i ↦ ?_⟩
  rw [hbt i]
  have hprod : (⟨mul₂ (t i).1 (hat i), S.mul₂_mem (t i).2 (hhat_mem i)⟩ : S) = d :=
    Subtype.ext (mul₂_listProd₂_update_one tVal i)
  rw [← hprod, mk_mul₂_cancel_right (b i) (t i) ⟨hat i, hhat_mem i⟩]

/-- Zero element `0 / 1` of `NaryLocalization S`. -/
instance instZero : Zero (NaryLocalization S) := ⟨mk S 0 ⟨1, S.one_mem⟩⟩

/-- Scalar identity `1 / 1` of `NaryLocalization S`. -/
instance instOne : One (NaryLocalization S) := ⟨mk S 1 ⟨1, S.one_mem⟩⟩

/-- Negation `-(a / s) = (-a) / s` on `NaryLocalization S`. -/
instance instNeg : Neg (NaryLocalization S) where
  neg q := Quotient.liftOn q
    (fun p ↦ Quotient.mk (NaryMulSubset.locSetoid S) (-p.1, p.2))
    (fun p₁ p₂ h ↦ by
      rcases (NaryMulSubset.locRel_iff (S := S)).mp h with ⟨u, hu, heq⟩
      exact Quotient.sound ⟨u, hu, by
        change mul₂ u (mul₂ (-p₁.1) p₂.2.1) = mul₂ u (mul₂ (-p₂.1) p₁.2.1)
        rw [neg_mul₂, mul₂_neg, neg_mul₂, mul₂_neg, heq]⟩)

/-- Representation of `0 : NaryLocalization S` as `mk S 0 ⟨1, S.one_mem⟩`. -/
theorem zero_eq_mk : (0 : NaryLocalization S) = mk S 0 ⟨1, S.one_mem⟩ := rfl

/-- Representation of `1 : NaryLocalization S` as `mk S 1 ⟨1, S.one_mem⟩`. -/
theorem one_eq_mk : (1 : NaryLocalization S) = mk S 1 ⟨1, S.one_mem⟩ := rfl

@[simp, grind =]
theorem neg_mk (a : H) (s : S) : -(mk S a s) = mk S (-a) s := rfl

@[simp, grind =]
theorem mk_zero (s : S) : mk S 0 s = 0 :=
  mk_eq_of_mul₂_eq (by simp)

@[simp, grind =]
theorem mk_self (s : S) : mk S s.1 s = 1 :=
  mk_eq_of_mul₂_eq (by simp)

/-- Vanishing criterion for fractions in `NaryLocalization S`. -/
@[grind =]
theorem mk_eq_zero_iff {a : H} {s : S} : mk S a s = 0 ↔ ∃ u ∈ S, mul₂ u a = 0 := by
  rw [zero_eq_mk, mk_eq_mk_iff]
  simp only [mul₂_one, zero_mul₂, mul₂_zero]

/-- $m$-ary hyperaddition on `NaryLocalization S` via common-denominator liftings. -/
instance instHyperAddN : HyperAddN m (NaryLocalization S) where
  haddN q := {z : NaryLocalization S |
    ∃ (d : S) (a : Fin m → H) (w : H),
      (∀ i : Fin m, q i = mk S (a i) d) ∧ w ∈ HyperAddN.haddN a ∧ z = mk S w d}

/-- Over any common denominator `d : S`, `haddN` on `NaryLocalization S` is the image of `haddN`
in `H` under `mk S · d`. -/
theorem haddN_mk_same_denom (d : S) (a : Fin m → H) :
    HyperAddN.haddN (fun i : Fin m ↦ mk S (a i) d) =
      (fun w ↦ mk S w d) '' HyperAddN.haddN a := by
  classical
  ext z
  constructor
  · rintro ⟨d', a', w', hq, hw', rfl⟩
    have hrel : ∀ i : Fin m, ∃ u ∈ S, mul₂ u (mul₂ (a i) d'.1) = mul₂ u (mul₂ (a' i) d.1) :=
      fun i ↦ mk_eq_mk_iff.mp (hq i)
    choose u huS hueq using hrel
    let U : H := listProd₂ (List.ofFn u)
    have hUS : U ∈ S := S.listProd₂_mem fun x hx ↦ by
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact huS i
    have hscaled : ∀ i : Fin m, mul₂ (mul₂ U d.1) (a' i) = mul₂ (mul₂ U d'.1) (a i) := by
      intro i
      let hat := listProd₂ (List.ofFn (Function.update u i 1))
      have hU : mul₂ (u i) hat = U := mul₂_listProd₂_update_one u i
      have hreassoc : ∀ x y : H,
          mul₂ (mul₂ U x) y = mul₂ hat (mul₂ (u i) (mul₂ y x)) := fun x y ↦ by
        calc
          mul₂ (mul₂ U x) y
            = mul₂ (mul₂ (mul₂ (u i) hat) x) y := by rw [hU]
          _ = mul₂ (mul₂ hat (u i)) (mul₂ x y) := by rw [mul₂_assoc, mul₂_comm (u i) hat]
          _ = mul₂ hat (mul₂ (u i) (mul₂ y x)) := by rw [mul₂_assoc, mul₂_comm x y]
      rw [hreassoc d.1 (a' i), hreassoc d'.1 (a i), hueq i]
    have him : mul₂ (mul₂ U d.1) w' ∈ (mul₂ (mul₂ U d'.1)) '' HyperAddN.haddN a := by
      rw [mul₂_haddN, ← funext hscaled]
      exact mul₂_haddN_mem hw'
    rcases him with ⟨w, hw, heq⟩
    refine ⟨w, hw, mk_eq_mk_iff.mpr ⟨U, hUS, ?_⟩⟩
    calc
      mul₂ U (mul₂ w d'.1)
        = mul₂ (mul₂ U d'.1) w := by rw [mul₂_comm w d'.1, ← mul₂_assoc]
      _ = mul₂ (mul₂ U d.1) w' := heq
      _ = mul₂ U (mul₂ w' d.1) := by rw [mul₂_assoc, mul₂_comm d.1 w']
  · rintro ⟨w, hw, rfl⟩
    exact ⟨d, a, w, fun _ ↦ rfl, hw, rfl⟩

/-- Binary localization product used to construct `HyperMulN` on `NaryLocalization S`. -/
private def locMul₂ (q₁ q₂ : NaryLocalization S) : NaryLocalization S :=
  Quotient.lift₂
    (fun p₁ p₂ : H × S ↦
      Quotient.mk (NaryMulSubset.locSetoid S)
        (mul₂ p₁.1 p₂.1, ⟨mul₂ p₁.2.1 p₂.2.1, S.mul₂_mem p₁.2.2 p₂.2.2⟩))
    (fun a₁ a₂ b₁ b₂ (h1 : S.locRel a₁ b₁) (h2 : S.locRel a₂ b₂) ↦ by
      rcases h1 with ⟨u, hu, h1⟩
      rcases h2 with ⟨v, hv, h2⟩
      refine Quotient.sound ⟨mul₂ u v, S.mul₂_mem hu hv, ?_⟩
      change mul₂ (mul₂ u v) (mul₂ (mul₂ a₁.1 a₂.1) (mul₂ b₁.2.1 b₂.2.1)) =
        mul₂ (mul₂ u v) (mul₂ (mul₂ b₁.1 b₂.1) (mul₂ a₁.2.1 a₂.2.1))
      have step : ∀ x₁ x₂ y₁ y₂ : H,
          mul₂ (mul₂ u v) (mul₂ (mul₂ x₁ x₂) (mul₂ y₁ y₂)) =
            mul₂ (mul₂ u (mul₂ x₁ y₁)) (mul₂ v (mul₂ x₂ y₂)) := fun x₁ x₂ y₁ y₂ ↦ by
        calc
          mul₂ (mul₂ u v) (mul₂ (mul₂ x₁ x₂) (mul₂ y₁ y₂))
            = mul₂ (mul₂ u v) (mul₂ (mul₂ x₁ y₁) (mul₂ x₂ y₂)) := by
                rw [mul₂_assoc x₁, ← mul₂_assoc x₂ y₁ y₂, mul₂_comm x₂ y₁,
                  mul₂_assoc y₁ x₂ y₂, ← mul₂_assoc x₁]
          _ = mul₂ (mul₂ u (mul₂ x₁ y₁)) (mul₂ v (mul₂ x₂ y₂)) := by
                rw [mul₂_assoc u, ← mul₂_assoc v (mul₂ x₁ y₁), mul₂_comm v (mul₂ x₁ y₁),
                  mul₂_assoc (mul₂ x₁ y₁), ← mul₂_assoc u]
      rw [step, step, h1, h2])
    q₁ q₂

private lemma locMul₂_mk (a b : H) (s t : S) :
    locMul₂ (mk S a s) (mk S b t) =
      mk S (mul₂ a b) ⟨mul₂ s.1 t.1, S.mul₂_mem s.2 t.2⟩ := rfl

private def locListProd₂ : List (NaryLocalization S) → NaryLocalization S
  | [] => 1
  | q :: qs => locMul₂ q (locListProd₂ qs)

private lemma locListProd₂_ofFn_mk :
    ∀ {k : ℕ} (a : Fin k → H) (s : Fin k → S),
      locListProd₂ (List.ofFn fun i : Fin k ↦ mk S (a i) (s i)) =
        mk S (listProd₂ (List.ofFn a))
          ⟨listProd₂ (List.ofFn fun i : Fin k ↦ (s i).1),
            S.listProd₂_mem fun x hx ↦ by
              rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact (s i).2⟩
  | 0, _, _ => rfl
  | k + 1, a, s => by
    rw [List.ofFn_succ, locListProd₂,
      locListProd₂_ofFn_mk (fun i ↦ a i.succ) (fun i ↦ s i.succ), locMul₂_mk]
    exact mk_eq_of_mul₂_eq (by simp only [List.ofFn_succ, listProd₂_cons])

/-- $n$-ary multiplication on `NaryLocalization S`. -/
def mulN (x : Fin n → NaryLocalization S) : NaryLocalization S :=
  locListProd₂ (List.ofFn x)

/-- $n$-ary multiplication instance on `NaryLocalization S`. -/
instance instHyperMulN : HyperMulN n (NaryLocalization S) := ⟨mulN⟩

/-- Evaluation of `HyperMulN.mulN` on a tuple of fractions. -/
@[simp]
theorem mulN_mk (a : Fin n → H) (s : Fin n → S) :
    HyperMulN.mulN (fun i : Fin n ↦ mk S (a i) (s i)) =
      mk S (HyperMulN.mulN a)
        ⟨HyperMulN.mulN (fun i ↦ (s i).1), S.mulN_mem (fun i ↦ (s i).2)⟩ := by
  change locListProd₂ (List.ofFn fun i : Fin n ↦ mk S (a i) (s i)) = _
  rw [locListProd₂_ofFn_mk]
  refine mk_eq_of_mul₂_eq ?_
  dsimp only
  rw [CommKrasnerNaryHyperring.mulN_eq_listProd a,
    CommKrasnerNaryHyperring.mulN_eq_listProd (fun i ↦ (s i).1)]

/-- Canonical $m$-ary hypergroup structure on `NaryLocalization S`. -/
instance instCanonicalNaryHypergroup : CanonicalNaryHypergroup m (NaryLocalization S) where
  two_le := CanonicalNaryHypergroup.two_le (m := m) (H := H)
  haddN_nonempty x := by
    rcases exists_common_denom x with ⟨d, a, ha⟩
    rw [show x = fun i ↦ mk S (a i) d from funext ha, haddN_mk_same_denom]
    exact (CanonicalNaryHypergroup.haddN_nonempty a).image _
  haddN_assoc i j y := by
    have hm := CanonicalNaryHypergroup.two_le (m := m) (H := H)
    rcases exists_common_denom y with ⟨d, c, hc⟩
    have hy : y = fun k ↦ mk S (c k) d := funext hc
    have hAt : ∀ k : Fin m,
        haddNAt hm k y = (fun v ↦ mk S v d) '' haddNAt hm k c := by
      intro k
      ext w
      simp only [mem_haddNAt_iff, Set.mem_image]
      have hin : innerSlice hm k y = fun t ↦ mk S (innerSlice hm k c t) d := by
        ext t; simp [innerSlice_apply, hy]
      rw [hin, haddN_mk_same_denom]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hw⟩
        have hout : outerSlice hm k y (mk S u d) = fun s ↦ mk S (outerSlice hm k c u s) d := by
          ext s; simp only [outerSlice_apply, hy]; split_ifs <;> rfl
        rw [hout, haddN_mk_same_denom] at hw
        rcases hw with ⟨v, hv, rfl⟩
        exact ⟨v, ⟨u, hu, hv⟩, rfl⟩
      · rintro ⟨v, ⟨u, hu, hv⟩, rfl⟩
        refine ⟨mk S u d, ⟨u, hu, rfl⟩, ?_⟩
        have hout : outerSlice hm k y (mk S u d) = fun s ↦ mk S (outerSlice hm k c u s) d := by
          ext s; simp only [outerSlice_apply, hy]; split_ifs <;> rfl
        rw [hout, haddN_mk_same_denom]
        exact ⟨v, hv, rfl⟩
    rw [hAt i, hAt j, CanonicalNaryHypergroup.haddN_assoc i j c]
  haddN_comm σ x := by
    rcases exists_common_denom x with ⟨d, a, ha⟩
    have hx : x = fun i ↦ mk S (a i) d := funext ha
    have hcomp : x ∘ σ = fun i ↦ mk S ((a ∘ σ) i) d := funext fun i ↦ ha (σ i)
    rw [hcomp, hx, haddN_mk_same_denom, haddN_mk_same_denom,
      CanonicalNaryHypergroup.haddN_comm σ a]
  haddN_zero q := by
    rcases exists_rep q with ⟨a, d, rfl⟩
    have hrep : repPrefix (k := m) 1 (mk S a d) (0 : NaryLocalization S) =
        fun i ↦ mk S (repPrefix (k := m) 1 a 0 i) d := by
      ext i; simp only [repPrefix_apply]; split_ifs <;> simp
    rw [hrep, haddN_mk_same_denom, CanonicalNaryHypergroup.haddN_zero, Set.image_singleton]
  neg_zero' := by
    rw [zero_eq_mk, neg_mk, CanonicalNaryHypergroup.neg_zero]
  zero_mem_haddN_neg q := by
    rcases exists_rep q with ⟨a, d, rfl⟩
    have hp : pairTuple (k := m) (mk S a d) (-(mk S a d)) (0 : NaryLocalization S) =
        fun i ↦ mk S (pairTuple (k := m) a (-a) 0 i) d := by
      ext i; simp only [pairTuple_apply]; split_ifs <;> simp
    rw [hp, haddN_mk_same_denom]
    exact ⟨0, CanonicalNaryHypergroup.zero_mem_haddN_neg a, mk_zero d⟩
  eq_neg_of_zero_mem_haddN {q₁ q₂} h := by
    rcases exists_rep q₁ with ⟨a₁, s₁, rfl⟩
    rcases exists_rep q₂ with ⟨a₂, s₂, rfl⟩
    let d : S := ⟨mul₂ s₁.1 s₂.1, S.mul₂_mem s₁.2 s₂.2⟩
    have h1 : mk S a₁ s₁ = mk S (mul₂ a₁ s₂.1) d :=
      (mk_mul₂_cancel_right a₁ s₁ s₂).symm
    have h2 : mk S a₂ s₂ = mk S (mul₂ s₁.1 a₂) d :=
      (mk_mul₂_cancel s₁ a₂ s₂).symm
    rw [h1, h2] at h ⊢
    have hp : pairTuple (k := m) (mk S (mul₂ a₁ s₂.1) d) (mk S (mul₂ s₁.1 a₂) d)
        (0 : NaryLocalization S) =
        fun i ↦ mk S (pairTuple (k := m) (mul₂ a₁ s₂.1) (mul₂ s₁.1 a₂) 0 i) d := by
      ext i; simp only [pairTuple_apply]; split_ifs <;> simp
    rw [hp, haddN_mk_same_denom] at h
    rcases h with ⟨w, hw, hw0⟩
    rcases mk_eq_zero_iff.mp hw0 with ⟨u, huS, huw⟩
    have h0mem : (0 : H) ∈ HyperAddN.haddN
        (pairTuple (k := m) (mul₂ u (mul₂ a₁ s₂.1)) (mul₂ u (mul₂ s₁.1 a₂)) 0) := by
      have hm := mul₂_haddN_mem (r := u) hw
      rw [huw] at hm
      rwa [show (fun k : Fin m ↦ mul₂ u (pairTuple (k := m) (mul₂ a₁ s₂.1) (mul₂ s₁.1 a₂) 0 k)) =
        pairTuple (k := m) (mul₂ u (mul₂ a₁ s₂.1)) (mul₂ u (mul₂ s₁.1 a₂)) 0 from by
          ext k; simp only [pairTuple_apply]; split_ifs <;> simp] at hm
    have heq : mul₂ u (mul₂ s₁.1 a₂) = mul₂ u (-(mul₂ a₁ s₂.1)) := by
      rw [mul₂_neg]
      exact CanonicalNaryHypergroup.eq_neg_of_zero_mem_haddN h0mem
    rw [neg_mk]
    exact mk_eq_mk_of_same_denom.mpr ⟨u, huS, heq⟩
  mem_haddN_rev {q} {x} hq i := by
    rcases exists_common_denom x with ⟨d, a, ha⟩
    have hx : x = fun j ↦ mk S (a j) d := funext ha
    rw [hx, haddN_mk_same_denom] at hq
    rcases hq with ⟨w, hw, rfl⟩
    have hupd : Function.update (fun j : Fin m ↦ -x j) i (mk S w d) =
        fun j ↦ mk S (Function.update (fun j : Fin m ↦ -a j) i w j) d := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, ha j]
    rw [hupd, haddN_mk_same_denom, ha i]
    exact ⟨a i, CanonicalNaryHypergroup.mem_haddN_rev hw i, rfl⟩

/-- Commutative Krasner $(m, n)$-hyperring structure on `NaryLocalization S`. -/
instance instCommKrasnerNaryHyperring : CommKrasnerNaryHyperring m n (NaryLocalization S) where
  two_le_n := CommKrasnerNaryHyperring.two_le_n (m := m) (n := n) (H := H)
  mulN_assoc i j y := by
    classical
    have hn := CommKrasnerNaryHyperring.two_le_n (m := m) (n := n) (H := H)
    choose a s has using fun k ↦ exists_rep (y k)
    have hAt : ∀ k : Fin n,
        mulNAt hn k y =
          mk S (mulNAt hn k a)
            ⟨mulNAt hn k (fun t ↦ (s t).1),
              S.mulN_mem fun t ↦ by
                simp only [outerSlice_apply]
                split_ifs
                · exact (s _).2
                · exact S.mulN_mem fun r ↦ (s _).2
                · exact (s _).2⟩ := by
      intro k
      have hin : innerSlice hn k y =
          fun t ↦ mk S (innerSlice hn k a t) (innerSlice hn k s t) := by
        ext t; exact has _
      have hmulIn : HyperMulN.mulN (innerSlice hn k y) =
          mk S (HyperMulN.mulN (innerSlice hn k a))
            ⟨HyperMulN.mulN (innerSlice hn k (fun t ↦ (s t).1)),
              S.mulN_mem fun t ↦ (s _).2⟩ := by
        rw [hin, mulN_mk]
        rfl
      let sIn : S :=
        ⟨HyperMulN.mulN (innerSlice hn k (fun t ↦ (s t).1)), S.mulN_mem fun t ↦ (s _).2⟩
      have hout : outerSlice hn k y (HyperMulN.mulN (innerSlice hn k y)) =
          fun r ↦ mk S (outerSlice hn k a (HyperMulN.mulN (innerSlice hn k a)) r)
            (outerSlice hn k s sIn r) := by
        ext r
        simp only [outerSlice_apply]
        split_ifs
        · exact has _
        · exact hmulIn
        · exact has _
      rw [mulNAt_def, hout, mulN_mk]
      refine mk_eq_of_mul₂_eq ?_
      dsimp only
      have hden : (fun r : Fin n ↦ (outerSlice hn k s sIn r).1) =
          outerSlice hn k (fun t ↦ (s t).1)
            (HyperMulN.mulN (innerSlice hn k (fun t ↦ (s t).1))) := by
        ext r; simp only [outerSlice_apply]; split_ifs <;> rfl
      rw [hden, ← mulNAt_def, ← mulNAt_def]
    rw [hAt i, hAt j]
    refine mk_eq_of_mul₂_eq ?_
    dsimp only
    rw [CommKrasnerNaryHyperring.mulN_assoc i j a,
      CommKrasnerNaryHyperring.mulN_assoc i j (fun t ↦ (s t).1)]
  mulN_comm σ x := by
    classical
    choose a s has using fun i ↦ exists_rep (x i)
    have hx : x = fun i ↦ mk S (a i) (s i) := funext has
    have hcomp : x ∘ σ = fun i ↦ mk S ((a ∘ σ) i) ((s ∘ σ) i) := funext fun i ↦ has (σ i)
    rw [hcomp, hx, mulN_mk, mulN_mk]
    refine mk_eq_of_mul₂_eq ?_
    dsimp only
    rw [CommKrasnerNaryHyperring.mulN_comm σ a,
      show (fun i ↦ ((s ∘ σ) i).1) = (fun i ↦ (s i).1) ∘ σ from rfl,
      CommKrasnerNaryHyperring.mulN_comm σ (fun i ↦ (s i).1)]
  mulN_haddN i a x := by
    classical
    choose b t hbt using fun j ↦ exists_rep (a j)
    rcases exists_common_denom x with ⟨d, c, hc⟩
    let D : S :=
      ⟨HyperMulN.mulN (fun j ↦ (Function.update t i d j).1),
        S.mulN_mem fun j ↦ (Function.update t i d j).2⟩
    have hupd : ∀ w : H,
        HyperMulN.mulN (Function.update a i (mk S w d)) =
          mk S (HyperMulN.mulN (Function.update b i w)) D := fun w ↦ by
      have harg : Function.update a i (mk S w d) =
          fun j ↦ mk S (Function.update b i w j) (Function.update t i d j) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, hbt j]
      rw [harg, mulN_mk]
    have hx : x = fun k ↦ mk S (c k) d := funext hc
    have hrhs : (fun k ↦ HyperMulN.mulN (Function.update a i (x k))) =
        fun k ↦ mk S (HyperMulN.mulN (Function.update b i (c k))) D := by
      ext k; rw [hc k, hupd (c k)]
    rw [hrhs, hx, haddN_mk_same_denom d c, haddN_mk_same_denom D,
      ← CommKrasnerNaryHyperring.mulN_haddN i b c, Set.image_image, Set.image_image]
    congr 1
    exact funext hupd
  mulN_zero i a ha := by
    classical
    choose b t hbt using fun j ↦ exists_rep (a j)
    have harg : a = fun j ↦ mk S (Function.update b i 0 j)
        (Function.update t i ⟨1, S.one_mem⟩ j) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, ha, zero_eq_mk]
      · simp [hji, hbt j]
    rw [harg, mulN_mk, CommKrasnerNaryHyperring.mulN_zero i _ (Function.update_self i 0 b),
      mk_zero]
  mulN_one q := by
    rcases exists_rep q with ⟨a, s, rfl⟩
    have hrep : repPrefix (k := n) 1 (mk S a s) (1 : NaryLocalization S) =
        fun i ↦ mk S (repPrefix (k := n) 1 a 1 i) (repPrefix (k := n) 1 s ⟨1, S.one_mem⟩ i) := by
      ext i; simp only [repPrefix_apply]; split_ifs <;> rfl
    rw [hrep, mulN_mk, CommKrasnerNaryHyperring.mulN_one a]
    have hden : (fun i : Fin n ↦ (repPrefix (k := n) 1 s ⟨1, S.one_mem⟩ i).1) =
        repPrefix (k := n) 1 s.1 1 := by
      ext i; simp only [repPrefix_apply]; split_ifs <;> rfl
    refine mk_eq_of_mul₂_eq ?_
    dsimp only
    rw [hden, CommKrasnerNaryHyperring.mulN_one s.1]

/-- Evaluation of induced binary multiplication `mul₂` on fractions. -/
@[simp]
theorem mul₂_mk (a b : H) (s t : S) :
    mul₂ (mk S a s) (mk S b t) =
      mk S (mul₂ a b) ⟨mul₂ s.1 t.1, S.mul₂_mem s.2 t.2⟩ := by
  have hp : pairTuple (k := n) (mk S a s) (mk S b t) (1 : NaryLocalization S) =
      fun i ↦ mk S (pairTuple (k := n) a b 1 i)
        (pairTuple (k := n) s t ⟨1, S.one_mem⟩ i) := by
    ext i; simp only [pairTuple_apply]; split_ifs <;> rfl
  rw [mul₂_def, hp, mulN_mk]
  have hden : (fun i : Fin n ↦ (pairTuple (k := n) s t ⟨1, S.one_mem⟩ i).1) =
      pairTuple (k := n) s.1 t.1 1 := by
    ext i; simp only [pairTuple_apply]; split_ifs <;> rfl
  refine mk_eq_of_mul₂_eq ?_
  dsimp only
  rw [hden]
  rfl

/-- Evaluation of binary powers `mul₂Pow` on fractions. -/
@[simp]
theorem mul₂Pow_mk (a : H) (s : S) :
    ∀ k : ℕ, mul₂Pow (mk S a s) k =
      mk S (mul₂Pow a k) ⟨mul₂Pow s.1 k, S.mul₂Pow_mem s.2 k⟩
  | 0 => rfl
  | k + 1 => by
    rw [mul₂Pow_succ, mul₂Pow_mk a s k, mul₂_mk]
    rfl

/-- Evaluation of `pairSum` on two fractions with a common denominator. -/
theorem pairSum_mk_same_denom (a b : H) (d : S) :
    pairSum (mk S a d) (mk S b d) = (fun w ↦ mk S w d) '' pairSum a b := by
  have hp : pairTuple (k := m) (mk S a d) (mk S b d) (0 : NaryLocalization S) =
      fun i ↦ mk S (pairTuple (k := m) a b 0 i) d := by
    ext i; simp only [pairTuple_apply]; split_ifs <;> simp
  rw [pairSum_def, hp, haddN_mk_same_denom, ← pairSum_def]

/-- Any fraction whose numerator lies in `S` is multiplicatively invertible in
`NaryLocalization S`. -/
theorem isInvertible_mk_of_mem {a : H} (ha : a ∈ S) (s : S) :
    NaryHyperideal.IsInvertible (m := m) (n := n) (mk S a s) :=
  ⟨mk S s.1 ⟨a, ha⟩, by
    rw [mul₂_mk]
    exact mk_eq_of_mul₂_eq (by simp [mul₂_comm])⟩

end Algebra

/-! ### Section 3: Extended Hyperideals, Contraction, and Localized Multiplicative Subsets -/

section Ideals
variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]
variable {S : NaryMulSubset m n H} [S.IsUnital]

/-- Extended hyperideal $S^{-1}I$ of a hyperideal `I` in `NaryLocalization S`. -/
def extIdeal (S : NaryMulSubset m n H) [S.IsUnital] (I : NaryHyperideal m n H) :
    NaryHyperideal m n (NaryLocalization S) where
  carrier := {q : NaryLocalization S | ∃ a ∈ I, ∃ s : S, q = mk S a s}
  zero_mem' := ⟨0, I.zero_mem, ⟨1, S.one_mem⟩, rfl⟩
  haddN_subset' {x} hx z hz := by
    classical
    choose a ha s hs using hx
    let sVal : Fin m → H := fun i ↦ (s i).1
    let dVal : H := listProd₂ (List.ofFn sVal)
    have hd : dVal ∈ S := S.listProd₂_mem fun y hy ↦ by
      rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩; exact (s i).2
    let d : S := ⟨dVal, hd⟩
    let hat : Fin m → H := fun i ↦ listProd₂ (List.ofFn (Function.update sVal i 1))
    have hhat : ∀ i : Fin m, hat i ∈ S := fun i ↦ S.listProd₂_mem fun y hy ↦ by
      rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using S.one_mem
      · rw [Function.update_of_ne hji]; exact (s j).2
    have hx' : x = fun i ↦ mk S (mul₂ (a i) (hat i)) d := by
      ext i
      rw [hs i]
      have hprod : (⟨mul₂ (s i).1 (hat i), S.mul₂_mem (s i).2 (hhat i)⟩ : S) = d :=
        Subtype.ext (mul₂_listProd₂_update_one sVal i)
      rw [← hprod, mk_mul₂_cancel_right (a i) (s i) ⟨hat i, hhat i⟩]
    rw [hx', haddN_mk_same_denom] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact ⟨w, I.haddN_subset (fun i ↦ I.mul₂_mem_right (hat i) (ha i)) hw, d, rfl⟩
  neg_mem' {q} := fun ⟨a, ha, s, hq⟩ ↦ ⟨-a, I.neg_mem ha, s, by rw [hq, neg_mk]⟩
  mulN_mem' i {x} := fun ⟨a, ha, s, hxi⟩ ↦ by
    classical
    choose b t hbt using fun j : Fin n ↦ exists_rep (x j)
    let a' : Fin n → H := Function.update b i a
    let s' : Fin n → S := Function.update t i s
    have hx' : x = fun j ↦ mk S (a' j) (s' j) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [a', s', hxi]
      · simp [a', s', hji, hbt j]
    rw [hx', mulN_mk]
    exact ⟨HyperMulN.mulN a', I.mulN_mem i (by simp [a', ha]),
      ⟨HyperMulN.mulN (fun j ↦ (s' j).1), S.mulN_mem (fun j ↦ (s' j).2)⟩, rfl⟩

theorem mem_extIdeal_iff {I : NaryHyperideal m n H} {q : NaryLocalization S} :
    q ∈ extIdeal S I ↔ ∃ a ∈ I, ∃ s : S, q = mk S a s := Iff.rfl

/-- Fraction membership criterion for the extended hyperideal `extIdeal S I`. -/
@[grind =]
theorem mk_mem_extIdeal_iff {I : NaryHyperideal m n H} {a : H} {s : S} :
    mk S a s ∈ extIdeal S I ↔ ∃ u ∈ S, mul₂ u a ∈ I := by
  constructor
  · rintro ⟨b, hb, t, hEq⟩
    rcases mk_eq_mk_iff.mp hEq with ⟨v, hvS, hv⟩
    refine ⟨mul₂ v t.1, S.mul₂_mem hvS t.2, ?_⟩
    have hmul : mul₂ (mul₂ v t.1) a = mul₂ (mul₂ v s.1) b := by
      calc
        mul₂ (mul₂ v t.1) a
          = mul₂ v (mul₂ a t.1) := by rw [mul₂_assoc, mul₂_comm t.1 a]
        _ = mul₂ v (mul₂ b s.1) := hv
        _ = mul₂ (mul₂ v s.1) b := by rw [mul₂_comm b s.1, ← mul₂_assoc]
    rw [hmul]
    exact I.mul₂_mem_left _ hb
  · rintro ⟨u, huS, hua⟩
    exact ⟨mul₂ u a, hua, ⟨mul₂ u s.1, S.mul₂_mem huS s.2⟩,
      (mk_mul₂_cancel ⟨u, huS⟩ a s).symm⟩

/-- Monotonicity of `extIdeal S`. -/
theorem extIdeal_mono {I J : NaryHyperideal m n H} (h : I ≤ J) :
    extIdeal S I ≤ extIdeal S J := fun _ ⟨a, ha, s, hq⟩ ↦ ⟨a, h ha, s, hq⟩

/-- Extension of the zero hyperideal `⊥` is `⊥`. -/
@[simp]
theorem extIdeal_bot (S : NaryMulSubset m n H) [S.IsUnital] :
    extIdeal S (⊥ : NaryHyperideal m n H) = ⊥ :=
  SetLike.ext fun q ↦ ind (fun a s ↦ by
    simp only [mk_mem_extIdeal_iff, NaryHyperideal.mem_bot, mk_eq_zero_iff]) q

/-- Extension of the unit hyperideal `⊤` is `⊤`. -/
@[simp]
theorem extIdeal_top (S : NaryMulSubset m n H) [S.IsUnital] :
    extIdeal S (⊤ : NaryHyperideal m n H) = ⊤ :=
  NaryHyperideal.eq_top_iff_one_mem.mpr ⟨1, trivial, ⟨1, S.one_mem⟩, rfl⟩

/-- `extIdeal S I = ⊤` if and only if `I` meets `S`. -/
theorem extIdeal_eq_top_iff {I : NaryHyperideal m n H} :
    extIdeal S I = ⊤ ↔ ((I : Set H) ∩ (S : Set H)).Nonempty := by
  rw [NaryHyperideal.eq_top_iff_one_mem, one_eq_mk, mk_mem_extIdeal_iff]
  simp only [mul₂_one, Set.Nonempty, Set.mem_inter_iff, SetLike.mem_coe]
  exact ⟨fun ⟨u, huS, huI⟩ ↦ ⟨u, huI, huS⟩, fun ⟨u, huI, huS⟩ ↦ ⟨u, huS, huI⟩⟩

/-- `extIdeal S I` is proper if and only if `I` is disjoint from `S`. -/
theorem extIdeal_ne_top_iff_disjoint {I : NaryHyperideal m n H} :
    extIdeal S I ≠ ⊤ ↔ Disjoint (I : Set H) (S : Set H) := by
  rw [ne_eq, extIdeal_eq_top_iff, Set.not_nonempty_iff_eq_empty, Set.disjoint_iff_inter_eq_empty]

/-- Extension of hyperideals preserves binary infima. -/
theorem extIdeal_inf (I J : NaryHyperideal m n H) :
    extIdeal S (I ⊓ J) = extIdeal S I ⊓ extIdeal S J :=
  le_antisymm (le_inf (extIdeal_mono inf_le_left) (extIdeal_mono inf_le_right)) fun q hq ↦ by
    rcases exists_rep q with ⟨a, s, rfl⟩
    rcases mk_mem_extIdeal_iff.mp hq.1 with ⟨u, huS, huaI⟩
    rcases mk_mem_extIdeal_iff.mp hq.2 with ⟨v, hvS, hvaJ⟩
    refine mk_mem_extIdeal_iff.mpr ⟨mul₂ u v, S.mul₂_mem huS hvS, ?_, ?_⟩
    · rw [mul₂_comm u v, mul₂_assoc]; exact I.mul₂_mem_left v huaI
    · rw [mul₂_assoc]; exact J.mul₂_mem_left u hvaJ

/-- Contraction $J \cap H = \{x \in H \mid x / 1 \in J\}$ of a hyperideal `J` of
`NaryLocalization S`. -/
def contractIdeal (S : NaryMulSubset m n H) [S.IsUnital]
    (J : NaryHyperideal m n (NaryLocalization S)) : NaryHyperideal m n H where
  carrier := {x : H | mk S x ⟨1, S.one_mem⟩ ∈ J}
  zero_mem' := J.zero_mem
  haddN_subset' {x} hx z hz := by
    have hz' : mk S z ⟨1, S.one_mem⟩ ∈ HyperAddN.haddN (fun i ↦ mk S (x i) ⟨1, S.one_mem⟩) := by
      rw [haddN_mk_same_denom]; exact ⟨z, hz, rfl⟩
    exact J.haddN_subset hx hz'
  neg_mem' {a} ha := by
    change mk S (-a) ⟨1, S.one_mem⟩ ∈ J
    rw [← neg_mk]
    exact J.neg_mem ha
  mulN_mem' i {a} ha := by
    change mk S (HyperMulN.mulN a) ⟨1, S.one_mem⟩ ∈ J
    have h1val : (1 : H) = HyperMulN.mulN (fun _ : Fin n ↦ (1 : H)) := by
      rw [CommKrasnerNaryHyperring.mulN_eq_listProd]
      have hof : List.ofFn (fun _ : Fin n ↦ (1 : H)) = List.replicate n 1 :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      rw [hof, listProd₂_replicate_one]
    have hmk : mk S (HyperMulN.mulN a) ⟨1, S.one_mem⟩ =
        HyperMulN.mulN (fun j ↦ mk S (a j) ⟨1, S.one_mem⟩) := by
      rw [mulN_mk (a := a) (s := fun _ ↦ ⟨1, S.one_mem⟩)]
      refine mk_eq_of_mul₂_eq ?_
      dsimp only
      rw [← h1val]
    rw [hmk]
    exact J.mulN_mem i ha

@[simp, grind =]
theorem mem_contractIdeal_iff {J : NaryHyperideal m n (NaryLocalization S)} {x : H} :
    x ∈ contractIdeal S J ↔ mk S x ⟨1, S.one_mem⟩ ∈ J := Iff.rfl

/-- Elementwise characterization of the contraction `contractIdeal S (extIdeal S I)`
($S^{-1}I \cap H$). -/
theorem mem_contractIdeal_iff_exists {I : NaryHyperideal m n H} {x : H} :
    x ∈ contractIdeal S (extIdeal S I) ↔ ∃ u ∈ S, mul₂ u x ∈ I := by
  rw [mem_contractIdeal_iff, mk_mem_extIdeal_iff]

/-- Monotonicity of `contractIdeal S`. -/
theorem contractIdeal_mono {J₁ J₂ : NaryHyperideal m n (NaryLocalization S)} (h : J₁ ≤ J₂) :
    contractIdeal S J₁ ≤ contractIdeal S J₂ := fun _ hx ↦ h hx

/-- Contraction of `⊤` is `⊤`. -/
@[simp]
theorem contractIdeal_top (S : NaryMulSubset m n H) [S.IsUnital] :
    contractIdeal S (⊤ : NaryHyperideal m n (NaryLocalization S)) = ⊤ :=
  SetLike.ext fun _ ↦ by simp

/-- Contraction preserves binary infima. -/
theorem contractIdeal_inf (J₁ J₂ : NaryHyperideal m n (NaryLocalization S)) :
    contractIdeal S (J₁ ⊓ J₂) = contractIdeal S J₁ ⊓ contractIdeal S J₂ :=
  SetLike.ext fun _ ↦ by simp [mem_contractIdeal_iff]

/-- Every hyperideal `I` is contained in the contraction of its extension `S⁻¹I`. -/
theorem le_contractIdeal_extIdeal (I : NaryHyperideal m n H) :
    I ≤ contractIdeal S (extIdeal S I) := fun x hx ↦
  mem_contractIdeal_iff_exists.mpr ⟨1, S.one_mem, by rwa [one_mul₂]⟩

/-- Every hyperideal of `NaryLocalization S` is the extension of its contraction. -/
@[simp]
theorem extIdeal_contractIdeal (J : NaryHyperideal m n (NaryLocalization S)) :
    extIdeal S (contractIdeal S J) = J := by
  refine le_antisymm ?_ ?_
  · intro q hq
    rcases exists_rep q with ⟨a, s, rfl⟩
    rcases mk_mem_extIdeal_iff.mp hq with ⟨u, huS, hua⟩
    have hmul : mk S a s =
        mul₂ (mk S (mul₂ u a) ⟨1, S.one_mem⟩) (mk S 1 ⟨mul₂ u s.1, S.mul₂_mem huS s.2⟩) := by
      rw [mul₂_mk, mul₂_one]
      have h1 : (⟨mul₂ (1 : H) (mul₂ u s.1),
          S.mul₂_mem S.one_mem (S.mul₂_mem huS s.2)⟩ : S) =
          ⟨mul₂ u s.1, S.mul₂_mem huS s.2⟩ := Subtype.ext (one_mul₂ _)
      rw [h1]
      exact (mk_mul₂_cancel ⟨u, huS⟩ a s).symm
    rw [hmul]
    exact J.mul₂_mem_right _ hua
  · intro q hq
    rcases exists_rep q with ⟨a, s, rfl⟩
    have ha : a ∈ contractIdeal S J := by
      rw [mem_contractIdeal_iff]
      have hmul : mk S a ⟨1, S.one_mem⟩ = mul₂ (mk S a s) (mk S s.1 ⟨1, S.one_mem⟩) := by
        rw [mul₂_mk]
        exact mk_eq_of_mul₂_eq (by simp)
      rw [hmul]
      exact J.mul₂_mem_right _ hq
    exact ⟨a, ha, s, rfl⟩

/-- `extIdeal S` and `contractIdeal S` form a Galois connection. -/
theorem gc_extIdeal_contractIdeal :
    GaloisConnection (extIdeal S) (contractIdeal S) := fun I J ↦
  ⟨fun h ↦ (le_contractIdeal_extIdeal I).trans (contractIdeal_mono h),
    fun h ↦ (extIdeal_mono h).trans (extIdeal_contractIdeal J).le⟩

/-- Contraction of a prime hyperideal is prime. -/
theorem isPrime_contractIdeal {Q : NaryHyperideal m n (NaryLocalization S)} (hQ : Q.IsPrime) :
    (contractIdeal S Q).IsPrime := by
  rw [NaryHyperideal.isPrime_iff_mul₂] at hQ ⊢
  refine ⟨fun htop ↦ hQ.1 (NaryHyperideal.eq_top_iff_one_mem.mpr ?_), fun a b hab ↦ ?_⟩
  · have h1 : (1 : H) ∈ contractIdeal S Q := htop ▸ trivial
    exact h1
  · have hmul : mul₂ (mk S a ⟨1, S.one_mem⟩) (mk S b ⟨1, S.one_mem⟩) ∈ Q := by
      rw [mul₂_mk]
      have h1 : (⟨mul₂ (1 : H) 1, S.mul₂_mem S.one_mem S.one_mem⟩ : S) = ⟨1, S.one_mem⟩ :=
        Subtype.ext (mul₂_one 1)
      rw [h1]
      exact hab
    exact hQ.2 _ _ hmul

/-- Extension of a prime hyperideal disjoint from `S` is prime. -/
theorem isPrime_extIdeal {P : NaryHyperideal m n H} (hP : P.IsPrime)
    (hdisj : Disjoint (P : Set H) (S : Set H)) : (extIdeal S P).IsPrime := by
  rw [NaryHyperideal.isPrime_iff_mul₂]
  refine ⟨extIdeal_ne_top_iff_disjoint.mpr hdisj, fun q₁ q₂ hmul ↦ ?_⟩
  rcases exists_rep q₁ with ⟨a, s, rfl⟩
  rcases exists_rep q₂ with ⟨b, t, rfl⟩
  rw [mul₂_mk, mk_mem_extIdeal_iff] at hmul
  rcases hmul with ⟨u, huS, huab⟩
  have hab : mul₂ a b ∈ P :=
    (hP.mul₂_mem huab).resolve_left fun huP ↦ Set.disjoint_left.mp hdisj huP huS
  exact (hP.mul₂_mem hab).imp
    (fun haP ↦ ⟨a, haP, s, rfl⟩) (fun hbP ↦ ⟨b, hbP, t, rfl⟩)

/-- Localized $n$-ary multiplicative subset $(S')^{-1} S$ in `NaryLocalization S'`. -/
def mapMulSubset (S' : NaryMulSubset m n H) [S'.IsUnital] (S : NaryMulSubset m n H) :
    NaryMulSubset m n (NaryLocalization S') where
  carrier := {q : NaryLocalization S' | ∃ s ∈ S, ∃ t : S', q = mk S' s t}
  nonempty' := let ⟨s, hs⟩ := S.nonempty; ⟨mk S' s ⟨1, S'.one_mem⟩, s, hs, ⟨1, S'.one_mem⟩, rfl⟩
  mulN_mem' {x} hx := by
    classical
    choose s hs t ht using hx
    refine ⟨HyperMulN.mulN s, S.mulN_mem hs,
      ⟨HyperMulN.mulN (fun i ↦ (t i).1), S'.mulN_mem (fun i ↦ (t i).2)⟩, ?_⟩
    rw [show x = fun i ↦ mk S' (s i) (t i) from funext ht, mulN_mk]

/-- Membership characterization for `mapMulSubset S' S`. -/
@[grind =]
theorem mem_mapMulSubset_iff {S' : NaryMulSubset m n H} [S'.IsUnital]
    {S : NaryMulSubset m n H} {q : NaryLocalization S'} :
    q ∈ mapMulSubset S' S ↔ ∃ s ∈ S, ∃ t : S', q = mk S' s t := Iff.rfl

/-- Any fraction with numerator in `S` belongs to `mapMulSubset S' S`. -/
theorem mk_mem_mapMulSubset_of_mem {S' : NaryMulSubset m n H} [S'.IsUnital]
    {S : NaryMulSubset m n H} {s : H} (hs : s ∈ S) (t : S') :
    mk S' s t ∈ mapMulSubset S' S := ⟨s, hs, t, rfl⟩

/-- If `S` is unital, then `mapMulSubset S' S` is unital. -/
instance instIsUnitalMapMulSubset (S' : NaryMulSubset m n H) [S'.IsUnital]
    (S : NaryMulSubset m n H) [S.IsUnital] : (mapMulSubset S' S).IsUnital :=
  ⟨⟨1, S.one_mem, ⟨1, S'.one_mem⟩, rfl⟩⟩

/-- Monotonicity of `mapMulSubset S'`. -/
theorem mapMulSubset_mono {S' : NaryMulSubset m n H} [S'.IsUnital]
    {S₁ S₂ : NaryMulSubset m n H} (h : S₁ ≤ S₂) :
    mapMulSubset S' S₁ ≤ mapMulSubset S' S₂ := fun _ ⟨s, hs, t, hq⟩ ↦ ⟨s, h hs, t, hq⟩

/-- Every element of `S⁻¹S` (`mapMulSubset S S`) is invertible in `NaryLocalization S`. -/
theorem isInvertible_of_mem_mapMulSubset_self {q : NaryLocalization S}
    (hq : q ∈ mapMulSubset S S) : NaryHyperideal.IsInvertible (m := m) (n := n) q := by
  rcases hq with ⟨u, hu, t, rfl⟩
  exact isInvertible_mk_of_mem hu t

/-- If `S ≤ S'` and `I` is disjoint from `S'`, then `S'⁻¹I` is disjoint from `S'⁻¹S`. -/
theorem disjoint_mapMulSubset_extIdeal {S' : NaryMulSubset m n H} [S'.IsUnital]
    {S : NaryMulSubset m n H} (hSS' : S ≤ S') {I : NaryHyperideal m n H}
    (hdisj : Disjoint (I : Set H) (S' : Set H)) :
    Disjoint (extIdeal S' I : Set (NaryLocalization S'))
      (mapMulSubset S' S : Set (NaryLocalization S')) := by
  refine Set.disjoint_left.mpr fun q hqI hqS ↦ ?_
  rcases hqS with ⟨s, hsS, t, rfl⟩
  rcases mk_mem_extIdeal_iff.mp hqI with ⟨u, huS', husI⟩
  exact Set.disjoint_left.mp hdisj husI (S'.mul₂_mem huS' (hSS' hsS))

end Ideals

/-! ### Section 4: Radical and Nilradical Localization Formulas -/

section Radicals
variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]
variable {S : NaryMulSubset m n H} [S.IsUnital]

/-- Localization commutes with taking radicals of hyperideals: `√(S⁻¹I) = S⁻¹(√I)`. -/
theorem radical_extIdeal (S : NaryMulSubset m n H) [S.IsUnital] (I : NaryHyperideal m n H) :
    NaryHyperideal.radical (extIdeal S I) = extIdeal S (NaryHyperideal.radical I) := by
  refine SetLike.ext fun q ↦ ind (fun a s ↦ ?_) q
  rw [NaryHyperideal.mem_radical_iff_mul₂Pow, mk_mem_extIdeal_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [mul₂Pow_mk, mk_mem_extIdeal_iff] at hk
    rcases hk with ⟨u, huS, huak⟩
    refine ⟨u, huS, NaryHyperideal.mem_radical_iff_mul₂Pow.mpr ?_⟩
    cases k with
    | zero =>
      rw [mul₂Pow_zero, mul₂_one] at huak
      exact ⟨1, by rw [mul₂Pow_one]; exact I.mul₂_mem_right a huak⟩
    | succ k =>
      refine ⟨k + 1, ?_⟩
      rw [mul₂_mul₂Pow, mul₂Pow_succ, mul₂_comm u (mul₂Pow u k), mul₂_assoc]
      exact I.mul₂_mem_left (mul₂Pow u k) huak
  · rintro ⟨u, huS, hua⟩
    rcases NaryHyperideal.mem_radical_iff_mul₂Pow.mp hua with ⟨k, hk⟩
    rw [mul₂_mul₂Pow] at hk
    refine ⟨k, ?_⟩
    rw [mul₂Pow_mk, mk_mem_extIdeal_iff]
    exact ⟨mul₂Pow u k, S.mul₂Pow_mem huS k, hk⟩

/-- The nilradical of `NaryLocalization S` equals the extension of the nilradical of `H`. -/
theorem nilradical_eq_extIdeal (S : NaryMulSubset m n H) [S.IsUnital] :
    NaryHyperideal.nilradical m n (NaryLocalization S) =
      extIdeal S (NaryHyperideal.nilradical m n H) := by
  rw [NaryHyperideal.nilradical_def, NaryHyperideal.nilradical_def, ← extIdeal_bot S,
    radical_extIdeal]

/-- Fraction membership criterion for the nilradical of `NaryLocalization S`. -/
@[grind =]
theorem mk_mem_nilradical_iff {a : H} {s : S} :
    mk S a s ∈ NaryHyperideal.nilradical m n (NaryLocalization S) ↔
      ∃ u ∈ S, mul₂ u a ∈ NaryHyperideal.nilradical m n H := by
  rw [nilradical_eq_extIdeal, mk_mem_extIdeal_iff]

/-- Any fraction whose numerator lies in the nilradical of `H` lies in the nilradical of
`NaryLocalization S`. -/
theorem mk_mem_nilradical_of_mem {a : H} (ha : a ∈ NaryHyperideal.nilradical m n H) (s : S) :
    mk S a s ∈ NaryHyperideal.nilradical m n (NaryLocalization S) :=
  mk_mem_nilradical_iff.mpr ⟨1, S.one_mem, by rwa [one_mul₂]⟩

/-- Contrapositive nilradical descent: if `a / s ∉ √0_{S⁻¹H}`, then `a ∉ √0_H`. -/
theorem not_mem_nilradical_of_mk_not_mem {a : H} {s : S}
    (h : mk S a s ∉ NaryHyperideal.nilradical m n (NaryLocalization S)) :
    a ∉ NaryHyperideal.nilradical m n H :=
  fun ha ↦ h (mk_mem_nilradical_of_mem ha s)

end Radicals

/-! ### Section 5: Non-Vacuity Example on a Multivalued Krasner $(3, 2)$-Hyperring -/

section Example

/-- Concrete non-vacuity example: localizing the multivalued $(3, 2)$-hyperring
`NaryKrasner 3 2 NatSignHyper` at the unital $2$-ary multiplicative subset of odd elements yields
a nontrivial, genuinely multivalued commutative Krasner $(3, 2)$-hyperring in which `3` becomes
invertible while the extended even hyperideal remains proper and nonzero. -/
theorem exists_multivalued_nontrivial_localization :
    ∃ (H : Type) (_ : Zero H) (_ : Neg H) (_ : One H) (hH : CommKrasnerNaryHyperring 3 2 H)
      (S : @NaryMulSubset 3 2 H _ _ _ hH) (_ : S.IsUnital)
      (I : @NaryHyperideal 3 2 H _ _ _ hH),
      Nontrivial (NaryLocalization S) ∧
        (∃ x : Fin 3 → NaryLocalization S,
          (@HyperAddN.haddN 3 (NaryLocalization S)
            (instCanonicalNaryHypergroup (S := S)).toHyperAddN x).Nontrivial) ∧
        extIdeal S I ≠ ⊥ ∧ extIdeal S I ≠ ⊤ ∧
        ∃ a : H, ¬ @NaryHyperideal.IsInvertible 3 2 H _ _ _ hH a ∧
          @NaryHyperideal.IsInvertible 3 2 (NaryLocalization S) _ _ _
            (instCommKrasnerNaryHyperring (S := S)) (mk S a ⟨1, S.one_mem⟩) := by
  have : Fact (2 ≤ 3) := ⟨by decide⟩
  have : Fact (2 ≤ 2) := ⟨by decide⟩
  let H := NaryKrasner 3 2 NatSignHyper
  let S : NaryMulSubset 3 2 H :=
    { carrier := {x : H | ¬ (2 ∣ x.val.val)}
      nonempty' := ⟨1, by decide⟩
      mulN_mem' := fun {t} ht h2 ↦ by
        have hmul : (HyperMulN.mulN t).val.val = (t 0).val.val * (t 1).val.val := by
          have hv := NaryKrasner.val_mulN t
          have hof : (List.ofFn fun i : Fin 2 ↦ (t i).val) = [(t 0).val, (t 1).val] := rfl
          rw [hof, List.prod_cons, List.prod_singleton] at hv
          exact congrArg NatSignHyper.val hv
        rw [hmul] at h2
        have hmod0 : (t 0).val.val % 2 = 1 := by
          have hnot : ¬ (2 ∣ (t 0).val.val) := ht 0
          omega
        have hmod1 : (t 1).val.val % 2 = 1 := by
          have hnot : ¬ (2 ∣ (t 1).val.val) := ht 1
          omega
        have hprodMod : ((t 0).val.val * (t 1).val.val) % 2 = 1 := by
          rw [Nat.mul_mod, hmod0, hmod1]
        omega }
  have hS1 : S.IsUnital := ⟨by change ¬ (2 ∣ (1 : ℕ)); decide⟩
  let evenIdeal : Hyperideal NatSignHyper :=
    ⟨⟨{x : NatSignHyper | 2 ∣ x.val}, dvd_zero 2, by
        rintro ⟨a⟩ ⟨b⟩ (ha : 2 ∣ a) (hb : 2 ∣ b) ⟨z⟩ hz
        rw [NatSignHyper.hadd_mk, Set.mem_insert_iff, Set.mem_singleton_iff,
          NatSignHyper.mk.injEq, NatSignHyper.mk.injEq] at hz
        exact hz.elim (fun h ↦ h ▸ Nat.dvd_add ha hb)
          (fun h ↦ h ▸ by change 2 ∣ Nat.dist a b; rw [Nat.dist]; omega), fun ha ↦ ha⟩,
      fun r _ ha ↦ dvd_mul_of_dvd_right ha r.val, fun r ha ↦ dvd_mul_of_dvd_left ha r.val⟩
  let I : NaryHyperideal 3 2 H := NaryKrasner.hyperidealOrderIso evenIdeal
  have hmul_val : ∀ u a : H, (mul₂ u a).val.val = u.val.val * a.val.val := fun u a ↦ by
    rw [NaryKrasner.mul₂_eq]; rfl
  have h2ne0 : mk S (⟨⟨2⟩⟩ : H) ⟨1, S.one_mem⟩ ≠ 0 := by
    intro h0
    rcases mk_eq_zero_iff.mp h0 with ⟨u, huS, hu2⟩
    have hmul0 : u.val.val * 2 = 0 := by
      have := congrArg (fun z : H ↦ z.val.val) hu2
      rwa [hmul_val] at this
    have hu0 : u.val.val = 0 := by omega
    exact huS (hu0 ▸ dvd_zero 2)
  have h1ne0 : (1 : NaryLocalization S) ≠ 0 := by
    intro h0
    rcases mk_eq_zero_iff.mp h0 with ⟨u, huS, hu1⟩
    have hmul0 : u.val.val * 1 = 0 := by
      have := congrArg (fun z : H ↦ z.val.val) hu1
      rwa [hmul_val] at this
    have hu0 : u.val.val = 0 := by omega
    exact huS (hu0 ▸ dvd_zero 2)
  have hvec : (![1, 1, 0] : Fin 3 → NaryLocalization S) =
      fun i ↦ mk S ((![1, 1, 0] : Fin 3 → H) i) ⟨1, S.one_mem⟩ := by
    ext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance,
    S, hS1, I, ⟨⟨1, 0, h1ne0⟩⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨![1, 1, 0], mk S (⟨⟨2⟩⟩ : H) ⟨1, S.one_mem⟩, ?_, 0, ?_, h2ne0⟩
    · rw [hvec, haddN_mk_same_denom]
      refine ⟨⟨⟨2⟩⟩, ?_, rfl⟩
      rw [NaryKrasner.mem_haddN_iff, show (List.ofFn fun i : Fin 3 ↦
            ((![1, 1, 0] : Fin 3 → H) i).val) = [1, 1, 0] from rfl,
        Polygroup.haddList_cons, Polygroup.haddList_cons, haddList_singleton,
        haddLeft_singleton, Polygroup.hadd_zero, mem_haddLeft_iff]
      exact ⟨1, rfl, NatSignHyper.hadd_mk 1 1 ▸ by simp⟩
    · rw [hvec, haddN_mk_same_denom]
      refine ⟨0, ?_, rfl⟩
      rw [NaryKrasner.mem_haddN_iff, show (List.ofFn fun i : Fin 3 ↦
            ((![1, 1, 0] : Fin 3 → H) i).val) = [1, 1, 0] from rfl,
        Polygroup.haddList_cons, Polygroup.haddList_cons, haddList_singleton,
        haddLeft_singleton, Polygroup.hadd_zero, mem_haddLeft_iff]
      exact ⟨1, rfl, NatSignHyper.hadd_mk 1 1 ▸ by simp⟩
  · intro hbot
    have hmem : mk S (⟨⟨2⟩⟩ : H) ⟨1, S.one_mem⟩ ∈ extIdeal S I :=
      ⟨⟨⟨2⟩⟩, dvd_refl 2, ⟨1, S.one_mem⟩, rfl⟩
    rw [hbot, NaryHyperideal.mem_bot] at hmem
    exact h2ne0 hmem
  · refine extIdeal_ne_top_iff_disjoint.mpr (Set.disjoint_left.mpr fun x hxI hxS ↦ hxS hxI)
  · refine ⟨⟨⟨3⟩⟩, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      have h3b : 3 * b.val.val = 1 := by
        have := congrArg (fun z : H ↦ z.val.val) hb
        rwa [hmul_val] at this
      omega
    · exact isInvertible_mk_of_mem (a := (⟨⟨3⟩⟩ : H)) (by change ¬ (2 ∣ 3); decide) ⟨1, S.one_mem⟩

end Example

end NaryLocalization

end PaperLib.KrasnerNaryHyperring

end
