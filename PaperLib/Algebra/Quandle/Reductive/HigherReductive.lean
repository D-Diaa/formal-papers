module

public import PaperLib.Algebra.Quandle.Reductive.Basic
public import PaperLib.Algebra.Quandle.UniversalQuotient
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries

import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Higher $m$-Reductive Quandles, Lower Central Series, and Order-$2$ Quandles

Building on `PaperLib.Algebra.Quandle.Reductive.Basic` and
`PaperLib.Algebra.Quandle.UniversalQuotient`, this module develops the general hierarchy of
$m$-reductive racks and quandles (`PaperLib.Rack.IsReductive m R`), their nilpotency-class
characterization in terms of the lower central series of the inner automorphism group
`Rack.innerAutSubgroup Q`, power-rack stability for arbitrary `m : ℕ` and `k : ℤ`, the exact
Alexander and dihedral criteria `(1 - t)^m • M = 0` and `n ∣ 2^m`, order-$2$ racks and quandles
(`PaperLib.Rack.IsOrderTwo`), the universal order-$2$ quotient `PaperLib.Quandle.OrderTwo`, and
concrete witnesses separating the hierarchy under standard Lean axioms.

## Main definitions

- `PaperLib.Shelf.foldAct`: left-nested iterated shelf action `((t ◃ f 0) ◃ ...) ◃ f (m - 1)`.
- `PaperLib.Rack.IsReductive`: $m$-reductive rack and quandle predicate.
- `PaperLib.Rack.IsOrderTwo`: order-dividing-$2$ rack and quandle predicate.
- `PaperLib.Quandle.orderTwoSetoid`, `PaperLib.Quandle.OrderTwo`, `PaperLib.Quandle.toOrderTwo`,
  `PaperLib.Quandle.orderTwoLift`, `PaperLib.Quandle.equivOrderTwoOfIsOrderTwo`,
  `PaperLib.Quandle.OrderTwo.map`, `PaperLib.Quandle.OrderTwo.mapEquiv`: the universal order-$2$
  quotient, its universal property, and functoriality.

## Main results

- `PaperLib.Shelf.foldAct_zero`, `PaperLib.Shelf.foldAct_succ`, `PaperLib.Shelf.foldAct_snoc`,
  `PaperLib.Shelf.foldAct_cons`, `PaperLib.ShelfHom.map_foldAct`: recursion and homomorphism
  equivalences for folded shelf actions.
- `PaperLib.Rack.isReductive_zero_iff`, `PaperLib.Rack.isReductive_one_iff`,
  `PaperLib.Rack.isReductive_two_iff`, `PaperLib.Rack.isReductive_three_iff`,
  `PaperLib.Rack.IsReductive.mono`, `PaperLib.Rack.IsReductive.of_surjective`,
  `PaperLib.Rack.isReductive_congr`, `PaperLib.Rack.IsReductive.prod`,
  `PaperLib.Rack.IsReductive.pi`, `PaperLib.Rack.IsReductive.subrack`,
  `PaperLib.Quandle.IsReductive.of_isTwoReductive`: low-degree characterizations, monotonicity,
  and structural closure of $m$-reductivity.
- `PaperLib.Quandle.isReductive_succ_iff_foldAct_eq`,
  `PaperLib.Quandle.isReductive_succ_iff_innerAut_zpow_act_eq`,
  `PaperLib.Quandle.IsReductive.foldAct_innerAutSubgroup_smul`,
  `PaperLib.Quandle.isReductive_succ_iff_lowerCentralSeries_eq_bot`,
  `PaperLib.Rack.IsReductive.power`: quandle absorption, iterated-power invariance, exact
  equivalence between `(m + 1)`-reductivity and
  `(Rack.innerAutSubgroup Q).lowerCentralSeries m = ⊥`, and stability under integer power
  racks/quandles `PaperLib.Quandle.Power Q k`.
- `PaperLib.Quandle.isReductive_alexander_iff`, `PaperLib.Quandle.isReductive_dihedral_iff`:
  exact Alexander criterion `(1 - t)^m • M = 0` and dihedral criterion `n ∣ 2^m`.
- `PaperLib.Rack.isOrderTwo_iff_isInvolutory`,
  `PaperLib.Quandle.IsOrderTwo.isReductive_three_iff_sq_comm`,
  `PaperLib.Quandle.IsOrderTwo.isReductive_three_iff_act_comm`,
  `PaperLib.Quandle.exists_isReductive_three_not_isTwoReductive`,
  `PaperLib.Quandle.exists_orderTwo_isReductive_three_not_isTwoReductive`,
  `PaperLib.Quandle.exists_not_isOrderTwo_isReductive_three_not_isTwoReductive`,
  `PaperLib.Quandle.exists_isReductive_succ_not_isReductive`: $3$-reductivity characterizations
  for order-$2$ quandles and separating hierarchy witnesses.

## References

- P. Jedlička, A. Pilitowska, D. Stanovský, and A. Zamojska-Dzienio, *The structure of medial
  quandles*, J. Algebra **443** (2015), 300–334, `doi:10.1016/j.jalgebra.2015.04.046`.
- P. Jedlička, A. Pilitowska, and A. Zamojska-Dzienio, *Subdirectly irreducible medial quandles*,
  Comm. Algebra **46** (2018), no. 11, 4803–4829, `doi:10.1080/00927872.2018.1459637`.
- D. Joyce, *A classifying invariant of knots, the knot quandle*, J. Pure Appl. Algebra **23**
  (1982), no. 1, 37–65, `doi:10.1016/0022-4049(82)90077-9`.
- P. Dehornoy, *Braids and Self-Distributivity*, Progress in Mathematics **192**, Birkhäuser
  Basel, 2000, `doi:10.1007/978-3-0348-8442-6`.
- P. M. Cohn, *Universal Algebra*, Mathematics and Its Applications **6**, Springer Netherlands,
  1981, `doi:10.1007/978-94-009-8399-1`.

## Tags

rack, quandle, reductive quandle, lower central series, order-2 quandle
-/

public section

open scoped Quandles commutatorElement

namespace PaperLib

/-! ### Left-Nested Folded Shelf Actions and $m$-Reductivity -/

namespace Shelf

open _root_.Shelf

/-- Left-nested shelf action folding a tuple `f : Fin m → S` onto an innermost seed `t : S`:
`foldAct ![ ] t = t` and `foldAct f t = (foldAct (Fin.init f) t) ◃ f (Fin.last m)`. -/
@[expose] def foldAct {S : Type*} [Shelf S] : ∀ {m : ℕ}, (Fin m → S) → S → S
  | 0, _, t => t
  | _ + 1, f, t => (foldAct (Fin.init f) t) ◃ f (Fin.last _)

/-- Base case `m = 0` of `PaperLib.Shelf.foldAct`. -/
@[simp, grind =] theorem foldAct_zero {S : Type*} [Shelf S] (f : Fin 0 → S) (t : S) :
    foldAct f t = t := rfl

/-- Recursive unfolding of `PaperLib.Shelf.foldAct` at `m + 1`. -/
theorem foldAct_succ {S : Type*} [Shelf S] {m : ℕ} (f : Fin (m + 1) → S) (t : S) :
    foldAct f t = (foldAct (Fin.init f) t) ◃ f (Fin.last m) := rfl

/-- Appending an outer actor via `Fin.snoc` acts on the right of `PaperLib.Shelf.foldAct`. -/
@[simp, grind =] theorem foldAct_snoc {S : Type*} [Shelf S] {m : ℕ}
    (f : Fin m → S) (x t : S) :
    foldAct (Fin.snoc f x) t = (foldAct f t) ◃ x := by
  rw [foldAct_succ, Fin.init_snoc, Fin.snoc_last]

/-- Prepending an innermost actor via `Fin.cons` acts directly on `t`. -/
@[simp, grind =] theorem foldAct_cons {S : Type*} [Shelf S] :
    ∀ {m : ℕ} (x : S) (f : Fin m → S) (t : S),
      foldAct (Fin.cons x f) t = foldAct f (t ◃ x)
  | 0, x, f, t => by
    rw [foldAct_succ, foldAct_zero, foldAct_zero]
    rfl
  | m + 1, x, f, t => by
    rw [foldAct_succ]
    have hinit : Fin.init (Fin.cons x f : Fin (m + 2) → S) =
        Fin.cons x (Fin.init f) := by
      ext i
      cases i using Fin.cases <;> rfl
    have hlast : (Fin.cons x f : Fin (m + 2) → S) (Fin.last (m + 1)) = f (Fin.last m) := rfl
    rw [hinit, hlast, foldAct_cons, ← foldAct_succ]

/-- Evaluation of `PaperLib.Shelf.foldAct` on a $1$-tuple `f : Fin 1 → S`. -/
@[simp, grind =] theorem foldAct_one {S : Type*} [Shelf S] (f : Fin 1 → S) (t : S) :
    foldAct f t = t ◃ f 0 := rfl

/-- Evaluation of `PaperLib.Shelf.foldAct` on a $2$-tuple `f : Fin 2 → S`. -/
@[simp, grind =] theorem foldAct_two {S : Type*} [Shelf S] (f : Fin 2 → S) (t : S) :
    foldAct f t = (t ◃ f 0) ◃ f 1 := rfl

/-- Evaluation of `PaperLib.Shelf.foldAct` on a $3$-tuple `f : Fin 3 → S`. -/
@[simp, grind =] theorem foldAct_three {S : Type*} [Shelf S] (f : Fin 3 → S) (t : S) :
    foldAct f t = ((t ◃ f 0) ◃ f 1) ◃ f 2 := rfl

end Shelf

namespace ShelfHom

/-- Every shelf homomorphism intertwines `PaperLib.Shelf.foldAct`. -/
@[simp, grind =] theorem map_foldAct {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (g : S₁ →◃ S₂) :
    ∀ {m : ℕ} (f : Fin m → S₁) (t : S₁),
      g (Shelf.foldAct f t) = Shelf.foldAct (g ∘ f) (g t)
  | 0, _, _ => rfl
  | _ + 1, f, t => by
    rw [Shelf.foldAct_succ, Shelf.foldAct_succ, g.map_act, map_foldAct g]
    rfl

end ShelfHom

namespace Rack

open _root_.Rack

/-- A rack `R` is **$m$-reductive** if `PaperLib.Shelf.foldAct f u = PaperLib.Shelf.foldAct f v`
for all `f : Fin m → R` and `u, v : R`. At `m = 0, 1, 2, 3`, this recovers subsingletons,
left-constant racks (trivial quandles), $2$-reductive racks, and
`((u ◃ z) ◃ y) ◃ x = ((v ◃ z) ◃ y) ◃ x`. -/
@[expose] def IsReductive (m : ℕ) (R : Type*) [Rack R] : Prop :=
  ∀ (f : Fin m → R) (u v : R), Shelf.foldAct f u = Shelf.foldAct f v

/-- Definitional unfolding of `PaperLib.Rack.IsReductive`. -/
theorem isReductive_def (m : ℕ) (R : Type*) [Rack R] :
    IsReductive m R = ∀ (f : Fin m → R) (u v : R), Shelf.foldAct f u = Shelf.foldAct f v := rfl

/-- $0$-reductivity is equivalent to being a subsingleton. -/
theorem isReductive_zero_iff {R : Type*} [Rack R] :
    IsReductive 0 R ↔ Subsingleton R :=
  ⟨fun h ↦ ⟨fun u v ↦ h Fin.elim0 u v⟩, fun _ _ u v ↦ Subsingleton.elim u v⟩

/-- $1$-reductivity is equivalent to `∀ x u v : R, u ◃ x = v ◃ x`. -/
theorem isReductive_one_iff {R : Type*} [Rack R] :
    IsReductive 1 R ↔ ∀ x u v : R, u ◃ x = v ◃ x := by
  refine ⟨fun h x u v ↦ h (fun _ ↦ x) u v, fun h f u v ↦ h (f 0) u v⟩

/-- $2$-reductivity in the sense of `PaperLib.Rack.IsReductive 2 R` agrees with
`PaperLib.Rack.IsTwoReductive R`. -/
theorem isReductive_two_iff {R : Type*} [Rack R] :
    IsReductive 2 R ↔ IsTwoReductive R := by
  refine ⟨fun h x y z u ↦ h ![y, x] z u, fun h f u v ↦ ?_⟩
  simpa only [Shelf.foldAct_two] using h (f 1) (f 0) u v

/-- Explicit equational characterization of `PaperLib.Rack.IsReductive 3 R`. -/
theorem isReductive_three_iff {R : Type*} [Rack R] :
    IsReductive 3 R ↔ ∀ x y z u v : R, ((u ◃ z) ◃ y) ◃ x = ((v ◃ z) ◃ y) ◃ x := by
  refine ⟨fun h x y z u v ↦ h ![z, y, x] u v, fun h f u v ↦ ?_⟩
  simpa only [Shelf.foldAct_three] using h (f 2) (f 1) (f 0) u v

/-- $m$-reductivity is monotone in `m`: if `m ≤ n`, every $m$-reductive rack is $n$-reductive. -/
theorem IsReductive.mono {R : Type*} [Rack R] {m n : ℕ} (hmn : m ≤ n) (h : IsReductive m R) :
    IsReductive n R := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    intro f u v
    rw [Shelf.foldAct_succ, Shelf.foldAct_succ, ih (Fin.init f) u v]

/-- $m$-reductivity descends along surjective shelf homomorphisms between racks. -/
theorem IsReductive.of_surjective {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] {m : ℕ}
    (h : IsReductive m R₁) (g : R₁ →◃ R₂) (hg : Function.Surjective g) : IsReductive m R₂ := by
  intro f u v
  let pre : R₂ → R₁ := fun y ↦ Classical.choose (hg y)
  have hpre (y : R₂) : g (pre y) = y := Classical.choose_spec (hg y)
  obtain ⟨u₀, rfl⟩ := hg u
  obtain ⟨v₀, rfl⟩ := hg v
  have hf : f = g ∘ (pre ∘ f) := funext fun i ↦ (hpre (f i)).symm
  rw [hf, ← ShelfHom.map_foldAct g, ← ShelfHom.map_foldAct g, h (pre ∘ f) u₀ v₀]

/-- $m$-reductivity is invariant under rack equivalence. -/
theorem isReductive_congr {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] {m : ℕ} (e : R₁ ≃◃ R₂) :
    IsReductive m R₁ ↔ IsReductive m R₂ :=
  ⟨fun h ↦ h.of_surjective e.toShelfHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toShelfHom e.symm.surjective⟩

/-- $m$-reductivity is preserved by binary Cartesian products of racks. -/
theorem IsReductive.prod {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] {m : ℕ}
    (h₁ : IsReductive m R₁) (h₂ : IsReductive m R₂) : IsReductive m (R₁ × R₂) := by
  intro f u v
  apply Prod.ext
  · change (_root_.ShelfHom.fst R₁ R₂) (Shelf.foldAct f u) =
      (_root_.ShelfHom.fst R₁ R₂) (Shelf.foldAct f v)
    rw [ShelfHom.map_foldAct (_root_.ShelfHom.fst R₁ R₂),
      ShelfHom.map_foldAct (_root_.ShelfHom.fst R₁ R₂)]
    exact h₁ (⇑(_root_.ShelfHom.fst R₁ R₂) ∘ f) u.1 v.1
  · change (_root_.ShelfHom.snd R₁ R₂) (Shelf.foldAct f u) =
      (_root_.ShelfHom.snd R₁ R₂) (Shelf.foldAct f v)
    rw [ShelfHom.map_foldAct (_root_.ShelfHom.snd R₁ R₂),
      ShelfHom.map_foldAct (_root_.ShelfHom.snd R₁ R₂)]
    exact h₂ (⇑(_root_.ShelfHom.snd R₁ R₂) ∘ f) u.2 v.2

/-- $m$-reductivity is preserved by arbitrary indexed direct products of racks. -/
theorem IsReductive.pi {ι : Type*} {S : ι → Type*} [∀ i, Rack (S i)] {m : ℕ}
    (h : ∀ i, IsReductive m (S i)) : IsReductive m (∀ i, S i) := by
  intro f u v
  ext i
  change (_root_.ShelfHom.piEval S i) (Shelf.foldAct f u) =
    (_root_.ShelfHom.piEval S i) (Shelf.foldAct f v)
  rw [ShelfHom.map_foldAct (_root_.ShelfHom.piEval S i),
    ShelfHom.map_foldAct (_root_.ShelfHom.piEval S i)]
  exact h i (⇑(_root_.ShelfHom.piEval S i) ∘ f) (u i) (v i)

/-- $m$-reductivity passes to arbitrary subracks. -/
theorem IsReductive.subrack {R : Type*} [Rack R] {m : ℕ} (h : IsReductive m R)
    (U : Subrack R) : IsReductive m U := by
  intro f u v
  apply Subtype.ext
  change U.subtype (Shelf.foldAct f u) = U.subtype (Shelf.foldAct f v)
  rw [ShelfHom.map_foldAct U.subtype, ShelfHom.map_foldAct U.subtype]
  exact h (⇑U.subtype ∘ f) u.1 v.1

end Rack

/-! ### Quandle Absorption, Lower Central Series Characterization, and Power Stability -/

namespace Quandle

open _root_.Quandle

section LowerCentralSeries

variable {Q : Type*} [Quandle Q]

/-- Every $1$-reductive quandle is trivial (`Shelf.IsTrivial Q`). -/
theorem isReductive_one_iff_isTrivial :
    Rack.IsReductive 1 Q ↔ Shelf.IsTrivial Q := by
  rw [Rack.isReductive_one_iff]
  refine ⟨fun h x y ↦ ?_, fun h x u v ↦ ?_⟩
  · simpa only [Quandle.fix] using h y x y
  · rw [h u x, h v x]

/-- Every $2$-reductive quandle is $m$-reductive for all `m ≥ 2`. -/
theorem IsReductive.of_isTwoReductive {m : ℕ} (hm : 2 ≤ m) (h : Rack.IsTwoReductive Q) :
    Rack.IsReductive m Q :=
  (Rack.isReductive_two_iff.mpr h).mono hm

private theorem foldAct_tail_self {m : ℕ} (f : Fin (m + 1) → Q) :
    Shelf.foldAct f (f 0) = Shelf.foldAct (Fin.tail f) (f 0) := by
  conv_lhs => rw [← Fin.cons_self_tail f]
  rw [Shelf.foldAct_cons, Fin.cons_zero, Quandle.fix]

/-- In any quandle `Q`, `(m + 1)`-reductivity is equivalent to `Shelf.foldAct f u` equaling the
reduced action `Shelf.foldAct (Fin.tail f) (f 0)`. -/
theorem isReductive_succ_iff_foldAct_eq (m : ℕ) :
    Rack.IsReductive (m + 1) Q ↔
      ∀ (f : Fin (m + 1) → Q) (u : Q),
        Shelf.foldAct f u = Shelf.foldAct (Fin.tail f) (f 0) := by
  refine ⟨fun h f u ↦ ?_, fun h f u v ↦ ?_⟩
  · rw [h f u (f 0), foldAct_tail_self]
  · rw [h f u, h f v]

/-- In any `m`-reductive quandle `Q`, elements in the same `Inn(Q)`-orbit produce the same
folded action `Shelf.foldAct f`. -/
theorem IsReductive.foldAct_innerAutSubgroup_smul {m : ℕ} (h : Rack.IsReductive m Q)
    (f : Fin m → Q) (g : Rack.innerAutSubgroup Q) (u : Q) :
    Shelf.foldAct f (g • u) = Shelf.foldAct f u :=
  h f (g • u) u

/-- Characterization of `(m + 1)`-reductivity via equality of arbitrary integer powers of
elementary inner automorphisms `Rack.innerAut (Shelf.foldAct f u) ^ k`. -/
theorem isReductive_succ_iff_innerAut_zpow_act_eq (m : ℕ) :
    Rack.IsReductive (m + 1) Q ↔
      ∀ (f : Fin m → Q) (u v : Q) (k : ℤ) (x : Q),
        (Rack.innerAut (Shelf.foldAct f u) ^ k) x =
          (Rack.innerAut (Shelf.foldAct f v) ^ k) x := by
  refine ⟨fun h f u v k x ↦ ?_, fun h f u v ↦ ?_⟩
  · have hL : Rack.innerAut (Shelf.foldAct f u) = Rack.innerAut (Shelf.foldAct f v) := by
      ext w
      simpa only [Rack.innerAut_apply, ← Shelf.foldAct_snoc] using h (Fin.snoc f w) u v
    rw [hL]
  · have h1 := h (Fin.init f) u v 1 (f (Fin.last m))
    simpa only [zpow_one, Rack.innerAut_apply, ← Shelf.foldAct_succ] using h1

private theorem innerAut_foldAct_div_mem_lowerCentralSeries :
    ∀ (n : ℕ) (f : Fin n → Q) (u v : Q),
      Rack.innerAut (Shelf.foldAct f u) * (Rack.innerAut (Shelf.foldAct f v))⁻¹ ∈
        (Rack.innerAutSubgroup Q).lowerCentralSeries n
  | 0, _, u, v => by
    rw [Subgroup.lowerCentralSeries_zero, Shelf.foldAct_zero, Shelf.foldAct_zero]
    exact (Rack.innerAutSubgroup Q).mul_mem (Rack.innerAut_mem_innerAutSubgroup u)
      ((Rack.innerAutSubgroup Q).inv_mem (Rack.innerAut_mem_innerAutSubgroup v))
  | n + 1, f, u, v => by
    have ih := innerAut_foldAct_div_mem_lowerCentralSeries n (Fin.init f) u v
    let a := Rack.innerAut (Shelf.foldAct (Fin.init f) u)
    let b := Rack.innerAut (Shelf.foldAct (Fin.init f) v)
    let y := f (Fin.last n)
    let c := a * b⁻¹
    let d := Rack.innerAut (Shelf.foldAct (Fin.init f) v ◃ y)
    have ha : a = c * b := by simp [c]
    have hd : d = b * Rack.innerAut y * b⁻¹ := Rack.innerAut_act _ y
    have hprod : Rack.innerAut (Shelf.foldAct f u) * (Rack.innerAut (Shelf.foldAct f v))⁻¹ =
        ⁅c, d⁆ := by
      rw [Shelf.foldAct_succ, Shelf.foldAct_succ, Rack.innerAut_act, Rack.innerAut_act]
      change (a * Rack.innerAut y * a⁻¹) * (b * Rack.innerAut y * b⁻¹)⁻¹ = ⁅c, d⁆
      rw [ha, hd, commutatorElement_def]
      group
    rw [hprod, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator ih (Rack.innerAut_mem_innerAutSubgroup _)

/-- Recursive left-normed commutator of a non-empty tuple `s : Fin (k + 1) → G` in a group
`G`. -/
private def leftNormedComm {G : Type*} [Group G] : ∀ {k : ℕ}, (Fin (k + 1) → G) → G
  | 0, s => s 0
  | _ + 1, s => ⁅leftNormedComm (Fin.init s), s (Fin.last _)⁆

private theorem leftNormedComm_map {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    ∀ {k : ℕ} (s : Fin (k + 1) → G),
      φ (leftNormedComm s) = leftNormedComm (φ ∘ s)
  | 0, _ => rfl
  | _ + 1, s => by
    rw [leftNormedComm, leftNormedComm, map_commutatorElement, leftNormedComm_map φ]
    rfl

private theorem leftNormedComm_innerAut_eq_div_foldAct :
    ∀ (k : ℕ) (s : Fin (k + 2) → Q),
      ∃ (f : Fin (k + 1) → Q) (u v : Q),
        leftNormedComm (fun i ↦ Rack.innerAut (s i)) =
          Rack.innerAut (Shelf.foldAct f u) * (Rack.innerAut (Shelf.foldAct f v))⁻¹
  | 0, s => by
    refine ⟨![s 1], s 0, s 1, ?_⟩
    rw [leftNormedComm, leftNormedComm]
    have h0 : Fin.init (fun i : Fin 2 ↦ Rack.innerAut (s i)) 0 = Rack.innerAut (s 0) := rfl
    have hlast : Rack.innerAut (s (Fin.last 1)) = Rack.innerAut (s 1) := rfl
    rw [h0, hlast, Shelf.foldAct_one, Shelf.foldAct_one]
    change ⁅Rack.innerAut (s 0), Rack.innerAut (s 1)⁆ =
      Rack.innerAut (s 0 ◃ s 1) * (Rack.innerAut (s 1 ◃ s 1))⁻¹
    rw [Quandle.fix, Rack.innerAut_act, commutatorElement_def]
  | k + 1, s => by
    obtain ⟨f, u, v, hf⟩ :=
      leftNormedComm_innerAut_eq_div_foldAct k (Fin.init s)
    let z := s (Fin.last (k + 2))
    let y := Shelf.foldAct f v ◃⁻¹ z
    refine ⟨Fin.snoc f y, u, v, ?_⟩
    have hinit : Fin.init (fun i : Fin (k + 3) ↦ Rack.innerAut (s i)) =
        fun i : Fin (k + 2) ↦ Rack.innerAut (Fin.init s i) := rfl
    rw [leftNormedComm, hinit, hf]
    have hact_y : Shelf.foldAct f v ◃ y = z := Rack.act_invAct_eq (Shelf.foldAct f v) z
    have hconj : Rack.innerAut (Shelf.foldAct f v) * Rack.innerAut y *
        (Rack.innerAut (Shelf.foldAct f v))⁻¹ = Rack.innerAut z := by
      rw [← Rack.innerAut_act, hact_y]
    have hlhs : ⁅Rack.innerAut (Shelf.foldAct f u) * (Rack.innerAut (Shelf.foldAct f v))⁻¹,
        Rack.innerAut z⁆ =
        Rack.innerAut (Shelf.foldAct (Fin.snoc f y) u) *
          (Rack.innerAut (Shelf.foldAct (Fin.snoc f y) v))⁻¹ := by
      rw [Shelf.foldAct_snoc, Shelf.foldAct_snoc, Rack.innerAut_act, Rack.innerAut_act,
        ← hconj, commutatorElement_def]
      group
    change ⁅Rack.innerAut (Shelf.foldAct f u) * (Rack.innerAut (Shelf.foldAct f v))⁻¹,
      Rack.innerAut z⁆ = _
    exact hlhs

private theorem lowerCentralSeries_eq_bot_of_leftNormedComm_eq_one :
    ∀ (k : ℕ) {G : Type*} [Group G] (S : Set G),
      Subgroup.closure S = ⊤ →
      (∀ s : Fin (k + 1) → G, (∀ i, s i ∈ S) → leftNormedComm s = 1) →
      (⊤ : Subgroup G).lowerCentralSeries k = ⊥
  | 0, _, _, S, hgen, hcomm => by
    rw [Subgroup.lowerCentralSeries_zero, eq_bot_iff, ← hgen, Subgroup.closure_le]
    intro x hx
    exact hcomm (fun _ ↦ x) (fun _ ↦ hx)
  | k + 1, G, _, S, hgen, hcomm => by
    have hZ : ∀ s : Fin (k + 1) → G, (∀ i, s i ∈ S) →
        leftNormedComm s ∈ Subgroup.center G := by
      intro s hs
      have hcomm_set : ∀ y ∈ S, y ∈ Subgroup.centralizer {leftNormedComm s} := by
        intro y hy
        rw [Subgroup.mem_centralizer_iff]
        intro g hg
        rw [Set.mem_singleton_iff.mp hg]
        have hsnoc : leftNormedComm (Fin.snoc s y) = ⁅leftNormedComm s, y⁆ := by
          rw [leftNormedComm, Fin.init_snoc, Fin.snoc_last]
        have h1 : ⁅leftNormedComm s, y⁆ = 1 := by
          rw [← hsnoc]
          exact hcomm (Fin.snoc s y) (Fin.lastCases (by simpa) (by simpa using hs))
        rw [commutatorElement_def, mul_inv_eq_one] at h1
        calc leftNormedComm s * y
            = (leftNormedComm s * y * (leftNormedComm s)⁻¹) * leftNormedComm s := by group
          _ = y * leftNormedComm s := by rw [h1]
      have hle : (⊤ : Subgroup G) ≤ Subgroup.centralizer {leftNormedComm s} := by
        rw [← hgen, Subgroup.closure_le]
        exact hcomm_set
      rw [Subgroup.mem_center_iff]
      intro y
      have hy : y ∈ Subgroup.centralizer {leftNormedComm s} := hle (Subgroup.mem_top y)
      rw [Subgroup.mem_centralizer_iff] at hy
      exact (hy (leftNormedComm s) rfl).symm
    let Z := Subgroup.center G
    let π : G →* G ⧸ Z := QuotientGroup.mk' Z
    have hgen' : Subgroup.closure (π '' S) = ⊤ := by
      rw [← MonoidHom.map_closure, hgen,
        Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective Z)]
    have hcomm' : ∀ s' : Fin (k + 1) → G ⧸ Z, (∀ i, s' i ∈ π '' S) →
        leftNormedComm s' = 1 := by
      intro s' hs'
      let pre : Fin (k + 1) → G := fun i ↦ Classical.choose (hs' i)
      have hpre (i : Fin (k + 1)) : pre i ∈ S ∧ π (pre i) = s' i :=
        Classical.choose_spec (hs' i)
      have hs'_eq : s' = π ∘ pre := funext fun i ↦ (hpre i).2.symm
      rw [hs'_eq, ← leftNormedComm_map π pre, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hZ pre fun i ↦ (hpre i).1
    have hIH := lowerCentralSeries_eq_bot_of_leftNormedComm_eq_one k (π '' S) hgen' hcomm'
    have hmap : ((⊤ : Subgroup G).lowerCentralSeries k).map π = ⊥ := by
      rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective π
        (QuotientGroup.mk'_surjective Z), hIH]
    have hleZ : (⊤ : Subgroup G).lowerCentralSeries k ≤ Z := by
      intro g hg
      have hpg : π g ∈ ((⊤ : Subgroup G).lowerCentralSeries k).map π := ⟨g, hg, rfl⟩
      rw [hmap, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hpg
      exact hpg
    exact Subgroup.lowerCentralSeries_succ_eq_bot (H := ⊤) hleZ

/-- Exact nilpotency characterization of `(m + 1)`-reductivity for any quandle `Q`:
`Q` is `(m + 1)`-reductive iff the `m`-th lower central series term of `Rack.innerAutSubgroup Q`
is `⊥` (i.e., `Rack.innerAutSubgroup Q` is nilpotent of class at most `m`). -/
theorem isReductive_succ_iff_lowerCentralSeries_eq_bot (m : ℕ) :
    Rack.IsReductive (m + 1) Q ↔ (Rack.innerAutSubgroup Q).lowerCentralSeries m = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h f u v ↦ ?_⟩
  · let G := Rack.innerAutSubgroup Q
    let S : Set G :=
      Set.range (fun x : Q ↦ ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩)
    have hgen : Subgroup.closure S = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨g, hg⟩ _
      have hg' : g ∈ Subgroup.map G.subtype (Subgroup.closure S) := by
        rw [MonoidHom.map_closure]
        have hS : G.subtype '' S = Set.range (Rack.innerAut : Q → Q ≃◃ Q) := by
          ext α
          simp [S]
        rw [hS, ← Rack.innerAutSubgroup_def]
        exact hg
      obtain ⟨y, hy, hy_eq⟩ := hg'
      have hy' : y = ⟨g, hg⟩ := Subtype.ext hy_eq
      rwa [← hy']
    have hcomm : ∀ s : Fin (m + 1) → G, (∀ i, s i ∈ S) → leftNormedComm s = 1 := by
      intro s hs
      let x : Fin (m + 1) → Q := fun i ↦ Classical.choose (hs i)
      have hx (i : Fin (m + 1)) :
          (⟨Rack.innerAut (x i), Rack.innerAut_mem_innerAutSubgroup (x i)⟩ : G) = s i :=
        Classical.choose_spec (hs i)
      cases m with
      | zero =>
        apply Subtype.ext
        rw [leftNormedComm, ← hx 0]
        ext y
        have h1 := Rack.isReductive_one_iff.mp h y (x 0) y
        change Rack.innerAut (x 0) y = (1 : Q ≃◃ Q) y
        simpa only [Rack.innerAut_apply, Quandle.fix, ShelfEquiv.one_apply] using h1
      | succ k =>
        obtain ⟨f, u, v, hf⟩ := leftNormedComm_innerAut_eq_div_foldAct k x
        apply Subtype.ext
        have hs_eq : G.subtype ∘ s = fun i ↦ Rack.innerAut (x i) :=
          funext fun i ↦ congrArg Subtype.val (hx i).symm
        have hmap : G.subtype (leftNormedComm s) =
            leftNormedComm (fun i ↦ Rack.innerAut (x i)) := by
          rw [leftNormedComm_map, hs_eq]
        change G.subtype (leftNormedComm s) = 1
        rw [hmap, hf, mul_inv_eq_one]
        ext w
        simpa only [Rack.innerAut_apply, ← Shelf.foldAct_snoc] using h (Fin.snoc f w) u v
    have htop := lowerCentralSeries_eq_bot_of_leftNormedComm_eq_one m S hgen hcomm
    have hsub := Subgroup.top_subtype_lowerCentralSeries (Rack.innerAutSubgroup Q) m
    rw [htop, Subgroup.map_bot] at hsub
    exact hsub.symm
  · rw [Shelf.foldAct_succ, Shelf.foldAct_succ]
    have hmem := innerAut_foldAct_div_mem_lowerCentralSeries m (Fin.init f) u v
    rw [h, Subgroup.mem_bot, mul_inv_eq_one] at hmem
    exact DFunLike.congr_fun hmem (f (Fin.last m))

end LowerCentralSeries

end Quandle

namespace Rack

open _root_.Rack

/-- Stability of $m$-reductivity under arbitrary integer power racks/quandles
`PaperLib.Quandle.Power Q k`: for every `m : ℕ` and `k : ℤ`, if a quandle `Q` is $m$-reductive,
then `PaperLib.Quandle.Power Q k` is also $m$-reductive. -/
theorem IsReductive.power {Q : Type*} [Quandle Q] {m : ℕ} (h : IsReductive m Q) (k : ℤ) :
    IsReductive m (Quandle.Power Q k) := by
  cases m with
  | zero =>
    have _ : Subsingleton Q := isReductive_zero_iff.mp h
    exact isReductive_zero_iff.mpr ((Quandle.Power.equiv Q k).injective.subsingleton)
  | succ n =>
    rw [Quandle.isReductive_succ_iff_lowerCentralSeries_eq_bot] at h ⊢
    let ι₁ : (Q ≃◃ Q) →* Equiv.Perm Q := ShelfEquiv.toPermHom Q
    let φ : (Quandle.Power Q k ≃◃ Quandle.Power Q k) →* Equiv.Perm Q :=
      (Quandle.Power.equiv Q k).permCongrHom.toMonoidHom.comp
        (ShelfEquiv.toPermHom (Quandle.Power Q k))
    have hφ_inj : Function.Injective φ :=
      (Quandle.Power.equiv Q k).permCongrHom.injective.comp
        (ShelfEquiv.toPermHom_injective (Quandle.Power Q k))
    have hle : (innerAutSubgroup (Quandle.Power Q k)).map φ ≤ (innerAutSubgroup Q).map ι₁ :=
      innerAutSubgroup_power_le Q k
    have hlcs_le :
        ((innerAutSubgroup (Quandle.Power Q k)).lowerCentralSeries n).map φ ≤
          ((innerAutSubgroup Q).lowerCentralSeries n).map ι₁ := by
      rw [Subgroup.map_lowerCentralSeries, Subgroup.map_lowerCentralSeries]
      exact Subgroup.lowerCentralSeries_mono n hle
    rw [h, Subgroup.map_bot, le_bot_iff] at hlcs_le
    rw [eq_bot_iff]
    intro g hg
    have hg' : φ g ∈ ((innerAutSubgroup (Quandle.Power Q k)).lowerCentralSeries n).map φ :=
      ⟨g, hg, rfl⟩
    rw [hlcs_le, Subgroup.mem_bot] at hg'
    exact hφ_inj (hg'.trans (map_one φ).symm)

end Rack

/-! ### Alexander and Dihedral Criteria for Arbitrary $m$-Reductivity -/

namespace Quandle

open _root_.Quandle

private theorem alexander_foldAct_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (t : Rˣ) :
    ∀ {m : ℕ} (f : Fin m → Alexander R M t) (u v : Alexander R M t),
      (Shelf.foldAct f u).val - (Shelf.foldAct f v).val = (1 - (t : R)) ^ m • (u.val - v.val)
  | 0, _, u, v => by simp
  | m + 1, f, u, v => by
    rw [Shelf.foldAct_succ, Shelf.foldAct_succ, Alexander.act_eq, Alexander.act_eq,
      Alexander.val_ofVal, Alexander.val_ofVal]
    have ih := alexander_foldAct_sub t (Fin.init f) u v
    have hsub :
        ((t : R) • (f (Fin.last m)).val +
          (1 - (t : R)) • (Shelf.foldAct (Fin.init f) u).val) -
          ((t : R) • (f (Fin.last m)).val +
            (1 - (t : R)) • (Shelf.foldAct (Fin.init f) v).val) =
        (1 - (t : R)) • ((Shelf.foldAct (Fin.init f) u).val -
          (Shelf.foldAct (Fin.init f) v).val) := by
      rw [smul_sub]
      abel
    rw [hsub, ih, ← mul_smul, ← pow_succ']

/-- For any associative unital ring `R`, unit `t : Rˣ`, left `R`-module `M`, and `m : ℕ`,
`Quandle.Alexander R M t` is $m$-reductive iff `(1 - (t : R)) ^ m • x = 0` for all `x : M`. -/
theorem isReductive_alexander_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (t : Rˣ) (m : ℕ) :
    Rack.IsReductive m (Alexander R M t) ↔ ∀ x : M, (1 - (t : R)) ^ m • x = 0 := by
  refine ⟨fun h x ↦ ?_, fun h f u v ↦ ?_⟩
  · have h0 := h (fun _ ↦ Alexander.ofVal 0) (Alexander.ofVal x) (Alexander.ofVal 0)
    have hdiff := congrArg Alexander.val h0
    have hsub := sub_eq_zero.mpr hdiff
    rw [alexander_foldAct_sub] at hsub
    simpa only [Alexander.val_ofVal, sub_zero] using hsub
  · ext
    apply sub_eq_zero.mp
    rw [alexander_foldAct_sub]
    exact h (u.val - v.val)

/-- For `m n : ℕ`, the dihedral quandle `Quandle.Dihedral n` is $m$-reductive iff `n ∣ 2 ^ m`. -/
theorem isReductive_dihedral_iff (m n : ℕ) :
    Rack.IsReductive m (Dihedral n) ↔ n ∣ 2 ^ m := by
  rw [← Rack.isReductive_congr (alexanderZModNegOneEquivDihedral n),
    isReductive_alexander_iff]
  refine ⟨fun h ↦ ?_, fun hdvd x ↦ ?_⟩
  · have h1 := h (1 : ZMod n)
    have hpow : ((2 ^ m : ℕ) : ZMod n) = 0 := by
      simpa only [Units.val_neg, Units.val_one, sub_neg_eq_add, one_add_one_eq_two,
        Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul, mul_one] using h1
    exact (ZMod.natCast_eq_zero_iff (2 ^ m) n).mp hpow
  · have hpow : ((2 ^ m : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ m) n).mpr hdvd
    have hpow' : (2 : ZMod n) ^ m = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpow
    simp only [Units.val_neg, Units.val_one, sub_neg_eq_add, one_add_one_eq_two,
      smul_eq_mul, hpow', zero_mul]

end Quandle

/-! ### Order-$2$ Racks and Quandles, Universal Order-$2$ Quotient, and Hierarchy Witnesses -/

namespace Rack

open _root_.Rack

/-- A rack `R` has **order dividing $2$** (`IsOrderTwo`) if `powAct 2 x y = y` for all
`x, y : R`. -/
@[expose] def IsOrderTwo (R : Type*) [Rack R] : Prop :=
  ∀ x y : R, powAct 2 x y = y

/-- Definitional unfolding of `PaperLib.Rack.IsOrderTwo`. -/
theorem isOrderTwo_def (R : Type*) [Rack R] :
    IsOrderTwo R = ∀ x y : R, powAct 2 x y = y := rfl

private theorem powAct_two_eq {R : Type*} [Rack R] (x y : R) :
    powAct 2 x y = x ◃ (x ◃ y) := by
  rw [show (2 : ℤ) = 1 + 1 from rfl, powAct_add, powAct_one, powAct_one]

/-- `Rack.IsOrderTwo R` is equivalent to `Rack.IsInvolutory R` (`∀ x y : R, x ◃ (x ◃ y) = y`). -/
theorem isOrderTwo_iff_isInvolutory {R : Type*} [Rack R] :
    IsOrderTwo R ↔ IsInvolutory R := by
  simp only [IsOrderTwo, isInvolutory_iff, powAct_two_eq]

/-- `Rack.IsOrderTwo R` is equivalent to `∀ x : R, innerAut x ^ 2 = 1`. -/
theorem isOrderTwo_iff_innerAut_sq_eq_one {R : Type*} [Rack R] :
    IsOrderTwo R ↔ ∀ x : R, innerAut x ^ 2 = 1 :=
  isOrderTwo_iff_isInvolutory.trans isInvolutory_iff_innerAut_sq_eq_one

/-- `Rack.IsOrderTwo` descends along surjective shelf homomorphisms between racks. -/
theorem IsOrderTwo.of_surjective {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (h : IsOrderTwo R₁) (f : R₁ →◃ R₂) (hf : Function.Surjective f) : IsOrderTwo R₂ :=
  isOrderTwo_iff_isInvolutory.mpr
    ((isOrderTwo_iff_isInvolutory.mp h).of_surjective f hf)

/-- `Rack.IsOrderTwo` is invariant under rack equivalence. -/
theorem isOrderTwo_congr {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) :
    IsOrderTwo R₁ ↔ IsOrderTwo R₂ := by
  simp only [isOrderTwo_iff_isInvolutory, isInvolutory_congr e]

/-- Binary products preserve `Rack.IsOrderTwo`. -/
theorem IsOrderTwo.prod {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (h₁ : IsOrderTwo R₁) (h₂ : IsOrderTwo R₂) : IsOrderTwo (R₁ × R₂) := by
  intro p q
  rw [isOrderTwo_iff_isInvolutory] at h₁ h₂
  rw [powAct_two_eq]
  exact Prod.ext (h₁ p.1 q.1) (h₂ p.2 q.2)

/-- Indexed products preserve `Rack.IsOrderTwo`. -/
theorem IsOrderTwo.pi {ι : Type*} {R : ι → Type*} [∀ i, Rack (R i)]
    (h : ∀ i, IsOrderTwo (R i)) : IsOrderTwo (∀ i, R i) := by
  intro f g
  rw [powAct_two_eq]
  ext i
  exact isOrderTwo_iff_isInvolutory.mp (h i) (f i) (g i)

/-- Every subrack of an order-$2$ rack has order dividing $2$. -/
theorem IsOrderTwo.subrack {R : Type*} [Rack R] (h : IsOrderTwo R) (U : Subrack R) :
    IsOrderTwo U := by
  intro x y
  rw [powAct_two_eq]
  exact Subtype.ext (isOrderTwo_iff_isInvolutory.mp h x.1 y.1)

/-- Every dihedral quandle `Quandle.Dihedral n` satisfies `Rack.IsOrderTwo`. -/
theorem isOrderTwo_dihedral (n : ℕ) : IsOrderTwo (Quandle.Dihedral n) :=
  isOrderTwo_iff_isInvolutory.mpr (Quandle.isInvolutory_dihedral n)

/-- Every core quandle `Quandle.Core G` satisfies `Rack.IsOrderTwo`. -/
theorem isOrderTwo_core {G : Type*} [Group G] : IsOrderTwo (Quandle.Core G) :=
  isOrderTwo_iff_isInvolutory.mpr isInvolutory_core

end Rack

namespace Quandle

open _root_.Quandle

section OrderTwo

/-- In any order-$2$ quandle `Q`, $3$-reductivity is equivalent to `(L_x * L_y)^2` commuting with
`L_z` for all `x, y, z : Q`. -/
theorem IsOrderTwo.isReductive_three_iff_sq_comm {Q : Type*} [Quandle Q]
    (h : Rack.IsOrderTwo Q) :
    Rack.IsReductive 3 Q ↔
      ∀ x y z : Q,
        (Rack.innerAut x * Rack.innerAut y) ^ 2 * Rack.innerAut z =
          Rack.innerAut z * (Rack.innerAut x * Rack.innerAut y) ^ 2 := by
  have hsq : ∀ a : Q, Rack.innerAut a ^ 2 = 1 :=
    Rack.isOrderTwo_iff_innerAut_sq_eq_one.mp h
  have hinv : ∀ a : Q, (Rack.innerAut a)⁻¹ = Rack.innerAut a := fun a ↦
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq a)
  have hcomm_eq (x y : Q) :
      ⁅Rack.innerAut x, Rack.innerAut y⁆ = (Rack.innerAut x * Rack.innerAut y) ^ 2 := by
    rw [commutatorElement_def, hinv x, hinv y, sq]
    simp only [mul_assoc]
  rw [isReductive_succ_iff_lowerCentralSeries_eq_bot 2]
  refine ⟨fun hlcs x y z ↦ ?_, fun hcomm ↦ ?_⟩
  · have hmem : ⁅Rack.innerAut x, Rack.innerAut y⁆ ∈
        (Rack.innerAutSubgroup Q).lowerCentralSeries 1 := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
      exact Subgroup.commutator_mem_commutator (Rack.innerAut_mem_innerAutSubgroup x)
        (Rack.innerAut_mem_innerAutSubgroup y)
    have hmem2 : ⁅⁅Rack.innerAut x, Rack.innerAut y⁆, Rack.innerAut z⁆ ∈
        (Rack.innerAutSubgroup Q).lowerCentralSeries 2 := by
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator hmem (Rack.innerAut_mem_innerAutSubgroup z)
    rw [hlcs, Subgroup.mem_bot] at hmem2
    rw [hcomm_eq x y, commutatorElement_def, mul_inv_eq_one] at hmem2
    calc (Rack.innerAut x * Rack.innerAut y) ^ 2 * Rack.innerAut z
        = ((Rack.innerAut x * Rack.innerAut y) ^ 2 *
            (Rack.innerAut z * ((Rack.innerAut x * Rack.innerAut y) ^ 2)⁻¹)) *
            (Rack.innerAut x * Rack.innerAut y) ^ 2 := by group
      _ = Rack.innerAut z * (Rack.innerAut x * Rack.innerAut y) ^ 2 := by
          rw [mul_assoc] at hmem2
          rw [hmem2]
  · let G := Rack.innerAutSubgroup Q
    let S : Set G :=
      Set.range (fun x : Q ↦ ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩)
    have hgen : Subgroup.closure S = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨g, hg⟩ _
      have hg' : g ∈ Subgroup.map G.subtype (Subgroup.closure S) := by
        rw [MonoidHom.map_closure]
        have hS : G.subtype '' S = Set.range (Rack.innerAut : Q → Q ≃◃ Q) := by
          ext α
          simp [S]
        rw [hS, ← Rack.innerAutSubgroup_def]
        exact hg
      obtain ⟨y, hy, hy_eq⟩ := hg'
      have hy' : y = ⟨g, hg⟩ := Subtype.ext hy_eq
      rwa [← hy']
    have h3 : ∀ s : Fin 3 → G, (∀ i, s i ∈ S) → leftNormedComm s = 1 := by
      intro s hs
      let a : Fin 3 → Q := fun i ↦ Classical.choose (hs i)
      have ha (i : Fin 3) :
          (⟨Rack.innerAut (a i), Rack.innerAut_mem_innerAutSubgroup (a i)⟩ : G) = s i :=
        Classical.choose_spec (hs i)
      apply Subtype.ext
      have hs_eq : G.subtype ∘ s = fun i ↦ Rack.innerAut (a i) :=
        funext fun i ↦ congrArg Subtype.val (ha i).symm
      have hmap : G.subtype (leftNormedComm s) =
          ⁅⁅Rack.innerAut (a 0), Rack.innerAut (a 1)⁆, Rack.innerAut (a 2)⁆ := by
        rw [leftNormedComm_map, hs_eq]
        rfl
      change G.subtype (leftNormedComm s) = 1
      rw [hmap, hcomm_eq (a 0) (a 1), commutatorElement_def, mul_inv_eq_one]
      rw [hcomm (a 0) (a 1) (a 2), mul_inv_cancel_right]
    have htop := lowerCentralSeries_eq_bot_of_leftNormedComm_eq_one 2 S hgen h3
    have hsub := Subgroup.top_subtype_lowerCentralSeries (Rack.innerAutSubgroup Q) 2
    rw [htop, Subgroup.map_bot] at hsub
    exact hsub.symm

/-- Equational form of `IsOrderTwo.isReductive_three_iff_sq_comm`: an order-$2$ quandle `Q` is
$3$-reductive iff `x ◃ (y ◃ (x ◃ (y ◃ (z ◃ w)))) = z ◃ (x ◃ (y ◃ (x ◃ (y ◃ w))))` for all
`x, y, z, w : Q`. -/
theorem IsOrderTwo.isReductive_three_iff_act_comm {Q : Type*} [Quandle Q]
    (h : Rack.IsOrderTwo Q) :
    Rack.IsReductive 3 Q ↔
      ∀ x y z w : Q,
        x ◃ (y ◃ (x ◃ (y ◃ (z ◃ w)))) = z ◃ (x ◃ (y ◃ (x ◃ (y ◃ w)))) := by
  rw [IsOrderTwo.isReductive_three_iff_sq_comm h]
  refine ⟨fun hcomm x y z w ↦ ?_, fun hact x y z ↦ ?_⟩
  · have hw := DFunLike.congr_fun (hcomm x y z) w
    simpa only [ShelfEquiv.mul_apply, sq, Rack.innerAut_apply] using hw
  · ext w
    simpa only [ShelfEquiv.mul_apply, sq, Rack.innerAut_apply] using hact x y z w

section UniversalOrderTwo

variable (R : Type*) [Rack R]

/-- The order-$2$ rack congruence on `R`, generated by all pairs `(Rack.powAct 2 x y, y)`. -/
@[expose] def orderTwoSetoid : Setoid R :=
  Rack.congrGen (fun a b ↦ ∃ x y : R, a = Rack.powAct 2 x y ∧ b = y)

/-- `PaperLib.Quandle.orderTwoSetoid R` is a rack congruence on `R`. -/
instance instIsCongruenceOrderTwoSetoid : Rack.IsCongruence (orderTwoSetoid R) :=
  Rack.instIsCongruenceCongrGen _

/-- The universal order-$2$ quotient `R / θ_{ord2}` of a rack `R`. -/
@[expose] def OrderTwo : Type _ := Quotient (orderTwoSetoid R)

/-- Canonical quotient rack structure on `PaperLib.Quandle.OrderTwo R`. -/
instance OrderTwo.instRack : Rack (OrderTwo R) := Rack.instRackQuotient (orderTwoSetoid R)

/-- Whenever `Q` is a quandle, `PaperLib.Quandle.OrderTwo Q` is a quandle. -/
instance OrderTwo.instQuandle {Q : Type*} [Quandle Q] : _root_.Quandle (OrderTwo Q) :=
  instQuandleQuotient (orderTwoSetoid Q)

/-- `PaperLib.Quandle.OrderTwo R` is nonempty whenever `R` is nonempty. -/
instance OrderTwo.instNonempty [h : Nonempty R] : Nonempty (OrderTwo R) :=
  h.map (Quotient.mk (orderTwoSetoid R))

/-- `PaperLib.Quandle.OrderTwo R` is inhabited whenever `R` is inhabited. -/
instance OrderTwo.instInhabited [Inhabited R] : Inhabited (OrderTwo R) :=
  ⟨Quotient.mk (orderTwoSetoid R) default⟩

/-- `PaperLib.Quandle.OrderTwo R` is finite whenever `R` is finite. -/
instance OrderTwo.instFinite [Finite R] : Finite (OrderTwo R) :=
  Quotient.finite (orderTwoSetoid R)

/-- Canonical surjective shelf homomorphism `R →◃ OrderTwo R`. -/
def toOrderTwo : R →◃ OrderTwo R := Shelf.quotientMk (orderTwoSetoid R)

/-- `PaperLib.Quandle.toOrderTwo R` is surjective. -/
theorem surjective_toOrderTwo : Function.Surjective (toOrderTwo R) :=
  Quotient.mk_surjective

/-- Every pair `(Rack.powAct 2 x y, y)` lies in `orderTwoSetoid R`. -/
theorem orderTwoSetoid_rel (x y : R) :
    orderTwoSetoid R (Rack.powAct 2 x y) y :=
  Rack.congrGen_of ⟨x, y, rfl, rfl⟩

/-- `PaperLib.Quandle.OrderTwo R` always satisfies `PaperLib.Rack.IsOrderTwo`. -/
theorem isOrderTwo_orderTwo : Rack.IsOrderTwo (OrderTwo R) := by
  rw [Rack.isOrderTwo_iff_isInvolutory, Rack.isInvolutory_iff]
  intro a b
  obtain ⟨x, rfl⟩ := surjective_toOrderTwo R a
  obtain ⟨y, rfl⟩ := surjective_toOrderTwo R b
  rw [← (toOrderTwo R).map_act, ← (toOrderTwo R).map_act, ← Rack.powAct_two_eq]
  exact Quotient.sound (orderTwoSetoid_rel R x y)

variable {R}

/-- Shelf homomorphisms out of `OrderTwo R` are determined by precomposition with
`toOrderTwo R`. -/
@[ext] theorem OrderTwo.hom_ext {S : Type*} [Shelf S] {g₁ g₂ : OrderTwo R →◃ S}
    (h : g₁.comp (toOrderTwo R) = g₂.comp (toOrderTwo R)) : g₁ = g₂ :=
  DFunLike.ext _ _ fun q ↦ Quotient.inductionOn q fun x ↦ DFunLike.congr_fun h x

/-- Homomorphisms into order-$2$ racks factor through `orderTwoSetoid R`. -/
theorem map_eq_of_orderTwoSetoid {T : Type*} [Rack T] (f : R →◃ T)
    (hT : Rack.IsOrderTwo T) {x x' : R} (hxx' : orderTwoSetoid R x x') : f x = f x' := by
  have hrel : ∀ u v : R, f (Rack.powAct 2 u v) = f v := fun u v ↦ by
    rw [Rack.powAct_two_eq, f.map_act, f.map_act]
    exact Rack.isOrderTwo_iff_isInvolutory.mp hT (f u) (f v)
  exact Rack.CongrGenRel.rec
    (fun ⟨a, b, ha, hb⟩ ↦ ha ▸ hb ▸ hrel a b)
    (fun _ ↦ rfl)
    (fun _ ih ↦ ih.symm)
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    (fun _ _ ih₁ ih₂ ↦ by rw [f.map_act, f.map_act, ih₁, ih₂])
    (fun _ _ ih₁ ih₂ ↦ by rw [f.map_invAct, f.map_invAct, ih₁, ih₂]) hxx'

/-- Universal lift of `f : R →◃ T` into an order-$2$ rack `T` across `toOrderTwo R`. -/
def orderTwoLift {T : Type*} [Rack T] (f : R →◃ T) (hT : Rack.IsOrderTwo T) :
    OrderTwo R →◃ T :=
  Shelf.quotientLift (orderTwoSetoid R) f (fun _ _ hxx' ↦ map_eq_of_orderTwoSetoid f hT hxx')

/-- Evaluation of `orderTwoLift f hT` on `toOrderTwo R x`. -/
@[simp, grind =] theorem orderTwoLift_toOrderTwo {T : Type*} [Rack T] (f : R →◃ T)
    (hT : Rack.IsOrderTwo T) (x : R) :
    orderTwoLift f hT (toOrderTwo R x) = f x := by rfl

/-- Canonical rack isomorphism `R ≃◃ OrderTwo R` when `R` already satisfies `Rack.IsOrderTwo R`. -/
def equivOrderTwoOfIsOrderTwo (hR : Rack.IsOrderTwo R) : R ≃◃ OrderTwo R where
  toFun := toOrderTwo R
  invFun := orderTwoLift (_root_.ShelfHom.id R) hR
  left_inv _ := rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl
  map_act' := (toOrderTwo R).map_act

/-- Functorial action of `Quandle.OrderTwo` on shelf homomorphisms between racks. -/
def OrderTwo.map {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (f : R₁ →◃ R₂) :
    OrderTwo R₁ →◃ OrderTwo R₂ :=
  orderTwoLift ((toOrderTwo R₂).comp f) (isOrderTwo_orderTwo R₂)

/-- Functorial rack isomorphism `OrderTwo R₁ ≃◃ OrderTwo R₂` induced by `e : R₁ ≃◃ R₂`. -/
def OrderTwo.mapEquiv {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) :
    OrderTwo R₁ ≃◃ OrderTwo R₂ where
  toFun := OrderTwo.map e.toShelfHom
  invFun := OrderTwo.map e.symm.toShelfHom
  left_inv q := Quotient.inductionOn q fun x ↦
    congrArg (toOrderTwo R₁) (e.symm_apply_apply x)
  right_inv q := Quotient.inductionOn q fun y ↦
    congrArg (toOrderTwo R₂) (e.apply_symm_apply y)
  map_act' := (OrderTwo.map e.toShelfHom).map_act

/-- `OrderTwo R` inherits $m$-reductivity whenever `R` is $m$-reductive. -/
theorem OrderTwo.isReductive {m : ℕ} (hR : Rack.IsReductive m R) :
    Rack.IsReductive m (OrderTwo R) :=
  hR.of_surjective (toOrderTwo R) (surjective_toOrderTwo R)

end UniversalOrderTwo

/-! ### Separating Witnesses for the $m$-Reductive and Order-$2$ Hierarchy -/

/-- `Dihedral 8` is a concrete $3$-reductive quandle that is not $2$-reductive. -/
theorem exists_isReductive_three_not_isTwoReductive :
    ∃ (Q : Type) (_ : _root_.Quandle Q) (_ : Nontrivial Q),
      Rack.IsReductive 3 Q ∧ ¬ Rack.IsTwoReductive Q := by
  have hne : Nontrivial (Dihedral 8) := ⟨⟨Dihedral.ofZMod 0, Dihedral.ofZMod 1, by decide⟩⟩
  refine ⟨Dihedral 8, inferInstance, hne, ?_, ?_⟩
  · rw [isReductive_dihedral_iff]
    norm_num
  · rw [← Rack.isReductive_two_iff, isReductive_dihedral_iff]
    norm_num

/-- `OrderTwo (Dihedral 8)` (isomorphic to `Dihedral 8`) is an order-$2$, $3$-reductive quandle
that is not $2$-reductive. -/
theorem exists_orderTwo_isReductive_three_not_isTwoReductive :
    ∃ (Q : Type) (_ : _root_.Quandle Q) (_ : Nontrivial Q),
      Rack.IsOrderTwo Q ∧ Rack.IsReductive 3 Q ∧ ¬ Rack.IsTwoReductive Q := by
  let e : Dihedral 8 ≃◃ OrderTwo (Dihedral 8) :=
    equivOrderTwoOfIsOrderTwo (Rack.isOrderTwo_dihedral 8)
  have hne : Nontrivial (OrderTwo (Dihedral 8)) :=
    ⟨⟨e (Dihedral.ofZMod 0), e (Dihedral.ofZMod 1),
      fun h ↦ absurd (e.injective h) (by decide)⟩⟩
  have h3 : Rack.IsReductive 3 (OrderTwo (Dihedral 8)) :=
    OrderTwo.isReductive ((isReductive_dihedral_iff 3 8).mpr (by norm_num))
  have hnot2 : ¬ Rack.IsTwoReductive (OrderTwo (Dihedral 8)) := by
    rw [← Rack.isReductive_two_iff, ← Rack.isReductive_congr e, isReductive_dihedral_iff]
    norm_num
  exact ⟨OrderTwo (Dihedral 8), inferInstance, hne, isOrderTwo_orderTwo (Dihedral 8), h3, hnot2⟩

/-- `Alexander (ZMod 27) (ZMod 27) 4` (with `t = 4`, `(1 - 4)^3 = -27 = 0`, `(1 - 4)^2 = 9 ≠ 0`,
and `4^2 = 16 ≠ 1`) is a $3$-reductive quandle that is neither $2$-reductive nor order-$2$. -/
theorem exists_not_isOrderTwo_isReductive_three_not_isTwoReductive :
    ∃ (Q : Type) (_ : _root_.Quandle Q) (_ : Nontrivial Q),
      ¬ Rack.IsOrderTwo Q ∧ Rack.IsReductive 3 Q ∧ ¬ Rack.IsTwoReductive Q := by
  let t : (ZMod 27)ˣ := ⟨4, 7, by decide, by decide⟩
  let Q := Alexander (ZMod 27) (ZMod 27) t
  have hne : Nontrivial Q :=
    ⟨⟨Alexander.ofVal 0, Alexander.ofVal 1,
      fun h ↦ absurd (congrArg Alexander.val h) (by decide)⟩⟩
  have hnotOrd : ¬ Rack.IsOrderTwo Q := by
    intro hord
    have h01 := congrArg Alexander.val
      (Rack.isOrderTwo_iff_isInvolutory.mp hord (Alexander.ofVal 0) (Alexander.ofVal 1))
    revert h01
    decide
  have h3 : Rack.IsReductive 3 Q := by
    rw [isReductive_alexander_iff]
    intro x
    have hpow : (1 - (t : ZMod 27)) ^ 3 = 0 := by decide
    simp only [smul_eq_mul, hpow, zero_mul]
  have hnot2 : ¬ Rack.IsTwoReductive Q := by
    rw [← Rack.isReductive_two_iff, isReductive_alexander_iff]
    intro h2
    have h1 := h2 (1 : ZMod 27)
    revert h1
    decide
  exact ⟨Q, inferInstance, hne, hnotOrd, h3, hnot2⟩

/-- For every `m : ℕ`, `Dihedral (2 ^ (m + 1))` separates `(m + 1)`-reductivity from
`m`-reductivity (`IsReductive (m + 1)` holds while `IsReductive m` fails). -/
theorem exists_isReductive_succ_not_isReductive (m : ℕ) :
    ∃ (Q : Type) (_ : _root_.Quandle Q),
      Rack.IsReductive (m + 1) Q ∧ ¬ Rack.IsReductive m Q := by
  refine ⟨Dihedral (2 ^ (m + 1)), inferInstance, ?_, ?_⟩
  · rw [isReductive_dihedral_iff]
  · rw [isReductive_dihedral_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (pow_pos (by decide) m) hdvd
    have hlt : 2 ^ m < 2 ^ (m + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)
    exact absurd hle (not_le_of_gt hlt)

end OrderTwo

end Quandle

end PaperLib

end
