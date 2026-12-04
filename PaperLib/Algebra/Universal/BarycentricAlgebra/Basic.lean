module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Barycentric Algebras: Foundations, Morphisms, Subalgebras, Function Algebras, and Convexity

Foundational theory of real barycentric algebras (abstract convex sets in the sense of Stone,
Neumann, and Świrszcz):

1. Parameter operations on `Set.Ioo (0 : ℝ) 1`: complement `compl p = 1 - p`, dual multiplication
   `dualMul p r = p + r - p * r`, and associative reweighting
   `divDualMul p r = p / (r + p - r * p)`.
2. The `BarycentricAlgebra` typeclass (`op`, `op_self`, `op_symm`, `op_assoc`), basic reweighting
   identities, and the derived entropic law `BarycentricAlgebra.op_op_entropic`.
3. Cancellative barycentric algebras (`BarycentricAlgebra.IsCancellative`, `cancel_left`,
   `cancel_right`) and transfer along injective homomorphisms.
4. Bundled homomorphisms (`BarycentricHom`) and isomorphisms (`BarycentricEquiv`).
5. Subalgebras (`BarycentricSubalgebra`), complete lattice structure, `map`/`comap` Galois
   connection, generated subalgebras (`adjoin`, `giAdjoin`), and uniqueness of homomorphisms from
   a generated subalgebra (`BarycentricHom.eq_of_eqOn_adjoin`,
   `BarycentricHom.eq_of_eqOn_of_adjoin_eq_top`).
6. Products (`Prod`), indexed products (`Pi`), function subalgebras
   (`BarycentricSubalgebra.piUniv`), and homomorphism algebras
   (`BarycentricHom.instBarycentricAlgebra`, `homSubalgebra`).
7. Real modules (`BarycentricAlgebra.ofModule`), canonical diamond-free instances on `ℝ`,
   `Set.Icc (0 : ℝ) 1`, and `EuclideanSpace ℝ (Fin k)`, the convex-hull bridge
   (`isSubalgebra_iff_convex`, `BarycentricSubalgebra.ofConvex`, `adjoin_eq_convexHull`), and
   concrete positive and non-cancellative separation witnesses (`Bool` with `||`).

## Main definitions

- `PaperLib.BarycentricAlgebra.compl`, `PaperLib.BarycentricAlgebra.dualMul`,
  `PaperLib.BarycentricAlgebra.divDualMul`: algebraic parameter operations on `Set.Ioo (0 : ℝ) 1`.
- `PaperLib.BarycentricAlgebra`, `PaperLib.BarycentricAlgebra.IsCancellative`: real barycentric
  algebra typeclass and cancellativity predicate.
- `PaperLib.BarycentricHom`, `PaperLib.BarycentricEquiv`: bundled barycentric homomorphisms and
  isomorphisms.
- `PaperLib.BarycentricSubalgebra`, `PaperLib.BarycentricSubalgebra.adjoin`,
  `PaperLib.BarycentricSubalgebra.giAdjoin`: subalgebra complete lattice and closure operator.
- `PaperLib.Prod.instBarycentricAlgebra`, `PaperLib.Pi.instBarycentricAlgebra`,
  `PaperLib.BarycentricHom.fst`, `PaperLib.BarycentricHom.snd`, `PaperLib.BarycentricHom.prod`,
  `PaperLib.BarycentricHom.eval`, `PaperLib.BarycentricSubalgebra.piUniv`,
  `PaperLib.BarycentricHom.instBarycentricAlgebra`, `PaperLib.BarycentricHom.homSubalgebra`:
  products and function/homomorphism algebras.
- `PaperLib.BarycentricAlgebra.ofModule`, `PaperLib.BarycentricSubalgebra.ofConvex`,
  `PaperLib.BarycentricAlgebra.boolOr`: real module instances, convex subalgebras, and semilattice
  model.

## Main results

- `PaperLib.BarycentricAlgebra.op_op_entropic`: the entropic (medial) law for barycentric algebras.
- `PaperLib.BarycentricAlgebra.IsCancellative.cancel_right`,
  `PaperLib.BarycentricAlgebra.IsCancellative.of_injective`: cancellativity equivalences and
  transfer.
- `PaperLib.BarycentricHom.eq_of_eqOn_adjoin`,
  `PaperLib.BarycentricHom.eq_of_eqOn_of_adjoin_eq_top`: uniqueness of homomorphisms from a
  generated subalgebra.
- `PaperLib.BarycentricAlgebra.isCancellative_ofModule`,
  `PaperLib.BarycentricAlgebra.isSubalgebra_iff_convex`,
  `PaperLib.BarycentricSubalgebra.adjoin_eq_convexHull`: real vector space convexity bridge.
- `PaperLib.BarycentricAlgebra.not_isCancellative_boolOr`: separation of general barycentric
  algebras from cancellative ones.

## References

- M. H. Stone, *Postulates for the barycentric calculus*, Ann. Mat. Pura Appl. (4) 29 (1949),
  25–30. DOI: 10.1007/BF02413910.
- D. Pumplün and H. Röhrl, *Banach spaces and totally convex spaces I*, Comm. Algebra 12 (1984),
  953–1019. DOI: 10.1080/00927878408823035.
- A. B. Romanowska and J. D. H. Smith, *Modes*, World Scientific, 2002.
-/

public section

namespace PaperLib

universe u

/-! ### 1. Parameter Operations on `Set.Ioo (0 : ℝ) 1` -/

namespace BarycentricAlgebra

/-- Complement weight `1 - p` on the open unit interval `Set.Ioo (0 : ℝ) 1`. -/
def compl (p : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 - (p : ℝ), Set.Ioo.one_sub_mem p.2⟩

/-- Real value of `BarycentricAlgebra.compl p`. -/
@[simp, norm_cast, grind =]
theorem coe_compl (p : Set.Ioo (0 : ℝ) 1) : (compl p : ℝ) = 1 - (p : ℝ) := by rfl

/-- Applying `BarycentricAlgebra.compl` twice recovers the original weight. -/
@[simp, grind =]
theorem compl_compl (p : Set.Ioo (0 : ℝ) 1) : compl (compl p) = p :=
  Subtype.ext (sub_sub_cancel 1 (p : ℝ))

/-- `BarycentricAlgebra.compl` is injective. -/
theorem compl_injective : Function.Injective compl :=
  Function.Involutive.injective compl_compl

@[simp]
theorem compl_inj {p r : Set.Ioo (0 : ℝ) 1} : compl p = compl r ↔ p = r :=
  compl_injective.eq_iff

/-- Dual multiplication `p + r - p * r` on the open unit interval `Set.Ioo (0 : ℝ) 1`. -/
def dualMul (p r : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨(p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ),
    ⟨by nlinarith [p.2.1, p.2.2, r.2.1, r.2.2], by nlinarith [p.2.1, p.2.2, r.2.1, r.2.2]⟩⟩

/-- Real value of `BarycentricAlgebra.dualMul p r`. -/
@[simp, norm_cast, grind =]
theorem coe_dualMul (p r : Set.Ioo (0 : ℝ) 1) :
    (dualMul p r : ℝ) = (p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ) := by rfl

/-- Commutativity of `BarycentricAlgebra.dualMul`. -/
theorem dualMul_comm (p r : Set.Ioo (0 : ℝ) 1) : dualMul p r = dualMul r p :=
  Subtype.ext (by simp only [coe_dualMul]; ring)

/-- Associativity of `BarycentricAlgebra.dualMul`. -/
theorem dualMul_assoc (p q r : Set.Ioo (0 : ℝ) 1) :
    dualMul (dualMul p q) r = dualMul p (dualMul q r) :=
  Subtype.ext (by simp only [coe_dualMul]; ring)

/-- De Morgan law: `compl (dualMul p r) = compl p * compl r`. -/
@[simp, grind =]
theorem compl_dualMul (p r : Set.Ioo (0 : ℝ) 1) :
    compl (dualMul p r) = compl p * compl r :=
  Subtype.ext (by simp only [coe_compl, coe_dualMul, Set.Ioo.coe_mul]; ring)

/-- De Morgan law: `compl (p * r) = dualMul (compl p) (compl r)`. -/
theorem compl_mul (p r : Set.Ioo (0 : ℝ) 1) :
    compl (p * r) = dualMul (compl p) (compl r) :=
  Subtype.ext (by simp only [coe_compl, Set.Ioo.coe_mul, coe_dualMul]; ring)

/-- Strict monotonicity bound: `p < dualMul p r`. -/
theorem lt_dualMul_left (p r : Set.Ioo (0 : ℝ) 1) : p < dualMul p r := by
  change (p : ℝ) < (p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ)
  nlinarith [r.2.1, p.2.2]

/-- Strict monotonicity bound: `r < dualMul p r`. -/
theorem lt_dualMul_right (p r : Set.Ioo (0 : ℝ) 1) : r < dualMul p r := by
  rw [dualMul_comm]
  exact lt_dualMul_left r p

/-- Associative reweighting `p / (r + p - r * p)` on `Set.Ioo (0 : ℝ) 1`. -/
noncomputable def divDualMul (p r : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨(p : ℝ) / (dualMul r p : ℝ),
    ⟨div_pos p.2.1 (dualMul r p).2.1, (div_lt_one (dualMul r p).2.1).2 (lt_dualMul_right r p)⟩⟩

/-- Real value of `BarycentricAlgebra.divDualMul p r` in terms of `(dualMul r p : ℝ)`. -/
theorem coe_divDualMul_eq (p r : Set.Ioo (0 : ℝ) 1) :
    (divDualMul p r : ℝ) = (p : ℝ) / (dualMul r p : ℝ) := by rfl

/-- Real value of `BarycentricAlgebra.divDualMul p r`. -/
@[simp, norm_cast, grind =]
theorem coe_divDualMul (p r : Set.Ioo (0 : ℝ) 1) :
    (divDualMul p r : ℝ) = (p : ℝ) / ((r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ)) := by rfl

/-- Product identity `dualMul p r * divDualMul p r = p`. -/
@[simp]
theorem dualMul_mul_divDualMul (p r : Set.Ioo (0 : ℝ) 1) :
    dualMul p r * divDualMul p r = p := by
  apply Subtype.ext
  have hd : (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ) ≠ 0 := (dualMul r p).2.1.ne'
  have hcomm : (p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ) =
      (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ) := by ring
  rw [Set.Ioo.coe_mul, coe_dualMul, coe_divDualMul, hcomm, mul_div_cancel₀ _ hd]

private lemma dualMul_compl_divDualMul (p r : Set.Ioo (0 : ℝ) 1) :
    dualMul (compl (divDualMul p r)) r = divDualMul r p := by
  apply Subtype.ext
  have hd : (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ) ≠ 0 := (dualMul r p).2.1.ne'
  have hcomm : (p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ) =
      (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ) := by ring
  simp only [coe_dualMul, coe_compl, coe_divDualMul, hcomm]
  rw [eq_div_iff hd]
  let d := (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ)
  have hmul : (p : ℝ) / d * d = (p : ℝ) := div_mul_cancel₀ _ hd
  calc
    (1 - (p : ℝ) / d + (r : ℝ) - (1 - (p : ℝ) / d) * (r : ℝ)) * d
      = (d - (p : ℝ) / d * d) * (1 - (r : ℝ)) + (r : ℝ) * d := by ring
    _ = (d - (p : ℝ)) * (1 - (r : ℝ)) + (r : ℝ) * d := by rw [hmul]
    _ = (r : ℝ) := by dsimp [d]; ring

private lemma divDualMul_compl_divDualMul (p r : Set.Ioo (0 : ℝ) 1) :
    divDualMul (compl (divDualMul p r)) r = compl p := by
  apply Subtype.ext
  have hden : dualMul r (compl (divDualMul p r)) = divDualMul r p :=
    (dualMul_comm _ _).trans (dualMul_compl_divDualMul p r)
  have hd : (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ) ≠ 0 := (dualMul r p).2.1.ne'
  have hcomm : (p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ) =
      (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ) := by ring
  rw [coe_divDualMul_eq, hden, coe_divDualMul, hcomm, coe_compl, coe_divDualMul, coe_compl,
    div_div_eq_mul_div, div_eq_iff r.2.1.ne']
  let d := (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ)
  have hmul : (p : ℝ) / d * d = (p : ℝ) := div_mul_cancel₀ _ hd
  calc
    (1 - (p : ℝ) / d) * d = d - (p : ℝ) / d * d := by ring
    _ = d - (p : ℝ) := by rw [hmul]
    _ = (1 - (p : ℝ)) * (r : ℝ) := by dsimp [d]; ring

end BarycentricAlgebra

/-! ### 2. The `BarycentricAlgebra` Class and Derived Identities -/

/-- A real **barycentric algebra** is a type `A` equipped with binary convex combination operations
`op p : A → A → A` for `p ∈ Set.Ioo (0 : ℝ) 1` satisfying idempotence (`op_self`),
skew-commutativity (`op_symm`), and skew-associativity (`op_assoc`). -/
class BarycentricAlgebra (A : Type u) where
  /-- Binary barycentric operation `op p x y` (modeling `(1 - p) x + p y`) for `p ∈ (0, 1)`. -/
  op : Set.Ioo (0 : ℝ) 1 → A → A → A
  /-- Idempotence: `op p x x = x` for every `p ∈ (0, 1)` and `x : A`. -/
  op_self : ∀ (p : Set.Ioo (0 : ℝ) 1) (x : A), op p x x = x
  /-- Skew-commutativity: `op p x y = op (compl p) y x`. -/
  op_symm : ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : A), op p x y = op (BarycentricAlgebra.compl p) y x
  /-- Skew-associativity:
  `op p (op r x y) z = op (dualMul p r) x (op (divDualMul p r) y z)`. -/
  op_assoc : ∀ (p r : Set.Ioo (0 : ℝ) 1) (x y z : A),
    op p (op r x y) z = op (BarycentricAlgebra.dualMul p r) x
      (op (BarycentricAlgebra.divDualMul p r) y z)

attribute [simp, grind =] BarycentricAlgebra.op_self

namespace BarycentricAlgebra

section Basic
variable {A : Type*} [BarycentricAlgebra A]

/-- Complemented symmetry identity `op (compl p) x y = op p y x`. -/
theorem op_compl (p : Set.Ioo (0 : ℝ) 1) (x y : A) : op (compl p) x y = op p y x := by
  rw [op_symm (compl p) x y, compl_compl]

/-- Right vertex reweighting `op p (op r x y) y = op (dualMul p r) x y`. -/
@[simp, grind =]
theorem op_op_right (p r : Set.Ioo (0 : ℝ) 1) (x y : A) :
    op p (op r x y) y = op (dualMul p r) x y := by
  rw [op_assoc, op_self]

/-- Left vertex reweighting `op p x (op r x y) = op (p * r) x y`. -/
@[simp, grind =]
theorem op_left_op (p r : Set.Ioo (0 : ℝ) 1) (x y : A) :
    op p x (op r x y) = op (p * r) x y := by
  rw [op_symm p, op_symm r, op_op_right, ← compl_mul, ← op_symm]

/-- Crossed left reweighting `op p (op r x y) x = op (dualMul p (compl r)) y x`. -/
theorem op_op_left (p r : Set.Ioo (0 : ℝ) 1) (x y : A) :
    op p (op r x y) x = op (dualMul p (compl r)) y x := by
  rw [op_symm r x y, op_op_right]

/-- Crossed right reweighting `op p x (op r y x) = op (dualMul (compl p) r) y x`. -/
theorem op_right_op (p r : Set.Ioo (0 : ℝ) 1) (x y : A) :
    op p x (op r y x) = op (dualMul (compl p) r) y x := by
  rw [op_symm p x (op r y x), op_op_right]

/-- Right-to-left associativity identity for `op`. -/
theorem op_assoc_right (p r : Set.Ioo (0 : ℝ) 1) (x y z : A) :
    op p x (op r y z) =
      op (p * r) (op (compl (divDualMul (compl p) (compl r))) x y) z := by
  rw [op_symm p x (op r y z), op_symm r y z, op_assoc, ← compl_mul,
    op_symm (divDualMul (compl p) (compl r)) y x, op_symm (compl (p * r)), compl_compl]

/-- Entropic (medial) identity in any barycentric algebra, derived purely from `op_symm` and
`op_assoc`: `op p (op r x y) (op r z w) = op r (op p x z) (op p y w)`. -/
theorem op_op_entropic (p r : Set.Ioo (0 : ℝ) 1) (x y z w : A) :
    op p (op r x y) (op r z w) = op r (op p x z) (op p y w) := by
  calc
    op p (op r x y) (op r z w)
      = op (dualMul p r) x (op (divDualMul p r) y (op r z w)) :=
          op_assoc p r x y (op r z w)
    _ = op (dualMul p r) x (op (compl (divDualMul p r)) (op r z w) y) := by
          rw [op_symm (divDualMul p r)]
    _ = op (dualMul p r) x
          (op (dualMul (compl (divDualMul p r)) r) z
            (op (divDualMul (compl (divDualMul p r)) r) w y)) := by
          rw [op_assoc (compl (divDualMul p r)) r z w y]
    _ = op (dualMul r p) x (op (divDualMul r p) z (op (compl p) w y)) := by
          rw [dualMul_comm p r, dualMul_compl_divDualMul, divDualMul_compl_divDualMul]
    _ = op (dualMul r p) x (op (divDualMul r p) z (op p y w)) := by
          rw [← op_symm p y w]
    _ = op r (op p x z) (op p y w) :=
          (op_assoc r p x z (op p y w)).symm

end Basic

/-! ### 3. Cancellative Barycentric Algebras -/

/-- A barycentric algebra `A` is **cancellative** if left translation `y ↦ op p x y` is
injective for every `p ∈ (0, 1)` and `x : A`. By `op_symm`, right translation is then also
injective. -/
class IsCancellative (A : Type*) [BarycentricAlgebra A] : Prop where
  /-- Left cancellation: `op p x y = op p x z → y = z` for all `p ∈ (0, 1)`. -/
  cancel_left : ∀ {p : Set.Ioo (0 : ℝ) 1} {x y z : A}, op p x y = op p x z → y = z

section IsCancellative
variable {A : Type*} [BarycentricAlgebra A] [IsCancellative A]

/-- Right cancellation in a cancellative barycentric algebra: `op p x z = op p y z → x = y`. -/
theorem IsCancellative.cancel_right {p : Set.Ioo (0 : ℝ) 1} {x y z : A}
    (h : op p x z = op p y z) : x = y := by
  rw [op_symm p x z, op_symm p y z] at h
  exact IsCancellative.cancel_left h

export IsCancellative (cancel_left cancel_right)

/-- Left translation `op p x` is injective in a cancellative barycentric algebra. -/
theorem op_left_injective (p : Set.Ioo (0 : ℝ) 1) (x : A) : Function.Injective (op p x) :=
  fun _ _ h ↦ cancel_left h

/-- Right translation `fun x ↦ op p x z` is injective in a cancellative barycentric algebra. -/
theorem op_right_injective (p : Set.Ioo (0 : ℝ) 1) (z : A) :
    Function.Injective (fun x ↦ op p x z) :=
  fun _ _ h ↦ cancel_right h

@[simp]
theorem op_left_inj (p : Set.Ioo (0 : ℝ) 1) (x y z : A) : op p x y = op p x z ↔ y = z :=
  (op_left_injective p x).eq_iff

@[simp]
theorem op_right_inj (p : Set.Ioo (0 : ℝ) 1) (x y z : A) : op p x z = op p y z ↔ x = y :=
  (op_right_injective p z).eq_iff

end IsCancellative

/-- Pullback of `BarycentricAlgebra.IsCancellative` along an injective map preserving `op`. -/
theorem IsCancellative.of_injective {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]
    [IsCancellative B] (f : A → B) (hf : Function.Injective f)
    (hmap : ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : A), f (op p x y) = op p (f x) (f y)) :
    IsCancellative A where
  cancel_left {p x y z} h := hf <| by
    have h' := congrArg f h
    rw [hmap, hmap] at h'
    exact cancel_left h'

end BarycentricAlgebra

/-! ### 4. Barycentric Homomorphisms and Equivalences -/

/-- A bundled **homomorphism** of barycentric algebras preserves `BarycentricAlgebra.op p` for
every weight `p ∈ (0, 1)`. -/
structure BarycentricHom (A : Type*) (B : Type*)
    [BarycentricAlgebra A] [BarycentricAlgebra B] where
  /-- The underlying function of a barycentric homomorphism. -/
  toFun : A → B
  /-- Preservation of `BarycentricAlgebra.op` for every `p ∈ (0, 1)`. -/
  map_op' : ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : A),
    toFun (BarycentricAlgebra.op p x y) = BarycentricAlgebra.op p (toFun x) (toFun y)

namespace BarycentricHom

variable {A B C D : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]
  [BarycentricAlgebra C] [BarycentricAlgebra D]

/-- `FunLike` instance for `BarycentricHom`. -/
instance instFunLike : FunLike (BarycentricHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two barycentric homomorphisms are equal iff they agree pointwise. -/
@[ext]
theorem ext {f g : BarycentricHom A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk (f : A → B)
    (hf : ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : A),
      f (BarycentricAlgebra.op p x y) = BarycentricAlgebra.op p (f x) (f y)) :
    ⇑(mk f hf) = f := rfl

@[simp, grind =]
theorem map_op (f : BarycentricHom A B) (p : Set.Ioo (0 : ℝ) 1) (x y : A) :
    f (BarycentricAlgebra.op p x y) = BarycentricAlgebra.op p (f x) (f y) :=
  f.map_op' p x y

variable (A) in
/-- The identity homomorphism of a barycentric algebra `A`. -/
def id : BarycentricHom A A where
  toFun a := a
  map_op' _ _ _ := by rfl

variable (A) in
/-- Definitional unfolding of `BarycentricHom.id`. -/
theorem id_def : BarycentricHom.id A = ⟨fun a ↦ a, fun _ _ _ ↦ rfl⟩ := by rfl

@[simp, grind =] theorem id_apply (a : A) : BarycentricHom.id A a = a := by rfl
@[simp] theorem coe_id : ⇑(BarycentricHom.id A) = _root_.id := by rfl

/-- Composition of barycentric homomorphisms `g : BarycentricHom B C` and
`f : BarycentricHom A B`. -/
def comp (g : BarycentricHom B C) (f : BarycentricHom A B) : BarycentricHom A C where
  toFun x := g (f x)
  map_op' p x y := by rw [f.map_op, g.map_op]

/-- Definitional unfolding of `BarycentricHom.comp`. -/
theorem comp_def (g : BarycentricHom B C) (f : BarycentricHom A B) :
    g.comp f = ⟨fun x ↦ g (f x), fun p x y ↦ by rw [f.map_op, g.map_op]⟩ := by rfl

@[simp, grind =] theorem comp_apply (g : BarycentricHom B C) (f : BarycentricHom A B) (x : A) :
    (g.comp f) x = g (f x) := by rfl
@[simp] theorem coe_comp (g : BarycentricHom B C) (f : BarycentricHom A B) :
    ⇑(g.comp f) = g ∘ f := by rfl
@[simp, grind =] theorem comp_id (f : BarycentricHom A B) : f.comp (BarycentricHom.id A) = f :=
  ext fun _ ↦ rfl
@[simp, grind =] theorem id_comp (f : BarycentricHom A B) : (BarycentricHom.id B).comp f = f :=
  ext fun _ ↦ rfl

/-- Associativity of composition of barycentric homomorphisms. -/
theorem comp_assoc (h : BarycentricHom C D) (g : BarycentricHom B C) (f : BarycentricHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext fun _ ↦ rfl

variable (A) in
/-- Every constant map `x ↦ b` is a barycentric homomorphism by idempotence `op_self`. -/
def const (b : B) : BarycentricHom A B where
  toFun _ := b
  map_op' p _ _ := (BarycentricAlgebra.op_self p b).symm

variable (A) in
/-- Definitional unfolding of `BarycentricHom.const`. -/
theorem const_def (b : B) :
    const A b = ⟨fun _ ↦ b, fun p _ _ ↦ (BarycentricAlgebra.op_self p b).symm⟩ := by rfl

@[simp, grind =] theorem const_apply (b : B) (x : A) : const A b x = b := by rfl
@[simp] theorem coe_const (b : B) : ⇑(const A b) = Function.const A b := by rfl
@[simp] theorem const_comp (b : B) (f : BarycentricHom C A) :
    (const A b).comp f = const C b := ext fun _ ↦ rfl
@[simp] theorem comp_const (g : BarycentricHom B C) (b : B) :
    g.comp (const A b) = const A (g b) := ext fun _ ↦ rfl

end BarycentricHom

/-- A bundled **isomorphism** (equivalence) between barycentric algebras `A` and `B` is a
bijection `A ≃ B` preserving `BarycentricAlgebra.op p` for every `p ∈ (0, 1)`. -/
structure BarycentricEquiv (A : Type*) (B : Type*)
    [BarycentricAlgebra A] [BarycentricAlgebra B] extends A ≃ B, BarycentricHom A B

/-- Underlying bijection of a `BarycentricEquiv`. -/
add_decl_doc BarycentricEquiv.toEquiv

/-- Underlying `BarycentricHom` of a `BarycentricEquiv`. -/
add_decl_doc BarycentricEquiv.toBarycentricHom

namespace BarycentricEquiv

variable {A B C D : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]
  [BarycentricAlgebra C] [BarycentricAlgebra D]

/-- `EquivLike` instance for `BarycentricEquiv`. -/
instance instEquivLike : EquivLike (BarycentricEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact Equiv.coe_fn_injective h₁

/-- Two barycentric equivalences are equal iff they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : BarycentricEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem map_op (e : BarycentricEquiv A B) (p : Set.Ioo (0 : ℝ) 1) (x y : A) :
    e (BarycentricAlgebra.op p x y) = BarycentricAlgebra.op p (e x) (e y) :=
  e.map_op' p x y

@[simp] theorem coe_toEquiv (e : BarycentricEquiv A B) : ⇑e.toEquiv = e := by rfl
theorem coe_toBarycentricHom (e : BarycentricEquiv A B) : ⇑e.toBarycentricHom = e := by rfl
@[grind =] theorem toBarycentricHom_apply (e : BarycentricEquiv A B) (x : A) :
    e.toBarycentricHom x = e x := by rfl

/-- Every barycentric equivalence is bijective. -/
protected theorem bijective (e : BarycentricEquiv A B) : Function.Bijective e :=
  EquivLike.bijective e

/-- Every barycentric equivalence is injective. -/
protected theorem injective (e : BarycentricEquiv A B) : Function.Injective e :=
  EquivLike.injective e

/-- Every barycentric equivalence is surjective. -/
protected theorem surjective (e : BarycentricEquiv A B) : Function.Surjective e :=
  EquivLike.surjective e

variable (A) in
/-- The identity equivalence of a barycentric algebra `A`. -/
@[refl]
def refl : BarycentricEquiv A A where
  toEquiv := Equiv.refl A
  map_op' _ _ _ := by rfl

variable (A) in
/-- Definitional unfolding of `BarycentricEquiv.refl`. -/
theorem refl_def :
    BarycentricEquiv.refl A = { Equiv.refl A with map_op' := fun _ _ _ ↦ rfl } := by rfl

/-- `BarycentricEquiv A A` is inhabited by `BarycentricEquiv.refl A`. -/
instance instInhabited : Inhabited (BarycentricEquiv A A) := ⟨refl A⟩

@[simp, grind =] theorem refl_apply (x : A) : BarycentricEquiv.refl A x = x := by rfl
@[simp] theorem coe_refl : ⇑(BarycentricEquiv.refl A) = _root_.id := by rfl
@[simp] theorem toBarycentricHom_refl :
    (BarycentricEquiv.refl A).toBarycentricHom = BarycentricHom.id A := by rfl

/-- Inverse of a barycentric equivalence `e : BarycentricEquiv A B`. -/
@[symm]
def symm (e : BarycentricEquiv A B) : BarycentricEquiv B A where
  toEquiv := e.toEquiv.symm
  map_op' p u v := e.injective <| by
    change e (e.invFun (BarycentricAlgebra.op p u v)) =
      e (BarycentricAlgebra.op p (e.invFun u) (e.invFun v))
    rw [e.map_op]
    exact (e.right_inv (BarycentricAlgebra.op p u v)).trans
      (congrArg₂ (BarycentricAlgebra.op p) (e.right_inv u).symm (e.right_inv v).symm)

/-- Underlying bijection of `BarycentricEquiv.symm` is `e.toEquiv.symm`. -/
theorem symm_def (e : BarycentricEquiv A B) : e.symm.toEquiv = e.toEquiv.symm := by rfl

@[simp] theorem coe_toEquiv_symm (e : BarycentricEquiv A B) : ⇑e.toEquiv.symm = e.symm := by rfl
@[simp, grind =] theorem symm_symm (e : BarycentricEquiv A B) : e.symm.symm = e := ext fun _ ↦ rfl
@[simp, grind =] theorem symm_apply_apply (e : BarycentricEquiv A B) (x : A) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x
@[simp, grind =] theorem apply_symm_apply (e : BarycentricEquiv A B) (y : B) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y
@[simp] theorem refl_symm : (BarycentricEquiv.refl A).symm = BarycentricEquiv.refl A := by rfl
theorem symm_apply_eq (e : BarycentricEquiv A B) {y : B} {x : A} : e.symm y = x ↔ y = e x :=
  e.toEquiv.symm_apply_eq
theorem eq_symm_apply (e : BarycentricEquiv A B) {y : B} {x : A} : x = e.symm y ↔ e x = y :=
  e.toEquiv.eq_symm_apply

/-- Composition of barycentric equivalences in diagram order (`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[trans]
def trans (e₁ : BarycentricEquiv A B) (e₂ : BarycentricEquiv B C) : BarycentricEquiv A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_op' p x y := by simp

/-- Definitional unfolding of `BarycentricEquiv.trans`. -/
theorem trans_def (e₁ : BarycentricEquiv A B) (e₂ : BarycentricEquiv B C) :
    e₁.trans e₂ = { e₁.toEquiv.trans e₂.toEquiv with map_op' := fun p x y ↦ by simp } := by rfl

@[simp, grind =] theorem trans_apply (e₁ : BarycentricEquiv A B) (e₂ : BarycentricEquiv B C)
    (x : A) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl
@[simp] theorem coe_trans (e₁ : BarycentricEquiv A B) (e₂ : BarycentricEquiv B C) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := by rfl
@[simp] theorem toBarycentricHom_trans (e₁ : BarycentricEquiv A B) (e₂ : BarycentricEquiv B C) :
    (e₁.trans e₂).toBarycentricHom = e₂.toBarycentricHom.comp e₁.toBarycentricHom := by rfl
@[simp, grind =] theorem symm_trans_apply (e₁ : BarycentricEquiv A B) (e₂ : BarycentricEquiv B C)
    (z : C) : (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := by rfl
@[simp, grind =] theorem trans_refl (e : BarycentricEquiv A B) :
    e.trans (BarycentricEquiv.refl B) = e := ext fun _ ↦ rfl
@[simp, grind =] theorem refl_trans (e : BarycentricEquiv A B) :
    (BarycentricEquiv.refl A).trans e = e := ext fun _ ↦ rfl

/-- Associativity of `BarycentricEquiv.trans`. -/
theorem trans_assoc (e₁ : BarycentricEquiv A B) (e₂ : BarycentricEquiv B C)
    (e₃ : BarycentricEquiv C D) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) :=
  ext fun _ ↦ rfl

@[simp, grind =] theorem symm_trans_self (e : BarycentricEquiv A B) :
    e.symm.trans e = BarycentricEquiv.refl B := ext fun x ↦ e.apply_symm_apply x
@[simp, grind =] theorem self_trans_symm (e : BarycentricEquiv A B) :
    e.trans e.symm = BarycentricEquiv.refl A := ext fun x ↦ e.symm_apply_apply x

/-- Upgrade a bijective barycentric homomorphism to a `BarycentricEquiv`. -/
noncomputable def ofBijective (f : BarycentricHom A B) (hf : Function.Bijective f) :
    BarycentricEquiv A B where
  toEquiv := Equiv.ofBijective f hf
  map_op' := f.map_op

@[simp, grind =] theorem ofBijective_apply (f : BarycentricHom A B) (hf : Function.Bijective f)
    (x : A) : ofBijective f hf x = f x := by rfl
@[simp] theorem toBarycentricHom_ofBijective (f : BarycentricHom A B)
    (hf : Function.Bijective f) : (ofBijective f hf).toBarycentricHom = f :=
  BarycentricHom.ext fun _ ↦ rfl

end BarycentricEquiv

namespace BarycentricAlgebra

/-- Cancellativity is invariant under barycentric equivalence. -/
theorem isCancellative_congr {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]
    (e : BarycentricEquiv A B) : IsCancellative A ↔ IsCancellative B :=
  ⟨fun _ ↦ IsCancellative.of_injective e.symm e.symm.injective e.symm.map_op,
    fun _ ↦ IsCancellative.of_injective e e.injective e.map_op⟩

end BarycentricAlgebra

/-! ### 5. Subalgebras, Complete Lattice, Maps, and Uniqueness -/

/-- A **subalgebra** of a barycentric algebra `A` is a subset `carrier ⊆ A` closed under
`BarycentricAlgebra.op p` for every `p ∈ (0, 1)`. -/
structure BarycentricSubalgebra (A : Type*) [BarycentricAlgebra A] where
  /-- The underlying subset of `A`. -/
  carrier : Set A
  /-- Closure of `carrier` under `BarycentricAlgebra.op p` for every `p ∈ (0, 1)`. -/
  op_mem' : ∀ (p : Set.Ioo (0 : ℝ) 1) {x y : A}, x ∈ carrier → y ∈ carrier →
    BarycentricAlgebra.op p x y ∈ carrier

namespace BarycentricSubalgebra

section Basic
variable {A B C : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B] [BarycentricAlgebra C]

/-- `SetLike` instance identifying a `BarycentricSubalgebra A` with its underlying `Set A`. -/
instance instSetLike : SetLike (BarycentricSubalgebra A) A where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

/-- Inclusion partial order on `BarycentricSubalgebra A`. -/
instance instPartialOrder : PartialOrder (BarycentricSubalgebra A) :=
  .ofSetLike (BarycentricSubalgebra A)

@[simp, grind =] theorem mem_carrier {S : BarycentricSubalgebra A} {x : A} :
    x ∈ S.carrier ↔ x ∈ S := by exact Iff.rfl
@[simp, grind =] theorem mem_mk {s : Set A} {h} {x : A} :
    x ∈ (⟨s, h⟩ : BarycentricSubalgebra A) ↔ x ∈ s := by exact Iff.rfl

/-- Two barycentric subalgebras are equal iff they have the same elements. -/
@[ext]
theorem ext {S T : BarycentricSubalgebra A} (h : ∀ x : A, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- Closure of a barycentric subalgebra under `BarycentricAlgebra.op`. -/
theorem op_mem (S : BarycentricSubalgebra A) (p : Set.Ioo (0 : ℝ) 1) {x y : A}
    (hx : x ∈ S) (hy : y ∈ S) : BarycentricAlgebra.op p x y ∈ S :=
  S.op_mem' p hx hy

/-- Induced `BarycentricAlgebra` structure on the subtype of a `BarycentricSubalgebra A`. -/
instance instBarycentricAlgebra (S : BarycentricSubalgebra A) : BarycentricAlgebra S where
  op p x y := ⟨BarycentricAlgebra.op p x.1 y.1, S.op_mem p x.2 y.2⟩
  op_self p x := Subtype.ext (BarycentricAlgebra.op_self p x.1)
  op_symm p x y := Subtype.ext (BarycentricAlgebra.op_symm p x.1 y.1)
  op_assoc p r x y z := Subtype.ext (BarycentricAlgebra.op_assoc p r x.1 y.1 z.1)

@[simp, norm_cast, grind =]
theorem coe_op (S : BarycentricSubalgebra A) (p : Set.Ioo (0 : ℝ) 1) (x y : S) :
    ((BarycentricAlgebra.op p x y : S) : A) = BarycentricAlgebra.op p (x : A) (y : A) := by rfl

/-- Canonical inclusion homomorphism `S → A` of a barycentric subalgebra. -/
def subtypeHom (S : BarycentricSubalgebra A) : BarycentricHom S A where
  toFun := Subtype.val
  map_op' _ _ _ := by rfl

/-- Definitional unfolding of `BarycentricSubalgebra.subtypeHom`. -/
theorem subtypeHom_def (S : BarycentricSubalgebra A) :
    S.subtypeHom = ⟨Subtype.val, fun _ _ _ ↦ rfl⟩ := by rfl

@[simp, grind =] theorem subtypeHom_apply (S : BarycentricSubalgebra A) (x : S) :
    S.subtypeHom x = x.1 := by rfl

/-- The subalgebra inclusion `S.subtypeHom` is injective. -/
theorem subtypeHom_injective (S : BarycentricSubalgebra A) : Function.Injective S.subtypeHom :=
  Subtype.coe_injective

/-- Every subalgebra of a cancellative barycentric algebra is cancellative. -/
instance instIsCancellative (S : BarycentricSubalgebra A) [BarycentricAlgebra.IsCancellative A] :
    BarycentricAlgebra.IsCancellative S :=
  BarycentricAlgebra.IsCancellative.of_injective S.subtypeHom S.subtypeHom_injective
    S.subtypeHom.map_op

/-! #### Complete lattice structure -/

/-- The top subalgebra `⊤ = Set.univ`. -/
instance instTop : Top (BarycentricSubalgebra A) where
  top := ⟨Set.univ, fun _ _ _ _ _ ↦ trivial⟩

/-- The empty subalgebra `⊥ = ∅`. -/
instance instBot : Bot (BarycentricSubalgebra A) where
  bot := ⟨∅, fun _ _ _ hx _ ↦ False.elim hx⟩

/-- `BarycentricSubalgebra A` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (BarycentricSubalgebra A) := ⟨⊥⟩

/-- Binary intersection `S ⊓ T` of barycentric subalgebras. -/
instance instMin : Min (BarycentricSubalgebra A) where
  min S T := ⟨(S : Set A) ∩ T, fun p _ _ hx hy ↦
    ⟨S.op_mem p hx.1 hy.1, T.op_mem p hx.2 hy.2⟩⟩

/-- Arbitrary intersection `sInf` of a set of barycentric subalgebras. -/
instance instInfSet : InfSet (BarycentricSubalgebra A) where
  sInf 𝒮 :=
    ⟨⋂ S ∈ 𝒮, (S : Set A), fun p _ _ hx hy ↦
      Set.mem_iInter₂.2 fun S hS ↦
        S.op_mem p (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS)⟩

@[simp] theorem mem_top (x : A) : x ∈ (⊤ : BarycentricSubalgebra A) := trivial
@[simp] theorem coe_top : ((⊤ : BarycentricSubalgebra A) : Set A) = Set.univ := by rfl
@[simp] theorem notMem_bot (x : A) : x ∉ (⊥ : BarycentricSubalgebra A) := id
@[simp] theorem coe_bot : ((⊥ : BarycentricSubalgebra A) : Set A) = ∅ := by rfl
@[simp, grind =] theorem mem_inf {S T : BarycentricSubalgebra A} {x : A} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := by exact Iff.rfl
@[simp] theorem coe_inf (S T : BarycentricSubalgebra A) :
    ((S ⊓ T : BarycentricSubalgebra A) : Set A) = (S : Set A) ∩ T := by rfl
@[simp, grind =] theorem mem_sInf {𝒮 : Set (BarycentricSubalgebra A)} {x : A} :
    x ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, x ∈ S := Set.mem_iInter₂
@[simp] theorem coe_sInf (𝒮 : Set (BarycentricSubalgebra A)) :
    ((sInf 𝒮 : BarycentricSubalgebra A) : Set A) = ⋂ S ∈ 𝒮, (S : Set A) := by rfl
@[simp, grind =] theorem mem_iInf {ι : Sort*} {S : ι → BarycentricSubalgebra A} {x : A} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

/-- Complete lattice structure on `BarycentricSubalgebra A` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (BarycentricSubalgebra A) :=
  { completeLatticeOfInf (BarycentricSubalgebra A) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·)
    lt := (· < ·)
    bot := ⊥
    bot_le := fun _ _ hx ↦ False.elim hx
    top := ⊤
    le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·)
    sInf := InfSet.sInf
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩
    inf_le_left := fun _ _ _ ↦ And.left
    inf_le_right := fun _ _ _ ↦ And.right }

/-! #### Singleton, preimage, image, and closure -/

/-- The singleton subalgebra `{x}` of a barycentric algebra `A` (closed by `op_self`). -/
def singleton (x : A) : BarycentricSubalgebra A where
  carrier := {x}
  op_mem' p _ _ hy hz := by
    rw [Set.mem_singleton_iff] at hy hz ⊢
    rw [hy, hz, BarycentricAlgebra.op_self]

@[simp, grind =] theorem mem_singleton {x y : A} : y ∈ singleton x ↔ y = x :=
  Set.mem_singleton_iff
@[simp] theorem coe_singleton (x : A) : (singleton x : Set A) = {x} := by rfl

/-- Preimage of a subalgebra `T : BarycentricSubalgebra B` along `f : BarycentricHom A B`. -/
def comap (f : BarycentricHom A B) (T : BarycentricSubalgebra B) : BarycentricSubalgebra A where
  carrier := f ⁻¹' T
  op_mem' p _ _ hx hy := by
    rw [Set.mem_preimage, f.map_op]
    exact T.op_mem p hx hy

@[simp, grind =] theorem mem_comap {f : BarycentricHom A B} {T : BarycentricSubalgebra B}
    {x : A} : x ∈ T.comap f ↔ f x ∈ T := by exact Iff.rfl
@[simp] theorem coe_comap (f : BarycentricHom A B) (T : BarycentricSubalgebra B) :
    (T.comap f : Set A) = f ⁻¹' T := by rfl
@[simp] theorem comap_id (S : BarycentricSubalgebra A) : S.comap (BarycentricHom.id A) = S :=
  ext fun _ ↦ Iff.rfl

/-- Preimage is contravariantly functorial under composition of homomorphisms. -/
theorem comap_comp (g : BarycentricHom B C) (f : BarycentricHom A B)
    (U : BarycentricSubalgebra C) :
    U.comap (g.comp f) = (U.comap g).comap f :=
  ext fun _ ↦ Iff.rfl

/-- Monotonicity of `BarycentricSubalgebra.comap`. -/
@[gcongr]
theorem comap_mono (f : BarycentricHom A B) {T₁ T₂ : BarycentricSubalgebra B} (h : T₁ ≤ T₂) :
    T₁.comap f ≤ T₂.comap f :=
  fun _ hx ↦ h hx

/-- Direct image of a subalgebra `S : BarycentricSubalgebra A` under `f : BarycentricHom A B`. -/
def map (f : BarycentricHom A B) (S : BarycentricSubalgebra A) : BarycentricSubalgebra B where
  carrier := f '' S
  op_mem' p _ _ := by
    rintro ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨BarycentricAlgebra.op p x y, S.op_mem p hx hy, f.map_op p x y⟩

@[simp, grind =] theorem mem_map {f : BarycentricHom A B} {S : BarycentricSubalgebra A} {y : B} :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := by exact Iff.rfl
@[simp] theorem coe_map (f : BarycentricHom A B) (S : BarycentricSubalgebra A) :
    (S.map f : Set B) = f '' S := by rfl
@[simp] theorem map_id (S : BarycentricSubalgebra A) : S.map (BarycentricHom.id A) = S :=
  SetLike.coe_injective (Set.image_id _)

/-- Image is covariantly functorial under composition of homomorphisms. -/
theorem map_comp (g : BarycentricHom B C) (f : BarycentricHom A B)
    (S : BarycentricSubalgebra A) :
    S.map (g.comp f) = (S.map f).map g :=
  SetLike.coe_injective (by simp only [coe_map, BarycentricHom.coe_comp, Set.image_comp])

/-- Monotonicity of `BarycentricSubalgebra.map`. -/
@[gcongr]
theorem map_mono (f : BarycentricHom A B) {S₁ S₂ : BarycentricSubalgebra A} (h : S₁ ≤ S₂) :
    S₁.map f ≤ S₂.map f :=
  Set.image_mono h

/-- Galois connection between `BarycentricSubalgebra.map f` and `BarycentricSubalgebra.comap f`. -/
theorem gc_map_comap (f : BarycentricHom A B) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ Set.image_subset_iff

/-- Adjunction equivalence `S.map f ≤ T ↔ S ≤ T.comap f`. -/
theorem map_le_iff_le_comap {f : BarycentricHom A B} {S : BarycentricSubalgebra A}
    {T : BarycentricSubalgebra B} :
    S.map f ≤ T ↔ S ≤ T.comap f :=
  gc_map_comap f S T

@[simp] theorem map_bot (f : BarycentricHom A B) : (⊥ : BarycentricSubalgebra A).map f = ⊥ :=
  (gc_map_comap f).l_bot
@[simp] theorem map_singleton (f : BarycentricHom A B) (x : A) :
    (singleton x).map f = singleton (f x) := SetLike.coe_injective Set.image_singleton

/-- Smallest barycentric subalgebra of `A` containing a subset `S : Set A`. -/
def adjoin (S : Set A) : BarycentricSubalgebra A :=
  sInf {T : BarycentricSubalgebra A | S ⊆ T}

/-- Definitional unfolding of `BarycentricSubalgebra.adjoin`. -/
theorem adjoin_def (S : Set A) : adjoin S = sInf {T : BarycentricSubalgebra A | S ⊆ T} := by rfl

/-- Membership characterization of `BarycentricSubalgebra.adjoin S`. -/
theorem mem_adjoin_iff {S : Set A} {x : A} :
    x ∈ adjoin S ↔ ∀ T : BarycentricSubalgebra A, S ⊆ T → x ∈ T :=
  mem_sInf

/-- Every subset `S` is contained in its generated subalgebra `adjoin S`. -/
@[simp]
theorem subset_adjoin {S : Set A} : S ⊆ (adjoin S : Set A) :=
  fun _ hx ↦ mem_adjoin_iff.2 fun _ hT ↦ hT hx

/-- Universal property `adjoin S ≤ T ↔ S ⊆ T`. -/
@[simp, grind =]
theorem adjoin_le {S : Set A} {T : BarycentricSubalgebra A} : adjoin S ≤ T ↔ S ⊆ T :=
  ⟨Set.Subset.trans subset_adjoin, fun h ↦ sInf_le h⟩

/-- Monotonicity of `BarycentricSubalgebra.adjoin`. -/
@[gcongr]
theorem adjoin_mono {S₁ S₂ : Set A} (h : S₁ ⊆ S₂) : adjoin S₁ ≤ adjoin S₂ :=
  adjoin_le.2 (h.trans subset_adjoin)

variable (A) in
/-- Galois insertion between `BarycentricSubalgebra.adjoin` and `SetLike.coe`. -/
def giAdjoin : GaloisInsertion (@adjoin A _) SetLike.coe where
  choice S _ := adjoin S
  gc _ _ := adjoin_le
  le_l_u _ := subset_adjoin
  choice_eq _ _ := by rfl

@[simp] theorem adjoin_eq (T : BarycentricSubalgebra A) : adjoin (T : Set A) = T :=
  (giAdjoin A).l_u_eq T
@[simp] theorem adjoin_empty : adjoin (∅ : Set A) = ⊥ := (giAdjoin A).gc.l_bot
@[simp] theorem adjoin_univ : adjoin (Set.univ : Set A) = ⊤ := eq_top_iff.2 subset_adjoin
@[simp] theorem adjoin_singleton_eq (x : A) : adjoin ({x} : Set A) = singleton x :=
  le_antisymm (adjoin_le.2 (Set.singleton_subset_iff.2 rfl))
    (fun _ hy ↦ (mem_singleton.1 hy).symm ▸ subset_adjoin (Set.mem_singleton x))

/-- Direct image commutes with `BarycentricSubalgebra.adjoin`. -/
theorem map_adjoin (f : BarycentricHom A B) (S : Set A) :
    (adjoin S).map f = adjoin (f '' S) :=
  le_antisymm
    (map_le_iff_le_comap.2 (adjoin_le.2 (Set.image_subset_iff.1 subset_adjoin)))
    (adjoin_le.2 (Set.image_mono subset_adjoin))

/-- Induction principle for membership in `BarycentricSubalgebra.adjoin S`. -/
@[elab_as_elim]
theorem adjoin_induction {S : Set A} {P : (x : A) → x ∈ adjoin S → Prop}
    (mem : ∀ x (hx : x ∈ S), P x (subset_adjoin hx))
    (op_mem : ∀ q x y (hx : x ∈ adjoin S) (hy : y ∈ adjoin S),
      P x hx → P y hy → P (BarycentricAlgebra.op q x y) (op_mem _ q hx hy))
    {x : A} (hx : x ∈ adjoin S) : P x hx := by
  let T : BarycentricSubalgebra A :=
    { carrier := {y : A | ∃ hy : y ∈ adjoin S, P y hy}
      op_mem' := fun q _ _ ⟨hy, hpy⟩ ⟨hz, hpz⟩ ↦
        ⟨BarycentricSubalgebra.op_mem _ q hy hz, op_mem q _ _ hy hz hpy hpz⟩ }
  exact ((adjoin_le (T := T)).2 (fun y hy ↦ ⟨subset_adjoin hy, mem y hy⟩) hx).2

end Basic
end BarycentricSubalgebra

namespace BarycentricHom

section Subalgebra
variable {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]

/-- The image of `f : BarycentricHom A B` as a `BarycentricSubalgebra B`. -/
def range (f : BarycentricHom A B) : BarycentricSubalgebra B :=
  (⊤ : BarycentricSubalgebra A).map f

@[simp, grind =] theorem mem_range {f : BarycentricHom A B} {y : B} :
    y ∈ f.range ↔ ∃ x : A, f x = y := by simp [range]
@[simp] theorem coe_range (f : BarycentricHom A B) : (f.range : Set B) = Set.range f := by
  ext y; simp

/-- Equalizer subalgebra `{x : A | f x = g x}` of two barycentric homomorphisms `f g : A → B`. -/
def eqLocus (f g : BarycentricHom A B) : BarycentricSubalgebra A where
  carrier := {x : A | f x = g x}
  op_mem' p _ _ hx hy := by
    change f (BarycentricAlgebra.op p _ _) = g (BarycentricAlgebra.op p _ _)
    rw [f.map_op, g.map_op]
    exact congrArg₂ (BarycentricAlgebra.op p) hx hy

@[simp, grind =] theorem mem_eqLocus {f g : BarycentricHom A B} {x : A} :
    x ∈ f.eqLocus g ↔ f x = g x := by exact Iff.rfl
@[simp] theorem eqLocus_same (f : BarycentricHom A B) : f.eqLocus f = ⊤ :=
  BarycentricSubalgebra.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩

/-- Two barycentric homomorphisms `f g : BarycentricHom A B` agreeing on `S` agree on
`BarycentricSubalgebra.adjoin S`. -/
theorem eq_of_eqOn_adjoin {S : Set A} {f g : BarycentricHom A B} (h : Set.EqOn f g S) :
    Set.EqOn f g (BarycentricSubalgebra.adjoin S) :=
  show BarycentricSubalgebra.adjoin S ≤ f.eqLocus g from
    BarycentricSubalgebra.adjoin_le.2 h

/-- Two barycentric homomorphisms `f g : BarycentricHom A B` agree on `S` iff they agree on
`BarycentricSubalgebra.adjoin S`. -/
theorem eqOn_adjoin_iff {S : Set A} {f g : BarycentricHom A B} :
    Set.EqOn f g (BarycentricSubalgebra.adjoin S) ↔ Set.EqOn f g S :=
  ⟨fun h ↦ h.mono BarycentricSubalgebra.subset_adjoin, eq_of_eqOn_adjoin⟩

/-- Two barycentric homomorphisms `f g : BarycentricHom A B` agreeing on `⊤` are equal. -/
theorem eq_of_eqOn_top {f g : BarycentricHom A B}
    (h : Set.EqOn f g (⊤ : BarycentricSubalgebra A)) : f = g :=
  ext fun _ ↦ h trivial

/-- Uniqueness of homomorphisms from a generating set: if `adjoin S = ⊤` and `f, g` agree on `S`,
then `f = g`. -/
theorem eq_of_eqOn_of_adjoin_eq_top {S : Set A} (hs : BarycentricSubalgebra.adjoin S = ⊤)
    {f g : BarycentricHom A B} (h : Set.EqOn f g S) : f = g :=
  eq_of_eqOn_top <| hs ▸ eq_of_eqOn_adjoin h

/-- Two barycentric homomorphisms out of a generated subalgebra `adjoin S` are equal iff they
agree on the generators `S`. -/
theorem adjoin_ext {S : Set A}
    {f g : BarycentricHom (BarycentricSubalgebra.adjoin S) B}
    (h : ∀ x (hx : x ∈ S),
      f ⟨x, BarycentricSubalgebra.subset_adjoin hx⟩ =
        g ⟨x, BarycentricSubalgebra.subset_adjoin hx⟩) :
    f = g := by
  ext ⟨x, hx⟩
  induction hx using BarycentricSubalgebra.adjoin_induction with
  | mem y hy => exact h y hy
  | op_mem q y z hy hz ihy ihz =>
    change f (BarycentricAlgebra.op q ⟨y, hy⟩ ⟨z, hz⟩) =
      g (BarycentricAlgebra.op q ⟨y, hy⟩ ⟨z, hz⟩)
    rw [f.map_op, g.map_op, ihy, ihz]

end Subalgebra
end BarycentricHom

/-! ### 6. Products and Function Algebras -/

namespace Prod

variable {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]

/-- Coordinatewise barycentric algebra structure on `A × B`. -/
instance instBarycentricAlgebra : BarycentricAlgebra (A × B) where
  op p x y := (BarycentricAlgebra.op p x.1 y.1, BarycentricAlgebra.op p x.2 y.2)
  op_self p x := Prod.ext (BarycentricAlgebra.op_self p x.1) (BarycentricAlgebra.op_self p x.2)
  op_symm p x y :=
    Prod.ext (BarycentricAlgebra.op_symm p x.1 y.1) (BarycentricAlgebra.op_symm p x.2 y.2)
  op_assoc p r x y z :=
    Prod.ext (BarycentricAlgebra.op_assoc p r x.1 y.1 z.1)
      (BarycentricAlgebra.op_assoc p r x.2 y.2 z.2)

@[simp, grind =] theorem fst_op (p : Set.Ioo (0 : ℝ) 1) (x y : A × B) :
    (BarycentricAlgebra.op p x y).1 = BarycentricAlgebra.op p x.1 y.1 := by rfl
@[simp, grind =] theorem snd_op (p : Set.Ioo (0 : ℝ) 1) (x y : A × B) :
    (BarycentricAlgebra.op p x y).2 = BarycentricAlgebra.op p x.2 y.2 := by rfl
@[simp, grind =] theorem mk_op_mk (p : Set.Ioo (0 : ℝ) 1) (x₁ y₁ : A) (x₂ y₂ : B) :
    BarycentricAlgebra.op p (x₁, x₂) (y₁, y₂) =
      (BarycentricAlgebra.op p x₁ y₁, BarycentricAlgebra.op p x₂ y₂) := by rfl

/-- The binary Cartesian product of cancellative barycentric algebras is cancellative. -/
instance instIsCancellative [BarycentricAlgebra.IsCancellative A]
    [BarycentricAlgebra.IsCancellative B] :
    BarycentricAlgebra.IsCancellative (A × B) where
  cancel_left h := Prod.ext (BarycentricAlgebra.cancel_left (congrArg Prod.fst h))
    (BarycentricAlgebra.cancel_left (congrArg Prod.snd h))

end Prod

namespace BarycentricHom

section Prod
variable (A B : Type*) [BarycentricAlgebra A] [BarycentricAlgebra B]

/-- First coordinate projection `A × B → A` as a `BarycentricHom`. -/
def fst : BarycentricHom (A × B) A where
  toFun := Prod.fst
  map_op' _ _ _ := by rfl

/-- Second coordinate projection `A × B → B` as a `BarycentricHom`. -/
def snd : BarycentricHom (A × B) B where
  toFun := Prod.snd
  map_op' _ _ _ := by rfl

/-- Definitional unfolding of `BarycentricHom.fst`. -/
theorem fst_def : fst A B = ⟨Prod.fst, fun _ _ _ ↦ rfl⟩ := by rfl

/-- Definitional unfolding of `BarycentricHom.snd`. -/
theorem snd_def : snd A B = ⟨Prod.snd, fun _ _ _ ↦ rfl⟩ := by rfl

variable {A B}

@[simp, grind =] theorem fst_apply (p : A × B) : fst A B p = p.1 := by rfl
@[simp, grind =] theorem snd_apply (p : A × B) : snd A B p = p.2 := by rfl

/-- Product pairing of two barycentric homomorphisms `f : C → A` and `g : C → B`. -/
def prod {C : Type*} [BarycentricAlgebra C] (f : BarycentricHom C A)
    (g : BarycentricHom C B) : BarycentricHom C (A × B) where
  toFun x := (f x, g x)
  map_op' p x y := Prod.ext (f.map_op p x y) (g.map_op p x y)

/-- Definitional unfolding of `BarycentricHom.prod`. -/
theorem prod_def {C : Type*} [BarycentricAlgebra C] (f : BarycentricHom C A)
    (g : BarycentricHom C B) :
    f.prod g = ⟨fun x ↦ (f x, g x),
      fun p x y ↦ Prod.ext (f.map_op p x y) (g.map_op p x y)⟩ := by rfl

@[simp, grind =] theorem prod_apply {C : Type*} [BarycentricAlgebra C] (f : BarycentricHom C A)
    (g : BarycentricHom C B) (x : C) : f.prod g x = (f x, g x) := by rfl
@[simp] theorem fst_comp_prod {C : Type*} [BarycentricAlgebra C] (f : BarycentricHom C A)
    (g : BarycentricHom C B) : (fst A B).comp (f.prod g) = f := ext fun _ ↦ rfl
@[simp] theorem snd_comp_prod {C : Type*} [BarycentricAlgebra C] (f : BarycentricHom C A)
    (g : BarycentricHom C B) : (snd A B).comp (f.prod g) = g := ext fun _ ↦ rfl

end Prod

end BarycentricHom

namespace Pi

variable {ι : Type*} {A : ι → Type*} [∀ i, BarycentricAlgebra (A i)]

/-- Coordinatewise barycentric algebra structure on an indexed product `∀ i, A i`. -/
instance instBarycentricAlgebra : BarycentricAlgebra (∀ i, A i) where
  op p f g i := BarycentricAlgebra.op p (f i) (g i)
  op_self p f := funext fun i ↦ BarycentricAlgebra.op_self p (f i)
  op_symm p f g := funext fun i ↦ BarycentricAlgebra.op_symm p (f i) (g i)
  op_assoc p r f g h := funext fun i ↦ BarycentricAlgebra.op_assoc p r (f i) (g i) (h i)

@[simp, grind =] theorem op_apply (p : Set.Ioo (0 : ℝ) 1) (f g : ∀ i, A i) (i : ι) :
    BarycentricAlgebra.op p f g i = BarycentricAlgebra.op p (f i) (g i) := by rfl

/-- The indexed product of cancellative barycentric algebras is cancellative. -/
instance instIsCancellative [∀ i, BarycentricAlgebra.IsCancellative (A i)] :
    BarycentricAlgebra.IsCancellative (∀ i, A i) where
  cancel_left h := funext fun i ↦ BarycentricAlgebra.cancel_left (congrFun h i)

end Pi

namespace BarycentricHom

section Pi
variable {ι : Type*} (A : ι → Type*) [∀ i, BarycentricAlgebra (A i)]

/-- Coordinate evaluation at `i` as a barycentric homomorphism `(∀ j, A j) → A i`. -/
def eval (i : ι) : BarycentricHom (∀ j, A j) (A i) where
  toFun f := f i
  map_op' _ _ _ := by rfl

/-- Definitional unfolding of `BarycentricHom.eval`. -/
theorem eval_def (i : ι) : eval A i = ⟨fun f ↦ f i, fun _ _ _ ↦ rfl⟩ := by rfl

@[simp, grind =] theorem eval_apply (i : ι) (f : ∀ j, A j) : eval A i f = f i := by rfl

variable {A}

/-- Universal pairing of a family of barycentric homomorphisms `f : ∀ i, BarycentricHom C (A i)`
into `BarycentricHom C (∀ i, A i)`. -/
def pi {C : Type*} [BarycentricAlgebra C] (f : ∀ i, BarycentricHom C (A i)) :
    BarycentricHom C (∀ i, A i) where
  toFun c i := f i c
  map_op' p x y := funext fun i ↦ (f i).map_op p x y

/-- Definitional unfolding of `BarycentricHom.pi`. -/
theorem pi_def {C : Type*} [BarycentricAlgebra C] (f : ∀ i, BarycentricHom C (A i)) :
    pi f = ⟨fun c i ↦ f i c, fun p x y ↦ funext fun i ↦ (f i).map_op p x y⟩ := by rfl

@[simp, grind =] theorem pi_apply {C : Type*} [BarycentricAlgebra C]
    (f : ∀ i, BarycentricHom C (A i)) (c : C) (i : ι) : pi f c i = f i c := by rfl
@[simp] theorem eval_comp_pi {C : Type*} [BarycentricAlgebra C]
    (f : ∀ i, BarycentricHom C (A i)) (i : ι) : (eval A i).comp (pi f) = f i :=
  ext fun _ ↦ rfl

end Pi

end BarycentricHom

namespace BarycentricSubalgebra

section Pi
variable {ι : Type*} {A : ι → Type*} [∀ i, BarycentricAlgebra (A i)]

/-- Indexed product of subalgebras `S i : BarycentricSubalgebra (A i)` restricted to `s : Set ι`. -/
def pi (s : Set ι) (S : ∀ i, BarycentricSubalgebra (A i)) :
    BarycentricSubalgebra (∀ i, A i) where
  carrier := s.pi fun i ↦ (S i : Set (A i))
  op_mem' p _ _ hf hg i hi := (S i).op_mem p (hf i hi) (hg i hi)

@[simp, grind =] theorem mem_pi {s : Set ι} {S : ∀ i, BarycentricSubalgebra (A i)}
    {f : ∀ i, A i} : f ∈ pi s S ↔ ∀ i ∈ s, f i ∈ S i := by exact Iff.rfl
@[simp] theorem coe_pi (s : Set ι) (S : ∀ i, BarycentricSubalgebra (A i)) :
    (pi s S : Set (∀ i, A i)) = s.pi fun i ↦ (S i : Set (A i)) := by rfl

/-- For any type `X` and subalgebra `B : BarycentricSubalgebra A`, functions `X → A` taking
values in `B` form a subalgebra of `X → A`. -/
def piUniv (X : Type*) {A : Type*} [BarycentricAlgebra A] (B : BarycentricSubalgebra A) :
    BarycentricSubalgebra (X → A) where
  carrier := {f : X → A | ∀ x : X, f x ∈ B}
  op_mem' p _ _ hf hg x := B.op_mem p (hf x) (hg x)

/-- Definitional unfolding of `BarycentricSubalgebra.piUniv`. -/
theorem piUniv_def (X : Type*) {A : Type*} [BarycentricAlgebra A]
    (B : BarycentricSubalgebra A) :
    (piUniv X B : Set (X → A)) = {f : X → A | ∀ x : X, f x ∈ B} := by rfl

@[simp, grind =] theorem mem_piUniv (X : Type*) {A : Type*} [BarycentricAlgebra A]
    (B : BarycentricSubalgebra A) {f : X → A} :
    f ∈ piUniv X B ↔ ∀ x : X, f x ∈ B := by exact Iff.rfl

end Pi

end BarycentricSubalgebra

namespace BarycentricHom

section HomAlgebra
variable {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]

/-- Pointwise barycentric algebra structure on `BarycentricHom A B`, whose closure under `op`
follows from the entropic identity `BarycentricAlgebra.op_op_entropic`. -/
instance instBarycentricAlgebra : BarycentricAlgebra (BarycentricHom A B) where
  op p f g :=
    { toFun := fun x ↦ BarycentricAlgebra.op p (f x) (g x)
      map_op' := fun r x y ↦ by rw [f.map_op, g.map_op, BarycentricAlgebra.op_op_entropic] }
  op_self p f := ext fun x ↦ BarycentricAlgebra.op_self p (f x)
  op_symm p f g := ext fun x ↦ BarycentricAlgebra.op_symm p (f x) (g x)
  op_assoc p r f g h := ext fun x ↦ BarycentricAlgebra.op_assoc p r (f x) (g x) (h x)

@[simp, grind =] theorem op_apply (p : Set.Ioo (0 : ℝ) 1) (f g : BarycentricHom A B) (x : A) :
    BarycentricAlgebra.op p f g x = BarycentricAlgebra.op p (f x) (g x) := by rfl

/-- `BarycentricHom A B` is cancellative whenever the codomain `B` is cancellative. -/
instance instIsCancellative [BarycentricAlgebra.IsCancellative B] :
    BarycentricAlgebra.IsCancellative (BarycentricHom A B) where
  cancel_left h := ext fun x ↦ BarycentricAlgebra.cancel_left (DFunLike.congr_fun h x)

variable (A B) in
/-- Subalgebra of `A → B` consisting of all barycentric homomorphisms `A → B`, closed under
pointwise `op` by `BarycentricAlgebra.op_op_entropic`. -/
def homSubalgebra : BarycentricSubalgebra (A → B) where
  carrier := {f : A → B | ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : A),
    f (BarycentricAlgebra.op p x y) = BarycentricAlgebra.op p (f x) (f y)}
  op_mem' p f g hf hg r x y := by
    change BarycentricAlgebra.op p (f (BarycentricAlgebra.op r x y))
        (g (BarycentricAlgebra.op r x y)) =
      BarycentricAlgebra.op r (BarycentricAlgebra.op p (f x) (g x))
        (BarycentricAlgebra.op p (f y) (g y))
    rw [hf r x y, hg r x y, BarycentricAlgebra.op_op_entropic]

variable (A B) in
/-- Definitional unfolding of `BarycentricHom.homSubalgebra`. -/
theorem homSubalgebra_def :
    (homSubalgebra A B : Set (A → B)) =
      {f : A → B | ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : A),
        f (BarycentricAlgebra.op p x y) = BarycentricAlgebra.op p (f x) (f y)} := by rfl

@[simp, grind =] theorem mem_homSubalgebra {f : A → B} :
    f ∈ homSubalgebra A B ↔
      ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : A),
        f (BarycentricAlgebra.op p x y) = BarycentricAlgebra.op p (f x) (f y) := by exact Iff.rfl

/-- Underlying set of `BarycentricHom.homSubalgebra A B` is the image of `BarycentricHom A B`
in `A → B`. -/
theorem coe_homSubalgebra :
    (homSubalgebra A B : Set (A → B)) = Set.range (DFunLike.coe : BarycentricHom A B → A → B) := by
  ext f
  simp only [SetLike.mem_coe, mem_homSubalgebra, Set.mem_range]
  exact ⟨fun hf ↦ ⟨⟨f, hf⟩, rfl⟩, fun ⟨g, hg⟩ p x y ↦ hg ▸ g.map_op p x y⟩

end HomAlgebra
end BarycentricHom

/-! ### 7. Real Modules, Convex Sets, Canonical Instances, and Witnesses -/

namespace BarycentricAlgebra

section OfModule

/-- Any real semimodule (`[AddCommMonoid E] [Module ℝ E]`) carries a barycentric algebra structure
given by `op p u v = (1 - p) • u + p • v`. Kept non-global to avoid diamonds with `Prod` and
`Pi`. -/
@[expose, implicit_reducible]
def ofModule (E : Type*) [AddCommMonoid E] [Module ℝ E] : BarycentricAlgebra E where
  op p u v := (1 - (p : ℝ)) • u + (p : ℝ) • v
  op_self p u := by rw [← add_smul, sub_add_cancel, one_smul]
  op_symm p u v := by simp only [coe_compl, sub_sub_cancel]; exact add_comm _ _
  op_assoc p r u v w := by
    let d := (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ)
    have hd : d ≠ 0 := (dualMul r p).2.1.ne'
    have hc₁ : 1 - ((p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ)) = (1 - (p : ℝ)) * (1 - (r : ℝ)) := by
      ring
    have hc₂ : ((p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ)) *
        (1 - (p : ℝ) / ((r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ))) = (1 - (p : ℝ)) * (r : ℝ) := by
      change ((p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ)) * (1 - (p : ℝ) / d) = (1 - (p : ℝ)) * (r : ℝ)
      calc ((p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ)) * (1 - (p : ℝ) / d)
          = d - (p : ℝ) / d * d := by dsimp [d]; ring
        _ = d - (p : ℝ) := by rw [div_mul_cancel₀ _ hd]
        _ = (1 - (p : ℝ)) * (r : ℝ) := by dsimp [d]; ring
    have hc₃ : ((p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ)) *
        ((p : ℝ) / ((r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ))) = (p : ℝ) := by
      rw [show (p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ) = d by dsimp [d]; ring]
      exact mul_div_cancel₀ _ hd
    simp only [coe_dualMul, coe_divDualMul, smul_add, smul_smul, hc₁, hc₂, hc₃, add_assoc]

@[simp, grind =]
theorem ofModule_op (E : Type*) [AddCommMonoid E] [Module ℝ E]
    (p : Set.Ioo (0 : ℝ) 1) (u v : E) :
    @op E (ofModule E) p u v = (1 - (p : ℝ)) • u + (p : ℝ) • v := by rfl

/-- Every real vector space `[AddCommGroup E] [Module ℝ E]` is cancellative under
`BarycentricAlgebra.ofModule`. -/
theorem isCancellative_ofModule (E : Type*) [AddCommGroup E] [Module ℝ E] :
    @IsCancellative E (ofModule E) :=
  let _ := ofModule E
  ⟨fun {p _ _ _} h ↦ smul_right_injective E p.2.1.ne' (add_left_cancel h)⟩

end OfModule

section CanonicalInstances

/-- Canonical barycentric algebra instance on `ℝ` via `BarycentricAlgebra.ofModule ℝ`. -/
instance instBarycentricAlgebraReal : BarycentricAlgebra ℝ := ofModule ℝ

/-- `ℝ` is a cancellative barycentric algebra. -/
instance instIsCancellativeReal : IsCancellative ℝ := isCancellative_ofModule ℝ

/-- Explicit formula for `BarycentricAlgebra.op` on `ℝ`. -/
@[grind =]
theorem op_real (p : Set.Ioo (0 : ℝ) 1) (x y : ℝ) :
    op p x y = (1 - (p : ℝ)) * x + (p : ℝ) * y := by rfl

/-- Canonical barycentric algebra instance on the closed unit interval `Set.Icc (0 : ℝ) 1`. -/
instance instBarycentricAlgebraUnitInterval : BarycentricAlgebra (Set.Icc (0 : ℝ) 1) where
  op p x y :=
    ⟨(1 - (p : ℝ)) * (x : ℝ) + (p : ℝ) * (y : ℝ),
      convex_Icc (0 : ℝ) 1 x.2 y.2 (sub_nonneg.2 p.2.2.le) p.2.1.le (sub_add_cancel 1 _)⟩
  op_self p x := Subtype.ext (by simpa only [op_real] using op_self p (x : ℝ))
  op_symm p x y := Subtype.ext (by simpa only [op_real] using op_symm p (x : ℝ) (y : ℝ))
  op_assoc p r x y z :=
    Subtype.ext (by simpa only [op_real] using op_assoc p r (x : ℝ) (y : ℝ) (z : ℝ))

@[simp, norm_cast, grind =]
theorem coe_op_unitInterval (p : Set.Ioo (0 : ℝ) 1) (x y : Set.Icc (0 : ℝ) 1) :
    ((op p x y : Set.Icc (0 : ℝ) 1) : ℝ) = (1 - (p : ℝ)) * (x : ℝ) + (p : ℝ) * (y : ℝ) := by rfl

/-- The closed unit interval `Set.Icc (0 : ℝ) 1` is a cancellative barycentric algebra. -/
instance instIsCancellativeUnitInterval : IsCancellative (Set.Icc (0 : ℝ) 1) :=
  IsCancellative.of_injective Subtype.val Subtype.coe_injective
    (fun p x y ↦ by rw [coe_op_unitInterval, op_real])

/-- Canonical inclusion of `Set.Icc (0 : ℝ) 1` into `ℝ` as a `BarycentricHom`. -/
def unitIntervalValHom : BarycentricHom (Set.Icc (0 : ℝ) 1) ℝ where
  toFun := Subtype.val
  map_op' p x y := by rw [coe_op_unitInterval, op_real]

@[simp, grind =]
theorem unitIntervalValHom_apply (x : Set.Icc (0 : ℝ) 1) : unitIntervalValHom x = x.1 := by rfl

/-- Canonical barycentric algebra instance on `EuclideanSpace ℝ (Fin k)` via
`BarycentricAlgebra.ofModule`. -/
instance instBarycentricAlgebraEuclideanSpace (k : ℕ) :
    BarycentricAlgebra (EuclideanSpace ℝ (Fin k)) :=
  ofModule (EuclideanSpace ℝ (Fin k))

/-- `EuclideanSpace ℝ (Fin k)` is a cancellative barycentric algebra. -/
instance instIsCancellativeEuclideanSpace (k : ℕ) :
    IsCancellative (EuclideanSpace ℝ (Fin k)) :=
  isCancellative_ofModule (EuclideanSpace ℝ (Fin k))

end CanonicalInstances

section ModuleConvex

attribute [local instance] BarycentricAlgebra.ofModule

/-- Under `BarycentricAlgebra.ofModule` on a real semimodule `E`, a subset `s : Set E` is closed
under `op` iff `s` is convex over `ℝ`. -/
theorem isSubalgebra_iff_convex {E : Type*} [AddCommMonoid E] [Module ℝ E] (s : Set E) :
    (∀ (p : Set.Ioo (0 : ℝ) 1) {x y : E}, x ∈ s → y ∈ s → op p x y ∈ s) ↔ Convex ℝ s := by
  rw [convex_iff_forall_pos]
  refine ⟨fun hs x hx y hy a b ha hb hab ↦ ?_, fun hc p x y hx hy ↦ ?_⟩
  · have hb1 : b < 1 := by linarith
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    exact hs ⟨b, ⟨hb, hb1⟩⟩ hx hy
  · exact hc hx hy (sub_pos.2 p.2.2) p.2.1 (sub_add_cancel 1 _)

end ModuleConvex

end BarycentricAlgebra

namespace BarycentricSubalgebra

section ModuleConvex

attribute [local instance] BarycentricAlgebra.ofModule

/-- Construct a `BarycentricSubalgebra E` from a convex set `s : Set E` under
`BarycentricAlgebra.ofModule`. -/
def ofConvex {E : Type*} [AddCommMonoid E] [Module ℝ E] (s : Set E) (hs : Convex ℝ s) :
    BarycentricSubalgebra E where
  carrier := s
  op_mem' := (BarycentricAlgebra.isSubalgebra_iff_convex s).2 hs

/-- Definitional unfolding of `BarycentricSubalgebra.ofConvex`. -/
theorem ofConvex_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (s : Set E) (hs : Convex ℝ s) :
    (ofConvex s hs : Set E) = s := by rfl

@[simp, grind =] theorem mem_ofConvex {E : Type*} [AddCommMonoid E] [Module ℝ E] (s : Set E)
    (hs : Convex ℝ s) {x : E} : x ∈ ofConvex s hs ↔ x ∈ s := by exact Iff.rfl

/-- Every barycentric subalgebra of a real semimodule under `BarycentricAlgebra.ofModule` is a
convex set. -/
theorem isConvex_coe {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : BarycentricSubalgebra E) :
    Convex ℝ (S : Set E) :=
  (BarycentricAlgebra.isSubalgebra_iff_convex (S : Set E)).1 fun p _ _ hx hy ↦ S.op_mem p hx hy

/-- Under `BarycentricAlgebra.ofModule`, the barycentric subalgebra generated by `S : Set E` has
underlying set equal to `convexHull ℝ S`. -/
theorem adjoin_eq_convexHull {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Set E) :
    (adjoin S : Set E) = convexHull ℝ S := by
  apply Set.Subset.antisymm
  · exact (adjoin_le (T := ofConvex (convexHull ℝ S) (convex_convexHull ℝ S))).2
      (subset_convexHull ℝ S)
  · exact convexHull_min subset_adjoin (isConvex_coe (adjoin S))

end ModuleConvex

end BarycentricSubalgebra

/-! #### Concrete witnesses and non-cancellativity counterexample -/

namespace BarycentricAlgebra

/-- The closed unit interval `[0, 1]` as a `BarycentricSubalgebra ℝ`. -/
def unitIntervalSubalgebra : BarycentricSubalgebra ℝ :=
  BarycentricSubalgebra.ofConvex (Set.Icc 0 1) (convex_Icc 0 1)

/-- Definitional unfolding of `BarycentricAlgebra.unitIntervalSubalgebra`. -/
theorem unitIntervalSubalgebra_def :
    (unitIntervalSubalgebra : Set ℝ) = Set.Icc 0 1 := by rfl

@[simp, grind =] theorem mem_unitIntervalSubalgebra {x : ℝ} :
    x ∈ unitIntervalSubalgebra ↔ 0 ≤ x ∧ x ≤ 1 := by exact Iff.rfl

/-- On `ℝ`, the subalgebra generated by `{0, 1}` is the closed unit interval `[0, 1]`. -/
theorem adjoin_zero_one_eq_Icc :
    (BarycentricSubalgebra.adjoin {(0 : ℝ), 1} : Set ℝ) = Set.Icc 0 1 := by
  rw [BarycentricSubalgebra.adjoin_eq_convexHull, convexHull_pair, segment_eq_Icc zero_le_one]

/-- On `ℝ`, `⊥ < {1} < unitIntervalSubalgebra < ⊤` (`{1} ≤ I` strictly). -/
private theorem witness_unitIntervalSubalgebra :
    (⊥ : BarycentricSubalgebra ℝ) < BarycentricSubalgebra.singleton 1 ∧
      BarycentricSubalgebra.singleton 1 ≤ unitIntervalSubalgebra ∧
      BarycentricSubalgebra.singleton 1 < unitIntervalSubalgebra ∧
      unitIntervalSubalgebra < ⊤ := by
  have hle : BarycentricSubalgebra.singleton (1 : ℝ) ≤ unitIntervalSubalgebra := by
    intro x hx
    rw [BarycentricSubalgebra.mem_singleton] at hx
    rw [hx]
    exact ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, hle, lt_of_le_of_ne hle ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hmem : (1 : ℝ) ∈ (⊥ : BarycentricSubalgebra ℝ) :=
      h ▸ BarycentricSubalgebra.mem_singleton.2 rfl
    exact BarycentricSubalgebra.notMem_bot 1 hmem
  · intro h
    have hmem : (0 : ℝ) ∈ BarycentricSubalgebra.singleton (1 : ℝ) :=
      h ▸ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ unitIntervalSubalgebra)
    have h01 : (0 : ℝ) = 1 := BarycentricSubalgebra.mem_singleton.1 hmem
    norm_num at h01
  · refine lt_of_le_of_ne le_top fun h ↦ ?_
    have hmem : (2 : ℝ) ∈ unitIntervalSubalgebra := h.symm ▸ trivial
    have h2 : (2 : ℝ) ≤ 1 := hmem.2
    norm_num at h2

/-- On `Set.Icc (0 : ℝ) 1`, `{1}` is a proper nonempty subalgebra (`⊥ < {1} < ⊤`). -/
private theorem witness_singleton_Icc :
    (⊥ : BarycentricSubalgebra (Set.Icc (0 : ℝ) 1)) < BarycentricSubalgebra.singleton 1 ∧
      BarycentricSubalgebra.singleton (1 : Set.Icc (0 : ℝ) 1) < ⊤ := by
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, lt_of_le_of_ne le_top fun h ↦ ?_⟩
  · have hmem : (1 : Set.Icc (0 : ℝ) 1) ∈ (⊥ : BarycentricSubalgebra (Set.Icc (0 : ℝ) 1)) :=
      h ▸ BarycentricSubalgebra.mem_singleton.2 rfl
    exact BarycentricSubalgebra.notMem_bot 1 hmem
  · have hmem : (0 : Set.Icc (0 : ℝ) 1) ∈ BarycentricSubalgebra.singleton (1 : Set.Icc (0 : ℝ) 1) :=
      h.symm ▸ trivial
    have h01 : ((0 : Set.Icc (0 : ℝ) 1) : ℝ) = ((1 : Set.Icc (0 : ℝ) 1) : ℝ) :=
      congrArg Subtype.val (BarycentricSubalgebra.mem_singleton.1 hmem)
    norm_num at h01

/-- On `Set.Icc (0 : ℝ) 1`, the subalgebra generated by `{0, 1}` is `⊤`. -/
theorem adjoin_zero_one_Icc :
    BarycentricSubalgebra.adjoin {(0 : Set.Icc (0 : ℝ) 1), 1} = ⊤ := by
  apply eq_top_iff.2
  intro x _
  rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
  · rw [show x = 0 from Subtype.ext hx0.symm]
    exact BarycentricSubalgebra.subset_adjoin (Set.mem_insert _ _)
  · rcases eq_or_lt_of_le x.2.2 with hx1 | hx1
    · rw [show x = 1 from Subtype.ext hx1]
      exact BarycentricSubalgebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · let p : Set.Ioo (0 : ℝ) 1 := ⟨x.1, hx0, hx1⟩
      have hop : op p (0 : Set.Icc (0 : ℝ) 1) 1 = x := by
        apply Subtype.ext
        simp only [coe_op_unitInterval, Set.Icc.coe_zero, mul_zero, Set.Icc.coe_one, mul_one,
          zero_add]
        rfl
      rw [← hop]
      exact BarycentricSubalgebra.op_mem _ p
        (BarycentricSubalgebra.subset_adjoin (Set.mem_insert _ _))
        (BarycentricSubalgebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Two barycentric homomorphisms from `Set.Icc (0 : ℝ) 1` agreeing at `0` and `1` are equal. -/
theorem eq_of_eq_zero_one_Icc {B : Type*} [BarycentricAlgebra B]
    {f g : BarycentricHom (Set.Icc (0 : ℝ) 1) B} (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := by
  refine BarycentricHom.eq_of_eqOn_of_adjoin_eq_top adjoin_zero_one_Icc ?_
  intro x hx
  rcases hx with rfl | hx
  · exact h0
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact h1

/-- Join-semilattice barycentric algebra on `Bool` given by `op _ x y = x || y`. -/
@[implicit_reducible]
def boolOr : BarycentricAlgebra Bool where
  op _ x y := x || y
  op_self _ x := Bool.or_self x
  op_symm _ x y := Bool.or_comm x y
  op_assoc _ _ x y z := Bool.or_assoc x y z

@[simp, grind =] theorem boolOr_op (p : Set.Ioo (0 : ℝ) 1) (x y : Bool) :
    @op Bool boolOr p x y = (x || y) := by rfl

/-- `BarycentricAlgebra.boolOr` is not cancellative: `true || false = true || true` while
`false ≠ true`. -/
theorem not_isCancellative_boolOr : ¬ @IsCancellative Bool boolOr := by
  intro hc
  let p : Set.Ioo (0 : ℝ) 1 := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  have heq : @op Bool boolOr p true false = @op Bool boolOr p true true := by rfl
  have hft : false = true := @IsCancellative.cancel_left Bool boolOr hc p true false true heq
  cases hft

/-- Positive witness of a nontrivial cancellative barycentric algebra (`ℝ`). -/
theorem exists_nontrivial_isCancellative :
    ∃ (A : Type) (inst : BarycentricAlgebra A), Nontrivial A ∧ @IsCancellative A inst :=
  ⟨ℝ, instBarycentricAlgebraReal, inferInstance, instIsCancellativeReal⟩

/-- Negative witness of a nontrivial non-cancellative barycentric algebra (`Bool` with `||`). -/
theorem exists_nontrivial_not_isCancellative :
    ∃ (A : Type) (inst : BarycentricAlgebra A), Nontrivial A ∧ ¬ @IsCancellative A inst :=
  ⟨Bool, boolOr, inferInstance, not_isCancellative_boolOr⟩

end BarycentricAlgebra

end PaperLib
