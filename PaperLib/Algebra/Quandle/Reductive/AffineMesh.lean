module

public import PaperLib.Algebra.Quandle.Reductive.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Tactic.Abel

/-!
# $2$-Reductive Quandle Closure Properties, Alexander Criterion, and Affine Meshes

Building on `PaperLib.Algebra.Quandle.Reductive.Basic` and `PaperLib.Algebra.Quandle.Basic`,
this module develops closure of $2$-reductivity under subshelves and subracks, connected collapse
(`Rack.IsConnected` + `PaperLib.Rack.IsTwoReductive` implies `Subsingleton`), the exact
$(1 - t)^2 \cdot M = 0$ Alexander quandle criterion and $n \mid 4$ dihedral classification, and the
affine mesh structure and classification theorem of
Jedlička–Pilitowska–Stanovský–Zamojska-Dzienio (`PaperLib.Quandle.AffineMesh`,
`PaperLib.Quandle.AffineMesh.Carrier`, and `PaperLib.Quandle.isTwoReductive_iff_equiv_affineMesh`)
under standard Lean axioms.

## Main definitions

- `PaperLib.Quandle.AffineMesh`, `PaperLib.Quandle.AffineMesh.Carrier`,
  `PaperLib.Quandle.AffineMesh.RawCarrier`, `PaperLib.Quandle.AffineMesh.RawCarrier.instRack`,
  `PaperLib.Quandle.AffineMesh.RawCarrier.toQuandle`,
  `PaperLib.Quandle.AffineMesh.Carrier.instQuandle`: affine meshes `(I, A, c)` with diagonal
  vanishing `c j j = 0` and fiber generation, raw shift carriers, and their canonical rack and
  quandle structures.
- `PaperLib.Quandle.AffineMesh.shift`, `PaperLib.Quandle.AffineMesh.shiftHom`,
  `PaperLib.Quandle.AffineMesh.shiftAddSubgroup`, `PaperLib.Quandle.AffineMesh.shiftSubgroup`,
  `PaperLib.Quandle.AffineMesh.innerAutSubgroupEquiv`: fiberwise shift automorphisms and the
  canonical identification of the inner automorphism subgroup with the shift subgroup.
- `PaperLib.Quandle.OrbitIndex`, `PaperLib.Quandle.orbitRep`,
  `PaperLib.Quandle.TwoReductiveFiber`, `PaperLib.Quandle.innerAutElem`,
  `PaperLib.Quandle.toAffineMesh`, `PaperLib.Quandle.affineMeshEquiv`: canonical affine mesh
  constructed from `Inn(Q)`-orbits and quotient groups `Inn(Q) / Stab(q_i)`.
- `PaperLib.Quandle.AffineMesh.trivialMesh`, `PaperLib.Quandle.AffineMesh.dihedralFourMesh`,
  `PaperLib.Quandle.AffineMesh.nonInvolutoryFourMesh`: explicit affine mesh realizations of trivial
  quandles, `Dihedral 4`, and a 4-element non-involutory $2$-reductive quandle.

## Main results

- `PaperLib.Rack.IsTwoReductive.subrack`, `PaperLib.Rack.IsTwoReductive.subshelf`,
  `PaperLib.Quandle.IsTwoReductive.subsingleton_of_isConnected`,
  `PaperLib.Quandle.IsTwoReductive.isTrivial_and_natCard_eq_one_of_isConnected`,
  `PaperLib.Quandle.isTwoReductive_alexander_iff`,
  `PaperLib.Quandle.isTwoReductive_dihedral_iff`: closure under subracks/subshelves, connected
  collapse, the Alexander criterion `(1 - t)^2 • m = 0`, and the dihedral criterion `n ∣ 4`.
- `PaperLib.Quandle.AffineMesh.RawCarrier.isTwoReductive`,
  `PaperLib.Quandle.AffineMesh.RawCarrier.idempotent_iff`,
  `PaperLib.Quandle.AffineMesh.isTwoReductive`,
  `PaperLib.Quandle.AffineMesh.innerAut_eq_shiftHom`,
  `PaperLib.Quandle.AffineMesh.orbitRel_iff_fst_eq`: $2$-reductivity of raw shift carriers and
  affine meshes, necessity of diagonal vanishing for idempotence, inner automorphism shift
  identification, and exact identification of `Inn`-orbits with fibers `{j} × A j`.
- `PaperLib.Quandle.isTwoReductive_iff_equiv_affineMesh`,
  `PaperLib.Quandle.isTwoReductive_iff_exists_affineMesh`: full classification theorem for
  $2$-reductive quandles via affine meshes.
- `PaperLib.Quandle.AffineMesh.not_isInvolutory_nonInvolutoryFourMesh`,
  `PaperLib.Quandle.AffineMesh.exists_nontrivial_isTwoReductive_not_isInvolutory`: explicit witness
  that $2$-reductive quandles need not be involutory.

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

rack, quandle, 2-reductive quandle, Alexander quandle, dihedral quandle, affine mesh
-/

public section

open scoped Quandles IsMulCommutative

namespace PaperLib

/-! ### Closure Properties, Connected Collapse, and Alexander Criterion -/

namespace Rack

open _root_.Rack

/-- $2$-reductivity passes to subracks of a $2$-reductive rack. -/
theorem IsTwoReductive.subrack {R : Type*} [Rack R] (h : IsTwoReductive R) (U : Subrack R) :
    IsTwoReductive U :=
  fun x y z u ↦ Subtype.ext (h x.1 y.1 z.1 u.1)

/-- The $2$-reductive equational law passes to any subshelf `U : Subshelf S` of a shelf `S`. -/
theorem IsTwoReductive.subshelf {S : Type*} [Shelf S]
    (h : ∀ x y z u : S, (z ◃ y) ◃ x = (u ◃ y) ◃ x) (U : Subshelf S) :
    ∀ x y z u : U, (z ◃ y) ◃ x = (u ◃ y) ◃ x :=
  fun x y z u ↦ Subtype.ext (h x.1 y.1 z.1 u.1)

end Rack

namespace Quandle

open _root_.Quandle

section CollapseAndAlexander

/-- Every connected $2$-reductive quandle is a subsingleton (hence has cardinality `1` and is
trivial). -/
theorem IsTwoReductive.subsingleton_of_isConnected {Q : Type*} [Quandle Q]
    (hred : Rack.IsTwoReductive Q) (hconn : Rack.IsConnected Q) : Subsingleton Q := by
  have _ := isTwoReductive_iff_isMulCommutative_innerAutSubgroup.mp hred
  have htriv : Shelf.IsTrivial Q := by
    intro x y
    obtain ⟨⟨g, hg⟩, hxy⟩ := (Rack.isConnected_iff.mp hconn).2 x y
    have hconj : Rack.innerAut y = Rack.innerAut x := by
      have hg' : g * Rack.innerAut x * g⁻¹ = Rack.innerAut x := by
        have hmul : g * Rack.innerAut x = Rack.innerAut x * g :=
          congrArg Subtype.val
            (mul_comm' (⟨g, hg⟩ : Rack.innerAutSubgroup Q)
              ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩)
        rw [hmul, mul_assoc, mul_inv_cancel, mul_one]
      have hg_act : g * Rack.innerAut x * g⁻¹ = Rack.innerAut (g x) := Rack.conj_innerAut g x
      have hgx : g x = y := hxy
      rw [← hgx, ← hg_act, hg']
    have hev := DFunLike.congr_fun hconj y
    simpa only [Rack.innerAut_apply, Quandle.fix] using hev.symm
  exact ((Rack.isConnected_trivial_iff (X := Q)).mp
    (hconn.of_surjective ⟨Shelf.Trivial.ofVal, fun {a b} ↦
      congrArg Shelf.Trivial.ofVal (htriv a b)⟩ (fun u ↦ ⟨u.val, rfl⟩))).2

/-- Every connected $2$-reductive quandle is trivial and satisfies `Nat.card Q = 1`. -/
theorem IsTwoReductive.isTrivial_and_natCard_eq_one_of_isConnected {Q : Type*} [Quandle Q]
    (hred : Rack.IsTwoReductive Q) (hconn : Rack.IsConnected Q) :
    Shelf.IsTrivial Q ∧ Nat.card Q = 1 := by
  have _ : Subsingleton Q := IsTwoReductive.subsingleton_of_isConnected hred hconn
  have _ : Nonempty Q := (Rack.isConnected_iff.mp hconn).1
  exact ⟨fun x y ↦ Subsingleton.elim _ _, Nat.card_unique⟩

/-- For an arbitrary associative unital ring `R`, a unit `t : Rˣ`, and a left `R`-module `M`,
the Alexander quandle `Quandle.Alexander R M t` is $2$-reductive iff `(1 - (t : R)) ^ 2 • m = 0`
for all `m : M`. -/
theorem isTwoReductive_alexander_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (t : Rˣ) :
    Rack.IsTwoReductive (Alexander R M t) ↔ ∀ m : M, (1 - (t : R)) ^ 2 • m = 0 := by
  rw [isTwoReductive_iff_act_act_eq]
  have hexpand (x y z : M) :
      (t : R) • x + (1 - (t : R)) • ((t : R) • y + (1 - (t : R)) • z) -
        ((t : R) • x + (1 - (t : R)) • y) =
      (1 - (t : R)) ^ 2 • (z - y) := by
    have hmul_sub : (1 - (t : R)) * (1 - (t : R)) = (1 - (t : R)) - (1 - (t : R)) * (t : R) := by
      rw [mul_sub, mul_one]
    have hl : (1 - (t : R)) * (t : R) - (1 - (t : R)) = -((1 - (t : R)) ^ 2) := by
      rw [sq, hmul_sub]
      abel
    rw [smul_add, ← mul_smul, ← mul_smul, ← sq]
    calc (t : R) • x + (((1 - (t : R)) * (t : R)) • y + (1 - (t : R)) ^ 2 • z) -
          ((t : R) • x + (1 - (t : R)) • y)
        = (((1 - (t : R)) * (t : R)) • y - (1 - (t : R)) • y) + (1 - (t : R)) ^ 2 • z := by abel
      _ = ((1 - (t : R)) * (t : R) - (1 - (t : R))) • y + (1 - (t : R)) ^ 2 • z := by
          rw [← sub_smul ((1 - (t : R)) * (t : R)) (1 - (t : R)) y]
      _ = (-((1 - (t : R)) ^ 2)) • y + (1 - (t : R)) ^ 2 • z := by rw [hl]
      _ = (1 - (t : R)) ^ 2 • (z - y) := by rw [neg_smul, smul_sub]; abel
  refine ⟨fun h m ↦ ?_, fun h x y z ↦ ?_⟩
  · have hm :=
      congrArg Alexander.val (h (Alexander.ofVal 0) (Alexander.ofVal 0) (Alexander.ofVal m))
    simp only [Alexander.act_eq, Alexander.val_ofVal] at hm
    have hdiff := sub_eq_zero.mpr hm
    rw [hexpand 0 0 m, sub_zero] at hdiff
    exact hdiff
  · ext
    simp only [Alexander.act_eq, Alexander.val_ofVal]
    apply sub_eq_zero.mp
    rw [hexpand x.val y.val z.val]
    exact h (z.val - y.val)

/-- For `n : ℕ`, the dihedral quandle `Quandle.Dihedral n` is $2$-reductive iff `n ∣ 4`. -/
theorem isTwoReductive_dihedral_iff (n : ℕ) :
    Rack.IsTwoReductive (Dihedral n) ↔ n ∣ 4 := by
  rw [← Rack.isTwoReductive_congr (alexanderZModNegOneEquivDihedral n),
    isTwoReductive_alexander_iff]
  refine ⟨fun h ↦ ?_, fun hdvd m ↦ ?_⟩
  · have h1 := h (1 : ZMod n)
    have h4 : ((4 : ℤ) : ZMod n) = 0 := by
      simpa only [Units.val_neg, Units.val_one, sub_neg_eq_add, one_add_one_eq_two,
        show (2 : ZMod n) ^ 2 = ((4 : ℤ) : ZMod n) by norm_num, smul_eq_mul, mul_one] using h1
    exact Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 4 n).mp h4)
  · have h4 : ((4 : ℤ) : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd 4 n).mpr (Int.ofNat_dvd.mpr hdvd)
    simp only [Units.val_neg, Units.val_one, sub_neg_eq_add, one_add_one_eq_two,
      show (2 : ZMod n) ^ 2 = ((4 : ℤ) : ZMod n) by norm_num, smul_eq_mul, h4, zero_mul]

end CollapseAndAlexander

/-! ### Affine Meshes -/

/-- An **affine mesh** consists of an index type `I`, a family `A : I → Type*` of additive
abelian groups, and shift constants `c i j : A j` satisfying diagonal normalization `c j j = 0`
and generation `AddSubgroup.closure (Set.range (fun i ↦ c i j)) = ⊤` for all `j : I`. -/
structure AffineMesh (I : Type*) (A : I → Type*) [∀ i, AddCommGroup (A i)] where
  /-- Shift matrix `c i j ∈ A j` for `i, j : I`. -/
  c : I → ∀ j : I, A j
  /-- Diagonal normalization `c j j = 0` for idempotence. -/
  c_diag : ∀ j : I, c j j = 0
  /-- Generation of each fiber group `A j` by `{c i j | i : I}`. -/
  closure_c_eq_top : ∀ j : I, AddSubgroup.closure (Set.range fun i : I ↦ c i j) = ⊤

namespace AffineMesh

section RawAndCarrier

/-- Raw disjoint-union carrier `Σ i : I, A i` equipped with shift operations
`(i, a) ◃ (j, b) = (j, b + c i j)` and `(i, a) ◃⁻¹ (j, b) = (j, b - c i j)`, without assuming
diagonal vanishing or generation. -/
@[ext] structure RawCarrier {I : Type*} (A : I → Type*) (c : I → ∀ j : I, A j) where
  /-- First coordinate (fiber index `i : I`). -/
  fst : I
  /-- Second coordinate (fiber element `a : A fst`). -/
  snd : A fst

namespace RawCarrier

variable {I : Type*} {A : I → Type*}

/-- Constructs an element of `RawCarrier A c` from `(i, a)`. -/
@[expose] def mkPair {c : I → ∀ j : I, A j} (i : I) (a : A i) : RawCarrier A c := ⟨i, a⟩

/-- First coordinate of `mkPair i a`. -/
@[simp, grind =] theorem fst_mkPair {c : I → ∀ j : I, A j} (i : I) (a : A i) :
    (mkPair i a : RawCarrier A c).fst = i := rfl

/-- Second coordinate of `mkPair i a`. -/
@[simp, grind =] theorem snd_mkPair {c : I → ∀ j : I, A j} (i : I) (a : A i) :
    (mkPair i a : RawCarrier A c).snd = a := rfl

private theorem snd_eq_of_mk_eq {c : I → ∀ j : I, A j} {j : I} {a b : A j}
    (h : (⟨j, a⟩ : RawCarrier A c) = ⟨j, b⟩) : a = b := by
  cases h
  rfl

variable [∀ i, AddCommGroup (A i)] {c : I → ∀ j : I, A j}

/-- `RawCarrier A c` is nonempty iff `I` is nonempty. -/
theorem nonempty_iff : Nonempty (RawCarrier A c) ↔ Nonempty I :=
  ⟨fun ⟨x⟩ ↦ ⟨x.fst⟩, fun ⟨i⟩ ↦ ⟨⟨i, 0⟩⟩⟩

/-- Canonical `Rack` structure on `RawCarrier A c` for arbitrary shifts `c i j : A j`. -/
instance instRack : Rack (RawCarrier A c) where
  act x y := ⟨y.fst, y.snd + c x.fst y.fst⟩
  invAct x y := ⟨y.fst, y.snd - c x.fst y.fst⟩
  self_distrib {x y z} := by
    change RawCarrier.mk z.fst (z.snd + c y.fst z.fst + c x.fst z.fst) =
      RawCarrier.mk z.fst (z.snd + c x.fst z.fst + c y.fst z.fst)
    congr 1
    exact add_right_comm z.snd (c y.fst z.fst) (c x.fst z.fst)
  left_inv x y := by
    change RawCarrier.mk y.fst (y.snd + c x.fst y.fst - c x.fst y.fst) = y
    simp only [add_sub_cancel_right]
  right_inv x y := by
    change RawCarrier.mk y.fst (y.snd - c x.fst y.fst + c x.fst y.fst) = y
    simp only [sub_add_cancel]

/-- Forward rack action on `RawCarrier A c`. -/
@[simp, grind =] theorem act_eq (x y : RawCarrier A c) :
    x ◃ y = ⟨y.fst, y.snd + c x.fst y.fst⟩ := rfl

/-- Inverse rack action on `RawCarrier A c`. -/
@[simp, grind =] theorem invAct_eq (x y : RawCarrier A c) :
    x ◃⁻¹ y = ⟨y.fst, y.snd - c x.fst y.fst⟩ := rfl

/-- Every `RawCarrier A c` is $2$-reductive. -/
theorem isTwoReductive : Rack.IsTwoReductive (RawCarrier A c) := fun _ _ _ _ ↦ rfl

/-- Idempotence `∀ x : RawCarrier A c, x ◃ x = x` holds iff `c j j = 0` for every `j : I`. -/
theorem idempotent_iff :
    (∀ x : RawCarrier A c, x ◃ x = x) ↔ ∀ j : I, c j j = 0 := by
  refine ⟨fun h j ↦ ?_, fun h x ↦ ?_⟩
  · have hsnd : (0 : A j) + c j j = 0 := snd_eq_of_mk_eq (h ⟨j, (0 : A j)⟩)
    rwa [zero_add] at hsnd
  · change RawCarrier.mk x.fst (x.snd + c x.fst x.fst) = x
    rw [h x.fst, add_zero]

/-- Conditional `Quandle` structure on `RawCarrier A c` when `c j j = 0` for all `j : I`. -/
@[instance_reducible]
def toQuandle (hdiag : ∀ j : I, c j j = 0) : _root_.Quandle (RawCarrier A c) :=
  { instRack with fix := idempotent_iff.mpr hdiag _ }

end RawCarrier

/-- The affine mesh carrier `M.Carrier` associated to an affine mesh `M : AffineMesh I A`, with
underlying set `Σ i : I, A i`. -/
@[ext] structure Carrier {I : Type*} {A : I → Type*} [∀ i, AddCommGroup (A i)]
    (M : AffineMesh I A) where
  /-- Fiber index `fst : I`. -/
  fst : I
  /-- Element `snd : A fst` of the `fst`-fiber. -/
  snd : A fst

variable {I : Type*} {A : I → Type*} [∀ i, AddCommGroup (A i)] (M : AffineMesh I A)

/-- Constructs an element of `M.Carrier` from `(i, a)`. -/
@[expose] def mkPair (i : I) (a : A i) : M.Carrier := ⟨i, a⟩

/-- First coordinate of `M.mkPair i a`. -/
@[simp, grind =] theorem fst_mkPair (i : I) (a : A i) :
    (M.mkPair i a).fst = i := rfl

/-- Second coordinate of `M.mkPair i a`. -/
@[simp, grind =] theorem snd_mkPair (i : I) (a : A i) :
    (M.mkPair i a).snd = a := rfl

private theorem carrier_snd_eq_of_mk_eq {M : AffineMesh I A} {i : I} {a b : A i}
    (h : (⟨i, a⟩ : M.Carrier) = ⟨i, b⟩) : a = b := by
  cases h
  rfl

/-- Equality of second coordinates in the same fiber yields equality in `M.Carrier`. -/
theorem carrier_mk_eq_of_snd_eq {M : AffineMesh I A} {i : I} {a b : A i}
    (h : a = b) : (⟨i, a⟩ : M.Carrier) = ⟨i, b⟩ :=
  congrArg (Carrier.mk i) h

/-- Canonical equivalence between `M.Carrier` and `RawCarrier A M.c`. -/
def equivRaw : M.Carrier ≃ RawCarrier A M.c where
  toFun x := ⟨x.fst, x.snd⟩
  invFun y := ⟨y.fst, y.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `M.Carrier` is nonempty iff `I` is nonempty. -/
theorem nonempty_iff : Nonempty M.Carrier ↔ Nonempty I :=
  ⟨fun ⟨x⟩ ↦ ⟨x.fst⟩, fun ⟨i⟩ ↦ ⟨⟨i, 0⟩⟩⟩

/-- Canonical `Nonempty` instance when `Nonempty I`. -/
instance instNonempty [Nonempty I] : Nonempty M.Carrier :=
  (nonempty_iff M).mpr inferInstance

/-- Canonical `Inhabited` instance when `Inhabited I`. -/
instance instInhabited [Inhabited I] : Inhabited M.Carrier :=
  ⟨⟨default, 0⟩⟩

/-- `M.Carrier` is finite when `I` and each fiber `A i` are finite. -/
instance instFinite [Finite I] [∀ i, Finite (A i)] : Finite M.Carrier :=
  Finite.of_equiv (Σ i : I, A i) ⟨fun x ↦ ⟨x.fst, x.snd⟩, fun p ↦ ⟨p.1, p.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `Fintype` instance when `I` and each fiber `A i` carry `Fintype`. -/
instance instFintype [Fintype I] [∀ i, Fintype (A i)] : Fintype M.Carrier :=
  Fintype.ofEquiv (Σ i : I, A i) ⟨fun x ↦ ⟨x.fst, x.snd⟩, fun p ↦ ⟨p.1, p.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `Quandle` structure on `M.Carrier` for every `M : AffineMesh I A`. -/
instance Carrier.instQuandle : _root_.Quandle M.Carrier where
  act x y := ⟨y.fst, y.snd + M.c x.fst y.fst⟩
  invAct x y := ⟨y.fst, y.snd - M.c x.fst y.fst⟩
  self_distrib {x y z} := carrier_mk_eq_of_snd_eq
    (add_right_comm z.snd (M.c y.fst z.fst) (M.c x.fst z.fst))
  left_inv x y := carrier_mk_eq_of_snd_eq (add_sub_cancel_right y.snd (M.c x.fst y.fst))
  right_inv x y := carrier_mk_eq_of_snd_eq (sub_add_cancel y.snd (M.c x.fst y.fst))
  fix {x} := carrier_mk_eq_of_snd_eq (by rw [M.c_diag x.fst, add_zero])

/-- Forward quandle operation on `M.Carrier`: `(i, a) ◃ (j, b) = (j, b + M.c i j)`. -/
@[simp, grind =] theorem act_eq (x y : M.Carrier) :
    x ◃ y = ⟨y.fst, y.snd + M.c x.fst y.fst⟩ := rfl

/-- Inverse quandle operation on `M.Carrier`: `(i, a) ◃⁻¹ (j, b) = (j, b - M.c i j)`. -/
@[simp, grind =] theorem invAct_eq (x y : M.Carrier) :
    x ◃⁻¹ y = ⟨y.fst, y.snd - M.c x.fst y.fst⟩ := rfl

/-- Integer-iterated action on `M.Carrier`:
`Rack.powAct n (i, a) (j, b) = (j, b + n • M.c i j)`. -/
theorem powAct_eq (n : ℤ) (x y : M.Carrier) :
    Rack.powAct n x y = ⟨y.fst, y.snd + n • M.c x.fst y.fst⟩ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, Rack.powAct_add, Rack.powAct_one, ih, act_eq]
    apply carrier_mk_eq_of_snd_eq
    simp only [add_smul, one_smul]
    abel
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, Rack.powAct_add, Rack.powAct_neg_one, ih, invAct_eq]
    apply carrier_mk_eq_of_snd_eq
    simp only [add_smul, neg_smul, one_smul]
    abel

/-- Every affine mesh quandle `M.Carrier` is $2$-reductive. -/
theorem isTwoReductive : Rack.IsTwoReductive M.Carrier := fun _ _ _ _ ↦ rfl

/-- Fiberwise shift automorphism `shift M v : M.Carrier ≃◃ M.Carrier` attached to a vector
`v : ∀ j : I, A j`. -/
def shift (v : ∀ j : I, A j) : M.Carrier ≃◃ M.Carrier where
  toFun x := ⟨x.fst, x.snd + v x.fst⟩
  invFun y := ⟨y.fst, y.snd - v y.fst⟩
  left_inv _ := by simp only [add_sub_cancel_right]
  right_inv _ := by simp only [sub_add_cancel]
  map_act' {x y} := carrier_mk_eq_of_snd_eq
    (add_right_comm y.snd (M.c x.fst y.fst) (v y.fst))

/-- Evaluation of `AffineMesh.shift M v`. -/
@[simp, grind =] theorem shift_apply (v : ∀ j : I, A j) (x : M.Carrier) :
    shift M v x = ⟨x.fst, x.snd + v x.fst⟩ := by rfl

/-- Evaluation of `(AffineMesh.shift M v).symm`. -/
@[simp, grind =] theorem shift_symm_apply (v : ∀ j : I, A j)
    (y : M.Carrier) : (shift M v).symm y = ⟨y.fst, y.snd - v y.fst⟩ := by rfl

/-- Shift map as an injective group homomorphism
`Multiplicative (∀ j : I, A j) →* (M.Carrier ≃◃ M.Carrier)`. -/
def shiftHom :
    Multiplicative (∀ j : I, A j) →* (M.Carrier ≃◃ M.Carrier) where
  toFun v := shift M v.toAdd
  map_one' := ShelfEquiv.ext fun x ↦ by simp
  map_mul' u v := ShelfEquiv.ext fun x ↦ by
    simp only [ShelfEquiv.mul_apply, shift_apply, toAdd_mul, Pi.add_apply]
    exact carrier_mk_eq_of_snd_eq (by abel)

/-- Evaluation of `AffineMesh.shiftHom M`. -/
@[simp, grind =] theorem shiftHom_apply (v : Multiplicative (∀ j : I, A j)) :
    shiftHom M v = shift M v.toAdd := by rfl

/-- `AffineMesh.shiftHom M` is injective. -/
theorem shiftHom_injective : Function.Injective (shiftHom M) := by
  intro u v huv
  apply Multiplicative.toAdd.injective
  ext j
  have hev := DFunLike.congr_fun huv ⟨j, (0 : A j)⟩
  have hsnd : (0 : A j) + u.toAdd j = (0 : A j) + v.toAdd j :=
    carrier_snd_eq_of_mk_eq hev
  simpa only [zero_add] using hsnd

/-- Each elementary inner automorphism `Rack.innerAut ⟨i, a⟩` of `M.Carrier` equals
`shiftHom M (Multiplicative.ofAdd fun j ↦ M.c i j)`. -/
theorem innerAut_eq_shiftHom (i : I) (a : A i) :
    Rack.innerAut (⟨i, a⟩ : M.Carrier) =
      shiftHom M (Multiplicative.ofAdd fun j ↦ M.c i j) := by
  ext y <;> rfl

/-- Additive subgroup of `∀ j : I, A j` generated by the shift column vectors
`{fun j ↦ M.c i j | i : I}`. -/
def shiftAddSubgroup : AddSubgroup (∀ j : I, A j) :=
  AddSubgroup.closure (Set.range fun i : I ↦ fun j : I ↦ M.c i j)

/-- Multiplicative subgroup of `Multiplicative (∀ j : I, A j)` corresponding to
`shiftAddSubgroup M`. -/
def shiftSubgroup : Subgroup (Multiplicative (∀ j : I, A j)) :=
  Subgroup.closure (Set.range fun i : I ↦ Multiplicative.ofAdd fun j : I ↦ M.c i j)

/-- Membership in `shiftSubgroup M` iff `v.toAdd ∈ shiftAddSubgroup M`. -/
theorem mem_shiftSubgroup_iff (v : Multiplicative (∀ j : I, A j)) :
    v ∈ M.shiftSubgroup ↔ v.toAdd ∈ M.shiftAddSubgroup := by
  have hpre : (Multiplicative.toAdd ⁻¹' Set.range fun i : I ↦ fun j : I ↦ M.c i j) =
      Set.range fun i : I ↦ Multiplicative.ofAdd fun j : I ↦ M.c i j := by
    ext f
    simp only [Set.mem_preimage, Set.mem_range]
    exact exists_congr fun i ↦
      ⟨fun h ↦ Multiplicative.toAdd.injective (by simpa using h),
        fun h ↦ by simpa using congrArg Multiplicative.toAdd h⟩
  have hsub : M.shiftSubgroup =
      (M.shiftAddSubgroup).toSubgroup := by
    rw [shiftSubgroup, shiftAddSubgroup, AddSubgroup.toSubgroup_closure, hpre]
  rw [hsub]
  rfl

/-- Image of `shiftSubgroup M` under `shiftHom M` equals `Rack.innerAutSubgroup M.Carrier`. -/
theorem map_shiftSubgroup_eq_innerAutSubgroup :
    (shiftSubgroup M).map (shiftHom M) = Rack.innerAutSubgroup M.Carrier := by
  rw [shiftSubgroup, MonoidHom.map_closure, Rack.innerAutSubgroup_def]
  congr 1
  ext α
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, 0⟩, by rw [innerAut_eq_shiftHom, hi]⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  refine ⟨x.fst, ?_⟩
  rw [← hx, ← innerAut_eq_shiftHom M x.fst x.snd]

/-- Canonical group isomorphism identifying `Rack.innerAutSubgroup M.Carrier` with the subgroup
`shiftSubgroup M ≤ Multiplicative (∀ j : I, A j)` generated by
`{Multiplicative.ofAdd (fun j ↦ M.c i j) | i : I}`. -/
noncomputable def innerAutSubgroupEquiv :
    Rack.innerAutSubgroup M.Carrier ≃* shiftSubgroup M :=
  MulEquiv.symm <|
    (Subgroup.equivMapOfInjective (shiftSubgroup M) (shiftHom M) (shiftHom_injective M)).trans
      (MulEquiv.subgroupCongr (map_shiftSubgroup_eq_innerAutSubgroup M))

/-- Evaluation of `(innerAutSubgroupEquiv M).symm` on an element `v : shiftSubgroup M`. -/
@[simp, grind =] theorem innerAutSubgroupEquiv_symm_apply
    (v : shiftSubgroup M) :
    ((innerAutSubgroupEquiv M).symm v : M.Carrier ≃◃ M.Carrier) = shiftHom M v.1 := by rfl

/-- Projecting `shiftAddSubgroup M` onto the `j`-th coordinate yields all of `A j`. -/
theorem map_evalAddMonoidHom_shiftAddSubgroup (j : I) :
    (shiftAddSubgroup M).map (Pi.evalAddMonoidHom A j) = ⊤ := by
  rw [shiftAddSubgroup, AddMonoidHom.map_closure]
  have himg : Pi.evalAddMonoidHom A j '' Set.range (fun i : I ↦ fun k : I ↦ M.c i k) =
      Set.range (fun i : I ↦ M.c i j) := by
    ext a
    simp
  rw [himg, M.closure_c_eq_top j]

/-- Two elements `x, y : M.Carrier` lie in the same `Rack.innerAutSubgroup M.Carrier`-orbit iff
`x.fst = y.fst` (i.e., the inner orbits are precisely the fibers `{j} × A j`). -/
theorem orbitRel_iff_fst_eq (x y : M.Carrier) :
    MulAction.orbitRel (Rack.innerAutSubgroup M.Carrier) M.Carrier x y ↔ x.fst = y.fst := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hfst ↦ ?_⟩
  · have hmem : (g : M.Carrier ≃◃ M.Carrier) ∈ (shiftSubgroup M).map (shiftHom M) := by
      rw [map_shiftSubgroup_eq_innerAutSubgroup]
      exact g.2
    obtain ⟨v, _, hv⟩ := hmem
    have hgx : g • y = shiftHom M v y := by
      change g.1 y = shiftHom M v y
      rw [hv]
    rw [hg] at hgx
    simpa only [shiftHom_apply, shift_apply] using congrArg Carrier.fst hgx
  · rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    dsimp only at hfst
    subst hfst
    have hmem : a - b ∈ (shiftAddSubgroup M).map (Pi.evalAddMonoidHom A i) := by
      rw [map_evalAddMonoidHom_shiftAddSubgroup]
      trivial
    obtain ⟨v, hv, hvi⟩ := hmem
    have hgj : shiftHom M (Multiplicative.ofAdd v) ∈ Rack.innerAutSubgroup M.Carrier := by
      rw [← map_shiftSubgroup_eq_innerAutSubgroup]
      exact ⟨Multiplicative.ofAdd v, (mem_shiftSubgroup_iff M _).mpr hv, rfl⟩
    refine ⟨⟨shiftHom M (Multiplicative.ofAdd v), hgj⟩, ?_⟩
    change shift M v ⟨i, b⟩ = ⟨i, a⟩
    apply carrier_mk_eq_of_snd_eq
    have hvi' : v i = a - b := hvi
    rw [hvi']
    abel

end RawAndCarrier

end AffineMesh

/-! ### Classification Theorem for $2$-Reductive Quandles -/

section Classification

universe u

variable (Q : Type u) [Quandle Q]

/-- Orbit quotient `I = Q / Inn(Q)` for the affine mesh associated to a $2$-reductive quandle
`Q`. -/
abbrev OrbitIndex := MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q

/-- Chosen orbit basepoint `q_i ∈ i` in each `Inn(Q)`-orbit `i : OrbitIndex Q`. -/
noncomputable def orbitRep (i : OrbitIndex Q) : Q := Quot.out i

/-- The orbit class of `orbitRep Q i` equals `i`. -/
theorem orbitRep_mk_orbitRel (i : OrbitIndex Q) :
    Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) (orbitRep Q i) = i :=
  Quotient.out_eq i

/-- Additive quotient group `Additive (Inn(Q) ⧸ Stab(q_i))` forming the `i`-th fiber of the
canonical affine mesh of a $2$-reductive quandle `Q`. -/
abbrev TwoReductiveFiber (i : OrbitIndex Q) : Type u :=
  Additive (Rack.innerAutSubgroup Q ⧸ MulAction.stabilizer (Rack.innerAutSubgroup Q) (orbitRep Q i))

/-- Elementary inner automorphism `Rack.innerAut x` packaged as an element of
`Rack.innerAutSubgroup Q`. -/
def innerAutElem (x : Q) : Rack.innerAutSubgroup Q :=
  ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩

/-- Canonical affine mesh constructed from a $2$-reductive quandle `Q`. -/
noncomputable def toAffineMesh (h : Rack.IsTwoReductive Q) :
    @AffineMesh (OrbitIndex Q) (TwoReductiveFiber Q)
      (fun _ ↦ have _ := isTwoReductive_iff_isMulCommutative_innerAutSubgroup.mp h
        inferInstance) :=
  have _ := isTwoReductive_iff_isMulCommutative_innerAutSubgroup.mp h
  { c := fun i j ↦ Additive.ofMul
      (QuotientGroup.mk' (MulAction.stabilizer (Rack.innerAutSubgroup Q) (orbitRep Q j))
        (innerAutElem Q (orbitRep Q i)))
    c_diag := fun j ↦ by
      apply Additive.toMul.injective
      rw [toMul_ofMul, toMul_zero, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      change Rack.innerAut (orbitRep Q j) (orbitRep Q j) = orbitRep Q j
      simp
    closure_c_eq_top := fun j ↦ by
      let S := MulAction.stabilizer (Rack.innerAutSubgroup Q) (orbitRep Q j)
      let π : Rack.innerAutSubgroup Q →* Rack.innerAutSubgroup Q ⧸ S := QuotientGroup.mk' S
      have hgen : Subgroup.closure
          (Set.range fun i : OrbitIndex Q ↦ innerAutElem Q (orbitRep Q i)) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨g, hg⟩ _
        have hg_mem : g ∈ Subgroup.map (Rack.innerAutSubgroup Q).subtype
            (Subgroup.closure
              (Set.range fun i : OrbitIndex Q ↦ innerAutElem Q (orbitRep Q i))) := by
          rw [MonoidHom.map_closure]
          have hrange : (Rack.innerAutSubgroup Q).subtype ''
              Set.range (fun i : OrbitIndex Q ↦ innerAutElem Q (orbitRep Q i)) =
              Set.range (Rack.innerAut : Q → Q ≃◃ Q) := by
            ext α
            refine ⟨?_, ?_⟩
            · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
              exact ⟨orbitRep Q i, rfl⟩
            · rintro ⟨x, rfl⟩
              let i : OrbitIndex Q :=
                Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x
              have horb : MulAction.orbitRel (Rack.innerAutSubgroup Q) Q (orbitRep Q i) x :=
                Quotient.exact (orbitRep_mk_orbitRel Q i)
              obtain ⟨⟨k, hk⟩, hkx⟩ :=
                (MulAction.orbitRel_apply (G := Rack.innerAutSubgroup Q) (α := Q)).mp horb
              have hkx' : k x = orbitRep Q i := hkx
              have hk_eq : k * Rack.innerAut x * k⁻¹ = Rack.innerAut (orbitRep Q i) := by
                rw [Rack.conj_innerAut k x, hkx']
              have hcomm : k * Rack.innerAut x = Rack.innerAut x * k :=
                congrArg Subtype.val
                  (mul_comm' (⟨k, hk⟩ : Rack.innerAutSubgroup Q)
                    ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩)
              have hinner_eq : Rack.innerAut x = Rack.innerAut (orbitRep Q i) := by
                rw [← hk_eq, hcomm, mul_assoc, mul_inv_cancel, mul_one]
              exact ⟨innerAutElem Q (orbitRep Q i), ⟨i, rfl⟩, hinner_eq.symm⟩
          rw [hrange, ← Rack.innerAutSubgroup_def]
          exact hg
        obtain ⟨y, hy, hy_eq⟩ := hg_mem
        have hy' : y = ⟨g, hg⟩ := Subtype.ext hy_eq
        rwa [← hy']
      have hmap : Subgroup.map π
          (Subgroup.closure (Set.range fun i : OrbitIndex Q ↦ innerAutElem Q (orbitRep Q i))) =
          ⊤ := by
        rw [hgen, Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective S)]
      have himg : Subgroup.closure (Set.range fun i : OrbitIndex Q ↦
          QuotientGroup.mk' S (innerAutElem Q (orbitRep Q i))) = ⊤ := by
        rw [← hmap, MonoidHom.map_closure, ← Set.range_comp]
        rfl
      have hadd : (Subgroup.closure (Set.range fun i : OrbitIndex Q ↦
          QuotientGroup.mk' S (innerAutElem Q (orbitRep Q i)))).toAddSubgroup =
          AddSubgroup.closure (Set.range fun i : OrbitIndex Q ↦
            Additive.ofMul (QuotientGroup.mk' S (innerAutElem Q (orbitRep Q i)))) := by
        rw [Subgroup.toAddSubgroup_closure]
        congr 1
      rw [← hadd, himg]
      rfl }

/-- Canonical quandle isomorphism `(toAffineMesh Q h).Carrier ≃◃ Q` for any $2$-reductive
quandle `Q`. -/
noncomputable def affineMeshEquiv (h : Rack.IsTwoReductive Q) :
    @AffineMesh.Carrier (OrbitIndex Q) (TwoReductiveFiber Q)
      (fun _ ↦ have _ := isTwoReductive_iff_isMulCommutative_innerAutSubgroup.mp h
        inferInstance)
      (toAffineMesh Q h) ≃◃ Q :=
  have _ := isTwoReductive_iff_isMulCommutative_innerAutSubgroup.mp h
  let φ (x : (toAffineMesh Q h).Carrier) : Q :=
    Quotient.liftOn' x.snd.toMul (fun g ↦ g • orbitRep Q x.fst) fun g₁ g₂ hrel ↦ by
      have hmem : g₁⁻¹ * g₂ ∈ MulAction.stabilizer (Rack.innerAutSubgroup Q) (orbitRep Q x.fst) :=
        QuotientGroup.leftRel_apply.mp hrel
      change (g₁⁻¹ * g₂) • orbitRep Q x.fst = orbitRep Q x.fst at hmem
      calc g₁ • orbitRep Q x.fst
          = g₁ • ((g₁⁻¹ * g₂) • orbitRep Q x.fst) := by rw [hmem]
        _ = (g₁ * (g₁⁻¹ * g₂)) • orbitRep Q x.fst := (mul_smul _ _ _).symm
        _ = g₂ • orbitRep Q x.fst := by rw [mul_inv_cancel_left]
  have hφ_eval (i : OrbitIndex Q) (g : Rack.innerAutSubgroup Q) :
      φ ⟨i, Additive.ofMul (QuotientGroup.mk g)⟩ = g • orbitRep Q i := rfl
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have hf : x.fst = y.fst := by
        have horb_x : MulAction.orbitRel (Rack.innerAutSubgroup Q) Q (φ x) (orbitRep Q x.fst) := by
          rcases x with ⟨i, a⟩
          obtain ⟨g, hg⟩ := Quotient.exists_rep a.toMul
          have ha' : a = Additive.ofMul (QuotientGroup.mk g) := Additive.toMul.injective hg.symm
          rw [ha', hφ_eval]
          exact ⟨g, rfl⟩
        have horb_y : MulAction.orbitRel (Rack.innerAutSubgroup Q) Q (φ y) (orbitRep Q y.fst) := by
          rcases y with ⟨j, b⟩
          obtain ⟨g, hg⟩ := Quotient.exists_rep b.toMul
          have hb' : b = Additive.ofMul (QuotientGroup.mk g) := Additive.toMul.injective hg.symm
          rw [hb', hφ_eval]
          exact ⟨g, rfl⟩
        have horb : MulAction.orbitRel (Rack.innerAutSubgroup Q) Q
            (orbitRep Q x.fst) (orbitRep Q y.fst) :=
          (MulAction.orbitRel _ _).trans ((MulAction.orbitRel _ _).symm horb_x)
            (hxy ▸ horb_y)
        rw [← orbitRep_mk_orbitRel Q x.fst, ← orbitRep_mk_orbitRel Q y.fst]
        exact Quotient.sound horb
      rcases x with ⟨i, a⟩
      rcases y with ⟨j, b⟩
      dsimp only at hf hxy ⊢
      subst hf
      congr 1
      obtain ⟨g₁, hg₁⟩ := Quotient.exists_rep a.toMul
      obtain ⟨g₂, hg₂⟩ := Quotient.exists_rep b.toMul
      have ha' : a = Additive.ofMul (QuotientGroup.mk g₁) := Additive.toMul.injective hg₁.symm
      have hb' : b = Additive.ofMul (QuotientGroup.mk g₂) := Additive.toMul.injective hg₂.symm
      rw [ha', hb']
      congr 1
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      change (g₁⁻¹ * g₂) • orbitRep Q i = orbitRep Q i
      have hgeq : g₁ • orbitRep Q i = g₂ • orbitRep Q i := by
        simpa only [ha', hb', hφ_eval] using hxy
      rw [mul_smul, ← hgeq, inv_smul_smul]
    · let j : OrbitIndex Q := Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) y
      have horb : MulAction.orbitRel (Rack.innerAutSubgroup Q) Q (orbitRep Q j) y :=
        Quotient.exact (orbitRep_mk_orbitRel Q j)
      obtain ⟨g, hg⟩ :=
        (MulAction.orbitRel_apply (G := Rack.innerAutSubgroup Q) (α := Q)).mp horb
      refine ⟨⟨j, Additive.ofMul (QuotientGroup.mk g⁻¹)⟩, ?_⟩
      rw [hφ_eval, ← hg, inv_smul_smul]
  let hφ_hom : (toAffineMesh Q h).Carrier →◃ Q :=
    { toFun := φ
      map_act' := fun {x y} ↦ by
        rcases x with ⟨i, a⟩
        rcases y with ⟨j, b⟩
        obtain ⟨g, hg⟩ := Quotient.exists_rep a.toMul
        obtain ⟨k, hk⟩ := Quotient.exists_rep b.toMul
        have ha' : a = Additive.ofMul (QuotientGroup.mk g) := Additive.toMul.injective hg.symm
        have hb' : b = Additive.ofMul (QuotientGroup.mk k) := Additive.toMul.injective hk.symm
        have hact_mesh : (⟨i, a⟩ : (toAffineMesh Q h).Carrier) ◃ ⟨j, b⟩ =
            ⟨j, Additive.ofMul (QuotientGroup.mk (k * innerAutElem Q (orbitRep Q i)))⟩ := by
          change AffineMesh.Carrier.mk j (b + (toAffineMesh Q h).c i j) = _
          congr 1
          rw [hb']
          apply Additive.toMul.injective
          rfl
        have hcomm : k * innerAutElem Q (orbitRep Q i) = innerAutElem Q (orbitRep Q i) * k :=
          mul_comm' k (innerAutElem Q (orbitRep Q i))
        have hconj : g.1 * Rack.innerAut (orbitRep Q i) * g.1⁻¹ =
            Rack.innerAut (g • orbitRep Q i) := Rack.conj_innerAut g.1 (orbitRep Q i)
        have hgcomm : g.1 * Rack.innerAut (orbitRep Q i) = Rack.innerAut (orbitRep Q i) * g.1 :=
          congrArg Subtype.val (mul_comm' g (innerAutElem Q (orbitRep Q i)))
        have hL_eq : Rack.innerAut (g • orbitRep Q i) = Rack.innerAut (orbitRep Q i) := by
          rw [← hconj, hgcomm, mul_assoc, mul_inv_cancel, mul_one]
        calc φ (⟨i, a⟩ ◃ ⟨j, b⟩)
            = φ ⟨j, Additive.ofMul (QuotientGroup.mk (k * innerAutElem Q (orbitRep Q i)))⟩ := by
                rw [hact_mesh]
          _ = (k * innerAutElem Q (orbitRep Q i)) • orbitRep Q j := hφ_eval _ _
          _ = (innerAutElem Q (orbitRep Q i) * k) • orbitRep Q j := by rw [hcomm]
          _ = innerAutElem Q (orbitRep Q i) • (k • orbitRep Q j) := mul_smul _ _ _
          _ = Rack.innerAut (orbitRep Q i) (k • orbitRep Q j) := rfl
          _ = Rack.innerAut (g • orbitRep Q i) (k • orbitRep Q j) := by rw [hL_eq]
          _ = (g • orbitRep Q i) ◃ (k • orbitRep Q j) := rfl
          _ = φ ⟨i, a⟩ ◃ φ ⟨j, b⟩ := by rw [ha', hb', hφ_eval, hφ_eval] }
  ShelfEquiv.ofBijective hφ_hom hφ_bij

/-- Classification theorem of Jedlička--Pilitowska--Stanovský--Zamojska-Dzienio:
a quandle `Q` is $2$-reductive iff `Inn(Q)` is abelian iff `Q` is isomorphic to the affine mesh
quandle `M.Carrier` of some affine mesh `M`. -/
theorem isTwoReductive_iff_equiv_affineMesh :
    Rack.IsTwoReductive Q ↔
      IsMulCommutative (Rack.innerAutSubgroup Q) ∧
        ∃ (I : Type u) (A : I → Type u) (_ : ∀ i, AddCommGroup (A i)) (M : AffineMesh I A),
          Nonempty (Q ≃◃ M.Carrier) := by
  refine ⟨fun h ↦ ⟨isTwoReductive_iff_isMulCommutative_innerAutSubgroup.mp h, ?_⟩,
    fun ⟨_, ⟨_, _, _, M, ⟨e⟩⟩⟩ ↦ (Rack.isTwoReductive_congr e).mpr M.isTwoReductive⟩
  have _ := isTwoReductive_iff_isMulCommutative_innerAutSubgroup.mp h
  exact ⟨OrbitIndex Q, TwoReductiveFiber Q, inferInstance, toAffineMesh Q h,
    ⟨(affineMeshEquiv Q h).symm⟩⟩

/-- Equivalence characterization without the intermediate `IsMulCommutative` clause:
a quandle `Q` is $2$-reductive iff it is isomorphic to an affine mesh quandle `M.Carrier`. -/
theorem isTwoReductive_iff_exists_affineMesh :
    Rack.IsTwoReductive Q ↔
      ∃ (I : Type u) (A : I → Type u) (_ : ∀ i, AddCommGroup (A i)) (M : AffineMesh I A),
        Nonempty (Q ≃◃ M.Carrier) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, _, M, ⟨e⟩⟩ ↦ (Rack.isTwoReductive_congr e).mpr M.isTwoReductive⟩
  have _ := isTwoReductive_iff_isMulCommutative_innerAutSubgroup.mp h
  exact ⟨OrbitIndex Q, TwoReductiveFiber Q, inferInstance, toAffineMesh Q h,
    ⟨(affineMeshEquiv Q h).symm⟩⟩

end Classification

/-! ### Explicit Affine Mesh Models and Non-Involutory Witness -/

namespace AffineMesh

/-- Trivial quandle `Shelf.Trivial X` realized as an affine mesh over `I = X` with trivial
fiber groups `ZMod 1` and zero shifts. -/
def trivialMesh (X : Type*) : AffineMesh X (fun _ ↦ ZMod 1) where
  c _ _ := 0
  c_diag _ := rfl
  closure_c_eq_top _ := Subsingleton.elim _ _

/-- Canonical isomorphism `(trivialMesh X).Carrier ≃◃ Shelf.Trivial X`. -/
def trivialMeshEquiv (X : Type*) : (trivialMesh X).Carrier ≃◃ Shelf.Trivial X where
  toFun p := Shelf.Trivial.ofVal p.fst
  invFun x := ⟨x.val, 0⟩
  left_inv p := by
    rcases p with ⟨i, a⟩
    exact congrArg (Carrier.mk i) (Subsingleton.elim 0 a)
  right_inv _ := rfl
  map_act' := rfl

/-- Four-element dihedral quandle `Dihedral 4` realized as an affine mesh over `Fin 2` with
fibers `ZMod 2` and off-diagonal shift `1`. -/
def dihedralFourMesh : AffineMesh (Fin 2) (fun _ ↦ ZMod 2) where
  c i j := if i = j then 0 else 1
  c_diag j := by simp
  closure_c_eq_top j := by
    rw [eq_top_iff]
    intro x _
    fin_cases j <;> fin_cases x
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure ⟨(1 : Fin 2), rfl⟩
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure ⟨(0 : Fin 2), rfl⟩

/-- Explicit quandle isomorphism `dihedralFourMesh.Carrier ≃◃ Dihedral 4`. -/
def dihedralFourMeshEquiv : dihedralFourMesh.Carrier ≃◃ Dihedral 4 where
  toFun p := Dihedral.ofZMod ((p.fst.val : ZMod 4) + 2 * (p.snd.val : ZMod 4))
  invFun x :=
    if x.toZMod.val % 2 = 0 then ⟨(0 : Fin 2), ((x.toZMod.val / 2 : ℕ) : ZMod 2)⟩
    else ⟨(1 : Fin 2), (((x.toZMod.val - 1) / 2 : ℕ) : ZMod 2)⟩
  left_inv p := by
    rcases p with ⟨i, a⟩
    fin_cases i <;> fin_cases a
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv x := by
    fin_cases x <;> rfl
  map_act' {x y} := by
    rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> rfl

/-- Fiber type `ZMod 3` at index `0` and `ZMod 1` at index `1`. -/
@[expose] def nonInvolutoryFiber (i : Fin 2) : Type :=
  match i.1 with
  | 0 => ZMod 3
  | _ => ZMod 1

/-- Additive commutative group instance on `nonInvolutoryFiber i`. -/
instance instAddCommGroupNonInvolutoryFiber (i : Fin 2) : AddCommGroup (nonInvolutoryFiber i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup (ZMod 3))
  | ⟨_ + 1, _⟩ => inferInstanceAs (AddCommGroup (ZMod 1))

/-- Shift matrix for `nonInvolutoryFourMesh`, with unique nonzero entry `c 1 0 = 1 : ZMod 3`. -/
def nonInvolutoryShift (i j : Fin 2) : nonInvolutoryFiber j :=
  match j with
  | ⟨0, _⟩ => if i = 0 then (0 : ZMod 3) else (1 : ZMod 3)
  | ⟨_ + 1, _⟩ => (0 : ZMod 1)

/-- Explicit 4-element non-involutory affine mesh on `Fin 2` with fibers `A 0 = ZMod 3`,
`A 1 = ZMod 1`, and unique nonzero shift `c 1 0 = 1 ∈ ZMod 3`. -/
def nonInvolutoryFourMesh : AffineMesh (Fin 2) nonInvolutoryFiber where
  c := nonInvolutoryShift
  c_diag j := match j with
    | ⟨0, _⟩ => rfl
    | ⟨_ + 1, _⟩ => rfl
  closure_c_eq_top j := by
    rcases j with ⟨_ | k, hk⟩
    · rw [eq_top_iff]
      intro x _
      have h1 : (1 : ZMod 3) ∈ AddSubgroup.closure
          (Set.range fun i : Fin 2 ↦ nonInvolutoryShift i ⟨0, hk⟩) :=
        AddSubgroup.subset_closure ⟨1, rfl⟩
      change x ∈ (AddSubgroup.closure
          (Set.range fun i : Fin 2 ↦ nonInvolutoryShift i ⟨0, hk⟩) : AddSubgroup (ZMod 3))
      change ZMod 3 at x
      fin_cases x
      · exact AddSubgroup.zero_mem _
      · exact h1
      · change ((1 : ZMod 3) + 1) ∈ AddSubgroup.closure
            (Set.range fun i : Fin 2 ↦ nonInvolutoryShift i ⟨0, hk⟩)
        exact AddSubgroup.add_mem _ h1 h1
    · rw [eq_top_iff]
      intro x _
      change x ∈ (AddSubgroup.closure
          (Set.range fun i : Fin 2 ↦ nonInvolutoryShift i ⟨k + 1, hk⟩) : AddSubgroup (ZMod 1))
      change ZMod 1 at x
      have hx0 : x = (0 : ZMod 1) := Subsingleton.elim x 0
      rw [hx0]
      exact AddSubgroup.zero_mem _

/-- `nonInvolutoryFourMesh.Carrier` is nontrivial, $2$-reductive, and not involutory (an
element of fiber `1` induces a 3-cycle on fiber `0`). -/
theorem not_isInvolutory_nonInvolutoryFourMesh :
    ¬ Rack.IsInvolutory nonInvolutoryFourMesh.Carrier := by
  intro h
  have h00 : nonInvolutoryFourMesh.mkPair (1 : Fin 2) (0 : ZMod 1) ◃
      (nonInvolutoryFourMesh.mkPair (1 : Fin 2) (0 : ZMod 1) ◃
        nonInvolutoryFourMesh.mkPair (0 : Fin 2) (0 : ZMod 3)) =
      nonInvolutoryFourMesh.mkPair (0 : Fin 2) (0 : ZMod 3) :=
    h _ _
  have h00' : (⟨(0 : Fin 2), (0 : ZMod 3) + (1 : ZMod 3) + (1 : ZMod 3)⟩ :
      nonInvolutoryFourMesh.Carrier) = ⟨(0 : Fin 2), (0 : ZMod 3)⟩ := h00
  have hsnd : ((0 : ZMod 3) + (1 : ZMod 3) + (1 : ZMod 3)) = (0 : ZMod 3) :=
    carrier_snd_eq_of_mk_eq (i := (0 : Fin 2)) h00'
  exact absurd hsnd (by decide)

/-- Witness that $2$-reductive quandles need not be involutory. -/
theorem exists_nontrivial_isTwoReductive_not_isInvolutory :
    ∃ (Q : Type) (_ : _root_.Quandle Q) (_ : Nontrivial Q),
      Rack.IsTwoReductive Q ∧ ¬ Rack.IsInvolutory Q := by
  have hne : Nontrivial nonInvolutoryFourMesh.Carrier :=
    ⟨⟨nonInvolutoryFourMesh.mkPair (0 : Fin 2) (0 : ZMod 3),
      nonInvolutoryFourMesh.mkPair (1 : Fin 2) (0 : ZMod 1),
      by intro h; exact absurd (congrArg Carrier.fst h) (by decide)⟩⟩
  exact ⟨nonInvolutoryFourMesh.Carrier, inferInstance, hne,
    nonInvolutoryFourMesh.isTwoReductive, not_isInvolutory_nonInvolutoryFourMesh⟩

end AffineMesh

end Quandle

end PaperLib

end
