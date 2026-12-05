module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import PaperLib.Algebra.Lie.QuasiDerivation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Block Lie Algebras $\mathcal{B}_R(q)$

This module defines the family of infinite-dimensional $\mathbb{Z}^2$-graded Block Lie algebras
$\mathcal{B}_R(q)$ over an arbitrary commutative ring $R$ with parameter $q \in R$ (Block,
*Trans. Amer. Math. Soc.* 89 (1958), 421–449; Xu, *J. Algebra* 224 (2000), 23–58), and establishes
their foundational structure over commutative rings and characteristic-zero fields:

1. **Carrier, basis, and Lie algebra structure (`LieAlgebra.Block`, `LieAlgebra.Block.basisL`,
   `LieAlgebra.Block.basis`, `LieAlgebra.Block.lie_basisL`)**:
   Realized as finitely supported $R$-linear combinations on $\mathbb{Z} \times \mathbb{Z}$ with
   basis $\{L_{m,i} \mid (m, i) \in \mathbb{Z}^2\}$ and Lie bracket
   $$[L_{m,i}, L_{n,j}] = \big(n(i+q) - m(j+q)\big) L_{m+n, i+j},$$
   together with coordinate extraction (`coord`), linear and bilinear universal properties
   (`mkLinear`, `mkBilin`, `ext_basisL`, `ext_basisL₂`), non-abelianness over any nontrivial
   commutative ring (`exists_lie_ne_zero`), the involution Lie isomorphism
   $\mathcal{B}_R(q) \simeq_{\mathrm{Lie}} \mathcal{B}_R(-q)$ (`blockNegLieEquiv`, sending
   $L_{m,i} \mapsto L_{-m,-i}$), centrality of $L_{0, -q_0}$ for $q_0 \in \mathbb{Z}$
   (`ad_basisL_zero_neg_eq_zero`), and vanishing of the $(0, -n_0)$-coordinate of every bracket
   whenever $2q = n_0 \in \mathbb{Z}$ (`coord_lie_zero_neg_two_eq_zero`).
2. **Center, center-valued endomorphisms, and derived subalgebra over characteristic-zero fields**:
   Over a field $K$ of characteristic zero, the center $Z(\mathcal{B}_K(q))$ equals the
   one-dimensional span $\langle L_{0, -q} \rangle$ when $q \in \mathbb{Z}$
   (`center_eq_span_of_int`) and vanishes when $q \notin \mathbb{Z}$ (`center_eq_bot_of_not_int`),
   forcing $\mathrm{Ann}^Q(\mathcal{B}_K(q)) = \bot$ when $q \notin \mathbb{Z}$
   (`annQ_eq_bot_of_not_int`). Every basis vector $L_{m,i}$ with $(m, i + 2q) \neq (0, 0)$ is a
   single Lie bracket (`exists_lie_eq_basisL_of_ne`), complementing
   `coord_lie_zero_neg_two_eq_zero` (which holds over any commutative ring $R$).

All declarations in this module rely only on standard Lean axioms.
-/

public section

namespace LieAlgebra

/-- The Block Lie algebra $\mathcal{B}_R(q)$ over a commutative ring `R` at parameter `q : R`,
realized as finitely supported formal `R`-linear combinations on $\mathbb{Z} \times \mathbb{Z}$. -/
@[ext]
structure Block (R : Type*) [CommRing R] (q : R) where
  /-- Underlying finitely supported coordinate function `(m, i) ↦ toFinsupp (m, i)`. -/
  toFinsupp : (ℤ × ℤ) →₀ R

namespace Block

section Ring

variable {R : Type*} [CommRing R] {q : R}

noncomputable instance instZero : Zero (Block R q) := ⟨⟨0⟩⟩

noncomputable instance instAdd : Add (Block R q) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

noncomputable instance instNeg : Neg (Block R q) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩

noncomputable instance instSub : Sub (Block R q) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩

noncomputable instance instNSMul : SMul ℕ (Block R q) := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

noncomputable instance instZSMul : SMul ℤ (Block R q) := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

noncomputable instance instSMul : SMul R (Block R q) := ⟨fun r x ↦ ⟨r • x.toFinsupp⟩⟩

noncomputable instance instInhabited : Inhabited (Block R q) := ⟨0⟩

@[simp] theorem toFinsupp_zero : (0 : Block R q).toFinsupp = 0 := by rfl

@[simp] theorem toFinsupp_add (x y : Block R q) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by rfl

@[simp] theorem toFinsupp_neg (x : Block R q) : (-x).toFinsupp = -x.toFinsupp := by rfl

@[simp] theorem toFinsupp_sub (x y : Block R q) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by rfl

@[simp] theorem toFinsupp_nsmul (n : ℕ) (x : Block R q) :
    (n • x).toFinsupp = n • x.toFinsupp := by rfl

@[simp] theorem toFinsupp_zsmul (n : ℤ) (x : Block R q) :
    (n • x).toFinsupp = n • x.toFinsupp := by rfl

@[simp] theorem toFinsupp_smul (r : R) (x : Block R q) :
    (r • x).toFinsupp = r • x.toFinsupp := by rfl

/-- Construct an element of `Block R q` from a finitely supported function on `ℤ × ℤ`. -/
@[expose]
def ofFinsupp (f : (ℤ × ℤ) →₀ R) : Block R q := ⟨f⟩

@[simp] theorem toFinsupp_ofFinsupp (f : (ℤ × ℤ) →₀ R) :
    (ofFinsupp f : Block R q).toFinsupp = f := by rfl

@[simp] theorem ofFinsupp_toFinsupp (x : Block R q) : ofFinsupp x.toFinsupp = x := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (Block R q) where
  add_assoc x y z := Block.ext (add_assoc x.toFinsupp y.toFinsupp z.toFinsupp)
  zero_add x := Block.ext (zero_add x.toFinsupp)
  add_zero x := Block.ext (add_zero x.toFinsupp)
  nsmul := (· • ·)
  nsmul_zero x := Block.ext (zero_nsmul x.toFinsupp)
  nsmul_succ n x := Block.ext (succ_nsmul x.toFinsupp n)
  neg_add_cancel x := Block.ext (neg_add_cancel x.toFinsupp)
  sub_eq_add_neg x y := Block.ext (sub_eq_add_neg x.toFinsupp y.toFinsupp)
  zsmul := (· • ·)
  zsmul_zero' x := Block.ext (zero_zsmul x.toFinsupp)
  zsmul_succ' n x := Block.ext (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := Block.ext (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  add_comm x y := Block.ext (add_comm x.toFinsupp y.toFinsupp)

noncomputable instance instModule : Module R (Block R q) where
  one_smul x := Block.ext (one_smul R x.toFinsupp)
  mul_smul r s x := Block.ext (mul_smul r s x.toFinsupp)
  smul_zero r := Block.ext (smul_zero r)
  smul_add r x y := Block.ext (smul_add r x.toFinsupp y.toFinsupp)
  add_smul r s x := Block.ext (add_smul r s x.toFinsupp)
  zero_smul x := Block.ext (zero_smul R x.toFinsupp)

noncomputable instance instNontrivial [Nontrivial R] : Nontrivial (Block R q) := by
  refine ⟨⟨Finsupp.single (0, 0) 1⟩, 0, fun h ↦ ?_⟩
  have hc := congr_arg (fun x : Block R q ↦ x.toFinsupp (0, 0)) h
  simp at hc

variable (R q) in
/-- Linear equivalence between `Block R q` and `(ℤ × ℤ) →₀ R`. -/
noncomputable def toFinsuppLinearEquiv : Block R q ≃ₗ[R] ((ℤ × ℤ) →₀ R) where
  toFun := Block.toFinsupp
  invFun f := ⟨f⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp] theorem toFinsuppLinearEquiv_apply (x : Block R q) :
    toFinsuppLinearEquiv R q x = x.toFinsupp := by rfl

@[simp] theorem toFinsuppLinearEquiv_symm_apply (f : (ℤ × ℤ) →₀ R) :
    (toFinsuppLinearEquiv R q).symm f = ⟨f⟩ := by rfl

variable (R q) in
/-- Standard basis element $L_{m,i} \in \mathcal{B}_R(q)$ for `m, i : ℤ`. -/
noncomputable def basisL (m i : ℤ) : Block R q := ⟨Finsupp.single (m, i) 1⟩

variable (R q) in
/-- Standard `ℤ × ℤ`-indexed `R`-module basis of `Block R q`. -/
noncomputable def basis : Module.Basis (ℤ × ℤ) R (Block R q) :=
  Finsupp.basisSingleOne.map (toFinsuppLinearEquiv R q).symm

@[simp] theorem basis_apply (p : ℤ × ℤ) : basis R q p = basisL R q p.1 p.2 := by
  simp [basis, basisL]

noncomputable instance instModuleFree : Module.Free R (Block R q) :=
  Module.Free.of_basis (basis R q)

/-- Coordinate of `x : Block R q` at the basis element $L_{m,i}$. -/
def coord (x : Block R q) (m i : ℤ) : R := x.toFinsupp (m, i)

/-- Definitional unfolding of `coord`. -/
theorem coord_def (x : Block R q) (m i : ℤ) : coord x m i = x.toFinsupp (m, i) := by rfl

@[simp] theorem coord_zero (m i : ℤ) : coord (0 : Block R q) m i = 0 := by rfl

@[simp] theorem coord_add (x y : Block R q) (m i : ℤ) :
    coord (x + y) m i = coord x m i + coord y m i := by rfl

@[simp] theorem coord_sub (x y : Block R q) (m i : ℤ) :
    coord (x - y) m i = coord x m i - coord y m i := by rfl

@[simp] theorem coord_neg (x : Block R q) (m i : ℤ) : coord (-x) m i = -coord x m i := by rfl

@[simp] theorem coord_smul (r : R) (x : Block R q) (m i : ℤ) :
    coord (r • x) m i = r * coord x m i := by rfl

/-- Coordinate of `basisL R q m i` at `(d, k)`. -/
@[simp] theorem coord_basisL (m i d k : ℤ) :
    coord (basisL R q m i) d k = if m = d ∧ i = k then 1 else 0 := by
  change Finsupp.single (m, i) (1 : R) (d, k) = if m = d ∧ i = k then 1 else 0
  by_cases h : m = d ∧ i = k
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hne : (d, k) ≠ (m, i) := fun heq ↦ h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
    simp [h, Finsupp.single_eq_of_ne hne]

theorem basisL_ne_zero [Nontrivial R] (m i : ℤ) : basisL R q m i ≠ 0 := by
  intro h
  have hc := congr_arg (fun x ↦ coord x m i) h
  simp at hc

/-- Coordinate-level extensionality on `Block R q`. -/
theorem ext_coord {x y : Block R q} (h : ∀ m i : ℤ, coord x m i = coord y m i) : x = y := by
  ext ⟨m, i⟩
  exact h m i

/-- Representation of `x : Block R q` in the standard basis `basis R q` agrees with `coord`. -/
theorem basis_repr_apply (x : Block R q) (p : ℤ × ℤ) : (basis R q).repr x p = coord x p.1 p.2 := by
  simp [basis, coord]

variable (R q) in
/-- Coordinate extraction `(m, i)` bundled as an `R`-linear form on `Block R q`. -/
noncomputable def coordLinearMap (m i : ℤ) : Block R q →ₗ[R] R where
  toFun x := coord x m i
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp] theorem coordLinearMap_apply (m i : ℤ) (x : Block R q) :
    coordLinearMap R q m i x = coord x m i := by rfl

variable (R q) in
/-- Construct an `R`-linear map out of `Block R q` from its values on `basisL R q m i`. -/
noncomputable def mkLinear {M : Type*} [AddCommGroup M] [Module R M] (F : ℤ → ℤ → M) :
    Block R q →ₗ[R] M :=
  (Finsupp.lsum R fun p : ℤ × ℤ ↦ LinearMap.toSpanSingleton R M (F p.1 p.2)) ∘ₗ
    (toFinsuppLinearEquiv R q).toLinearMap

@[simp] theorem mkLinear_basisL {M : Type*} [AddCommGroup M] [Module R M] (F : ℤ → ℤ → M)
    (m i : ℤ) : mkLinear R q F (basisL R q m i) = F m i := by
  unfold mkLinear basisL
  simp

/-- Any element `x : Block R q` decomposes as a finite sum over `x.toFinsupp.support`. -/
theorem eq_sum_support_coord (x : Block R q) :
    x = ∑ p ∈ x.toFinsupp.support, coord x p.1 p.2 • basisL R q p.1 p.2 := by
  apply Block.ext
  have h := Finsupp.sum_single x.toFinsupp
  unfold Finsupp.sum at h
  conv_lhs => rw [← h]
  have hmap : ∀ s : Finset (ℤ × ℤ),
      (∑ p ∈ s, coord x p.1 p.2 • basisL R q p.1 p.2).toFinsupp =
        ∑ p ∈ s, Finsupp.single p (x.toFinsupp p) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons p s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, toFinsupp_add, ih, toFinsupp_smul]
      congr 1; unfold coord basisL; ext q'; simp [Finsupp.single_apply]
  exact (hmap x.toFinsupp.support).symm

/-- Any `R`-linear expression vanishing on all `basisL R q m i` vanishes on all of `Block R q`. -/
theorem eq_zero_of_linear_on_basisL {M : Type*} [AddCommGroup M] [Module R M]
    (f : Block R q → M) (h0 : f 0 = 0)
    (hadd : ∀ x y : Block R q, f (x + y) = f x + f y)
    (hsmul : ∀ (r : R) (x : Block R q), f (r • x) = r • f x)
    (hb : ∀ m i : ℤ, f (basisL R q m i) = 0) (x : Block R q) : f x = 0 := by
  rw [eq_sum_support_coord x]
  generalize x.toFinsupp.support = s
  induction s using Finset.cons_induction with
  | empty => simpa using h0
  | cons p s _ ih => rw [Finset.sum_cons, hadd, hsmul, hb p.1 p.2, smul_zero, zero_add, ih]

/-- Two `R`-linear maps out of `Block R q` agree if they agree on every `basisL R q m i`. -/
theorem ext_basisL {M : Type*} [AddCommGroup M] [Module R M]
    {f g : Block R q →ₗ[R] M}
    (h : ∀ m i : ℤ, f (basisL R q m i) = g (basisL R q m i)) : f = g := by
  ext x
  exact sub_eq_zero.mp (eq_zero_of_linear_on_basisL (fun z ↦ f z - g z) (by simp)
    (fun a b ↦ by simp [add_sub_add_comm]) (fun r a ↦ by simp [smul_sub])
    (fun m i ↦ sub_eq_zero.mpr (h m i)) x)

/-- Two `R`-bilinear maps on `Block R q` agree if they agree on all basis pairs. -/
theorem ext_basisL₂ {M : Type*} [AddCommGroup M] [Module R M]
    {B₁ B₂ : Block R q →ₗ[R] Block R q →ₗ[R] M}
    (h : ∀ m i n j : ℤ, B₁ (basisL R q m i) (basisL R q n j) =
      B₂ (basisL R q m i) (basisL R q n j)) : B₁ = B₂ :=
  ext_basisL fun m i ↦ ext_basisL fun n j ↦ h m i n j

/-- Any `R`-bilinear expression vanishing on all basis pairs vanishes on all of `Block R q`. -/
theorem eq_of_bilinear_on_basisL {M : Type*} [AddCommGroup M] [Module R M]
    (B : Block R q → Block R q → M)
    (h0L : ∀ y, B 0 y = 0) (h0R : ∀ x, B x 0 = 0)
    (haddL : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (haddR : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmulL : ∀ (r : R) x y, B (r • x) y = r • B x y)
    (hsmulR : ∀ (r : R) x y, B x (r • y) = r • B x y)
    (hb : ∀ m i n j : ℤ, B (basisL R q m i) (basisL R q n j) = 0)
    (x y : Block R q) : B x y = 0 :=
  eq_zero_of_linear_on_basisL (fun u ↦ B u y) (h0L y) (fun a b ↦ haddL a b y)
    (fun r a ↦ hsmulL r a y)
    (fun m i ↦ eq_zero_of_linear_on_basisL (fun v ↦ B (basisL R q m i) v)
      (h0R _) (haddR _) (fun r a ↦ hsmulR r _ a) (hb m i) y) x

variable (R q) in
/-- Construct an `R`-bilinear map on `Block R q` from its values on `(basisL m i, basisL n j)`. -/
noncomputable def mkBilin {M : Type*} [AddCommGroup M] [Module R M]
    (G : ℤ → ℤ → ℤ → ℤ → M) : Block R q →ₗ[R] Block R q →ₗ[R] M :=
  mkLinear R q fun m i ↦ mkLinear R q fun n j ↦ G m i n j

@[simp] theorem mkBilin_basisL {M : Type*} [AddCommGroup M] [Module R M]
    (G : ℤ → ℤ → ℤ → ℤ → M) (m i n j : ℤ) :
    mkBilin R q G (basisL R q m i) (basisL R q n j) = G m i n j := by
  unfold mkBilin; simp

variable (R q) in
/-- Structure constant $n(i+q) - m(j+q)$ of the Block Lie algebra $\mathcal{B}_R(q)$. -/
def blockStructConst (m i n j : ℤ) : R :=
  (n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)

/-- Definitional unfolding of `blockStructConst`. -/
theorem blockStructConst_def (m i n j : ℤ) :
    blockStructConst R q m i n j = (n : R) * ((i : R) + q) - (m : R) * ((j : R) + q) := by rfl

@[simp] theorem blockStructConst_self (m i : ℤ) : blockStructConst R q m i m i = 0 := by
  unfold blockStructConst; ring

theorem blockStructConst_swap (m i n j : ℤ) :
    blockStructConst R q n j m i = -blockStructConst R q m i n j := by
  unfold blockStructConst; ring

variable (R q) in
/-- Bilinear Lie bracket map on `Block R q`. -/
noncomputable def blockBracket : Block R q →ₗ[R] Block R q →ₗ[R] Block R q :=
  mkBilin R q fun m i n j ↦ blockStructConst R q m i n j • basisL R q (m + n) (i + j)

noncomputable instance instBracket : Bracket (Block R q) (Block R q) where
  bracket x y := blockBracket R q x y

private theorem bracket_eq_blockBracket (x y : Block R q) : ⁅x, y⁆ = blockBracket R q x y := rfl

/-- Defining Lie bracket formula on the standard basis of the Block Lie algebra $\mathcal{B}_R(q)$:
`⁅L_{m,i}, L_{n,j}⁆ = (n(i+q) - m(j+q)) • L_{m+n, i+j}`. -/
@[simp] theorem lie_basisL (m i n j : ℤ) :
    ⁅basisL R q m i, basisL R q n j⁆ =
      ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) • basisL R q (m + n) (i + j) := by
  rw [bracket_eq_blockBracket]; unfold blockBracket blockStructConst; simp

private theorem blockBracket_skew (x y : Block R q) :
    blockBracket R q x y + blockBracket R q y x = 0 := by
  refine eq_zero_of_linear_on_basisL (fun u ↦ blockBracket R q u y + blockBracket R q y u)
    (by simp) (fun a b ↦ by simp [add_add_add_comm]) (fun r a ↦ by simp [smul_add])
    (fun m i ↦ ?_) x
  refine eq_zero_of_linear_on_basisL
    (fun v ↦ blockBracket R q (basisL R q m i) v + blockBracket R q v (basisL R q m i))
    (by simp) (fun a b ↦ by simp [add_add_add_comm]) (fun r a ↦ by simp [smul_add])
    (fun n j ↦ ?_) y
  unfold blockBracket
  simp only [mkBilin_basisL, blockStructConst_swap n j m i, neg_smul, add_comm n m, add_comm j i]
  abel

noncomputable instance instLieRing : LieRing (Block R q) where
  add_lie x y z := by
    change blockBracket R q (x + y) z = blockBracket R q x z + blockBracket R q y z
    rw [map_add, LinearMap.add_apply]
  lie_add x y z := map_add (blockBracket R q x) y z
  lie_self x := by
    change blockBracket R q x x = 0
    rw [eq_sum_support_coord x]
    generalize x.toFinsupp.support = s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons p s hp ih =>
      set u := coord x p.1 p.2 • basisL R q p.1 p.2
      set v := ∑ p' ∈ s, coord x p'.1 p'.2 • basisL R q p'.1 p'.2
      have hdiag : blockBracket R q u u = 0 := by
        simp only [u, map_smul, LinearMap.smul_apply]; unfold blockBracket; simp
      calc blockBracket R q (∑ p' ∈ Finset.cons p s hp, coord x p'.1 p'.2 • basisL R q p'.1 p'.2)
            (∑ p' ∈ Finset.cons p s hp, coord x p'.1 p'.2 • basisL R q p'.1 p'.2)
          = blockBracket R q (u + v) (u + v) := by rw [Finset.sum_cons]
        _ = blockBracket R q u u + (blockBracket R q u v + blockBracket R q v u) +
              blockBracket R q v v := by simp only [map_add, LinearMap.add_apply]; abel
        _ = 0 := by rw [hdiag, blockBracket_skew u v, ih, add_zero, add_zero]
  leibniz_lie x y z := by
    change blockBracket R q x (blockBracket R q y z) =
      blockBracket R q (blockBracket R q x y) z + blockBracket R q y (blockBracket R q x z)
    refine sub_eq_zero.mp ?_
    refine eq_zero_of_linear_on_basisL
      (fun u ↦ blockBracket R q u (blockBracket R q y z) -
        (blockBracket R q (blockBracket R q u y) z + blockBracket R q y (blockBracket R q u z)))
      (by simp) (fun a b ↦ by simp only [map_add, LinearMap.add_apply]; abel)
      (fun r a ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
      (fun m₁ i₁ ↦ ?_) x
    refine eq_zero_of_linear_on_basisL
      (fun v ↦ blockBracket R q (basisL R q m₁ i₁) (blockBracket R q v z) -
        (blockBracket R q (blockBracket R q (basisL R q m₁ i₁) v) z +
          blockBracket R q v (blockBracket R q (basisL R q m₁ i₁) z)))
      (by simp) (fun a b ↦ by simp only [map_add, LinearMap.add_apply]; abel)
      (fun r a ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
      (fun m₂ i₂ ↦ ?_) y
    refine eq_zero_of_linear_on_basisL
      (fun w ↦ blockBracket R q (basisL R q m₁ i₁) (blockBracket R q (basisL R q m₂ i₂) w) -
        (blockBracket R q (blockBracket R q (basisL R q m₁ i₁) (basisL R q m₂ i₂)) w +
          blockBracket R q (basisL R q m₂ i₂) (blockBracket R q (basisL R q m₁ i₁) w)))
      (by simp) (fun a b ↦ by simp only [map_add]; abel)
      (fun r a ↦ by simp only [map_smul, smul_add, smul_sub])
      (fun m₃ i₃ ↦ ?_) z
    simp only [← bracket_eq_blockBracket, lie_basisL]
    simp only [bracket_eq_blockBracket, map_smul, LinearMap.smul_apply]
    simp only [← bracket_eq_blockBracket, lie_basisL, smul_smul]
    have hidx₁ : m₁ + (m₂ + m₃) = m₁ + m₂ + m₃ := by omega
    have hidx₂ : i₁ + (i₂ + i₃) = i₁ + i₂ + i₃ := by omega
    have hidx₃ : m₂ + (m₁ + m₃) = m₁ + m₂ + m₃ := by omega
    have hidx₄ : i₂ + (i₁ + i₃) = i₁ + i₂ + i₃ := by omega
    rw [hidx₁, hidx₂, hidx₃, hidx₄, ← add_smul, ← sub_smul]
    have hscalar :
        ((m₃ : R) * ((i₂ : R) + q) - (m₂ : R) * ((i₃ : R) + q)) *
            (((m₂ + m₃ : ℤ) : R) * ((i₁ : R) + q) - (m₁ : R) * (((i₂ + i₃ : ℤ) : R) + q)) -
          (((m₂ : R) * ((i₁ : R) + q) - (m₁ : R) * ((i₂ : R) + q)) *
              ((m₃ : R) * (((i₁ + i₂ : ℤ) : R) + q) - ((m₁ + m₂ : ℤ) : R) * ((i₃ : R) + q)) +
            ((m₃ : R) * ((i₁ : R) + q) - (m₁ : R) * ((i₃ : R) + q)) *
              (((m₁ + m₃ : ℤ) : R) * ((i₂ : R) + q) -
                (m₂ : R) * (((i₁ + i₃ : ℤ) : R) + q))) = 0 := by
      push_cast; ring
    rw [hscalar, zero_smul]

noncomputable instance instLieAlgebra : LieAlgebra R (Block R q) where
  lie_smul r x y := map_smul (blockBracket R q x) r y

/-- Coordinate of a bracket `⁅x, L_{n,j}⁆` at `(d, k)`. -/
theorem coord_lie_basisL_right (x : Block R q) (n j d k : ℤ) :
    coord ⁅x, basisL R q n j⁆ d k =
      ((n : R) * (((k - j : ℤ) : R) + q) - ((d - n : ℤ) : R) * ((j : R) + q)) *
        coord x (d - n) (k - j) := by
  refine sub_eq_zero.mp ?_
  refine eq_zero_of_linear_on_basisL
    (fun u ↦ coord ⁅u, basisL R q n j⁆ d k -
      ((n : R) * (((k - j : ℤ) : R) + q) - ((d - n : ℤ) : R) * ((j : R) + q)) *
        coord u (d - n) (k - j))
    (by simp) (fun a b ↦ by simp only [add_lie, coord_add, mul_add]; ring)
    (fun r a ↦ by simp only [smul_lie, coord_smul, smul_eq_mul]; ring) (fun m i ↦ ?_) x
  rw [lie_basisL, coord_smul, coord_basisL, coord_basisL]
  by_cases h : m + n = d ∧ i + j = k
  · have hm : m = d - n := by omega
    have hi : i = k - j := by omega
    subst hm hi; simp only [h, and_self, ↓reduceIte, mul_one]; push_cast; ring
  · have h' : ¬(m = d - n ∧ i = k - j) := by omega
    simp only [h, h', ↓reduceIte, mul_zero, sub_self]

/-- Coordinate of a bracket `⁅L_{m,i}, y⁆` at `(d, k)`. -/
theorem coord_lie_basisL_left (m i : ℤ) (y : Block R q) (d k : ℤ) :
    coord ⁅basisL R q m i, y⁆ d k =
      (((d - m : ℤ) : R) * ((i : R) + q) - (m : R) * (((k - i : ℤ) : R) + q)) *
        coord y (d - m) (k - i) := by
  refine sub_eq_zero.mp ?_
  refine eq_zero_of_linear_on_basisL
    (fun v ↦ coord ⁅basisL R q m i, v⁆ d k -
      (((d - m : ℤ) : R) * ((i : R) + q) - (m : R) * (((k - i : ℤ) : R) + q)) *
        coord v (d - m) (k - i))
    (by simp) (fun a b ↦ by simp only [lie_add, coord_add, mul_add]; ring)
    (fun r a ↦ by simp only [lie_smul, coord_smul, smul_eq_mul]; ring) (fun n j ↦ ?_) y
  rw [lie_basisL, coord_smul, coord_basisL, coord_basisL]
  by_cases h : m + n = d ∧ i + j = k
  · have hn : n = d - m := by omega
    have hj : j = k - i := by omega
    subst hn hj; simp only [h, and_self, ↓reduceIte, mul_one]; push_cast; ring
  · have h' : ¬(n = d - m ∧ j = k - i) := by omega
    simp only [h, h', ↓reduceIte, mul_zero, sub_self]

variable (R q) in
/-- Involution Lie algebra isomorphism $\mathcal{B}_R(q) \simeq_{\mathrm{Lie}} \mathcal{B}_R(-q)$
given on the basis by $L_{m,i} \mapsto L_{-m,-i}$. -/
noncomputable def blockNegLieEquiv : Block R q ≃ₗ⁅R⁆ Block R (-q) :=
  let f : Block R q →ₗ[R] Block R (-q) := mkLinear R q fun m i ↦ basisL R (-q) (-m) (-i)
  let g : Block R (-q) →ₗ[R] Block R q := mkLinear R (-q) fun m i ↦ basisL R q (-m) (-i)
  { toLinearMap := f
    invFun := g
    left_inv := fun x ↦ by
      have hg : g.comp f = LinearMap.id := ext_basisL fun m i ↦ by simp [f, g]
      exact LinearMap.congr_fun hg x
    right_inv := fun y ↦ by
      have hf : f.comp g = LinearMap.id := ext_basisL fun m i ↦ by simp [f, g]
      exact LinearMap.congr_fun hf y
    map_lie' := fun {x y} ↦ sub_eq_zero.mp <|
      eq_of_bilinear_on_basisL (fun u v ↦ f ⁅u, v⁆ - ⁅f u, f v⁆)
        (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun a b _ ↦ by simp only [add_lie, map_add]; abel)
        (fun _ a b ↦ by simp only [lie_add, map_add]; abel)
        (fun r a _ ↦ by simp only [smul_lie, map_smul, smul_sub])
        (fun r _ a ↦ by simp only [lie_smul, map_smul, smul_sub])
        (fun m i n j ↦ by
          simp only [f, lie_basisL, map_smul, mkLinear_basisL, neg_add_rev,
            add_comm (-n) (-m), add_comm (-j) (-i), ← sub_smul]
          have hc : ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) -
              (((-n : ℤ) : R) * (((-i : ℤ) : R) + -q) -
                ((-m : ℤ) : R) * (((-j : ℤ) : R) + -q)) = 0 := by push_cast; ring
          rw [hc, zero_smul])
        x y }

@[simp] theorem blockNegLieEquiv_basisL (m i : ℤ) :
    blockNegLieEquiv R q (basisL R q m i) = basisL R (-q) (-m) (-i) := by
  unfold blockNegLieEquiv
  exact mkLinear_basisL (fun m i ↦ basisL R (-q) (-m) (-i)) m i

/-- Over any nontrivial commutative ring `R`, `Block R q` has a nonzero Lie bracket
(`⁅L_{1,0}, L_{1,1}⁆ = -L_{2,1}`). -/
theorem exists_lie_ne_zero [Nontrivial R] (q : R) : ∃ x y : Block R q, ⁅x, y⁆ ≠ 0 := by
  refine ⟨basisL R q 1 0, basisL R q 1 1, ?_⟩
  rw [lie_basisL]
  have hc : ((1 : ℤ) : R) * (((0 : ℤ) : R) + q) - ((1 : ℤ) : R) * (((1 : ℤ) : R) + q) = -1 := by
    push_cast; ring
  rw [hc, neg_one_smul, neg_ne_zero]
  exact basisL_ne_zero (1 + 1) (0 + 1)

/-- For `q₀ : ℤ`, `L_{0, -q₀}` is central in `Block R (q₀ : R)` (`ad_{L_{0,-q₀}} = 0`). -/
theorem ad_basisL_zero_neg_eq_zero (q₀ : ℤ) :
    LieAlgebra.ad R (Block R (q₀ : R)) (basisL R (q₀ : R) 0 (-q₀)) = 0 := by
  refine ext_basisL fun n j ↦ ?_
  simp only [LieAlgebra.ad_apply, LinearMap.zero_apply, lie_basisL]
  have hc : ((n : R) * (((-q₀ : ℤ) : R) + (q₀ : R)) - ((0 : ℤ) : R) * ((j : R) + (q₀ : R))) =
      0 := by push_cast; ring
  rw [hc, zero_smul]

/-- For `n₀ : ℤ` and `2 * q = (n₀ : R)`, the coordinate at `(0, -n₀)` vanishes on every
Lie bracket `⁅x, y⁆` in `Block R q`. -/
theorem coord_lie_zero_neg_two_eq_zero {n₀ : ℤ} (hn₀ : 2 * q = (n₀ : R))
    (x y : Block R q) : coord ⁅x, y⁆ 0 (-n₀) = 0 := by
  refine eq_of_bilinear_on_basisL (fun u v ↦ coord ⁅u, v⁆ 0 (-n₀))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun a b _ ↦ by simp [add_lie]) (fun _ a b ↦ by simp [lie_add])
    (fun r a _ ↦ by simp [smul_lie]) (fun r _ a ↦ by simp [lie_smul])
    (fun m i n j ↦ ?_) x y
  rw [lie_basisL, coord_smul, coord_basisL]
  by_cases h : m + n = 0 ∧ i + j = -n₀
  · have hn : n = -m := by omega
    have hj : j = -n₀ - i := by omega
    subst hn hj; simp only [h, and_self, ↓reduceIte, mul_one]; push_cast; rw [← hn₀]; ring
  · simp only [h, ↓reduceIte, mul_zero]

end Ring

section FieldCharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Every element `x ∈ LieAlgebra.center K (Block K q)` has `coord x m i = 0` whenever
`m ≠ 0` or `(i : K) + q ≠ 0`. -/
theorem coord_eq_zero_of_mem_center {q : K} {x : Block K q}
    (hx : x ∈ LieAlgebra.center K (Block K q)) {m i : ℤ}
    (hmi : m ≠ 0 ∨ (i : K) + q ≠ 0) : coord x m i = 0 := by
  have hbr : ∀ n j : ℤ, ⁅x, basisL K q n j⁆ = 0 := fun n j ↦ by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule K (Block K q) (Block K q) x).mp hx, neg_zero]
  rcases hmi with hm | hi
  · have h0 := congr_arg (fun z ↦ coord z m i) (hbr 0 0)
    have h1 := congr_arg (fun z ↦ coord z m (i + 1)) (hbr 0 1)
    rw [coord_lie_basisL_right, coord_zero] at h0 h1
    simp only [sub_zero, add_sub_cancel_right] at h0 h1
    have hdiff : (m : K) * coord x m i = 0 := by push_cast at h0 h1; linear_combination h0 - h1
    exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr hm)
  · have h10 := congr_arg (fun z ↦ coord z (m + 1) i) (hbr 1 0)
    have h00 := congr_arg (fun z ↦ coord z m i) (hbr 0 0)
    have h01 := congr_arg (fun z ↦ coord z m (i + 1)) (hbr 0 1)
    rw [coord_lie_basisL_right, coord_zero] at h10 h00 h01
    simp only [add_sub_cancel_right, sub_zero] at h10 h00 h01
    have hm0 : (m : K) * coord x m i = 0 := by push_cast at h00 h01; linear_combination h00 - h01
    have hi0 : ((i : K) + q) * coord x m i = 0 := by
      push_cast at h10 hm0; linear_combination h10 + q * hm0
    exact (mul_eq_zero.mp hi0).resolve_left hi

/-- For `q₀ : ℤ`, the center $Z(\mathcal{B}_K(q_0))$ as a `K`-submodule equals
$\langle L_{0, -q_0} \rangle$. -/
theorem center_eq_span_of_int (q₀ : ℤ) :
    (LieAlgebra.center K (Block K (q₀ : K))).toSubmodule =
      Submodule.span K {basisL K (q₀ : K) 0 (-q₀)} := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_span_singleton]
    refine ⟨coord x 0 (-q₀), (ext_coord fun m i ↦ ?_).symm⟩
    by_cases h : m = 0 ∧ i = -q₀
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : m ≠ 0 ∨ (i : K) + (q₀ : K) ≠ 0 := by
        by_cases hm : m = 0
        · right
          have hi : i ≠ -q₀ := fun hi ↦ h ⟨hm, hi⟩
          intro hsum
          exact hi (Int.cast_injective (by push_cast; linear_combination hsum : (i : K) =
            ((-q₀ : ℤ) : K)))
        · exact Or.inl hm
      have hne : ¬(0 = m ∧ -q₀ = i) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
      rw [coord_eq_zero_of_mem_center hx h', coord_smul, coord_basisL]
      simp only [hne, ↓reduceIte, mul_zero]
  · rw [Submodule.span_singleton_le_iff_mem]
    change basisL K (q₀ : K) 0 (-q₀) ∈ LieAlgebra.center K (Block K (q₀ : K))
    rw [LieModule.mem_maxTrivSubmodule]
    intro y; rw [← lie_skew, neg_eq_zero]
    exact LinearMap.congr_fun (ad_basisL_zero_neg_eq_zero q₀) y

/-- When `q ∉ Set.range Int.cast`, the center $Z(\mathcal{B}_K(q))$ is `⊥`. -/
theorem center_eq_bot_of_not_int {q : K} (hq : ∀ n : ℤ, q ≠ (n : K)) :
    LieAlgebra.center K (Block K q) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hzero : x = 0 := ext_coord fun m i ↦ coord_eq_zero_of_mem_center hx
    (Or.inr fun hsum ↦ hq (-i) (by push_cast; linear_combination hsum))
  rw [hzero]; exact zero_mem _

/-- When `q ∉ Set.range Int.cast`, $\mathrm{Ann}^{Q}(\mathcal{B}_K(q)) = \bot$. -/
theorem annQ_eq_bot_of_not_int {q : K} (hq : ∀ n : ℤ, q ≠ (n : K)) :
    LieAlgebra.annQSubmodule K (Block K q) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_annQSubmodule_iff] at hg
  have hg0 : g = 0 := by
    ext x ⟨m, i⟩
    have hx := hg x
    rw [center_eq_bot_of_not_int hq, LieSubmodule.mem_bot] at hx
    rw [hx]; rfl
  simp [hg0]

private theorem exists_lie_eq_basisL_of_m_ne_zero {q : K} {m : ℤ} (hm : m ≠ 0) (i : ℤ) :
    ∃ x y : Block K q, ⁅x, y⁆ = basisL K q m i := by
  have hm' : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm
  by_cases hq0 : q = 0
  · refine ⟨(m : K)⁻¹ • basisL K q 0 1, basisL K q m (i - 1), ?_⟩
    rw [smul_lie, lie_basisL]
    have hidx : (1 : ℤ) + (i - 1) = i := by omega
    rw [zero_add, hidx, smul_smul]
    have hc : (m : K)⁻¹ * ((m : K) * (((1 : ℤ) : K) + q) - ((0 : ℤ) : K) *
        (((i - 1 : ℤ) : K) + q)) = 1 := by subst hq0; push_cast; field_simp; ring
    rw [hc, one_smul]
  · refine ⟨((m : K) * q)⁻¹ • basisL K q 0 0, basisL K q m i, ?_⟩
    rw [smul_lie, lie_basisL, zero_add, zero_add, smul_smul]
    have hc : ((m : K) * q)⁻¹ *
        ((m : K) * (((0 : ℤ) : K) + q) - ((0 : ℤ) : K) * ((i : K) + q)) = 1 := by
      push_cast; field_simp; ring
    rw [hc, one_smul]

/-- Every basis vector `L_{m, i}` with `m ≠ 0` or `(i : K) + 2 * q ≠ 0` equals a single bracket in
`Block K q`, hence lies in the derived subalgebra $[\mathcal{B}_K(q), \mathcal{B}_K(q)]$. -/
theorem exists_lie_eq_basisL_of_ne {q : K} {m i : ℤ}
    (h : m ≠ 0 ∨ (i : K) + 2 * q ≠ 0) :
    ∃ x y : Block K q, ⁅x, y⁆ = basisL K q m i := by
  rcases h with hm | hi
  · exact exists_lie_eq_basisL_of_m_ne_zero hm i
  · by_cases hm : m = 0
    · subst hm
      refine ⟨((i : K) + 2 * q)⁻¹ • basisL K q (-1) 0, basisL K q 1 i, ?_⟩
      rw [smul_lie, lie_basisL]
      have hidx : (-1 : ℤ) + 1 = 0 := by omega
      rw [hidx, zero_add, smul_smul]
      have hc : ((i : K) + 2 * q)⁻¹ *
          ((((1 : ℤ) : K) * (((0 : ℤ) : K) + q) - ((-1 : ℤ) : K) * ((i : K) + q))) = 1 := by
        push_cast; field_simp; ring
      rw [hc, one_smul]
    · exact exists_lie_eq_basisL_of_m_ne_zero hm i

end FieldCharZero

end Block

end LieAlgebra
