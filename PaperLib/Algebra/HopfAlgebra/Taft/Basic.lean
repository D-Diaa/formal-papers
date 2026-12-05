module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.Algebra.Bialgebra.SkewPairing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Taft Hopf Algebras $T_n(q)$

For a commutative ring $R$, a positive integer $n$ (`[NeZero n]`), and a primitive $n$-th root of
unity $q \in R$ (`IsPrimitiveRoot q n`), the Taft Hopf algebra $T_n(q)$ is the free $R$-module of
rank $n^2$ with canonical basis $\{g^i x^j : i \in \mathbb{Z}/n\mathbb{Z},\, 0 \le j < n\}$ and
associative multiplication determined by $g^n = 1$, $x^n = 0$, and $x g = q g x$. When $R$ is an
integral domain, the Gaussian $q$-binomial coefficients $\binom{n}{\ell}_q$ vanish for
$0 < \ell < n$, endowing $T_n(q)$ with a canonical $R$-bialgebra and $R$-Hopf algebra structure
making $g$ group-like, $x$ a $(g, 1)$-skew-primitive element, and $S(g) = g^{n-1}$,
$S(x) = -g^{n-1} x$.

## Main declarations

- `HopfAlgebra.TaftHopf`: coordinate carrier `ZMod n × Fin n → R` of the Taft algebra $T_n(q)$ over
  a commutative ring $R$.
- `HopfAlgebra.TaftHopf.basisElem`, `HopfAlgebra.TaftHopf.coordEquiv`,
  `HopfAlgebra.TaftHopf.basis`, `HopfAlgebra.TaftHopf.rank_eq`, `HopfAlgebra.TaftHopf.finrank_eq`,
  `HopfAlgebra.TaftHopf.linearMap_ext`: canonical basis $\{g^i x^j\}$, freeness, rank $n^2$, and
  linear extensionality.
- `HopfAlgebra.TaftHopf.g`, `HopfAlgebra.TaftHopf.x`, `HopfAlgebra.TaftHopf.gUnit`,
  `HopfAlgebra.TaftHopf.g_pow`, `HopfAlgebra.TaftHopf.g_pow_n`, `HopfAlgebra.TaftHopf.x_pow`,
  `HopfAlgebra.TaftHopf.x_pow_n`, `HopfAlgebra.TaftHopf.x_mul_g`,
  `HopfAlgebra.TaftHopf.g_pow_mul_x_pow`, `HopfAlgebra.TaftHopf.x_mul_g_ne_g_mul_x`: generators,
  defining relations, PBW factorization, invertibility of $g$, and non-commutativity for $1 < n$.
- `HopfAlgebra.TaftHopf.liftLinearMap`, `HopfAlgebra.TaftHopf.liftAlgHom`,
  `HopfAlgebra.TaftHopf.algHom_ext`, `HopfAlgebra.TaftHopf.liftAlgHom_unique`,
  `HopfAlgebra.TaftHopf.counitAlgHom`, `HopfAlgebra.TaftHopf.antipodeOpAlgHom`,
  `HopfAlgebra.TaftHopf.antipodeLinearMap`: universal algebra property, counit, and antipode maps.
- `HopfAlgebra.TaftHopf.qInt_eq_zero_of_isPrimitiveRoot`,
  `HopfAlgebra.TaftHopf.qInt_ne_zero_of_isPrimitiveRoot`,
  `HopfAlgebra.TaftHopf.qFactorial_ne_zero_of_isPrimitiveRoot`,
  `HopfAlgebra.TaftHopf.qBinom_eq_zero_of_isPrimitiveRoot`: vanishing of Gaussian $q$-binomial
  coefficients at primitive $n$-th roots of unity over an integral domain.
- `HopfAlgebra.TaftHopf.comulAlgHom`, `HopfAlgebra.TaftHopf.instBialgebra`,
  `HopfAlgebra.TaftHopf.comul_g_pow_mul_x_pow`, `HopfAlgebra.TaftHopf.comul_basisElem`,
  `HopfAlgebra.TaftHopf.counit_basisElem`, `HopfAlgebra.TaftHopf.isGroupLikeElem_g`,
  `HopfAlgebra.TaftHopf.isGroupLikeElem_g_pow`, `HopfAlgebra.TaftHopf.isSkewPrimitiveElem_x`,
  `HopfAlgebra.TaftHopf.comm_comul_x_ne_comul_x`: bialgebra structure, closed-form coproduct,
  group-like and skew-primitive generators, and non-cocommutativity for $1 < n$.
- `HopfAlgebra.TaftHopf.instHopfAlgebra`, `HopfAlgebra.TaftHopf.antipode_g`,
  `HopfAlgebra.TaftHopf.antipode_x`, `HopfAlgebra.TaftHopf.antipode_basisElem`,
  `HopfAlgebra.TaftHopf.antipode_sq_g`, `HopfAlgebra.TaftHopf.antipode_sq_x`: Hopf algebra
  structure and closed-form antipode formula.
- `HopfAlgebra.TaftHopf.groupInclBialgHom`, `HopfAlgebra.TaftHopf.groupProjBialgHom`,
  `HopfAlgebra.TaftHopf.groupProjBialgHom_comp_groupInclBialgHom`: canonical cyclic group
  subbialgebra inclusion and retraction for $R[C_n]$.
- `HopfAlgebra.TaftHopf.sweedlerFourAlgEquiv`, `HopfAlgebra.TaftHopf.sweedlerFourBialgEquiv`,
  `HopfAlgebra.TaftHopf.nontrivial_rat_two`, `HopfAlgebra.TaftHopf.finrank_rat_two`,
  `HopfAlgebra.TaftHopf.x_mul_g_ne_g_mul_x_rat_two`,
  `HopfAlgebra.TaftHopf.comm_comul_x_ne_comul_x_rat_two`: isomorphism $T_2(-1) \simeq H_4$ with
  Sweedler's four-dimensional Hopf algebra and concrete witnesses over $\mathbb{Q}$.
-/

@[expose] public section

open Coalgebra Bialgebra TensorProduct

universe u

namespace HopfAlgebra

/-- The Taft Hopf algebra $T_n(q)$ over a commutative ring $R$ associated to a positive integer
$n$ and a primitive $n$-th root of unity $q \in R$, represented in the canonical ordered PBW basis
$\{g^i x^j : i \in \mathbb{Z}/n\mathbb{Z},\, 0 \le j < n\}$ by coordinate functions
`ZMod n × Fin n → R`. -/
@[ext]
structure TaftHopf (R : Type u) [CommRing R] (n : ℕ) [NeZero n] (q : R)
    (hq : IsPrimitiveRoot q n) where
  /-- Coordinate `coeff (i, j)` of the basis element $g^i x^j$. -/
  coeff : ZMod n × Fin n → R

namespace TaftHopf

/-! ### 1. Module structure, canonical basis, and rank -/

section SMul

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : R} {hq : IsPrimitiveRoot q n}
  {S : Type*} [SMul S R]

/-- Coordinatewise scalar multiplication on `HopfAlgebra.TaftHopf R n q hq`. -/
instance instSMul : SMul S (TaftHopf R n q hq) := ⟨fun s a ↦ ⟨fun p ↦ s • a.coeff p⟩⟩

/-- Coordinate of `s • a` in `HopfAlgebra.TaftHopf R n q hq`. -/
@[simp, grind =] theorem smul_coeff (s : S) (a : TaftHopf R n q hq) (p : ZMod n × Fin n) :
    (s • a).coeff p = s • a.coeff p := rfl

end SMul

section AlgebraStructure

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : R} {hq : IsPrimitiveRoot q n}

/-- Zero element of `HopfAlgebra.TaftHopf R n q hq`. -/
instance instZero : Zero (TaftHopf R n q hq) := ⟨⟨fun _ ↦ 0⟩⟩

/-- Coordinatewise addition on `HopfAlgebra.TaftHopf R n q hq`. -/
instance instAdd : Add (TaftHopf R n q hq) := ⟨fun a b ↦ ⟨fun p ↦ a.coeff p + b.coeff p⟩⟩

/-- Coordinatewise negation on `HopfAlgebra.TaftHopf R n q hq`. -/
instance instNeg : Neg (TaftHopf R n q hq) := ⟨fun a ↦ ⟨fun p ↦ -a.coeff p⟩⟩

/-- Coordinatewise subtraction on `HopfAlgebra.TaftHopf R n q hq`. -/
instance instSub : Sub (TaftHopf R n q hq) := ⟨fun a b ↦ ⟨fun p ↦ a.coeff p - b.coeff p⟩⟩

/-- Coordinate of `0` in `HopfAlgebra.TaftHopf R n q hq`. -/
@[simp, grind =] theorem zero_coeff (p : ZMod n × Fin n) :
    (0 : TaftHopf R n q hq).coeff p = 0 := rfl

/-- Coordinate of `a + b` in `HopfAlgebra.TaftHopf R n q hq`. -/
@[simp, grind =] theorem add_coeff (a b : TaftHopf R n q hq) (p : ZMod n × Fin n) :
    (a + b).coeff p = a.coeff p + b.coeff p := rfl

/-- Coordinate of `-a` in `HopfAlgebra.TaftHopf R n q hq`. -/
@[simp, grind =] theorem neg_coeff (a : TaftHopf R n q hq) (p : ZMod n × Fin n) :
    (-a).coeff p = -a.coeff p := rfl

/-- Coordinate of `a - b` in `HopfAlgebra.TaftHopf R n q hq`. -/
@[simp, grind =] theorem sub_coeff (a b : TaftHopf R n q hq) (p : ZMod n × Fin n) :
    (a - b).coeff p = a.coeff p - b.coeff p := rfl

/-- Additive commutative group structure on `HopfAlgebra.TaftHopf R n q hq`. -/
instance instAddCommGroup : AddCommGroup (TaftHopf R n q hq) where
  add_assoc _ _ _ := by ext p; exact add_assoc _ _ _
  zero_add _ := by ext p; exact zero_add _
  add_zero _ := by ext p; exact add_zero _
  add_comm _ _ := by ext p; exact add_comm _ _
  neg_add_cancel _ := by ext p; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext p; exact sub_eq_add_neg _ _
  nsmul k a := k • a
  nsmul_zero _ := by ext p; exact zero_smul ℕ _
  nsmul_succ k _ := by ext p; exact succ_nsmul _ k
  zsmul z a := z • a
  zsmul_zero' _ := by ext p; exact zero_smul ℤ _
  zsmul_succ' k _ := by ext p; exact SubNegMonoid.zsmul_succ' k _
  zsmul_neg' k _ := by ext p; exact SubNegMonoid.zsmul_neg' k _

/-- `R`-module structure on `HopfAlgebra.TaftHopf R n q hq`. -/
instance instModule : Module R (TaftHopf R n q hq) where
  one_smul _ := by ext p; exact one_smul R _
  mul_smul r s _ := by ext p; exact mul_smul r s _
  smul_zero r := by ext p; exact smul_zero r
  smul_add r _ _ := by ext p; exact smul_add r _ _
  add_smul r s _ := by ext p; exact add_smul r s _
  zero_smul _ := by ext p; exact zero_smul R _

/-- Coordinate of a finite sum in `HopfAlgebra.TaftHopf R n q hq`. -/
@[simp, grind =]
theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → TaftHopf R n q hq) (p : ZMod n × Fin n) :
    (∑ k ∈ s, f k).coeff p = ∑ k ∈ s, (f k).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Canonical PBW basis element $g^i x^j$ of `HopfAlgebra.TaftHopf R n q hq`. -/
def basisElem (i : ZMod n) (j : Fin n) : TaftHopf R n q hq :=
  ⟨fun p ↦ if p = (i, j) then 1 else 0⟩

/-- Definitional coordinate formula for `HopfAlgebra.TaftHopf.basisElem`. -/
theorem basisElem_def (i : ZMod n) (j : Fin n) :
    basisElem (hq := hq) i j = ⟨fun p ↦ if p = (i, j) then 1 else 0⟩ := rfl

/-- Coordinate of `basisElem i j` at `p : ZMod n × Fin n`. -/
@[simp, grind =] theorem basisElem_coeff (i : ZMod n) (j : Fin n) (p : ZMod n × Fin n) :
    (basisElem (hq := hq) i j).coeff p = if p = (i, j) then 1 else 0 := rfl

/-- Diagonal coordinate of `basisElem i j` equals `1`. -/
theorem basisElem_coeff_self (i : ZMod n) (j : Fin n) :
    (basisElem (hq := hq) i j).coeff (i, j) = 1 := by simp

/-- Off-diagonal coordinates of `basisElem i j` vanish. -/
theorem basisElem_coeff_of_ne {i : ZMod n} {j : Fin n} {p : ZMod n × Fin n} (hp : p ≠ (i, j)) :
    (basisElem (hq := hq) i j).coeff p = 0 := by simp [hp]

/-- Every element of `HopfAlgebra.TaftHopf R n q hq` expands uniquely along `basisElem`. -/
theorem sum_coeff_smul_basisElem (a : TaftHopf R n q hq) :
    ∑ p : ZMod n × Fin n, a.coeff p • basisElem (hq := hq) p.1 p.2 = a := by
  ext p
  simp only [sum_coeff, smul_coeff, basisElem_coeff, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single p (fun _ _ hbp ↦ by simp [Ne.symm hbp])
    (fun hp ↦ absurd (Finset.mem_univ p) hp)]
  simp

/-- Coordinate `R`-linear equivalence `TaftHopf R n q hq ≃ₗ[R] (ZMod n × Fin n → R)`. -/
def coordEquiv : TaftHopf R n q hq ≃ₗ[R] (ZMod n × Fin n → R) where
  toFun a := a.coeff
  invFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional action of `coordEquiv` on an element of `HopfAlgebra.TaftHopf R n q hq`. -/
theorem coordEquiv_def (a : TaftHopf R n q hq) : coordEquiv a = a.coeff := rfl

/-- Pointwise evaluation of `coordEquiv` on `a : TaftHopf R n q hq`. -/
@[simp, grind =] theorem coordEquiv_apply (a : TaftHopf R n q hq) (p : ZMod n × Fin n) :
    coordEquiv a p = a.coeff p := rfl

/-- Inverse evaluation of `coordEquiv.symm` on `f : ZMod n × Fin n → R`. -/
@[simp, grind =] theorem coordEquiv_symm_apply (f : ZMod n × Fin n → R) :
    (coordEquiv (hq := hq)).symm f = ⟨f⟩ := rfl

/-- Canonical free `R`-basis $\{g^i x^j\}$ of `HopfAlgebra.TaftHopf R n q hq`. -/
noncomputable def basis : Module.Basis (ZMod n × Fin n) R (TaftHopf R n q hq) :=
  Module.Basis.ofRepr
    (coordEquiv.trans (Finsupp.linearEquivFunOnFinite R R (ZMod n × Fin n)).symm)

/-- Definitional representation of `HopfAlgebra.TaftHopf.basis` via `coordEquiv`. -/
theorem basis_def :
    (basis (hq := hq) : Module.Basis (ZMod n × Fin n) R (TaftHopf R n q hq)) =
      Module.Basis.ofRepr
        (coordEquiv.trans (Finsupp.linearEquivFunOnFinite R R (ZMod n × Fin n)).symm) := rfl

/-- Evaluation of `HopfAlgebra.TaftHopf.basis` at `(i, j)` recovers `basisElem i j`. -/
@[simp, grind =] theorem basis_apply (i : ZMod n) (j : Fin n) :
    basis (hq := hq) (i, j) = basisElem (hq := hq) i j := by
  ext p; simp [basis_def, Pi.single_apply]

/-- Representation coordinates of `a` in `HopfAlgebra.TaftHopf.basis` equal `a.coeff`. -/
@[simp, grind =] theorem basis_repr_apply (a : TaftHopf R n q hq) (p : ZMod n × Fin n) :
    (basis (hq := hq)).repr a p = a.coeff p := rfl

/-- `HopfAlgebra.TaftHopf R n q hq` is a free `R`-module. -/
instance instModuleFree : Module.Free R (TaftHopf R n q hq) :=
  Module.Free.of_basis (basis (hq := hq))

/-- `HopfAlgebra.TaftHopf R n q hq` is a finitely generated `R`-module. -/
instance instModuleFinite : Module.Finite R (TaftHopf R n q hq) :=
  Module.Finite.of_basis (basis (hq := hq))

/-- Over any nontrivial commutative ring $R$, `HopfAlgebra.TaftHopf R n q hq` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (TaftHopf R n q hq) :=
  ⟨⟨basisElem 0 ⟨0, NeZero.pos n⟩, 0, fun h ↦ by
    have h0 := congrArg (fun a ↦ a.coeff (0, ⟨0, NeZero.pos n⟩)) h; simp at h0⟩⟩

/-- Two `R`-linear maps out of `HopfAlgebra.TaftHopf R n q hq` coincide whenever they agree on
every canonical basis element `basisElem i j`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f₁ f₂ : TaftHopf R n q hq →ₗ[R] M}
    (h : ∀ (i : ZMod n) (j : Fin n), f₁ (basisElem i j) = f₂ (basisElem i j)) : f₁ = f₂ := by
  ext a; rw [← sum_coeff_smul_basisElem a]; simp only [map_sum, map_smul, h]

/-- Over any commutative ring `R` satisfying `StrongRankCondition`, the cardinal `R`-module rank
of `HopfAlgebra.TaftHopf R n q hq` equals $n^2$. -/
theorem rank_eq [StrongRankCondition R] : Module.rank R (TaftHopf R n q hq) = (n ^ 2 : ℕ) := by
  rw [rank_eq_card_basis (basis (hq := hq)), Fintype.card_prod, ZMod.card, Fintype.card_fin, sq]

/-- Over any commutative ring `R` satisfying `StrongRankCondition`, the finite `R`-module rank of
`HopfAlgebra.TaftHopf R n q hq` equals $n^2$. -/
theorem finrank_eq [StrongRankCondition R] : Module.finrank R (TaftHopf R n q hq) = n ^ 2 := by
  rw [Module.finrank_eq_card_basis (basis (hq := hq)), Fintype.card_prod, ZMod.card,
    Fintype.card_fin, sq]

/-! ### 2. Multiplicative ring and `R`-algebra structure -/

/-- Multiplicative identity $1 = g^0 x^0$ of `HopfAlgebra.TaftHopf R n q hq`. -/
instance instOne : One (TaftHopf R n q hq) := ⟨basisElem 0 ⟨0, NeZero.pos n⟩⟩

/-- Associative multiplication on `HopfAlgebra.TaftHopf R n q hq` determined on basis elements by
$(g^{i_1} x^{j_1})(g^{i_2} x^{j_2}) = q^{j_1 i_2} g^{i_1 + i_2} x^{j_1 + j_2}$ when
$j_1 + j_2 < n$ and $0$ otherwise. -/
instance instMul : Mul (TaftHopf R n q hq) where
  mul a b :=
    ⟨fun p ↦ ∑ i₁ : ZMod n, ∑ j₁ : Fin n,
      if hj : j₁.val ≤ p.2.val then
        q ^ (j₁.val * (p.1 - i₁).val) *
          a.coeff (i₁, j₁) * b.coeff (p.1 - i₁, ⟨p.2.val - j₁.val, by omega⟩)
      else 0⟩

/-- Canonical natural-number cast into the unit coordinate of `HopfAlgebra.TaftHopf R n q hq`. -/
instance instNatCast : NatCast (TaftHopf R n q hq) :=
  ⟨fun k ↦ ⟨fun p ↦ if p = (0, ⟨0, NeZero.pos n⟩) then (k : R) else 0⟩⟩

/-- Canonical integer cast into the unit coordinate of `HopfAlgebra.TaftHopf R n q hq`. -/
instance instIntCast : IntCast (TaftHopf R n q hq) :=
  ⟨fun z ↦ ⟨fun p ↦ if p = (0, ⟨0, NeZero.pos n⟩) then (z : R) else 0⟩⟩

/-- Coordinate of `1` in `HopfAlgebra.TaftHopf R n q hq`. -/
@[simp, grind =] theorem one_coeff (p : ZMod n × Fin n) :
    (1 : TaftHopf R n q hq).coeff p = if p = (0, ⟨0, NeZero.pos n⟩) then 1 else 0 := rfl

/-- The multiplicative identity `1` equals `basisElem 0 ⟨0, NeZero.pos n⟩`. -/
theorem one_eq_basisElem : (1 : TaftHopf R n q hq) = basisElem 0 ⟨0, NeZero.pos n⟩ := rfl

/-- Coordinate formula for the product `a * b` in `HopfAlgebra.TaftHopf R n q hq`. -/
theorem mul_coeff (a b : TaftHopf R n q hq) (p : ZMod n × Fin n) :
    (a * b).coeff p = ∑ i₁ : ZMod n, ∑ j₁ : Fin n,
      if hj : j₁.val ≤ p.2.val then
        q ^ (j₁.val * (p.1 - i₁).val) *
          a.coeff (i₁, j₁) * b.coeff (p.1 - i₁, ⟨p.2.val - j₁.val, by omega⟩)
      else 0 := rfl

/-- Coordinate of `(k : TaftHopf R n q hq)` for `k : ℕ`. -/
@[simp, grind =] theorem natCast_coeff (k : ℕ) (p : ZMod n × Fin n) :
    (k : TaftHopf R n q hq).coeff p = if p = (0, ⟨0, NeZero.pos n⟩) then (k : R) else 0 := rfl

/-- Coordinate of `(z : TaftHopf R n q hq)` for `z : ℤ`. -/
@[simp, grind =] theorem intCast_coeff (z : ℤ) (p : ZMod n × Fin n) :
    (z : TaftHopf R n q hq).coeff p = if p = (0, ⟨0, NeZero.pos n⟩) then (z : R) else 0 := rfl

/-- Explicit multiplication rule on canonical basis elements of `HopfAlgebra.TaftHopf R n q hq`:
$(g^{i_1} x^{j_1})(g^{i_2} x^{j_2}) = q^{j_1 i_2} g^{i_1 + i_2} x^{j_1 + j_2}$ if $j_1 + j_2 < n$
and $0$ otherwise. -/
theorem basisElem_mul_basisElem (i₁ i₂ : ZMod n) (j₁ j₂ : Fin n) :
    basisElem (hq := hq) i₁ j₁ * basisElem (hq := hq) i₂ j₂ =
      if h : j₁.val + j₂.val < n then
        q ^ (j₁.val * i₂.val) • basisElem (hq := hq) (i₁ + i₂) ⟨j₁.val + j₂.val, h⟩
      else 0 := by
  ext ⟨i, j⟩
  rw [mul_coeff, Finset.sum_eq_single i₁
    (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
      have : (i', j') ≠ (i₁, j₁) := fun h ↦ hi' (Prod.mk.inj h).1; simp [basisElem_coeff, this])
    (fun h ↦ absurd (Finset.mem_univ i₁) h),
    Finset.sum_eq_single j₁
    (fun j' _ hj' ↦ by
      have : (i₁, j') ≠ (i₁, j₁) := fun h ↦ hj' (Prod.mk.inj h).2; simp [basisElem_coeff, this])
    (fun h ↦ absurd (Finset.mem_univ j₁) h)]
  simp only [basisElem_coeff, ↓reduceIte, mul_one]
  by_cases hmatch : i = i₁ + i₂ ∧ j.val = j₁.val + j₂.val
  · rcases hmatch with ⟨rfl, hj⟩
    have hjlt : j₁.val + j₂.val < n := hj ▸ j.isLt
    have hjeq : j = ⟨j₁.val + j₂.val, hjlt⟩ := Fin.ext hj
    subst hjeq
    rw [dite_eq_left (by omega : j₁.val ≤ j₁.val + j₂.val), dite_eq_left hjlt]
    simp
  · have hlhs :
        (if hj : j₁.val ≤ j.val then
          q ^ (j₁.val * (i - i₁).val) *
            if (i - i₁, (⟨j.val - j₁.val, by omega⟩ : Fin n)) = (i₂, j₂) then 1 else 0
        else 0) = 0 := by
      split_ifs with hle h2
      · exfalso; apply hmatch
        rcases Prod.mk.inj h2 with ⟨hi, hj⟩
        have hj' := congrArg Fin.val hj; dsimp at hj'
        exact ⟨eq_add_of_sub_eq' hi, by omega⟩
      · exact mul_zero _
      · rfl
    rw [hlhs]
    split_ifs with hjlt
    · have hne : (i, j) ≠ (i₁ + i₂, ⟨j₁.val + j₂.val, hjlt⟩) := fun h ↦ hmatch
        ⟨(Prod.mk.inj h).1, congrArg Fin.val (Prod.mk.inj h).2⟩
      simp [hne]
    · simp

private lemma pow_mod_of_pow_eq_one {A : Type*} [Monoid A] {m : ℕ} {G : A}
    (hG : G ^ m = 1) (k : ℕ) : G ^ (k % m) = G ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hG, one_pow, one_mul]

private lemma mul_zero_aux (a : TaftHopf R n q hq) : a * 0 = 0 := by ext p; simp [mul_coeff]

private lemma zero_mul_aux (a : TaftHopf R n q hq) : 0 * a = 0 := by ext p; simp [mul_coeff]

private lemma left_distrib_aux (a b c : TaftHopf R n q hq) : a * (b + c) = a * b + a * c := by
  ext p; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_; split_ifs <;> ring

private lemma right_distrib_aux (a b c : TaftHopf R n q hq) : (a + b) * c = a * c + b * c := by
  ext p; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_; split_ifs <;> ring

private lemma smul_mul_aux (r : R) (a b : TaftHopf R n q hq) : (r • a) * b = r • (a * b) := by
  ext p; simp only [mul_coeff, smul_coeff, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_; split_ifs <;> ring

private lemma mul_smul_aux (r : R) (a b : TaftHopf R n q hq) : a * (r • b) = r • (a * b) := by
  ext p; simp only [mul_coeff, smul_coeff, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_; split_ifs <;> ring

private lemma mul_sum_left {ι : Type*} (s : Finset ι) (f : ι → TaftHopf R n q hq)
    (b : TaftHopf R n q hq) : (∑ k ∈ s, f k) * b = ∑ k ∈ s, f k * b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero_mul_aux b
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, right_distrib_aux, ih]

private lemma mul_sum_right {ι : Type*} (s : Finset ι) (a : TaftHopf R n q hq)
    (f : ι → TaftHopf R n q hq) : a * (∑ k ∈ s, f k) = ∑ k ∈ s, a * f k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact mul_zero_aux a
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, left_distrib_aux, ih]

private lemma mul_assoc_basisElem (i₁ i₂ i₃ : ZMod n) (j₁ j₂ j₃ : Fin n) :
    (basisElem (hq := hq) i₁ j₁ * basisElem i₂ j₂) * basisElem i₃ j₃ =
      basisElem i₁ j₁ * (basisElem i₂ j₂ * basisElem i₃ j₃) := by
  by_cases h123 : j₁.val + j₂.val + j₃.val < n
  · have h12 : j₁.val + j₂.val < n := by omega
    have h23 : j₂.val + j₃.val < n := by omega
    have h123' : j₁.val + (j₂.val + j₃.val) < n := by omega
    rw [basisElem_mul_basisElem, dite_eq_left h12, smul_mul_aux, basisElem_mul_basisElem,
      dite_eq_left h123, basisElem_mul_basisElem i₂ i₃, dite_eq_left h23, mul_smul_aux,
      basisElem_mul_basisElem, dite_eq_left h123', smul_smul, smul_smul]
    congr 1
    · have hmod : q ^ (j₁.val * (i₂ + i₃).val) = q ^ (j₁.val * (i₂.val + i₃.val)) := by
        rw [ZMod.val_add, ← pow_mod_of_pow_eq_one hq.pow_eq_one (j₁.val * ((i₂.val + i₃.val) % n)),
          Nat.mul_mod_mod, pow_mod_of_pow_eq_one hq.pow_eq_one]
      rw [hmod, ← pow_add, ← pow_add]; congr 1; ring
    · congr 1
      · exact add_assoc i₁ i₂ i₃
      · ext; dsimp; omega
  · rw [basisElem_mul_basisElem i₁ i₂, basisElem_mul_basisElem i₂ i₃]
    split_ifs with h12 h23 h23'
    · rw [smul_mul_aux, mul_smul_aux, basisElem_mul_basisElem, dite_eq_right h123,
        basisElem_mul_basisElem, dite_eq_right (by dsimp; omega), smul_zero, smul_zero]
    · rw [smul_mul_aux, basisElem_mul_basisElem, dite_eq_right h123, smul_zero, mul_zero_aux]
    · rw [zero_mul_aux, mul_smul_aux, basisElem_mul_basisElem, dite_eq_right (by dsimp; omega),
        smul_zero]
    · rw [zero_mul_aux, mul_zero_aux]

/-- Associative unital ring structure on `HopfAlgebra.TaftHopf R n q hq`. -/
instance instRing : Ring (TaftHopf R n q hq) where
  left_distrib a b c := by exact left_distrib_aux a b c
  right_distrib a b c := by exact right_distrib_aux a b c
  zero_mul a := by exact zero_mul_aux a
  mul_zero a := by exact mul_zero_aux a
  mul_assoc a b c := by
    rw [← sum_coeff_smul_basisElem a, ← sum_coeff_smul_basisElem b, ← sum_coeff_smul_basisElem c]
    simp only [mul_sum_left, mul_sum_right, smul_mul_aux, mul_smul_aux, mul_assoc_basisElem]
  one_mul a := by
    rw [← sum_coeff_smul_basisElem a, mul_sum_right]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_smul_aux, one_eq_basisElem, basisElem_mul_basisElem, dite_eq_left (by simp)]; simp
  mul_one a := by
    rw [← sum_coeff_smul_basisElem a, mul_sum_left]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_mul_aux, one_eq_basisElem, basisElem_mul_basisElem, dite_eq_left (by simp)]; simp
  natCast_zero := by ext p; simp
  natCast_succ k := by
    ext p; simp only [natCast_coeff, add_coeff, one_coeff]; split_ifs <;> simp
  intCast_ofNat k := by ext p; simp [intCast_coeff, natCast_coeff]; rfl
  intCast_negSucc k := by
    ext p; simp only [intCast_coeff, neg_coeff, natCast_coeff]; split_ifs <;> simp

/-- Associative `R`-algebra structure on `HopfAlgebra.TaftHopf R n q hq`. -/
instance instAlgebra : Algebra R (TaftHopf R n q hq) :=
  Algebra.ofModule (fun r a b ↦ by exact smul_mul_aux r a b)
    (fun r a b ↦ by exact mul_smul_aux r a b)

/-- Coordinate of `algebraMap R (TaftHopf R n q hq) r`. -/
@[simp, grind =]
theorem algebraMap_coeff (r : R) (p : ZMod n × Fin n) :
    (algebraMap R (TaftHopf R n q hq) r).coeff p =
      if p = (0, ⟨0, NeZero.pos n⟩) then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_coeff, one_coeff, smul_eq_mul]; split_ifs <;> simp

/-! ### 3. Generators, defining relations, universal property, counit, and antipode maps -/

/-- Distinguished group-like generator $g = g^1 x^0$ of `HopfAlgebra.TaftHopf R n q hq`. -/
def g : TaftHopf R n q hq := basisElem 1 ⟨0, NeZero.pos n⟩

/-- Distinguished skew-primitive nilpotent generator $x$ of `HopfAlgebra.TaftHopf R n q hq`
(equal to `basisElem 0 ⟨1, h⟩` when $1 < n$, and $0$ when $n = 1$). -/
def x : TaftHopf R n q hq := if h : 1 < n then basisElem 0 ⟨1, h⟩ else 0

/-- Definitional expression for the generator `g`. -/
theorem g_def : (g : TaftHopf R n q hq) = basisElem 1 ⟨0, NeZero.pos n⟩ := rfl

/-- Definitional expression for the generator `x`. -/
theorem x_def : (x : TaftHopf R n q hq) = if h : 1 < n then basisElem 0 ⟨1, h⟩ else 0 := rfl

/-- For $1 < n$, the generator `x` equals the canonical basis element `basisElem 0 ⟨1, hn⟩`. -/
theorem x_eq_basisElem (hn : 1 < n) : (x : TaftHopf R n q hq) = basisElem 0 ⟨1, hn⟩ :=
  dite_eq_left hn

/-- Powers of the generator `g` equal `basisElem (m : ZMod n) ⟨0, NeZero.pos n⟩`. -/
theorem g_pow (m : ℕ) :
    (g : TaftHopf R n q hq) ^ m = basisElem (m : ZMod n) ⟨0, NeZero.pos n⟩ := by
  induction m with
  | zero => simp [one_eq_basisElem]
  | succ m ih =>
    rw [pow_succ, ih, g_def, basisElem_mul_basisElem, dite_eq_left (by simp [NeZero.pos n])]; simp

/-- Defining order relation $g^n = 1$ in `HopfAlgebra.TaftHopf R n q hq`. -/
@[simp, grind =] theorem g_pow_n : (g : TaftHopf R n q hq) ^ n = 1 := by
  rw [g_pow, ZMod.natCast_self, one_eq_basisElem]

/-- Powers $x^m$ for $m < n$ equal `basisElem 0 ⟨m, hm⟩`. -/
theorem x_pow (m : ℕ) (hm : m < n) : (x : TaftHopf R n q hq) ^ m = basisElem 0 ⟨m, hm⟩ := by
  induction m with
  | zero => simp [one_eq_basisElem]
  | succ m ih =>
    have h1n : 1 < n := by omega
    rw [pow_succ, ih (by omega), x_eq_basisElem h1n, basisElem_mul_basisElem, dite_eq_left hm]; simp

/-- Defining nilpotence relation $x^n = 0$ in `HopfAlgebra.TaftHopf R n q hq`. -/
@[simp, grind =] theorem x_pow_n : (x : TaftHopf R n q hq) ^ n = 0 := by
  by_cases h1n : 1 < n
  · have hsplit : (x : TaftHopf R n q hq) ^ n = x ^ ((n - 1) + 1) :=
      congrArg (x ^ ·) (by omega)
    rw [hsplit, pow_succ, x_pow (n - 1) (by omega), x_eq_basisElem h1n,
      basisElem_mul_basisElem, dite_eq_right (by dsimp; omega)]
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1; simp [x_def]

/-- Defining $q$-commutation relation $x g = q \cdot (g x)$ in `HopfAlgebra.TaftHopf R n q hq`. -/
theorem x_mul_g : (x : TaftHopf R n q hq) * g = q • (g * x) := by
  by_cases h1n : 1 < n
  · have : Fact (1 < n) := ⟨h1n⟩
    rw [x_eq_basisElem h1n, g_def, basisElem_mul_basisElem, dite_eq_left (by omega),
      basisElem_mul_basisElem, dite_eq_left (by omega)]
    simp [ZMod.val_one]
  · simp [x_def, h1n]

/-- PBW factorization $g^{i.\mathrm{val}} x^{j.\mathrm{val}} = \mathrm{basisElem}\, i\, j$ in
`HopfAlgebra.TaftHopf R n q hq`. -/
theorem g_pow_mul_x_pow (i : ZMod n) (j : Fin n) :
    (g : TaftHopf R n q hq) ^ i.val * x ^ j.val = basisElem i j := by
  rw [g_pow, x_pow j.val j.isLt, basisElem_mul_basisElem, dite_eq_left (by simp)]; simp

/-- The generator `g` of `HopfAlgebra.TaftHopf R n q hq` as a multiplicative unit with inverse
$g^{n - 1}$. -/
def gUnit : (TaftHopf R n q hq)ˣ where
  val := g
  inv := g ^ (n - 1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos n), g_pow_n]
  inv_val := by rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos n), g_pow_n]

/-- Underlying element of `gUnit` is `g`. -/
@[simp, grind =] theorem val_gUnit : (gUnit (hq := hq) : TaftHopf R n q hq) = g := rfl

/-- Underlying element of `gUnit⁻¹` is `g ^ (n - 1)`. -/
@[simp, grind =] theorem val_inv_gUnit :
    (↑(gUnit (hq := hq))⁻¹ : TaftHopf R n q hq) = g ^ (n - 1) := rfl

/-- Whenever $1 < n$, the Taft algebra $T_n(q)$ is non-commutative: $x g \neq g x$. -/
theorem x_mul_g_ne_g_mul_x (hn : 1 < n) : (x : TaftHopf R n q hq) * g ≠ g * x := by
  intro h
  have hgx : (g : TaftHopf R n q hq) * x = basisElem 1 ⟨1, hn⟩ := by
    rw [g_def, x_eq_basisElem hn, basisElem_mul_basisElem, dite_eq_left (by omega)]; simp
  have hc := congrArg (fun a ↦ a.coeff (1, ⟨1, hn⟩)) h
  rw [x_mul_g, hgx] at hc
  exact hq.ne_one hn (by simpa using hc)

/-- Underlying `R`-linear map of the universal lift out of `HopfAlgebra.TaftHopf R n q hq`,
sending `basisElem i j ↦ G ^ i.val * X ^ j.val`. -/
def liftLinearMap {A : Type*} [Semiring A] [Algebra R A] (G X : A) :
    TaftHopf R n q hq →ₗ[R] A where
  toFun a := ∑ p : ZMod n × Fin n, a.coeff p • (G ^ p.1.val * X ^ p.2.val)
  map_add' _ _ := by simp only [add_coeff, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [smul_coeff, smul_eq_mul, mul_smul, RingHom.id_apply,
    Finset.smul_sum]

/-- Definitional formula for `HopfAlgebra.TaftHopf.liftLinearMap`. -/
theorem liftLinearMap_def {A : Type*} [Semiring A] [Algebra R A] (G X : A)
    (a : TaftHopf R n q hq) :
    liftLinearMap (hq := hq) G X a =
      ∑ p : ZMod n × Fin n, a.coeff p • (G ^ p.1.val * X ^ p.2.val) := rfl

/-- `liftLinearMap G X` evaluates on `basisElem i j` to `G ^ i.val * X ^ j.val`. -/
@[simp, grind =]
theorem liftLinearMap_basisElem {A : Type*} [Semiring A] [Algebra R A] (G X : A)
    (i : ZMod n) (j : Fin n) :
    liftLinearMap (hq := hq) G X (basisElem i j) = G ^ i.val * X ^ j.val := by
  rw [liftLinearMap_def, Finset.sum_eq_single (i, j)
    (fun p _ hp ↦ by simp [basisElem_coeff, hp])
    (fun h ↦ absurd (Finset.mem_univ (i, j)) h)]
  simp

/-- Universal `R`-algebra homomorphism out of `HopfAlgebra.TaftHopf R n q hq` sending `g ↦ G` and
`x ↦ X` for any elements `G, X` in an `R`-algebra `A` satisfying $G^n = 1$, $X^n = 0$, and
$X G = q \cdot (G X)$. -/
def liftAlgHom {A : Type*} [Semiring A] [Algebra R A] (G X : A)
    (hG : G ^ n = 1) (hX : X ^ n = 0) (hXG : X * G = q • (G * X)) :
    TaftHopf R n q hq →ₐ[R] A :=
  AlgHom.ofLinearMap (liftLinearMap G X)
    (by rw [one_eq_basisElem, liftLinearMap_basisElem]; simp)
    (by
      have hm : (LinearMap.mul R (TaftHopf R n q hq)).compr₂ (liftLinearMap (hq := hq) G X) =
          (LinearMap.mul R A).compl₁₂ (liftLinearMap (hq := hq) G X)
            (liftLinearMap (hq := hq) G X) := by
        refine linearMap_ext fun i₁ j₁ ↦ linearMap_ext fun i₂ j₂ ↦ ?_
        change liftLinearMap (hq := hq) G X (basisElem i₁ j₁ * basisElem i₂ j₂) =
          liftLinearMap (hq := hq) G X (basisElem i₁ j₁) *
            liftLinearMap (hq := hq) G X (basisElem i₂ j₂)
        rw [basisElem_mul_basisElem, liftLinearMap_basisElem, liftLinearMap_basisElem]
        have hrhs :
            (G ^ i₁.val * X ^ j₁.val) * (G ^ i₂.val * X ^ j₂.val) =
              q ^ (j₁.val * i₂.val) • (G ^ (i₁ + i₂).val * X ^ (j₁.val + j₂.val)) := by
          calc
            (G ^ i₁.val * X ^ j₁.val) * (G ^ i₂.val * X ^ j₂.val)
                = G ^ i₁.val * (X ^ j₁.val * G ^ i₂.val) * X ^ j₂.val := by simp [mul_assoc]
            _ = G ^ i₁.val * (q ^ (j₁.val * i₂.val) • (G ^ i₂.val * X ^ j₁.val)) * X ^ j₂.val :=
                by rw [pow_mul_pow_of_qCommute hXG]
            _ = q ^ (j₁.val * i₂.val) •
                  ((G ^ i₁.val * G ^ i₂.val) * (X ^ j₁.val * X ^ j₂.val)) := by simp [mul_assoc]
            _ = q ^ (j₁.val * i₂.val) • (G ^ (i₁ + i₂).val * X ^ (j₁.val + j₂.val)) := by
                rw [← pow_add, ← pow_add, ZMod.val_add, pow_mod_of_pow_eq_one hG]
        rw [hrhs]
        split_ifs with hj
        · rw [map_smul, liftLinearMap_basisElem]
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
          rw [hr, pow_add, hX, zero_mul, map_zero, mul_zero, smul_zero]
      exact fun a b ↦ LinearMap.congr_fun (LinearMap.congr_fun hm a) b)

/-- Definitional formula for `HopfAlgebra.TaftHopf.liftAlgHom`. -/
theorem liftAlgHom_def {A : Type*} [Semiring A] [Algebra R A] (G X : A)
    (hG : G ^ n = 1) (hX : X ^ n = 0) (hXG : X * G = q • (G * X)) (a : TaftHopf R n q hq) :
    liftAlgHom (hq := hq) G X hG hX hXG a = liftLinearMap (hq := hq) G X a := rfl

/-- `liftAlgHom G X hG hX hXG` maps `basisElem i j` to `G ^ i.val * X ^ j.val`. -/
@[simp, grind =]
theorem liftAlgHom_basisElem {A : Type*} [Semiring A] [Algebra R A] (G X : A)
    (hG : G ^ n = 1) (hX : X ^ n = 0) (hXG : X * G = q • (G * X)) (i : ZMod n) (j : Fin n) :
    liftAlgHom (hq := hq) G X hG hX hXG (basisElem i j) = G ^ i.val * X ^ j.val :=
  liftLinearMap_basisElem G X i j

/-- `liftAlgHom G X hG hX hXG` maps `g` to `G`. -/
@[simp, grind =]
theorem liftAlgHom_g {A : Type*} [Semiring A] [Algebra R A] (G X : A)
    (hG : G ^ n = 1) (hX : X ^ n = 0) (hXG : X * G = q • (G * X)) :
    liftAlgHom (hq := hq) G X hG hX hXG g = G := by
  rw [g_def, liftAlgHom_basisElem]
  by_cases h1n : 1 < n
  · have : Fact (1 < n) := ⟨h1n⟩; simp [ZMod.val_one]
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1
    have hG1 : G = 1 := by simpa using hG
    simp [hG1]

/-- `liftAlgHom G X hG hX hXG` maps `x` to `X`. -/
@[simp, grind =]
theorem liftAlgHom_x {A : Type*} [Semiring A] [Algebra R A] (G X : A)
    (hG : G ^ n = 1) (hX : X ^ n = 0) (hXG : X * G = q • (G * X)) :
    liftAlgHom (hq := hq) G X hG hX hXG x = X := by
  by_cases h1n : 1 < n
  · rw [x_eq_basisElem h1n, liftAlgHom_basisElem]; simp
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1
    have hX0 : X = 0 := by simpa using hX
    simp [x_def, hX0]

/-- Two `R`-algebra homomorphisms out of `HopfAlgebra.TaftHopf R n q hq` coincide whenever they
agree on the generators `g` and `x`. -/
@[ext]
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {f₁ f₂ : TaftHopf R n q hq →ₐ[R] A} (hg : f₁ g = f₂ g) (hx : f₁ x = f₂ x) : f₁ = f₂ := by
  apply AlgHom.toLinearMap_injective
  refine linearMap_ext fun i j ↦ ?_
  change f₁ (basisElem i j) = f₂ (basisElem i j)
  rw [← g_pow_mul_x_pow i j, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hg, hx]

/-- Uniqueness of the universal `R`-algebra lift out of `HopfAlgebra.TaftHopf R n q hq`. -/
theorem liftAlgHom_unique {A : Type*} [Semiring A] [Algebra R A] (G X : A)
    (hG : G ^ n = 1) (hX : X ^ n = 0) (hXG : X * G = q • (G * X))
    {f : TaftHopf R n q hq →ₐ[R] A} (hg : f g = G) (hx : f x = X) :
    f = liftAlgHom (hq := hq) G X hG hX hXG :=
  algHom_ext (hg.trans (liftAlgHom_g G X hG hX hXG).symm)
    (hx.trans (liftAlgHom_x G X hG hX hXG).symm)

/-- Counit `R`-algebra homomorphism on `HopfAlgebra.TaftHopf R n q hq` sending `g ↦ 1` and
`x ↦ 0`. -/
def counitAlgHom : TaftHopf R n q hq →ₐ[R] R :=
  liftAlgHom 1 0 (one_pow n) (zero_pow (NeZero.ne n)) (by simp)

/-- Definitional evaluation of `counitAlgHom` via `liftLinearMap`. -/
theorem counitAlgHom_def (a : TaftHopf R n q hq) :
    counitAlgHom a = liftLinearMap (hq := hq) (1 : R) 0 a := rfl

/-- `counitAlgHom` evaluates to `1` on `g`. -/
@[simp, grind =] theorem counitAlgHom_g : counitAlgHom (g : TaftHopf R n q hq) = 1 :=
  liftAlgHom_g _ _ _ _ _

/-- `counitAlgHom` evaluates to `0` on `x`. -/
@[simp, grind =] theorem counitAlgHom_x : counitAlgHom (x : TaftHopf R n q hq) = 0 :=
  liftAlgHom_x _ _ _ _ _

private lemma tri_succ (m : ℕ) : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
  cases m with
  | zero => rfl
  | succ k =>
    have hdvd : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + r + 1) * r, by ring⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
    have h1 : (k + 1) * k / 2 + (k + 1) = ((k + 1) * k + 2 * (k + 1)) / 2 := by omega
    have h2 : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by ring
    simpa [Nat.add_sub_cancel] using h1.trans (congrArg (· / 2) h2)

private lemma natCast_sub_one : ((n - 1 : ℕ) : ZMod n) = -1 := by
  have h : ((n - 1 + 1 : ℕ) : ZMod n) = 0 := by
    rw [Nat.sub_add_cancel (NeZero.pos n), ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_one] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma g_inv_mul_x_pow (m : ℕ) :
    ((g : TaftHopf R n q hq) ^ (n - 1) * x) ^ m =
      q ^ ((n - 1) * (m * (m - 1) / 2)) •
        ((g : TaftHopf R n q hq) ^ ((n - 1) * m) * x ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      ((g : TaftHopf R n q hq) ^ (n - 1) * x) ^ (m + 1)
          = ((g : TaftHopf R n q hq) ^ (n - 1) * x) ^ m * (g ^ (n - 1) * x) := pow_succ _ m
      _ = q ^ ((n - 1) * (m * (m - 1) / 2)) •
            (g ^ ((n - 1) * m) * (x ^ m * g ^ (n - 1)) * x) := by
          rw [ih, smul_mul_assoc]; simp only [mul_assoc]
      _ = q ^ ((n - 1) * (m * (m - 1) / 2)) •
            (g ^ ((n - 1) * m) * (q ^ (m * (n - 1)) • (g ^ (n - 1) * x ^ m)) * x) := by
          rw [pow_mul_pow_of_qCommute (x_mul_g (hq := hq)) m (n - 1)]
      _ = q ^ ((n - 1) * ((m + 1) * m / 2)) • (g ^ ((n - 1) * (m + 1)) * x ^ (m + 1)) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add,
            ← mul_assoc (g ^ ((n - 1) * m)), ← pow_add, mul_assoc (g ^ _), ← pow_succ]
          have h1 : (n - 1) * (m * (m - 1) / 2) + m * (n - 1) =
              (n - 1) * ((m + 1) * m / 2) := by rw [← tri_succ m]; ring
          have h2 : (n - 1) * m + (n - 1) = (n - 1) * (m + 1) := by ring
          rw [h1, h2]

private lemma neg_g_inv_mul_x_pow (m : ℕ) :
    (-((g : TaftHopf R n q hq) ^ (n - 1) * x)) ^ m =
      ((-1 : R) ^ m * q ^ ((n - 1) * (m * (m - 1) / 2))) •
        ((g : TaftHopf R n q hq) ^ ((n - 1) * m) * x ^ m) := by
  rw [neg_eq_neg_one_mul, (Commute.neg_one_left _).mul_pow]
  have hcast : (-1 : TaftHopf R n q hq) ^ m = ((-1 : R) ^ m) • (1 : TaftHopf R n q hq) := by
    rw [← Algebra.algebraMap_eq_smul_one, map_pow, map_neg, map_one]
  rw [hcast, smul_mul_assoc, one_mul, g_inv_mul_x_pow, smul_smul]

/-- Antipode of `HopfAlgebra.TaftHopf R n q hq` packaged as an `R`-algebra homomorphism into the
opposite algebra `(TaftHopf R n q hq)ᵐᵒᵖ`, sending $g \mapsto \mathrm{op}(g^{n - 1})$ and
$x \mapsto \mathrm{op}(-g^{n - 1} x)$. -/
def antipodeOpAlgHom : TaftHopf R n q hq →ₐ[R] (TaftHopf R n q hq)ᵐᵒᵖ :=
  liftAlgHom
    (MulOpposite.op ((g : TaftHopf R n q hq) ^ (n - 1)))
    (MulOpposite.op (-((g : TaftHopf R n q hq) ^ (n - 1) * x)))
    (by
      rw [← MulOpposite.op_pow, ← pow_mul, mul_comm, pow_mul, g_pow_n, one_pow,
        MulOpposite.op_one])
    (by
      rw [← MulOpposite.op_pow, neg_g_inv_mul_x_pow, x_pow_n, mul_zero, smul_zero,
        MulOpposite.op_zero])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      congr 1; rw [mul_neg, neg_mul, smul_neg]; congr 1
      rw [mul_assoc, y_mul_pow_of_qCommute (x_mul_g (hq := hq)) (n - 1), mul_smul_comm,
        smul_smul, ← pow_succ', Nat.sub_add_cancel (NeZero.pos n), hq.pow_eq_one, one_smul,
        ← mul_assoc])

/-- Underlying `R`-linear antipode map on `HopfAlgebra.TaftHopf R n q hq`. -/
def antipodeLinearMap : TaftHopf R n q hq →ₗ[R] TaftHopf R n q hq :=
  (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (antipodeOpAlgHom (hq := hq)).toLinearMap

/-- Definitional expression for `HopfAlgebra.TaftHopf.antipodeLinearMap`. -/
theorem antipodeLinearMap_def (a : TaftHopf R n q hq) :
    antipodeLinearMap a = MulOpposite.unop (antipodeOpAlgHom a) := rfl

/-- `antipodeLinearMap` preserves `1`. -/
@[simp, grind =] theorem antipodeLinearMap_one :
    antipodeLinearMap (1 : TaftHopf R n q hq) = 1 := by simp [antipodeLinearMap_def]

/-- `antipodeLinearMap` is anti-multiplicative: $S(a b) = S(b) S(a)$. -/
theorem antipodeLinearMap_mul (a b : TaftHopf R n q hq) :
    antipodeLinearMap (a * b) = antipodeLinearMap b * antipodeLinearMap a := by
  simp [antipodeLinearMap_def, MulOpposite.unop_mul]

/-- `antipodeLinearMap` maps `g` to `g ^ (n - 1)`. -/
@[simp, grind =] theorem antipodeLinearMap_g :
    antipodeLinearMap (g : TaftHopf R n q hq) = g ^ (n - 1) := by
  simp [antipodeLinearMap_def, antipodeOpAlgHom]

/-- `antipodeLinearMap` maps `x` to `-(g ^ (n - 1) * x)`. -/
@[simp, grind =] theorem antipodeLinearMap_x :
    antipodeLinearMap (x : TaftHopf R n q hq) = -(g ^ (n - 1) * x) := by
  simp [antipodeLinearMap_def, antipodeOpAlgHom]

end AlgebraStructure

/-! ### 4. $q$-binomial vanishing at primitive roots of unity -/

section QBinomPrimitiveRoot

variable {R : Type u} [CommRing R] {n : ℕ} {q : R}

/-- At a primitive $n$-th root of unity $q$ in a commutative ring $R$, every $q$-integer $[k]_q$
with $0 < k < n$ is nonzero. -/
theorem qInt_ne_zero_of_isPrimitiveRoot (hq : IsPrimitiveRoot q n) {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) : QAnalogue.qInt q k ≠ 0 := by
  intro h
  have hpow : 1 - q ^ k = 0 := by rw [← QAnalogue.one_sub_mul_qInt, h, mul_zero]
  exact hq.pow_ne_one_of_pos_of_lt (Nat.pos_iff_ne_zero.mp hk0) hkn (sub_eq_zero.mp hpow).symm

/-- At a primitive $n$-th root of unity $q$ with $1 < n$ in an integral domain $R$, the $q$-integer
$[n]_q$ vanishes. -/
theorem qInt_eq_zero_of_isPrimitiveRoot [IsDomain R] (hq : IsPrimitiveRoot q n) (hn : 1 < n) :
    QAnalogue.qInt q n = 0 := by
  have hmul : (1 - q) * QAnalogue.qInt q n = 0 := by
    rw [QAnalogue.one_sub_mul_qInt, hq.pow_eq_one, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hq.ne_one hn).symm)

/-- At a primitive $n$-th root of unity $q$ in an integral domain $R$, every $q$-factorial $[k]_q!$
with $k < n$ is nonzero. -/
theorem qFactorial_ne_zero_of_isPrimitiveRoot [IsDomain R] (hq : IsPrimitiveRoot q n) {k : ℕ}
    (hkn : k < n) : QAnalogue.qFactorial q k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [QAnalogue.qFactorial_succ]
    exact mul_ne_zero (ih (by omega)) (qInt_ne_zero_of_isPrimitiveRoot hq (Nat.succ_pos k) hkn)

/-- At a primitive $n$-th root of unity $q$ in an integral domain $R$, every interior Gaussian
$q$-binomial coefficient $\binom{n}{\ell}_q$ ($0 < \ell < n$) vanishes. -/
theorem qBinom_eq_zero_of_isPrimitiveRoot [IsDomain R] (hq : IsPrimitiveRoot q n) {l : ℕ}
    (hl0 : 0 < l) (hln : l < n) : QAnalogue.qBinom q n l = 0 := by
  have h1n : 1 < n := by omega
  have hfn : QAnalogue.qFactorial q n = 0 := by
    have hn : n = (n - 1) + 1 := by omega
    rw [hn, QAnalogue.qFactorial_succ, ← hn, qInt_eq_zero_of_isPrimitiveRoot hq h1n, mul_zero]
  have hmul :
      QAnalogue.qBinom q n l * (QAnalogue.qFactorial q l * QAnalogue.qFactorial q (n - l)) = 0 := by
    rw [QAnalogue.qBinom_mul_qFactorial q (le_of_lt hln), hfn]
  have hne : QAnalogue.qFactorial q l * QAnalogue.qFactorial q (n - l) ≠ 0 :=
    mul_ne_zero (qFactorial_ne_zero_of_isPrimitiveRoot hq hln)
      (qFactorial_ne_zero_of_isPrimitiveRoot hq (by omega))
  exact (mul_eq_zero.mp hmul).resolve_right hne

end QBinomPrimitiveRoot

/-! ### 5. Bialgebra and Hopf algebra structure over integral domains -/

section DomainHopf

variable {R : Type u} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n] {q : R}
  {hq : IsPrimitiveRoot q n}

omit [IsDomain R] in
private lemma comul_qCommute :
    ((x : TaftHopf R n q hq) ⊗ₜ[R] (1 : TaftHopf R n q hq)) *
        ((g : TaftHopf R n q hq) ⊗ₜ[R] (x : TaftHopf R n q hq)) =
      q • (((g : TaftHopf R n q hq) ⊗ₜ[R] (x : TaftHopf R n q hq)) *
        ((x : TaftHopf R n q hq) ⊗ₜ[R] (1 : TaftHopf R n q hq))) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    x_mul_g, one_mul, mul_one, smul_tmul']

private lemma comul_x_pow_n :
    ((g : TaftHopf R n q hq) ⊗ₜ[R] (x : TaftHopf R n q hq) +
      (x : TaftHopf R n q hq) ⊗ₜ[R] (1 : TaftHopf R n q hq)) ^ n = 0 := by
  rw [add_pow_of_qCommute (comul_qCommute (hq := hq)) n]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hle : l ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl0
  · simp [Algebra.TensorProduct.tmul_pow, x_pow_n]
  · rcases eq_or_lt_of_le hle with rfl | hln
    · simp [Algebra.TensorProduct.tmul_pow, x_pow_n]
    · rw [qBinom_eq_qAnalogueQBinom, qBinom_eq_zero_of_isPrimitiveRoot hq hl0 hln, zero_smul]

/-- Comultiplication `R`-algebra homomorphism on `HopfAlgebra.TaftHopf R n q hq` determined by
$\Delta(g) = g \otimes g$ and $\Delta(x) = g \otimes x + x \otimes 1$. -/
noncomputable def comulAlgHom :
    TaftHopf R n q hq →ₐ[R] TaftHopf R n q hq ⊗[R] TaftHopf R n q hq :=
  liftAlgHom (g ⊗ₜ[R] g) (g ⊗ₜ[R] x + x ⊗ₜ[R] 1)
    (by rw [Algebra.TensorProduct.tmul_pow, g_pow_n]; rfl)
    (by exact comul_x_pow_n (hq := hq))
    (by
      rw [add_mul, mul_add, smul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, x_mul_g, one_mul, mul_one]
      simp only [tmul_smul, smul_tmul'])

/-- Definitional evaluation of `comulAlgHom` via `liftLinearMap`. -/
theorem comulAlgHom_def (a : TaftHopf R n q hq) :
    comulAlgHom a = liftLinearMap (hq := hq) (g ⊗ₜ[R] g) (g ⊗ₜ[R] x + x ⊗ₜ[R] 1) a := rfl

/-- `comulAlgHom` maps `g` to `g ⊗ₜ[R] g`. -/
@[simp, grind =] theorem comulAlgHom_g :
    comulAlgHom (g : TaftHopf R n q hq) = g ⊗ₜ[R] g := liftAlgHom_g _ _ _ _ _

/-- `comulAlgHom` maps `x` to `g ⊗ₜ[R] x + x ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem comulAlgHom_x :
    comulAlgHom (x : TaftHopf R n q hq) = g ⊗ₜ[R] x + x ⊗ₜ[R] 1 := liftAlgHom_x _ _ _ _ _

/-- Canonical `R`-bialgebra structure on `HopfAlgebra.TaftHopf R n q hq` over an integral domain
`R`. -/
noncomputable instance instBialgebra : Bialgebra R (TaftHopf R n q hq) :=
  Bialgebra.ofAlgHom comulAlgHom counitAlgHom
    (algHom_ext (by simp) (by
      simp only [AlgHom.comp_apply, comulAlgHom_x, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, comulAlgHom_g, map_one, Algebra.TensorProduct.one_def, add_tmul,
        tmul_add]
      abel))
    (algHom_ext (by simp) (by simp))
    (algHom_ext (by simp) (by simp))

/-- Comultiplication of `g` in `HopfAlgebra.TaftHopf R n q hq` is `g ⊗ₜ[R] g`. -/
@[simp, grind =] theorem comul_g :
    comul (R := R) (g : TaftHopf R n q hq) = g ⊗ₜ[R] g := comulAlgHom_g

/-- Comultiplication of `x` in `HopfAlgebra.TaftHopf R n q hq` is `g ⊗ₜ[R] x + x ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem comul_x :
    comul (R := R) (x : TaftHopf R n q hq) = g ⊗ₜ[R] x + x ⊗ₜ[R] 1 := comulAlgHom_x

/-- Counit of `g` in `HopfAlgebra.TaftHopf R n q hq` is `1`. -/
@[simp, grind =] theorem counit_g : counit (R := R) (g : TaftHopf R n q hq) = 1 := counitAlgHom_g

/-- Counit of `x` in `HopfAlgebra.TaftHopf R n q hq` is `0`. -/
@[simp, grind =] theorem counit_x : counit (R := R) (x : TaftHopf R n q hq) = 0 := counitAlgHom_x

/-- Counit of a canonical basis element `basisElem i j` is `1` if `j.val = 0` and `0` otherwise. -/
@[simp, grind =]
theorem counit_basisElem (i : ZMod n) (j : Fin n) :
    counit (R := R) (basisElem (hq := hq) i j) = if j.val = 0 then 1 else 0 := by
  change counitAlgHom (basisElem (hq := hq) i j) = _
  rw [counitAlgHom_def, liftLinearMap_basisElem, one_pow, one_mul, zero_pow_eq]

/-- Closed-form comultiplication formula on monomials $g^m x^j$ in `HopfAlgebra.TaftHopf R n q hq`:
$\Delta(g^m x^j) =
\sum_{\ell = 0}^j \binom{j}{\ell}_q g^{m + \ell} x^{j - \ell} \otimes g^m x^\ell$. -/
theorem comul_g_pow_mul_x_pow (m j : ℕ) :
    comul (R := R) ((g : TaftHopf R n q hq) ^ m * x ^ j) =
      ∑ l ∈ Finset.range (j + 1),
        QAnalogue.qBinom q j l •
          (((g : TaftHopf R n q hq) ^ (m + l) * x ^ (j - l)) ⊗ₜ[R]
            ((g : TaftHopf R n q hq) ^ m * x ^ l)) := by
  rw [Bialgebra.comul_mul, Bialgebra.comul_pow, Bialgebra.comul_pow, comul_g, comul_x,
    add_pow_of_qCommute (comul_qCommute (hq := hq)) j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [qBinom_eq_qAnalogueQBinom, mul_smul_comm, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    ← mul_assoc, ← pow_add]

/-- Closed-form comultiplication formula on canonical basis elements `basisElem i j` of
`HopfAlgebra.TaftHopf R n q hq`. -/
theorem comul_basisElem (i : ZMod n) (j : Fin n) :
    comul (R := R) (basisElem (hq := hq) i j) =
      ∑ l : Fin (j.val + 1),
        QAnalogue.qBinom q j.val l.val •
          (basisElem (hq := hq) (i + (l.val : ZMod n)) ⟨j.val - l.val, by omega⟩ ⊗ₜ[R]
            basisElem (hq := hq) i ⟨l.val, by omega⟩) := by
  rw [← g_pow_mul_x_pow i j, comul_g_pow_mul_x_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl : l.val < n := by omega
  have hjml : j.val - l.val < n := by omega
  have h1 : (g : TaftHopf R n q hq) ^ (i.val + l.val) * x ^ (j.val - l.val) =
      basisElem (i + (l.val : ZMod n)) ⟨j.val - l.val, hjml⟩ := by
    rw [g_pow, x_pow _ hjml, basisElem_mul_basisElem, dite_eq_left (by simp [hjml])]
    simp [Nat.cast_add]
  have h2 : (g : TaftHopf R n q hq) ^ i.val * x ^ l.val = basisElem i ⟨l.val, hl⟩ := by
    simpa using g_pow_mul_x_pow (hq := hq) i ⟨l.val, hl⟩
  rw [h1, h2]

/-- The generator `g` of `HopfAlgebra.TaftHopf R n q hq` is group-like. -/
theorem isGroupLikeElem_g : IsGroupLikeElem R (g : TaftHopf R n q hq) := ⟨counit_g, comul_g⟩

/-- Every power $g^m$ of the generator `g` is group-like in `HopfAlgebra.TaftHopf R n q hq`. -/
theorem isGroupLikeElem_g_pow (m : ℕ) : IsGroupLikeElem R ((g : TaftHopf R n q hq) ^ m) where
  counit_eq_one := by rw [Bialgebra.counit_pow, counit_g, one_pow]
  comul_eq_tmul_self := by rw [Bialgebra.comul_pow, comul_g, Algebra.TensorProduct.tmul_pow]

/-- The generator `x` of `HopfAlgebra.TaftHopf R n q hq` is `(g, 1)`-skew-primitive. -/
theorem isSkewPrimitiveElem_x : IsSkewPrimitiveElem R (g : TaftHopf R n q hq) 1 x :=
  ⟨counit_x, comul_x⟩

/-- Whenever $1 < n$, `HopfAlgebra.TaftHopf R n q hq` is non-cocommutative, witnessed by
$\tau(\Delta(x)) \neq \Delta(x)$. -/
theorem comm_comul_x_ne_comul_x (hn : 1 < n) :
    TensorProduct.comm R (TaftHopf R n q hq) (TaftHopf R n q hq)
      (comul (R := R) (x : TaftHopf R n q hq)) ≠ comul (R := R) (x : TaftHopf R n q hq) := by
  intro hcomm
  have : Fact (1 < n) := ⟨hn⟩
  let fg : TaftHopf R n q hq →ₗ[R] R := (basis (hq := hq)).coord (1, ⟨0, NeZero.pos n⟩)
  let fx : TaftHopf R n q hq →ₗ[R] R := (basis (hq := hq)).coord (0, ⟨1, hn⟩)
  let φ : TaftHopf R n q hq ⊗[R] TaftHopf R n q hq →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map fg fx
  have hfg_g : fg g = 1 := by simp [fg, g_def]
  have hfg_x : fg x = 0 := by simp [fg, x_eq_basisElem hn, Module.Basis.coord_apply]
  have hfg_1 : fg 1 = 0 := by simp [fg, one_eq_basisElem, Module.Basis.coord_apply]
  have hfx_x : fx x = 1 := by simp [fx, x_eq_basisElem hn]
  have hfx_g : fx g = 0 := by simp [fx, g_def, Module.Basis.coord_apply]
  have hfx_1 : fx 1 = 0 := by simp [fx, one_eq_basisElem, Module.Basis.coord_apply]
  have hφ := congrArg φ hcomm
  simp only [φ, comul_x, map_add, LinearMap.comp_apply, TensorProduct.comm_tmul,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, hfg_g, hfg_x, hfg_1,
    hfx_x, hfx_g, hfx_1, zero_smul, one_smul, add_zero] at hφ
  exact one_ne_zero hφ.symm

private lemma antipode_rTensor_mul {a b : TaftHopf R n q hq}
    (ha : LinearMap.mul' R _ ((antipodeLinearMap (hq := hq)).rTensor _ (comul (R := R) a)) =
      algebraMap R _ (counit (R := R) a))
    (hb : LinearMap.mul' R _ ((antipodeLinearMap (hq := hq)).rTensor _ (comul (R := R) b)) =
      algebraMap R _ (counit (R := R) b)) :
    LinearMap.mul' R _ ((antipodeLinearMap (hq := hq)).rTensor _ (comul (R := R) (a * b))) =
      algebraMap R _ (counit (R := R) (a * b)) := by
  let ra := Coalgebra.Repr.arbitrary R a; let rb := Coalgebra.Repr.arbitrary R b
  have ha' : ∑ i ∈ ra.index, antipodeLinearMap (ra.left i) * ra.right i =
      algebraMap R _ (counit (R := R) a) := by simpa [← ra.eq, map_sum] using ha
  have hb' : ∑ j ∈ rb.index, antipodeLinearMap (rb.left j) * rb.right j =
      algebraMap R _ (counit (R := R) b) := by simpa [← rb.eq, map_sum] using hb
  rw [Bialgebra.comul_mul, ← ra.eq, ← rb.eq, Finset.sum_mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, antipodeLinearMap_mul]
  rw [Finset.sum_comm]
  calc
    ∑ j ∈ rb.index, ∑ i ∈ ra.index,
        antipodeLinearMap (rb.left j) * antipodeLinearMap (ra.left i) *
          (ra.right i * rb.right j)
        = ∑ j ∈ rb.index, antipodeLinearMap (rb.left j) *
            (∑ i ∈ ra.index, antipodeLinearMap (ra.left i) * ra.right i) * rb.right j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by simp only [mul_assoc]
    _ = algebraMap R _ (counit (R := R) a) *
          ∑ j ∈ rb.index, antipodeLinearMap (rb.left j) * rb.right j := by
          simp_rw [ha', Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [← Algebra.commutes, mul_assoc]
    _ = algebraMap R _ (counit (R := R) (a * b)) := by rw [hb', ← map_mul, Bialgebra.counit_mul]

private lemma antipode_lTensor_mul {a b : TaftHopf R n q hq}
    (ha : LinearMap.mul' R _ ((antipodeLinearMap (hq := hq)).lTensor _ (comul (R := R) a)) =
      algebraMap R _ (counit (R := R) a))
    (hb : LinearMap.mul' R _ ((antipodeLinearMap (hq := hq)).lTensor _ (comul (R := R) b)) =
      algebraMap R _ (counit (R := R) b)) :
    LinearMap.mul' R _ ((antipodeLinearMap (hq := hq)).lTensor _ (comul (R := R) (a * b))) =
      algebraMap R _ (counit (R := R) (a * b)) := by
  let ra := Coalgebra.Repr.arbitrary R a; let rb := Coalgebra.Repr.arbitrary R b
  have ha' : ∑ i ∈ ra.index, ra.left i * antipodeLinearMap (ra.right i) =
      algebraMap R _ (counit (R := R) a) := by simpa [← ra.eq, map_sum] using ha
  have hb' : ∑ j ∈ rb.index, rb.left j * antipodeLinearMap (rb.right j) =
      algebraMap R _ (counit (R := R) b) := by simpa [← rb.eq, map_sum] using hb
  rw [Bialgebra.comul_mul, ← ra.eq, ← rb.eq, Finset.sum_mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply, antipodeLinearMap_mul]
  calc
    ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        ra.left i * rb.left j *
          (antipodeLinearMap (rb.right j) * antipodeLinearMap (ra.right i))
        = ∑ i ∈ ra.index, ra.left i *
            (∑ j ∈ rb.index, rb.left j * antipodeLinearMap (rb.right j)) *
              antipodeLinearMap (ra.right i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc]
    _ = algebraMap R _ (counit (R := R) b) *
          ∑ i ∈ ra.index, ra.left i * antipodeLinearMap (ra.right i) := by
          simp_rw [hb', Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [← Algebra.commutes, mul_assoc]
    _ = algebraMap R _ (counit (R := R) (a * b)) := by
          rw [ha', ← map_mul, mul_comm, Bialgebra.counit_mul]

private lemma antipode_rTensor_pow {a : TaftHopf R n q hq}
    (ha : LinearMap.mul' R _ ((antipodeLinearMap (hq := hq)).rTensor _ (comul (R := R) a)) =
      algebraMap R _ (counit (R := R) a)) (m : ℕ) :
    LinearMap.mul' R _ ((antipodeLinearMap (hq := hq)).rTensor _ (comul (R := R) (a ^ m))) =
      algebraMap R _ (counit (R := R) (a ^ m)) := by
  induction m with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ m ih => rw [pow_succ]; exact antipode_rTensor_mul ih ha

private lemma antipode_lTensor_pow {a : TaftHopf R n q hq}
    (ha : LinearMap.mul' R _ ((antipodeLinearMap (hq := hq)).lTensor _ (comul (R := R) a)) =
      algebraMap R _ (counit (R := R) a)) (m : ℕ) :
    LinearMap.mul' R _ ((antipodeLinearMap (hq := hq)).lTensor _ (comul (R := R) (a ^ m))) =
      algebraMap R _ (counit (R := R) (a ^ m)) := by
  induction m with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ m ih => rw [pow_succ]; exact antipode_lTensor_mul ih ha

/-- Canonical `R`-Hopf algebra structure on `HopfAlgebra.TaftHopf R n q hq` over an integral
domain `R`, with antipode determined by $S(g) = g^{n - 1}$ and $S(x) = -g^{n - 1} x$. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (TaftHopf R n q hq) where
  antipode := antipodeLinearMap
  mul_antipode_rTensor_comul := by
    have hg : LinearMap.mul' R _
        ((antipodeLinearMap (hq := hq)).rTensor _ (comul (R := R) (g : TaftHopf R n q hq))) =
        algebraMap R _ (counit (R := R) (g : TaftHopf R n q hq)) := by
      rw [comul_g, counit_g, LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipodeLinearMap_g,
        ← pow_succ, Nat.sub_add_cancel (NeZero.pos n), g_pow_n, map_one]
    have hx : LinearMap.mul' R _
        ((antipodeLinearMap (hq := hq)).rTensor _ (comul (R := R) (x : TaftHopf R n q hq))) =
        algebraMap R _ (counit (R := R) (x : TaftHopf R n q hq)) := by
      rw [comul_x, counit_x, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLinearMap_g, antipodeLinearMap_x,
        mul_one, add_neg_cancel, map_zero]
    refine linearMap_ext fun i j ↦ ?_
    change LinearMap.mul' R _
        ((antipodeLinearMap (hq := hq)).rTensor _ (comul (R := R) (basisElem i j))) =
      algebraMap R _ (counit (R := R) (basisElem i j))
    rw [← g_pow_mul_x_pow i j]
    exact antipode_rTensor_mul (antipode_rTensor_pow hg i.val) (antipode_rTensor_pow hx j.val)
  mul_antipode_lTensor_comul := by
    have hg : LinearMap.mul' R _
        ((antipodeLinearMap (hq := hq)).lTensor _ (comul (R := R) (g : TaftHopf R n q hq))) =
        algebraMap R _ (counit (R := R) (g : TaftHopf R n q hq)) := by
      rw [comul_g, counit_g, LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipodeLinearMap_g,
        ← pow_succ', Nat.sub_add_cancel (NeZero.pos n), g_pow_n, map_one]
    have hx : LinearMap.mul' R _
        ((antipodeLinearMap (hq := hq)).lTensor _ (comul (R := R) (x : TaftHopf R n q hq))) =
        algebraMap R _ (counit (R := R) (x : TaftHopf R n q hq)) := by
      rw [comul_x, counit_x, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLinearMap_x, antipodeLinearMap_one,
        mul_neg, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (NeZero.pos n), g_pow_n, one_mul,
        mul_one, neg_add_cancel, map_zero]
    refine linearMap_ext fun i j ↦ ?_
    change LinearMap.mul' R _
        ((antipodeLinearMap (hq := hq)).lTensor _ (comul (R := R) (basisElem i j))) =
      algebraMap R _ (counit (R := R) (basisElem i j))
    rw [← g_pow_mul_x_pow i j]
    exact antipode_lTensor_mul (antipode_lTensor_pow hg i.val) (antipode_lTensor_pow hx j.val)

/-- Antipode of `g` in `HopfAlgebra.TaftHopf R n q hq` is $g^{n - 1}$. -/
@[simp, grind =] theorem antipode_g :
    HopfAlgebra.antipode R (g : TaftHopf R n q hq) = g ^ (n - 1) := antipodeLinearMap_g

/-- Antipode of `x` in `HopfAlgebra.TaftHopf R n q hq` is $-g^{n - 1} x$. -/
@[simp, grind =] theorem antipode_x :
    HopfAlgebra.antipode R (x : TaftHopf R n q hq) = -(g ^ (n - 1) * x) := antipodeLinearMap_x

/-- Closed-form antipode formula on canonical basis elements of `HopfAlgebra.TaftHopf R n q hq`:
$S(g^i x^j) = (-1)^j q^{(n - 1) (j (j - 1) / 2 + i j)} g^{-(i + j)} x^j$. -/
theorem antipode_basisElem (i : ZMod n) (j : Fin n) :
    HopfAlgebra.antipode R (basisElem (hq := hq) i j) =
      ((-1 : R) ^ j.val * q ^ ((n - 1) * (j.val * (j.val - 1) / 2 + i.val * j.val))) •
        basisElem (hq := hq) (-(i + (j.val : ZMod n))) j := by
  have hS : ∀ a : TaftHopf R n q hq, HopfAlgebra.antipode R a = antipodeLinearMap a := fun _ ↦ rfl
  have hpow : ∀ (a : TaftHopf R n q hq) (m : ℕ),
      antipodeLinearMap (a ^ m) = (antipodeLinearMap a) ^ m := fun a m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, antipodeLinearMap_mul, ih, pow_succ']
  rw [hS, ← g_pow_mul_x_pow i j, antipodeLinearMap_mul, hpow, hpow, antipodeLinearMap_g,
    antipodeLinearMap_x, neg_g_inv_mul_x_pow, ← pow_mul, smul_mul_assoc, mul_assoc,
    pow_mul_pow_of_qCommute (x_mul_g (hq := hq)) j.val ((n - 1) * i.val), mul_smul_comm,
    smul_smul, ← mul_assoc (g ^ _), ← pow_add, mul_assoc ((-1 : R) ^ _), ← pow_add]
  have hexp :
      (n - 1) * (j.val * (j.val - 1) / 2) + j.val * ((n - 1) * i.val) =
        (n - 1) * (j.val * (j.val - 1) / 2 + i.val * j.val) := by ring
  have hgpow : (g : TaftHopf R n q hq) ^ ((n - 1) * j.val + (n - 1) * i.val) * x ^ j.val =
      basisElem (-(i + (j.val : ZMod n))) j := by
    rw [g_pow, x_pow j.val j.isLt, basisElem_mul_basisElem, dite_eq_left (by simp)]
    simp only [Nat.cast_add, Nat.cast_mul, natCast_sub_one, ZMod.natCast_zmod_val, zero_mul,
      pow_zero, add_zero, one_smul]
    congr 1
    · ring
    · ext; simp
  rw [hexp, hgpow]

/-- Applying the antipode twice fixes `g`: $S(S(g)) = g$. -/
@[grind =]
theorem antipode_sq_g :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (g : TaftHopf R n q hq)) = g := by
  have hS : ∀ a : TaftHopf R n q hq, HopfAlgebra.antipode R a = antipodeLinearMap a := fun _ ↦ rfl
  have hpow : ∀ m : ℕ, antipodeLinearMap ((g : TaftHopf R n q hq) ^ m) = (g ^ (n - 1)) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, antipodeLinearMap_mul, ih, antipodeLinearMap_g, pow_succ']
  rw [antipode_g, hS, hpow, ← pow_mul, g_pow, Nat.cast_mul, natCast_sub_one, neg_one_mul, neg_neg,
    g_def]

/-- Applying the antipode twice scales `x` by `q`: $S(S(x)) = q \cdot x$. -/
@[grind =]
theorem antipode_sq_x :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (x : TaftHopf R n q hq)) = q • x := by
  have hS : ∀ a : TaftHopf R n q hq, HopfAlgebra.antipode R a = antipodeLinearMap a := fun _ ↦ rfl
  have hSg_inv : HopfAlgebra.antipode R ((g : TaftHopf R n q hq) ^ (n - 1)) = g := by
    simpa [antipode_g] using antipode_sq_g (hq := hq)
  rw [antipode_x, map_neg, hS, antipodeLinearMap_mul, ← hS, ← hS, antipode_x, hSg_inv, neg_mul,
    neg_neg, mul_assoc, x_mul_g, mul_smul_comm, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel (NeZero.pos n), g_pow_n, one_mul]

/-! ### 6. Canonical cyclic group subbialgebra and projection -/

/-- Canonical $R$-bialgebra inclusion of the cyclic group algebra
$R[\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})]$ into `HopfAlgebra.TaftHopf R n q hq`,
sending `single (ofAdd i) 1 ↦ basisElem i ⟨0, NeZero.pos n⟩` ($= g^i$). -/
noncomputable def groupInclBialgHom :
    MonoidAlgebra R (Multiplicative (ZMod n)) →ₐc[R] TaftHopf R n q hq :=
  BialgHom.ofAlgHom
    (MonoidAlgebra.lift R (TaftHopf R n q hq) (Multiplicative (ZMod n))
      { toFun := fun m ↦ basisElem (Multiplicative.toAdd m) ⟨0, NeZero.pos n⟩
        map_one' := rfl
        map_mul' := fun m₁ m₂ ↦ by
          change basisElem (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) ⟨0, NeZero.pos n⟩ =
            basisElem (Multiplicative.toAdd m₁) ⟨0, NeZero.pos n⟩ *
              basisElem (Multiplicative.toAdd m₂) ⟨0, NeZero.pos n⟩
          rw [basisElem_mul_basisElem, dite_eq_left (by simp [NeZero.pos n])]; simp })
    (by
      apply MonoidAlgebra.algHom_ext
      · intro m; simp
      · ext)
    (by
      apply MonoidAlgebra.algHom_ext
      · intro m
        simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, MonoidAlgebra.comul_single,
          CommSemiring.comul_apply, TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply,
          Algebra.TensorProduct.map_tmul, MonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk,
          OneHom.coe_mk]
        have hbg : (g : TaftHopf R n q hq) ^ (Multiplicative.toAdd m).val =
            basisElem (Multiplicative.toAdd m) ⟨0, NeZero.pos n⟩ := by
          rw [g_pow, ZMod.natCast_zmod_val]
        rw [← hbg, (isGroupLikeElem_g_pow (hq := hq) _).comul_eq_tmul_self]
      · ext)

/-- Evaluation of `groupInclBialgHom` on `MonoidAlgebra.single (Multiplicative.ofAdd i) r`. -/
@[simp, grind =]
theorem groupInclBialgHom_single (i : ZMod n) (r : R) :
    groupInclBialgHom (hq := hq) (MonoidAlgebra.single (Multiplicative.ofAdd i) r) =
      r • basisElem i ⟨0, NeZero.pos n⟩ := by
  change (MonoidAlgebra.lift R (TaftHopf R n q hq) (Multiplicative (ZMod n)) _)
    (MonoidAlgebra.single (Multiplicative.ofAdd i) r) = _
  simp

/-- Evaluation of `groupInclBialgHom` on `MonoidAlgebra.single (Multiplicative.ofAdd i) 1`. -/
theorem groupInclBialgHom_single_one (i : ZMod n) :
    groupInclBialgHom (hq := hq) (MonoidAlgebra.single (Multiplicative.ofAdd i) 1) =
      basisElem i ⟨0, NeZero.pos n⟩ := by simp

omit [IsDomain R] [NeZero n] in
private lemma single_ofAdd_one_pow (m : ℕ) :
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : R)) ^ m =
      MonoidAlgebra.single (Multiplicative.ofAdd (m : ZMod n)) (1 : R) := by
  induction m with
  | zero => simp [MonoidAlgebra.one_def]
  | succ m ih =>
    rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, Nat.cast_succ]

/-- Canonical $R$-bialgebra projection from `HopfAlgebra.TaftHopf R n q hq` onto the cyclic group
algebra $R[\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})]$, sending `g ↦ single (ofAdd 1) 1` and
`x ↦ 0`. -/
noncomputable def groupProjBialgHom :
    TaftHopf R n q hq →ₐc[R] MonoidAlgebra R (Multiplicative (ZMod n)) :=
  BialgHom.ofAlgHom
    (liftAlgHom (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : R)) 0
      (by rw [single_ofAdd_one_pow, ZMod.natCast_self]; exact (MonoidAlgebra.one_def).symm)
      (zero_pow (NeZero.ne n))
      (by simp))
    (algHom_ext (by simp) (by simp))
    (algHom_ext (by simp [Algebra.TensorProduct.map_tmul]) (by simp))

/-- Definitional evaluation of `groupProjBialgHom` via `liftLinearMap`. -/
theorem groupProjBialgHom_def (a : TaftHopf R n q hq) :
    groupProjBialgHom (hq := hq) a =
      liftLinearMap (hq := hq)
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : R)) 0 a := rfl

/-- `groupProjBialgHom` sends `g` to `MonoidAlgebra.single (Multiplicative.ofAdd 1) 1`. -/
@[simp, grind =] theorem groupProjBialgHom_g :
    groupProjBialgHom (hq := hq) g =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : R) := by
  rw [groupProjBialgHom_def, g_def, liftLinearMap_basisElem]
  by_cases h1n : 1 < n
  · have : Fact (1 < n) := ⟨h1n⟩; simp [ZMod.val_one]
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1
    simp [Subsingleton.elim (Multiplicative.ofAdd (1 : ZMod 1)) 1, MonoidAlgebra.one_def]

/-- `groupProjBialgHom` annihilates `x`. -/
@[simp, grind =] theorem groupProjBialgHom_x : groupProjBialgHom (hq := hq) x = 0 := by
  rw [groupProjBialgHom_def]
  by_cases h1n : 1 < n
  · rw [x_eq_basisElem h1n, liftLinearMap_basisElem]; simp
  · simp [x_def, h1n]

/-- `groupProjBialgHom` sends `basisElem i j` to `single (ofAdd i) 1` when `j.val = 0` and to `0`
otherwise. -/
@[simp, grind =]
theorem groupProjBialgHom_basisElem (i : ZMod n) (j : Fin n) :
    groupProjBialgHom (hq := hq) (basisElem i j) =
      if j.val = 0 then MonoidAlgebra.single (Multiplicative.ofAdd i) (1 : R) else 0 := by
  rw [groupProjBialgHom_def, liftLinearMap_basisElem, single_ofAdd_one_pow, ZMod.natCast_zmod_val,
    zero_pow_eq]
  split_ifs <;> simp

/-- `groupProjBialgHom` is a bialgebra retraction of `groupInclBialgHom`:
`groupProjBialgHom.comp groupInclBialgHom = BialgHom.id R _`. -/
@[simp, grind =]
theorem groupProjBialgHom_comp_groupInclBialgHom :
    (groupProjBialgHom (hq := hq)).comp (groupInclBialgHom (hq := hq)) =
      BialgHom.id R (MonoidAlgebra R (Multiplicative (ZMod n))) := by
  apply MonoidAlgebra.bialgHom_ext
  · intro m
    have hm : m = Multiplicative.ofAdd (Multiplicative.toAdd m) := rfl
    rw [hm, BialgHom.comp_apply, groupInclBialgHom_single, one_smul, groupProjBialgHom_basisElem]
    simp
  · ext

end DomainHopf

/-! ### 7. Equivalence with Sweedler's $H_4$ and concrete witnesses -/

section SweedlerEquiv

/-- Canonical `R`-algebra equivalence between the order-`2` Taft algebra $T_2(-1)$ and Sweedler's
four-dimensional Hopf algebra `HopfAlgebra.SweedlerFour R` over any commutative ring `R`. -/
def sweedlerFourAlgEquiv {R : Type u} [CommRing R] (hq : IsPrimitiveRoot (-1 : R) 2) :
    TaftHopf R 2 (-1) hq ≃ₐ[R] SweedlerFour R :=
  AlgEquiv.ofAlgHom
    (liftAlgHom (hq := hq) (SweedlerFour.g : SweedlerFour R) SweedlerFour.x
      (by rw [sq, SweedlerFour.g_mul_g])
      (by rw [sq, SweedlerFour.x_mul_x])
      (by rw [SweedlerFour.x_mul_g, SweedlerFour.g_mul_x, neg_one_smul]))
    (SweedlerFour.liftAlgHom (g : TaftHopf R 2 (-1) hq) x
      (by rw [x_mul_g, neg_one_smul]) g_pow_n x_pow_n)
    (SweedlerFour.algHom_ext (by simp) (by simp))
    (algHom_ext (by simp) (by simp))

/-- Definitional evaluation of `sweedlerFourAlgEquiv` via `liftLinearMap`. -/
theorem sweedlerFourAlgEquiv_def {R : Type u} [CommRing R] (hq : IsPrimitiveRoot (-1 : R) 2)
    (a : TaftHopf R 2 (-1) hq) :
    sweedlerFourAlgEquiv hq a =
      liftLinearMap (hq := hq) (SweedlerFour.g : SweedlerFour R) SweedlerFour.x a := rfl

/-- `sweedlerFourAlgEquiv hq` maps `g` to `SweedlerFour.g`. -/
@[simp, grind =]
theorem sweedlerFourAlgEquiv_g {R : Type u} [CommRing R] (hq : IsPrimitiveRoot (-1 : R) 2) :
    sweedlerFourAlgEquiv hq g = SweedlerFour.g := by
  rw [sweedlerFourAlgEquiv_def, g_def, liftLinearMap_basisElem]
  simp [ZMod.val_one]

/-- `sweedlerFourAlgEquiv hq` maps `x` to `SweedlerFour.x`. -/
@[simp, grind =]
theorem sweedlerFourAlgEquiv_x {R : Type u} [CommRing R] (hq : IsPrimitiveRoot (-1 : R) 2) :
    sweedlerFourAlgEquiv hq x = SweedlerFour.x := by
  rw [sweedlerFourAlgEquiv_def, x_eq_basisElem (by decide), liftLinearMap_basisElem]
  simp

/-- Canonical `R`-bialgebra (hence Hopf algebra) equivalence $T_2(-1) \simeq_{\mathrm{bialg}} H_4$
over any integral domain `R` containing `-1` as a primitive square root of unity. -/
noncomputable def sweedlerFourBialgEquiv {R : Type u} [CommRing R] [IsDomain R]
    (hq : IsPrimitiveRoot (-1 : R) 2) :
    TaftHopf R 2 (-1) hq ≃ₐc[R] SweedlerFour R :=
  BialgEquiv.ofAlgEquiv (sweedlerFourAlgEquiv hq)
    (algHom_ext (by simp) (by simp))
    (algHom_ext (by simp) (by simp))

/-- Definitional underlying algebra equivalence of `sweedlerFourBialgEquiv`. -/
theorem sweedlerFourBialgEquiv_def {R : Type u} [CommRing R] [IsDomain R]
    (hq : IsPrimitiveRoot (-1 : R) 2) :
    (sweedlerFourBialgEquiv hq : TaftHopf R 2 (-1) hq ≃ₐ[R] SweedlerFour R) =
      sweedlerFourAlgEquiv hq := rfl

/-- `sweedlerFourBialgEquiv hq` sends `g` to `SweedlerFour.g`. -/
@[simp, grind =]
theorem sweedlerFourBialgEquiv_g {R : Type u} [CommRing R] [IsDomain R]
    (hq : IsPrimitiveRoot (-1 : R) 2) :
    sweedlerFourBialgEquiv hq g = SweedlerFour.g := sweedlerFourAlgEquiv_g hq

/-- `sweedlerFourBialgEquiv hq` sends `x` to `SweedlerFour.x`. -/
@[simp, grind =]
theorem sweedlerFourBialgEquiv_x {R : Type u} [CommRing R] [IsDomain R]
    (hq : IsPrimitiveRoot (-1 : R) 2) :
    sweedlerFourBialgEquiv hq x = SweedlerFour.x := sweedlerFourAlgEquiv_x hq

/-- `(sweedlerFourBialgEquiv hq).symm` sends `SweedlerFour.g` to `g`. -/
@[simp, grind =]
theorem sweedlerFourBialgEquiv_symm_g {R : Type u} [CommRing R] [IsDomain R]
    (hq : IsPrimitiveRoot (-1 : R) 2) :
    (sweedlerFourBialgEquiv hq).symm SweedlerFour.g = g := by
  apply EquivLike.injective (sweedlerFourBialgEquiv hq)
  simp

/-- `(sweedlerFourBialgEquiv hq).symm` sends `SweedlerFour.x` to `x`. -/
@[simp, grind =]
theorem sweedlerFourBialgEquiv_symm_x {R : Type u} [CommRing R] [IsDomain R]
    (hq : IsPrimitiveRoot (-1 : R) 2) :
    (sweedlerFourBialgEquiv hq).symm SweedlerFour.x = x := by
  apply EquivLike.injective (sweedlerFourBialgEquiv hq)
  simp

/-- Concrete nontriviality witness on `ℚ`: $T_2(-1)$ over `ℚ` is nontrivial. -/
theorem nontrivial_rat_two
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    Nontrivial (TaftHopf ℚ 2 (-1) hq) :=
  inferInstance

/-- Concrete dimension witness on `ℚ`: $\dim_{\mathbb{Q}} T_2(-1) = 4$. -/
theorem finrank_rat_two
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    Module.finrank ℚ (TaftHopf ℚ 2 (-1) hq) = 4 := by
  simpa using finrank_eq (hq := hq)

/-- Concrete non-commutativity witness on `ℚ`: $x g \neq g x$ in $T_2(-1)$. -/
theorem x_mul_g_ne_g_mul_x_rat_two
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    (x : TaftHopf ℚ 2 (-1) hq) * g ≠ g * x :=
  x_mul_g_ne_g_mul_x (hq := hq) (by decide)

/-- Concrete non-cocommutativity witness on `ℚ`: $\tau(\Delta(x)) \neq \Delta(x)$ in $T_2(-1)$. -/
theorem comm_comul_x_ne_comul_x_rat_two
    (hq : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)) :
    TensorProduct.comm ℚ (TaftHopf ℚ 2 (-1) hq) (TaftHopf ℚ 2 (-1) hq)
        (comul (R := ℚ) (x : TaftHopf ℚ 2 (-1) hq)) ≠
      comul (R := ℚ) (x : TaftHopf ℚ 2 (-1) hq) :=
  comm_comul_x_ne_comul_x (hq := hq) (by decide)

end SweedlerEquiv

end TaftHopf

end HopfAlgebra
