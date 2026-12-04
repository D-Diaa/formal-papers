module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Symmetry Invariants of the Dwork Hypersurface Pencil

This module develops the finite projective symmetry group of the Dwork hypersurface family
$W_t(X_0, \dots, X_{N-1}) = \sum_{i=0}^{N-1} X_i^N - N t \prod_{i=0}^{N-1} X_i$, its semidirect
interaction with coordinate permutations, and Fermat Griffiths Jacobian invariants under
standard Lean axioms (Harris, Shepherd-Barron, and Taylor, *Annals of Mathematics* 171 (2010),
Section 1, p. 783; Katz, *Algebra, Arithmetic, and Geometry*, Progr. Math. 270 (2009), Section 2):

1. **Zero-sum group $H_N$ and projective group $G_N = H_N / \Delta_N$**:
   `dworkZeroSumAddSubgroup N`, `dworkDiagAddSubgroup N`, `DworkProjectiveGroup N`, and additive
   equivalences `dworkZeroSumAddEquiv`, `dworkDiagAddEquiv`, `dworkProjectiveAddEquiv`
   (`G_N ≃+ (Fin (N - 2) → ZMod N)` for $N \ge 2$), giving $|H_N| = N^{N-1}$, $|\Delta_N| = N$,
   and $|G_N| = N^{N-2}$ ($1, 3, 16, 125$ at $N = 2, 3, 4, 5$).
2. **Action of $H_N$ and $\mathfrak{S}_N$ on the coordinate ring and Dwork polynomial**:
   `dworkDiagAlgEquiv` fixes $\sum_i X_i^N$, scales $\prod_i X_i$ by
   $\zeta^{(\sum_i a_i).\mathrm{val}}$, fixes `dworkSymPoly N t` for $a \in H_N$, and commutes
   semidirectly with `MvPolynomial.rename`.
3. **$H_N$-invariant monomials and rank $N - 1$ Griffiths Jacobian invariants**:
   `forall_dworkZeroSum_fixes_monomial_iff`, `FermatJacobianSpace N K` of dimension $(N - 1)^N$,
   `fermatJacInvariantSubmodule` of dimension $N - 1$, and $1$-dimensional Hodge pieces.
4. **Concrete $N = 2, 3, 4, 5$ evaluations, sharpness, and $\mathbb{F}_{11}$ witness**:
   explicit dimension evaluations ($1024 \to 4$ at $N = 5$), `dworkDiagAlgEquiv_dworkSymPoly_ne`,
   and `dwork_quintic_mod11_witness`.

## Main declarations

* `dworkZeroSumAddSubgroup`, `dworkDiagAddSubgroup`, `DworkProjectiveGroup`,
  `dworkProjectiveAddEquiv`, `card_dworkProjectiveGroup`, `dworkSymPoly`, `dworkDiagAlgEquiv`,
  `dworkDiagAlgEquiv_dworkSymPoly_of_mem`, `forall_dworkZeroSum_fixes_monomial_iff`,
  `FermatJacobianSpace`, `fermatJacInvariantSubmodule`, `finrank_fermatJacInvariantSubmodule`,
  `fermatInvariantGradedPiece`, `finrank_fermatInvariantGradedPiece`,
  `dworkDiagAlgEquiv_dworkSymPoly_ne`

## Source correspondence

* Harris, Shepherd-Barron, and Taylor, *Annals of Mathematics* 171 (2010), Section 1, p. 783;
  Katz, *Algebra, Arithmetic, and Geometry*, Progr. Math. 270 (2009), Section 2; `.tex` labels:
  - `\label{def:fsi-groups}`: `dworkCoordSum`, `dworkZeroSumAddSubgroup`,
    `const_one_mem_dworkZeroSumAddSubgroup`, `dworkDiagAddSubgroup`, `DworkProjectiveGroup`
  - `\label{thm:fsi-group-structure}`: `dworkZeroSumAddEquiv`, `dworkDiagAddEquiv`,
    `dworkProjectiveAddEquiv`, `card_dworkZeroSumAddSubgroup`, `card_dworkDiagAddSubgroup`,
    `card_dworkProjectiveGroup`
  - `\label{prop:fsi-group-small-n}`: `card_dworkProjectiveGroup_two`,
    `card_dworkProjectiveGroup_three`, `card_dworkProjectiveGroup_four`,
    `card_dworkProjectiveGroup_five`, `card_dworkZeroSumAddSubgroup_five`
  - `\label{def:fsi-dwork-poly-action}`: `dworkSymPoly`, `dworkDiagAlgEquiv`
  - `\label{thm:fsi-dwork-poly-invariance}`: `dworkDiagAlgEquiv_sum_X_pow`,
    `dworkDiagAlgEquiv_prod_X`, `dworkDiagAlgEquiv_dworkSymPoly_of_mem`, `rename_dworkSymPoly`
  - `\label{thm:fsi-semidirect-commutation}`: `rename_dworkDiagAlgEquiv_apply`,
    `dworkDiagAlgEquiv_rename_apply`, `renameEquiv_conj_dworkDiagAlgEquiv`,
    `dworkPermProjectiveEquiv`
  - `\label{thm:fsi-monomial-invariance}`: `dworkDiagAlgEquiv_prod_X_pow`,
    `forall_zeroSum_pairing_eq_zero_iff`, `forall_dworkZeroSum_fixes_monomial_iff`
  - `\label{def:fsi-fermat-jacobian}`: `FermatJacobianSpace`, `dworkJacWeight`,
    `dworkJacLinearEquiv`, `fermatJacToMvPoly`, `fermatDiagTuple`, `fermatDiagBasisVec`,
    `fermatJacInvariantSubmodule`, `fermatGriffithsPiece`, `fermatInvariantGradedPiece`
  - `\label{thm:fsi-jacobian-invariants}`: `finrank_fermatJacobianSpace`,
    `dworkDiagAlgEquiv_fermatJacToMvPoly`, `fermatJacInvariantLinearEquiv`,
    `fermatJacInvariantBasis`, `span_fermatDiagBasisVec_eq_invariant`,
    `finrank_fermatJacInvariantSubmodule`, `fermatInvariantGradedLinearEquiv`,
    `span_singleton_eq_fermatInvariantGradedPiece`, `finrank_fermatInvariantGradedPiece`,
    `iSup_fermatInvariantGradedPiece_eq`
  - `\label{prop:fsi-jacobian-small-n}`: `finrank_fermatJacInvariantSubmodule_three`,
    `finrank_fermatJacInvariantSubmodule_four`, `finrank_fermatJacInvariantSubmodule_five`,
    `finrank_fermatJacobianSpace_five`
  - `\label{thm:fsi-sharpness}`: `dworkDiagAlgEquiv_dworkSymPoly_eq_iff`,
    `dworkDiagAlgEquiv_dworkSymPoly_ne`, `exists_dworkDiagAlgEquiv_dworkSymPoly_ne`,
    `dwork_quintic_mod11_witness`
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.FiniteSymmetryInvariants

/-! ### 1. Zero-sum exponent subgroup $H_N$, diagonal subgroup $\Delta_N$, and $G_N$ -/

/-- Sum of coordinates $\sum_{i=0}^{N-1} a_i \in \mathbb{Z}/N\mathbb{Z}$ of an exponent tuple. -/
def dworkCoordSum (N : ℕ) (a : Fin N → ZMod N) : ZMod N := ∑ i : Fin N, a i

/-- Definitional unfolding of `dworkCoordSum`. -/
theorem dworkCoordSum_def (N : ℕ) (a : Fin N → ZMod N) : dworkCoordSum N a = ∑ i : Fin N, a i :=
  rfl

@[simp] theorem dworkCoordSum_zero (N : ℕ) : dworkCoordSum N 0 = 0 := by simp [dworkCoordSum]

@[simp] theorem dworkCoordSum_add (N : ℕ) (a b : Fin N → ZMod N) :
    dworkCoordSum N (a + b) = dworkCoordSum N a + dworkCoordSum N b := by
  simp [dworkCoordSum, Finset.sum_add_distrib]

@[simp] theorem dworkCoordSum_neg (N : ℕ) (a : Fin N → ZMod N) :
    dworkCoordSum N (-a) = -dworkCoordSum N a := by
  simp [dworkCoordSum, Finset.sum_neg_distrib]

/-- Constant coordinate tuple $(c, c, \dots, c) \in (\mathbb{Z}/N\mathbb{Z})^N$. -/
def dworkDiagVec (N : ℕ) (c : ZMod N) : Fin N → ZMod N := fun _ ↦ c

/-- Definitional unfolding of `dworkDiagVec`. -/
theorem dworkDiagVec_def (N : ℕ) (c : ZMod N) : dworkDiagVec N c = fun _ ↦ c := rfl

@[simp] theorem dworkDiagVec_apply (N : ℕ) (c : ZMod N) (i : Fin N) : dworkDiagVec N c i = c := rfl

/-- Every constant tuple in $(\mathbb{Z}/N\mathbb{Z})^N$ has coordinate sum $N \cdot c = 0$. -/
@[simp] theorem dworkCoordSum_dworkDiagVec (N : ℕ) (c : ZMod N) :
    dworkCoordSum N (dworkDiagVec N c) = 0 := by simp [dworkCoordSum, dworkDiagVec]

/-- The zero-sum exponent subgroup
$H_N = \{a \in (\mathbb{Z}/N\mathbb{Z})^N \mid \sum_{i=0}^{N-1} a_i = 0\}$. -/
def dworkZeroSumAddSubgroup (N : ℕ) : AddSubgroup (Fin N → ZMod N) where
  carrier := {a | ∑ i : Fin N, a i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i : Fin N, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  neg_mem' {a} ha := by
    change ∑ i : Fin N, -a i = 0
    rw [Finset.sum_neg_distrib, ha, neg_zero]

/-- Membership criterion for `dworkZeroSumAddSubgroup`. -/
theorem mem_dworkZeroSumAddSubgroup_iff {N : ℕ} {a : Fin N → ZMod N} :
    a ∈ dworkZeroSumAddSubgroup N ↔ ∑ i : Fin N, a i = 0 := Iff.rfl

/-- Every constant coordinate tuple $(c, \dots, c)$ belongs to `dworkZeroSumAddSubgroup N`. -/
theorem const_mem_dworkZeroSumAddSubgroup (N : ℕ) (c : ZMod N) :
    (fun _ : Fin N ↦ c) ∈ dworkZeroSumAddSubgroup N := by
  rw [mem_dworkZeroSumAddSubgroup_iff]
  simp

/-- The all-ones tuple $(1, \dots, 1)$ belongs to `dworkZeroSumAddSubgroup N`. -/
theorem const_one_mem_dworkZeroSumAddSubgroup (N : ℕ) :
    (fun _ : Fin N ↦ (1 : ZMod N)) ∈ dworkZeroSumAddSubgroup N :=
  const_mem_dworkZeroSumAddSubgroup N 1

/-- Additive homomorphism embedding $\mathbb{Z}/N\mathbb{Z}$ diagonally into $H_N$. -/
def dworkDiagAddMonoidHom (N : ℕ) : ZMod N →+ dworkZeroSumAddSubgroup N where
  toFun c := ⟨dworkDiagVec N c, const_mem_dworkZeroSumAddSubgroup N c⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- Coordinate evaluation of `dworkDiagAddMonoidHom`. -/
theorem dworkDiagAddMonoidHom_coe_apply (N : ℕ) (c : ZMod N) (i : Fin N) :
    ((dworkDiagAddMonoidHom N c : dworkZeroSumAddSubgroup N) : Fin N → ZMod N) i = c := rfl

/-- For $N \neq 0$, the diagonal embedding $\mathbb{Z}/N\mathbb{Z} \to H_N$ is injective. -/
theorem dworkDiagAddMonoidHom_injective (N : ℕ) [NeZero N] :
    Function.Injective (dworkDiagAddMonoidHom N) :=
  fun _ _ h ↦ congr_arg (fun x : dworkZeroSumAddSubgroup N ↦ x.1 (0 : Fin N)) h

/-- The diagonal subgroup $\Delta_N \le H_N$ of constant coordinate tuples. -/
def dworkDiagAddSubgroup (N : ℕ) : AddSubgroup (dworkZeroSumAddSubgroup N) :=
  (dworkDiagAddMonoidHom N).range

/-- Membership criterion for `dworkDiagAddSubgroup N`. -/
theorem mem_dworkDiagAddSubgroup_iff {N : ℕ} {x : dworkZeroSumAddSubgroup N} :
    x ∈ dworkDiagAddSubgroup N ↔ ∃ c : ZMod N, ∀ i : Fin N, x.1 i = c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun _ ↦ rfl⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Subtype.ext (funext fun i ↦ (hc i).symm)⟩

/-- Constructive additive equivalence $\mathbb{Z}/N\mathbb{Z} \simeq_+ \Delta_N$ for $N \neq 0$. -/
def dworkDiagAddEquiv (N : ℕ) [NeZero N] : ZMod N ≃+ dworkDiagAddSubgroup N where
  toFun c := ⟨dworkDiagAddMonoidHom N c, ⟨c, rfl⟩⟩
  invFun x := x.1.1 (0 : Fin N)
  left_inv _ := rfl
  right_inv x := by
    rcases x.2 with ⟨c, hc⟩
    ext i
    have h0 : x.1.1 (0 : Fin N) = c := congr_arg (fun y ↦ y.1 (0 : Fin N)) hc.symm
    have hi : x.1.1 i = c := congr_arg (fun y ↦ y.1 i) hc.symm
    exact h0.trans hi.symm
  map_add' _ _ := rfl

/-- The projective Dwork symmetry group $G_N = H_N / \Delta_N$. -/
abbrev DworkProjectiveGroup (N : ℕ) : Type :=
  dworkZeroSumAddSubgroup N ⧸ dworkDiagAddSubgroup N

private lemma sum_fin_split_last {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : Fin N → M) :
    ∑ j : Fin N, f j =
      (∑ i : Fin (N - 1), f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩) +
        f ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
  have hN : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  let e : Fin (N - 1 + 1) ≃ Fin N := finCongr hN
  rw [← Equiv.sum_comp e f, Fin.sum_univ_castSucc]
  rfl

/-- Constructive additive equivalence $H_N \simeq_+ (\mathbb{Z}/N\mathbb{Z})^{N-1}$ projecting
onto the first $N - 1$ coordinates. -/
def dworkZeroSumAddEquiv (N : ℕ) [NeZero N] :
    dworkZeroSumAddSubgroup N ≃+ (Fin (N - 1) → ZMod N) where
  toFun a i := a.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩
  invFun v :=
    ⟨fun j ↦ if h : j.val < N - 1 then v ⟨j.val, h⟩ else -∑ i : Fin (N - 1), v i, by
      rw [mem_dworkZeroSumAddSubgroup_iff, sum_fin_split_last]
      have hinit :
          (∑ i : Fin (N - 1),
              (if h : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ : Fin N).val < N - 1
                then v ⟨i.val, h⟩ else -∑ k : Fin (N - 1), v k)) =
            ∑ i : Fin (N - 1), v i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.isLt]
      rw [hinit]
      simp⟩
  left_inv a := by
    ext j
    change (if h : j.val < N - 1 then a.1 ⟨j.val, _⟩ else _) = a.1 j
    by_cases hj : j.val < N - 1
    · simp [hj]
    · have hj_eq : j.val = N - 1 := by
        have hlt : j.val < N := j.isLt
        omega
      have ha_sum : ∑ k : Fin N, a.1 k = 0 := a.2
      rw [sum_fin_split_last] at ha_sum
      have hlast_eq :
          a.1 ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ =
            -∑ i : Fin (N - 1), a.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ :=
        eq_neg_of_add_eq_zero_right ha_sum
      have hj_fin : j = ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := Fin.ext hj_eq
      simp [hj_fin, hlast_eq]
  right_inv v := by
    ext i
    change (if h : i.val < N - 1 then v ⟨i.val, h⟩ else _) = v i
    simp [i.isLt]
  map_add' _ _ := rfl

/-- Constructive additive equivalence $G_N \simeq_+ (\mathbb{Z}/N\mathbb{Z})^{N-2}$ for $N \ge 2$,
normalizing each coset representative in $H_N / \Delta_N$ at coordinate $N - 2$. -/
def dworkProjectiveAddEquiv (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    DworkProjectiveGroup N ≃+ (Fin (N - 2) → ZMod N) where
  toFun :=
    QuotientAddGroup.lift (dworkDiagAddSubgroup N)
      { toFun := fun a i ↦ a.1 ⟨i.val, by omega⟩ - a.1 ⟨N - 2, by omega⟩
        map_zero' := by
          ext i
          simp
        map_add' := fun a b ↦ by
          ext i
          change (a.1 _ + b.1 _) - (a.1 _ + b.1 _) = (a.1 _ - a.1 _) + (b.1 _ - b.1 _)
          abel }
      (by
        intro x hx
        rcases mem_dworkDiagAddSubgroup_iff.mp hx with ⟨c, hc⟩
        rw [AddMonoidHom.mem_ker]
        ext i
        change x.1 ⟨i.val, _⟩ - x.1 ⟨N - 2, _⟩ = 0
        rw [hc, hc, sub_self])
  invFun w :=
    QuotientAddGroup.mk
      ((dworkZeroSumAddEquiv N).symm fun k ↦ if hk : k.val < N - 2 then w ⟨k.val, hk⟩ else 0)
  left_inv q := by
    refine QuotientAddGroup.induction_on q fun a ↦ ?_
    set c : ZMod N := a.1 ⟨N - 2, by omega⟩
    set pad : Fin (N - 1) → ZMod N := fun k ↦
      if hk : k.val < N - 2 then a.1 ⟨k.val, by omega⟩ - c else 0
    set y : dworkZeroSumAddSubgroup N := a - dworkDiagAddMonoidHom N c
    have hy_eq : (dworkZeroSumAddEquiv N).symm pad = y := by
      apply (dworkZeroSumAddEquiv N).injective
      rw [AddEquiv.apply_symm_apply]
      ext k
      by_cases hk : k.val < N - 2
      · simp [pad, hk, dworkZeroSumAddEquiv, y, c, dworkDiagAddMonoidHom_coe_apply]
      · have hk_eq : k.val = N - 2 := by
          have hlt : k.val < N - 1 := k.isLt
          omega
        have hfin :
            (⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le N 1)⟩ : Fin N) =
              ⟨N - 2, by omega⟩ :=
          Fin.ext hk_eq
        change pad k = a.1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le N 1)⟩ - c
        simp [pad, hk, hfin, c]
    change QuotientAddGroup.mk ((dworkZeroSumAddEquiv N).symm pad) = QuotientAddGroup.mk a
    rw [hy_eq, QuotientAddGroup.eq]
    refine ⟨c, ?_⟩
    ext j
    change c = -(a.1 j - c) + a.1 j
    abel
  right_inv w := by
    set pad : Fin (N - 1) → ZMod N := fun k ↦ if hk : k.val < N - 2 then w ⟨k.val, hk⟩ else 0
    set x := (dworkZeroSumAddEquiv N).symm pad
    have hx : dworkZeroSumAddEquiv N x = pad :=
      AddEquiv.apply_symm_apply (dworkZeroSumAddEquiv N) pad
    ext i
    have hi_val : x.1 ⟨i.val, by omega⟩ = w i := by
      have h1 := congr_fun hx ⟨i.val, by omega⟩
      simpa [dworkZeroSumAddEquiv, pad, i.isLt] using h1
    have hlast_val : x.1 ⟨N - 2, by omega⟩ = 0 := by
      have h2 := congr_fun hx ⟨N - 2, by omega⟩
      simpa [dworkZeroSumAddEquiv, pad] using h2
    change x.1 ⟨i.val, _⟩ - x.1 ⟨N - 2, _⟩ = w i
    rw [hi_val, hlast_val, sub_zero]
  map_add' := map_add _

/-- Exact cardinality $|H_N| = N^{N-1}$ of the zero-sum exponent subgroup for $N \neq 0$. -/
theorem card_dworkZeroSumAddSubgroup (N : ℕ) [NeZero N] :
    Nat.card (dworkZeroSumAddSubgroup N) = N ^ (N - 1) := by
  rw [Nat.card_congr (dworkZeroSumAddEquiv N).toEquiv, Nat.card_pi]
  simp

/-- Exact cardinality $|\Delta_N| = N$ of the diagonal subgroup for $N \neq 0$. -/
theorem card_dworkDiagAddSubgroup (N : ℕ) [NeZero N] :
    Nat.card (dworkDiagAddSubgroup N) = N := by
  rw [← Nat.card_congr (dworkDiagAddEquiv N).toEquiv, Nat.card_zmod]

/-- Exact cardinality $|G_N| = N^{N-2}$ of the projective Dwork symmetry group for $N \ge 2$. -/
theorem card_dworkProjectiveGroup {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Nat.card (DworkProjectiveGroup N) = N ^ (N - 2) := by
  rw [Nat.card_congr (dworkProjectiveAddEquiv N hN).toEquiv, Nat.card_pi]
  simp

/-- At $N = 2$, the projective Dwork symmetry group $G_2$ has order $2^0 = 1$. -/
theorem card_dworkProjectiveGroup_two : Nat.card (DworkProjectiveGroup 2) = 1 := by
  simpa using card_dworkProjectiveGroup (by norm_num : 2 ≤ 2)

/-- At $N = 3$ (the Hesse cubic pencil of elliptic curves), $|G_3| = 3^1 = 3$. -/
theorem card_dworkProjectiveGroup_three : Nat.card (DworkProjectiveGroup 3) = 3 := by
  simpa using card_dworkProjectiveGroup (by norm_num : 2 ≤ 3)

/-- At $N = 4$ (the Dwork quartic pencil of K3 surfaces), $|G_4| = 4^2 = 16$. -/
theorem card_dworkProjectiveGroup_four : Nat.card (DworkProjectiveGroup 4) = 16 := by
  rw [card_dworkProjectiveGroup (by norm_num : 2 ≤ 4)]
  norm_num

/-- At $N = 5$ (the Dwork quintic pencil of Calabi-Yau threefolds), $|G_5| = 5^3 = 125$. -/
theorem card_dworkProjectiveGroup_five : Nat.card (DworkProjectiveGroup 5) = 125 := by
  rw [card_dworkProjectiveGroup (by norm_num : 2 ≤ 5)]
  norm_num

/-- At $N = 5$, the ambient zero-sum exponent group $H_5$ has order $5^4 = 625$. -/
theorem card_dworkZeroSumAddSubgroup_five : Nat.card (dworkZeroSumAddSubgroup 5) = 625 := by
  rw [card_dworkZeroSumAddSubgroup 5]
  norm_num

/-! ### 2. Action of $H_N$ and $\mathfrak{S}_N$ on the Dwork polynomial and coordinate ring -/

/-- The homogeneous defining polynomial
$W_t(X_0, \dots, X_{N-1}) = \sum_{i=0}^{N-1} X_i^N - N t \prod_{i=0}^{N-1} X_i$ of the degree-$N$
Dwork hypersurface family in $\mathbb{P}^{N-1}$. -/
noncomputable def dworkSymPoly {R : Type*} [CommRing R] (N : ℕ) (t : R) :
    MvPolynomial (Fin N) R :=
  (∑ i : Fin N, (MvPolynomial.X i) ^ N) -
    MvPolynomial.C ((N : R) * t) * ∏ i : Fin N, MvPolynomial.X i

/-- Definitional unfolding of `dworkSymPoly`. -/
theorem dworkSymPoly_def {R : Type*} [CommRing R] (N : ℕ) (t : R) :
    dworkSymPoly N t =
      (∑ i : Fin N, (MvPolynomial.X i) ^ N) -
        MvPolynomial.C ((N : R) * t) * ∏ i : Fin N, MvPolynomial.X i :=
  rfl

/-- At $t = 0$, the Dwork polynomial specializes to the Fermat polynomial
$\sum_{i=0}^{N-1} X_i^N$. -/
@[simp]
theorem dworkSymPoly_zero {R : Type*} [CommRing R] (N : ℕ) :
    dworkSymPoly N (0 : R) = ∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ N := by
  simp [dworkSymPoly]

private lemma pow_mod_eq_pow {M : Type*} [CommMonoid M] {N : ℕ} {ζ : M} (hζ : ζ ^ N = 1)
    (m : ℕ) : ζ ^ (m % N) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m N]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma zmod_pow_add_eq_mul {M : Type*} [CommMonoid M] {N : ℕ} [NeZero N] {ζ : M}
    (hζ : ζ ^ N = 1) (x y : ZMod N) : ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add, pow_mod_eq_pow hζ, pow_add]

private lemma zmod_pow_sum_eq_prod {M : Type*} [CommMonoid M] {N : ℕ} [NeZero N] {ζ : M}
    (hζ : ζ ^ N = 1) {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    ζ ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, ζ ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, zmod_pow_add_eq_mul hζ, ih]

private lemma zmod_pow_neg_mul_self {M : Type*} [CommMonoid M] {N : ℕ} [NeZero N] {ζ : M}
    (hζ : ζ ^ N = 1) (x : ZMod N) : ζ ^ (-x).val * ζ ^ x.val = 1 := by
  rw [← zmod_pow_add_eq_mul hζ, neg_add_cancel, ZMod.val_zero, pow_zero]

/-- Diagonal $R$-algebra automorphism of $R[X_0, \dots, X_{N-1}]$ associated with an $N$-th root
of unity $\zeta \in R^\times$ ($\zeta^N = 1$) and tuple $a \in (\mathbb{Z}/N\mathbb{Z})^N$,
sending $X_i \mapsto \zeta^{a_i} X_i$. -/
noncomputable def dworkDiagAlgEquiv {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : (ζ : R) ^ N = 1) (a : Fin N → ZMod N) :
    MvPolynomial (Fin N) R ≃ₐ[R] MvPolynomial (Fin N) R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin N ↦ MvPolynomial.C ((ζ : R) ^ (a i).val) * MvPolynomial.X i)
    (MvPolynomial.aeval fun i : Fin N ↦
      MvPolynomial.C ((ζ : R) ^ ((-a) i).val) * MvPolynomial.X i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      have hN : NeZero N := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Pi.neg_apply]
      rw [← mul_assoc, ← map_mul, zmod_pow_neg_mul_self hζ (a i), map_one, one_mul])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      have hN : NeZero N := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Pi.neg_apply]
      rw [← mul_assoc, ← map_mul, mul_comm ((ζ : R) ^ (a i).val),
        zmod_pow_neg_mul_self hζ (a i), map_one, one_mul])

/-- Action of `dworkDiagAlgEquiv` on coordinate generators $X_i$. -/
theorem dworkDiagAlgEquiv_X {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ) (hζ : (ζ : R) ^ N = 1)
    (a : Fin N → ZMod N) (i : Fin N) :
    dworkDiagAlgEquiv ζ hζ a (MvPolynomial.X i) =
      MvPolynomial.C ((ζ : R) ^ (a i).val) * MvPolynomial.X i := by simp [dworkDiagAlgEquiv]

/-- Action of `dworkDiagAlgEquiv` on scalar constants $C(r)$. -/
theorem dworkDiagAlgEquiv_C {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ) (hζ : (ζ : R) ^ N = 1)
    (a : Fin N → ZMod N) (r : R) :
    dworkDiagAlgEquiv ζ hζ a (MvPolynomial.C r) = MvPolynomial.C r := by simp [dworkDiagAlgEquiv]

/-- At $a = 0$, `dworkDiagAlgEquiv` is the identity $R$-algebra automorphism. -/
@[simp] theorem dworkDiagAlgEquiv_zero {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : (ζ : R) ^ N = 1) : dworkDiagAlgEquiv ζ hζ 0 = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro p
  have hhom : (dworkDiagAlgEquiv ζ hζ 0).toAlgHom = AlgHom.id R (MvPolynomial (Fin N) R) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hN : NeZero N := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
    simp [dworkDiagAlgEquiv_X]
  exact AlgHom.congr_fun hhom p

/-- Group-action law for `dworkDiagAlgEquiv`: addition in $(\mathbb{Z}/N\mathbb{Z})^N$ corresponds
to composition of diagonal automorphisms. -/
theorem dworkDiagAlgEquiv_add_apply {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : (ζ : R) ^ N = 1) (a b : Fin N → ZMod N) (p : MvPolynomial (Fin N) R) :
    dworkDiagAlgEquiv ζ hζ (a + b) p =
      dworkDiagAlgEquiv ζ hζ a (dworkDiagAlgEquiv ζ hζ b p) := by
  have hhom :
      (dworkDiagAlgEquiv ζ hζ (a + b)).toAlgHom =
        (dworkDiagAlgEquiv ζ hζ a).toAlgHom.comp (dworkDiagAlgEquiv ζ hζ b).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    have hN : NeZero N := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
    change dworkDiagAlgEquiv ζ hζ (a + b) (MvPolynomial.X i) =
      dworkDiagAlgEquiv ζ hζ a (dworkDiagAlgEquiv ζ hζ b (MvPolynomial.X i))
    rw [dworkDiagAlgEquiv_X, dworkDiagAlgEquiv_X, map_mul, dworkDiagAlgEquiv_C,
      dworkDiagAlgEquiv_X, ← mul_assoc, ← map_mul, Pi.add_apply, zmod_pow_add_eq_mul hζ,
      mul_comm ((ζ : R) ^ (a i).val)]
  exact AlgHom.congr_fun hhom p

/-- Inverse of `dworkDiagAlgEquiv` corresponds to negating the exponent tuple $a$. -/
theorem dworkDiagAlgEquiv_symm {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : (ζ : R) ^ N = 1) (a : Fin N → ZMod N) :
    (dworkDiagAlgEquiv ζ hζ a).symm = dworkDiagAlgEquiv ζ hζ (-a) := by
  apply AlgEquiv.ext
  intro _
  rfl

/-- Every diagonal automorphism `dworkDiagAlgEquiv ζ hζ a` fixes the Fermat sum
$\sum_{i=0}^{N-1} X_i^N$, regardless of whether $\sum_i a_i = 0$. -/
theorem dworkDiagAlgEquiv_sum_X_pow {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : (ζ : R) ^ N = 1) (a : Fin N → ZMod N) :
    dworkDiagAlgEquiv ζ hζ a (∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ N) =
      ∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ N := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_pow, dworkDiagAlgEquiv_X, mul_pow, ← map_pow, ← pow_mul, mul_comm (a i).val N,
    pow_mul, hζ, one_pow, map_one, one_mul]

/-- `dworkDiagAlgEquiv ζ hζ a` scales $\prod_{i=0}^{N-1} X_i$ by
$\zeta^{(\sum_i a_i).\mathrm{val}}$. -/
theorem dworkDiagAlgEquiv_prod_X {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : (ζ : R) ^ N = 1) (a : Fin N → ZMod N) :
    dworkDiagAlgEquiv ζ hζ a (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R)) =
      MvPolynomial.C ((ζ : R) ^ (∑ i : Fin N, a i).val) *
        ∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) := by
  cases N with
  | zero => simp
  | succ n =>
    rw [map_prod]
    simp_rw [dworkDiagAlgEquiv_X]
    rw [Finset.prod_mul_distrib, ← map_prod, ← zmod_pow_sum_eq_prod hζ]

/-- Every element $a \in H_N$ fixes the Dwork polynomial `dworkSymPoly N t` identically. -/
theorem dworkDiagAlgEquiv_dworkSymPoly_of_mem {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : (ζ : R) ^ N = 1) {a : Fin N → ZMod N} (ha : a ∈ dworkZeroSumAddSubgroup N) (t : R) :
    dworkDiagAlgEquiv ζ hζ a (dworkSymPoly N t) = dworkSymPoly N t := by
  rw [dworkSymPoly_def, map_sub, dworkDiagAlgEquiv_sum_X_pow, map_mul, dworkDiagAlgEquiv_C,
    dworkDiagAlgEquiv_prod_X]
  have hsum : ∑ i : Fin N, a i = 0 := ha
  have hval : (∑ i : Fin N, a i).val = 0 := by
    rw [hsum]
    cases N with
    | zero => rfl
    | succ n => exact ZMod.val_zero
  rw [hval, pow_zero, map_one, one_mul]

/-- Coordinate permutations preserve the Fermat sum $\sum_{i=0}^{N-1} X_i^N$. -/
theorem rename_sum_X_pow {N : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin N)) :
    MvPolynomial.rename σ (∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ N) =
      ∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ N := by
  rw [map_sum]
  simp only [map_pow, MvPolynomial.rename_X]
  exact Equiv.sum_comp σ fun i : Fin N ↦ (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ N

/-- Coordinate permutations preserve the coordinate product $\prod_{i=0}^{N-1} X_i$. -/
theorem rename_prod_X {N : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin N)) :
    MvPolynomial.rename σ (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R)) =
      ∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) := by
  rw [map_prod]
  simp only [MvPolynomial.rename_X]
  exact Equiv.prod_comp σ fun i : Fin N ↦ (MvPolynomial.X i : MvPolynomial (Fin N) R)

/-- Every coordinate permutation $\sigma \in \mathfrak{S}_N$ fixes `dworkSymPoly N t`. -/
theorem rename_dworkSymPoly {N : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin N)) (t : R) :
    MvPolynomial.rename σ (dworkSymPoly N t) = dworkSymPoly N t := by
  rw [dworkSymPoly_def, map_sub, rename_sum_X_pow, map_mul, MvPolynomial.rename_C, rename_prod_X]

/-- Coordinate permutations preserve membership in `dworkZeroSumAddSubgroup N`. -/
theorem comp_perm_mem_dworkZeroSumAddSubgroup_iff {N : ℕ} (σ : Equiv.Perm (Fin N))
    (a : Fin N → ZMod N) :
    a ∘ σ ∈ dworkZeroSumAddSubgroup N ↔ a ∈ dworkZeroSumAddSubgroup N := by
  simp only [mem_dworkZeroSumAddSubgroup_iff, Function.comp_apply]
  rw [Equiv.sum_comp σ a]

/-- Semidirect commutation relation: pushing `dworkDiagAlgEquiv` past `MvPolynomial.rename σ`
permutes the exponent tuple by $\sigma^{-1}$. -/
theorem rename_dworkDiagAlgEquiv_apply {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : (ζ : R) ^ N = 1) (σ : Equiv.Perm (Fin N)) (a : Fin N → ZMod N)
    (p : MvPolynomial (Fin N) R) :
    MvPolynomial.rename σ (dworkDiagAlgEquiv ζ hζ a p) =
      dworkDiagAlgEquiv ζ hζ (a ∘ σ.symm) (MvPolynomial.rename σ p) := by
  have hhom :
      (MvPolynomial.rename σ).comp (dworkDiagAlgEquiv ζ hζ a).toAlgHom =
        (dworkDiagAlgEquiv ζ hζ (a ∘ σ.symm)).toAlgHom.comp (MvPolynomial.rename σ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [dworkDiagAlgEquiv_X]
  exact AlgHom.congr_fun hhom p

/-- Equivalent form of the semidirect commutation relation moving `dworkDiagAlgEquiv` inside
`MvPolynomial.rename σ`. -/
theorem dworkDiagAlgEquiv_rename_apply {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : (ζ : R) ^ N = 1) (σ : Equiv.Perm (Fin N)) (a : Fin N → ZMod N)
    (p : MvPolynomial (Fin N) R) :
    dworkDiagAlgEquiv ζ hζ a (MvPolynomial.rename σ p) =
      MvPolynomial.rename σ (dworkDiagAlgEquiv ζ hζ (a ∘ σ) p) := by
  rw [rename_dworkDiagAlgEquiv_apply, show (a ∘ σ) ∘ σ.symm = a from funext fun _ ↦ by simp]

/-- Bundled conjugation identity in $\mathrm{Aut}_R(R[X_0, \dots, X_{N-1}])$ expressing the
semidirect action of $\mathfrak{S}_N$ on diagonal automorphisms. -/
theorem renameEquiv_conj_dworkDiagAlgEquiv {N : ℕ} {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : (ζ : R) ^ N = 1) (σ : Equiv.Perm (Fin N)) (a : Fin N → ZMod N) :
    (MvPolynomial.renameEquiv R σ.symm).trans
        ((dworkDiagAlgEquiv ζ hζ a).trans (MvPolynomial.renameEquiv R σ)) =
      dworkDiagAlgEquiv ζ hζ (a ∘ σ.symm) := by
  refine AlgEquiv.ext fun p ↦ ?_
  simp only [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply]
  rw [rename_dworkDiagAlgEquiv_apply, MvPolynomial.rename_rename]
  simp

/-- Induced additive automorphism of the projective Dwork group $G_N = H_N / \Delta_N$ induced by
a coordinate permutation $\sigma \in \mathfrak{S}_N$. -/
def dworkPermProjectiveEquiv {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    DworkProjectiveGroup N ≃+ DworkProjectiveGroup N :=
  QuotientAddGroup.congr (dworkDiagAddSubgroup N) (dworkDiagAddSubgroup N)
    { toFun := fun x ↦
        ⟨x.1 ∘ σ.symm, (comp_perm_mem_dworkZeroSumAddSubgroup_iff σ.symm x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1 ∘ σ, (comp_perm_mem_dworkZeroSumAddSubgroup_iff σ x.1).mpr x.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      map_add' := fun _ _ ↦ rfl }
    (by
      ext x
      simp only [AddSubgroup.mem_map, mem_dworkDiagAddSubgroup_iff]
      refine ⟨fun ⟨_, ⟨c, hy⟩, h⟩ ↦ ⟨c, fun i ↦ ?_⟩, fun ⟨c, hx⟩ ↦ ?_⟩
      · rw [← h]
        exact hy (σ.symm i)
      · exact ⟨⟨dworkDiagVec N c, const_mem_dworkZeroSumAddSubgroup N c⟩, ⟨c, fun _ ↦ rfl⟩,
          Subtype.ext (funext fun i ↦ (hx i).symm)⟩)

/-! ### 3. $H_N$-invariant monomials over primitive $N$-th roots of unity -/

/-- `dworkDiagAlgEquiv` scales any monomial $\prod_{i=0}^{N-1} X_i^{e_i}$ by
$\zeta^{(\sum_i a_i e_i).\mathrm{val}}$. -/
theorem dworkDiagAlgEquiv_prod_X_pow {N : ℕ} [NeZero N] {K : Type*} [CommRing K] (ζ : Kˣ)
    (hζ : (ζ : K) ^ N = 1) (a : Fin N → ZMod N) (e : Fin N → ℕ) :
    dworkDiagAlgEquiv ζ hζ a (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ e i) =
      MvPolynomial.C ((ζ : K) ^ (∑ i : Fin N, a i * (e i : ZMod N)).val) *
        ∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ e i := by
  rw [map_prod]
  have hterm :
      ∀ i : Fin N,
        dworkDiagAlgEquiv ζ hζ a ((MvPolynomial.X i : MvPolynomial (Fin N) K) ^ e i) =
          MvPolynomial.C ((ζ : K) ^ (a i * (e i : ZMod N)).val) *
            (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ e i := by
    intro i
    rw [map_pow, dworkDiagAlgEquiv_X, mul_pow, ← map_pow, ← pow_mul]
    have hexp : (ζ : K) ^ ((a i).val * e i) = (ζ : K) ^ (a i * (e i : ZMod N)).val := by
      rw [ZMod.val_mul, pow_mod_eq_pow hζ, ZMod.val_natCast]
      conv_lhs => rw [← Nat.div_add_mod (e i) N]
      rw [mul_add, pow_add]
      have hmulN : (ζ : K) ^ ((a i).val * (N * (e i / N))) = 1 := by
        rw [show (a i).val * (N * (e i / N)) = N * ((a i).val * (e i / N)) by ring,
          pow_mul, hζ, one_pow]
      rw [hmulN, one_mul]
    rw [hexp]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, ← map_prod, ← zmod_pow_sum_eq_prod hζ]

private lemma C_mul_prod_X_pow_eq_self_iff {N : ℕ} {K : Type*} [CommRing K] (c : K)
    (e : Fin N → ℕ) :
    MvPolynomial.C c * (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ e i) =
        ∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ e i ↔ c = 1 := by
  refine ⟨fun h ↦ ?_, fun hc ↦ by rw [hc, map_one, one_mul]⟩
  simpa using congr_arg (MvPolynomial.aeval (fun _ : Fin N ↦ (1 : K))) h

private lemma prim_pow_val_eq_one_iff {N : ℕ} [NeZero N] {M : Type*} [CommMonoid M] {ζ : M}
    (hprim : IsPrimitiveRoot ζ N) (x : ZMod N) : ζ ^ x.val = 1 ↔ x = 0 := by
  refine ⟨fun hpow ↦ ?_, fun hx ↦ by rw [hx, ZMod.val_zero, pow_zero]⟩
  exact (ZMod.val_eq_zero x).mp
    (Nat.eq_zero_of_dvd_of_lt (hprim.dvd_of_pow_eq_one x.val hpow) (ZMod.val_lt x))

/-- Exact orthogonality of `dworkZeroSumAddSubgroup N`: a tuple $w \in (\mathbb{Z}/N\mathbb{Z})^N$
pairs to zero against every $a \in H_N$ if and only if $w$ is constant across coordinates. -/
theorem forall_zeroSum_pairing_eq_zero_iff {N : ℕ} [NeZero N] (w : Fin N → ZMod N) :
    (∀ a : dworkZeroSumAddSubgroup N, ∑ i : Fin N, a.1 i * w i = 0) ↔
      ∀ i j : Fin N, w i = w j := by
  constructor
  · intro h i j
    by_cases hij : i = j
    · rw [hij]
    · let aVec : Fin N → ZMod N := fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0)
      have haMem : aVec ∈ dworkZeroSumAddSubgroup N := by
        rw [mem_dworkZeroSumAddSubgroup_iff]
        simp [aVec, Finset.sum_sub_distrib]
      have hpair := h ⟨aVec, haMem⟩
      have hcalc : ∑ k : Fin N, aVec k * w k = w i - w j := by
        simp [aVec, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mp (hcalc ▸ hpair)
  · intro hconst a
    calc
      ∑ i : Fin N, a.1 i * w i = ∑ i : Fin N, a.1 i * w (0 : Fin N) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hconst i (0 : Fin N)]
      _ = (∑ i : Fin N, a.1 i) * w (0 : Fin N) := (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [a.2, zero_mul]

/-- Single-element monomial invariance criterion for a primitive $N$-th root of unity. -/
theorem dworkDiagAlgEquiv_prod_X_pow_eq_self_iff {N : ℕ} [NeZero N] {K : Type*} [CommRing K]
    {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) (a : Fin N → ZMod N) (e : Fin N → ℕ) :
    dworkDiagAlgEquiv ζ hprim.pow_eq_one a
        (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ e i) =
      ∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ e i ↔
      ∑ i : Fin N, a i * (e i : ZMod N) = 0 := by
  rw [dworkDiagAlgEquiv_prod_X_pow ζ hprim.pow_eq_one a e, C_mul_prod_X_pow_eq_self_iff,
    prim_pow_val_eq_one_iff hprim]

/-- Exact $H_N$-monomial invariance criterion: when $\zeta$ is a primitive $N$-th root of unity,
a monomial $\prod_{i=0}^{N-1} X_i^{e_i}$ is fixed by every $a \in H_N$ if and only if all
exponents $e_i$ are pairwise congruent modulo $N$. -/
theorem forall_dworkZeroSum_fixes_monomial_iff {N : ℕ} [NeZero N] {K : Type*} [CommRing K]
    {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) (e : Fin N → ℕ) :
    (∀ a : dworkZeroSumAddSubgroup N,
        dworkDiagAlgEquiv ζ hprim.pow_eq_one a.1
            (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ e i) =
          ∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ e i) ↔
      ∀ i j : Fin N, (e i : ZMod N) = (e j : ZMod N) := by
  simp_rw [dworkDiagAlgEquiv_prod_X_pow_eq_self_iff hprim]
  exact forall_zeroSum_pairing_eq_zero_iff fun i ↦ (e i : ZMod N)

/-! ### 4. Rank $N - 1$ Griffiths Jacobian invariants and 1-dimensional graded Hodge pieces -/

/-- Underlying $K$-vector space of the Fermat ($t = 0$) Griffiths Jacobian Artinian algebra
$K[X_0, \dots, X_{N-1}] / (X_0^{N-1}, \dots, X_{N-1}^{N-1})$. -/
abbrev FermatJacobianSpace (N : ℕ) (K : Type*) := (Fin N → Fin (N - 1)) → K

/-- Total dimension of `FermatJacobianSpace N K` is $(N - 1)^N$. -/
theorem finrank_fermatJacobianSpace (N : ℕ) (K : Type*) [Field K] :
    Module.finrank K (FermatJacobianSpace N K) = (N - 1) ^ N := by
  rw [Module.finrank_eq_card_basis (Pi.basisFun K (Fin N → Fin (N - 1)))]
  simp

/-- Character weight $\sum_{i=0}^{N-1} a_i e_i \in \mathbb{Z}/N\mathbb{Z}$ on coordinate $e$. -/
def dworkJacWeight (N : ℕ) (a : Fin N → ZMod N) (e : Fin N → Fin (N - 1)) : ZMod N :=
  ∑ i : Fin N, a i * ((e i).val : ZMod N)

/-- Definitional unfolding of `dworkJacWeight`. -/
theorem dworkJacWeight_def (N : ℕ) (a : Fin N → ZMod N) (e : Fin N → Fin (N - 1)) :
    dworkJacWeight N a e = ∑ i : Fin N, a i * ((e i).val : ZMod N) := rfl

@[simp] theorem dworkJacWeight_zero (N : ℕ) (e : Fin N → Fin (N - 1)) :
    dworkJacWeight N 0 e = 0 := by simp [dworkJacWeight]

/-- Diagonal $K$-linear automorphism of `FermatJacobianSpace N K` induced by $\zeta$ and $a$. -/
def dworkJacLinearEquiv {N : ℕ} {K : Type*} [CommRing K] (ζ : Kˣ) (hζ : (ζ : K) ^ N = 1)
    (a : Fin N → ZMod N) : FermatJacobianSpace N K ≃ₗ[K] FermatJacobianSpace N K where
  toFun f e := (ζ : K) ^ (dworkJacWeight N a e).val * f e
  invFun f e := (ζ : K) ^ (dworkJacWeight N (-a) e).val * f e
  map_add' f g := funext fun e ↦ mul_add _ (f e) (g e)
  map_smul' _ _ := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv f := by
    ext e
    dsimp only
    cases N with
    | zero => simp [dworkJacWeight]
    | succ n =>
      have hneg : dworkJacWeight (n + 1) (-a) e = -dworkJacWeight (n + 1) a e := by
        simp [dworkJacWeight, neg_mul, Finset.sum_neg_distrib]
      rw [hneg, ← mul_assoc, zmod_pow_neg_mul_self hζ, one_mul]
  right_inv f := by
    ext e
    dsimp only
    cases N with
    | zero => simp [dworkJacWeight]
    | succ n =>
      have hneg : dworkJacWeight (n + 1) (-a) e = -dworkJacWeight (n + 1) a e := by
        simp [dworkJacWeight, neg_mul, Finset.sum_neg_distrib]
      rw [hneg, ← mul_assoc, mul_comm ((ζ : K) ^ (dworkJacWeight (n + 1) a e).val),
        zmod_pow_neg_mul_self hζ, one_mul]

/-- Coordinate evaluation of `dworkJacLinearEquiv`. -/
theorem dworkJacLinearEquiv_apply {N : ℕ} {K : Type*} [CommRing K] (ζ : Kˣ)
    (hζ : (ζ : K) ^ N = 1) (a : Fin N → ZMod N) (f : FermatJacobianSpace N K)
    (e : Fin N → Fin (N - 1)) :
    dworkJacLinearEquiv ζ hζ a f e = (ζ : K) ^ (dworkJacWeight N a e).val * f e := rfl

@[simp] theorem dworkJacLinearEquiv_zero {N : ℕ} {K : Type*} [CommRing K] (ζ : Kˣ)
    (hζ : (ζ : K) ^ N = 1) :
    dworkJacLinearEquiv ζ hζ 0 = LinearEquiv.refl K (FermatJacobianSpace N K) := by
  ext f e
  cases N with
  | zero => simp [dworkJacLinearEquiv_apply, dworkJacWeight]
  | succ n => simp [dworkJacLinearEquiv_apply]

/-- Canonical $K$-linear monomial lift from `FermatJacobianSpace N K` into
`MvPolynomial (Fin N) K` sending each coordinate $e$ to $\prod_{i=0}^{N-1} X_i^{e_i}$. -/
noncomputable def fermatJacToMvPoly (N : ℕ) (K : Type*) [CommRing K] :
    FermatJacobianSpace N K →ₗ[K] MvPolynomial (Fin N) K where
  toFun f :=
    ∑ e : Fin N → Fin (N - 1),
      f e • ∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ (e i).val
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

/-- Equivariance of `fermatJacToMvPoly`: `dworkDiagAlgEquiv` restricts on reduced monomials to
`dworkJacLinearEquiv`. -/
theorem dworkDiagAlgEquiv_fermatJacToMvPoly {N : ℕ} [NeZero N] {K : Type*} [CommRing K] (ζ : Kˣ)
    (hζ : (ζ : K) ^ N = 1) (a : Fin N → ZMod N) (f : FermatJacobianSpace N K) :
    dworkDiagAlgEquiv ζ hζ a (fermatJacToMvPoly N K f) =
      fermatJacToMvPoly N K (dworkJacLinearEquiv ζ hζ a f) := by
  simp only [fermatJacToMvPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [dworkDiagAlgEquiv_prod_X_pow ζ hζ a fun i ↦ (e i).val, dworkJacLinearEquiv_apply,
    dworkJacWeight_def, Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    ← mul_assoc, ← map_mul, mul_comm (f e)]

/-- Diagonal exponent tuple $e_k = (k, k, \dots, k) \in \mathrm{Fin}(N - 1)^N$. -/
def fermatDiagTuple (N : ℕ) (k : Fin (N - 1)) : Fin N → Fin (N - 1) := fun _ ↦ k

@[simp] theorem fermatDiagTuple_apply (N : ℕ) (k : Fin (N - 1)) (i : Fin N) :
    fermatDiagTuple N k i = k := rfl

/-- For $N \neq 0$, `fermatDiagTuple N` is injective. -/
theorem fermatDiagTuple_injective (N : ℕ) [NeZero N] :
    Function.Injective (fermatDiagTuple N) := fun _ _ h ↦ congr_fun h (0 : Fin N)

/-- Basis indicator vector in `FermatJacobianSpace N K` supported on $e_k = (k, \dots, k)$. -/
def fermatDiagBasisVec (N : ℕ) (K : Type*) [CommRing K] (k : Fin (N - 1)) :
    FermatJacobianSpace N K := fun e ↦ if e = fermatDiagTuple N k then 1 else 0

/-- Definitional unfolding of `fermatDiagBasisVec`. -/
theorem fermatDiagBasisVec_def (N : ℕ) (K : Type*) [CommRing K] (k : Fin (N - 1)) :
    fermatDiagBasisVec N K k = fun e ↦ if e = fermatDiagTuple N k then 1 else 0 := rfl

/-- The $K$-submodule of $H_N$-invariant elements in `FermatJacobianSpace N K`. -/
def fermatJacInvariantSubmodule {N : ℕ} {K : Type*} [CommRing K] (ζ : Kˣ)
    (hζ : (ζ : K) ^ N = 1) : Submodule K (FermatJacobianSpace N K) where
  carrier := {f | ∀ a : dworkZeroSumAddSubgroup N, dworkJacLinearEquiv ζ hζ a.1 f = f}
  zero_mem' _ := map_zero _
  add_mem' {f g} hf hg a := by rw [map_add, hf a, hg a]
  smul_mem' r {f} hf a := by rw [map_smul, hf a]

/-- Membership criterion for `fermatJacInvariantSubmodule`. -/
theorem mem_fermatJacInvariantSubmodule_iff {N : ℕ} {K : Type*} [CommRing K] {ζ : Kˣ}
    {hζ : (ζ : K) ^ N = 1} {f : FermatJacobianSpace N K} :
    f ∈ fermatJacInvariantSubmodule ζ hζ ↔
      ∀ a : dworkZeroSumAddSubgroup N, dworkJacLinearEquiv ζ hζ a.1 f = f :=
  Iff.rfl

/-- Every diagonal basis vector `fermatDiagBasisVec N K k` is invariant under $H_N$. -/
theorem fermatDiagBasisVec_mem_invariant {N : ℕ} {K : Type*} [CommRing K] (ζ : Kˣ)
    (hζ : (ζ : K) ^ N = 1) (k : Fin (N - 1)) :
    fermatDiagBasisVec N K k ∈ fermatJacInvariantSubmodule ζ hζ := by
  intro a
  ext e
  rw [dworkJacLinearEquiv_apply, fermatDiagBasisVec_def]
  by_cases he : e = fermatDiagTuple N k
  · subst he
    have hw : dworkJacWeight N a.1 (fermatDiagTuple N k) = 0 := by
      simp only [dworkJacWeight_def, fermatDiagTuple_apply]
      rw [← Finset.sum_mul, a.2, zero_mul]
    have hval : (dworkJacWeight N a.1 (fermatDiagTuple N k)).val = 0 := by
      rw [hw]
      cases N with
      | zero => rfl
      | succ n => exact ZMod.val_zero
    simp [hval]
  · simp [he]

private lemma fin_sub_one_natCast_inj {N : ℕ} {u v : Fin (N - 1)}
    (h : (u.val : ZMod N) = (v.val : ZMod N)) : u = v := by
  have hu : u.val < N := Nat.lt_of_lt_of_le u.isLt (Nat.sub_le N 1)
  have hv : v.val < N := Nat.lt_of_lt_of_le v.isLt (Nat.sub_le N 1)
  have hval := congr_arg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hval
  exact Fin.ext hval

/-- Over an integral domain with a primitive $N$-th root of unity, an element of
`FermatJacobianSpace N K` is $H_N$-invariant iff it vanishes off the diagonal tuples. -/
theorem mem_fermatJacInvariantSubmodule_iff_support_diag {N : ℕ} [NeZero N] {K : Type*}
    [CommRing K] [IsDomain K] {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N)
    (f : FermatJacobianSpace N K) :
    f ∈ fermatJacInvariantSubmodule ζ hprim.pow_eq_one ↔
      ∀ e : Fin N → Fin (N - 1), (∃ i j : Fin N, e i ≠ e j) → f e = 0 := by
  constructor
  · intro hf e ⟨i, j, hij⟩
    by_contra hfe
    have hall : ∀ a : dworkZeroSumAddSubgroup N, dworkJacWeight N a.1 e = 0 := by
      intro a
      have hae := congr_fun (hf a) e
      rw [dworkJacLinearEquiv_apply] at hae
      have hsub : ((ζ : K) ^ (dworkJacWeight N a.1 e).val - 1) * f e = 0 := by
        rw [sub_mul, one_mul, hae, sub_self]
      rcases mul_eq_zero.mp hsub with hpow1 | hzero
      · exact (prim_pow_val_eq_one_iff hprim _).mp (sub_eq_zero.mp hpow1)
      · exact False.elim (hfe hzero)
    have hconst :=
      (forall_zeroSum_pairing_eq_zero_iff fun idx ↦ ((e idx).val : ZMod N)).mp hall
    exact hij (fin_sub_one_natCast_inj (hconst i j))
  · intro hsupp a
    ext e
    rw [dworkJacLinearEquiv_apply]
    by_cases hdiag : ∀ i j : Fin N, e i = e j
    · have hw : dworkJacWeight N a.1 e = 0 := by
        have hpair :=
          (forall_zeroSum_pairing_eq_zero_iff fun idx ↦ ((e idx).val : ZMod N)).mpr
            fun i j ↦ by rw [hdiag i j]
        exact hpair a
      rw [hw, ZMod.val_zero, pow_zero, one_mul]
    · push Not at hdiag
      rw [hsupp e hdiag, mul_zero]

private lemma diag_indicator_mul {N : ℕ} [NeZero N] {K : Type*} [CommRing K]
    (g : Fin (N - 1) → K) (k₀ k : Fin (N - 1)) :
    g k * (if fermatDiagTuple N k₀ = fermatDiagTuple N k then (1 : K) else 0) =
      if k = k₀ then g k₀ else 0 := by
  by_cases hk : k = k₀
  · subst hk
    simp
  · have hne : fermatDiagTuple N k₀ ≠ fermatDiagTuple N k := fun h ↦
      hk (fermatDiagTuple_injective N h).symm
    simp [hk, hne]

/-- Explicit $K$-linear isomorphism $K^{N-1} \simeq_K \mathrm{FermatJacobianSpace}(N, K)^{H_N}$
identifying coordinate vectors with $\sum_{k=0}^{N-2} c_k (x_0 \cdots x_{N-1})^k$. -/
def fermatJacInvariantLinearEquiv {N : ℕ} [NeZero N] {K : Type*} [CommRing K] [IsDomain K]
    {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) :
    (Fin (N - 1) → K) ≃ₗ[K] fermatJacInvariantSubmodule ζ hprim.pow_eq_one where
  toFun c :=
    ⟨∑ k : Fin (N - 1), c k • fermatDiagBasisVec N K k,
      Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ (c k) (fermatDiagBasisVec_mem_invariant ζ hprim.pow_eq_one k)⟩
  invFun f k := f.1 (fermatDiagTuple N k)
  map_add' _ _ := by
    ext e
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext e
    simp [Finset.smul_sum, smul_smul]
  left_inv c := by
    ext k₀
    simp only [Finset.sum_apply, Pi.smul_apply, fermatDiagBasisVec_def, smul_eq_mul]
    simp_rw [diag_indicator_mul c k₀]
    simp
  right_inv f := by
    ext e
    simp only [Finset.sum_apply, Pi.smul_apply, fermatDiagBasisVec_def, smul_eq_mul]
    by_cases hdiag : ∀ i j : Fin N, e i = e j
    · set k₀ : Fin (N - 1) := e (0 : Fin N)
      have he_eq : e = fermatDiagTuple N k₀ := funext fun i ↦ hdiag i (0 : Fin N)
      rw [he_eq]
      simp_rw [diag_indicator_mul (fun k ↦ f.1 (fermatDiagTuple N k)) k₀]
      simp
    · push Not at hdiag
      have hnot_eq : ∀ k : Fin (N - 1), e ≠ fermatDiagTuple N k := by
        intro k hk
        rcases hdiag with ⟨i, j, hij⟩
        exact hij ((congr_fun hk i).trans (congr_fun hk j).symm)
      have hzero : f.1 e = 0 :=
        (mem_fermatJacInvariantSubmodule_iff_support_diag hprim f.1).mp f.2 e hdiag
      simp [hnot_eq, hzero]

/-- Explicit `Fin (N - 1)`-indexed $K$-basis of the $H_N$-invariant Jacobian submodule. -/
noncomputable def fermatJacInvariantBasis {N : ℕ} [NeZero N] {K : Type*} [CommRing K]
    [IsDomain K] {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) :
    Module.Basis (Fin (N - 1)) K (fermatJacInvariantSubmodule ζ hprim.pow_eq_one) :=
  (Pi.basisFun K (Fin (N - 1))).map (fermatJacInvariantLinearEquiv hprim)

/-- Underlying vector of the $k$-th element of `fermatJacInvariantBasis` is
`fermatDiagBasisVec N K k`. -/
theorem fermatJacInvariantBasis_coe_apply {N : ℕ} [NeZero N] {K : Type*} [CommRing K]
    [IsDomain K] {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) (k : Fin (N - 1)) :
    ((fermatJacInvariantBasis hprim k : fermatJacInvariantSubmodule ζ hprim.pow_eq_one) :
        FermatJacobianSpace N K) =
      fermatDiagBasisVec N K k := by
  ext e
  simp only [fermatJacInvariantBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    fermatJacInvariantLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  simp

/-- The $H_N$-invariant submodule equals the span of the diagonal basis vectors. -/
theorem span_fermatDiagBasisVec_eq_invariant {N : ℕ} [NeZero N] {K : Type*} [CommRing K]
    [IsDomain K] {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) :
    Submodule.span K (Set.range (fermatDiagBasisVec N K)) =
      fermatJacInvariantSubmodule ζ hprim.pow_eq_one := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact fermatDiagBasisVec_mem_invariant ζ hprim.pow_eq_one k
  · intro f hf
    have hf_val :
        ∑ k : Fin (N - 1), f (fermatDiagTuple N k) • fermatDiagBasisVec N K k = f :=
      congr_arg Subtype.val ((fermatJacInvariantLinearEquiv hprim).right_inv ⟨f, hf⟩)
    rw [← hf_val]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Exact dimension of the $H_N$-invariant Griffiths Jacobian space is $N - 1$. -/
theorem finrank_fermatJacInvariantSubmodule {N : ℕ} [NeZero N] {K : Type*} [Field K] {ζ : Kˣ}
    (hprim : IsPrimitiveRoot (ζ : K) N) :
    Module.finrank K (fermatJacInvariantSubmodule ζ hprim.pow_eq_one) = N - 1 := by
  rw [(fermatJacInvariantLinearEquiv hprim).symm.finrank_eq,
    Module.finrank_eq_card_basis (Pi.basisFun K (Fin (N - 1))), Fintype.card_fin]

/-- Homogeneous degree-$N k$ Griffiths subspace of `FermatJacobianSpace N K`. -/
def fermatGriffithsPiece (N : ℕ) (K : Type*) [CommRing K] (k : Fin (N - 1)) :
    Submodule K (FermatJacobianSpace N K) where
  carrier := {f | ∀ e : Fin N → Fin (N - 1), ∑ i : Fin N, (e i).val ≠ N * k.val → f e = 0}
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg e he := by
    change f e + g e = 0
    rw [hf e he, hg e he, add_zero]
  smul_mem' r {f} hf e he := by
    change r * f e = 0
    rw [hf e he, mul_zero]

/-- The $k$-th $H_N$-invariant Griffiths graded piece (Hodge type $(N - 2 - k, k)$). -/
def fermatInvariantGradedPiece {N : ℕ} {K : Type*} [CommRing K] (ζ : Kˣ)
    (hζ : (ζ : K) ^ N = 1) (k : Fin (N - 1)) : Submodule K (FermatJacobianSpace N K) :=
  fermatJacInvariantSubmodule ζ hζ ⊓ fermatGriffithsPiece N K k

private lemma fermatDiagBasisVec_mem_graded {N : ℕ} {K : Type*} [CommRing K] (ζ : Kˣ)
    (hζ : (ζ : K) ^ N = 1) (k : Fin (N - 1)) :
    fermatDiagBasisVec N K k ∈ fermatInvariantGradedPiece ζ hζ k :=
  ⟨fermatDiagBasisVec_mem_invariant ζ hζ k, fun e he ↦ by
    rw [fermatDiagBasisVec_def]
    have hne : e ≠ fermatDiagTuple N k := by
      intro h
      apply he
      subst h
      simp
    simp [hne]⟩

/-- Explicit 1-dimensional $K$-linear isomorphism $K \simeq_K V^{H_N}_k$. -/
def fermatInvariantGradedLinearEquiv {N : ℕ} [NeZero N] {K : Type*} [CommRing K] [IsDomain K]
    {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) (k : Fin (N - 1)) :
    K ≃ₗ[K] fermatInvariantGradedPiece ζ hprim.pow_eq_one k where
  toFun c :=
    ⟨c • fermatDiagBasisVec N K k, Submodule.smul_mem _ c
      ⟨fermatDiagBasisVec_mem_invariant ζ hprim.pow_eq_one k, fun e he ↦ by
        rw [fermatDiagBasisVec_def]
        have hne : e ≠ fermatDiagTuple N k := by
          intro h
          apply he
          subst h
          simp
        simp [hne]⟩⟩
  invFun f := f.1 (fermatDiagTuple N k)
  map_add' c₁ c₂ := Subtype.ext (funext fun e ↦ add_mul c₁ c₂ (fermatDiagBasisVec N K k e))
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ by simp [smul_smul])
  left_inv c := by simp [fermatDiagBasisVec_def]
  right_inv f := by
    ext e
    simp only [Pi.smul_apply, fermatDiagBasisVec_def, smul_eq_mul]
    by_cases he : e = fermatDiagTuple N k
    · subst he
      simp
    · simp only [he, ↓reduceIte, mul_zero]
      by_cases hdiag : ∀ i j : Fin N, e i = e j
      · set k' : Fin (N - 1) := e (0 : Fin N)
        have he_eq : e = fermatDiagTuple N k' := funext fun i ↦ hdiag i (0 : Fin N)
        have hk_ne : k'.val ≠ k.val := fun hval ↦ he (he_eq.trans (by rw [Fin.ext hval]))
        have hsum_ne : ∑ i : Fin N, (e i).val ≠ N * k.val := by
          rw [he_eq]
          simp only [fermatDiagTuple_apply, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          exact fun hmul ↦ hk_ne (mul_left_cancel₀ (NeZero.ne N) hmul)
        exact (f.2.2 e hsum_ne).symm
      · push Not at hdiag
        exact ((mem_fermatJacInvariantSubmodule_iff_support_diag hprim f.1).mp f.2.1 e hdiag).symm

/-- Each $H_N$-invariant graded piece is spanned by `fermatDiagBasisVec N K k`. -/
theorem span_singleton_eq_fermatInvariantGradedPiece {N : ℕ} [NeZero N] {K : Type*} [CommRing K]
    [IsDomain K] {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) (k : Fin (N - 1)) :
    Submodule.span K {fermatDiagBasisVec N K k} =
      fermatInvariantGradedPiece ζ hprim.pow_eq_one k := by
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact fermatDiagBasisVec_mem_graded ζ hprim.pow_eq_one k
  · intro f hf
    have h_eq :=
      congr_arg Subtype.val ((fermatInvariantGradedLinearEquiv hprim k).right_inv ⟨f, hf⟩)
    change f (fermatDiagTuple N k) • fermatDiagBasisVec N K k = f at h_eq
    rw [← h_eq]
    exact Submodule.mem_span_singleton.mpr ⟨f (fermatDiagTuple N k), rfl⟩

/-- Every graded Hodge piece $k \in \mathrm{Fin}(N - 1)$ (Hodge type $(N - 2 - k, k)$) of the
$H_N$-invariant Griffiths Jacobian space has exact dimension $1$. -/
theorem finrank_fermatInvariantGradedPiece {N : ℕ} [NeZero N] {K : Type*} [Field K] {ζ : Kˣ}
    (hprim : IsPrimitiveRoot (ζ : K) N) (k : Fin (N - 1)) :
    Module.finrank K (fermatInvariantGradedPiece ζ hprim.pow_eq_one k) = 1 := by
  rw [(fermatInvariantGradedLinearEquiv hprim k).symm.finrank_eq, Module.finrank_self]

/-- The $H_N$-invariant Jacobian submodule is the supremum of its $N - 1$ graded Hodge pieces. -/
theorem iSup_fermatInvariantGradedPiece_eq {N : ℕ} [NeZero N] {K : Type*} [CommRing K]
    [IsDomain K] {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) :
    (⨆ k : Fin (N - 1), fermatInvariantGradedPiece ζ hprim.pow_eq_one k) =
      fermatJacInvariantSubmodule ζ hprim.pow_eq_one := by
  apply le_antisymm
  · exact iSup_le fun _ ↦ inf_le_left
  · rw [← span_fermatDiagBasisVec_eq_invariant hprim, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem k (fermatDiagBasisVec_mem_graded ζ hprim.pow_eq_one k)

/-! ### 5. Concrete $N = 3, 4, 5$ evaluations, sharpness, and $\mathbb{F}_{11}$ witness -/

/-- At $N = 3$ (elliptic curve pencil), the $H_3$-invariant Jacobian space has dimension $2$. -/
theorem finrank_fermatJacInvariantSubmodule_three {K : Type*} [Field K] {ζ : Kˣ}
    (hprim : IsPrimitiveRoot (ζ : K) 3) :
    Module.finrank K (fermatJacInvariantSubmodule ζ hprim.pow_eq_one) = 2 := by
  rw [finrank_fermatJacInvariantSubmodule hprim]

/-- At $N = 4$ (K3 surface pencil), the $H_4$-invariant Jacobian space has dimension $3$. -/
theorem finrank_fermatJacInvariantSubmodule_four {K : Type*} [Field K] {ζ : Kˣ}
    (hprim : IsPrimitiveRoot (ζ : K) 4) :
    Module.finrank K (fermatJacInvariantSubmodule ζ hprim.pow_eq_one) = 3 := by
  rw [finrank_fermatJacInvariantSubmodule hprim]

/-- At $N = 5$ (Dwork quintic threefold pencil), the $H_5$-invariant Jacobian space has
dimension $4$. -/
theorem finrank_fermatJacInvariantSubmodule_five {K : Type*} [Field K] {ζ : Kˣ}
    (hprim : IsPrimitiveRoot (ζ : K) 5) :
    Module.finrank K (fermatJacInvariantSubmodule ζ hprim.pow_eq_one) = 4 := by
  rw [finrank_fermatJacInvariantSubmodule hprim]

/-- At $N = 5$, the ambient Fermat Jacobian space has dimension $4^5 = 1024$. -/
theorem finrank_fermatJacobianSpace_five (K : Type*) [Field K] :
    Module.finrank K (FermatJacobianSpace 5 K) = 1024 := by
  rw [finrank_fermatJacobianSpace 5 K]
  norm_num

/-- Exact invariance characterization for `dworkSymPoly N t`: when $\zeta$ is a primitive $N$-th
root of unity over an integral domain $K$ with $t \neq 0$ and $(N : K) \neq 0$, a diagonal
automorphism fixes `dworkSymPoly N t` if and only if $a \in H_N$. -/
theorem dworkDiagAlgEquiv_dworkSymPoly_eq_iff {N : ℕ} [NeZero N] {K : Type*} [CommRing K]
    [IsDomain K] {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) {t : K} (ht : t ≠ 0)
    (hNK : (N : K) ≠ 0) (a : Fin N → ZMod N) :
    dworkDiagAlgEquiv ζ hprim.pow_eq_one a (dworkSymPoly N t) = dworkSymPoly N t ↔
      a ∈ dworkZeroSumAddSubgroup N := by
  constructor
  · intro heq
    rw [dworkSymPoly_def, map_sub, dworkDiagAlgEquiv_sum_X_pow, map_mul, dworkDiagAlgEquiv_C,
      dworkDiagAlgEquiv_prod_X] at heq
    have hprod_eq :=
      congr_arg
        (fun p ↦ (∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ N) - p) heq
    simp only [sub_sub_cancel] at hprod_eq
    have heval := congr_arg (MvPolynomial.aeval (fun _ : Fin N ↦ (1 : K))) hprod_eq
    simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      map_prod, MvPolynomial.aeval_X, Finset.prod_const_one, mul_one] at heval
    have hNt : (N : K) * t ≠ 0 := mul_ne_zero hNK ht
    have hpow1 : (ζ : K) ^ (∑ i : Fin N, a i).val = 1 :=
      mul_left_cancel₀ hNt (heval.trans (mul_one _).symm)
    exact (prim_pow_val_eq_one_iff hprim (∑ i : Fin N, a i)).mp hpow1
  · intro ha
    exact dworkDiagAlgEquiv_dworkSymPoly_of_mem ζ hprim.pow_eq_one ha t

/-- Sharpness counterexample: for any $a \colon \mathrm{Fin}\, N \to \mathbb{Z}/N\mathbb{Z}$ with
$\sum_{i=0}^{N-1} a_i \neq 0$ and primitive $N$-th root of unity $\zeta$ over an integral domain
$K$ with $t \neq 0$ and $(N : K) \neq 0$, `dworkDiagAlgEquiv` does not fix `dworkSymPoly N t`. -/
theorem dworkDiagAlgEquiv_dworkSymPoly_ne {N : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) {t : K} (ht : t ≠ 0) (hNK : (N : K) ≠ 0)
    {a : Fin N → ZMod N} (ha : ∑ i : Fin N, a i ≠ 0) :
    dworkDiagAlgEquiv ζ hprim.pow_eq_one a (dworkSymPoly N t) ≠ dworkSymPoly N t := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact ha (by simp)
  let _hNe : NeZero N := ⟨hN0⟩
  exact fun heq ↦ ha ((dworkDiagAlgEquiv_dworkSymPoly_eq_iff hprim ht hNK a).mp heq)

/-- Sharpness existence theorem for $N \ge 2$: the tuple $a = (1, 0, \dots, 0)$ satisfies
$\sum_i a_i = 1 \neq 0$ and fails to fix `dworkSymPoly N t`. -/
theorem exists_dworkDiagAlgEquiv_dworkSymPoly_ne {N : ℕ} (hN : 2 ≤ N) {K : Type*} [CommRing K]
    [IsDomain K] {ζ : Kˣ} (hprim : IsPrimitiveRoot (ζ : K) N) {t : K} (ht : t ≠ 0)
    (hNK : (N : K) ≠ 0) :
    ∃ a : Fin N → ZMod N,
      ∑ i : Fin N, a i ≠ 0 ∧
        dworkDiagAlgEquiv ζ hprim.pow_eq_one a (dworkSymPoly N t) ≠ dworkSymPoly N t := by
  have i0 : Fin N := ⟨0, by omega⟩
  let a : Fin N → ZMod N := fun i ↦ if i = i0 then 1 else 0
  have hsum : ∑ i : Fin N, a i = (1 : ZMod N) := by simp [a]
  have hone_ne : (1 : ZMod N) ≠ 0 := by
    have hNe : NeZero N := ⟨by omega⟩
    intro h10
    have hval : (1 : ZMod N).val = (0 : ZMod N).val := congr_arg ZMod.val h10
    have h1val : (1 : ZMod N).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hN]
    rw [h1val, ZMod.val_zero] at hval
    exact Nat.one_ne_zero hval
  have ha : ∑ i : Fin N, a i ≠ 0 := by
    rw [hsum]
    exact hone_ne
  exact ⟨a, ha, dworkDiagAlgEquiv_dworkSymPoly_ne hprim ht hNK ha⟩

section QuinticWitness

local instance instFactNatPrimeEleven : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

private lemma isPrimitiveRoot_three_mod_eleven : IsPrimitiveRoot (3 : ZMod 11) 5 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, ?_⟩
  intro l hl
  by_contra hndvd
  have hmod_ne : l % 5 ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hpow_mod : (3 : ZMod 11) ^ (l % 5) = 1 := by
    rw [pow_mod_eq_pow (by decide : (3 : ZMod 11) ^ 5 = 1) l]
    exact hl
  have _hlt : l % 5 < 5 := Nat.mod_lt l (by decide)
  interval_cases hr : l % 5
  · exact hmod_ne rfl
  · exact absurd hpow_mod (by decide)
  · exact absurd hpow_mod (by decide)
  · exact absurd hpow_mod (by decide)
  · exact absurd hpow_mod (by decide)

/-- Joint non-vacuity witness for the quintic Dwork family ($N = 5$) over $K = \mathbb{F}_{11}$
with primitive fifth root of unity $\zeta = 3$: $|G_5| = 125$, ambient dimension $1024$,
invariant dimension $4$, and non-invariance of `dworkSymPoly 5 1` under $a = (1, 0, 0, 0, 0)$. -/
theorem dwork_quintic_mod11_witness :
    ∃ (ζ : (ZMod 11)ˣ) (hprim : IsPrimitiveRoot (ζ : ZMod 11) 5),
      Nat.card (DworkProjectiveGroup 5) = 125 ∧
        Module.finrank (ZMod 11) (FermatJacobianSpace 5 (ZMod 11)) = 1024 ∧
        Module.finrank (ZMod 11) (fermatJacInvariantSubmodule ζ hprim.pow_eq_one) = 4 ∧
        ∃ a : Fin 5 → ZMod 5,
          ∑ i : Fin 5, a i ≠ 0 ∧
            dworkDiagAlgEquiv ζ hprim.pow_eq_one a (dworkSymPoly 5 (1 : ZMod 11)) ≠
              dworkSymPoly 5 (1 : ZMod 11) := by
  let ζ : (ZMod 11)ˣ := Units.mk0 (3 : ZMod 11) (by decide)
  have hprim : IsPrimitiveRoot (ζ : ZMod 11) 5 := isPrimitiveRoot_three_mod_eleven
  refine ⟨ζ, hprim, card_dworkProjectiveGroup_five, finrank_fermatJacobianSpace_five (ZMod 11),
    finrank_fermatJacInvariantSubmodule_five hprim, ?_⟩
  exact exists_dworkDiagAlgEquiv_dworkSymPoly_ne (by decide : 2 ≤ 5) hprim
    (by decide : (1 : ZMod 11) ≠ 0) (by decide : ((5 : ℕ) : ZMod 11) ≠ 0)

end QuinticWitness

end NumberTheory.GaloisRepresentations.FiniteSymmetryInvariants
