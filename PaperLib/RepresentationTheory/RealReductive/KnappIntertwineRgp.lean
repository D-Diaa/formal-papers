module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Analytic R-Groups and Normalized Knapp-Stein Intertwining Algebras for `U(p, q)`
Formalizes analytic $R$-groups $R(\sigma, \nu)$, the semidirect decomposition
$W(\sigma, \nu) = W^\circ(\sigma, \nu) \rtimes R(\sigma, \nu)$, and normalized Knapp-Stein
intertwining idempotents on $\mathrm{Ind}_{MAN}^{U(p,q)}(\sigma \otimes e^{i\nu})$ ($p, q \ge 1$),
following Knapp-Stein (1971, 1980), Knapp-Zuckerman (1982, Thm. 8.7), and Knapp (1986, Thm. 14.91).
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.KnappIntertwineRgp

section UnitaryRootGeometry

/-- Indefinite unitary signature encoding $(p, q) = (p_0 + 1, q_0 + 1)$ with $p, q \ge 1$. -/
structure UpqSig where
  /-- Predecessor $p_0 = p - 1$ of the positive definite Hermitian dimension $p \ge 1$. -/
  pPred : ℕ
  /-- Predecessor $q_0 = q - 1$ of the negative definite Hermitian dimension $q \ge 1$. -/
  qPred : ℕ
/-- Positive Hermitian signature dimension $p = p_0 + 1 \ge 1$ of $U(p, q)$. -/
def kirPosDim (s : UpqSig) : ℕ := s.pPred + 1
/-- Negative Hermitian signature dimension $q = q_0 + 1 \ge 1$ of $U(p, q)$. -/
def kirNegDim (s : UpqSig) : ℕ := s.qPred + 1
/-- Real split rank $r = \min(p, q) \ge 1$ of $U(p, q)$. -/
def kirSplitRank (s : UpqSig) : ℕ := min (kirPosDim s) (kirNegDim s)
/-- Total ambient Hermitian dimension $p + q \ge 2$ of $U(p, q)$. -/
def kirTotalDim (s : UpqSig) : ℕ := kirPosDim s + kirNegDim s
/-- Compact anisotropic Levi rank gap $|p - q|$ of $M \simeq U(1)^r \times U(|p - q|)$. -/
def kirAnisoGap (s : UpqSig) : ℕ := ((s.pPred : ℤ) - (s.qPred : ℤ)).natAbs
/-- Equal-rank signature condition $p = q$ (restricted root system of type $C_r$). -/
def IsEqualSig (s : UpqSig) : Prop := s.pPred = s.qPred
/-- Anisotropic signature condition $p \ne q$ (restricted root system of type $BC_r$). -/
def IsAnisoSig (s : UpqSig) : Prop := s.pPred < s.qPred ∨ s.qPred < s.pPred
theorem kirSig_dims_pos (s : UpqSig) :
    0 < kirPosDim s ∧ 0 < kirNegDim s ∧ 0 < kirSplitRank s ∧ 2 ≤ kirTotalDim s := by
  refine ⟨Nat.succ_pos s.pPred, Nat.succ_pos s.qPred,
    lt_min (Nat.succ_pos s.pPred) (Nat.succ_pos s.qPred), ?_⟩
  unfold kirTotalDim kirPosDim kirNegDim
  omega
theorem kirSplitRank_bounds (s : UpqSig) :
    kirSplitRank s ≤ kirPosDim s ∧ kirSplitRank s ≤ kirNegDim s :=
  ⟨min_le_left _ _, min_le_right _ _⟩
theorem isEqualSig_or_isAnisoSig (s : UpqSig) : IsEqualSig s ∨ IsAnisoSig s := by
  unfold IsEqualSig IsAnisoSig
  omega
theorem kirAnisoGap_eq_zero_iff (s : UpqSig) : kirAnisoGap s = 0 ↔ IsEqualSig s := by
  unfold kirAnisoGap IsEqualSig
  omega
/-- Multiplicative sign map $\mathrm{Bool} \to \{1, -1\} \subset \mathbb{Z}$. -/
def kirSignInt (b : Bool) : ℤ := if b then -1 else 1
@[scoped simp] theorem kirSignInt_false : kirSignInt false = 1 := rfl
@[scoped simp] theorem kirSignInt_true : kirSignInt true = -1 := rfl
@[scoped simp] theorem kirSignInt_mul_self (b : Bool) : kirSignInt b * kirSignInt b = 1 :=
  (by decide : ∀ x : Bool, kirSignInt x * kirSignInt x = 1) b
theorem kirSignInt_bne (b₁ b₂ : Bool) : kirSignInt (bne b₁ b₂) = kirSignInt b₁ * kirSignInt b₂ :=
  (by decide : ∀ x y : Bool, kirSignInt (bne x y) = kirSignInt x * kirSignInt y) b₁ b₂
private theorem kirSignInt_abs (b : Bool) : |kirSignInt b| = 1 :=
  (by decide : ∀ x : Bool, |kirSignInt x| = 1) b
/-- Multiplicative sign map $\mathrm{Bool} \to \{1, -1\} \subset R$ in any ring $R$. -/
def kirSignVal {R : Type*} [Ring R] (b : Bool) : R := if b then -1 else 1
@[scoped simp] theorem kirSignVal_false {R : Type*} [Ring R] : kirSignVal (R := R) false = 1 := rfl
@[scoped simp] theorem kirSignVal_true {R : Type*} [Ring R] : kirSignVal (R := R) true = -1 := rfl
@[scoped simp] theorem kirSignVal_mul_self {R : Type*} [Ring R] (b : Bool) :
    kirSignVal (R := R) b * kirSignVal (R := R) b = 1 :=
  match b with | false => by simp | true => by simp
private theorem kirSignVal_intCast {R : Type*} [Ring R] (b : Bool) :
    ((kirSignInt b : ℤ) : R) = kirSignVal (R := R) b :=
  match b with | false => by simp | true => by simp
theorem kirSignVal_bne {R : Type*} [Ring R] (b₁ b₂ : Bool) :
    kirSignVal (R := R) (bne b₁ b₂) = kirSignVal (R := R) b₁ * kirSignVal (R := R) b₂ := by
  simp only [← kirSignVal_intCast, kirSignInt_bne, Int.cast_mul]
theorem kirSignVal_isUnit {R : Type*} [Ring R] (b : Bool) : IsUnit (kirSignVal (R := R) b) :=
  ⟨⟨kirSignVal b, kirSignVal b, kirSignVal_mul_self b, kirSignVal_mul_self b⟩, rfl⟩
/-- Standard coordinate vector $e_i \in \mathbb{Z}^r$. -/
def kirStdVec {r : ℕ} (i : Fin r) : Fin r → ℤ := fun k => if k = i then 1 else 0
/-- Short restricted root $\pm e_i \in \mathbb{Z}^r$ (present when $p \ne q$). -/
def kirShortRoot {r : ℕ} (sgn : Bool) (i : Fin r) : Fin r → ℤ :=
  fun k => if k = i then kirSignInt sgn else 0
/-- Long real-type restricted root $\pm 2 e_i \in \mathbb{Z}^r$ of multiplicity $1$. -/
def kirLongRoot {r : ℕ} (sgn : Bool) (i : Fin r) : Fin r → ℤ :=
  fun k => if k = i then 2 * kirSignInt sgn else 0
/-- Medium complex-type restricted root $\pm e_i \pm e_j \in \mathbb{Z}^r$ ($i \ne j$). -/
def kirMedRoot {r : ℕ} (sgnI sgnJ : Bool) (i j : Fin r) : Fin r → ℤ :=
  fun k => (if k = i then kirSignInt sgnI else 0) + (if k = j then kirSignInt sgnJ else 0)
/-- Euclidean inner product on the restricted root lattice $\mathbb{Z}^r$. -/
def kirRootDot {r : ℕ} (α β : Fin r → ℤ) : ℤ := ∑ k : Fin r, α k * β k
/-- Membership in the restricted root set $\Delta(\mathfrak{g}, \mathfrak{a})$ of $U(p, q)$. -/
def IsUpqRoot (s : UpqSig) (α : Fin (kirSplitRank s) → ℤ) : Prop :=
  (∃ b : Bool, ∃ i : Fin (kirSplitRank s), α = kirLongRoot b i) ∨
    (∃ b₁ b₂ : Bool, ∃ i j : Fin (kirSplitRank s), i ≠ j ∧ α = kirMedRoot b₁ b₂ i j) ∨
    (IsAnisoSig s ∧ ∃ b : Bool, ∃ i : Fin (kirSplitRank s), α = kirShortRoot b i)
/-- Standard lexicographic positivity on $\mathbb{Z}^r$ ($e_0 > e_1 > \dots > e_{r-1} > 0$). -/
def IsLexPos {r : ℕ} (α : Fin r → ℤ) : Prop := ∃ i : Fin r, 0 < α i ∧ ∀ j : Fin r, j < i → α j = 0
/-- Positive restricted root cone $\Delta^+(\mathfrak{g}, \mathfrak{a})$ of $U(p, q)$. -/
def IsPosRoot (s : UpqSig) (α : Fin (kirSplitRank s) → ℤ) : Prop := IsUpqRoot s α ∧ IsLexPos α
theorem kirStdVec_eq_short {r : ℕ} (i : Fin r) : kirStdVec i = kirShortRoot false i := rfl
theorem not_isLexPos_neg {r : ℕ} {α : Fin r → ℤ} (hpos : IsLexPos α) : ¬ IsLexPos (-α) := by
  rcases hpos with ⟨i, hi, hzero⟩
  rintro ⟨j, hj, hjzero⟩
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · simp [hzero j hlt] at hj
  · simp only [Pi.neg_apply] at hj
    omega
  · have hz := hjzero i hgt
    simp only [Pi.neg_apply, neg_eq_zero] at hz
    omega
theorem isLexPos_short_false {r : ℕ} (i : Fin r) : IsLexPos (kirShortRoot false i) :=
  ⟨i, by simp [kirShortRoot], fun _ hj => by simp [kirShortRoot, ne_of_lt hj]⟩
private theorem not_isLexPos_short_true {r : ℕ} (i : Fin r) : ¬ IsLexPos (kirShortRoot true i) := by
  rw [show kirShortRoot true i = -kirShortRoot false i from
    funext fun k => by simp [kirShortRoot, apply_ite Neg.neg]]
  exact not_isLexPos_neg (isLexPos_short_false i)
theorem isLexPos_long_false {r : ℕ} (i : Fin r) : IsLexPos (kirLongRoot false i) :=
  ⟨i, by simp [kirLongRoot], fun _ hj => by simp [kirLongRoot, ne_of_lt hj]⟩
theorem not_isLexPos_long_true {r : ℕ} (i : Fin r) : ¬ IsLexPos (kirLongRoot true i) := by
  rw [show kirLongRoot true i = -kirLongRoot false i from
    funext fun k => by simp [kirLongRoot, apply_ite Neg.neg]]
  exact not_isLexPos_neg (isLexPos_long_false i)
private theorem isLexPos_med_lead {r : ℕ} {c₁ c₂ : Bool} {u v : Fin r} (huv : u < v)
    (h : IsLexPos (kirMedRoot c₁ c₂ u v)) : c₁ = false := by
  rcases h with ⟨k, hk_pos, hk_zero⟩
  rcases lt_trichotomy k u with hk_lt | hk_eq | hk_gt
  · simp [kirMedRoot, ne_of_lt hk_lt, ne_of_lt (lt_trans hk_lt huv)] at hk_pos
  · subst hk_eq
    simp only [kirMedRoot, ne_of_lt huv, ↓reduceIte, add_zero] at hk_pos
    cases c₁ with | false => rfl | true => simp at hk_pos
  · have hz := hk_zero u hk_gt
    simp only [kirMedRoot, ne_of_lt huv, ↓reduceIte, add_zero] at hz
    cases c₁ with | false => simp at hz | true => simp at hz
theorem isLexPos_med_of_lt {r : ℕ} (sgnJ : Bool) {i j : Fin r} (hij : i < j) :
    IsLexPos (kirMedRoot false sgnJ i j) :=
  ⟨i, by simp [kirMedRoot, ne_of_lt hij],
    fun _ hki => by simp [kirMedRoot, ne_of_lt hki, ne_of_lt (lt_trans hki hij)]⟩
theorem isPosRoot_long_false (s : UpqSig) (i : Fin (kirSplitRank s)) :
    IsPosRoot s (kirLongRoot false i) := ⟨Or.inl ⟨false, i, rfl⟩, isLexPos_long_false i⟩
private theorem kirRootDot_short {r : ℕ} (b : Bool) (i : Fin r) :
    kirRootDot (kirShortRoot b i) (kirShortRoot b i) = 1 := by simp [kirRootDot, kirShortRoot]
private theorem kirRootDot_long {r : ℕ} (b : Bool) (i : Fin r) :
    kirRootDot (kirLongRoot b i) (kirLongRoot b i) = 4 := by
  simp [kirRootDot, kirLongRoot, mul_mul_mul_comm]
private theorem kirRootDot_med {r : ℕ} (b₁ b₂ : Bool) {i j : Fin r} (hij : i ≠ j) :
    kirRootDot (kirMedRoot b₁ b₂ i j) (kirMedRoot b₁ b₂ i j) = 2 := by
  simp [kirRootDot, kirMedRoot, add_mul, mul_add, Finset.sum_add_distrib, hij, hij.symm]
theorem kirRootDot_norm_cases {s : UpqSig} {α : Fin (kirSplitRank s) → ℤ} (hα : IsUpqRoot s α) :
    kirRootDot α α = 1 ∨ kirRootDot α α = 2 ∨ kirRootDot α α = 4 := by
  rcases hα with ⟨b, i, rfl⟩ | ⟨b₁, b₂, i, j, hij, rfl⟩ | ⟨_, b, i, rfl⟩
  · exact Or.inr (Or.inr (kirRootDot_long b i))
  · exact Or.inr (Or.inl (kirRootDot_med b₁ b₂ hij))
  · exact Or.inl (kirRootDot_short b i)
private theorem not_upqRoot_of_long_pair {s : UpqSig} (b : Bool)
    {i j : Fin (kirSplitRank s)} (hij : i ≠ j) :
    ¬ IsUpqRoot s (kirLongRoot false i + kirLongRoot b j) := fun h => by
  have h8 : kirRootDot (kirLongRoot false i + kirLongRoot b j)
      (kirLongRoot false i + kirLongRoot b j) = 8 := by
    simp [kirRootDot, kirLongRoot, add_mul, mul_add, Finset.sum_add_distrib, hij, hij.symm,
      mul_mul_mul_comm]
  have hn := kirRootDot_norm_cases h
  omega
theorem kirLongRoot_strong_ortho (s : UpqSig) {i j : Fin (kirSplitRank s)} (hij : i ≠ j) :
    kirRootDot (kirLongRoot false i) (kirLongRoot false j) = 0 ∧
      ¬ IsUpqRoot s (kirLongRoot false i + kirLongRoot false j) ∧
      ¬ IsUpqRoot s (kirLongRoot false i - kirLongRoot false j) := by
  refine ⟨by simp [kirRootDot, kirLongRoot, hij.symm], not_upqRoot_of_long_pair false hij, ?_⟩
  rw [show kirLongRoot false i - kirLongRoot false j = kirLongRoot false i + kirLongRoot true j from
    funext fun k => by simp [kirLongRoot, sub_eq_add_neg, apply_ite Neg.neg]]
  exact not_upqRoot_of_long_pair true hij

end UnitaryRootGeometry

section HyperoctahedralWeyl

/-- Hyperoctahedral restricted Weyl group element $(\varepsilon, \tau) \in
(\mathbb{Z}/2\mathbb{Z})^r \rtimes S_r$ of $U(p, q)$. -/
structure WeylElem (r : ℕ) where
  /-- Coordinate sign-flip vector $\varepsilon : \mathrm{Fin}\,r \to \mathrm{Bool}$. -/
  signFlip : Fin r → Bool
  /-- Coordinate permutation $\tau \in \mathrm{Perm}(\mathrm{Fin}\,r)$. -/
  perm : Equiv.Perm (Fin r)
/-- Extensionality of hyperoctahedral Weyl group elements across `signFlip` and `perm`. -/
@[scoped ext]
theorem weylElem_ext {r : ℕ} {w₁ w₂ : WeylElem r}
    (hs : w₁.signFlip = w₂.signFlip) (hp : w₁.perm = w₂.perm) : w₁ = w₂ := by
  cases w₁
  cases w₂
  simp_all
/-- Identity element of the restricted Weyl group $(\mathbb{Z}/2\mathbb{Z})^r \rtimes S_r$. -/
def weylOne (r : ℕ) : WeylElem r := { signFlip := fun _ => false, perm := 1 }
/-- Semidirect product composition $(\varepsilon_1, \tau_1) \cdot (\varepsilon_2, \tau_2)$. -/
def weylMul {r : ℕ} (w₁ w₂ : WeylElem r) : WeylElem r :=
  { signFlip := fun i => bne (w₁.signFlip i) (w₂.signFlip (w₁.perm.symm i)),
    perm := w₁.perm * w₂.perm }
/-- Group inverse $(\varepsilon, \tau)^{-1} = (\varepsilon \circ \tau, \tau^{-1})$. -/
def weylInv {r : ℕ} (w : WeylElem r) : WeylElem r :=
  { signFlip := fun i => w.signFlip (w.perm i), perm := w.perm⁻¹ }
/-- Group structure on `WeylElem r` realizing $(\mathbb{Z}/2\mathbb{Z})^r \rtimes S_r$. -/
scoped instance instGroupWeyl (r : ℕ) : Group (WeylElem r) where
  mul := weylMul
  one := weylOne r
  inv := weylInv
  mul_assoc a b c := weylElem_ext
    (funext fun i => (by decide : ∀ x y z : Bool, bne (bne x y) z = bne x (bne y z))
      (a.signFlip i) (b.signFlip (a.perm.symm i)) (c.signFlip (b.perm.symm (a.perm.symm i))))
    (mul_assoc a.perm b.perm c.perm)
  one_mul a := weylElem_ext
    (funext fun i => (by decide : ∀ x : Bool, bne false x = x) (a.signFlip i)) (one_mul a.perm)
  mul_one a := weylElem_ext
    (funext fun i => (by decide : ∀ x : Bool, bne x false = x) (a.signFlip i)) (mul_one a.perm)
  inv_mul_cancel a := weylElem_ext (funext fun i => by
    have hsymm : (a.perm⁻¹).symm i = a.perm i := rfl
    change bne (a.signFlip (a.perm i)) (a.signFlip ((a.perm⁻¹).symm i)) = false
    rw [hsymm]
    exact bne_self_eq_false (a.signFlip (a.perm i))) (inv_mul_cancel a.perm)
@[scoped simp] theorem weylElem_one_signFlip (r : ℕ) (i : Fin r) :
    (1 : WeylElem r).signFlip i = false := rfl
@[scoped simp] theorem weylElem_one_perm (r : ℕ) : (1 : WeylElem r).perm = 1 := rfl
@[scoped simp] theorem weylElem_mul_signFlip {r : ℕ} (w₁ w₂ : WeylElem r) (i : Fin r) :
    (w₁ * w₂).signFlip i = bne (w₁.signFlip i) (w₂.signFlip (w₁.perm.symm i)) := rfl
@[scoped simp] theorem weylElem_mul_perm {r : ℕ} (w₁ w₂ : WeylElem r) :
    (w₁ * w₂).perm = w₁.perm * w₂.perm := rfl
/-- Canonical equivalence between `WeylElem r` and `(Fin r → Bool) × Equiv.Perm (Fin r)`. -/
def weylPairEquiv (r : ℕ) : WeylElem r ≃ (Fin r → Bool) × Equiv.Perm (Fin r) where
  toFun w := (w.signFlip, w.perm)
  invFun p := ⟨p.1, p.2⟩
  left_inv w := match w with | ⟨_, _⟩ => rfl
  right_inv p := match p with | ⟨_, _⟩ => rfl
/-- Decidable equality on `WeylElem r`. -/
scoped instance instDecidableWeyl (r : ℕ) : DecidableEq (WeylElem r) := fun a b =>
  decidable_of_iff (weylPairEquiv r a = weylPairEquiv r b) (weylPairEquiv r).injective.eq_iff
/-- Finite type structure on the hyperoctahedral Weyl group `WeylElem r`. -/
scoped instance instFintypeWeyl (r : ℕ) : Fintype (WeylElem r) :=
  Fintype.ofEquiv ((Fin r → Bool) × Equiv.Perm (Fin r)) (weylPairEquiv r).symm
theorem card_weylElem (r : ℕ) : Fintype.card (WeylElem r) = 2 ^ r * Nat.factorial r := by
  rw [Fintype.card_congr (weylPairEquiv r)]
  simp [Fintype.card_perm]
/-- Signed permutation action of `WeylElem r` on the restricted root lattice $\mathbb{Z}^r$. -/
def weylActInt {r : ℕ} (w : WeylElem r) (v : Fin r → ℤ) : Fin r → ℤ :=
  fun i => kirSignInt (w.signFlip i) * v (w.perm.symm i)
/-- Signed permutation action of `WeylElem r` on continuous parameters $\nu \in R^r$. -/
def weylActVec {r : ℕ} {R : Type*} [Ring R] (w : WeylElem r) (ν : Fin r → R) : Fin r → R :=
  fun i => kirSignVal (w.signFlip i) * ν (w.perm.symm i)
@[scoped simp] theorem weylActInt_one {r : ℕ} (v : Fin r → ℤ) :
    weylActInt (1 : WeylElem r) v = v := funext fun i => one_mul (v i)
theorem weylActInt_mul {r : ℕ} (w₁ w₂ : WeylElem r) (v : Fin r → ℤ) :
    weylActInt (w₁ * w₂) v = weylActInt w₁ (weylActInt w₂ v) := by
  funext i
  simp only [weylActInt, weylElem_mul_signFlip, weylElem_mul_perm, kirSignInt_bne]
  have hperm : ((w₁.perm * w₂.perm).symm i) = w₂.perm.symm (w₁.perm.symm i) := rfl
  rw [hperm, mul_assoc]
@[scoped simp] theorem weylActVec_one {r : ℕ} {R : Type*} [Ring R] (ν : Fin r → R) :
    weylActVec (1 : WeylElem r) ν = ν := funext fun i => one_mul (ν i)
theorem weylActVec_mul {r : ℕ} {R : Type*} [Ring R] (w₁ w₂ : WeylElem r) (ν : Fin r → R) :
    weylActVec (w₁ * w₂) ν = weylActVec w₁ (weylActVec w₂ ν) := by
  funext i
  simp only [weylActVec, weylElem_mul_signFlip, weylElem_mul_perm, kirSignVal_bne]
  have hperm : ((w₁.perm * w₂.perm).symm i) = w₂.perm.symm (w₁.perm.symm i) := rfl
  rw [hperm, mul_assoc]
theorem weylActInt_faithful {r : ℕ} {w₁ w₂ : WeylElem r}
    (hact : ∀ v : Fin r → ℤ, weylActInt w₁ v = weylActInt w₂ v) : w₁ = w₂ := by
  suffices h1 : ∀ w : WeylElem r, (∀ v : Fin r → ℤ, weylActInt w v = v) → w = 1 by
    have hinv : ∀ v : Fin r → ℤ, weylActInt (w₁⁻¹ * w₂) v = v := fun v => by
      rw [weylActInt_mul, ← hact v, ← weylActInt_mul, inv_mul_cancel, weylActInt_one]
    exact inv_mul_eq_one.mp (h1 (w₁⁻¹ * w₂) hinv)
  intro w hw
  have hperm : w.perm = 1 := Equiv.ext fun j => by
    have hj := congr_fun (hw (kirStdVec j)) (w.perm j)
    simp only [weylActInt, kirStdVec, Equiv.symm_apply_apply, ↓reduceIte, mul_one] at hj
    by_cases heq : w.perm j = j
    · exact heq
    · simp only [heq, ↓reduceIte] at hj
      have hsq := kirSignInt_mul_self (w.signFlip (w.perm j))
      simp [hj] at hsq
  refine weylElem_ext (funext fun i => ?_) hperm
  have h1 : (1 : Equiv.Perm (Fin r)).symm = Equiv.refl (Fin r) := rfl
  have hi : kirSignInt (w.signFlip i) = 1 := by
    simpa [weylActInt, hperm, h1, kirStdVec] using congr_fun (hw (kirStdVec i)) i
  cases hb : w.signFlip i with
  | false => rfl
  | true => exact absurd (hb ▸ hi) (by decide)
theorem weylActVec_faithful {r : ℕ} {K : Type*} [Ring K] [CharZero K] {w₁ w₂ : WeylElem r}
    (hact : ∀ ν : Fin r → K, weylActVec w₁ ν = weylActVec w₂ ν) : w₁ = w₂ := by
  refine weylActInt_faithful fun v => funext fun i => Int.cast_injective (α := K) ?_
  simpa [weylActInt, weylActVec, kirSignVal_intCast] using congr_fun (hact fun k => (v k : K)) i
theorem kirRootDot_weylActInt {r : ℕ} (w : WeylElem r) (α β : Fin r → ℤ) :
    kirRootDot (weylActInt w α) (weylActInt w β) = kirRootDot α β := by
  unfold kirRootDot weylActInt
  have hterm (i : Fin r) : (kirSignInt (w.signFlip i) * α (w.perm.symm i)) *
      (kirSignInt (w.signFlip i) * β (w.perm.symm i)) = α (w.perm.symm i) * β (w.perm.symm i) := by
    rw [mul_mul_mul_comm, kirSignInt_mul_self, one_mul]
  simp only [hterm]
  exact Equiv.sum_comp w.perm.symm (fun k => α k * β k)
private theorem weylActInt_short {r : ℕ} (w : WeylElem r) (b : Bool) (i : Fin r) :
    weylActInt w (kirShortRoot b i) = kirShortRoot (bne (w.signFlip (w.perm i)) b) (w.perm i) := by
  funext k
  unfold weylActInt kirShortRoot
  by_cases hk : k = w.perm i
  · subst hk
    simp [kirSignInt_bne]
  · simp [hk, show w.perm.symm k ≠ i from fun hc => hk (by rw [← hc, Equiv.apply_symm_apply])]
private theorem weylActInt_long {r : ℕ} (w : WeylElem r) (b : Bool) (i : Fin r) :
    weylActInt w (kirLongRoot b i) = kirLongRoot (bne (w.signFlip (w.perm i)) b) (w.perm i) := by
  funext k
  unfold weylActInt kirLongRoot
  by_cases hk : k = w.perm i
  · subst hk
    simp only [Equiv.symm_apply_apply, ↓reduceIte, kirSignInt_bne]
    ring
  · simp [hk, show w.perm.symm k ≠ i from fun hc => hk (by rw [← hc, Equiv.apply_symm_apply])]
private theorem weylActInt_med {r : ℕ} (w : WeylElem r) (b₁ b₂ : Bool) (i j : Fin r) :
    weylActInt w (kirMedRoot b₁ b₂ i j) = kirMedRoot (bne (w.signFlip (w.perm i)) b₁)
      (bne (w.signFlip (w.perm j)) b₂) (w.perm i) (w.perm j) := by
  funext k
  unfold weylActInt kirMedRoot
  rw [mul_add]
  congr 1
  · by_cases hk : k = w.perm i
    · subst hk
      simp [kirSignInt_bne]
    · simp [hk, show w.perm.symm k ≠ i from fun hc => hk (by rw [← hc, Equiv.apply_symm_apply])]
  · by_cases hk : k = w.perm j
    · subst hk
      simp [kirSignInt_bne]
    · simp [hk, show w.perm.symm k ≠ j from fun hc => hk (by rw [← hc, Equiv.apply_symm_apply])]
theorem isUpqRoot_weylActInt {s : UpqSig} (w : WeylElem (kirSplitRank s))
    {α : Fin (kirSplitRank s) → ℤ} (hα : IsUpqRoot s α) : IsUpqRoot s (weylActInt w α) := by
  rcases hα with ⟨b, i, rfl⟩ | ⟨b₁, b₂, i, j, hij, rfl⟩ | ⟨haniso, b, i, rfl⟩
  · exact Or.inl ⟨bne (w.signFlip (w.perm i)) b, w.perm i, weylActInt_long w b i⟩
  · exact Or.inr (Or.inl ⟨bne (w.signFlip (w.perm i)) b₁, bne (w.signFlip (w.perm j)) b₂,
      w.perm i, w.perm j, fun heq => hij (w.perm.injective heq), weylActInt_med w b₁ b₂ i j⟩)
  · exact Or.inr (Or.inr ⟨haniso, bne (w.signFlip (w.perm i)) b, w.perm i, weylActInt_short w b i⟩)
/-- Pure sign-flip Weyl element $(\varepsilon, 1) \in (\mathbb{Z}/2\mathbb{Z})^r \rtimes S_r$. -/
def weylOfSigns {r : ℕ} (ε : Fin r → Bool) : WeylElem r := { signFlip := ε, perm := 1 }
/-- Long-root reflection $s_{2e_i} \in W(\mathfrak{g}, \mathfrak{a})$ flipping coordinate $i$. -/
def weylSignRefl {r : ℕ} (i : Fin r) : WeylElem r := weylOfSigns (fun k => decide (k = i))
/-- Coordinate transposition $(i, j) \in W(\mathfrak{g}, \mathfrak{a})$. -/
def weylSwap {r : ℕ} (i j : Fin r) : WeylElem r :=
  { signFlip := fun _ => false, perm := Equiv.swap i j }
theorem weylOfSigns_mul {r : ℕ} (ε₁ ε₂ : Fin r → Bool) :
    weylOfSigns ε₁ * weylOfSigns ε₂ = weylOfSigns (fun i => bne (ε₁ i) (ε₂ i)) :=
  weylElem_ext (funext fun _ => rfl) (mul_one 1)
theorem weylOfSigns_sq_eq_one {r : ℕ} (ε : Fin r → Bool) : weylOfSigns ε ^ 2 = 1 := by
  rw [sq, weylOfSigns_mul]
  exact weylElem_ext (funext fun i => bne_self_eq_false (ε i)) rfl
theorem weylOfSigns_comm {r : ℕ} (ε₁ ε₂ : Fin r → Bool) :
    weylOfSigns ε₁ * weylOfSigns ε₂ = weylOfSigns ε₂ * weylOfSigns ε₁ := by
  rw [weylOfSigns_mul, weylOfSigns_mul]
  exact weylElem_ext
    (funext fun i => (by decide : ∀ x y : Bool, bne x y = bne y x) (ε₁ i) (ε₂ i)) rfl
theorem weylSignRefl_props {r : ℕ} (i : Fin r) :
    (weylSignRefl i) ^ 2 = 1 ∧ weylActInt (weylSignRefl i) (kirLongRoot false i) =
      kirLongRoot true i := by
  refine ⟨weylOfSigns_sq_eq_one _, ?_⟩
  rw [weylActInt_long]
  have hp : (weylSignRefl i).perm i = i := rfl
  have hs : (weylSignRefl i).signFlip i = true := by simp [weylSignRefl, weylOfSigns]
  rw [hp, hs]
  rfl
theorem weylSwap_sq {r : ℕ} (i j : Fin r) : (weylSwap i j) ^ 2 = 1 := by
  rw [sq]
  exact weylElem_ext (funext fun _ => rfl) (by simp [weylSwap])

end HyperoctahedralWeyl

section PlancherelAndRgp

/-- Discrete-series $M$-parameter invariant on $M \simeq U(1)^r \times U(|p - q|)$. -/
structure RgpParam (s : UpqSig) where
  /-- Split torus integer character weights $(m_0, \dots, m_{r-1}) \in \mathbb{Z}^r$. -/
  mWeight : Fin (kirSplitRank s) → ℤ
  /-- Anisotropic discrete-series shift parameter on $U(|p - q|)$. -/
  anisoShift : ℤ
/-- Minimal parabolic induction parameter $(\sigma, \nu)$ on $MA$. -/
structure InducePoint (s : UpqSig) (K : Type*) where
  /-- Discrete-series representation parameter $\sigma$ on $M$. -/
  discParam : RgpParam s
  /-- Continuous imaginary-axis induction parameter $\nu \in \mathfrak{a}^* \otimes K$. -/
  contParam : Fin (kirSplitRank s) → K
/-- Weyl action on discrete $M$-parameters. -/
def weylActParam {s : UpqSig} (w : WeylElem (kirSplitRank s)) (p : RgpParam s) : RgpParam s :=
  { mWeight := fun i => p.mWeight (w.perm.symm i), anisoShift := p.anisoShift }
/-- Stabilizer condition $w \in W(\sigma, \nu)$: $w\sigma = \sigma$ and $w\nu = \nu$. -/
def IsInStab {s : UpqSig} {K : Type*} [Ring K] (pt : InducePoint s K)
    (w : WeylElem (kirSplitRank s)) : Prop :=
  weylActParam w pt.discParam = pt.discParam ∧ weylActVec w pt.contParam = pt.contParam
theorem isInStab_one {s : UpqSig} {K : Type*} [Ring K] (pt : InducePoint s K) : IsInStab pt 1 :=
  ⟨match pt.discParam with | ⟨_, _⟩ => rfl, weylActVec_one pt.contParam⟩
theorem isInStab_mul {s : UpqSig} {K : Type*} [Ring K] (pt : InducePoint s K)
    {w₁ w₂ : WeylElem (kirSplitRank s)} (hw₁ : IsInStab pt w₁) (hw₂ : IsInStab pt w₂) :
    IsInStab pt (w₁ * w₂) := by
  refine ⟨?_, by rw [weylActVec_mul, hw₂.2, hw₁.2]⟩
  have hcomp : weylActParam (w₁ * w₂) pt.discParam =
      weylActParam w₁ (weylActParam w₂ pt.discParam) := rfl
  rw [hcomp, hw₂.1, hw₁.1]
theorem isInStab_inv {s : UpqSig} {K : Type*} [Ring K] (pt : InducePoint s K)
    {w : WeylElem (kirSplitRank s)} (hw : IsInStab pt w) : IsInStab pt w⁻¹ := by
  refine ⟨?_, ?_⟩
  · rcases pt with ⟨⟨mw, as⟩, _⟩
    have hmw : ∀ i, mw (w.perm i) = mw i := fun i => by
      simpa [weylActParam] using (congr_fun (congr_arg RgpParam.mWeight hw.1) (w.perm i)).symm
    exact congr_arg (fun f => RgpParam.mk f as) (funext hmw)
  · have hcomp := weylActVec_mul w⁻¹ w pt.contParam
    rw [inv_mul_cancel, weylActVec_one, hw.2] at hcomp
    exact hcomp.symm
/-- Long-root parity residue $(m_i + p + q) \bmod 2 \in \{0, 1\}$. -/
def longParBit (s : UpqSig) (p : RgpParam s) (i : Fin (kirSplitRank s)) : ℤ :=
  (p.mWeight i + (kirTotalDim s : ℤ)) % 2
/-- Local algebraic Harish-Chandra Plancherel numerator factor $\mu_\alpha(\sigma, \nu) \in K$
across short ($\|\alpha\|^2 = 1$), medium ($\|\alpha\|^2 = 2$), and long ($\|\alpha\|^2 = 4$)
restricted roots of $U(p, q)$. -/
def planchVal {s : UpqSig} {K : Type*} [CommRing K] (p : RgpParam s)
    (ν : Fin (kirSplitRank s) → K) (α : Fin (kirSplitRank s) → ℤ) : K :=
  let pairNu : K := ∑ k : Fin (kirSplitRank s), ν k * (α k : K)
  let shortTerm : K := if kirRootDot α α = 1 then
      ((∑ k : Fin (kirSplitRank s), |α k| * (p.mWeight k - p.anisoShift) ^ 2 : ℤ) : K) else 0
  let medTerm : K := if kirRootDot α α = 2 then
      (((∑ a : Fin (kirSplitRank s), ∑ b : Fin (kirSplitRank s),
        |α a| * |α b| * (p.mWeight a - p.mWeight b) ^ 2) / 2 : ℤ) : K) else 0
  let longTerm : K := if kirRootDot α α = 4 then
      ∑ k : Fin (kirSplitRank s), (if |α k| = 2 then (longParBit s p k : K) else 0) else 0
  shortTerm + medTerm + longTerm + pairNu ^ 2
theorem longParBit_zero_or_one (s : UpqSig) (p : RgpParam s) (i : Fin (kirSplitRank s)) :
    longParBit s p i = 0 ∨ longParBit s p i = 1 :=
  Int.emod_two_eq_zero_or_one (p.mWeight i + (kirTotalDim s : ℤ))
theorem planchVal_long_zero {s : UpqSig} {K : Type*} [CommRing K] (p : RgpParam s) (b : Bool)
    (i : Fin (kirSplitRank s)) :
    planchVal (K := K) p 0 (kirLongRoot b i) = (longParBit s p i : K) := by
  unfold planchVal
  rw [kirRootDot_long b i]
  cases b with
  | false => simp [kirLongRoot, apply_ite abs]
  | true => simp [kirLongRoot, apply_ite abs]
theorem planchVal_short_zero {s : UpqSig} {K : Type*} [CommRing K] (p : RgpParam s) (b : Bool)
    (i : Fin (kirSplitRank s)) :
    planchVal (K := K) p 0 (kirShortRoot b i) = ((p.mWeight i - p.anisoShift : ℤ) : K) ^ 2 := by
  unfold planchVal
  rw [kirRootDot_short b i]
  simp [kirShortRoot, apply_ite abs, kirSignInt_abs]
theorem planchVal_med_zero {s : UpqSig} {K : Type*} [CommRing K] (p : RgpParam s) (b₁ b₂ : Bool)
    {i j : Fin (kirSplitRank s)} (hij : i ≠ j) :
    planchVal (K := K) p 0 (kirMedRoot b₁ b₂ i j) = ((p.mWeight i - p.mWeight j : ℤ) : K) ^ 2 := by
  unfold planchVal
  rw [kirRootDot_med b₁ b₂ hij]
  have habs (k : Fin (kirSplitRank s)) :
      |kirMedRoot b₁ b₂ i j k| = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    by_cases hki : k = i
    · subst hki
      simp [kirMedRoot, hij, kirSignInt_abs]
    · simp [kirMedRoot, hki, apply_ite abs, kirSignInt_abs]
  have hdbl : (∑ a : Fin (kirSplitRank s), ∑ b : Fin (kirSplitRank s),
      |kirMedRoot b₁ b₂ i j a| * |kirMedRoot b₁ b₂ i j b| * (p.mWeight a - p.mWeight b) ^ 2) =
      2 * (p.mWeight i - p.mWeight j) ^ 2 := by
    simp [habs, add_mul, mul_add, ite_mul, Finset.sum_add_distrib]
    ring
  dsimp only
  rw [hdbl, Int.mul_ediv_cancel_left _ (by decide)]
  norm_num
theorem planchVal_weylAct {s : UpqSig} {K : Type*} [CommRing K] (w : WeylElem (kirSplitRank s))
    (p : RgpParam s) (ν : Fin (kirSplitRank s) → K) (α : Fin (kirSplitRank s) → ℤ) :
    planchVal (weylActParam w p) (weylActVec w ν) (weylActInt w α) = planchVal p ν α := by
  have hdot := kirRootDot_weylActInt w α α
  have habs (k : Fin (kirSplitRank s)) : |weylActInt w α k| = |α (w.perm.symm k)| := by
    simp [weylActInt, abs_mul, kirSignInt_abs]
  have hterm (k : Fin (kirSplitRank s)) :
      weylActVec w ν k * (weylActInt w α k : K) = ν (w.perm.symm k) * (α (w.perm.symm k) : K) := by
    simp only [weylActVec, weylActInt, Int.cast_mul, kirSignVal_intCast]
    rw [mul_mul_mul_comm, kirSignVal_mul_self, one_mul]
  have hpair := (Finset.sum_congr rfl fun k _ => hterm k).trans
    (Equiv.sum_comp w.perm.symm fun k => ν k * (α k : K))
  have hshort := Equiv.sum_comp w.perm.symm (fun k => |α k| * (p.mWeight k - p.anisoShift) ^ 2)
  have hmed := (Equiv.sum_comp w.perm.symm fun a => ∑ b : Fin (kirSplitRank s),
      |α a| * |α (w.perm.symm b)| * (p.mWeight a - p.mWeight (w.perm.symm b)) ^ 2).trans
    (Finset.sum_congr rfl fun a _ => Equiv.sum_comp w.perm.symm
      fun b => |α a| * |α b| * (p.mWeight a - p.mWeight b) ^ 2)
  have hlong := Equiv.sum_comp w.perm.symm
    (fun k => if |α k| = 2 then (((p.mWeight k + (kirTotalDim s : ℤ)) % 2 : ℤ) : K) else 0)
  unfold planchVal
  dsimp only
  simp only [hdot, habs, weylActParam, longParBit]
  rw [hshort, hmed, hlong, hpair]
/-- Positive zero-Plancherel root cone $\Delta_0^+(\sigma) = \{\alpha \in \Delta^+ :
\mu_\alpha(\sigma, 0) = 0\}$. -/
def IsZeroRoot (s : UpqSig) (K : Type*) [CommRing K] (p : RgpParam s)
    (α : Fin (kirSplitRank s) → ℤ) : Prop := IsPosRoot s α ∧ planchVal (K := K) p 0 α = 0
/-- Coordinate index predicate $i \in I_0(\sigma)$ where $\mu_{2e_i}(\sigma, 0) = 0$. -/
def IsZeroIdx {s : UpqSig} (p : RgpParam s) (i : Fin (kirSplitRank s)) : Prop :=
  longParBit s p i = 0
/-- Regular discrete-series $M$-parameter condition: distinct split $U(1)^r$ weights and, when
$p \ne q$, disjointness from the anisotropic shift weight. -/
def IsDiscParam {s : UpqSig} (p : RgpParam s) : Prop :=
  Function.Injective p.mWeight ∧
    (IsAnisoSig s → ∀ i : Fin (kirSplitRank s), p.mWeight i ≠ p.anisoShift)
theorem isZeroIdx_iff_planchVal_zero {s : UpqSig} (K : Type*) [CommRing K] [CharZero K]
    (p : RgpParam s) (i : Fin (kirSplitRank s)) :
    IsZeroIdx p i ↔ planchVal (K := K) p 0 (kirLongRoot false i) = 0 := by
  rw [planchVal_long_zero]
  exact Int.cast_eq_zero.symm
theorem isZeroRoot_iff_long {s : UpqSig} (K : Type*) [CommRing K] [NoZeroDivisors K] [CharZero K]
    {p : RgpParam s} (hdisc : IsDiscParam p) (α : Fin (kirSplitRank s) → ℤ) :
    IsZeroRoot s K p α ↔ ∃ i : Fin (kirSplitRank s), IsZeroIdx p i ∧ α = kirLongRoot false i := by
  constructor
  · rintro ⟨⟨hroot, hpos⟩, hmu⟩
    rcases hroot with ⟨b, i, rfl⟩ | ⟨b₁, b₂, i, j, hij, rfl⟩ | ⟨haniso, b, i, rfl⟩
    · cases b with
      | false => exact ⟨i, (isZeroIdx_iff_planchVal_zero K p i).mpr hmu, rfl⟩
      | true => exact False.elim (not_isLexPos_long_true i hpos)
    · rw [planchVal_med_zero p b₁ b₂ hij, sq_eq_zero_iff, Int.cast_eq_zero, sub_eq_zero] at hmu
      exact False.elim (hij (hdisc.1 hmu))
    · rw [planchVal_short_zero p b i, sq_eq_zero_iff, Int.cast_eq_zero, sub_eq_zero] at hmu
      exact False.elim (hdisc.2 haniso i hmu)
  · rintro ⟨i, hi, rfl⟩
    exact ⟨isPosRoot_long_false s i, (isZeroIdx_iff_planchVal_zero K p i).mp hi⟩
/-- Membership in the zero-Plancherel long-root reflection subgroup $W^\circ(\sigma)$ generated
by $\{s_{2e_i} : i \in I_0(\sigma)\}$. -/
def IsZeroWeyl {s : UpqSig} (p : RgpParam s) (w : WeylElem (kirSplitRank s)) : Prop :=
  w.perm = 1 ∧ ∀ i : Fin (kirSplitRank s), w.signFlip i = true → IsZeroIdx p i
/-- Membership in $W^\circ(\sigma, \nu) = W^\circ(\sigma) \cap W(\sigma, \nu)$. -/
def IsStabRefl {s : UpqSig} {K : Type*} [Ring K] (pt : InducePoint s K)
    (w : WeylElem (kirSplitRank s)) : Prop := IsZeroWeyl pt.discParam w ∧ IsInStab pt w
/-- Analytic $R$-group membership $w \in R(\sigma, \nu)$: $w \in W(\sigma, \nu)$ and
$w(\Delta_0^+(\sigma)) \subseteq \Delta^+$. -/
def IsInRgp {s : UpqSig} {K : Type*} [CommRing K] (pt : InducePoint s K)
    (w : WeylElem (kirSplitRank s)) : Prop :=
  IsInStab pt w ∧ ∀ α : Fin (kirSplitRank s) → ℤ,
    IsZeroRoot s K pt.discParam α → IsPosRoot s (weylActInt w α)
theorem isStabRefl_zero_iff {s : UpqSig} {K : Type*} [Ring K] (p : RgpParam s)
    (w : WeylElem (kirSplitRank s)) :
    IsStabRefl (InducePoint.mk p (0 : Fin (kirSplitRank s) → K)) w ↔ IsZeroWeyl p w :=
  ⟨fun h => h.1, fun hw => ⟨hw, by
    rw [weylActParam, hw.1]
    exact match p with | ⟨_, _⟩ => rfl, funext fun _ => by simp [weylActVec]⟩⟩
/-- Active $R$-group coordinate predicate $i \in A(\sigma, \nu)$. -/
def IsActiveIdx {s : UpqSig} {K : Type*} [CommRing K] (pt : InducePoint s K)
    (i : Fin (kirSplitRank s)) : Prop :=
  pt.contParam i = 0 ∧ longParBit s pt.discParam i = 1 ∧
    (IsAnisoSig s → pt.discParam.mWeight i ≠ pt.discParam.anisoShift) ∧
    (∀ j : Fin (kirSplitRank s), i < j → pt.discParam.mWeight i ≠ pt.discParam.mWeight j)
theorem isInRgp_perm_eq_one {s : UpqSig} {K : Type*} [CommRing K] (pt : InducePoint s K)
    {w : WeylElem (kirSplitRank s)} (hw : IsInRgp pt w) : w.perm = 1 := by
  by_contra hne
  obtain ⟨k₀, hk₀⟩ := not_forall.mp (mt Equiv.ext hne)
  let moved : Finset (Fin (kirSplitRank s)) := Finset.univ.filter (fun k => w.perm k ≠ k)
  have hmoved : moved.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
  let i : Fin (kirSplitRank s) := moved.min' hmoved
  have hi_ne : w.perm i ≠ i := (Finset.mem_filter.mp (Finset.min'_mem moved hmoved)).2
  let j : Fin (kirSplitRank s) := w.perm.symm i
  have hj_apply : w.perm j = i := Equiv.apply_symm_apply w.perm i
  have hj_ne : j ≠ i := fun hji => hi_ne (by simpa [hji] using hj_apply)
  have hij : i < j := lt_of_le_of_ne
    (Finset.min'_le moved j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
      rw [hj_apply]
      exact hj_ne.symm⟩)) hj_ne.symm
  have hpi_gt : i < w.perm i := by
    rcases lt_trichotomy (w.perm i) i with hlt | heq | hgt
    · have hnot : w.perm i ∉ moved := fun hm => not_le.mpr hlt (Finset.min'_le moved _ hm)
      have hfix : w.perm (w.perm i) = w.perm i := by
        by_contra hnf
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnf⟩)
      exact False.elim (hi_ne (w.perm.injective hfix))
    · exact False.elim (hi_ne heq)
    · exact hgt
  have htau_lt : w.perm j < w.perm i := by simpa [hj_apply] using hpi_gt
  have hm_eq : pt.discParam.mWeight i = pt.discParam.mWeight j := by
    simpa [weylActParam, j] using (congr_fun (congr_arg RgpParam.mWeight hw.1.1) i).symm
  have hmed_zero (b₂ : Bool) : IsZeroRoot s K pt.discParam (kirMedRoot false b₂ i j) :=
    ⟨⟨Or.inr (Or.inl ⟨false, b₂, i, j, ne_of_lt hij, rfl⟩), isLexPos_med_of_lt b₂ hij⟩, by
      rw [planchVal_med_zero pt.discParam false b₂ (ne_of_lt hij), hm_eq]
      simp⟩
  have hpos_minus := (hw.2 _ (hmed_zero true)).2
  have hpos_plus := (hw.2 _ (hmed_zero false)).2
  rw [weylActInt_med] at hpos_minus hpos_plus
  have hlead (s₁ s₂ : Bool) (hlex : IsLexPos (kirMedRoot s₁ s₂ (w.perm i) (w.perm j))) :
      s₂ = false := by
    rw [show kirMedRoot s₁ s₂ (w.perm i) (w.perm j) = kirMedRoot s₂ s₁ (w.perm j) (w.perm i) from
      funext fun k => by simp [kirMedRoot, add_comm]] at hlex
    exact isLexPos_med_lead htau_lt hlex
  exact (by decide : ∀ b : Bool, bne b true = false → bne b false = false → False)
    (w.signFlip (w.perm j)) (hlead _ _ hpos_minus) (hlead _ _ hpos_plus)
private theorem contParam_zero_of_stab {s : UpqSig} {K : Type*} [CommRing K] [NoZeroDivisors K]
    [CharZero K] {pt : InducePoint s K} {w : WeylElem (kirSplitRank s)} (hw : IsInStab pt w)
    (hp : w.perm = 1) {i : Fin (kirSplitRank s)} (hi : w.signFlip i = true) :
    pt.contParam i = 0 := by
  have hnu := congr_fun hw.2 i
  rw [weylActVec, hp] at hnu
  have hsymm : (1 : Equiv.Perm (Fin (kirSplitRank s))).symm i = i := rfl
  rw [hsymm, hi, kirSignVal_true] at hnu
  exact (mul_eq_zero.mp (by linear_combination -hnu : (2 : K) * pt.contParam i = 0)).resolve_left
    two_ne_zero
private theorem isInStab_of_perm_one {s : UpqSig} {K : Type*} [Ring K] (pt : InducePoint s K)
    {w : WeylElem (kirSplitRank s)} (hp : w.perm = 1)
    (hz : ∀ i, w.signFlip i = true → pt.contParam i = 0) : IsInStab pt w := by
  refine ⟨?_, funext fun i => ?_⟩
  · unfold weylActParam
    rw [hp]
    cases pt.discParam
    rfl
  · rw [weylActVec, hp]
    have hsymm : (1 : Equiv.Perm (Fin (kirSplitRank s))).symm i = i := rfl
    rw [hsymm]
    cases hb : w.signFlip i with
    | false => simp
    | true => rw [hz i hb, mul_zero]
theorem isInRgp_iff_active {s : UpqSig} {K : Type*} [CommRing K] [NoZeroDivisors K] [CharZero K]
    (pt : InducePoint s K) (w : WeylElem (kirSplitRank s)) :
    IsInRgp pt w ↔ w.perm = 1 ∧ ∀ i : Fin (kirSplitRank s), w.signFlip i = true →
      IsActiveIdx pt i := by
  rcases w with ⟨ε, τ⟩
  constructor
  · intro hw
    have hp : τ = 1 := isInRgp_perm_eq_one pt hw
    subst hp
    have hp1 : ∀ k : Fin (kirSplitRank s), (1 : Equiv.Perm (Fin (kirSplitRank s))) k = k :=
      fun _ => rfl
    refine ⟨rfl, fun i hi => ⟨contParam_zero_of_stab hw.1 rfl hi, ?_, ?_, ?_⟩⟩
    · rcases longParBit_zero_or_one s pt.discParam i with hz | ho
      · have hpos := (hw.2 _ ⟨isPosRoot_long_false s i,
          (isZeroIdx_iff_planchVal_zero K pt.discParam i).mp hz⟩).2
        rw [weylActInt_long, hp1 i, hi] at hpos
        exact False.elim (not_isLexPos_long_true i hpos)
      · exact ho
    · intro haniso heq
      have hpos := (hw.2 _ ⟨⟨Or.inr (Or.inr ⟨haniso, false, i, rfl⟩), isLexPos_short_false i⟩,
        by simp [planchVal_short_zero, heq]⟩).2
      rw [weylActInt_short, hp1 i, hi] at hpos
      exact not_isLexPos_short_true i hpos
    · intro j hij heq
      have hpos := (hw.2 _ ⟨⟨Or.inr (Or.inl ⟨false, false, i, j, ne_of_lt hij, rfl⟩),
        isLexPos_med_of_lt false hij⟩,
        by simp [planchVal_med_zero pt.discParam false false (ne_of_lt hij), heq]⟩).2
      rw [weylActInt_med, hp1 i, hp1 j, hi] at hpos
      exact Bool.noConfusion (isLexPos_med_lead hij hpos)
  · rintro ⟨hp, hact⟩
    dsimp only at hp
    subst hp
    have hp1 : ∀ k : Fin (kirSplitRank s), (1 : Equiv.Perm (Fin (kirSplitRank s))) k = k :=
      fun _ => rfl
    refine ⟨isInStab_of_perm_one pt rfl fun i hi => (hact i hi).1,
      fun α ⟨⟨hroot, hlex⟩, hmu⟩ => ⟨isUpqRoot_weylActInt _ hroot, ?_⟩⟩
    rcases hroot with ⟨b, i, rfl⟩ | ⟨b₁, b₂, i, j, hij, rfl⟩ | ⟨haniso, b, i, rfl⟩
    · cases b with
      | false =>
        rw [planchVal_long_zero, Int.cast_eq_zero] at hmu
        have hsf : ({ signFlip := ε, perm := 1 } : WeylElem (kirSplitRank s)).signFlip i = false :=
          Bool.eq_false_iff.mpr fun hb => by
            have h1 := (hact i hb).2.1
            omega
        rw [weylActInt_long, hp1 i, hsf]
        exact isLexPos_long_false i
      | true => exact False.elim (not_isLexPos_long_true i hlex)
    · rw [planchVal_med_zero pt.discParam b₁ b₂ hij, sq_eq_zero_iff, Int.cast_eq_zero,
        sub_eq_zero] at hmu
      have hmed_case (c₁ c₂ : Bool) (u v : Fin (kirSplitRank s)) (huv : u < v)
          (hmuv : pt.discParam.mWeight u = pt.discParam.mWeight v)
          (hlu : IsLexPos (kirMedRoot c₁ c₂ u v)) :
          IsLexPos (weylActInt ⟨ε, 1⟩ (kirMedRoot c₁ c₂ u v)) := by
        rw [isLexPos_med_lead huv hlu, weylActInt_med, hp1 u, hp1 v,
          Bool.eq_false_iff.mpr fun hb => (hact u hb).2.2.2 v huv hmuv]
        exact isLexPos_med_of_lt _ huv
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hmed_case b₁ b₂ i j hlt hmu hlex
      · have hsym : kirMedRoot b₁ b₂ i j = kirMedRoot b₂ b₁ j i :=
          funext fun k => by simp [kirMedRoot, add_comm]
        rw [hsym] at hlex ⊢
        exact hmed_case b₂ b₁ j i hgt hmu.symm hlex
    · cases b with
      | false =>
        rw [planchVal_short_zero, sq_eq_zero_iff, Int.cast_eq_zero, sub_eq_zero] at hmu
        rw [weylActInt_short, hp1 i, Bool.eq_false_iff.mpr fun hb => (hact i hb).2.2.1 haniso hmu]
        exact isLexPos_short_false i
      | true => exact False.elim (not_isLexPos_short_true i hlex)
theorem isInRgp_one {s : UpqSig} {K : Type*} [CommRing K] (pt : InducePoint s K) : IsInRgp pt 1 :=
  ⟨isInStab_one pt, fun α hzero => (weylActInt_one α).symm ▸ hzero.1⟩
theorem isInRgp_mul {s : UpqSig} {K : Type*} [CommRing K] [NoZeroDivisors K] [CharZero K]
    (pt : InducePoint s K) {r₁ r₂ : WeylElem (kirSplitRank s)}
    (hr₁ : IsInRgp pt r₁) (hr₂ : IsInRgp pt r₂) : IsInRgp pt (r₁ * r₂) := by
  rw [isInRgp_iff_active] at hr₁ hr₂ ⊢
  refine ⟨by simp [hr₁.1, hr₂.1], fun i hi => ?_⟩
  have hmul : (r₁ * r₂).signFlip i = bne (r₁.signFlip i) (r₂.signFlip i) := by
    rw [weylElem_mul_signFlip, hr₁.1]
    rfl
  rw [hmul] at hi
  cases h1 : r₁.signFlip i with
  | false =>
    rw [h1] at hi
    exact hr₂.2 i (by simpa using hi)
  | true => exact hr₁.2 i h1
theorem isInRgp_sq_eq_one {s : UpqSig} {K : Type*} [CommRing K] (pt : InducePoint s K)
    {r : WeylElem (kirSplitRank s)} (hr : IsInRgp pt r) : r ^ 2 = 1 := by
  rw [show r = weylOfSigns r.signFlip from weylElem_ext rfl (isInRgp_perm_eq_one pt hr)]
  exact weylOfSigns_sq_eq_one r.signFlip
theorem isInRgp_mul_comm {s : UpqSig} {K : Type*} [CommRing K] (pt : InducePoint s K)
    {r₁ r₂ : WeylElem (kirSplitRank s)} (hr₁ : IsInRgp pt r₁) (hr₂ : IsInRgp pt r₂) :
    r₁ * r₂ = r₂ * r₁ := by
  rw [show r₁ = weylOfSigns r₁.signFlip from weylElem_ext rfl (isInRgp_perm_eq_one pt hr₁),
    show r₂ = weylOfSigns r₂.signFlip from weylElem_ext rfl (isInRgp_perm_eq_one pt hr₂)]
  exact weylOfSigns_comm r₁.signFlip r₂.signFlip
/-- Decidable instance for `IsAnisoSig s`. -/
scoped instance instDecAniso (s : UpqSig) : Decidable (IsAnisoSig s) :=
  inferInstanceAs (Decidable (s.pPred < s.qPred ∨ s.qPred < s.pPred))
/-- Decidable instance for `IsActiveIdx pt i`. -/
scoped instance instDecActive {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) (i : Fin (kirSplitRank s)) : Decidable (IsActiveIdx pt i) := by
  unfold IsActiveIdx
  infer_instance
/-- Decidable instance for `IsInStab pt w`. -/
scoped instance instDecStab {s : UpqSig} {K : Type*} [Ring K] [DecidableEq K]
    (pt : InducePoint s K) (w : WeylElem (kirSplitRank s)) : Decidable (IsInStab pt w) :=
  decidable_of_iff ((∀ i, pt.discParam.mWeight (w.perm.symm i) = pt.discParam.mWeight i) ∧
      weylActVec w pt.contParam = pt.contParam)
    ⟨fun ⟨hm, hnu⟩ => ⟨by
        rcases pt with ⟨⟨mw, as⟩, _⟩
        exact congr_arg (fun f => RgpParam.mk f as) (funext hm), hnu⟩,
      fun ⟨hm, hnu⟩ => ⟨fun i => congr_fun (congr_arg RgpParam.mWeight hm) i, hnu⟩⟩
/-- Decidable instance for `IsZeroIdx p i`. -/
scoped instance instDecZero {s : UpqSig} (p : RgpParam s) (i : Fin (kirSplitRank s)) :
    Decidable (IsZeroIdx p i) := inferInstanceAs (Decidable (longParBit s p i = 0))
/-- Decidable instance for `IsZeroWeyl p w`. -/
scoped instance instDecKernel {s : UpqSig} (p : RgpParam s) (w : WeylElem (kirSplitRank s)) :
    Decidable (IsZeroWeyl p w) :=
  inferInstanceAs (Decidable (w.perm = 1 ∧ ∀ i, w.signFlip i = true → IsZeroIdx p i))
/-- Decidable instance for `IsStabRefl pt w`. -/
scoped instance instDecRefl {s : UpqSig} {K : Type*} [Ring K] [DecidableEq K]
    (pt : InducePoint s K) (w : WeylElem (kirSplitRank s)) : Decidable (IsStabRefl pt w) :=
  inferInstanceAs (Decidable (IsZeroWeyl pt.discParam w ∧ IsInStab pt w))
/-- Finite set $A(\sigma, \nu) \subseteq \mathrm{Fin}\,r$ of active $R$-group coordinates. -/
def activeFinset {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) : Finset (Fin (kirSplitRank s)) :=
  Finset.univ.filter (fun i => IsActiveIdx pt i)
/-- $2$-rank $d = |A(\sigma, \nu)|$ of the elementary abelian $R$-group $R(\sigma, \nu)$. -/
def rgpRank {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K] (pt : InducePoint s K) : ℕ :=
  (activeFinset pt).card
/-- Finite set of elements of $W(\sigma, \nu)$. -/
def stabFinset {s : UpqSig} {K : Type*} [Ring K] [DecidableEq K]
    (pt : InducePoint s K) : Finset (WeylElem (kirSplitRank s)) :=
  Finset.univ.filter (fun w => IsInStab pt w)
/-- Finite set of elements of $W^\circ(\sigma, \nu) = W^\circ(\sigma) \cap W(\sigma, \nu)$. -/
def stabReflFinset {s : UpqSig} {K : Type*} [Ring K] [DecidableEq K]
    (pt : InducePoint s K) : Finset (WeylElem (kirSplitRank s)) :=
  Finset.univ.filter (fun w => IsStabRefl pt w)
/-- Finite set of elements of $R(\sigma, \nu)$ characterized by active sign-flip coordinates. -/
def rgpFinset {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) : Finset (WeylElem (kirSplitRank s)) :=
  Finset.univ.filter
    (fun w => w.perm = 1 ∧ ∀ i : Fin (kirSplitRank s), w.signFlip i = true → IsActiveIdx pt i)
/-- Active zero-Plancherel reflection coordinate set $\{i \in I_0(\sigma) : \nu_i = 0\}$. -/
def zeroReflFinset {s : UpqSig} {K : Type*} [Ring K] [DecidableEq K]
    (pt : InducePoint s K) : Finset (Fin (kirSplitRank s)) :=
  Finset.univ.filter (fun i => pt.contParam i = 0 ∧ IsZeroIdx pt.discParam i)
theorem mem_rgpFinset_iff {s : UpqSig} {K : Type*} [CommRing K] [NoZeroDivisors K] [CharZero K]
    [DecidableEq K] (pt : InducePoint s K) (w : WeylElem (kirSplitRank s)) :
    w ∈ rgpFinset pt ↔ IsInRgp pt w := by simp [rgpFinset, isInRgp_iff_active]
theorem rgpRank_le_splitRank {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) : rgpRank pt ≤ kirSplitRank s :=
  (Finset.card_filter_le _ _).trans (by simp)
private theorem card_pureSign_filter {r : ℕ} (P : Fin r → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun w : WeylElem r => w.perm = 1 ∧ ∀ i, w.signFlip i = true → P i)).card =
      2 ^ (Finset.univ.filter P).card := by
  let S := Finset.univ.filter P
  let T := Finset.univ.filter (fun w : WeylElem r => w.perm = 1 ∧ ∀ i, w.signFlip i = true → P i)
  let e : { w : WeylElem r // w ∈ T } ≃ ({ i : Fin r // i ∈ S } → Bool) :=
    { toFun := fun w i => w.1.signFlip i.1
      invFun := fun f => ⟨weylOfSigns (fun i => if h : i ∈ S then f ⟨i, h⟩ else false), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun i hi => ?_⟩
        simp only [weylOfSigns] at hi
        by_cases hmem : i ∈ S
        · exact (Finset.mem_filter.mp hmem).2
        · simp [hmem] at hi⟩
      left_inv := fun ⟨w, hw⟩ => by
        rcases (Finset.mem_filter.mp hw).2 with ⟨hp, hact⟩
        refine Subtype.ext (weylElem_ext (funext fun i => ?_) hp.symm)
        simp only [weylOfSigns]
        by_cases hmem : i ∈ S
        · simp [hmem]
        · simp only [hmem, ↓reduceDIte]
          cases hb : w.signFlip i with
          | false => rfl
          | true => exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hact i hb⟩))
      right_inv := fun f => funext fun ⟨i, hi⟩ => by simp [weylOfSigns, hi] }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] at hcard
  exact hcard
theorem card_rgpFinset_eq_pow {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) : (rgpFinset pt).card = 2 ^ rgpRank pt :=
  card_pureSign_filter (fun i => IsActiveIdx pt i)
theorem card_stabReflFinset_eq_pow {s : UpqSig} {K : Type*} [CommRing K] [NoZeroDivisors K]
    [CharZero K] [DecidableEq K] (pt : InducePoint s K) :
    (stabReflFinset pt).card = 2 ^ (zeroReflFinset pt).card := by
  have hset : stabReflFinset pt = Finset.univ.filter (fun w : WeylElem (kirSplitRank s) =>
      w.perm = 1 ∧ ∀ i, w.signFlip i = true → pt.contParam i = 0 ∧ IsZeroIdx pt.discParam i) := by
    ext w
    simp only [stabReflFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hp, hz⟩, hs⟩ => ⟨hp, fun i hi => ⟨contParam_zero_of_stab hs hp hi, hz i hi⟩⟩,
      fun ⟨hp, hb⟩ => ⟨⟨hp, fun i hi => (hb i hi).2⟩,
        isInStab_of_perm_one pt hp fun i hi => (hb i hi).1⟩⟩
  rw [hset]
  exact card_pureSign_filter (fun i => pt.contParam i = 0 ∧ IsZeroIdx pt.discParam i)
/-- Projection of $w \in W(\sigma, \nu)$ onto $W^\circ(\sigma, \nu)$. -/
def weylZeroPart {s : UpqSig} {K : Type*} (pt : InducePoint s K)
    (w : WeylElem (kirSplitRank s)) : WeylElem (kirSplitRank s) :=
  weylOfSigns (fun i => w.signFlip i && decide (longParBit s pt.discParam i = 0))
/-- Projection of $w \in W(\sigma, \nu)$ onto the analytic $R$-group $R(\sigma, \nu)$. -/
def weylRgpPart {s : UpqSig} {K : Type*} (pt : InducePoint s K)
    (w : WeylElem (kirSplitRank s)) : WeylElem (kirSplitRank s) :=
  weylOfSigns (fun i => w.signFlip i && decide (longParBit s pt.discParam i = 1))
private theorem isInStab_perm_one_of_disc {s : UpqSig} {K : Type*} [Ring K] {pt : InducePoint s K}
    (hdisc : IsDiscParam pt.discParam) {w : WeylElem (kirSplitRank s)} (hw : IsInStab pt w) :
    w.perm = 1 :=
  Equiv.ext fun i => (hdisc.1 (by
    simpa [weylActParam] using congr_fun (congr_arg RgpParam.mWeight hw.1) (w.perm i))).symm
theorem isStabRefl_weylZeroPart {s : UpqSig} {K : Type*} [CommRing K] [NoZeroDivisors K]
    [CharZero K] {pt : InducePoint s K} (hdisc : IsDiscParam pt.discParam)
    {w : WeylElem (kirSplitRank s)} (hw : IsInStab pt w) : IsStabRefl pt (weylZeroPart pt w) := by
  have hp : w.perm = 1 := isInStab_perm_one_of_disc hdisc hw
  refine ⟨⟨rfl, fun i hi => ?_⟩, isInStab_of_perm_one pt rfl fun i hi => ?_⟩
  · simp only [weylZeroPart, weylOfSigns, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.2
  · simp only [weylZeroPart, weylOfSigns, Bool.and_eq_true] at hi
    exact contParam_zero_of_stab hw hp hi.1
theorem isInRgp_weylRgpPart {s : UpqSig} {K : Type*} [CommRing K] [NoZeroDivisors K] [CharZero K]
    {pt : InducePoint s K} (hdisc : IsDiscParam pt.discParam)
    {w : WeylElem (kirSplitRank s)} (hw : IsInStab pt w) : IsInRgp pt (weylRgpPart pt w) := by
  have hp : w.perm = 1 := isInStab_perm_one_of_disc hdisc hw
  rw [isInRgp_iff_active]
  refine ⟨rfl, fun i hi => ?_⟩
  simp only [weylRgpPart, weylOfSigns, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact ⟨contParam_zero_of_stab hw hp hi.1, hi.2, fun han => hdisc.2 han i,
    fun j hij heq => ne_of_lt hij (hdisc.1 heq)⟩
theorem mul_weylZeroPart_weylRgpPart {s : UpqSig} {K : Type*} [Ring K] {pt : InducePoint s K}
    (hdisc : IsDiscParam pt.discParam) {w : WeylElem (kirSplitRank s)} (hw : IsInStab pt w) :
    weylZeroPart pt w * weylRgpPart pt w = w := by
  have hp : w.perm = 1 := isInStab_perm_one_of_disc hdisc hw
  unfold weylZeroPart weylRgpPart
  rw [weylOfSigns_mul]
  refine weylElem_ext (funext fun i => ?_) hp.symm
  simp only [weylOfSigns]
  rcases longParBit_zero_or_one s pt.discParam i with hz | ho
  · rw [hz]
    cases w.signFlip i with | false => rfl | true => rfl
  · rw [ho]
    cases w.signFlip i with | false => rfl | true => rfl
theorem stab_semidirect_unique {s : UpqSig} {K : Type*} [CommRing K] [NoZeroDivisors K]
    [CharZero K] {pt : InducePoint s K} (hdisc : IsDiscParam pt.discParam)
    {w w₀ r : WeylElem (kirSplitRank s)} (hw : IsInStab pt w) (hw₀ : IsStabRefl pt w₀)
    (hr : IsInRgp pt r) (hmul : w = w₀ * r) :
    w₀ = weylZeroPart pt w ∧ r = weylRgpPart pt w := by
  have hr_act := (isInRgp_iff_active pt r).mp hr
  have hw₀_eq : w₀ = weylZeroPart pt w := by
    refine weylElem_ext (funext fun i => ?_) hw₀.1.1
    have hbit : w.signFlip i = bne (w₀.signFlip i) (r.signFlip i) := by
      rw [hmul, weylElem_mul_signFlip, hw₀.1.1]
      rfl
    simp only [weylZeroPart, weylOfSigns, hbit]
    rcases longParBit_zero_or_one s pt.discParam i with hz | ho
    · have hrf : r.signFlip i = false := Bool.eq_false_iff.mpr fun hb => by
        have h1 := (hr_act.2 i hb).2.1
        omega
      rw [hz, hrf]
      cases w₀.signFlip i with | false => rfl | true => rfl
    · have hwf : w₀.signFlip i = false := Bool.eq_false_iff.mpr fun hb => by
        have h0 : longParBit s pt.discParam i = 0 := hw₀.1.2 i hb
        omega
      simp [ho, hwf]
  refine ⟨hw₀_eq, ?_⟩
  have hprod := mul_weylZeroPart_weylRgpPart hdisc hw
  conv_rhs at hprod => rw [hmul]
  rw [← hw₀_eq] at hprod
  exact (mul_left_cancel hprod).symm
theorem card_stabFinset_mul {s : UpqSig} {K : Type*} [CommRing K] [NoZeroDivisors K] [CharZero K]
    [DecidableEq K] {pt : InducePoint s K} (hdisc : IsDiscParam pt.discParam) :
    (stabFinset pt).card = (stabReflFinset pt).card * (rgpFinset pt).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
  · rintro ⟨w₀, r⟩ hmem
    rcases Finset.mem_product.mp hmem with ⟨hw₀, hr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isInStab_mul pt (Finset.mem_filter.mp hw₀).2.2 ((mem_rgpFinset_iff pt r).mp hr).1⟩
  · rintro ⟨w₁, r₁⟩ h₁ ⟨w₂, r₂⟩ h₂ heq
    dsimp only at heq
    rcases Finset.mem_product.mp h₁ with ⟨hw₁, hr₁⟩
    rcases Finset.mem_product.mp h₂ with ⟨hw₂, hr₂⟩
    have hw₁_s : IsStabRefl pt w₁ := (Finset.mem_filter.mp hw₁).2
    have hr₁_s : IsInRgp pt r₁ := (mem_rgpFinset_iff pt r₁).mp hr₁
    have hprod_s : IsInStab pt (w₁ * r₁) := isInStab_mul pt hw₁_s.2 hr₁_s.1
    have hu₁ := stab_semidirect_unique hdisc hprod_s hw₁_s hr₁_s rfl
    have hu₂ := stab_semidirect_unique hdisc hprod_s (Finset.mem_filter.mp hw₂).2
      ((mem_rgpFinset_iff pt r₂).mp hr₂) heq
    exact Prod.ext (hu₁.1.trans hu₂.1.symm) (hu₁.2.trans hu₂.2.symm)
  · intro w hw
    have hw_s : IsInStab pt w := (Finset.mem_filter.mp hw).2
    exact ⟨(weylZeroPart pt w, weylRgpPart pt w), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isStabRefl_weylZeroPart hdisc hw_s⟩,
        (mem_rgpFinset_iff pt _).mpr (isInRgp_weylRgpPart hdisc hw_s)⟩,
      mul_weylZeroPart_weylRgpPart hdisc hw_s⟩

end PlancherelAndRgp

section KnappSteinAlgebra

/-- Identity sign-flip vector of `(Fin d → Bool)` extracted from `weylOne d`. -/
def kirVecZero (d : ℕ) : Fin d → Bool := (weylOne d).signFlip
/-- Componentwise Boolean XOR addition on $(\mathbb{Z}/2\mathbb{Z})^d$. -/
def kirVecAdd {d : ℕ} (x y : Fin d → Bool) : Fin d → Bool := fun i => bne (x i) (y i)
@[scoped simp] theorem kirVecZero_apply (d : ℕ) (i : Fin d) : kirVecZero d i = false := rfl
@[scoped simp] theorem kirVecAdd_zero {d : ℕ} (x : Fin d → Bool) : kirVecAdd x (kirVecZero d) = x :=
  funext fun i => (by decide : ∀ b : Bool, bne b false = b) (x i)
@[scoped simp] theorem kirVecZero_add {d : ℕ} (x : Fin d → Bool) : kirVecAdd (kirVecZero d) x = x :=
  funext fun i => (by decide : ∀ b : Bool, bne false b = b) (x i)
@[scoped simp] theorem kirVecAdd_self {d : ℕ} (x : Fin d → Bool) : kirVecAdd x x = kirVecZero d :=
  funext fun i => bne_self_eq_false (x i)
theorem kirVecAdd_comm {d : ℕ} (x y : Fin d → Bool) : kirVecAdd x y = kirVecAdd y x :=
  funext fun i => (by decide : ∀ a b : Bool, bne a b = bne b a) (x i) (y i)
theorem kirVecAdd_assoc {d : ℕ} (x y z : Fin d → Bool) :
    kirVecAdd (kirVecAdd x y) z = kirVecAdd x (kirVecAdd y z) :=
  funext fun i => (by decide : ∀ a b c : Bool, bne (bne a b) c = bne a (bne b c)) (x i) (y i) (z i)
private theorem kirVecAdd_eq_self_right {d : ℕ} (g x : Fin d → Bool) :
    kirVecAdd g x = x ↔ g = kirVecZero d := by
  refine ⟨fun h => ?_, fun h => by rw [h, kirVecZero_add]⟩
  have h2 := congr_arg (fun v => kirVecAdd v x) h
  rwa [kirVecAdd_assoc, kirVecAdd_self, kirVecAdd_zero] at h2
private theorem kirVecAdd_eq_zero_iff {d : ℕ} (g x : Fin d → Bool) :
    kirVecAdd g x = kirVecZero d ↔ g = x := by
  simp only [funext_iff, kirVecAdd, kirVecZero_apply, bne_eq_false_iff_eq]
/-- Normalized Knapp-Stein intertwining operator $\mathcal{A}(g)$ on the regular $R$-packet
module $(\mathrm{Fin}\,d \to \mathrm{Bool}) \to K$, acting by genuine group translation. -/
def knappRegOp (K : Type*) [CommRing K] {d : ℕ} (g : Fin d → Bool) :
    ((Fin d → Bool) → K) →ₗ[K] ((Fin d → Bool) → K) where
  toFun f x := f (kirVecAdd g x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[scoped simp] theorem knappRegOp_apply (K : Type*) [CommRing K] {d : ℕ} (g : Fin d → Bool)
    (f : (Fin d → Bool) → K) (x : Fin d → Bool) : knappRegOp K g f x = f (kirVecAdd g x) := rfl
@[scoped simp] theorem knappRegOp_zero (K : Type*) [CommRing K] (d : ℕ) :
    knappRegOp K (kirVecZero d) = LinearMap.id := LinearMap.ext fun _ => funext fun _ => by simp
theorem knappRegOp_add (K : Type*) [CommRing K] {d : ℕ} (g₁ g₂ : Fin d → Bool) :
    knappRegOp K (kirVecAdd g₁ g₂) = (knappRegOp K g₁).comp (knappRegOp K g₂) :=
  LinearMap.ext fun _ => funext fun _ => by simp [kirVecAdd_assoc, kirVecAdd_comm g₁ g₂]
theorem knappRegOp_comp_self (K : Type*) [CommRing K] {d : ℕ} (g : Fin d → Bool) :
    (knappRegOp K g).comp (knappRegOp K g) = LinearMap.id := by
  rw [← knappRegOp_add, kirVecAdd_self, knappRegOp_zero]
theorem knappRegOp_comm (K : Type*) [CommRing K] {d : ℕ} (g₁ g₂ : Fin d → Bool) :
    (knappRegOp K g₁).comp (knappRegOp K g₂) = (knappRegOp K g₂).comp (knappRegOp K g₁) := by
  rw [← knappRegOp_add, ← knappRegOp_add, kirVecAdd_comm]
theorem knappRegOp_not_scalar (K : Type*) [CommRing K] [Nontrivial K] {d : ℕ} {g : Fin d → Bool}
    (hg : g ≠ kirVecZero d) : ¬ ∃ c : K, knappRegOp K g = c • LinearMap.id := by
  rintro ⟨c, hc⟩
  have h2 := congr_fun (LinearMap.congr_fun hc (Pi.single (kirVecZero d) 1)) g
  simp only [knappRegOp_apply, kirVecAdd_self, Pi.single_apply, hg, ↓reduceIte,
    LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, mul_zero] at h2
  exact one_ne_zero h2
theorem knappRegOp_linearIndep (K : Type*) [CommRing K] (d : ℕ) :
    LinearIndependent K (knappRegOp K (d := d)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc g
  have heval := congr_fun (LinearMap.congr_fun hc (Pi.single (kirVecZero d) 1)) g
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    knappRegOp_apply, Pi.single_apply, smul_eq_mul, kirVecAdd_eq_zero_iff, LinearMap.zero_apply,
    Pi.zero_apply] at heval
  simpa using heval
/-- Explicit linear isomorphism between $\mathrm{span}_K\{\mathcal{A}(g)\}_{g \in R}$ and the
$2^d$-dimensional function module $(\mathrm{Fin}\,d \to \mathrm{Bool}) \to K$. -/
noncomputable def knappSpanEquiv (K : Type*) [CommRing K] (d : ℕ) :
    Submodule.span K (Set.range (knappRegOp K (d := d))) ≃ₗ[K] ((Fin d → Bool) → K) where
  toFun T := T.1 (Pi.single (kirVecZero d) 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ g : Fin d → Bool, c g • knappRegOp K g,
    Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)⟩
  left_inv := fun ⟨T, hT⟩ => by
    apply Subtype.ext
    change (∑ g : Fin d → Bool, T (Pi.single (kirVecZero d) 1) g • knappRegOp K g) = T
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hT
    · rintro _ ⟨g₀, rfl⟩
      refine LinearMap.ext fun f => funext fun x => ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
        knappRegOp_apply, Pi.single_apply, smul_eq_mul, kirVecAdd_eq_zero_iff]
      simp
    · intro S₁ S₂ _ _ h₁ h₂
      simp [add_smul, Finset.sum_add_distrib, h₁, h₂]
    · intro a S _ hS
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hS]
  right_inv c := funext fun x => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      knappRegOp_apply, Pi.single_apply, smul_eq_mul, kirVecAdd_eq_zero_iff]
    simp
theorem knappSpanEquiv_apply (K : Type*) [CommRing K] {d : ℕ} (g : Fin d → Bool) :
    knappSpanEquiv K d ⟨knappRegOp K g, Submodule.subset_span ⟨g, rfl⟩⟩ g = 1 := by
  simp [knappSpanEquiv]
theorem knappSpan_rank (K : Type*) [Field K] (d : ℕ) :
    Module.rank K (Submodule.span K (Set.range (knappRegOp K (d := d)))) = (2 : Cardinal) ^ d := by
  rw [(knappSpanEquiv K d).rank_eq]
  simp only [rank_fun', Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_cast
theorem trace_knappRegOp (K : Type*) [CommRing K] {d : ℕ} (g : Fin d → Bool) :
    LinearMap.trace K ((Fin d → Bool) → K) (knappRegOp K g) =
      if g = kirVecZero d then (2 : K) ^ d else 0 := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin d → Bool))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr]
  have hterm (x : Fin d → Bool) :
      (knappRegOp K g) (Pi.single x 1) x = if g = kirVecZero d then (1 : K) else 0 := by
    simp only [knappRegOp_apply, Pi.single_apply, kirVecAdd_eq_self_right]
  simp [hterm]
/-- Active $R$-group sign projection of $w \in W(\mathfrak{g}, \mathfrak{a})$ at $(\sigma, \nu)$. -/
def weylRgpBits {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) (w : WeylElem (kirSplitRank s)) : Fin (kirSplitRank s) → Bool :=
  fun i => w.signFlip i && decide (IsActiveIdx pt i)
/-- Normalized Knapp-Stein intertwining operator $\mathcal{A}(w, \sigma, \nu)$ on the
split-packet module $(\mathrm{Fin}\,r \to \mathrm{Bool}) \to K$. -/
def knappWeylOp {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) (w : WeylElem (kirSplitRank s)) :
    ((Fin (kirSplitRank s) → Bool) → K) →ₗ[K] ((Fin (kirSplitRank s) → Bool) → K) :=
  knappRegOp K (weylRgpBits pt w)
theorem weylRgpBits_zero_of_zeroWeyl {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) {w : WeylElem (kirSplitRank s)} (hw : IsZeroWeyl pt.discParam w) :
    weylRgpBits pt w = kirVecZero (kirSplitRank s) := by
  funext i
  simp only [weylRgpBits, kirVecZero_apply]
  cases hb : w.signFlip i with
  | false => rfl
  | true =>
    have h0 : longParBit s pt.discParam i = 0 := hw.2 i hb
    have hnot : ¬ IsActiveIdx pt i := fun ha => absurd (h0 ▸ ha.2.1) (by decide)
    simp [hnot]
theorem knappWeylOp_eq_id_of_zeroWeyl {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) {w : WeylElem (kirSplitRank s)} (hw : IsZeroWeyl pt.discParam w) :
    knappWeylOp pt w = LinearMap.id := by
  rw [knappWeylOp, weylRgpBits_zero_of_zeroWeyl pt hw, knappRegOp_zero]
theorem knappWeylOp_comp_self {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) (w : WeylElem (kirSplitRank s)) :
    (knappWeylOp pt w).comp (knappWeylOp pt w) = LinearMap.id :=
  knappRegOp_comp_self K (weylRgpBits pt w)
private theorem knappWeylOp_mul_of_perm {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) {w₁ : WeylElem (kirSplitRank s)} (hp₁ : w₁.perm = 1)
    (w₂ : WeylElem (kirSplitRank s)) :
    knappWeylOp pt (w₁ * w₂) = (knappWeylOp pt w₁).comp (knappWeylOp pt w₂) := by
  have hsym₁ : w₁.perm.symm = Equiv.refl _ := by
    rw [hp₁]
    rfl
  unfold knappWeylOp
  rw [← knappRegOp_add]
  refine congr_arg (knappRegOp K) (funext fun i => ?_)
  simp only [weylRgpBits, kirVecAdd, weylElem_mul_signFlip, hsym₁, Equiv.refl_apply]
  exact (by decide : ∀ a b c : Bool, (bne a b && c) = bne (a && c) (b && c))
    (w₁.signFlip i) (w₂.signFlip i) (decide (IsActiveIdx pt i))
theorem knappWeylOp_mul_rgp {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    (pt : InducePoint s K) {r₁ : WeylElem (kirSplitRank s)} (hr₁ : IsInRgp pt r₁)
    (r₂ : WeylElem (kirSplitRank s)) :
    knappWeylOp pt (r₁ * r₂) = (knappWeylOp pt r₁).comp (knappWeylOp pt r₂) :=
  knappWeylOp_mul_of_perm pt (isInRgp_perm_eq_one pt hr₁) r₂
theorem knappWeylOp_mul_stab {s : UpqSig} {K : Type*} [CommRing K] [DecidableEq K]
    {pt : InducePoint s K} (hdisc : IsDiscParam pt.discParam)
    {w₁ w₂ : WeylElem (kirSplitRank s)} (hw₁ : IsInStab pt w₁) :
    knappWeylOp pt (w₁ * w₂) = (knappWeylOp pt w₁).comp (knappWeylOp pt w₂) :=
  knappWeylOp_mul_of_perm pt (isInStab_perm_one_of_disc hdisc hw₁) w₂
/-- Dual character pairing $\chi(g) = \prod_i (-1)^{\chi_i \wedge g_i} \in \{1, -1\} \subset
K^\times$ on $\widehat{R} \times R \simeq (\mathrm{Fin}\,d \to \mathrm{Bool})^2$. -/
def rgpCharPair (K : Type*) [CommRing K] {d : ℕ} (χ g : Fin d → Bool) : K :=
  ∏ i : Fin d, kirSignVal (χ i && g i)
@[scoped simp] theorem rgpCharPair_zero_right (K : Type*) [CommRing K] {d : ℕ} (χ : Fin d → Bool) :
    rgpCharPair K χ (kirVecZero d) = 1 := by simp [rgpCharPair]
theorem rgpCharPair_symm (K : Type*) [CommRing K] {d : ℕ} (χ g : Fin d → Bool) :
    rgpCharPair K χ g = rgpCharPair K g χ := Finset.prod_congr rfl fun _ _ => by rw [Bool.and_comm]
theorem rgpCharPair_isUnit (K : Type*) [CommRing K] {d : ℕ} (χ g : Fin d → Bool) :
    rgpCharPair K χ g * rgpCharPair K χ g = 1 ∧ IsUnit (rgpCharPair K χ g) := by
  have hsq : rgpCharPair K χ g * rgpCharPair K χ g = 1 := by
    unfold rgpCharPair
    rw [← Finset.prod_mul_distrib]
    simp
  exact ⟨hsq, ⟨⟨rgpCharPair K χ g, rgpCharPair K χ g, hsq, hsq⟩, rfl⟩⟩
theorem rgpCharPair_add_right (K : Type*) [CommRing K] {d : ℕ} (χ g₁ g₂ : Fin d → Bool) :
    rgpCharPair K χ (kirVecAdd g₁ g₂) = rgpCharPair K χ g₁ * rgpCharPair K χ g₂ := by
  unfold rgpCharPair
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hand : (χ i && kirVecAdd g₁ g₂ i) = bne (χ i && g₁ i) (χ i && g₂ i) :=
    (by decide : ∀ a b c : Bool, (a && bne b c) = bne (a && b) (a && c)) (χ i) (g₁ i) (g₂ i)
  rw [hand, kirSignVal_bne]
private theorem rgpCharPair_add_left (K : Type*) [CommRing K] {d : ℕ} (χ₁ χ₂ g : Fin d → Bool) :
    rgpCharPair K (kirVecAdd χ₁ χ₂) g = rgpCharPair K χ₁ g * rgpCharPair K χ₂ g := by
  rw [rgpCharPair_symm, rgpCharPair_add_right, rgpCharPair_symm K g χ₁, rgpCharPair_symm K g χ₂]
theorem sum_rgpCharPair (K : Type*) [CommRing K] {d : ℕ} (χ : Fin d → Bool) :
    (∑ g : Fin d → Bool, rgpCharPair K χ g) = if χ = kirVecZero d then (2 : K) ^ d else 0 := by
  have hprod : (∏ i : Fin d, ∑ b : Bool, kirSignVal (R := K) (χ i && b)) =
      ∑ g : Fin d → Bool, rgpCharPair K χ g := by
    simpa [rgpCharPair] using
      (Fintype.prod_sum (fun (i : Fin d) (b : Bool) => kirSignVal (R := K) (χ i && b)))
  rw [← hprod]
  split_ifs with h0
  · subst h0
    rw [Finset.prod_congr rfl fun i _ =>
      (by simp [kirSignVal] : (∑ b : Bool, kirSignVal (R := K) (kirVecZero d i && b)) = 2)]
    simp
  · have hex : ∃ i : Fin d, χ i = true := by
      by_contra hall
      simp only [not_exists, Bool.not_eq_true] at hall
      exact h0 (funext fun i => by simpa using hall i)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
/-- Central orthogonal projection $E_\chi = 2^{-d} \sum_{g \in R} \chi(g) \mathcal{A}(g)$
associated to $\chi \in \widehat{R}$ over a characteristic-zero field $K$. -/
noncomputable def knappIdemp (K : Type*) [Field K] [CharZero K] {d : ℕ} (χ : Fin d → Bool) :
    ((Fin d → Bool) → K) →ₗ[K] ((Fin d → Bool) → K) :=
  (((Units.mk0 ((2 : K) ^ d) (pow_ne_zero d two_ne_zero))⁻¹ : Kˣ) : K) •
    ∑ g : Fin d → Bool, rgpCharPair K χ g • knappRegOp K g
private theorem knappIdemp_def (K : Type*) [Field K] [CharZero K] {d : ℕ} (χ : Fin d → Bool) :
    knappIdemp K χ = ((2 : K) ^ d)⁻¹ • ∑ g : Fin d → Bool, rgpCharPair K χ g • knappRegOp K g := by
  simp [knappIdemp]
/-- Unnormalized intertwining sum $S_d = \sum_{g \in R} \mathcal{A}(g)$ over a commutative ring. -/
def knappSumOp (R : Type*) [CommRing R] (d : ℕ) :
    ((Fin d → Bool) → R) →ₗ[R] ((Fin d → Bool) → R) := ∑ g : Fin d → Bool, knappRegOp R g
private theorem lmap_comp_sum {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (A : M →ₗ[R] M) (B : ι → M →ₗ[R] M) :
    A.comp (∑ i ∈ s, B i) = ∑ i ∈ s, A.comp (B i) :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply]
private theorem lmap_sum_comp {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (A : ι → M →ₗ[R] M) (B : M →ₗ[R] M) :
    (∑ i ∈ s, A i).comp B = ∑ i ∈ s, (A i).comp B :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply]
private def vecAddEquiv {d : ℕ} (r : Fin d → Bool) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun g := kirVecAdd r g
  invFun g := kirVecAdd r g
  left_inv g := by simp [← kirVecAdd_assoc]
  right_inv g := by simp [← kirVecAdd_assoc]
theorem knappIdemp_intertwine (K : Type*) [Field K] [CharZero K] {d : ℕ} (χ r : Fin d → Bool) :
    (knappRegOp K r).comp (knappIdemp K χ) = rgpCharPair K χ r • knappIdemp K χ := by
  have hsum : (knappRegOp K r).comp (∑ g : Fin d → Bool, rgpCharPair K χ g • knappRegOp K g) =
      rgpCharPair K χ r • ∑ g : Fin d → Bool, rgpCharPair K χ g • knappRegOp K g := by
    rw [lmap_comp_sum Finset.univ, Finset.smul_sum]
    refine (Equiv.sum_comp (vecAddEquiv r)
      (fun h => (knappRegOp K r).comp (rgpCharPair K χ h • knappRegOp K h))).symm.trans ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    have hcancel : kirVecAdd r (kirVecAdd r g) = g := by
      rw [← kirVecAdd_assoc, kirVecAdd_self, kirVecZero_add]
    simp only [vecAddEquiv, Equiv.coe_fn_mk, LinearMap.comp_smul, ← knappRegOp_add, hcancel,
      rgpCharPair_add_right, mul_smul]
  rw [knappIdemp_def]
  rw [LinearMap.comp_smul, hsum, smul_comm]
theorem knappIdemp_sum_eq_id (K : Type*) [Field K] [CharZero K] (d : ℕ) :
    (∑ χ : Fin d → Bool, knappIdemp K χ) = LinearMap.id := by
  simp only [knappIdemp_def]
  rw [← Finset.smul_sum]
  have hswap : (∑ χ : Fin d → Bool, ∑ g : Fin d → Bool, rgpCharPair K χ g • knappRegOp K g) =
      ∑ g : Fin d → Bool, (∑ χ : Fin d → Bool, rgpCharPair K g χ) • knappRegOp K g := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun χ _ => by rw [rgpCharPair_symm]
  rw [hswap]
  simp only [sum_rgpCharPair, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    knappRegOp_zero, smul_smul]
  rw [inv_mul_cancel₀ (pow_ne_zero d two_ne_zero), one_smul]
private theorem knappIdemp_comp_formula (K : Type*) [Field K] [CharZero K] {d : ℕ}
    (χ₁ χ₂ : Fin d → Bool) :
    (knappIdemp K χ₁).comp (knappIdemp K χ₂) = if χ₁ = χ₂ then knappIdemp K χ₂ else 0 := by
  have hcomp : (knappIdemp K χ₁).comp (knappIdemp K χ₂) =
      (((2 : K) ^ d)⁻¹ * ∑ g : Fin d → Bool, rgpCharPair K (kirVecAdd χ₁ χ₂) g) •
        knappIdemp K χ₂ := by
    conv_lhs =>
      arg 1
      rw [knappIdemp_def]
    rw [LinearMap.smul_comp, lmap_sum_comp Finset.univ]
    have hterm (g : Fin d → Bool) :
        (rgpCharPair K χ₁ g • knappRegOp K g).comp (knappIdemp K χ₂) =
          rgpCharPair K (kirVecAdd χ₁ χ₂) g • knappIdemp K χ₂ := by
      rw [LinearMap.smul_comp, knappIdemp_intertwine, smul_smul, ← rgpCharPair_add_left]
    simp only [hterm, ← Finset.sum_smul, smul_smul]
  rw [hcomp, sum_rgpCharPair]
  simp only [kirVecAdd_eq_zero_iff]
  split_ifs with heq
  · rw [inv_mul_cancel₀ (pow_ne_zero d two_ne_zero), one_smul]
  · simp
theorem knappIdemp_comp_self (K : Type*) [Field K] [CharZero K] {d : ℕ} (χ : Fin d → Bool) :
    (knappIdemp K χ).comp (knappIdemp K χ) = knappIdemp K χ := by simp [knappIdemp_comp_formula]
theorem knappIdemp_ortho (K : Type*) [Field K] [CharZero K] {d : ℕ} {χ₁ χ₂ : Fin d → Bool}
    (hne : χ₁ ≠ χ₂) : (knappIdemp K χ₁).comp (knappIdemp K χ₂) = 0 := by
  simp [knappIdemp_comp_formula, hne]
theorem knappIdemp_trace_eq_one (K : Type*) [Field K] [CharZero K] {d : ℕ} (χ : Fin d → Bool) :
    LinearMap.trace K ((Fin d → Bool) → K) (knappIdemp K χ) = 1 := by
  rw [knappIdemp_def]
  rw [map_smul, map_sum]
  simp only [map_smul, trace_knappRegOp, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, rgpCharPair_zero_right, one_mul]
  exact inv_mul_cancel₀ (pow_ne_zero d two_ne_zero)
theorem knappIdemp_ne_zero (K : Type*) [Field K] [CharZero K] {d : ℕ} (χ : Fin d → Bool) :
    knappIdemp K χ ≠ 0 := fun h0 => by
  have htr := knappIdemp_trace_eq_one K χ
  rw [h0, map_zero] at htr
  exact zero_ne_one htr
theorem knappSumOp_comp_self (R : Type*) [CommRing R] (d : ℕ) :
    (knappSumOp R d).comp (knappSumOp R d) = ((2 : R) ^ d) • knappSumOp R d := by
  unfold knappSumOp
  rw [lmap_sum_comp Finset.univ]
  have hinner (g₁ : Fin d → Bool) :
      (knappRegOp R g₁).comp (∑ g₂ : Fin d → Bool, knappRegOp R g₂) =
        ∑ g : Fin d → Bool, knappRegOp R g := by
    rw [lmap_comp_sum Finset.univ]
    exact (Finset.sum_congr rfl fun g₂ _ => (knappRegOp_add R g₁ g₂).symm).trans
      (Equiv.sum_comp (vecAddEquiv g₁) fun g => knappRegOp R g)
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul R]
  push_cast
  rfl

end KnappSteinAlgebra

section GroundAndSharpness

/-- Ground signature for $U(1, 1)$ ($p = 1, q = 1, r = 1$). -/
def upqOneOne : UpqSig := { pPred := 0, qPred := 0 }
/-- Ground signature for $U(2, 2)$ ($p = 2, q = 2, r = 2$). -/
def upqTwoTwo : UpqSig := { pPred := 1, qPred := 1 }
/-- Ground signature for $U(3, 2)$ ($p = 3, q = 2, r = 2$, $BC_2$ case). -/
def upqThreeTwo : UpqSig := { pPred := 2, qPred := 1 }
/-- Ground coordinate reflection on $U(1, 1)$. -/
def weylReflOne : WeylElem (kirSplitRank upqOneOne) := weylSignRefl ⟨0, by decide⟩
/-- Ground coordinate swap on $U(2, 2)$. -/
def weylSwapTwo : WeylElem (kirSplitRank upqTwoTwo) := weylSwap ⟨0, by decide⟩ ⟨1, by decide⟩
/-- Ground simultaneous sign flip on $U(2, 2)$. -/
def weylFlipTwo : WeylElem (kirSplitRank upqTwoTwo) := weylOfSigns (fun _ => true)
/-- Ground odd-parity $M$-parameter on $U(1, 1)$ ($m = (1)$, $d = 1$, $|R| = 2$). -/
def rgpOneOdd : RgpParam upqOneOne := { mWeight := fun _ => 1, anisoShift := 2 }
/-- Ground even-parity $M$-parameter on $U(1, 1)$ ($m = (2)$, $d = 0$, $|R| = 1$). -/
def rgpOneEven : RgpParam upqOneOne := { mWeight := fun _ => 2, anisoShift := 3 }
/-- Ground regular odd-parity $M$-parameter on $U(2, 2)$ ($m = (1, 3)$, $d = 2$, $|R| = 4$). -/
def rgpTwoFull : RgpParam upqTwoTwo :=
  { mWeight := fun i => if i.val = 0 then 1 else 3, anisoShift := 2 }
/-- Ground paired equal-weight $M$-parameter on $U(2, 2)$ ($m = (1, 1)$, $d = 1$, $|R| = 2$). -/
def rgpTwoPair : RgpParam upqTwoTwo := { mWeight := fun _ => 1, anisoShift := 4 }
/-- Ground mixed-parity $BC_2$ $M$-parameter on $U(3, 2)$ ($m = (0, 1)$, shift $3$, $d = 1$). -/
def rgpThreeMix : RgpParam upqThreeTwo :=
  { mWeight := fun i => if i.val = 0 then 0 else 1, anisoShift := 3 }
/-- Ground tempered induction point $(\sigma, 0)$ over $\mathbb{Q}$ for $U(1, 1)$ ($|R| = 2$). -/
def indOneZero : InducePoint upqOneOne ℚ := { discParam := rgpOneOdd, contParam := fun _ => 0 }
/-- Ground regular continuous induction point $(\sigma, (1))$ over $\mathbb{Q}$ for $U(1, 1)$. -/
def indOneReg : InducePoint upqOneOne ℚ := { discParam := rgpOneOdd, contParam := fun _ => 1 }
/-- Ground zero-Plancherel induction point over $\mathbb{Q}$ for $U(1, 1)$ ($|R| = 1$). -/
def indOneEven : InducePoint upqOneOne ℚ := { discParam := rgpOneEven, contParam := fun _ => 0 }
/-- Ground tempered induction point $(\sigma, 0)$ over $\mathbb{Q}$ for $U(2, 2)$ ($|R| = 4$). -/
def indTwoZero : InducePoint upqTwoTwo ℚ := { discParam := rgpTwoFull, contParam := fun _ => 0 }
/-- Ground regular continuous induction point over $\mathbb{Q}$ for $U(2, 2)$. -/
def indTwoReg : InducePoint upqTwoTwo ℚ :=
  { discParam := rgpTwoFull, contParam := fun i => if i.val = 0 then 1 else 2 }
/-- Ground paired equal-weight induction point over $\mathbb{Q}$ for $U(2, 2)$ ($|R| = 2$). -/
def indTwoPair : InducePoint upqTwoTwo ℚ := { discParam := rgpTwoPair, contParam := fun _ => 0 }
/-- Ground tempered induction point over $\mathbb{Q}$ for $U(3, 2)$ ($BC_2$, $|R| = 2$). -/
def indThreeZero : InducePoint upqThreeTwo ℚ :=
  { discParam := rgpThreeMix, contParam := fun _ => 0 }
theorem ground_upqSig_eval : upqOneOne.pPred = 0 ∧ upqOneOne.qPred = 0 ∧
    upqTwoTwo.pPred = 1 ∧ upqTwoTwo.qPred = 1 := by decide
theorem ground_upqThreeTwo_eval : upqThreeTwo.pPred = 2 ∧ upqThreeTwo.qPred = 1 ∧
    kirPosDim upqThreeTwo = 3 ∧ kirNegDim upqThreeTwo = 2 := by decide
theorem ground_anisoGap_eval : kirAnisoGap upqOneOne = 0 ∧ kirAnisoGap upqThreeTwo = 1 ∧
    kirSplitRank upqThreeTwo = 2 ∧ kirTotalDim upqTwoTwo = 4 := by decide
theorem ground_isEqualSig_oneOne : IsEqualSig upqOneOne := by
  unfold IsEqualSig
  decide
theorem ground_isAnisoSig_threeTwo : IsAnisoSig upqThreeTwo := by decide
theorem ground_isUpqRoot_one : IsUpqRoot upqOneOne (kirLongRoot false ⟨0, by decide⟩) :=
  Or.inl ⟨false, ⟨0, by decide⟩, rfl⟩
theorem ground_weylOps_eval : weylOne 2 = 1 ∧ weylMul weylSwapTwo weylSwapTwo = 1 ∧
    weylInv weylReflOne = weylReflOne ∧ (weylPairEquiv 1 weylReflOne).1 ⟨0, by decide⟩ = true :=
  ⟨rfl, by decide, by decide, rfl⟩
theorem ground_weylFlipTwo_eval : WeylElem.signFlip weylFlipTwo ⟨0, by decide⟩ = true ∧
    weylFlipTwo.perm ⟨1, by decide⟩ = ⟨1, by decide⟩ ∧
    weylSwapTwo.perm ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
    weylReflOne.signFlip ⟨0, by decide⟩ = true := by decide
theorem ground_rgpParams_fields :
    RgpParam.mWeight rgpOneOdd ⟨0, by decide⟩ = 1 ∧ rgpOneOdd.anisoShift = 2 ∧
    rgpOneEven.mWeight ⟨0, by decide⟩ = 2 ∧ rgpOneEven.anisoShift = 3 := by decide
theorem ground_rgpHigher_fields : RgpParam.mWeight rgpTwoFull ⟨1, by decide⟩ = 3 ∧
    rgpTwoFull.anisoShift = 2 ∧ RgpParam.anisoShift rgpTwoPair = 4 ∧
    rgpThreeMix.anisoShift = 3 := by decide
theorem ground_isDiscParam_threeMix : IsDiscParam rgpThreeMix := ⟨by decide, fun _ => by decide⟩
theorem ground_isZeroWeyl_reflOne : IsZeroWeyl rgpOneEven weylReflOne := ⟨rfl, by decide⟩
theorem ground_isZeroRoot_threeMix :
    IsZeroRoot upqThreeTwo ℚ rgpThreeMix (kirLongRoot false ⟨1, by decide⟩) := by
  refine ⟨isPosRoot_long_false upqThreeTwo ⟨1, by decide⟩, ?_⟩
  rw [planchVal_long_zero]
  decide
theorem ground_isZeroIdx_oneEven : IsZeroIdx rgpOneEven ⟨0, by decide⟩ := by decide
theorem ground_isActiveIdx_oneZero : IsActiveIdx indOneZero ⟨0, by decide⟩ := by
  refine ⟨rfl, by decide, fun han => by simp [IsAnisoSig, upqOneOne] at han, fun j hj => ?_⟩
  fin_cases j
  exact False.elim (lt_irrefl _ hj)
private theorem rgpCard_rat {s : UpqSig} (pt : InducePoint s ℚ) {n : ℕ}
    (h : 2 ^ rgpRank pt = n) : (rgpFinset pt).card = n := (card_rgpFinset_eq_pow pt).trans h
private theorem reflCard_rat {s : UpqSig} (pt : InducePoint s ℚ) {n : ℕ}
    (h : 2 ^ (zeroReflFinset pt).card = n) : (stabReflFinset pt).card = n :=
  (card_stabReflFinset_eq_pow pt).trans h
theorem ground_oneOne_rgp_eval : indOneZero.discParam.anisoShift = 2 ∧
    indOneZero.contParam ⟨0, by decide⟩ = 0 ∧ rgpRank indOneZero = 1 ∧
    (rgpFinset indOneZero).card = 2 := ⟨rfl, rfl, by decide, rgpCard_rat _ (by decide)⟩
theorem ground_twoTwo_rgp_eval : indTwoZero.discParam.mWeight ⟨0, by decide⟩ = 1 ∧
    indTwoZero.contParam ⟨1, by decide⟩ = 0 ∧ rgpRank indTwoZero = 2 ∧
    (rgpFinset indTwoZero).card = 4 := ⟨rfl, rfl, by decide, rgpCard_rat _ (by decide)⟩
theorem ground_twoPair_rgp_eval : indTwoPair.discParam.mWeight ⟨0, by decide⟩ = 1 ∧
    indTwoPair.contParam ⟨0, by decide⟩ = 0 ∧ (stabFinset indTwoPair).card = 8 ∧
    (rgpFinset indTwoPair).card = 2 := by
  refine ⟨rfl, rfl, ?_, rgpCard_rat _ (by decide)⟩
  have huniv : stabFinset indTwoPair = Finset.univ := by
    ext w
    simp only [stabFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨rfl, funext fun _ => by simp [indTwoPair, weylActVec]⟩
  rw [huniv, Finset.card_univ, card_weylElem]
  decide
theorem ground_threeTwo_rgp_eval : indThreeZero.discParam.mWeight ⟨1, by decide⟩ = 1 ∧
    indThreeZero.contParam ⟨0, by decide⟩ = 0 ∧ (stabReflFinset indThreeZero).card = 2 ∧
    (rgpFinset indThreeZero).card = 2 :=
  ⟨rfl, rfl, reflCard_rat _ (by decide), rgpCard_rat _ (by decide)⟩
theorem ground_threeTwo_stab_eval : (activeFinset indThreeZero).card = 1 ∧
    (stabFinset indThreeZero).card = 4 ∧ (zeroReflFinset indThreeZero).card = 1 ∧
    (knappIdemp ℚ (kirVecZero 2)) (fun _ => 1) (kirVecZero 2) = 1 := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rw [card_stabFinset_mul ground_isDiscParam_threeMix,
      ground_threeTwo_rgp_eval.2.2.1, ground_threeTwo_rgp_eval.2.2.2]
  · simp only [knappIdemp_def, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_apply,
      Pi.smul_apply, knappRegOp_apply, smul_eq_mul, mul_one, sum_rgpCharPair, ↓reduceIte]
    norm_num
theorem sharp_zeroPlanch_noSplit {s : UpqSig} {K : Type*} [CommRing K] [CharZero K] [DecidableEq K]
    (pt : InducePoint s K) {i : Fin (kirSplitRank s)}
    (hzero : planchVal (K := K) pt.discParam 0 (kirLongRoot false i) = 0) :
    IsZeroWeyl pt.discParam (weylSignRefl i) ∧
      ¬ IsPosRoot s (weylActInt (weylSignRefl i) (kirLongRoot false i)) ∧
      ¬ IsInRgp pt (weylSignRefl i) ∧ knappWeylOp pt (weylSignRefl i) = LinearMap.id := by
  have hidx : IsZeroIdx pt.discParam i :=
    (isZeroIdx_iff_planchVal_zero K pt.discParam i).mpr hzero
  have hzw : IsZeroWeyl pt.discParam (weylSignRefl i) := ⟨rfl, fun k hk => by
    simp only [weylSignRefl, weylOfSigns, decide_eq_true_eq] at hk
    exact hk ▸ hidx⟩
  have hnot_pos : ¬ IsPosRoot s (weylActInt (weylSignRefl i) (kirLongRoot false i)) := by
    rw [(weylSignRefl_props i).2]
    exact fun hp => not_isLexPos_long_true i hp.2
  exact ⟨hzw, hnot_pos, fun hrgp => hnot_pos (hrgp.2 _ ⟨isPosRoot_long_false s i, hzero⟩),
    knappWeylOp_eq_id_of_zeroWeyl pt hzw⟩
theorem sharp_oneEven_rgpTrivial : indOneEven.discParam.anisoShift = 3 ∧
    indOneEven.contParam ⟨0, by decide⟩ = 0 ∧ (stabReflFinset indOneEven).card = 2 ∧
    (rgpFinset indOneEven).card = 1 :=
  ⟨rfl, rfl, reflCard_rat _ (by decide), rgpCard_rat _ (by decide)⟩
theorem sharp_regCont_collapses_rgp {s : UpqSig} {K : Type*} [CommRing K] [NoZeroDivisors K]
    [CharZero K] [DecidableEq K] (pt : InducePoint s K)
    (hreg : ∀ i : Fin (kirSplitRank s), pt.contParam i ≠ 0) :
    rgpRank pt = 0 ∧ (rgpFinset pt).card = 1 ∧
      ∀ w : WeylElem (kirSplitRank s), IsInRgp pt w ↔ w = 1 := by
  have hempty : activeFinset pt = ∅ := by
    ext i
    simp only [activeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    exact fun ha => hreg i ha.1
  have hrank : rgpRank pt = 0 := by simp [rgpRank, hempty]
  refine ⟨hrank, by simp [card_rgpFinset_eq_pow, hrank], fun w => ⟨fun hw => ?_, ?_⟩⟩
  · rcases (isInRgp_iff_active pt w).mp hw with ⟨hp, hact⟩
    refine weylElem_ext (funext fun i => ?_) hp
    cases hb : w.signFlip i with
    | false => rfl
    | true => exact False.elim (hreg i (hact i hb).1)
  · rintro rfl
    exact isInRgp_one pt
theorem sharp_oneReg_twoReg_collapse : indOneReg.contParam ⟨0, by decide⟩ = 1 ∧
    (rgpFinset indOneReg).card = 1 ∧ indTwoReg.contParam ⟨1, by decide⟩ = 2 ∧
    (rgpFinset indTwoReg).card = 1 :=
  ⟨rfl, rgpCard_rat _ (by decide), rfl, rgpCard_rat _ (by decide)⟩
theorem sharp_charTwo_idemp_fails {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsUnit (2 : ZMod 2) ∧ ((2 : ZMod 2) ^ d) = 0 ∧ knappSumOp (ZMod 2) d ≠ 0 ∧
      (knappSumOp (ZMod 2) d).comp (knappSumOp (ZMod 2) d) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hpow : ((2 : ZMod 2) ^ d) = 0 := h2 ▸ zero_pow (Nat.one_le_iff_ne_zero.mp hd)
  refine ⟨h2 ▸ not_isUnit_zero, hpow, fun hzero => ?_, ?_⟩
  · have heval :=
      congr_fun (LinearMap.congr_fun hzero (Pi.single (kirVecZero d) 1)) (kirVecZero d)
    simp only [knappSumOp, LinearMap.sum_apply, Finset.sum_apply, knappRegOp_apply, kirVecAdd_zero,
      Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, LinearMap.zero_apply,
      Pi.zero_apply] at heval
    exact one_ne_zero heval
  · rw [knappSumOp_comp_self, hpow, zero_smul]

end GroundAndSharpness

end RepresentationTheory.RealReductive.KnappIntertwineRgp
