module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic

/-!
# Local Endoscopic Harish-Chandra Character Identity on $\mathrm{GSp}_4$

Formalization of the local endoscopic character relation for tempered Yoshida $L$-packets on
$\mathrm{GSp}_4$ attached to $H = \mathrm{GSO}(2, 2)$, following:

1. P.-S. Chan and W. T. Gan (2015), *The local Langlands conjecture for $\mathrm{GSp}(4)$ III:
   Stability and twisted endoscopy*, J. Number Theory **146**, 69–133, Theorem 1.1.
2. T. Gee and O. Taibi (2019), *Arthur's multiplicity formula for $\mathrm{GSp}_4$ and restriction
   to $\mathrm{Sp}_4$*, J. Eur. Math. Soc. (JEMS) **21**, 1795–1845, Theorem 1.1 and Section 7.
-/

@[expose] public section

open scoped Matrix

namespace NumberTheory.Automorphic.EndoTraceRelat4

/-! ### 1. Symplectic Similitude Group $\mathrm{GSp}_4$ and Split Endoscopic Embedding -/

section SymplecticGroupAndLevi

/-- Alternating form $J_4 = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$ on `Fin 4`. -/
def symplecticForm4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]

/-- Skew-symmetry $J_4^{\mathsf{T}} = -J_4$, $J_4^2 = -I_4$, and $\det(J_4) = 1$. -/
theorem symplecticForm4_props (R : Type*) [CommRing R] :
    (symplecticForm4 R)ᵀ = -symplecticForm4 R ∧
      symplecticForm4 R * symplecticForm4 R = -(1 : Matrix (Fin 4) (Fin 4) R) ∧
      (symplecticForm4 R).det = 1 := by
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rcases hfin4 i with rfl | rfl | rfl | rfl
    all_goals rcases hfin4 j with rfl | rfl | rfl | rfl
    all_goals simp [symplecticForm4]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    rcases hfin4 i with rfl | rfl | rfl | rfl
    all_goals rcases hfin4 j with rfl | rfl | rfl | rfl
    all_goals simp [symplecticForm4]
  · have h2s : (2 : Fin 3).succ = 3 := by decide
    have hsucc : ∀ (i : Fin 4) (j : Fin 3), i.succAbove j =
        if j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩ := by decide
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [symplecticForm4, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2s, hsucc, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

/-- Symplectic similitude predicate $g^{\mathsf{T}} J_4 g = c \cdot J_4$. -/
def IsSymplecticSimilitude {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) (c : R) : Prop :=
  gᵀ * symplecticForm4 R * g = c • symplecticForm4 R

/-- Similitude multipliers of $I_4$, $J_4$, and scalar matrices $z \cdot I_4$. -/
theorem isSymplecticSimilitude_basic (R : Type*) [CommRing R] (z : R) :
    IsSymplecticSimilitude (1 : Matrix (Fin 4) (Fin 4) R) 1 ∧
      IsSymplecticSimilitude (symplecticForm4 R) 1 ∧
      IsSymplecticSimilitude (z • (1 : Matrix (Fin 4) (Fin 4) R)) (z ^ 2) := by
  rcases symplecticForm4_props R with ⟨htr, hsq, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [IsSymplecticSimilitude, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, one_smul]
  · rw [IsSymplecticSimilitude, htr, Matrix.neg_mul, hsq, neg_neg, Matrix.one_mul, one_smul]
  · rw [IsSymplecticSimilitude, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, sq]

/-- Multiplicative closure, transpose closure for unit multipliers, and multiplier uniqueness. -/
theorem isSymplecticSimilitude_mul_transpose_unique {R : Type*} [CommRing R]
    {g₁ g₂ g : Matrix (Fin 4) (Fin 4) R} {c₁ c₂ d₁ d₂ : R}
    (h₁ : IsSymplecticSimilitude g₁ c₁) (h₂ : IsSymplecticSimilitude g₂ c₂) (hc₁ : IsUnit c₁)
    (hd₁ : IsSymplecticSimilitude g d₁) (hd₂ : IsSymplecticSimilitude g d₂) :
    IsSymplecticSimilitude (g₁ * g₂) (c₁ * c₂) ∧
      IsSymplecticSimilitude g₁ᵀ c₁ ∧ d₁ = d₂ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IsSymplecticSimilitude] at h₁ h₂ ⊢
    calc (g₁ * g₂)ᵀ * symplecticForm4 R * (g₁ * g₂)
        = g₂ᵀ * (g₁ᵀ * symplecticForm4 R * g₁) * g₂ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = c₁ • (g₂ᵀ * symplecticForm4 R * g₂) := by rw [h₁, Matrix.mul_smul, Matrix.smul_mul]
      _ = (c₁ * c₂) • symplecticForm4 R := by rw [h₂, smul_smul]
  · obtain ⟨u, rfl⟩ := hc₁
    rcases symplecticForm4_props R with ⟨_, hsq, _⟩
    rw [IsSymplecticSimilitude] at h₁
    let gInv : Matrix (Fin 4) (Fin 4) R := -(u.inv • (symplecticForm4 R * g₁ᵀ * symplecticForm4 R))
    have hleft : gInv * g₁ = 1 := by
      calc gInv * g₁ = -(u.inv • (symplecticForm4 R * (g₁ᵀ * symplecticForm4 R * g₁))) := by
              simp only [gInv, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = -((u.inv * u.val) • (symplecticForm4 R * symplecticForm4 R)) := by
              rw [h₁, Matrix.mul_smul, smul_smul]
        _ = 1 := by rw [u.inv_val, one_smul, hsq, neg_neg]
    have hright : g₁ * gInv = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).mp hleft
    have hJ : u.inv • (g₁ * symplecticForm4 R * g₁ᵀ) = symplecticForm4 R := by
      calc u.inv • (g₁ * symplecticForm4 R * g₁ᵀ)
          = -(u.inv • (g₁ * symplecticForm4 R * g₁ᵀ *
              (symplecticForm4 R * symplecticForm4 R))) := by
              rw [hsq, Matrix.mul_neg, Matrix.mul_one, smul_neg, neg_neg]
        _ = g₁ * gInv * symplecticForm4 R := by
              simp only [gInv, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_assoc]
        _ = symplecticForm4 R := by rw [hright, Matrix.one_mul]
    rw [IsSymplecticSimilitude, Matrix.transpose_transpose]
    calc g₁ * symplecticForm4 R * g₁ᵀ
        = (u.val * u.inv) • (g₁ * symplecticForm4 R * g₁ᵀ) := by rw [u.val_inv, one_smul]
      _ = u.val • symplecticForm4 R := by rw [mul_smul, hJ]
  · rw [IsSymplecticSimilitude] at hd₁ hd₂
    have heq : (d₁ • symplecticForm4 R) 0 2 = (d₂ • symplecticForm4 R) 0 2 := by rw [← hd₁, ← hd₂]
    simpa [symplecticForm4] using heq

/-- Diagonal symplectic torus coordinates $\mathrm{diag}(a, b, d_1, d_2)$ with similitude $c$. -/
structure SymplecticTorusPoint (R : Type*) where
  /-- First plane eigenvalue $a$. -/
  a : R
  /-- Second plane eigenvalue $b$. -/
  b : R
  /-- Dual first plane eigenvalue $d_1$. -/
  d₁ : R
  /-- Dual second plane eigenvalue $d_2$. -/
  d₂ : R
  /-- Similitude scalar $c$. -/
  c : R

/-- Extensionality for `SymplecticTorusPoint`. -/
@[scoped ext] theorem symplecticTorusPoint_ext {R : Type*} {x y : SymplecticTorusPoint R}
    (ha : x.a = y.a) (hb : x.b = y.b) (hd₁ : x.d₁ = y.d₁) (hd₂ : x.d₂ = y.d₂)
    (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  congr

/-- Identity torus point $(1, 1, 1, 1; 1)$. -/
scoped instance instInhabitedSymplecticTorusPoint {R : Type*} [CommRing R] :
    Inhabited (SymplecticTorusPoint R) := ⟨{ a := 1, b := 1, d₁ := 1, d₂ := 1, c := 1 }⟩

/-- Decidable equality on `SymplecticTorusPoint`. -/
scoped instance instDecidableEqSymplecticTorusPoint {R : Type*} [DecidableEq R] :
    DecidableEq (SymplecticTorusPoint R) := fun x y ↦
  let tup (p : SymplecticTorusPoint R) := (p.a, p.b, p.d₁, p.d₂, p.c)
  if h : tup x = tup y then
    isTrue (by
      cases x
      cases y
      injection h with h1 h2
      injection h2 with h2 h3
      injection h3 with h3 h4
      injection h4 with h4 h5
      subst h1 h2 h3 h4 h5
      rfl)
  else isFalse (fun heq ↦ h (congrArg tup heq))

/-- Defining equations $a d_1 = c$ and $b d_2 = c$ of the diagonal torus of $\mathrm{GSp}_4$. -/
def IsOnSymplecticTorus {R : Type*} [CommRing R] (t : SymplecticTorusPoint R) : Prop :=
  t.a * t.d₁ = t.c ∧ t.b * t.d₂ = t.c

/-- Constructor for $\mathrm{diag}(a, b, c a^{-1}, c b^{-1})$ from $(a, b, c) \in (R^\times)^3$. -/
def mkUnitTorusPoint {R : Type*} [CommRing R] (a b c : Rˣ) : SymplecticTorusPoint R :=
  { a := a.val, b := b.val, d₁ := c.val * a.inv, d₂ := c.val * b.inv, c := c.val }

/-- Every `mkUnitTorusPoint a b c` satisfies `IsOnSymplecticTorus`. -/
theorem isOnSymplecticTorus_mkUnitTorusPoint {R : Type*} [CommRing R] (a b c : Rˣ) :
    IsOnSymplecticTorus (mkUnitTorusPoint a b c) := by
  refine ⟨?_, ?_⟩
  · calc a.val * (c.val * a.inv) = c.val * (a.val * a.inv) := by ring
      _ = c.val := by rw [a.val_inv, mul_one]
  · calc b.val * (c.val * b.inv) = c.val * (b.val * b.inv) := by ring
      _ = c.val := by rw [b.val_inv, mul_one]

/-- Diagonal $4 \times 4$ matrix $\mathrm{diag}(a, b, d_1, d_2)$ attached to `t`. -/
def torusMatrix {R : Type*} [CommRing R] (t : SymplecticTorusPoint R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![t.a, t.b, t.d₁, t.d₂]

/-- `torusMatrix t` has similitude `t.c` iff `IsOnSymplecticTorus t` holds. -/
theorem isSymplecticSimilitude_torusMatrix_iff {R : Type*} [CommRing R]
    (t : SymplecticTorusPoint R) :
    IsSymplecticSimilitude (torusMatrix t) t.c ↔ IsOnSymplecticTorus t := by
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rw [IsSymplecticSimilitude, torusMatrix, Matrix.diagonal_transpose]
  constructor
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    have h13 := congrFun (congrFun h 1) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply, symplecticForm4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.smul_apply, smul_eq_mul] at h02 h13
    exact ⟨by simpa using h02, by simpa using h13⟩
  · rintro ⟨ha, hb⟩
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul]
    rcases hfin4 i with rfl | rfl | rfl | rfl
    all_goals rcases hfin4 j with rfl | rfl | rfl | rfl
    all_goals simp [symplecticForm4, ha, hb, mul_comm]

/-- Symmetry, determinant $c^2$, and trace $a + b + d_1 + d_2$ of `torusMatrix t` on the torus. -/
theorem torusMatrix_transpose_det_trace {R : Type*} [CommRing R]
    {t : SymplecticTorusPoint R} (ht : IsOnSymplecticTorus t) :
    (torusMatrix t)ᵀ = torusMatrix t ∧ (torusMatrix t).det = t.c ^ 2 ∧
      (torusMatrix t).trace = t.a + t.b + t.d₁ + t.d₂ := by
  rcases ht with ⟨ha, hb⟩
  refine ⟨Matrix.diagonal_transpose _, ?_, ?_⟩
  · rw [torusMatrix, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc t.a * t.b * t.d₁ * t.d₂ = (t.a * t.d₁) * (t.b * t.d₂) := by ring
      _ = t.c ^ 2 := by rw [ha, hb, sq]
  · rw [torusMatrix, Matrix.trace_diagonal, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Pair of $2 \times 2$ matrices $(h_1, h_2)$ representing an element of $M_2(R) \times M_2(R)$. -/
structure EndoscopicLeviPair (R : Type*) where
  /-- First plane matrix $h_1$. -/
  h₁ : Matrix (Fin 2) (Fin 2) R
  /-- Second plane matrix $h_2$. -/
  h₂ : Matrix (Fin 2) (Fin 2) R

/-- Extensionality for `EndoscopicLeviPair`. -/
@[scoped ext] theorem endoscopicLeviPair_ext {R : Type*} {p q : EndoscopicLeviPair R}
    (h₁ : p.h₁ = q.h₁) (h₂ : p.h₂ = q.h₂) : p = q := by
  cases p
  cases q
  congr

/-- Identity matrix pair $(I_2, I_2)$. -/
scoped instance instInhabitedEndoscopicLeviPair {R : Type*} [CommRing R] :
    Inhabited (EndoscopicLeviPair R) := ⟨{ h₁ := 1, h₂ := 1 }⟩

/-- Equal-determinant condition $\det h_1 = \det h_2$ cutting out the endoscopic subgroup. -/
def IsEqualDetPair {R : Type*} [CommRing R] (p : EndoscopicLeviPair R) : Prop :=
  p.h₁.det = p.h₂.det

/-- Interleaved $4 \times 4$ embedding $\iota(h_1, h_2)$ on $(e_0, e_2) \oplus (e_1, e_3)$. -/
def embedEndoPair {R : Type*} [CommRing R]
    (p : EndoscopicLeviPair R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![p.h₁ 0 0, 0, p.h₁ 0 1, 0], ![0, p.h₂ 0 0, 0, p.h₂ 0 1],
    ![p.h₁ 1 0, 0, p.h₁ 1 1, 0], ![0, p.h₂ 1 0, 0, p.h₂ 1 1]]

/-- Exact similitude criterion: `embedEndoPair p` has similitude $c$ iff $\det h_1 = c$ and
$\det h_2 = c$. -/
theorem isSymplecticSimilitude_embedEndoPair_iff {R : Type*} [CommRing R]
    (p : EndoscopicLeviPair R) (c : R) :
    IsSymplecticSimilitude (embedEndoPair p) c ↔ p.h₁.det = c ∧ p.h₂.det = c := by
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hcong : (embedEndoPair p)ᵀ * symplecticForm4 R * embedEndoPair p =
      Matrix.of ![![0, 0, p.h₁.det, 0], ![0, 0, 0, p.h₂.det],
        ![-p.h₁.det, 0, 0, 0], ![0, -p.h₂.det, 0, 0]] := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.det_fin_two]
    rcases hfin4 i with rfl | rfl | rfl | rfl
    all_goals rcases hfin4 j with rfl | rfl | rfl | rfl
    all_goals simp only [embedEndoPair, symplecticForm4, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    all_goals ring
  rw [IsSymplecticSimilitude, hcong]
  constructor
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    have h13 := congrFun (congrFun h 1) 3
    exact ⟨by simpa [symplecticForm4] using h02, by simpa [symplecticForm4] using h13⟩
  · rintro ⟨h1, h2⟩
    ext i j
    rw [h1, h2]
    rcases hfin4 i with rfl | rfl | rfl | rfl
    all_goals rcases hfin4 j with rfl | rfl | rfl | rfl
    all_goals simp [symplecticForm4]

/-- Multiplicativity of `embedEndoPair`, diagonal torus compatibility, and `IsEqualDetPair`
characterization of symplectic similitudes. -/
theorem embedEndoPair_mul_torus_and_equalDet {R : Type*} [CommRing R]
    (p q : EndoscopicLeviPair R) (t : SymplecticTorusPoint R) :
    embedEndoPair { h₁ := p.h₁ * q.h₁, h₂ := p.h₂ * q.h₂ } =
        embedEndoPair p * embedEndoPair q ∧
      embedEndoPair { h₁ := Matrix.diagonal ![t.a, t.d₁], h₂ := Matrix.diagonal ![t.b, t.d₂] } =
        torusMatrix t ∧
      ((∃ c : R, IsSymplecticSimilitude (embedEndoPair p) c) ↔ IsEqualDetPair p) := by
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    rcases hfin4 i with rfl | rfl | rfl | rfl
    all_goals rcases hfin4 j with rfl | rfl | rfl | rfl
    all_goals simp [embedEndoPair, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    rcases hfin4 i with rfl | rfl | rfl | rfl
    all_goals rcases hfin4 j with rfl | rfl | rfl | rfl
    all_goals simp [embedEndoPair, torusMatrix]
  · constructor
    · rintro ⟨c, hc⟩
      rcases (isSymplecticSimilitude_embedEndoPair_iff p c).mp hc with ⟨h1, h2⟩
      exact h1.trans h2.symm
    · intro heq
      exact ⟨p.h₁.det, (isSymplecticSimilitude_embedEndoPair_iff p p.h₁.det).mpr ⟨rfl, heq.symm⟩⟩

end SymplecticGroupAndLevi

/-! ### 2. Weyl Groups, Weyl Discriminants, and Kottwitz–Shelstad Transfer Factors -/

section WeylAndTransfer

/-- Order-$8$ dihedral Weyl group $W(\mathrm{GSp}_4) \simeq (\mathbb{Z}/2\mathbb{Z})^2 \rtimes S_2$
acting on diagonal symplectic torus parameters. -/
inductive WeylGSp4 : Type where
  /-- Identity Weyl element. -/
  | e : WeylGSp4
  /-- Short-root swap $(a, b, d_1, d_2) \mapsto (b, a, d_2, d_1)$. -/
  | sSwap : WeylGSp4
  /-- First long-root reflection $(a, b, d_1, d_2) \mapsto (d_1, b, a, d_2)$. -/
  | sInv1 : WeylGSp4
  /-- Second long-root reflection $(a, b, d_1, d_2) \mapsto (a, d_2, d_1, b)$. -/
  | sInv2 : WeylGSp4
  /-- Central involution $(a, b, d_1, d_2) \mapsto (d_1, d_2, a, b)$. -/
  | sInvBoth : WeylGSp4
  /-- Second short-root reflection $(a, b, d_1, d_2) \mapsto (d_2, d_1, b, a)$. -/
  | sCross : WeylGSp4
  /-- Quarter-turn Coxeter element $(a, b, d_1, d_2) \mapsto (b, d_1, d_2, a)$. -/
  | r90 : WeylGSp4
  /-- Inverse Coxeter element $(a, b, d_1, d_2) \mapsto (d_2, a, b, d_1)$. -/
  | r270 : WeylGSp4

/-- Inhabited instance on `WeylGSp4`. -/
scoped instance instInhabitedWeylGSp4 : Inhabited WeylGSp4 := ⟨.e⟩

/-- Decidable equality on `WeylGSp4`. -/
scoped instance instDecidableEqWeylGSp4 : DecidableEq WeylGSp4 := fun x y ↦
  let code : WeylGSp4 → Fin 8
    | .e => 0 | .sSwap => 1 | .sInv1 => 2 | .sInv2 => 3
    | .sInvBoth => 4 | .sCross => 5 | .r90 => 6 | .r270 => 7
  if h : code x = code y then
    isTrue (by
      cases x
      all_goals cases y
      all_goals first | rfl | exact absurd h (by decide))
  else isFalse (fun heq ↦ h (congrArg code heq))

/-- Finite enumeration of `WeylGSp4`. -/
scoped instance instFintypeWeylGSp4 : Fintype WeylGSp4 where
  elems := {.e, .sSwap, .sInv1, .sInv2, .sInvBoth, .sCross, .r90, .r270}
  complete x := by
    cases x
    all_goals decide

/-- Action of `WeylGSp4` on `SymplecticTorusPoint R`. -/
def actWeylGSp4 {R : Type*} (w : WeylGSp4)
    (t : SymplecticTorusPoint R) : SymplecticTorusPoint R :=
  match w with
  | .e => t
  | .sSwap => { a := t.b, b := t.a, d₁ := t.d₂, d₂ := t.d₁, c := t.c }
  | .sInv1 => { a := t.d₁, b := t.b, d₁ := t.a, d₂ := t.d₂, c := t.c }
  | .sInv2 => { a := t.a, b := t.d₂, d₁ := t.d₁, d₂ := t.b, c := t.c }
  | .sInvBoth => { a := t.d₁, b := t.d₂, d₁ := t.a, d₂ := t.b, c := t.c }
  | .sCross => { a := t.d₂, b := t.d₁, d₁ := t.b, d₂ := t.a, c := t.c }
  | .r90 => { a := t.b, b := t.d₁, d₁ := t.d₂, d₂ := t.a, c := t.c }
  | .r270 => { a := t.d₂, b := t.a, d₁ := t.b, d₂ := t.d₁, c := t.c }

/-- Dihedral group structure of order $8$ on `WeylGSp4`. -/
scoped instance instGroupWeylGSp4 : Group WeylGSp4 where
  mul w₁ w₂ :=
    let p : SymplecticTorusPoint (Fin 4) := { a := 0, b := 1, d₁ := 2, d₂ := 3, c := 0 }
    let img := actWeylGSp4 w₁ (actWeylGSp4 w₂ p)
    if img = actWeylGSp4 .e p then .e
    else if img = actWeylGSp4 .sSwap p then .sSwap
    else if img = actWeylGSp4 .sInv1 p then .sInv1
    else if img = actWeylGSp4 .sInv2 p then .sInv2
    else if img = actWeylGSp4 .sInvBoth p then .sInvBoth
    else if img = actWeylGSp4 .sCross p then .sCross
    else if img = actWeylGSp4 .r90 p then .r90
    else .r270
  one := .e
  inv
    | .e => .e | .sSwap => .sSwap | .sInv1 => .sInv1 | .sInv2 => .sInv2
    | .sInvBoth => .sInvBoth | .sCross => .sCross | .r90 => .r270 | .r270 => .r90
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- Embedding of the order-$4$ endoscopic Weyl group $W(\mathrm{GSO}(2, 2)) \simeq
\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ into $W(\mathrm{GSp}_4)$. -/
def embedWeylGSO4 (u : ZMod 2 × ZMod 2) : WeylGSp4 :=
  if u.1 = 0 then (if u.2 = 0 then .e else .sInvBoth)
  else (if u.2 = 0 then .sSwap else .sCross)

/-- Outer coset character $W(\mathrm{GSp}_4) \to \mathbb{Z}/2\mathbb{Z}$ vanishing on
$W(\mathrm{GSO}(2, 2))$. -/
def weylOuterParity : WeylGSp4 → ZMod 2
  | .e | .sSwap | .sInvBoth | .sCross => 0
  | .sInv1 | .sInv2 | .r90 | .r270 => 1

/-- Exact Weyl cardinalities ($4$ and $8$) and homomorphism law of `embedWeylGSO4`. -/
theorem card_and_embedWeylGSO4_hom :
    Fintype.card (ZMod 2 × ZMod 2) = 4 ∧ Fintype.card WeylGSp4 = 8 ∧
      ∀ u v : ZMod 2 × ZMod 2, embedWeylGSO4 (u + v) = embedWeylGSO4 u * embedWeylGSO4 v :=
  ⟨by decide, by decide, by decide⟩
/-- Homomorphism law of `weylOuterParity` and kernel exactness with `embedWeylGSO4`. -/
theorem weylOuterParity_mul_and_exact :
    (∀ w₁ w₂ : WeylGSp4, weylOuterParity (w₁ * w₂) = weylOuterParity w₁ + weylOuterParity w₂) ∧
      ∀ w : WeylGSp4, weylOuterParity w = 0 ↔ ∃ x : ZMod 2 × ZMod 2, embedWeylGSO4 x = w :=
  ⟨by decide, by decide⟩

/-- Associativity of `actWeylGSp4`, involutive endoscopic Weyl action, and preservation of
`IsOnSymplecticTorus`. -/
theorem actWeylGSp4_mul_and_torus {R : Type*} [CommRing R]
    (u : ZMod 2 × ZMod 2) (w₁ w₂ : WeylGSp4) {t : SymplecticTorusPoint R}
    (ht : IsOnSymplecticTorus t) :
    actWeylGSp4 (embedWeylGSO4 u) (actWeylGSp4 (embedWeylGSO4 u) t) = t ∧
      actWeylGSp4 (w₁ * w₂) t = actWeylGSp4 w₁ (actWeylGSp4 w₂ t) ∧
      IsOnSymplecticTorus (actWeylGSp4 w₁ t) := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rcases u with ⟨u₁, u₂⟩
    rcases h01 u₁ with rfl | rfl
    all_goals rcases h01 u₂ with rfl | rfl
    all_goals rfl
  · cases w₁
    all_goals cases w₂
    all_goals rfl
  · rcases ht with ⟨ha, hb⟩
    simp only [IsOnSymplecticTorus, actWeylGSp4]
    cases w₁
    all_goals simp [ha, hb, mul_comm]

/-- Signed permutation matrix in $\mathrm{Sp}_4(R)$ realizing `w : WeylGSp4` by conjugation. -/
def weylPermMatrix (R : Type*) [CommRing R] : WeylGSp4 → Matrix (Fin 4) (Fin 4) R
  | .e => 1
  | .sSwap => Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]
  | .sInv1 => Matrix.of ![![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]
  | .sInv2 => Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0]]
  | .sInvBoth => symplecticForm4 R
  | .sCross => Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]
  | .r90 => Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0]]
  | .r270 => Matrix.of ![![0, 0, 0, -1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]

private theorem isSymplectic_weylPerm {R : Type*} [CommRing R] (w : WeylGSp4) :
    IsSymplecticSimilitude (weylPermMatrix R w) 1 := by
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rw [IsSymplecticSimilitude, one_smul]
  unfold weylPermMatrix symplecticForm4
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  cases w
  all_goals rcases hfin4 i with rfl | rfl | rfl | rfl
  all_goals rcases hfin4 j with rfl | rfl | rfl | rfl
  all_goals simp

private theorem weylPerm_conj_torus {R : Type*} [CommRing R]
    (w : WeylGSp4) (t : SymplecticTorusPoint R) :
    weylPermMatrix R w * torusMatrix t * (weylPermMatrix R w)ᵀ =
      torusMatrix (actWeylGSp4 w t) := by
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rw [torusMatrix, torusMatrix]
  unfold weylPermMatrix actWeylGSp4 symplecticForm4
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  cases w
  all_goals rcases hfin4 i with rfl | rfl | rfl | rfl
  all_goals rcases hfin4 j with rfl | rfl | rfl | rfl
  all_goals simp

/-- Every `weylPermMatrix R w` lies in $\mathrm{Sp}_4(R)$ and conjugates `torusMatrix t` to
`torusMatrix (actWeylGSp4 w t)`. -/
theorem weylPermMatrix_symplectic_and_conj {R : Type*} [CommRing R]
    (w : WeylGSp4) (t : SymplecticTorusPoint R) :
    IsSymplecticSimilitude (weylPermMatrix R w) 1 ∧
      weylPermMatrix R w * torusMatrix t * (weylPermMatrix R w)ᵀ =
        torusMatrix (actWeylGSp4 w t) :=
  ⟨isSymplectic_weylPerm w, weylPerm_conj_torus w t⟩

/-- Multiplicative sign embedding $\mathbb{Z}/2\mathbb{Z} \to R$ ($0 \mapsto 1$, $1 \mapsto -1$). -/
def zmod2Sign (R : Type*) [CommRing R] (s : ZMod 2) : R := if s = 0 then 1 else -1

@[scoped simp] private theorem zmod2Sign_zero (R : Type*) [CommRing R] : zmod2Sign R 0 = 1 := by
  simp [zmod2Sign]

@[scoped simp] private theorem zmod2Sign_one (R : Type*) [CommRing R] : zmod2Sign R 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmod2Sign, h10]

/-- Sign homomorphism identity `zmod2Sign R (s₁ + s₂) = zmod2Sign R s₁ * zmod2Sign R s₂` and
involution `zmod2Sign R s₁ ^ 2 = 1`. -/
theorem zmod2Sign_add_and_sq (R : Type*) [CommRing R] (s₁ s₂ : ZMod 2) :
    zmod2Sign R (s₁ + s₂) = zmod2Sign R s₁ * zmod2Sign R s₂ ∧ zmod2Sign R s₁ ^ 2 = 1 := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨?_, ?_⟩
  · rcases h01 s₁ with rfl | rfl
    · rcases h01 s₂ with rfl | rfl
      all_goals simp
    · rcases h01 s₂ with rfl | rfl
      · simp
      · simp [h11]
  · rcases h01 s₁ with rfl | rfl
    all_goals simp

/-- Product of the two long-root differences $(a - d_1)(b - d_2)$. -/
def longRootProd {R : Type*} [CommRing R] (t : SymplecticTorusPoint R) : R :=
  (t.a - t.d₁) * (t.b - t.d₂)

/-- Polynomial Weyl discriminant $D_{\mathrm{GSO}}(t) = (a - b)(d_1 - d_2)(a - d_2)(d_1 - b)$. -/
def weylDiscGSO {R : Type*} [CommRing R] (t : SymplecticTorusPoint R) : R :=
  (t.a - t.b) * (t.d₁ - t.d₂) * (t.a - t.d₂) * (t.d₁ - t.b)

/-- Polynomial Weyl discriminant $D_{\mathrm{GSp}_4}(t) = D_{\mathrm{GSO}}(t)\cdot
((a - d_1)(b - d_2))^2$. -/
def weylDiscGSp4 {R : Type*} [CommRing R] (t : SymplecticTorusPoint R) : R :=
  weylDiscGSO t * longRootProd t ^ 2

/-- Univariate symplectic discriminant polynomial $P_{\mathrm{GSp}_4}(X; b, c)$ over $R$. -/
noncomputable def weylDiscPolyGSp4 {R : Type*} [CommRing R] (b c : R) : Polynomial R :=
  (Polynomial.X - Polynomial.C b) ^ 2 * (Polynomial.C b * Polynomial.X - Polynomial.C c) ^ 2 *
    (Polynomial.X ^ 2 - Polynomial.C c) ^ 2 * Polynomial.C ((b ^ 2 - c) ^ 2)

/-- Polynomial evaluation identities for `weylDiscGSO` and `weylDiscGSp4` on the torus. -/
theorem weylDisc_eq_eval_poly {R : Type*} [CommRing R]
    {t : SymplecticTorusPoint R} (ht : IsOnSymplecticTorus t) :
    (t.a * t.b) ^ 2 * weylDiscGSO t = t.c * ((t.a - t.b) ^ 2 * (t.b * t.a - t.c) ^ 2) ∧
      (t.a * t.b) ^ 4 * weylDiscGSp4 t = t.c * (weylDiscPolyGSp4 t.b t.c).eval t.a := by
  rcases ht with ⟨ha, hb⟩
  have hgso : (t.a * t.b) ^ 2 * weylDiscGSO t =
      t.c * ((t.a - t.b) ^ 2 * (t.b * t.a - t.c) ^ 2) := by
    simp only [weylDiscGSO]
    calc (t.a * t.b) ^ 2 * ((t.a - t.b) * (t.d₁ - t.d₂) * (t.a - t.d₂) * (t.d₁ - t.b))
        = (t.a - t.b) * (t.b * (t.a * t.d₁) - t.a * (t.b * t.d₂)) *
            (t.a * t.b - t.b * t.d₂) * (t.a * t.d₁ - t.a * t.b) := by ring
      _ = t.c * ((t.a - t.b) ^ 2 * (t.b * t.a - t.c) ^ 2) := by
            rw [ha, hb]
            ring
  have hlong : (t.a * t.b) ^ 2 * longRootProd t ^ 2 =
      (t.a ^ 2 - t.c) ^ 2 * (t.b ^ 2 - t.c) ^ 2 := by
    simp only [longRootProd]
    calc (t.a * t.b) ^ 2 * ((t.a - t.d₁) * (t.b - t.d₂)) ^ 2
        = (t.a ^ 2 - t.a * t.d₁) ^ 2 * (t.b ^ 2 - t.b * t.d₂) ^ 2 := by ring
      _ = (t.a ^ 2 - t.c) ^ 2 * (t.b ^ 2 - t.c) ^ 2 := by rw [ha, hb]
  refine ⟨hgso, ?_⟩
  calc (t.a * t.b) ^ 4 * weylDiscGSp4 t
      = ((t.a * t.b) ^ 2 * weylDiscGSO t) * ((t.a * t.b) ^ 2 * longRootProd t ^ 2) := by
          rw [weylDiscGSp4]
          ring
    _ = t.c * (weylDiscPolyGSp4 t.b t.c).eval t.a := by
          rw [hgso, hlong]
          simp only [weylDiscPolyGSp4, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          ring

/-- Outer-parity transformation of `longRootProd` and $W(\mathrm{GSp}_4)$-invariance of
`weylDiscGSO` and `weylDiscGSp4`. -/
theorem weylDisc_and_longRootProd_actWeylGSp4 {R : Type*} [CommRing R]
    (w : WeylGSp4) (t : SymplecticTorusPoint R) :
    longRootProd (actWeylGSp4 w t) = zmod2Sign R (weylOuterParity w) * longRootProd t ∧
      weylDiscGSO (actWeylGSp4 w t) = weylDiscGSO t ∧
      weylDiscGSp4 (actWeylGSp4 w t) = weylDiscGSp4 t := by
  have hlp : longRootProd (actWeylGSp4 w t) =
      zmod2Sign R (weylOuterParity w) * longRootProd t := by
    cases w
    all_goals simp [actWeylGSp4, longRootProd, weylOuterParity]
    all_goals ring
  have hgso : weylDiscGSO (actWeylGSp4 w t) = weylDiscGSO t := by
    cases w
    all_goals simp only [actWeylGSp4, weylDiscGSO]
    all_goals ring
  refine ⟨hlp, hgso, ?_⟩
  rw [weylDiscGSp4, hgso, hlp, mul_pow, (zmod2Sign_add_and_sq R _ 0).2, one_mul, weylDiscGSp4]

/-- $(G, H)$-regular semisimplicity of a torus point in $\mathrm{GSp}_4$. -/
def IsRegularSymplecticTorus {R : Type*} [CommRing R] (t : SymplecticTorusPoint R) : Prop :=
  (t.a ≠ t.b ∧ t.a * t.b ≠ t.c) ∧ t.a ^ 2 ≠ t.c ∧ t.b ^ 2 ≠ t.c

/-- Over a domain, `weylDiscGSp4 t ≠ 0` iff `IsRegularSymplecticTorus t` when `t.c ≠ 0` on the
torus. -/
theorem weylDiscGSp4_ne_zero_iff_regular {R : Type*} [CommRing R] [IsDomain R]
    {t : SymplecticTorusPoint R} (ht : IsOnSymplecticTorus t) (hc : t.c ≠ 0) :
    weylDiscGSp4 t ≠ 0 ↔ IsRegularSymplecticTorus t := by
  have hab_ne : t.a * t.b ≠ 0 := by
    rcases ht with ⟨ha, hb⟩
    intro hz
    rcases mul_eq_zero.mp hz with ha0 | hb0
    · exact hc (by simpa [ha0] using ha.symm)
    · exact hc (by simpa [hb0] using hb.symm)
  have hid := (weylDisc_eq_eval_poly ht).2
  simp only [weylDiscPolyGSp4, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at hid
  constructor
  · intro hne
    have hlhs : (t.a * t.b) ^ 4 * weylDiscGSp4 t ≠ 0 := mul_ne_zero (pow_ne_zero 4 hab_ne) hne
    rw [hid] at hlhs
    have hp2 : t.b * t.a - t.c ≠ 0 := fun h ↦ hlhs (by simp [h])
    exact ⟨⟨sub_ne_zero.mp fun h ↦ hlhs (by simp [h]),
      by simpa [mul_comm] using sub_ne_zero.mp hp2⟩,
      sub_ne_zero.mp fun h ↦ hlhs (by simp [h]),
      sub_ne_zero.mp fun h ↦ hlhs (by simp [h])⟩
  · rintro ⟨⟨hab, habc⟩, ha2, hb2⟩ hzero
    rw [hzero, mul_zero] at hid
    exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hab))
        (pow_ne_zero 2 (sub_ne_zero.mpr (by simpa [mul_comm] using habc))))
      (pow_ne_zero 2 (sub_ne_zero.mpr ha2)))
      (pow_ne_zero 2 (sub_ne_zero.mpr hb2))) hid.symm

/-- Matching parameters for the Kottwitz–Shelstad endoscopic transfer factor. -/
structure EndoscopicMatch (R : Type*) where
  /-- Torus parameter $\gamma_H$ on $\mathrm{GSO}(2, 2)$. -/
  torusH : SymplecticTorusPoint R
  /-- Torus parameter $\gamma$ on $\mathrm{GSp}_4$. -/
  torusG : SymplecticTorusPoint R
  /-- Local discriminant-ratio normalization factor. -/
  discScale : R
  /-- Central-sign parameter in $\mathbb{Z}/2\mathbb{Z}$. -/
  centralSign : ZMod 2
  /-- Kottwitz–Shelstad conjugacy class invariant $\omega_{E/F}(\lambda)$. -/
  conjugacySign : ZMod 2

/-- Extensionality for `EndoscopicMatch`. -/
@[scoped ext]
theorem endoscopicMatch_ext {R : Type*} {m₁ m₂ : EndoscopicMatch R}
    (hH : m₁.torusH = m₂.torusH) (hG : m₁.torusG = m₂.torusG) (hd : m₁.discScale = m₂.discScale)
    (hc : m₁.centralSign = m₂.centralSign) (hk : m₁.conjugacySign = m₂.conjugacySign) :
    m₁ = m₂ := by
  cases m₁
  cases m₂
  congr

/-- Default inhabited instance on `EndoscopicMatch R`. -/
scoped instance instInhabitedEndoscopicMatch {R : Type*} [CommRing R] :
    Inhabited (EndoscopicMatch R) :=
  ⟨{ torusH := default, torusG := default, discScale := 1, centralSign := 0, conjugacySign := 0 }⟩

/-- Normalized Kottwitz–Shelstad transfer factor $\Delta(\gamma_H, \gamma)$. -/
def kottwitzTransfer {R : Type*} [CommRing R] (m : EndoscopicMatch R) : R :=
  zmod2Sign R m.centralSign * zmod2Sign R m.conjugacySign * m.discScale

/-- Weyl invariance of `kottwitzTransfer` weighted by `longRootProd ^ 2` and sign reversal under
flipping `conjugacySign`. -/
theorem kottwitzTransfer_weyl_and_sign {R : Type*} [CommRing R]
    (m : EndoscopicMatch R) (w : WeylGSp4) (u : ZMod 2 × ZMod 2) :
    let mW : EndoscopicMatch R :=
      { torusH := actWeylGSp4 (embedWeylGSO4 u) m.torusH, torusG := actWeylGSp4 w m.torusG,
        discScale := m.discScale, centralSign := m.centralSign, conjugacySign := m.conjugacySign }
    kottwitzTransfer mW * longRootProd mW.torusG ^ 2 =
        kottwitzTransfer m * longRootProd m.torusG ^ 2 ∧
      kottwitzTransfer { m with conjugacySign := m.conjugacySign + 1 } = -kottwitzTransfer m := by
  intro mW
  refine ⟨?_, ?_⟩
  · simp only [mW, kottwitzTransfer, (weylDisc_and_longRootProd_actWeylGSp4 w m.torusG).1,
      mul_pow, (zmod2Sign_add_and_sq R _ 0).2, one_mul]
  · simp only [kottwitzTransfer, (zmod2Sign_add_and_sq R m.conjugacySign 1).1, zmod2Sign_one]
    ring

/-- Interleaved $4 \times 4$ regular elliptic element parametrizing rational classes inside a
stable conjugacy class. -/
def ellipticSplitMatrix {R : Type*} [CommRing R]
    (x₁ y₁ x₂ y₂ d lam lamInv : R) : Matrix (Fin 4) (Fin 4) R :=
  embedEndoPair { h₁ := Matrix.of ![![x₁, lam * y₁ * d], ![lamInv * y₁, x₁]],
                  h₂ := Matrix.of ![![x₂, y₂ * d], ![y₂, x₂]] }

/-- Similitude $c$ and trace $2(x_1 + x_2)$ of `ellipticSplitMatrix` when $\lambda \lambda' = 1$
and $x_i^2 - D y_i^2 = c$. -/
theorem isSymplecticSimilitude_ellipticSplitMatrix {R : Type*} [CommRing R]
    {x₁ y₁ x₂ y₂ d lam lamInv c : R}
    (hlam : lam * lamInv = 1) (hc₁ : x₁ ^ 2 - d * y₁ ^ 2 = c) (hc₂ : x₂ ^ 2 - d * y₂ ^ 2 = c) :
    IsSymplecticSimilitude (ellipticSplitMatrix x₁ y₁ x₂ y₂ d lam lamInv) c ∧
      (ellipticSplitMatrix x₁ y₁ x₂ y₂ d lam lamInv).trace = 2 * (x₁ + x₂) := by
  refine ⟨?_, ?_⟩
  · rw [ellipticSplitMatrix, isSymplecticSimilitude_embedEndoPair_iff]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc x₁ * x₁ - lam * y₁ * d * (lamInv * y₁)
          = x₁ ^ 2 - (lam * lamInv) * (d * y₁ ^ 2) := by ring
        _ = c := by rw [hlam, one_mul, hc₁]
    · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc x₂ * x₂ - y₂ * d * y₂ = x₂ ^ 2 - d * y₂ ^ 2 := by ring
        _ = c := hc₂
  · rw [ellipticSplitMatrix, Matrix.trace, Fin.sum_univ_four]
    simp only [embedEndoPair, Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring

end WeylAndTransfer

/-! ### 3. Tempered Yoshida Endoscopic Parameters and Two-Element Local $L$-Packets -/

section YoshidaPackets

/-- Character pairing $\langle \eta_\pi, s \rangle \in R$ between packet polarity `isGen : Bool`
and $\mathcal{S}_\phi \simeq \mathbb{Z}/2\mathbb{Z}$. -/
def packetChar (R : Type*) [CommRing R] (isGen : Bool) (s : ZMod 2) : R :=
  if isGen then 1 else zmod2Sign R s

/-- Multiplicativity of `packetChar` and Schur character orthogonality on $\Pi(\phi) \times
\mathcal{S}_\phi$. -/
theorem packetChar_mul_and_orthogonality (R : Type*) [CommRing R]
    (b₁ b₂ : Bool) (s₁ s₂ : ZMod 2) :
    packetChar R b₁ (s₁ + s₂) = packetChar R b₁ s₁ * packetChar R b₁ s₂ ∧
      packetChar R false 1 = -1 ∧
      (∑ b : Bool, packetChar R b 1 = 0) ∧
      (∑ s : ZMod 2, packetChar R b₁ s * packetChar R b₂ s = if b₁ = b₂ then 2 else 0) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hmul : packetChar R b₁ (s₁ + s₂) = packetChar R b₁ s₁ * packetChar R b₁ s₂ := by
    cases b₁
    · exact (zmod2Sign_add_and_sq R s₁ s₂).1
    · simp [packetChar]
  refine ⟨hmul, zmod2Sign_one R, by simp [packetChar], ?_⟩
  have hZ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hZ, Finset.sum_pair h01]
  cases b₁
  all_goals cases b₂
  all_goals simp [packetChar]
  all_goals ring

/-- Endoscopic Yoshida parameter $(\tau_1, \tau_2)$ recording constituent traces and central
characters. -/
structure YoshidaEndoParam (Γ Z R : Type*) where
  /-- Harish-Chandra trace $\Theta_{\tau_1}$ of $\tau_1$. -/
  traceTau1 : Γ → R
  /-- Harish-Chandra trace $\Theta_{\tau_2}$ of $\tau_2$. -/
  traceTau2 : Γ → R
  /-- Central character $\omega_{\tau_1}$ on $Z$. -/
  centralChar1 : Z → R
  /-- Central character $\omega_{\tau_2}$ on $Z$. -/
  centralChar2 : Z → R

/-- Extensionality for `YoshidaEndoParam`. -/
@[scoped ext]
theorem yoshidaEndoParam_ext {Γ Z R : Type*} {φ₁ φ₂ : YoshidaEndoParam Γ Z R}
    (h1 : φ₁.traceTau1 = φ₂.traceTau1) (h2 : φ₁.traceTau2 = φ₂.traceTau2)
    (hc1 : φ₁.centralChar1 = φ₂.centralChar1) (hc2 : φ₁.centralChar2 = φ₂.centralChar2) :
    φ₁ = φ₂ := by
  cases φ₁
  cases φ₂
  congr

/-- Zero-trace inhabited instance on `YoshidaEndoParam Γ Z R`. -/
scoped instance instInhabitedYoshidaEndoParam {Γ Z R : Type*} [CommRing R] :
    Inhabited (YoshidaEndoParam Γ Z R) :=
  ⟨{ traceTau1 := fun _ ↦ 0, traceTau2 := fun _ ↦ 0,
     centralChar1 := fun _ ↦ 1, centralChar2 := fun _ ↦ 1 }⟩

/-- Yoshida compatibility: $\omega_{\tau_1} = \omega_{\tau_2}$ and $\Theta_{\tau_1} \neq
\Theta_{\tau_2}$. -/
def IsYoshidaCompatible {Γ Z R : Type*} (φ : YoshidaEndoParam Γ Z R) : Prop :=
  (∀ z : Z, φ.centralChar1 z = φ.centralChar2 z) ∧ (∃ γ : Γ, φ.traceTau1 γ ≠ φ.traceTau2 γ)

/-- External tensor character $\Theta_{\tau_1 \boxtimes \tau_2}(\gamma_1, \gamma_2) =
\Theta_{\tau_1}(\gamma_1)\,\Theta_{\tau_2}(\gamma_2)$. -/
def tensorTrace {Γ Z R : Type*} [CommRing R]
    (φ : YoshidaEndoParam Γ Z R) (p : Γ × Γ) : R :=
  φ.traceTau1 p.1 * φ.traceTau2 p.2

/-- Central antidiagonal descent of `tensorTrace` to $\mathrm{GSO}(2, 2)$ under
`IsYoshidaCompatible`. -/
theorem tensorTrace_antidiag_invariant {Γ Z R : Type*} [CommRing R]
    {φ : YoshidaEndoParam Γ Z R} (hφ : IsYoshidaCompatible φ) (scale : Z → Γ → Γ)
    (h1 : ∀ (z : Z) (γ : Γ), φ.traceTau1 (scale z γ) = φ.centralChar1 z * φ.traceTau1 γ)
    (h2 : ∀ (z : Z) (γ : Γ), φ.traceTau2 (scale z γ) = φ.centralChar2 z * φ.traceTau2 γ)
    {z zInv : Z} (hz : φ.centralChar1 z * φ.centralChar1 zInv = 1) (γ₁ γ₂ : Γ) :
    tensorTrace φ (scale z γ₁, scale zInv γ₂) = tensorTrace φ (γ₁, γ₂) := by
  rw [tensorTrace, h1, h2, ← hφ.1 zInv]
  calc (φ.centralChar1 z * φ.traceTau1 γ₁) * (φ.centralChar1 zInv * φ.traceTau2 γ₂)
      = (φ.centralChar1 z * φ.centralChar1 zInv) * (φ.traceTau1 γ₁ * φ.traceTau2 γ₂) := by ring
    _ = tensorTrace φ (γ₁, γ₂) := by rw [hz, one_mul, tensorTrace]

/-- Fundamental $W(\mathrm{GSO}(2, 2))$-invariant torus polynomial $a b + d_1 d_2$. -/
def gsoPlaneTrace {R : Type*} [CommRing R] (t : SymplecticTorusPoint R) : R :=
  t.a * t.b + t.d₁ * t.d₂

/-- $W(\mathrm{GSO}(2, 2))$-invariance of `gsoPlaneTrace` and $W(\mathrm{GSp}_4)$-invariance of
its `.sInv1`-coset sum $(a + d_1)(b + d_2)$. -/
theorem gsoPlaneTrace_weyl_behavior {R : Type*} [CommRing R]
    (u : ZMod 2 × ZMod 2) (w : WeylGSp4) (t : SymplecticTorusPoint R) :
    gsoPlaneTrace (actWeylGSp4 (embedWeylGSO4 u) t) = gsoPlaneTrace t ∧
      gsoPlaneTrace (actWeylGSp4 w t) + gsoPlaneTrace (actWeylGSp4 .sInv1 (actWeylGSp4 w t)) =
        (t.a + t.d₁) * (t.b + t.d₂) := by
  have he : ∀ x : ZMod 2 × ZMod 2, embedWeylGSO4 x = .e ∨ embedWeylGSO4 x = .sSwap ∨
      embedWeylGSO4 x = .sInvBoth ∨ embedWeylGSO4 x = .sCross := by decide
  refine ⟨?_, ?_⟩
  · rcases he u with h | h | h | h
    all_goals rw [h]
    all_goals simp only [actWeylGSp4, gsoPlaneTrace]
    all_goals ring
  · cases w
    all_goals simp only [actWeylGSp4, gsoPlaneTrace]
    all_goals ring

/-- Two-element local $L$-packet character pair $(\Theta_{\pi^+}, \Theta_{\pi^-})$ on $\Omega$,
tagged with integer multiplicity labels recording the generic/non-generic pairing. -/
structure LocalPacketPair (Ω R : Type*) where
  /-- Harish-Chandra character $\Theta_{\pi^+}$ of $\pi^+$. -/
  charPlus : Ω → R
  /-- Harish-Chandra character $\Theta_{\pi^-}$ of $\pi^-$. -/
  charMinus : Ω → R
  /-- Integer multiplicity tag recorded for the $\pi^+$ constituent (typically `1`). -/
  whittakerDimPlus : ℕ
  /-- Integer multiplicity tag recorded for the $\pi^-$ constituent (typically `0`). -/
  whittakerDimMinus : ℕ

/-- Extensionality for `LocalPacketPair`. -/
@[scoped ext]
theorem localPacketPair_ext {Ω R : Type*} {P Q : LocalPacketPair Ω R}
    (hp : P.charPlus = Q.charPlus) (hm : P.charMinus = Q.charMinus)
    (hwp : P.whittakerDimPlus = Q.whittakerDimPlus)
    (hwm : P.whittakerDimMinus = Q.whittakerDimMinus) : P = Q := by
  cases P
  cases Q
  congr

/-- Default Whittaker-normalized inhabited instance on `LocalPacketPair Ω R`. -/
scoped instance instInhabitedLocalPacketPair {Ω R : Type*} [CommRing R] :
    Inhabited (LocalPacketPair Ω R) :=
  ⟨{ charPlus := fun _ ↦ 0, charMinus := fun _ ↦ 0,
     whittakerDimPlus := 1, whittakerDimMinus := 0 }⟩

/-- Generic/non-generic `(1, 0)` multiplicity-tag normalization on `LocalPacketPair`,
encoding the Rodier–Shalika unique Whittaker labeling. -/
def IsRodierWhittakerPacket {Ω R : Type*} (P : LocalPacketPair Ω R) : Prop :=
  P.whittakerDimPlus = 1 ∧ P.whittakerDimMinus = 0

/-- Pointwise stable character $\Theta_{\mathrm{st}} = \Theta_{\pi^+} + \Theta_{\pi^-}$. -/
def stableChar {Ω R : Type*} [CommRing R] (P : LocalPacketPair Ω R) (γ : Ω) : R :=
  P.charPlus γ + P.charMinus γ

/-- Pointwise endoscopic difference $\Theta^{\mathrm{endo}} = \Theta_{\pi^+} - \Theta_{\pi^-}$. -/
def endoDiffChar {Ω R : Type*} [CommRing R] (P : LocalPacketPair Ω R) (γ : Ω) : R :=
  P.charPlus γ - P.charMinus γ

/-- Component-group $s$-twisted packet character $\Theta^{\mathrm{endo}}_s(\gamma)$. -/
def sTwistedChar {Ω R : Type*} [CommRing R]
    (P : LocalPacketPair Ω R) (s : ZMod 2) (γ : Ω) : R :=
  ∑ b : Bool, packetChar R b s * (if b then P.charPlus γ else P.charMinus γ)

/-- `sTwistedChar` equals `stableChar` at $s = 0$ and `endoDiffChar` at $s = 1$. -/
@[scoped simp] theorem sTwistedChar_zero_and_one {Ω R : Type*} [CommRing R]
    (P : LocalPacketPair Ω R) (γ : Ω) :
    sTwistedChar P 0 γ = stableChar P γ ∧ sTwistedChar P 1 γ = endoDiffChar P γ := by
  refine ⟨by simp [sTwistedChar, packetChar, stableChar], ?_⟩
  simp only [sTwistedChar, Fintype.sum_bool, packetChar, ↓reduceIte, Bool.false_eq_true,
    zmod2Sign_one, endoDiffChar]
  ring

end YoshidaPackets

/-! ### 4. Orbital Integral Transfer, Packet Stability, and Chan–Gan Theorem 1.1 -/

section ChanGanCharacterIdentity

/-- Canonical $R$-linear Harish-Chandra trace functional on `Ω →₀ R`. -/
noncomputable def charTrace {Ω R : Type*} [CommRing R] (θ : Ω → R) : (Ω →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R θ

/-- $R$-linear endoscopic orbital-integral transfer operator attached to `Δ : Ω_G → Ω_H →₀ R`. -/
noncomputable def endoTransferMap {Ω_G Ω_H R : Type*} [CommRing R]
    (Δ : Ω_G → Ω_H →₀ R) : (Ω_G →₀ R) →ₗ[R] (Ω_H →₀ R) :=
  Finsupp.linearCombination R Δ

/-- Orbital-integral matching predicate $SO_{\gamma_H}(f^H) = (\mathcal{T}_\Delta f)(\gamma_H)$. -/
def IsEndoMatching {Ω_G Ω_H R : Type*} [CommRing R]
    (Δ : Ω_G → Ω_H →₀ R) (f : Ω_G →₀ R) (fH : Ω_H →₀ R) : Prop :=
  ∀ γH : Ω_H, fH γH = (endoTransferMap Δ f) γH

/-- Point-mass evaluation of `charTrace` and canonical matching with `endoTransferMap Δ f`. -/
theorem isEndoMatching_and_charTrace_single {Ω_G Ω_H R : Type*} [CommRing R]
    (Δ : Ω_G → Ω_H →₀ R) (f : Ω_G →₀ R) (θ : Ω_G → R) (γ : Ω_G) (r : R) :
    charTrace θ (Finsupp.single γ r) = r * θ γ ∧ IsEndoMatching Δ f (endoTransferMap Δ f) :=
  ⟨by simp [charTrace], fun _ ↦ rfl⟩

/-- Dual transfer $(\Delta^* \theta_H)(\gamma) = \sum_{\gamma_H} \Delta(\gamma_H, \gamma)
\theta_H(\gamma_H)$. -/
noncomputable def dualTransferredChar {Ω_G Ω_H R : Type*} [CommRing R]
    (Δ : Ω_G → Ω_H →₀ R) (θH : Ω_H → R) (γ : Ω_G) : R := charTrace θH (Δ γ)

/-- Pointwise Chan–Gan endoscopic character relation $\Theta_{\pi^+}(\gamma) -
\Theta_{\pi^-}(\gamma) = (\Delta^* \theta_H)(\gamma)$. -/
def IsChanGanPacket {Ω_G Ω_H R : Type*} [CommRing R]
    (P : LocalPacketPair Ω_G R) (Δ : Ω_G → Ω_H →₀ R) (θH : Ω_H → R) : Prop :=
  ∀ γ : Ω_G, endoDiffChar P γ = dualTransferredChar Δ θH γ

/-- **Chan–Gan Local Endoscopic Character Identity (Theorem 1.1)**: on matching test functions
`(f, fH)`, $\Theta_{\pi^+}(f) - \Theta_{\pi^-}(f) = \Theta_{\theta_H}(f^H)$. -/
theorem chan_gan_character_identity {Ω_G Ω_H R : Type*} [CommRing R]
    {P : LocalPacketPair Ω_G R} {Δ : Ω_G → Ω_H →₀ R} {θH : Ω_H → R}
    (hCG : IsChanGanPacket P Δ θH) {f : Ω_G →₀ R} {fH : Ω_H →₀ R}
    (hmatch : IsEndoMatching Δ f fH) :
    charTrace P.charPlus f - charTrace P.charMinus f = charTrace θH fH := by
  have hdiff : charTrace P.charPlus - charTrace P.charMinus = charTrace (endoDiffChar P) :=
    Finsupp.lhom_ext' fun γ ↦ LinearMap.ext_ring (by simp [charTrace, endoDiffChar])
  have hadj : (charTrace θH).comp (endoTransferMap Δ) = charTrace (dualTransferredChar Δ θH) :=
    Finsupp.lhom_ext' fun γ ↦
      LinearMap.ext_ring (by simp [charTrace, endoTransferMap, dualTransferredChar])
  change (charTrace P.charPlus - charTrace P.charMinus) f = charTrace θH fH
  rw [Finsupp.ext hmatch, hdiff, funext hCG, ← hadj, LinearMap.comp_apply]

/-- Equivalence between `IsChanGanPacket P Δ θH` and the distributional identity across all
matching pairs. -/
theorem isChanGanPacket_iff_forall_matching {Ω_G Ω_H R : Type*} [CommRing R]
    (P : LocalPacketPair Ω_G R) (Δ : Ω_G → Ω_H →₀ R) (θH : Ω_H → R) :
    IsChanGanPacket P Δ θH ↔
      ∀ (f : Ω_G →₀ R) (fH : Ω_H →₀ R), IsEndoMatching Δ f fH →
        charTrace P.charPlus f - charTrace P.charMinus f = charTrace θH fH := by
  refine ⟨fun hCG _ _ hm ↦ chan_gan_character_identity hCG hm, fun hdist γ ↦ ?_⟩
  have h1 := hdist (Finsupp.single γ 1) (endoTransferMap Δ (Finsupp.single γ 1)) (fun _ ↦ rfl)
  simpa [charTrace, endoTransferMap, endoDiffChar, dualTransferredChar] using h1

/-- Spectral projection recovery of $\Theta_{\pi^+}(f)$ and $\Theta_{\pi^-}(f)$ over any
commutative ring with `u2.val = 2`. -/
theorem packet_traces_of_isUnit_two {Ω_G Ω_H R : Type*} [CommRing R]
    (u2 : Rˣ) (hu2 : u2.val = 2)
    {P : LocalPacketPair Ω_G R} {Δ : Ω_G → Ω_H →₀ R} {θH : Ω_H → R}
    (hCG : IsChanGanPacket P Δ θH) {f : Ω_G →₀ R} {fH : Ω_H →₀ R}
    (hmatch : IsEndoMatching Δ f fH) :
    2 * charTrace P.charPlus f = charTrace (stableChar P) f + charTrace θH fH ∧
      charTrace P.charPlus f = u2.inv * (charTrace (stableChar P) f + charTrace θH fH) ∧
      charTrace P.charMinus f = u2.inv * (charTrace (stableChar P) f - charTrace θH fH) := by
  have hid := chan_gan_character_identity hCG hmatch
  have hst : charTrace (stableChar P) f = charTrace P.charPlus f + charTrace P.charMinus f := by
    change charTrace (stableChar P) f = (charTrace P.charPlus + charTrace P.charMinus) f
    congr 1
    refine Finsupp.lhom_ext' fun γ ↦ LinearMap.ext_ring ?_
    simp [charTrace, stableChar]
  have hp : 2 * charTrace P.charPlus f = charTrace (stableChar P) f + charTrace θH fH := by
    rw [← hid, hst]
    ring
  have hm : 2 * charTrace P.charMinus f = charTrace (stableChar P) f - charTrace θH fH := by
    rw [← hid, hst]
    ring
  refine ⟨hp, ?_, ?_⟩
  · rw [← hu2] at hp
    calc charTrace P.charPlus f = (u2.inv * u2.val) * charTrace P.charPlus f := by
          rw [u2.inv_val, one_mul]
      _ = u2.inv * (charTrace (stableChar P) f + charTrace θH fH) := by rw [mul_assoc, hp]
  · rw [← hu2] at hm
    calc charTrace P.charMinus f = (u2.inv * u2.val) * charTrace P.charMinus f := by
          rw [u2.inv_val, one_mul]
      _ = u2.inv * (charTrace (stableChar P) f - charTrace θH fH) := by rw [mul_assoc, hm]

/-- Spectral projection recovery $\Theta_{\pi^\pm}(f) = (\Theta_{\mathrm{st}}(f) \pm
\Theta_{\theta_H}(f^H)) / 2$ over any characteristic-zero field $K$. -/
theorem packet_traces_div_two {Ω_G Ω_H K : Type*} [Field K] [CharZero K]
    {P : LocalPacketPair Ω_G K} {Δ : Ω_G → Ω_H →₀ K} {θH : Ω_H → K}
    (hCG : IsChanGanPacket P Δ θH) {f : Ω_G →₀ K} {fH : Ω_H →₀ K}
    (hmatch : IsEndoMatching Δ f fH) :
    charTrace P.charPlus f = (charTrace (stableChar P) f + charTrace θH fH) / 2 ∧
      charTrace P.charMinus f = (charTrace (stableChar P) f - charTrace θH fH) / 2 := by
  rcases packet_traces_of_isUnit_two (Units.mk0 2 two_ne_zero) rfl hCG hmatch with ⟨_, hp, hm⟩
  refine ⟨?_, ?_⟩
  · rw [hp]
    change (2 : K)⁻¹ * _ = _ / 2
    ring
  · rw [hm]
    change (2 : K)⁻¹ * _ = _ / 2
    ring

/-- Constructive Yoshida packet builder on `SymplecticTorusPoint R × ZMod 2`. -/
def buildYoshidaPacket {R : Type*} [CommRing R]
    (halfSt halfEndoH discScale : SymplecticTorusPoint R → R) :
    LocalPacketPair (SymplecticTorusPoint R × ZMod 2) R :=
  let endoLift := fun p : SymplecticTorusPoint R × ZMod 2 ↦
    zmod2Sign R p.2 * discScale p.1 * (halfEndoH p.1 + halfEndoH (actWeylGSp4 .sInv1 p.1))
  { charPlus := fun p ↦ halfSt p.1 + endoLift p, charMinus := fun p ↦ halfSt p.1 - endoLift p,
    whittakerDimPlus := 1, whittakerDimMinus := 0 }

/-- Canonical endoscopic transfer kernel on `SymplecticTorusPoint R × ZMod 2`. -/
noncomputable def torusTransferKernel {R : Type*} [CommRing R]
    (discScale : SymplecticTorusPoint R → R) (p : SymplecticTorusPoint R × ZMod 2) :
    SymplecticTorusPoint R →₀ R :=
  Finsupp.single p.1 (zmod2Sign R p.2 * discScale p.1) +
    Finsupp.single (actWeylGSp4 .sInv1 p.1) (zmod2Sign R p.2 * discScale p.1)

/-- Dual transfer evaluation, Whittaker uniqueness, and `IsChanGanPacket` for
`buildYoshidaPacket`. -/
theorem dualTransferredChar_and_buildYoshidaPacket {R : Type*} [CommRing R]
    (halfSt halfEndoH discScale : SymplecticTorusPoint R → R)
    (p : SymplecticTorusPoint R × ZMod 2) :
    dualTransferredChar (torusTransferKernel discScale) halfEndoH p =
        zmod2Sign R p.2 * discScale p.1 * (halfEndoH p.1 + halfEndoH (actWeylGSp4 .sInv1 p.1)) ∧
      IsRodierWhittakerPacket (buildYoshidaPacket halfSt halfEndoH discScale) ∧
      IsChanGanPacket (buildYoshidaPacket halfSt halfEndoH discScale)
        (torusTransferKernel discScale) (fun t ↦ 2 * halfEndoH t) := by
  have hd (θ : SymplecticTorusPoint R → R) (q : SymplecticTorusPoint R × ZMod 2) :
      dualTransferredChar (torusTransferKernel discScale) θ q =
        zmod2Sign R q.2 * discScale q.1 * (θ q.1 + θ (actWeylGSp4 .sInv1 q.1)) := by
    simp only [dualTransferredChar, torusTransferKernel, map_add, charTrace,
      Finsupp.linearCombination_single, smul_eq_mul]
    ring
  refine ⟨hd halfEndoH p, ⟨rfl, rfl⟩, fun q ↦ ?_⟩
  rw [hd]
  simp only [buildYoshidaPacket, endoDiffChar]
  ring

/-- Full $W(\mathrm{GSp}_4) \times (\mathbb{Z}/2\mathbb{Z})$-stability of `stableChar` on
`buildYoshidaPacket`. -/
theorem stableChar_buildYoshidaPacket_weylInvariant {R : Type*} [CommRing R]
    {halfSt : SymplecticTorusPoint R → R}
    (hSt : ∀ (w : WeylGSp4) (t : SymplecticTorusPoint R), halfSt (actWeylGSp4 w t) = halfSt t)
    (halfEndoH discScale : SymplecticTorusPoint R → R)
    (w : WeylGSp4) (t : SymplecticTorusPoint R) (κ₁ κ₂ : ZMod 2) :
    stableChar (buildYoshidaPacket halfSt halfEndoH discScale) (actWeylGSp4 w t, κ₁) =
      stableChar (buildYoshidaPacket halfSt halfEndoH discScale) (t, κ₂) := by
  have heval (q : SymplecticTorusPoint R × ZMod 2) :
      stableChar (buildYoshidaPacket halfSt halfEndoH discScale) q = 2 * halfSt q.1 := by
    simp only [buildYoshidaPacket, stableChar]
    ring
  rw [heval, heval, hSt]

/-- Stable equivalence of test functions $f_1, f_2$ on `B × ZMod 2` via equal fiber sums. -/
def AreStablyEquivalent {B R : Type*} [CommRing R] (f₁ f₂ : (B × ZMod 2) →₀ R) : Prop :=
  ∀ b : B, f₁ (b, 0) + f₁ (b, 1) = f₂ (b, 0) + f₂ (b, 1)

/-- Point masses at opposite rational classes $(b, 0)$ and $(b, 1)$ are stably equivalent. -/
theorem areStablyEquivalent_single_fiber {B R : Type*} [CommRing R]
    (b : B) (r : R) : AreStablyEquivalent (Finsupp.single (b, 0) r) (Finsupp.single (b, 1) r) := by
  classical
  have hz : (0 : ZMod 2) ≠ 1 := by decide
  intro x
  by_cases hxb : x = b
  · subst hxb
    have h01 : ((x, (0 : ZMod 2)) : B × ZMod 2) ≠ (x, 1) := fun h ↦ hz (congrArg Prod.snd h)
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm,
      Finsupp.single_eq_of_ne h01, Finsupp.single_eq_same, add_zero, zero_add]
  · rw [Finsupp.single_eq_of_ne (fun h ↦ hxb (congrArg Prod.fst h)),
      Finsupp.single_eq_of_ne (fun h ↦ hxb (congrArg Prod.fst h)),
      Finsupp.single_eq_of_ne (fun h ↦ hxb (congrArg Prod.fst h)),
      Finsupp.single_eq_of_ne (fun h ↦ hxb (congrArg Prod.fst h))]

/-- Packet stability on stably equivalent test functions `f₁, f₂`. -/
theorem stableTrace_eq_of_areStablyEquivalent {B R : Type*} [CommRing R]
    {P : LocalPacketPair (B × ZMod 2) R} (hfib : ∀ b : B, stableChar P (b, 1) = stableChar P (b, 0))
    {f₁ f₂ : (B × ZMod 2) →₀ R} (hst : AreStablyEquivalent f₁ f₂) :
    charTrace (stableChar P) f₁ = charTrace (stableChar P) f₂ := by
  classical
  let S : Finset B := (f₁.support ∪ f₂.support).image Prod.fst
  have hZ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hsum (f : (B × ZMod 2) →₀ R) (hfS : ∀ p ∈ f.support, p.1 ∈ S) :
      charTrace (stableChar P) f = ∑ b ∈ S, (f (b, 0) + f (b, 1)) * stableChar P (b, 0) := by
    have hsub : f.support ⊆ S ×ˢ (Finset.univ : Finset (ZMod 2)) := fun p hp ↦
      Finset.mem_product.mpr ⟨hfS p hp, Finset.mem_univ p.2⟩
    rw [charTrace, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset f hsub _
      (fun _ _ ↦ by simp), Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hZ, Finset.sum_pair h01, hfib b]
    simp only [smul_eq_mul]
    ring
  rw [hsum f₁ (fun p hp ↦ Finset.mem_image_of_mem _ (Finset.mem_union_left _ hp)),
    hsum f₂ (fun p hp ↦ Finset.mem_image_of_mem _ (Finset.mem_union_right _ hp))]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [hst b]

/-- Weighted elliptic inner product $\langle \theta_1, \theta_2 \rangle_w$. -/
def ellipticInner {Ω R : Type*} [CommRing R] (w : Ω →₀ R) (θ₁ θ₂ : Ω → R) : R :=
  w.sum fun γ weight ↦ weight * θ₁ γ * θ₂ γ

/-- Orthogonal separation and polarization identity on elliptic fibers. -/
theorem ellipticInner_orthogonal_and_parallelogram {B R : Type*} [CommRing R]
    (w : (B × ZMod 2) →₀ R) (P : LocalPacketPair (B × ZMod 2) R)
    (hw : ∀ (b : B) (κ : ZMod 2), w (b, κ + 1) = w (b, κ))
    (hst : ∀ (b : B) (κ : ZMod 2), stableChar P (b, κ + 1) = stableChar P (b, κ))
    (hend : ∀ (b : B) (κ : ZMod 2), endoDiffChar P (b, κ + 1) = -endoDiffChar P (b, κ)) :
    ellipticInner w (stableChar P) (endoDiffChar P) = 0 ∧
      4 * ellipticInner w P.charPlus P.charMinus =
        ellipticInner w (stableChar P) (stableChar P) -
          ellipticInner w (endoDiffChar P) (endoDiffChar P) := by
  classical
  refine ⟨?_, ?_⟩
  · let SB : Finset B := w.support.image Prod.fst
    have hsubT : w.support ⊆ SB ×ˢ (Finset.univ : Finset (ZMod 2)) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ p.2⟩
    rw [ellipticInner, Finsupp.sum_of_support_subset w hsubT _ (fun _ _ ↦ by simp),
      Finset.sum_product]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hZ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rw [hZ, Finset.sum_pair h01]
    have hw0 := hw b 0
    have hst0 := hst b 0
    have hend0 := hend b 0
    simp only [zero_add] at hw0 hst0 hend0
    rw [hw0, hst0, hend0]
    ring
  · simp only [ellipticInner, Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [stableChar, endoDiffChar]
    ring

/-- Pointwise twist of a `LocalPacketPair` by a central/similitude character $\chi$. -/
def twistPacket {Ω R : Type*} [CommRing R] (χ : Ω → R) (P : LocalPacketPair Ω R) :
    LocalPacketPair Ω R :=
  { charPlus := fun γ ↦ χ γ * P.charPlus γ, charMinus := fun γ ↦ χ γ * P.charMinus γ,
    whittakerDimPlus := P.whittakerDimPlus, whittakerDimMinus := P.whittakerDimMinus }

/-- Similitude-twist functoriality of `IsChanGanPacket`. -/
theorem isChanGanPacket_twist {Ω_G Ω_H R : Type*} [CommRing R]
    {P : LocalPacketPair Ω_G R} {Δ : Ω_G → Ω_H →₀ R} {θH : Ω_H → R}
    (hCG : IsChanGanPacket P Δ θH) (χG : Ω_G → R) (χH : Ω_H → R)
    (hχ : ∀ (γ : Ω_G) (γH : Ω_H), γH ∈ (Δ γ).support → χG γ = χH γH) :
    IsChanGanPacket (twistPacket χG P) Δ (fun γH ↦ χH γH * θH γH) := by
  intro γ
  have hendo : endoDiffChar (twistPacket χG P) γ = χG γ * endoDiffChar P γ := by
    simp only [twistPacket, endoDiffChar]
    ring
  rw [hendo, hCG γ]
  simp only [dualTransferredChar, charTrace, Finsupp.linearCombination_apply, Finsupp.sum,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γH hγH ↦ ?_
  rw [hχ γ γH hγH]
  ring

end ChanGanCharacterIdentity

/-! ### 5. Closed Ground Witnesses at Primes $p = 5$ and $p = 7$ -/

section GroundWitnesses

/-- Ground symplectic torus witness over $\mathbb{Q}$ at prime similitude $p = 5$. -/
def torusPointPrime5 : SymplecticTorusPoint ℚ :=
  { a := 2, b := 3, d₁ := 5 / 2, d₂ := 5 / 3, c := 5 }

/-- Ground symplectic torus witness over $\mathbb{Q}$ at prime similitude $p = 7$. -/
def torusPointPrime7 : SymplecticTorusPoint ℚ :=
  { a := 2, b := 5, d₁ := 7 / 2, d₂ := 7 / 5, c := 7 }

/-- Field evaluations across `.a`, `.b`, `.d₁`, `.d₂`, `.c` and distinctness at $p = 5, 7$. -/
theorem torusPointPrime5_7_fields_and_ne :
    torusPointPrime5.a + torusPointPrime5.b = 5 ∧
      torusPointPrime5.d₁ * torusPointPrime5.d₂ = 25 / 6 ∧
      torusPointPrime7.c = 7 ∧ torusPointPrime5 ≠ torusPointPrime7 := by
  refine ⟨by norm_num [torusPointPrime5], by norm_num [torusPointPrime5], rfl, fun h ↦ ?_⟩
  have hc := congrArg SymplecticTorusPoint.c h
  norm_num [torusPointPrime5, torusPointPrime7] at hc

/-- Exact Weyl discriminants, symplectic similitude, and regularity at $p = 5$ and $p = 7$. -/
theorem torusPointPrime5_7_disc_and_regular :
    weylDiscGSp4 torusPointPrime5 = 5 / 81 ∧ weylDiscGSp4 torusPointPrime7 = 413343 / 2500 ∧
      IsSymplecticSimilitude (torusMatrix torusPointPrime5) 5 ∧
      IsRegularSymplecticTorus torusPointPrime7 := by
  have hon5 : IsOnSymplecticTorus torusPointPrime5 := by
    norm_num [IsOnSymplecticTorus, torusPointPrime5]
  refine ⟨by norm_num [torusPointPrime5, weylDiscGSp4, weylDiscGSO, longRootProd],
    by norm_num [torusPointPrime7, weylDiscGSp4, weylDiscGSO, longRootProd],
    (isSymplecticSimilitude_torusMatrix_iff torusPointPrime5).mpr hon5,
    by norm_num [IsRegularSymplecticTorus, torusPointPrime7]⟩

/-- Ground endoscopic Levi pair over $\mathbb{Q}$ with common determinant $p = 5$. -/
def leviPairPrime5 : EndoscopicLeviPair ℚ :=
  { h₁ := Matrix.of ![![3, 2], ![2, 3]], h₂ := Matrix.of ![![4, 11], ![1, 4]] }

/-- Ground endoscopic Levi pair over $\mathbb{Q}$ with common determinant $p = 7$. -/
def leviPairPrime7 : EndoscopicLeviPair ℚ :=
  { h₁ := Matrix.of ![![4, 3], ![3, 4]], h₂ := Matrix.of ![![3, 2], ![1, 3]] }

/-- Field verification, distinctness, and `IsEqualDetPair` at $p = 5$ and $p = 7$. -/
theorem leviPairPrime5_7_properties :
    leviPairPrime5.h₁.det = 5 ∧ leviPairPrime5.h₂.det = 5 ∧
      leviPairPrime5 ≠ leviPairPrime7 ∧ IsEqualDetPair leviPairPrime7 := by
  refine ⟨by norm_num [leviPairPrime5, Matrix.det_fin_two],
    by norm_num [leviPairPrime5, Matrix.det_fin_two], fun h ↦ ?_,
    by norm_num [IsEqualDetPair, leviPairPrime7, Matrix.det_fin_two]⟩
  have h00 := congrFun (congrFun (congrArg EndoscopicLeviPair.h₁ h) 0) 0
  norm_num [leviPairPrime5, leviPairPrime7] at h00

/-- Ground `EndoscopicMatch` witness at $p = 5$ with trivial Kottwitz sign. -/
def endoMatchPrime5 : EndoscopicMatch ℚ :=
  { torusH := torusPointPrime5, torusG := actWeylGSp4 .sSwap torusPointPrime5,
    discScale := 2 / 3, centralSign := 0, conjugacySign := 0 }

/-- Ground `EndoscopicMatch` witness at $p = 7$ with nontrivial Kottwitz sign. -/
def endoMatchPrime7 : EndoscopicMatch ℚ :=
  { torusH := torusPointPrime7, torusG := actWeylGSp4 .sInv1 torusPointPrime7,
    discScale := 27 / 5, centralSign := 0, conjugacySign := 1 }

/-- Field evaluations across all five fields, distinctness, and `kottwitzTransfer` at $p = 5, 7$. -/
theorem endoMatchPrime5_7_properties :
    endoMatchPrime5.torusG = actWeylGSp4 .sSwap endoMatchPrime5.torusH ∧
      endoMatchPrime7.discScale + (endoMatchPrime5.centralSign.val : ℚ) = 27 / 5 ∧
      kottwitzTransfer endoMatchPrime5 - kottwitzTransfer endoMatchPrime7 = 91 / 15 ∧
      endoMatchPrime5.conjugacySign ≠ endoMatchPrime7.conjugacySign := by
  refine ⟨rfl, by norm_num [endoMatchPrime7, endoMatchPrime5], ?_, by decide⟩
  have h5 : kottwitzTransfer endoMatchPrime5 = 2 / 3 := by
    norm_num [endoMatchPrime5, kottwitzTransfer]
  have h7 : kottwitzTransfer endoMatchPrime7 = -(27 / 5) := by
    simp [endoMatchPrime7, kottwitzTransfer]
  rw [h5, h7]
  norm_num

/-- Ground Yoshida parameter over $M_2(\mathbb{Q})$ at prime parameter $p = 5$. -/
def yoshidaParamPrime5 : YoshidaEndoParam (Matrix (Fin 2) (Fin 2) ℚ) ℚ ℚ :=
  { traceTau1 := fun A ↦ A.trace ^ 2 - A.det, traceTau2 := fun A ↦ A.trace ^ 2 - 5 * A.det,
    centralChar1 := fun z ↦ z ^ 2, centralChar2 := fun z ↦ z ^ 2 }

/-- Ground Yoshida parameter over $M_2(\mathbb{Q})$ at prime parameter $p = 7$. -/
def yoshidaParamPrime7 : YoshidaEndoParam (Matrix (Fin 2) (Fin 2) ℚ) ℚ ℚ :=
  { traceTau1 := fun A ↦ 2 * A.trace ^ 2 - A.det, traceTau2 := fun A ↦ A.trace ^ 2 - 7 * A.det,
    centralChar1 := fun z ↦ z ^ 2, centralChar2 := fun z ↦ z ^ 2 }

/-- Complete field evaluations, `tensorTrace`, distinctness, and `IsYoshidaCompatible` at
$p = 5, 7$. -/
theorem yoshidaParamPrime5_7_properties :
    yoshidaParamPrime5.centralChar1 3 + yoshidaParamPrime7.centralChar2 5 = 34 ∧
      yoshidaParamPrime5.traceTau1 leviPairPrime5.h₁ +
          yoshidaParamPrime5.traceTau2 leviPairPrime5.h₂ = 70 ∧
      tensorTrace yoshidaParamPrime7 (leviPairPrime7.h₁, leviPairPrime7.h₂) = -1573 ∧
      IsYoshidaCompatible yoshidaParamPrime5 := by
  refine ⟨by norm_num [yoshidaParamPrime5, yoshidaParamPrime7], ?_, ?_, ⟨fun _ ↦ rfl, ⟨1, ?_⟩⟩⟩
  · norm_num [yoshidaParamPrime5, leviPairPrime5, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · norm_num [tensorTrace, yoshidaParamPrime7, leviPairPrime7, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · norm_num [yoshidaParamPrime5, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Ground Yoshida local $L$-packet over $\mathbb{Q}$ at $p = 5$. -/
def yoshidaPacketPrime5 : LocalPacketPair (SymplecticTorusPoint ℚ × ZMod 2) ℚ :=
  buildYoshidaPacket (fun t ↦ gsoPlaneTrace t + gsoPlaneTrace (actWeylGSp4 .sInv1 t))
    (fun t ↦ 5 * gsoPlaneTrace t) (fun _ ↦ 1)

/-- Ground Yoshida local $L$-packet over $\mathbb{Q}$ at $p = 7$. -/
def yoshidaPacketPrime7 : LocalPacketPair (SymplecticTorusPoint ℚ × ZMod 2) ℚ :=
  buildYoshidaPacket (fun t ↦ 2 * (gsoPlaneTrace t + gsoPlaneTrace (actWeylGSp4 .sInv1 t)))
    (fun t ↦ 7 * gsoPlaneTrace t) (fun _ ↦ 1)

/-- Field verification, Whittaker multiplicities, distinctness, and exact character difference of
`yoshidaPacketPrime5` and `yoshidaPacketPrime7`. -/
theorem yoshidaPacketPrime5_7_properties :
    yoshidaPacketPrime5.whittakerDimPlus = 1 ∧
      yoshidaPacketPrime5.whittakerDimMinus = 0 ∧
      yoshidaPacketPrime5 ≠ yoshidaPacketPrime7 ∧
      yoshidaPacketPrime5.charPlus (torusPointPrime5, 0) -
          yoshidaPacketPrime5.charMinus (torusPointPrime5, 0) = 210 := by
  refine ⟨rfl, rfl, fun h ↦ ?_, ?_⟩
  · have hc := congrFun (congrArg LocalPacketPair.charPlus h) (torusPointPrime5, 0)
    norm_num [yoshidaPacketPrime5, yoshidaPacketPrime7, buildYoshidaPacket, torusPointPrime5,
      actWeylGSp4, gsoPlaneTrace] at hc
  · norm_num [yoshidaPacketPrime5, buildYoshidaPacket, torusPointPrime5, actWeylGSp4,
      gsoPlaneTrace]

end GroundWitnesses

/-! ### 6. Sharpness and Obstruction Counterexamples -/

section SharpnessCounterexamples

/-- **Obstruction (a) — Unequal central determinants**: when $\det h_1 \neq \det h_2$ ($5 \neq 7$),
`embedEndoPair` fails `IsSymplecticSimilitude` for every scalar $c \in \mathbb{Q}$. -/
theorem obstruction_unequalDet_not_symplecticSimilitude :
    let p : EndoscopicLeviPair ℚ :=
      { h₁ := Matrix.diagonal ![5, 1], h₂ := Matrix.diagonal ![7, 1] }
    p.h₁.det ≠ p.h₂.det ∧ ¬ ∃ c : ℚ, IsSymplecticSimilitude (embedEndoPair p) c := by
  intro p
  have hne : p.h₁.det ≠ p.h₂.det := by norm_num [p, Matrix.det_fin_two]
  exact ⟨hne, fun hex ↦
    hne ((embedEndoPair_mul_torus_and_equalDet p p torusPointPrime5).2.2.mp hex)⟩

/-- **Obstruction (b) — Trivial centralizer element $s = 0$**: replacing $\bar{s} = 1 \in
\mathcal{S}_\phi$ by $s = 0$ collapses `sTwistedChar` to `stableChar`. -/
theorem obstruction_trivialCentralizer_collapses_to_stable :
    let f : (SymplecticTorusPoint ℚ × ZMod 2) →₀ ℚ := Finsupp.single (torusPointPrime5, 0) 1
    charTrace (sTwistedChar yoshidaPacketPrime5 0) f =
        charTrace (stableChar yoshidaPacketPrime5) f ∧
      charTrace (sTwistedChar yoshidaPacketPrime5 0) f ≠
        charTrace yoshidaPacketPrime5.charPlus f - charTrace yoshidaPacketPrime5.charMinus f := by
  intro f
  have h0 : charTrace (sTwistedChar yoshidaPacketPrime5 0) f =
      charTrace (stableChar yoshidaPacketPrime5) f := by simp [f, charTrace]
  refine ⟨h0, ?_⟩
  rw [h0]
  intro heq
  simp only [f, charTrace, Finsupp.linearCombination_single, one_smul, stableChar] at heq
  have hm : yoshidaPacketPrime5.charMinus (torusPointPrime5, 0) = 0 := by linarith
  norm_num [yoshidaPacketPrime5, buildYoshidaPacket, torusPointPrime5, actWeylGSp4,
    gsoPlaneTrace] at hm

private theorem int_sq_add_sq_eq_three_mul :
    ∀ n : ℕ, ∀ a b c d : ℤ, a.natAbs + b.natAbs ≤ n →
      a ^ 2 + b ^ 2 = 3 * (c ^ 2 + d ^ 2) → a = 0 ∧ b = 0 := by
  have hdiv3 : ∀ x y k : ℤ, x ^ 2 + y ^ 2 = 3 * k → (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y := by
    intro x y k hxy
    have hmod3 : ∀ u v : ZMod 3, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
    have h3z : (3 : ZMod 3) = 0 := rfl
    have hcast : ((x ^ 2 + y ^ 2 : ℤ) : ZMod 3) = ((3 * k : ℤ) : ZMod 3) := congrArg Int.cast hxy
    push_cast at hcast
    rw [h3z, zero_mul] at hcast
    rcases hmod3 (x : ZMod 3) (y : ZMod 3) hcast with ⟨hx3, hy3⟩
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx3,
      (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hy3⟩
  intro n
  induction n with
  | zero =>
      intro a b _ _ hn _
      exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
  | succ k ih =>
      intro a b c d hn heq
      by_cases hab0 : a = 0 ∧ b = 0
      · exact hab0
      · obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hdiv3 a b (c ^ 2 + d ^ 2) heq
        have hc_eq : c ^ 2 + d ^ 2 = 3 * (a' ^ 2 + b' ^ 2) := by
          ring_nf at heq ⊢
          omega
        obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ := hdiv3 c d (a' ^ 2 + b' ^ 2) hc_eq
        have hdesc : a' ^ 2 + b' ^ 2 = 3 * (c' ^ 2 + d' ^ 2) := by
          ring_nf at hc_eq ⊢
          omega
        have hpos : 0 < (3 * a').natAbs + (3 * b').natAbs := by
          by_contra hle
          exact hab0 ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
        have hmul_abs : (3 * a').natAbs + (3 * b').natAbs = 3 * (a'.natAbs + b'.natAbs) := by
          rw [Int.natAbs_mul, Int.natAbs_mul]
          change 3 * a'.natAbs + 3 * b'.natAbs = 3 * (a'.natAbs + b'.natAbs)
          ring
        rcases ih a' b' c' d' (by omega) hdesc with ⟨rfl, rfl⟩
        exact ⟨by simp, by simp⟩

private theorem rat_norm_obstruction_mod_three {u₁ v₁ u₂ v₂ : ℚ}
    (h : u₂ ^ 2 + v₂ ^ 2 = 3 * (u₁ ^ 2 + v₁ ^ 2)) : u₂ = 0 ∧ v₂ = 0 := by
  let D : ℕ := u₁.den * v₁.den * u₂.den * v₂.den
  have hD_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos u₁.den_pos v₁.den_pos) u₂.den_pos) v₂.den_pos).ne'
  let A : ℤ := u₂.num * (u₁.den * v₁.den * v₂.den : ℕ)
  let B : ℤ := v₂.num * (u₁.den * v₁.den * u₂.den : ℕ)
  let C : ℤ := u₁.num * (v₁.den * u₂.den * v₂.den : ℕ)
  let E : ℤ := v₁.num * (u₁.den * u₂.den * v₂.den : ℕ)
  have hA : (A : ℚ) = u₂ * D := by
    simp only [A, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  have hB : (B : ℚ) = v₂ * D := by
    simp only [B, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  have hC : (C : ℚ) = u₁ * D := by
    simp only [C, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  have hE : (E : ℚ) = v₁ * D := by
    simp only [E, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  have hint_q : ((A ^ 2 + B ^ 2 : ℤ) : ℚ) = ((3 * (C ^ 2 + E ^ 2) : ℤ) : ℚ) := by
    push_cast
    rw [hA, hB, hC, hE]
    calc (u₂ * D) ^ 2 + (v₂ * D) ^ 2 = (u₂ ^ 2 + v₂ ^ 2) * (D : ℚ) ^ 2 := by ring
      _ = 3 * (u₁ ^ 2 + v₁ ^ 2) * (D : ℚ) ^ 2 := by rw [h]
      _ = 3 * ((u₁ * D) ^ 2 + (v₁ * D) ^ 2) := by ring
  rcases int_sq_add_sq_eq_three_mul (A.natAbs + B.natAbs) A B C E le_rfl
    (Int.cast_injective hint_q) with ⟨hA0, hB0⟩
  exact ⟨(mul_eq_zero.mp (by simpa [hA] using congrArg (Int.cast : ℤ → ℚ) hA0)).resolve_right hD_q,
    (mul_eq_zero.mp (by simpa [hB] using congrArg (Int.cast : ℤ → ℚ) hB0)).resolve_right hD_q⟩

/-- **Rational-versus-stable conjugacy splitting in $\mathrm{GSp}_4(\mathbb{Q})$**: the elliptic
elements at $\lambda = 1$ and $\lambda = 3 \notin \mathrm{Nm}_{\mathbb{Q}(i)/\mathbb{Q}}$ share
similitude $65$ and trace $30$, yet no $g \in \mathrm{GSp}_4(\mathbb{Q})$ conjugates them. -/
theorem ellipticClass65_not_rationally_conjugate :
    let γ₁ := ellipticSplitMatrix (8 : ℚ) 1 7 4 (-1) 1 1
    let γ₃ := ellipticSplitMatrix (8 : ℚ) 1 7 4 (-1) 3 (1 / 3)
    IsSymplecticSimilitude γ₁ 65 ∧ IsSymplecticSimilitude γ₃ 65 ∧
      ∀ (g : Matrix (Fin 4) (Fin 4) ℚ) (μ : ℚ),
        μ ≠ 0 → IsSymplecticSimilitude g μ → g * γ₁ ≠ γ₃ * g := by
  intro γ₁ γ₃
  have hb := (isSymplecticSimilitude_ellipticSplitMatrix
    (x₁ := (8 : ℚ)) (y₁ := 1) (x₂ := 7) (y₂ := 4) (d := -1) (lam := 1) (lamInv := 1) (c := 65)
    (by norm_num) (by norm_num) (by norm_num)).1
  have ht := (isSymplecticSimilitude_ellipticSplitMatrix
    (x₁ := (8 : ℚ)) (y₁ := 1) (x₂ := 7) (y₂ := 4) (d := -1) (lam := 3) (lamInv := 1 / 3) (c := 65)
    (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨hb, ht, fun g μ hμ hsym hconj ↦ ?_⟩
  rw [IsSymplecticSimilitude] at hsym
  have hentry (i j : Fin 4) : (g * γ₁) i j = (γ₃ * g) i j := congrFun (congrFun hconj i) j
  have ⟨e01, e03, e21, e23, e10, e12, e30, e32, e11, e13, e00, e02⟩ :
      (g * γ₁) 0 1 = (γ₃ * g) 0 1 ∧ (g * γ₁) 0 3 = (γ₃ * g) 0 3 ∧
      (g * γ₁) 2 1 = (γ₃ * g) 2 1 ∧ (g * γ₁) 2 3 = (γ₃ * g) 2 3 ∧
      (g * γ₁) 1 0 = (γ₃ * g) 1 0 ∧ (g * γ₁) 1 2 = (γ₃ * g) 1 2 ∧
      (g * γ₁) 3 0 = (γ₃ * g) 3 0 ∧ (g * γ₁) 3 2 = (γ₃ * g) 3 2 ∧
      (g * γ₁) 1 1 = (γ₃ * g) 1 1 ∧ (g * γ₁) 1 3 = (γ₃ * g) 1 3 ∧
      (g * γ₁) 0 0 = (γ₃ * g) 0 0 ∧ (g * γ₁) 0 2 = (γ₃ * g) 0 2 :=
    ⟨hentry 0 1, hentry 0 3, hentry 2 1, hentry 2 3, hentry 1 0, hentry 1 2,
     hentry 3 0, hentry 3 2, hentry 1 1, hentry 1 3, hentry 0 0, hentry 0 2⟩
  simp only [γ₁, γ₃, Matrix.mul_apply, Fin.sum_univ_four, ellipticSplitMatrix, embedEndoPair,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at e01 e03 e21 e23 e10 e12 e30 e32 e11 e13 e00 e02
  have ⟨hg01, hg03, hg21, hg23, hg10, hg30⟩ :
      g 0 1 = 0 ∧ g 0 3 = 0 ∧ g 2 1 = 0 ∧ g 2 3 = 0 ∧ g 1 0 = 0 ∧ g 3 0 = 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hs02 := congrFun (congrFun hsym 0) 2
  have hs13 := congrFun (congrFun hsym 1) 3
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, symplecticForm4,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.smul_apply, smul_eq_mul, hg01, hg03, hg21, hg23, hg10, hg30] at hs02 hs13
  have ⟨hplane1, hplane2, hu2, hv2, hu1, hv1⟩ :
      g 0 0 * g 2 2 - g 2 0 * g 0 2 = μ ∧ g 1 1 * g 3 3 - g 3 1 * g 1 3 = μ ∧
      g 3 3 = g 1 1 ∧ g 1 3 = -g 3 1 ∧ g 0 0 = 3 * g 2 2 ∧ g 0 2 = -(3 * g 2 0) :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hp1 : 3 * ((g 2 2) ^ 2 + (g 2 0) ^ 2) = μ := by
    rw [← hplane1, hu1, hv1]
    ring
  have hp2 : (g 1 1) ^ 2 + (g 3 1) ^ 2 = μ := by
    rw [← hplane2, hu2, hv2]
    ring
  rcases rat_norm_obstruction_mod_three (hp2.trans hp1.symm) with ⟨hg11, hg31⟩
  apply hμ
  rw [← hp2, hg11, hg31]
  ring

/-- **Obstruction (c) — Omitting the Kottwitz–Shelstad sign factor**: an unsigned transfer kernel
annihilates $f = \delta_{(\gamma, 0)} - \delta_{(\gamma, 1)}$ and breaks Chan–Gan's identity. -/
theorem obstruction_unsignedTransfer_breaks_chanGan :
    let Δu : SymplecticTorusPoint ℚ × ZMod 2 → SymplecticTorusPoint ℚ →₀ ℚ := fun p ↦
      Finsupp.single p.1 1 + Finsupp.single (actWeylGSp4 .sInv1 p.1) 1
    let f : (SymplecticTorusPoint ℚ × ZMod 2) →₀ ℚ :=
      Finsupp.single (torusPointPrime5, 0) 1 - Finsupp.single (torusPointPrime5, 1) 1
    endoTransferMap Δu f = 0 ∧
      charTrace yoshidaPacketPrime5.charPlus f - charTrace yoshidaPacketPrime5.charMinus f ≠
        charTrace (fun t : SymplecticTorusPoint ℚ ↦ 2 * (5 * gsoPlaneTrace t))
          (endoTransferMap Δu f) := by
  intro Δu f
  have hf0 : endoTransferMap Δu f = 0 := by simp [f, Δu, endoTransferMap]
  refine ⟨hf0, ?_⟩
  rw [hf0, map_zero]
  intro hzero
  simp only [f, map_sub, charTrace, Finsupp.linearCombination_single, one_smul] at hzero
  norm_num [yoshidaPacketPrime5, buildYoshidaPacket, torusPointPrime5, actWeylGSp4,
    gsoPlaneTrace] at hzero

/-- **Obstruction (d) — Colliding singular torus parameters**: when $a = b$ or $a b = c$,
`weylDiscGSp4` vanishes, while $a^2 = c = 4$ gives $D_{\mathrm{GSO}} \neq 0$ and
$D_{\mathrm{GSp}_4} = 0$. -/
theorem obstruction_collidingTorus_discriminant_vanishes :
    weylDiscGSp4 ({ a := 2, b := 2, d₁ := 5 / 2, d₂ := 5 / 2, c := 5 } : SymplecticTorusPoint ℚ)
        = 0 ∧
      weylDiscGSp4 ({ a := 1, b := 5, d₁ := 5, d₂ := 1, c := 5 } : SymplecticTorusPoint ℚ) = 0 ∧
      weylDiscGSO ({ a := 2, b := 3, d₁ := 2, d₂ := 4 / 3, c := 4 } : SymplecticTorusPoint ℚ)
        ≠ 0 ∧
      weylDiscGSp4 ({ a := 2, b := 3, d₁ := 2, d₂ := 4 / 3, c := 4 } : SymplecticTorusPoint ℚ)
        = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [weylDiscGSp4, weylDiscGSO]
  · norm_num [weylDiscGSp4, weylDiscGSO]
  · norm_num [weylDiscGSO]
  · norm_num [weylDiscGSp4, longRootProd]

end SharpnessCounterexamples

end NumberTheory.Automorphic.EndoTraceRelat4
