module

public import PaperLib.Algebra.KTheory.OddWallGroup
public import TauCeti.LinearAlgebra.IntegralLattice.Milgram
import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm
import PaperLib.NumberTheory.QuadraticForm.Meyer
import TauCeti.LinearAlgebra.IntegralLattice.Examples
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isometry
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.SmallRankUnimodular
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic

/-!
# Arf Invariant on $L_2(\mathbb{Z})$ and Even-Signature Isomorphism on $L_0(\mathbb{Z})$

Following C. T. C. Wall (*Surgery on Compact Manifolds*, 1970; 2nd ed., AMS, 1999, Theorem 5.4),
C. Arf (*J. Reine Angew. Math.* 183 (1941), 148–167), and J. Milnor & D. Husemoller (*Symmetric
Bilinear Forms*, Springer, 1973, Chapter II, Theorems 5.1 & 5.3), this module proves:
1. **Arf invariant and $L_2^h(\mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$**: `arfPlaneF2`,
   `arfPlaneInt`, `arfInvariant`, `l0SkewF2EquivZMod2`, and `l2IntEquivZMod2`.
2. **Even unimodular signature divisibility by $8$, $E_8$, and $L_0^h(\mathbb{Z}) \cong
   \mathbb{Z}$**: `evenUnimodular_signature_dvd_eight`, `e8QuadraticSpace`, `l0IntEquivInt`, and
   `l2AndL0IntEquiv`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace SurgeryLGroup

universe u

private theorem qf_orthSum_psi {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P Q : QuadraticFormSpace I) :
    (P.orthSum Q).psi =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.psi 0 0 Q.psi) := rfl
private theorem qf_zero_psi {R : Type u} [Ring R] (I : RingWithInvolution R) :
    (QuadraticFormSpace.zero I).psi = 0 := rfl
@[simp] private theorem commPlus_sigma {R : Type u} [CommRing R] (x : R) :
    (RingWithInvolution.commPlus R).sigma x = x := rfl
@[simp] private theorem commMinus_sigma {R : Type u} [CommRing R] (x : R) :
    (RingWithInvolution.commMinus R).sigma x = x := rfl
private theorem epsDual_commPlus_apply {R : Type u} [CommRing R] {m : Type*}
    (M : Matrix m m R) (i j : m) : epsDual (.commPlus R) M i j = M j i := by
  change (1 : R) * M j i = M j i; exact one_mul _
private theorem epsDual_commMinus_apply {R : Type u} [CommRing R] {m : Type*}
    (M : Matrix m m R) (i j : m) : epsDual (.commMinus R) M i j = -M j i := by
  change (-(1 : R)) * M j i = -M j i; simp
private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private def permQuadIso {R : Type u} [CommRing R] {P Q : QuadraticFormSpace (.commPlus R)}
    (σ : Fin P.rank ≃ Fin Q.rank) (hpsi : P.psi.submatrix σ.symm σ.symm = Q.psi) :
    P.Isometry Q :=
  ⟨(1 : Matrix (Fin P.rank) (Fin P.rank) R).submatrix id σ.symm,
   (1 : Matrix (Fin P.rank) (Fin P.rank) R).submatrix σ.symm id, 0,
    by rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]; rfl,
    by
      change ((1 : Matrix (Fin P.rank) (Fin P.rank) R) * 1).submatrix σ.symm σ.symm = 1
      rw [Matrix.mul_one]; ext i j; simp [Matrix.one_apply],
    by
      have htr : invConj (.commPlus R)
          ((1 : Matrix (Fin P.rank) (Fin P.rank) R).submatrix id σ.symm) =
          (1 : Matrix (Fin P.rank) (Fin P.rank) R).submatrix σ.symm id := by
        ext i j; simp [invConj_apply, Matrix.one_apply, eq_comm]
      rw [epsDual_zero, sub_self, add_zero, htr]
      change ((1 : Matrix (Fin P.rank) (Fin P.rank) R) * P.psi * 1).submatrix σ.symm σ.symm = Q.psi
      rw [Matrix.one_mul, Matrix.mul_one]; exact hpsi⟩

private def quadraticHyperbolicAddIso {R : Type u} [CommRing R] (a b : ℕ) :
    (quadraticHyperbolic (.commPlus R) (a + b)).Isometry
      ((quadraticHyperbolic (.commPlus R) a).orthSum
        (quadraticHyperbolic (.commPlus R) b)) := by
  let eSrc : (Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin b) ≃ Fin ((a + b) + (a + b)) :=
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
  let eDst : (Fin a ⊕ Fin a) ⊕ (Fin b ⊕ Fin b) ≃ Fin ((a + a) + (b + b)) :=
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
  refine permQuadIso (eSrc.symm.trans ((Equiv.sumSumSumComm _ _ _ _).trans eDst)) ?_
  rw [qf_orthSum_psi, quadraticHyperbolic_psi, quadraticHyperbolic_psi, quadraticHyperbolic_psi]
  ext i j; obtain ⟨x, rfl⟩ := eDst.surjective i; obtain ⟨y, rfl⟩ := eDst.surjective j
  simp only [eSrc, eDst, Equiv.trans_apply, Equiv.symm_trans_apply, Matrix.submatrix_apply,
    Matrix.reindex_apply, Equiv.symm_apply_apply, Equiv.symm_symm]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
      Equiv.sumSumSumComm, Matrix.one_apply]

/-! ### 3. Arf Invariant on $L_0^h(\mathbb{F}_2)$ and $L_2^h(\mathbb{Z}) \cong
  \mathbb{Z}/2\mathbb{Z}$ -/

section ArfInvariant

/-- Non-hyperbolic Arf plane $A_1 = (\mathbb{F}_2^2, [\psi])$ with $\psi = \bigl(\begin{smallmatrix}
1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr)$ and $q(1, 0) = q(0, 1) = q(1, 1) = 1$. -/
def arfPlaneF2 : QuadraticFormSpace (.commPlus (ZMod 2)) where
  rank := 2
  psi := !![1, 1; 0, 1]
  nonsingular := by
    have hdet : (epsSymm (.commPlus (ZMod 2)) !![(1 : ZMod 2), 1; 0, 1]).det = 1 := by
      rw [epsSymm_def, epsDual_def]; decide
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact isUnit_one

/-- Integral lift $A_1^{\mathbb{Z}} = (\mathbb{Z}^2, [\psi])$ in $L_2^h(\mathbb{Z}) =
L_0^h(\mathbb{Z}, \mathrm{id}, -1)$ with $\psi = \bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 1
\end{smallmatrix}\bigr)$ and $\psi - \psi^\top = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0
\end{smallmatrix}\bigr)$. -/
def arfPlaneInt : QuadraticFormSpace (.commMinus ℤ) where
  rank := 2
  psi := !![1, 1; 0, 1]
  nonsingular := by
    have hdet : (epsSymm (.commMinus ℤ) !![(1 : ℤ), 1; 0, 1]).det = 1 := by
      rw [epsSymm_def, epsDual_def]; decide
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact isUnit_one

private def gaussSumF2 (F : QuadraticFormSpace (.commPlus (ZMod 2))) : ℤ :=
  ∑ x : Fin F.rank → ZMod 2, if dotProduct x (F.psi.mulVec x) = 0 then (1 : ℤ) else -1

private theorem gaussSumF2_congr {F₁ F₂ : QuadraticFormSpace (.commPlus (ZMod 2))}
    (e : F₁.Isometry F₂) : gaussSumF2 F₁ = gaussSumF2 F₂ := by
  let ev : (Fin F₂.rank → ZMod 2) ≃ (Fin F₁.rank → ZMod 2) :=
    { toFun := fun x ↦ e.hom.mulVec x
      invFun := fun y ↦ e.inv.mulVec y
      left_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_mulVec, e.inv_mul_hom, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, e.hom_mul_inv, Matrix.one_mulVec] }
  dsimp only [gaussSumF2]; rw [← ev.sum_comp]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinv : invConj (.commPlus (ZMod 2)) e.hom = e.hom.transpose := by ext; rfl
  have hq : dotProduct (e.hom.mulVec x) (F₁.psi.mulVec (e.hom.mulVec x)) =
      dotProduct x (F₂.psi.mulVec x) := by
    have h1 : dotProduct (e.hom.mulVec x) (F₁.psi.mulVec (e.hom.mulVec x)) =
        dotProduct x ((invConj (.commPlus (ZMod 2)) e.hom * F₁.psi * e.hom).mulVec x) := by
      rw [hinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec x e.hom.transpose, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    have hskew : dotProduct x ((e.skew - epsDual (.commPlus (ZMod 2)) e.skew).mulVec x) = 0 := by
      have hd : epsDual (.commPlus (ZMod 2)) e.skew = e.skew.transpose := by
        ext i j; simp [epsDual_apply]
      rw [hd, Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec x e.skew.transpose x,
        Matrix.vecMul_transpose, dotProduct_comm (e.skew.mulVec x) x, sub_self]
    rw [h1, e.preserve_psi, Matrix.add_mulVec, dotProduct_add, hskew, add_zero]
  change (if dotProduct (e.hom.mulVec x) (F₁.psi.mulVec (e.hom.mulVec x)) = 0 then (1 : ℤ)
    else -1) = _
  rw [hq]

private theorem gaussSumF2_orthSum (F₁ F₂ : QuadraticFormSpace (.commPlus (ZMod 2))) :
    gaussSumF2 (F₁.orthSum F₂) = gaussSumF2 F₁ * gaussSumF2 F₂ := by
  have hsign (a b : ZMod 2) :
      (if a + b = 0 then (1 : ℤ) else -1) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    fin_cases a <;> fin_cases b <;> decide
  let splitEquiv : ((Fin F₁.rank → ZMod 2) × (Fin F₂.rank → ZMod 2)) ≃
      (Fin (F₁.rank + F₂.rank) → ZMod 2) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm
      invFun := fun f ↦ (f ∘ finSumFinEquiv ∘ Sum.inl, f ∘ finSumFinEquiv ∘ Sum.inr)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext; simp) (by ext; simp)
      right_inv := fun f ↦ by
        ext k; obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective k; rcases a with i | j <;> simp }
  dsimp only [gaussSumF2]
  rw [← splitEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hq : dotProduct (splitEquiv (u, v)) ((F₁.orthSum F₂).psi.mulVec (splitEquiv (u, v))) =
      dotProduct u (F₁.psi.mulVec u) + dotProduct v (F₂.psi.mulVec v) := by
    dsimp [splitEquiv, qf_orthSum_psi, Matrix.reindex, dotProduct, Matrix.mulVec]
    rw [← finSumFinEquiv.sum_comp]
    simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; rw [← finSumFinEquiv.sum_comp]; simp [Fintype.sum_sum_type]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; rw [← finSumFinEquiv.sum_comp]; simp [Fintype.sum_sum_type]
  rw [hq]; exact hsign _ _

private theorem gaussSumF2_hyperbolic_one :
    gaussSumF2 (quadraticHyperbolic (.commPlus (ZMod 2)) 1) = 2 := by
  dsimp [gaussSumF2, quadraticHyperbolic_psi]; decide

private theorem gaussSumF2_arfPlaneF2 : gaussSumF2 arfPlaneF2 = -2 := by
  dsimp [gaussSumF2, arfPlaneF2]; decide

private def modelPlaneInt (r s : ZMod 2) : QuadraticFormSpace (.commMinus ℤ) where
  rank := 2
  psi := !![if r = 0 then 0 else 1, 1; 0, if s = 0 then 0 else 1]
  nonsingular := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (epsSymm (.commMinus ℤ)
        !![if r = 0 then (0 : ℤ) else 1, 1; 0, if s = 0 then 0 else 1]).det = 1 := by
      rw [epsSymm_def, epsDual_def]; fin_cases r <;> fin_cases s <;> decide
    rw [hdet]; exact isUnit_one

private def modelPlaneF2 (r s : ZMod 2) : QuadraticFormSpace (.commPlus (ZMod 2)) where
  rank := 2
  psi := !![r, 1; 0, s]
  nonsingular := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (epsSymm (.commPlus (ZMod 2)) !![r, 1; 0, s]).det = 1 := by
      rw [epsSymm_def, epsDual_def]; fin_cases r <;> fin_cases s <;> decide
    rw [hdet]; exact isUnit_one

private theorem modelPlaneF2_wall_eq (r s : ZMod 2) :
    freeWallOf (modelPlaneF2 r s) =
      if r = 1 ∧ s = 1 then freeWallOf arfPlaneF2 else 0 := by
  rcases zmod2_eq_zero_or_one r with rfl | rfl <;> rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    split_ifs with hc
  · exact absurd hc (by decide)
  · have hiso : (modelPlaneF2 0 0).Isometry (quadraticHyperbolic (.commPlus (ZMod 2)) 1) :=
      ⟨!![1, 0; 0, 1], !![1, 0; 0, 1], !![0, 0; 0, 0], by decide, by decide, by
        rw [epsDual_def]; dsimp [modelPlaneF2, quadraticHyperbolic_psi]; decide⟩
    rw [freeWallOf_congr hiso, freeWallOf_hyperbolic]
  · exact absurd hc (by decide)
  · have hiso : (modelPlaneF2 0 1).Isometry (quadraticHyperbolic (.commPlus (ZMod 2)) 1) :=
      ⟨!![1, 1; 0, 1], !![1, 1; 0, 1], !![0, 0; 0, 0], by decide, by decide, by
        rw [epsDual_def]; dsimp [modelPlaneF2, quadraticHyperbolic_psi]; decide⟩
    rw [freeWallOf_congr hiso, freeWallOf_hyperbolic]
  · exact absurd hc (by decide)
  · have hiso : (modelPlaneF2 1 0).Isometry (quadraticHyperbolic (.commPlus (ZMod 2)) 1) :=
      ⟨!![1, 0; 1, 1], !![1, 0; 1, 1], !![0, 0; 0, 0], by decide, by decide, by
        rw [epsDual_def]; dsimp [modelPlaneF2, quadraticHyperbolic_psi]; decide⟩
    rw [freeWallOf_congr hiso, freeWallOf_hyperbolic]
  · rfl
  · exact absurd ⟨rfl, rfl⟩ hc

private theorem modelPlaneInt_wall_eq (r s : ZMod 2) :
    freeWallOf (modelPlaneInt r s) =
      if r = 1 ∧ s = 1 then freeWallOf arfPlaneInt else 0 := by
  rcases zmod2_eq_zero_or_one r with rfl | rfl <;> rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
    split_ifs with hc
  · exact absurd hc (by decide)
  · have hiso : (modelPlaneInt 0 0).Isometry (quadraticHyperbolic (.commMinus ℤ) 1) :=
      ⟨!![1, 0; 0, 1], !![1, 0; 0, 1], !![0, 0; 0, 0], by decide, by decide, by
        rw [epsDual_def]; dsimp [modelPlaneInt, quadraticHyperbolic_psi]; decide⟩
    rw [freeWallOf_congr hiso, freeWallOf_hyperbolic]
  · exact absurd hc (by decide)
  · have hiso : (modelPlaneInt 0 1).Isometry (quadraticHyperbolic (.commMinus ℤ) 1) :=
      ⟨!![1, -1; 0, 1], !![1, 1; 0, 1], !![0, 0; 0, 0], by decide, by decide, by
        rw [epsDual_def]; dsimp [modelPlaneInt, quadraticHyperbolic_psi]; decide⟩
    rw [freeWallOf_congr hiso, freeWallOf_hyperbolic]
  · exact absurd hc (by decide)
  · have hiso : (modelPlaneInt 1 0).Isometry (quadraticHyperbolic (.commMinus ℤ) 1) :=
      ⟨!![1, 0; -1, 1], !![1, 0; 1, 1], !![0, 0; 0, 0], by decide, by decide, by
        rw [epsDual_def]; dsimp [modelPlaneInt, quadraticHyperbolic_psi]; decide⟩
    rw [freeWallOf_congr hiso, freeWallOf_hyperbolic]
  · rfl
  · exact absurd ⟨rfl, rfl⟩ hc

private theorem arfPlaneInt_two_torsion :
    freeWallOf arfPlaneInt + freeWallOf arfPlaneInt = 0 := by
  rw [← freeWallOf_orthSum]
  have hiso : (arfPlaneInt.orthSum arfPlaneInt).Isometry
      (quadraticHyperbolic (.commMinus ℤ) 2) :=
    ⟨!![1, 0, -1, -1; 0, 1, 0, -1; 1, 0, -1, 0; 0, -1, 1, 1],
     !![0, 1, 1, 1; -1, 1, 1, 0; 0, 1, 0, 1; -1, 0, 1, 0],
     !![1, 0, -2, -1; 0, 1, -1, -3; 0, 0, 1, 2; 0, 0, 0, 2],
     by decide, by decide,
     by rw [epsDual_def]; dsimp [arfPlaneInt, qf_orthSum_psi, quadraticHyperbolic_psi]; decide⟩
  rw [freeWallOf_congr hiso, freeWallOf_hyperbolic]

private theorem arfPlaneF2_two_torsion :
    freeWallOf arfPlaneF2 + freeWallOf arfPlaneF2 = 0 := by
  rw [← freeWallOf_orthSum]
  have hiso : (arfPlaneF2.orthSum arfPlaneF2).Isometry
      (quadraticHyperbolic (.commPlus (ZMod 2)) 2) :=
    ⟨!![1, 0, 1, 1; 0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 1, 1],
     !![0, 1, 1, 1; 1, 1, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0],
     !![1, 0, 0, 1; 0, 1, 1, 1; 0, 0, 1, 0; 0, 0, 0, 0],
     by decide, by decide,
     by rw [epsDual_def]; dsimp [arfPlaneF2, qf_orthSum_psi, quadraticHyperbolic_psi]; decide⟩
  rw [freeWallOf_congr hiso, freeWallOf_hyperbolic]

private def iterPlaneSum {R : Type u} [Ring R] (I : RingWithInvolution R) :
    ∀ g : ℕ, (Fin g → QuadraticFormSpace I) → QuadraticFormSpace I
  | 0, _ => QuadraticFormSpace.zero I
  | g + 1, P => (P 0).orthSum (iterPlaneSum I g (fun i ↦ P i.succ))
private def diagSymplecticSpaceF2 (g : ℕ) (r s : Fin g → ZMod 2) :
    QuadraticFormSpace (.commPlus (ZMod 2)) :=
  iterPlaneSum (.commPlus (ZMod 2)) g (fun i ↦ modelPlaneF2 (r i) (s i))
private def diagSymplecticSpaceInt (g : ℕ) (r s : Fin g → ZMod 2) :
    QuadraticFormSpace (.commMinus ℤ) :=
  iterPlaneSum (.commMinus ℤ) g (fun i ↦ modelPlaneInt (r i) (s i))

private def pairShuffleStep (g : ℕ) : Fin (g + 1) ⊕ Fin (g + 1) ≃ Fin 2 ⊕ (Fin g ⊕ Fin g) where
  toFun x := match x with
    | Sum.inl i => Fin.cases (Sum.inl 0) (fun j ↦ Sum.inr (Sum.inl j)) i
    | Sum.inr i => Fin.cases (Sum.inl 1) (fun j ↦ Sum.inr (Sum.inr j)) i
  invFun y := match y with
    | Sum.inl a => if a = 0 then Sum.inl 0 else Sum.inr 0
    | Sum.inr (Sum.inl j) => Sum.inl j.succ
    | Sum.inr (Sum.inr j) => Sum.inr j.succ
  left_inv x := by rcases x with i | i <;> cases i using Fin.cases <;> simp
  right_inv y := by rcases y with a | (j | j) <;> [fin_cases a <;> rfl; simp; simp]
private def pairShuffleEquiv {R : Type u} [Ring R] {I : RingWithInvolution R} :
    ∀ (g : ℕ) (P : Fin g → QuadraticFormSpace I), (∀ i, (P i).rank = 2) →
      Fin g ⊕ Fin g ≃ Fin (iterPlaneSum I g P).rank
  | 0, _, _ => ⟨fun x ↦ x.elim Fin.elim0 Fin.elim0, fun y ↦ y.elim0,
      fun x ↦ x.elim Fin.elim0 Fin.elim0, fun y ↦ y.elim0⟩
  | g + 1, P, hP =>
    (pairShuffleStep g).trans
      ((Equiv.sumCongr (finCongr (hP 0).symm)
        (pairShuffleEquiv g (fun i ↦ P i.succ) (fun i ↦ hP i.succ))).trans finSumFinEquiv)
private def blockDiagSympMatF2 (g : ℕ) (r s : Fin g → ZMod 2) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod 2) :=
  Matrix.fromBlocks (Matrix.diagonal r) 1 0 (Matrix.diagonal s)
private def blockDiagSympMatInt (g : ℕ) (r s : Fin g → ZMod 2) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  Matrix.fromBlocks (Matrix.diagonal fun i ↦ if r i = 0 then 0 else 1) 1 0
    (Matrix.diagonal fun i ↦ if s i = 0 then 0 else 1)
@[simp] private theorem zero_ne_fin_succ {g : ℕ} (k : Fin g) : (0 : Fin (g + 1)) ≠ k.succ :=
  (Fin.succ_ne_zero k).symm
private theorem submatrix_diagSymplecticSpaceF2 :
    ∀ (g : ℕ) (r s : Fin g → ZMod 2),
      (diagSymplecticSpaceF2 g r s).psi.submatrix
        (pairShuffleEquiv g (fun i ↦ modelPlaneF2 (r i) (s i)) (fun _ ↦ rfl))
        (pairShuffleEquiv g (fun i ↦ modelPlaneF2 (r i) (s i)) (fun _ ↦ rfl)) =
        blockDiagSympMatF2 g r s
  | 0, _, _ => by ext (i | i) <;> exact i.elim0
  | g + 1, r, s => by
    have ih := submatrix_diagSymplecticSpaceF2 g (fun i ↦ r i.succ) (fun i ↦ s i.succ)
    have h (u v : Fin g ⊕ Fin g) :
        (iterPlaneSum (.commPlus (ZMod 2)) g (fun i ↦ modelPlaneF2 (r i.succ) (s i.succ))).psi
          (pairShuffleEquiv g (fun i ↦ modelPlaneF2 (r i.succ) (s i.succ)) (fun _ ↦ rfl) u)
          (pairShuffleEquiv g (fun i ↦ modelPlaneF2 (r i.succ) (s i.succ)) (fun _ ↦ rfl) v) =
        blockDiagSympMatF2 g (fun i ↦ r i.succ) (fun i ↦ s i.succ) u v :=
      congrArg (fun M ↦ M u v) ih
    let τ := Equiv.sumCongr (Equiv.refl (Fin 2))
      (pairShuffleEquiv g (fun i ↦ modelPlaneF2 (r i.succ) (s i.succ)) (fun _ ↦ rfl))
    ext x y; change Matrix.fromBlocks (!![r 0, 1; 0, s 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0
        (iterPlaneSum (.commPlus (ZMod 2)) g (fun i ↦ modelPlaneF2 (r i.succ) (s i.succ))).psi
        (finSumFinEquiv.symm (finSumFinEquiv (τ (pairShuffleStep g x))))
        (finSumFinEquiv.symm (finSumFinEquiv (τ (pairShuffleStep g y)))) =
      blockDiagSympMatF2 (g + 1) r s x y
    rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
    rcases x with i | i <;> rcases y with j | j <;>
      cases i using Fin.cases <;> cases j using Fin.cases
    all_goals
      dsimp [τ, blockDiagSympMatF2, Matrix.diagonal]
      simp [pairShuffleStep, Matrix.one_apply, h, blockDiagSympMatF2, Matrix.diagonal]
private theorem submatrix_diagSymplecticSpaceInt :
    ∀ (g : ℕ) (r s : Fin g → ZMod 2),
      (diagSymplecticSpaceInt g r s).psi.submatrix
        (pairShuffleEquiv g (fun i ↦ modelPlaneInt (r i) (s i)) (fun _ ↦ rfl))
        (pairShuffleEquiv g (fun i ↦ modelPlaneInt (r i) (s i)) (fun _ ↦ rfl)) =
        blockDiagSympMatInt g r s
  | 0, _, _ => by ext (i | i) <;> exact i.elim0
  | g + 1, r, s => by
    have ih := submatrix_diagSymplecticSpaceInt g (fun i ↦ r i.succ) (fun i ↦ s i.succ)
    have h (u v : Fin g ⊕ Fin g) :
        (iterPlaneSum (.commMinus ℤ) g (fun i ↦ modelPlaneInt (r i.succ) (s i.succ))).psi
          (pairShuffleEquiv g (fun i ↦ modelPlaneInt (r i.succ) (s i.succ)) (fun _ ↦ rfl) u)
          (pairShuffleEquiv g (fun i ↦ modelPlaneInt (r i.succ) (s i.succ)) (fun _ ↦ rfl) v) =
        blockDiagSympMatInt g (fun i ↦ r i.succ) (fun i ↦ s i.succ) u v :=
      congrArg (fun M ↦ M u v) ih
    let τ := Equiv.sumCongr (Equiv.refl (Fin 2))
      (pairShuffleEquiv g (fun i ↦ modelPlaneInt (r i.succ) (s i.succ)) (fun _ ↦ rfl))
    ext x y; change Matrix.fromBlocks
        (!![if r 0 = 0 then 0 else 1, 1; 0, if s 0 = 0 then 0 else 1] : Matrix (Fin 2) (Fin 2) ℤ)
        0 0 (iterPlaneSum (.commMinus ℤ) g (fun i ↦ modelPlaneInt (r i.succ) (s i.succ))).psi
        (finSumFinEquiv.symm (finSumFinEquiv (τ (pairShuffleStep g x))))
        (finSumFinEquiv.symm (finSumFinEquiv (τ (pairShuffleStep g y)))) =
      blockDiagSympMatInt (g + 1) r s x y
    rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
    rcases x with i | i <;> rcases y with j | j <;>
      cases i using Fin.cases <;> cases j using Fin.cases
    all_goals
      dsimp [τ, blockDiagSympMatInt, Matrix.diagonal]
      simp [pairShuffleStep, Matrix.one_apply, h, blockDiagSympMatInt, Matrix.diagonal]
private theorem toMatrix_toBilin' {S : Type*} [CommRing S] {n : ℕ} (A : Matrix (Fin n) (Fin n) S) :
    LinearMap.BilinForm.toMatrix (Pi.basisFun S (Fin n)) A.toBilin' = A := by
  ext i j; simp [LinearMap.BilinForm.toMatrix_apply, Matrix.toBilin'_apply']
private def basisHomMat {S : Type*} [CommRing S] {n g : ℕ}
    (b : Module.Basis (Fin g ⊕ Fin g) S (Fin n → S)) : Matrix (Fin n) (Fin g ⊕ Fin g) S :=
  Matrix.of fun i k ↦ b k i
private def basisInvMat {S : Type*} [CommRing S] {n g : ℕ}
    (b : Module.Basis (Fin g ⊕ Fin g) S (Fin n → S)) : Matrix (Fin g ⊕ Fin g) (Fin n) S :=
  Matrix.of fun k i ↦ b.repr (Pi.single i 1) k

private theorem basisChangeMatrices {S : Type*} [CommRing S] {n g : ℕ}
    (b : Module.Basis (Fin g ⊕ Fin g) S (Fin n → S))
    (A : Matrix (Fin n) (Fin n) S) :
    basisHomMat b * basisInvMat b = 1 ∧ basisInvMat b * basisHomMat b = 1 ∧
      ∀ k l, ((basisHomMat b).transpose * A * basisHomMat b) k l = A.toBilin' (b k) (b l) := by
  have hUk (x : Fin g ⊕ Fin g) : (basisHomMat b).mulVec (Pi.single x 1) = b x := by
    ext i; simp [basisHomMat, Matrix.mulVec, dotProduct_single]
  refine ⟨?_, ?_, fun k l ↦ ?_⟩
  · apply Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hVj : (basisInvMat b).mulVec (Pi.single j 1) = fun k ↦ b.repr (Pi.single j 1) k := by
      ext k; simp [basisInvMat, Matrix.mulVec, dotProduct_single]
    rw [hVj]; ext i; simp only [basisHomMat, Matrix.of_apply, Matrix.mulVec, dotProduct]
    have hsum := congrFun (b.sum_repr (Pi.single j (1 : S))) i
    rw [Fintype.sum_apply] at hsum
    simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using hsum
  · apply Matrix.ext_of_mulVec_single fun k ↦ ?_
    rw [← Matrix.mulVec_mulVec, hUk, Matrix.one_mulVec]; ext l
    have hv : b k = ∑ i, b k i • Pi.single i (1 : S) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    let evalRepr : (Fin n → S) →ₗ[S] S := (Finsupp.lapply l).comp b.repr.toLinearMap
    have hrepr := congrArg evalRepr hv
    rw [map_sum] at hrepr
    simp only [evalRepr, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
      map_smul, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at hrepr
    rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ i, basisInvMat b l i * b k i = ∑ i, b k i * (b.repr (Pi.single i 1)) l :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum, ← hrepr, Pi.single_apply]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]
  · calc ((basisHomMat b).transpose * A * basisHomMat b) k l
      _ = dotProduct (Pi.single k 1)
            (((basisHomMat b).transpose * A * basisHomMat b).mulVec (Pi.single l 1)) := by
          rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]; rfl
      _ = dotProduct (b k) (A.mulVec (b l)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, hUk, ← Matrix.mulVec_mulVec, hUk]
      _ = A.toBilin' (b k) (b l) := by simp [Matrix.toBilin'_apply']

private theorem decompose_f2_quadratic (F : QuadraticFormSpace (.commPlus (ZMod 2))) :
    ∃ (g : ℕ) (r s : Fin g → ZMod 2),
      Nonempty (F.Isometry (diagSymplecticSpaceF2 g r s)) := by
  let B : LinearMap.BilinForm (ZMod 2) (Fin F.rank → ZMod 2) :=
    (epsSymm (.commPlus (ZMod 2)) F.psi).toBilin'
  have hAlt : B.IsAlt := fun v ↦ by
    have hs : epsSymm (.commPlus (ZMod 2)) F.psi = F.psi + F.psi.transpose := by
      ext i j; simp [epsSymm_def, epsDual_apply]
    simp only [B, hs, Matrix.toBilin'_apply', Matrix.add_mulVec, dotProduct_add,
      Matrix.dotProduct_mulVec v F.psi.transpose v, Matrix.vecMul_transpose,
      dotProduct_comm (F.psi.mulVec v) v]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [← two_mul, h2, zero_mul]
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdet : IsUnit (LinearMap.BilinForm.toMatrix (Pi.basisFun (ZMod 2) (Fin F.rank)) B).det := by
    rw [toMatrix_toBilin']; exact (Matrix.isUnit_iff_isUnit_det _).mp F.nonsingular
  obtain ⟨g, b, hb⟩ := LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_of_isUnit_det
    (Pi.basisFun (ZMod 2) (Fin F.rank)) hAlt hdet
  let U0 := basisHomMat b; let V0 := basisInvMat b
  obtain ⟨hUV, hVU, hentry⟩ := basisChangeMatrices b (epsSymm (.commPlus (ZMod 2)) F.psi)
  let M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod 2) := U0.transpose * F.psi * U0
  have hM_sym : M + M.transpose = Matrix.fromBlocks 0 1 1 0 := by
    have h1 : M + M.transpose = U0.transpose * epsSymm (.commPlus (ZMod 2)) F.psi * U0 := by
      have hs : epsSymm (.commPlus (ZMod 2)) F.psi = F.psi + F.psi.transpose := by
        ext i j; simp [epsSymm_def, epsDual_apply]
      dsimp [M]; rw [hs, Matrix.mul_add, Matrix.add_mul]
      congr 1; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1]; ext k l
    rw [hentry k l, ← LinearMap.BilinForm.toMatrix_apply b B k l, hb]
    rcases k with k | k <;> rcases l with l | l <;> simp [Matrix.J]
  let r : Fin g → ZMod 2 := fun i ↦ M (Sum.inl i) (Sum.inl i)
  let s : Fin g → ZMod 2 := fun i ↦ M (Sum.inr i) (Sum.inr i)
  let M0 := blockDiagSympMatF2 g r s; let Δ := M - M0
  have hΔ_sym : Δ.transpose = Δ := by
    have hM0 : M0 + M0.transpose = Matrix.fromBlocks 0 1 1 0 := by
      dsimp only [M0, blockDiagSympMatF2]
      rw [Matrix.fromBlocks_transpose, Matrix.diagonal_transpose, Matrix.transpose_one,
        Matrix.transpose_zero, Matrix.diagonal_transpose, Matrix.fromBlocks_add]
      have hdiag (f : Fin g → ZMod 2) : Matrix.diagonal f + Matrix.diagonal f = 0 := by
        ext i j; simp [CharTwo.add_self_eq_zero]
      rw [hdiag r, hdiag s, add_zero, zero_add]
    have hsum : Δ + Δ.transpose = 0 := by
      dsimp [Δ]; rw [Matrix.transpose_sub, sub_add_sub_comm, hM_sym, hM0, sub_self]
    ext k l; exact CharTwo.add_eq_zero.mp (congrArg (fun X ↦ X l k) hsum)
  have hΔ_diag (k : Fin g ⊕ Fin g) : Δ k k = 0 := by
    rcases k with i | i <;> simp [Δ, M0, blockDiagSympMatF2, r, s]
  let S0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod 2) := Matrix.of fun k l ↦
    if finSumFinEquiv k < finSumFinEquiv l then Δ k l else 0
  have hM_eq : M = M0 + (S0 - epsDual (.commPlus (ZMod 2)) S0) := by
    ext k l; rw [Matrix.add_apply, Matrix.sub_apply, epsDual_commPlus_apply]
    by_cases hkl : k = l
    · subst hkl; simp [S0, ← hΔ_diag k, Δ]
    · have hne : finSumFinEquiv k ≠ finSumFinEquiv l := finSumFinEquiv.injective.ne hkl
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnlt : ¬(finSumFinEquiv l < finSumFinEquiv k) := not_lt.mpr (le_of_lt hlt)
        simp [S0, hlt, hnlt, Δ]
      · have hnlt : ¬(finSumFinEquiv k < finSumFinEquiv l) := not_lt.mpr (le_of_lt hgt)
        have hsym_kl : Δ l k = Δ k l := congrArg (fun X ↦ X k l) hΔ_sym
        simp only [S0, Matrix.of_apply, hnlt, hgt, ↓reduceIte, zero_sub]
        rw [hsym_kl, CharTwo.neg_eq]; dsimp only [Δ, Matrix.sub_apply]; abel
  let σ : Fin g ⊕ Fin g ≃ Fin (diagSymplecticSpaceF2 g r s).rank :=
    pairShuffleEquiv g (fun i ↦ modelPlaneF2 (r i) (s i)) (fun _ ↦ rfl)
  have hpsi_sub : (diagSymplecticSpaceF2 g r s).psi.submatrix σ σ = M0 :=
    submatrix_diagSymplecticSpaceF2 g r s
  refine ⟨g, r, s, ⟨{
    hom := U0.submatrix id σ.symm
    inv := V0.submatrix σ.symm id
    skew := S0.submatrix σ.symm σ.symm
    hom_mul_inv := by rw [Matrix.submatrix_mul_equiv, hUV]; rfl
    inv_mul_hom := by
      change (V0 * U0).submatrix σ.symm σ.symm = 1; rw [hVU]; ext i j; simp [Matrix.one_apply]
    preserve_psi := by
      have hinvU : invConj (.commPlus (ZMod 2)) (U0.submatrix id σ.symm) =
          U0.transpose.submatrix σ.symm id := by ext; rfl
      rw [hinvU]; change M.submatrix σ.symm σ.symm = _
      have hpsi_eq : (diagSymplecticSpaceF2 g r s).psi = M0.submatrix σ.symm σ.symm := by
        rw [← hpsi_sub]; ext i j; simp
      have hd : epsDual (.commPlus (ZMod 2)) (S0.submatrix σ.symm σ.symm) =
          (epsDual (.commPlus (ZMod 2)) S0).submatrix σ.symm σ.symm := by
        ext i j; simp [epsDual_apply]
      rw [hM_eq, hpsi_eq, hd]; ext i j; simp }⟩⟩

private theorem decompose_int_skew_quadratic (F : QuadraticFormSpace (.commMinus ℤ)) :
    ∃ (g : ℕ) (r s : Fin g → ZMod 2),
      Nonempty (F.Isometry (diagSymplecticSpaceInt g r s)) := by
  let B : LinearMap.BilinForm ℤ (Fin F.rank → ℤ) :=
    (epsSymm (.commMinus ℤ) F.psi).toBilin'
  have hAlt : B.IsAlt := fun v ↦ by
    have hs : epsSymm (.commMinus ℤ) F.psi = F.psi - F.psi.transpose := by
      ext i j; simp [epsSymm_def, epsDual_apply, sub_eq_add_neg]
    simp [B, hs, Matrix.toBilin'_apply',
      Matrix.dotProduct_mulVec v F.psi.transpose v, Matrix.vecMul_transpose,
      dotProduct_comm (F.psi.mulVec v) v]
  have hdet : IsUnit (LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ (Fin F.rank)) B).det := by
    rw [toMatrix_toBilin']; exact (Matrix.isUnit_iff_isUnit_det _).mp F.nonsingular
  obtain ⟨g, b0, hb0⟩ := LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_of_isUnit_det
    (Pi.basisFun ℤ (Fin F.rank)) hAlt hdet
  let b : Module.Basis (Fin g ⊕ Fin g) ℤ (Fin F.rank → ℤ) :=
    b0.reindex (Equiv.sumComm (Fin g) (Fin g))
  let U0 := basisHomMat b; let V0 := basisInvMat b
  obtain ⟨hUV, hVU, hentry⟩ := basisChangeMatrices b (epsSymm (.commMinus ℤ) F.psi)
  let M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := U0.transpose * F.psi * U0
  have hM_sym : M - M.transpose = Matrix.fromBlocks 0 1 (-1) 0 := by
    have h1 : M - M.transpose = U0.transpose * epsSymm (.commMinus ℤ) F.psi * U0 := by
      have hs : epsSymm (.commMinus ℤ) F.psi = F.psi - F.psi.transpose := by
        ext i j; simp [epsSymm_def, epsDual_apply, sub_eq_add_neg]
      dsimp [M]; rw [hs, Matrix.mul_sub, Matrix.sub_mul]
      congr 1; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1]; ext k l
    have hb_kl : B (b k) (b l) = (LinearMap.BilinForm.toMatrix b0 B)
        ((Equiv.sumComm (Fin g) (Fin g)) k) ((Equiv.sumComm (Fin g) (Fin g)) l) := by
      simp [b, LinearMap.BilinForm.toMatrix_apply]
    rw [hentry k l, hb_kl, hb0]
    rcases k with k | k <;> rcases l with l | l <;> simp [Matrix.J]
  let r : Fin g → ZMod 2 := fun i ↦ if M (Sum.inl i) (Sum.inl i) % 2 = 0 then 0 else 1
  let s : Fin g → ZMod 2 := fun i ↦ if M (Sum.inr i) (Sum.inr i) % 2 = 0 then 0 else 1
  let M0 := blockDiagSympMatInt g r s; let Δ := M - M0
  have hΔ_sym : Δ.transpose = Δ := by
    have hM0 : M0 - M0.transpose = Matrix.fromBlocks 0 1 (-1) 0 := by
      dsimp only [M0, blockDiagSympMatInt]
      rw [Matrix.fromBlocks_transpose, Matrix.diagonal_transpose, Matrix.transpose_one,
        Matrix.transpose_zero, Matrix.diagonal_transpose]
      ext (i | i) (j | j) <;> simp
    have hdiff : Δ - Δ.transpose = 0 := by
      dsimp [Δ]; rw [Matrix.transpose_sub, sub_sub_sub_comm, hM_sym, hM0, sub_self]
    exact (sub_eq_zero.mp hdiff).symm
  have hΔ_even (k : Fin g ⊕ Fin g) : 2 * (Δ k k / 2) = Δ k k := by
    have hmod (z : ℤ) : 2 * ((z - (if (if z % 2 = 0 then (0 : ZMod 2) else 1) = 0
        then (0 : ℤ) else 1)) / 2) =
        z - (if (if z % 2 = 0 then (0 : ZMod 2) else 1) = 0 then (0 : ℤ) else 1) := by
      rcases Int.emod_two_eq_zero_or_one z with h0 | h1
      · simp only [h0, ↓reduceIte, sub_zero]; omega
      · simp only [h1, one_ne_zero, ↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0)]; omega
    rcases k with i | i
    · simpa [Δ, M0, blockDiagSympMatInt, r] using hmod (M (Sum.inl i) (Sum.inl i))
    · simpa [Δ, M0, blockDiagSympMatInt, s] using hmod (M (Sum.inr i) (Sum.inr i))
  let S0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := Matrix.of fun k l ↦
    if k = l then Δ k k / 2 else if finSumFinEquiv k < finSumFinEquiv l then Δ k l else 0
  have hM_eq : M = M0 + (S0 - epsDual (.commMinus ℤ) S0) := by
    ext k l; rw [Matrix.add_apply, Matrix.sub_apply, epsDual_commMinus_apply, sub_neg_eq_add]
    by_cases hkl : k = l
    · subst hkl; simp only [S0, Matrix.of_apply, ↓reduceIte]
      have h2 := hΔ_even k; have hΔk : Δ k k = M k k - M0 k k := rfl; omega
    · have hlk : l ≠ k := Ne.symm hkl
      have hne : finSumFinEquiv k ≠ finSumFinEquiv l := finSumFinEquiv.injective.ne hkl
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnlt : ¬(finSumFinEquiv l < finSumFinEquiv k) := not_lt.mpr (le_of_lt hlt)
        simp [S0, hkl, hlk, hlt, hnlt, Δ]
      · have hnlt : ¬(finSumFinEquiv k < finSumFinEquiv l) := not_lt.mpr (le_of_lt hgt)
        have hsym_kl : Δ l k = Δ k l := congrArg (fun X ↦ X k l) hΔ_sym
        simp only [S0, Matrix.of_apply, hkl, hlk, hnlt, hgt, ↓reduceIte, zero_add]
        rw [hsym_kl]; dsimp only [Δ, Matrix.sub_apply]; omega
  let σ : Fin g ⊕ Fin g ≃ Fin (diagSymplecticSpaceInt g r s).rank :=
    pairShuffleEquiv g (fun i ↦ modelPlaneInt (r i) (s i)) (fun _ ↦ rfl)
  have hpsi_sub : (diagSymplecticSpaceInt g r s).psi.submatrix σ σ = M0 :=
    submatrix_diagSymplecticSpaceInt g r s
  refine ⟨g, r, s, ⟨{
    hom := U0.submatrix id σ.symm
    inv := V0.submatrix σ.symm id
    skew := S0.submatrix σ.symm σ.symm
    hom_mul_inv := by rw [Matrix.submatrix_mul_equiv, hUV]; rfl
    inv_mul_hom := by
      change (V0 * U0).submatrix σ.symm σ.symm = 1; rw [hVU]; ext i j; simp [Matrix.one_apply]
    preserve_psi := by
      have hinvU : invConj (.commMinus ℤ) (U0.submatrix id σ.symm) =
          U0.transpose.submatrix σ.symm id := by ext; rfl
      rw [hinvU]; change M.submatrix σ.symm σ.symm = _
      have hpsi_eq : (diagSymplecticSpaceInt g r s).psi = M0.submatrix σ.symm σ.symm := by
        rw [← hpsi_sub]; ext i j; simp
      have hd : epsDual (.commMinus ℤ) (S0.submatrix σ.symm σ.symm) =
          (epsDual (.commMinus ℤ) S0).submatrix σ.symm σ.symm := by
        ext i j; simp [epsDual_apply]
      rw [hM_eq, hpsi_eq, hd]; ext i j; simp }⟩⟩

private theorem gaussSumF2_ne_zero (F : QuadraticFormSpace (.commPlus (ZMod 2))) :
    gaussSumF2 F ≠ 0 := by
  obtain ⟨g, r, s, ⟨e⟩⟩ := decompose_f2_quadratic F
  rw [gaussSumF2_congr e]; clear e; dsimp only [diagSymplecticSpaceF2]
  induction g with
  | zero => change gaussSumF2 (QuadraticFormSpace.zero _) ≠ 0; dsimp [gaussSumF2]; decide
  | succ g ih =>
    dsimp only [iterPlaneSum]; rw [gaussSumF2_orthSum]
    refine mul_ne_zero ?_ (ih (fun i ↦ r i.succ) (fun i ↦ s i.succ))
    rcases zmod2_eq_zero_or_one (r 0) with hr | hr <;>
      rcases zmod2_eq_zero_or_one (s 0) with hs | hs <;>
      rw [hr, hs] <;> (dsimp [gaussSumF2, modelPlaneF2]; decide)

/-- **Arf Invariant** $\mathrm{Arf} : L_0^h(\mathbb{F}_2) \to \mathbb{Z}/2\mathbb{Z}$, defined via
the sign of the quadratic Gauss sum $\sum_{v \in V} (-1)^{q(v)} = \pm 2^g$ (Arf, *J. Reine Angew.
Math.* 183 (1941), 148–167). -/
def arfInvariant : evenWallLGroup .h (.commPlus (ZMod 2)) →+ ZMod 2 :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift fun F ↦
      if 0 < (∑ x : Fin F.rank → ZMod 2,
          if dotProduct x (F.psi.mulVec x) = 0 then (1 : ℤ) else -1)
      then 0 else 1)
    fun _ hx ↦ (AddSubgroup.closure_le _).mpr (by
      rintro y hy; rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      rcases hy with ⟨P, Q⟩ | ⟨e⟩ | ⟨k⟩
      · rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of]
        change (if 0 < gaussSumF2 (P.orthSum Q) then (0 : ZMod 2) else 1) -
          (if 0 < gaussSumF2 P then 0 else 1) - (if 0 < gaussSumF2 Q then 0 else 1) = 0
        rw [gaussSumF2_orthSum]
        have hP := gaussSumF2_ne_zero P; have hQ := gaussSumF2_ne_zero Q
        rcases lt_or_gt_of_ne hP with hPn | hPp <;> rcases lt_or_gt_of_ne hQ with hQn | hQp
        · have hm : 0 < gaussSumF2 P * gaussSumF2 Q := mul_pos_of_neg_of_neg hPn hQn
          simp only [not_lt.mpr (le_of_lt hPn), not_lt.mpr (le_of_lt hQn), hm, ↓reduceIte]; decide
        · have hm : gaussSumF2 P * gaussSumF2 Q < 0 := mul_neg_of_neg_of_pos hPn hQp
          simp only [not_lt.mpr (le_of_lt hPn), hQp, not_lt.mpr (le_of_lt hm), ↓reduceIte]; decide
        · have hm : gaussSumF2 P * gaussSumF2 Q < 0 := mul_neg_of_pos_of_neg hPp hQn
          simp only [hPp, not_lt.mpr (le_of_lt hQn), not_lt.mpr (le_of_lt hm), ↓reduceIte]; decide
        · have hm : 0 < gaussSumF2 P * gaussSumF2 Q := mul_pos hPp hQp
          simp only [hPp, hQp, hm, ↓reduceIte]; decide
      · rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]
        change (if 0 < gaussSumF2 _ then (0 : ZMod 2) else 1) -
          (if 0 < gaussSumF2 _ then 0 else 1) = 0
        rw [gaussSumF2_congr e, sub_self]
      · rw [FreeAbelianGroup.lift_apply_of]
        change (if 0 < gaussSumF2 (quadraticHyperbolic (.commPlus (ZMod 2)) k)
          then (0 : ZMod 2) else 1) = 0
        have hpos : ∀ t : ℕ, 0 < gaussSumF2 (quadraticHyperbolic (.commPlus (ZMod 2)) t) := by
          intro t; induction t with
          | zero => rw [← zero_eq_quadraticHyperbolic_zero]; dsimp [gaussSumF2]; decide
          | succ t iht =>
            have hiso := quadraticHyperbolicAddIso (R := ZMod 2) t 1
            rw [gaussSumF2_congr hiso, gaussSumF2_orthSum, gaussSumF2_hyperbolic_one]
            exact mul_pos iht (by norm_num)
        split_ifs with hp
        · rfl
        · exact absurd (hpos k) hp) hx

theorem arfInvariant_arfPlaneF2 : arfInvariant (freeWallOf arfPlaneF2) = 1 := by
  change (if 0 < gaussSumF2 arfPlaneF2 then (0 : ZMod 2) else 1) = 1
  rw [gaussSumF2_arfPlaneF2]; norm_num

private theorem eq_zero_or_arfPlaneF2 (z : evenWallLGroup .h (.commPlus (ZMod 2))) :
    z = 0 ∨ z = freeWallOf arfPlaneF2 := by
  obtain ⟨F, rfl⟩ := exists_freeWallOf_eq z
  obtain ⟨g, r, s, ⟨e⟩⟩ := decompose_f2_quadratic F
  rw [freeWallOf_congr e]; clear e; dsimp only [diagSymplecticSpaceF2]
  induction g with
  | zero => exact Or.inl (freeWallOf_zero _)
  | succ g ih =>
    dsimp only [iterPlaneSum]; rw [freeWallOf_orthSum, modelPlaneF2_wall_eq]
    rcases ih (fun i ↦ r i.succ) (fun i ↦ s i.succ) with h0 | h1
    · rw [h0, add_zero]; by_cases hc : r 0 = 1 ∧ s 0 = 1
      · exact Or.inr (by simp [hc])
      · exact Or.inl (by simp [hc])
    · rw [h1]; by_cases hc : r 0 = 1 ∧ s 0 = 1
      · exact Or.inl (by simp only [hc]; exact arfPlaneF2_two_torsion)
      · exact Or.inr (by simp [hc])

private theorem eq_zero_or_arfPlaneInt (z : evenWallLGroup .h (.commMinus ℤ)) :
    z = 0 ∨ z = freeWallOf arfPlaneInt := by
  obtain ⟨F, rfl⟩ := exists_freeWallOf_eq z
  obtain ⟨g, r, s, ⟨e⟩⟩ := decompose_int_skew_quadratic F
  rw [freeWallOf_congr e]; clear e; dsimp only [diagSymplecticSpaceInt]
  induction g with
  | zero => exact Or.inl (freeWallOf_zero _)
  | succ g ih =>
    dsimp only [iterPlaneSum]; rw [freeWallOf_orthSum, modelPlaneInt_wall_eq]
    rcases ih (fun i ↦ r i.succ) (fun i ↦ s i.succ) with h0 | h1
    · rw [h0, add_zero]; by_cases hc : r 0 = 1 ∧ s 0 = 1
      · exact Or.inr (by simp [hc])
      · exact Or.inl (by simp [hc])
    · rw [h1]; by_cases hc : r 0 = 1 ∧ s 0 = 1
      · exact Or.inl (by simp only [hc]; exact arfPlaneInt_two_torsion)
      · exact Or.inr (by simp [hc])

/-- Additive isomorphism $G \simeq_+ \mathbb{Z}/2\mathbb{Z}$ from a $2$-torsion generator $g_0$ and
a splitting homomorphism $\varphi : G \to \mathbb{Z}/2\mathbb{Z}$ with $\varphi(g_0) = 1$. -/
def addEquivZMod2OfGen {G : Type*} [AddCommGroup G] (φ : G →+ ZMod 2) (g₀ : G)
    (h2 : g₀ + g₀ = 0) (hφ : φ g₀ = 1) (hsurj : ∀ z : G, z = 0 ∨ z = g₀) : G ≃+ ZMod 2 :=
  let invMap : ZMod 2 →+ G :=
    { toFun := fun a ↦ if a = 0 then 0 else g₀
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b with rfl | rfl
        · simp
        · simp
        · simp
        · rw [(by decide : (1 + 1 : ZMod 2) = 0)]; simp [h2] }
  AddMonoidHom.toAddEquiv φ invMap
    (DFunLike.ext _ _ fun z ↦ by
      rcases hsurj z with rfl | rfl <;> simp [invMap, hφ, (by decide : (1 : ZMod 2) ≠ 0)])
    (DFunLike.ext _ _ fun a ↦ by
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        simp [invMap, hφ, (by decide : (1 : ZMod 2) ≠ 0)])

/-- **Arf Invariant Isomorphism**: $L_0^h(\mathbb{F}_2) \simeq_+ \mathbb{Z}/2\mathbb{Z}$. -/
def l0SkewF2EquivZMod2 : evenWallLGroup .h (.commPlus (ZMod 2)) ≃+ ZMod 2 :=
  addEquivZMod2OfGen arfInvariant (freeWallOf arfPlaneF2) (by exact arfPlaneF2_two_torsion)
    arfInvariant_arfPlaneF2 (by exact eq_zero_or_arfPlaneF2)

theorem l0_skew_f2_equiv_zmod2 :
    Nonempty (evenWallLGroup .h (.commPlus (ZMod 2)) ≃+ ZMod 2) :=
  ⟨l0SkewF2EquivZMod2⟩

/-- Reduction modulo $2$ of a nonsingular $(-1)$-quadratic space over $\mathbb{Z}$ to a
$(+1)$-quadratic space over $\mathbb{F}_2$. -/
def modTwoQuadraticSpace (F : QuadraticFormSpace (.commMinus ℤ)) :
    QuadraticFormSpace (.commPlus (ZMod 2)) where
  rank := F.rank
  psi := F.psi.map (Int.castRingHom (ZMod 2))
  nonsingular := by
    have hmap : epsSymm (.commPlus (ZMod 2)) (F.psi.map (Int.castRingHom (ZMod 2))) =
        (Int.castRingHom (ZMod 2)).mapMatrix (epsSymm (.commMinus ℤ) F.psi) := by
      ext i j
      rw [epsSymm_def, epsSymm_def, RingHom.mapMatrix_apply]
      simp only [Matrix.add_apply, Matrix.map_apply, epsDual_commPlus_apply,
        epsDual_commMinus_apply, map_add, map_neg]
      rw [CharTwo.neg_eq ((Int.castRingHom (ZMod 2)) (F.psi j i))]
    rw [hmap]
    exact IsUnit.map (Int.castRingHom (ZMod 2)).mapMatrix.toMonoidHom F.nonsingular

/-- Reduction-modulo-$2$ homomorphism $L_0^h(\mathbb{Z}, \mathrm{id}, -1) \to
L_0^h(\mathbb{F}_2)$. -/
def modTwoWallHom :
    evenWallLGroup .h (.commMinus ℤ) →+ evenWallLGroup .h (.commPlus (ZMod 2)) :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift fun F ↦ freeWallOf (modTwoQuadraticSpace F))
    fun _ hx ↦ (AddSubgroup.closure_le _).mpr (by
      rintro y hy; rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      rcases hy with ⟨P, Q⟩ | ⟨e⟩ | ⟨k⟩
      · rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of]
        let I1 : Matrix (Fin (P.rank + Q.rank)) (Fin (P.rank + Q.rank)) (ZMod 2) := 1
        have hiso : (modTwoQuadraticSpace (P.orthSum Q)).Isometry
            ((modTwoQuadraticSpace P).orthSum (modTwoQuadraticSpace Q)) :=
          ⟨I1, I1, (0 : Matrix (Fin (P.rank + Q.rank)) (Fin (P.rank + Q.rank)) (ZMod 2)),
           by change I1 * I1 = I1; exact Matrix.mul_one _,
           by change I1 * I1 = I1; exact Matrix.mul_one _,
           by
            change invConj (.commPlus (ZMod 2)) I1 *
                (P.orthSum Q).psi.map (Int.castRingHom (ZMod 2)) * I1 =
              Matrix.reindex finSumFinEquiv finSumFinEquiv
                (Matrix.fromBlocks (P.psi.map (Int.castRingHom (ZMod 2))) 0 0
                  (Q.psi.map (Int.castRingHom (ZMod 2)))) +
                (0 - epsDual (.commPlus (ZMod 2))
                  (0 : Matrix (Fin (P.rank + Q.rank)) (Fin (P.rank + Q.rank)) (ZMod 2)))
            rw [invConj_one, Matrix.one_mul, Matrix.mul_one, epsDual_zero, sub_self, add_zero,
              qf_orthSum_psi]
            ext i j; obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
            obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
            rcases a with a | a <;> rcases b with b | b <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]⟩
        rw [freeWallOf_congr hiso, freeWallOf_orthSum]; abel
      · rename_i P Q
        rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
        refine freeWallOf_congr
          { hom := e.hom.map (Int.castRingHom (ZMod 2))
            inv := e.inv.map (Int.castRingHom (ZMod 2))
            skew := e.skew.map (Int.castRingHom (ZMod 2))
            hom_mul_inv := by
              change e.hom.map (Int.castRingHom (ZMod 2)) * e.inv.map (Int.castRingHom (ZMod 2)) =
                (1 : Matrix (Fin P.rank) (Fin P.rank) (ZMod 2))
              ext i j
              have h := congrArg (fun M ↦ (Int.castRingHom (ZMod 2)) (M i j)) e.hom_mul_inv
              simpa [Matrix.mul_apply, Matrix.one_apply] using h
            inv_mul_hom := by
              change e.inv.map (Int.castRingHom (ZMod 2)) * e.hom.map (Int.castRingHom (ZMod 2)) =
                (1 : Matrix (Fin Q.rank) (Fin Q.rank) (ZMod 2))
              ext i j
              have h := congrArg (fun M ↦ (Int.castRingHom (ZMod 2)) (M i j)) e.inv_mul_hom
              simpa [Matrix.mul_apply, Matrix.one_apply] using h
            preserve_psi := by
              change invConj (.commPlus (ZMod 2)) (e.hom.map (Int.castRingHom (ZMod 2))) *
                  P.psi.map (Int.castRingHom (ZMod 2)) * e.hom.map (Int.castRingHom (ZMod 2)) =
                Q.psi.map (Int.castRingHom (ZMod 2)) +
                  (e.skew.map (Int.castRingHom (ZMod 2)) -
                    epsDual (.commPlus (ZMod 2)) (e.skew.map (Int.castRingHom (ZMod 2))))
              ext i j
              have h := congrArg (fun M ↦ (Int.castRingHom (ZMod 2)) (M i j)) e.preserve_psi
              simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
                invConj_apply, commPlus_sigma, commMinus_sigma, epsDual_commPlus_apply,
                epsDual_commMinus_apply, map_sum, map_mul, map_add, map_sub, map_neg] at h ⊢
              rw [h, CharTwo.neg_eq ((Int.castRingHom (ZMod 2)) (e.skew j i))] }
      · rw [FreeAbelianGroup.lift_apply_of]
        let Ik : Matrix (Fin (k + k)) (Fin (k + k)) (ZMod 2) := 1
        have hiso : (modTwoQuadraticSpace (quadraticHyperbolic (.commMinus ℤ) k)).Isometry
            (quadraticHyperbolic (.commPlus (ZMod 2)) k) :=
          ⟨Ik, Ik, (0 : Matrix (Fin (k + k)) (Fin (k + k)) (ZMod 2)),
           by change Ik * Ik = Ik; exact Matrix.mul_one _,
           by change Ik * Ik = Ik; exact Matrix.mul_one _,
           by
            change invConj (.commPlus (ZMod 2)) Ik *
                (quadraticHyperbolic (.commMinus ℤ) k).psi.map (Int.castRingHom (ZMod 2)) * Ik =
              (quadraticHyperbolic (.commPlus (ZMod 2)) k).psi +
                (0 - epsDual (.commPlus (ZMod 2)) 0)
            rw [invConj_one, Matrix.one_mul, Matrix.mul_one, epsDual_zero, sub_self, add_zero,
              quadraticHyperbolic_psi, quadraticHyperbolic_psi]
            ext i j; obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
            obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
            rcases a with a | a <;> rcases b with b | b <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
            by_cases hab : a = b <;> simp [Matrix.one_apply, hab]⟩
        rw [freeWallOf_congr hiso, freeWallOf_hyperbolic]) hx

/-- **Simply Connected Degree-$2$ Surgery Group Isomorphism**
$L_2^h(\mathbb{Z}) = L_0^h(\mathbb{Z}, \mathrm{id}, -1) \xrightarrow{\sim} \mathbb{Z}/2\mathbb{Z}$
via reduction modulo $2$ and the Arf invariant (Wall, *Surgery on Compact Manifolds*, Theorem 5.4).
-/
def l2IntEquivZMod2 : wallLGroup .h (.commPlus ℤ) 2 ≃+ ZMod 2 :=
  (wallLGroupMod4Congr .h (.commPlus ℤ) (by decide : modFourFin 2 = ⟨2, by decide⟩)).trans <|
    addEquivZMod2OfGen (arfInvariant.comp modTwoWallHom) (freeWallOf arfPlaneInt)
      (by exact arfPlaneInt_two_torsion)
      (by
        let I2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
        have hiso : (modTwoQuadraticSpace arfPlaneInt).Isometry arfPlaneF2 :=
          ⟨I2, I2, (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)),
           by change I2 * I2 = I2; exact Matrix.mul_one _,
           by change I2 * I2 = I2; exact Matrix.mul_one _,
           by
            change invConj (.commPlus (ZMod 2)) I2 *
                (!![(1 : ℤ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 2)) *
                I2 =
              (!![(1 : ZMod 2), 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) +
                (0 - epsDual (.commPlus (ZMod 2)) (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)))
            rw [invConj_one, Matrix.one_mul, Matrix.mul_one, epsDual_zero, sub_self, add_zero]
            ext i j; fin_cases i <;> fin_cases j <;> decide⟩
        change arfInvariant (freeWallOf (modTwoQuadraticSpace arfPlaneInt)) = 1
        rw [freeWallOf_congr hiso, arfInvariant_arfPlaneF2])
      (by exact eq_zero_or_arfPlaneInt)

theorem l2_int_equiv_zmod2 : Nonempty (wallLGroup .h (.commPlus ℤ) 2 ≃+ ZMod 2) :=
  ⟨l2IntEquivZMod2⟩

end ArfInvariant

/-! ### 4. Even Signature Divisibility by $8$, $E_8$, and $L_0^h(\mathbb{Z}) \cong \mathbb{Z}$ -/

section SignatureAndE8

/-- **Milgram–van der Blij Even Unimodular Signature Divisibility**: the signature
$\mathrm{rk}_+(L) - \mathrm{rk}_-(L)$ of every even unimodular integral lattice $L$ is divisible by
$8$ (Milnor–Husemoller, *Symmetric Bilinear Forms*, 1973, Chapter II, Theorem 5.1). -/
theorem evenUnimodular_signature_dvd_eight {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : TauCeti.IntegralLattice V) (hEven : L.IsEven) (hUni : L.IsUnimodular) :
    (8 : ℤ) ∣ (L.sigPos : ℤ) - (L.sigNeg : ℤ) :=
  TauCeti.IntegralLattice.eight_dvd_sigPos_sub_sigNeg_of_isUnimodular L hEven hUni

private theorem isSymm_epsSymm_commPlus_int {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (epsSymm (.commPlus ℤ) M).IsSymm := by
  apply Matrix.IsSymm.ext; intro i j; simp [epsSymm_def, add_comm]

/-- Even unimodular integral lattice $(\mathbb{Z}^n, \psi + \psi^\top)$ associated to a
nonsingular $(+1)$-quadratic space over $\mathbb{Z}$. -/
def toIntLattice (F : QuadraticFormSpace (.commPlus ℤ)) :
    TauCeti.IntegralLattice (Fin F.rank → ℚ) :=
  TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin F.rank))
    (epsSymm (.commPlus ℤ) F.psi) (by exact isSymm_epsSymm_commPlus_int F.psi)

private def toIntLatticeBasis (F : QuadraticFormSpace (.commPlus ℤ)) :
    Module.Basis (Fin F.rank) ℤ (toIntLattice F) :=
  TauCeti.IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ (Fin F.rank))
    (epsSymm (.commPlus ℤ) F.psi) (by exact isSymm_epsSymm_commPlus_int F.psi)
private theorem gramMatrix_toIntLattice (F : QuadraticFormSpace (.commPlus ℤ)) :
    (toIntLattice F).gramMatrix (toIntLatticeBasis F) = epsSymm (.commPlus ℤ) F.psi :=
  TauCeti.IntegralLattice.gramMatrix_ofGramMatrix (Pi.basisFun ℚ (Fin F.rank))
    (epsSymm (.commPlus ℤ) F.psi) (by exact isSymm_epsSymm_commPlus_int F.psi)
private theorem isEven_toIntLattice (F : QuadraticFormSpace (.commPlus ℤ)) :
    (toIntLattice F).IsEven := by
  rw [toIntLattice, TauCeti.IntegralLattice.isEven_ofGramMatrix_iff]
  intro i; refine ⟨F.psi i i, ?_⟩; simp [epsSymm_def, epsDual_apply]
private theorem isUnimodular_toIntLattice (F : QuadraticFormSpace (.commPlus ℤ)) :
    (toIntLattice F).IsUnimodular := by
  rw [TauCeti.IntegralLattice.isUnimodular_iff_isUnit_gramDet (toIntLattice F)
      (toIntLatticeBasis F),
    TauCeti.IntegralLattice.gramDet_def, gramMatrix_toIntLattice]
  exact (Matrix.isUnit_iff_isUnit_det _).mp F.nonsingular

private def latticeIsoOfQuadIso {F₁ F₂ : QuadraticFormSpace (.commPlus ℤ)}
    (e : F₁.Isometry F₂) :
    TauCeti.IntegralLattice.Isometry (toIntLattice F₂) (toIntLattice F₁) := by
  let coordEquiv : (Fin F₂.rank → ℤ) ≃ₗ[ℤ] (Fin F₁.rank → ℤ) :=
    { toFun := fun x ↦ e.hom.mulVec x
      map_add' := fun x y ↦ Matrix.mulVec_add e.hom x y
      map_smul' := fun r x ↦ Matrix.mulVec_smul e.hom r x
      invFun := fun y ↦ e.inv.mulVec y
      left_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_mulVec, e.inv_mul_hom, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, e.hom_mul_inv, Matrix.one_mulVec] }
  let cEq : (toIntLattice F₂) ≃ₗ[ℤ] (toIntLattice F₁) :=
    (toIntLatticeBasis F₂).repr.trans <|
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin F₂.rank)).trans <|
      coordEquiv.trans <|
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin F₁.rank)).symm.trans
      (toIntLatticeBasis F₁).repr.symm
  let b₂' : Module.Basis (Fin F₂.rank) ℤ (toIntLattice F₁) := (toIntLatticeBasis F₂).map cEq
  have hb₂'_gram : (toIntLattice F₂).gramMatrix (toIntLatticeBasis F₂) =
      (toIntLattice F₁).gramMatrix b₂' := by
    have hcEq (j : Fin F₂.rank) : cEq (toIntLatticeBasis F₂ j) =
        ∑ k, e.hom k j • toIntLatticeBasis F₁ k := by
      apply (toIntLatticeBasis F₁).repr.injective
      ext k
      have hrhs : ((toIntLatticeBasis F₁).repr (∑ l, e.hom l j • toIntLatticeBasis F₁ l)) k =
          e.hom k j := by
        have h := map_sum ((Finsupp.lapply k).comp (toIntLatticeBasis F₁).repr.toLinearMap)
          (fun l ↦ e.hom l j • toIntLatticeBasis F₁ l) Finset.univ
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
          map_smul, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at h
        rw [h, Finset.sum_eq_single k]
        · simp
        · intro l _ hl
          by_cases hlk : l = k
          · exact absurd hlk hl
          · simp [hlk]
        · intro hk'; exact (hk' (Finset.mem_univ _)).elim
      rw [hrhs]; simp [cEq, coordEquiv]
    have hsym_eq : epsSymm (.commPlus ℤ) F₂.psi =
        e.hom.transpose * epsSymm (.commPlus ℤ) F₁.psi * e.hom := by
      have hinv : e.hom.transpose = invConj (.commPlus ℤ) e.hom := by ext; rfl
      rw [hinv, ← epsSymm_conj, e.preserve_psi, epsSymm_def, epsSymm_def, epsDual_add,
        epsDual_sub, epsDual_epsDual]; abel
    rw [gramMatrix_toIntLattice, hsym_eq]
    ext i j
    rw [(toIntLattice F₁).gramMatrix_apply, Module.Basis.map_apply, Module.Basis.map_apply,
      hcEq i, hcEq j, map_sum]
    simp only [map_smul, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    have hexp (l : Fin F₁.rank) :
        (toIntLattice F₁).integralForm (∑ k, e.hom k i • toIntLatticeBasis F₁ k)
          (toIntLatticeBasis F₁ l) =
          ∑ k, e.hom k i * epsSymm (.commPlus ℤ) F₁.psi k l := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← (toIntLattice F₁).gramMatrix_apply,
        gramMatrix_toIntLattice]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hexp l, mul_comm (e.hom l j)]
  exact TauCeti.IntegralLattice.Isometry.ofGramMatrixEq (toIntLatticeBasis F₂) b₂' hb₂'_gram

private def quadIsoOfLatticeIso {F₁ F₂ : QuadraticFormSpace (.commPlus ℤ)}
    (e : TauCeti.IntegralLattice.Isometry (toIntLattice F₁) (toIntLattice F₂)) :
    F₁.Isometry F₂ := by
  let b₁ := toIntLatticeBasis F₁; let b₂ := toIntLatticeBasis F₂
  let U : Matrix (Fin F₁.rank) (Fin F₂.rank) ℤ :=
    LinearMap.toMatrix b₂ b₁ e.carrierEquiv.symm.toLinearMap
  let V : Matrix (Fin F₂.rank) (Fin F₁.rank) ℤ :=
    LinearMap.toMatrix b₁ b₂ e.carrierEquiv.toLinearMap
  have hUV : U * V = 1 := by
    dsimp [U, V]; rw [← LinearMap.toMatrix_comp]
    have hc : e.carrierEquiv.symm.toLinearMap.comp e.carrierEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ e.carrierEquiv.symm_apply_apply x
    rw [hc, LinearMap.toMatrix_id]
  have hVU : V * U = 1 := by
    dsimp [U, V]; rw [← LinearMap.toMatrix_comp]
    have hc : e.carrierEquiv.toLinearMap.comp e.carrierEquiv.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ e.carrierEquiv.apply_symm_apply x
    rw [hc, LinearMap.toMatrix_id]
  have hgram : epsSymm (.commPlus ℤ) F₂.psi = U.transpose * epsSymm (.commPlus ℤ) F₁.psi * U := by
    rw [← gramMatrix_toIntLattice F₁, ← gramMatrix_toIntLattice F₂]
    exact (toIntLattice F₂).gramMatrix_eq_transpose_mul_gramMatrix_mul
      e.carrierEquiv.symm.toLinearMap
      (fun x y ↦ by
        simpa using e.carrierEquiv_map_integralForm
          (e.carrierEquiv.symm x) (e.carrierEquiv.symm y)) b₂ b₁
  let Δ : Matrix (Fin F₂.rank) (Fin F₂.rank) ℤ := U.transpose * F₁.psi * U - F₂.psi
  have hΔ_skew : Δ + Δ.transpose = 0 := by
    have hs1 : epsSymm (.commPlus ℤ) F₁.psi = F₁.psi + F₁.psi.transpose := by
      ext i j; simp [epsSymm_def, epsDual_apply]
    have hs2 : epsSymm (.commPlus ℤ) F₂.psi = F₂.psi + F₂.psi.transpose := by
      ext i j; simp [epsSymm_def, epsDual_apply]
    rw [hs1, hs2, Matrix.mul_add, Matrix.add_mul] at hgram
    have htr : (U.transpose * F₁.psi * U).transpose = U.transpose * F₁.psi.transpose * U := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    dsimp [Δ]; rw [Matrix.transpose_sub, htr]
    ext i j
    have hij := congrArg (fun X ↦ X i j) hgram
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hij ⊢; omega
  let S : Matrix (Fin F₂.rank) (Fin F₂.rank) ℤ :=
    Matrix.of fun i j ↦ if i < j then Δ i j else 0
  refine ⟨U, V, S, hUV, hVU, ?_⟩
  have hinv : invConj (.commPlus ℤ) U = U.transpose := by ext; rfl
  rw [hinv]; ext i j
  rw [Matrix.add_apply, Matrix.sub_apply, epsDual_commPlus_apply]
  have hskew_ij : Δ i j + Δ j i = 0 := congrArg (fun X ↦ X i j) hΔ_skew
  have hΔ1 : Δ i j = (U.transpose * F₁.psi * U) i j - F₂.psi i j := rfl
  have hΔ2 : Δ j i = (U.transpose * F₁.psi * U) j i - F₂.psi j i := rfl
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnji : ¬(j < i) := not_lt.mpr (le_of_lt hij)
    simp only [S, Matrix.of_apply, hij, hnji, ↓reduceIte, sub_zero]; omega
  · have hnii : ¬(i < i) := lt_irrefl i
    simp only [S, Matrix.of_apply, hnii, ↓reduceIte, sub_self, add_zero]; omega
  · have hnij : ¬(i < j) := not_lt.mpr (le_of_lt hji)
    simp only [S, Matrix.of_apply, hnij, hji, ↓reduceIte, zero_sub]; omega

private def toIntLatticeOrthSumIso (F₁ F₂ : QuadraticFormSpace (.commPlus ℤ)) :
    TauCeti.IntegralLattice.Isometry (toIntLattice (F₁.orthSum F₂))
      ((toIntLattice F₁).orthogonalSum (toIntLattice F₂)) := by
  let bProd := TauCeti.IntegralLattice.orthogonalSumBasis (toIntLattice F₁) (toIntLattice F₂)
    (toIntLatticeBasis F₁) (toIntLatticeBasis F₂)
  let bRe := bProd.reindex finSumFinEquiv
  refine TauCeti.IntegralLattice.Isometry.ofGramMatrixEq (toIntLatticeBasis (F₁.orthSum F₂)) bRe ?_
  rw [gramMatrix_toIntLattice]; ext i j
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
  have hbg : ((toIntLattice F₁).orthogonalSum (toIntLattice F₂)).gramMatrix bProd a b =
      Matrix.fromBlocks (epsSymm (.commPlus ℤ) F₁.psi) 0 0 (epsSymm (.commPlus ℤ) F₂.psi) a b := by
    rw [TauCeti.IntegralLattice.gramMatrix_orthogonalSum, gramMatrix_toIntLattice,
      gramMatrix_toIntLattice]
  have hbRe : ((toIntLattice F₁).orthogonalSum (toIntLattice F₂)).gramMatrix bRe
      (finSumFinEquiv a) (finSumFinEquiv b) =
      ((toIntLattice F₁).orthogonalSum (toIntLattice F₂)).gramMatrix bProd a b := by
    simp [bRe, TauCeti.IntegralLattice.gramMatrix_apply]
  rw [hbRe, hbg]
  rcases a with a | a <;> rcases b with b | b <;> simp [epsSymm_def, epsDual_apply]

private theorem sig_toIntLattice_orthSum (P Q : QuadraticFormSpace (.commPlus ℤ)) :
    (toIntLattice (P.orthSum Q)).sigPos = (toIntLattice P).sigPos + (toIntLattice Q).sigPos ∧
      (toIntLattice (P.orthSum Q)).sigNeg = (toIntLattice P).sigNeg + (toIntLattice Q).sigNeg := by
  let eO := toIntLatticeOrthSumIso P Q
  exact ⟨(TauCeti.IntegralLattice.sigPos_eq_of_equivalent ⟨eO.toIsometryEquiv⟩).trans
      (TauCeti.IntegralLattice.sigPos_orthogonalSum _ _),
    (TauCeti.IntegralLattice.sigNeg_eq_of_equivalent ⟨eO.toIsometryEquiv⟩).trans
      (TauCeti.IntegralLattice.sigNeg_orthogonalSum _ _)⟩

private def hyperbolicOneLatticeIso :
    TauCeti.IntegralLattice.Isometry
      (toIntLattice (quadraticHyperbolic (.commPlus ℤ) 1))
      TauCeti.IntegralLattice.hyperbolicPlane := by
  refine TauCeti.IntegralLattice.Isometry.ofGramMatrixEq (toIntLatticeBasis _)
    TauCeti.IntegralLattice.hyperbolicPlaneBasis ?_
  rw [gramMatrix_toIntLattice, TauCeti.IntegralLattice.gramMatrix_hyperbolicPlaneBasis,
    epsSymm_def, epsDual_def]
  dsimp [quadraticHyperbolic_psi]; decide

private theorem sig_hyperbolicOneLattice :
    (toIntLattice (quadraticHyperbolic (.commPlus ℤ) 1)).sigPos = 1 ∧
      (toIntLattice (quadraticHyperbolic (.commPlus ℤ) 1)).sigNeg = 1 := by
  have hp := TauCeti.IntegralLattice.sigPos_eq_of_equivalent
    ⟨hyperbolicOneLatticeIso.toIsometryEquiv⟩
  have hn := TauCeti.IntegralLattice.sigNeg_eq_of_equivalent
    ⟨hyperbolicOneLatticeIso.toIsometryEquiv⟩
  have hs := TauCeti.IntegralLattice.hyperbolicPlane_signature
  exact ⟨hp.trans (congrArg Prod.fst hs), hn.trans (congrArg (Prod.snd ∘ Prod.snd) hs)⟩

private theorem sig_toIntLattice_hyperbolic (k : ℕ) :
    ((toIntLattice (quadraticHyperbolic (.commPlus ℤ) k)).sigPos : ℤ) -
      ((toIntLattice (quadraticHyperbolic (.commPlus ℤ) k)).sigNeg : ℤ) = 0 := by
  induction k with
  | zero =>
    rw [← zero_eq_quadraticHyperbolic_zero]
    have h0 : Module.finrank ℤ (toIntLattice (QuadraticFormSpace.zero (.commPlus ℤ))) = 0 := by
      rw [Module.finrank_eq_card_basis (toIntLatticeBasis _)]; rfl
    have hsum := (toIntLattice (QuadraticFormSpace.zero (.commPlus ℤ))).signature_sum_eq_finrank
    rw [← (toIntLattice _).finrank_carrier, h0] at hsum; omega
  | succ k ih =>
    let eL := latticeIsoOfQuadIso (quadraticHyperbolicAddIso (R := ℤ) k 1)
    have hp := (TauCeti.IntegralLattice.sigPos_eq_of_equivalent ⟨eL.symm.toIsometryEquiv⟩).trans
      (sig_toIntLattice_orthSum _ _).1
    have hn := (TauCeti.IntegralLattice.sigNeg_eq_of_equivalent ⟨eL.symm.toIsometryEquiv⟩).trans
      (sig_toIntLattice_orthSum _ _).2
    rw [hp, hn, sig_hyperbolicOneLattice.1, sig_hyperbolicOneLattice.2]; push_cast; omega

/-- **$E_8$ Quadratic Space** $(\mathbb{Z}^8, [\psi_{E_8}])$ in $L_0^h(\mathbb{Z})$ whose
symmetrization $\psi_{E_8} + \psi_{E_8}^\top$ is the positive-definite unimodular $E_8$ Cartan
matrix `CartanMatrix.E 8`. -/
def e8QuadraticSpace : QuadraticFormSpace (.commPlus ℤ) where
  rank := 8
  psi := Matrix.of fun i j ↦
    if i = j then 1
    else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) ∨
      (2 ≤ i.val ∧ i.val + 1 = j.val)
    then -1 else 0
  nonsingular := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hsym : epsSymm (.commPlus ℤ) (Matrix.of fun (i j : Fin 8) ↦
        if i = j then (1 : ℤ)
        else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) ∨
          (2 ≤ i.val ∧ i.val + 1 = j.val)
        then -1 else 0) = CartanMatrix.E 8 := by
      rw [epsSymm_def, epsDual_def]; ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hsym, CartanMatrix.E₈_det]; exact isUnit_one

private def e8ToTypeE8Iso :
    TauCeti.IntegralLattice.Isometry (toIntLattice e8QuadraticSpace)
      TauCeti.IntegralLattice.typeE₈RootLattice := by
  let cEquiv : (Fin 8 → ℤ) ≃ₗ[ℤ] TauCeti.IntegralLattice.typeE₈RootLattice :=
    { toFun := fun f ↦
        ⟨fun i ↦ (f i : ℚ),
         (TauCeti.IntegralLattice.mem_typeE₈RootLattice_carrier_iff _).mpr fun i ↦ ⟨f i, rfl⟩⟩
      map_add' := fun f g ↦ Subtype.ext (by ext i; simp)
      map_smul' := fun r f ↦ Subtype.ext (by ext i; simp)
      invFun := fun v i ↦
        ((TauCeti.IntegralLattice.mem_typeE₈RootLattice_carrier_iff v.1).mp v.2 i).choose
      left_inv := fun f ↦ by
        ext i; exact Int.cast_injective (α := ℚ)
          ((TauCeti.IntegralLattice.mem_typeE₈RootLattice_carrier_iff _).mp
            ((TauCeti.IntegralLattice.mem_typeE₈RootLattice_carrier_iff
              (fun j ↦ (f j : ℚ))).mpr fun j ↦ ⟨f j, rfl⟩) i).choose_spec
      right_inv := fun v ↦ Subtype.ext <| by
        ext i
        exact ((TauCeti.IntegralLattice.mem_typeE₈RootLattice_carrier_iff v.1).mp v.2 i).choose_spec
    }
  let b8 : Module.Basis (Fin 8) ℤ TauCeti.IntegralLattice.typeE₈RootLattice :=
    (Pi.basisFun ℤ (Fin 8)).map cEquiv
  refine TauCeti.IntegralLattice.Isometry.ofGramMatrixEq (toIntLatticeBasis e8QuadraticSpace) b8 ?_
  rw [gramMatrix_toIntLattice]
  have hpsi : epsSymm (.commPlus ℤ) e8QuadraticSpace.psi = CartanMatrix.E 8 := by
    rw [epsSymm_def, epsDual_def]; dsimp [e8QuadraticSpace]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [hpsi]
  change CartanMatrix.E 8 = TauCeti.IntegralLattice.typeE₈RootLattice.gramMatrix b8
  ext i j; apply Int.cast_injective (α := ℚ)
  rw [TauCeti.IntegralLattice.typeE₈RootLattice.intCast_gramMatrix_apply b8 i j]
  have hb8 (k : Fin 8) : ((b8 k : TauCeti.IntegralLattice.typeE₈RootLattice) : Fin 8 → ℚ) =
      TauCeti.IntegralLattice.typeE₈SimpleRoot k := by
    ext l
    simp only [b8, cEquiv, Module.Basis.map_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.basisFun_apply, Pi.single_apply,
      TauCeti.IntegralLattice.typeE₈SimpleRoot_apply]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [hlk]
  rw [hb8 i, hb8 j, TauCeti.IntegralLattice.form_typeE₈SimpleRoot_typeE₈SimpleRoot]

private theorem sig_typeE8RootLattice :
    TauCeti.IntegralLattice.typeE₈RootLattice.sigPos = 8 ∧
      TauCeti.IntegralLattice.typeE₈RootLattice.sigNeg = 0 := by
  have hsig := TauCeti.IntegralLattice.isPosDef_typeE₈RootLattice.signature_eq
  have hfin : Module.finrank ℤ TauCeti.IntegralLattice.typeE₈RootLattice = 8 := by
    rw [← LinearEquiv.finrank_eq e8ToTypeE8Iso.carrierEquiv,
      Module.finrank_eq_card_basis (toIntLatticeBasis e8QuadraticSpace)]
    simp [e8QuadraticSpace]
  rw [hfin] at hsig
  exact ⟨congrArg Prod.fst hsig, congrArg (Prod.snd ∘ Prod.snd) hsig⟩

private theorem sig_e8QuadraticSpace :
    (toIntLattice e8QuadraticSpace).sigPos = 8 ∧
      (toIntLattice e8QuadraticSpace).sigNeg = 0 :=
  ⟨(TauCeti.IntegralLattice.sigPos_eq_of_equivalent ⟨e8ToTypeE8Iso.toIsometryEquiv⟩).trans
      sig_typeE8RootLattice.1,
    (TauCeti.IntegralLattice.sigNeg_eq_of_equivalent ⟨e8ToTypeE8Iso.toIsometryEquiv⟩).trans
      sig_typeE8RootLattice.2⟩

/-- Divided-by-$8$ signature homomorphism $\frac{1}{8}\mathrm{sgn} : L_0^h(\mathbb{Z}) \to
\mathbb{Z}$. -/
def divEightSigHom : evenWallLGroup .h (.commPlus ℤ) →+ ℤ :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift fun F ↦
      (((toIntLattice F).sigPos : ℤ) - ((toIntLattice F).sigNeg : ℤ)) / 8)
    fun _ hx ↦ (AddSubgroup.closure_le _).mpr (by
      let sigFn (F : QuadraticFormSpace (.commPlus ℤ)) : ℤ :=
        ((toIntLattice F).sigPos : ℤ) - ((toIntLattice F).sigNeg : ℤ)
      have hdvd (F : QuadraticFormSpace (.commPlus ℤ)) : (8 : ℤ) ∣ sigFn F :=
        evenUnimodular_signature_dvd_eight (toIntLattice F)
          (isEven_toIntLattice F) (isUnimodular_toIntLattice F)
      rintro y hy; rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      rcases hy with ⟨P, Q⟩ | ⟨e⟩ | ⟨k⟩
      · rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of]
        change sigFn (P.orthSum Q) / 8 - sigFn P / 8 - sigFn Q / 8 = 0
        have hsum : sigFn (P.orthSum Q) = sigFn P + sigFn Q := by
          dsimp [sigFn]; rw [(sig_toIntLattice_orthSum P Q).1, (sig_toIntLattice_orthSum P Q).2]
          push_cast; ring
        obtain ⟨a, ha⟩ := hdvd P; obtain ⟨b, hb⟩ := hdvd Q
        rw [hsum, ha, hb, ← mul_add, Int.mul_ediv_cancel_left _ (by norm_num),
          Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
        ring
      · rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
        let eL := latticeIsoOfQuadIso e
        rw [TauCeti.IntegralLattice.sigPos_eq_of_equivalent ⟨eL.toIsometryEquiv⟩,
          TauCeti.IntegralLattice.sigNeg_eq_of_equivalent ⟨eL.toIsometryEquiv⟩]
      · rw [FreeAbelianGroup.lift_apply_of]
        rw [sig_toIntLattice_hyperbolic k]; norm_num) hx

private theorem divEightSigHom_freeWallOf (F : QuadraticFormSpace (.commPlus ℤ)) :
    divEightSigHom (freeWallOf F) =
      (((toIntLattice F).sigPos : ℤ) - ((toIntLattice F).sigNeg : ℤ)) / 8 := by
  change (FreeAbelianGroup.lift fun G ↦
    (((toIntLattice G).sigPos : ℤ) - ((toIntLattice G).sigNeg : ℤ)) / 8)
    (FreeAbelianGroup.of F) = _
  rw [FreeAbelianGroup.lift_apply_of]

private theorem exists_dual_eq_one_of_primitive {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {w : M}
    (hw_prim : ∀ (d : ℤ) (y : M), d • y = w → IsUnit d) :
    ∃ ψ : M →ₗ[ℤ] ℤ, ψ w = 1 := by
  let b := Module.Free.chooseBasis ℤ M
  let I : Ideal ℤ := Ideal.span (Set.range fun i ↦ b.repr w i)
  let d : ℤ := Submodule.IsPrincipal.generator I
  have hdvd (i) : d ∣ b.repr w i :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span ⟨i, rfl⟩)
  let y : M := ∑ i, (b.repr w i / d) • b i
  have hdy : d • y = w := by
    apply b.repr.injective; ext i
    simp [y, map_sum, Finsupp.single_apply, Int.mul_ediv_cancel' (hdvd i)]
  have h1mem : (1 : ℤ) ∈ I := by
    obtain ⟨u, hu⟩ := (hw_prim d y hdy).exists_right_inv
    rw [← hu, mul_comm]; exact I.smul_mem u (Submodule.IsPrincipal.generator_mem I)
  change (1 : ℤ) ∈ Submodule.span ℤ (Set.range fun i ↦ b.repr w i) at h1mem
  rw [Submodule.mem_span_range_iff_exists_fun] at h1mem
  obtain ⟨c, hc⟩ := h1mem
  exact ⟨∑ i, c i • b.coord i, by simpa [smul_eq_mul, mul_comm] using hc⟩

private theorem split_hyperbolicPlane_of_indefinite {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : TauCeti.IntegralLattice V) (hEven : L.IsEven) (hUni : L.IsUnimodular)
    (hPos : 0 < L.sigPos) (hNeg : 0 < L.sigNeg) (hRank : 5 ≤ Module.finrank ℤ L) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℚ W) (L' : TauCeti.IntegralLattice W),
      L'.IsEven ∧ L'.IsUnimodular ∧
      L'.sigPos + 1 = L.sigPos ∧ L'.sigNeg + 1 = L.sigNeg ∧
      Nonempty (TauCeti.IntegralLattice.Isometry L
        (TauCeti.IntegralLattice.hyperbolicPlane.orthogonalSum L')) := by
  have hIndef : L.IsIndefinite := by
    rw [L.isIndefinite_iff_not_semidef, L.isPosSemidef_iff_sigNeg_eq_zero,
      L.isNegSemidef_iff_sigPos_eq_zero]; omega
  obtain ⟨u₀, v₀, hu₀, hv₀⟩ := hIndef.exists_carrier_pos_and_neg
  have hu_int : 0 < L.integralForm u₀ u₀ := by
    have : ((L.integralForm u₀ u₀ : ℤ) : ℚ) > 0 := by rw [L.integralForm_cast]; exact hu₀
    exact_mod_cast this
  have hv_int : L.integralForm v₀ v₀ < 0 := by
    have : ((L.integralForm v₀ v₀ : ℤ) : ℚ) < 0 := by rw [L.integralForm_cast]; exact hv₀
    exact_mod_cast this
  have hindR := (LinearMap.BilinForm.exists_pos_neg_iff_exists_pos_neg_baseChange_real
    L.integralForm).mp ⟨u₀, v₀, hu_int, hv_int⟩
  obtain ⟨x, _, hx0, hprim⟩ :=
    LinearMap.BilinForm.exists_primitive_isotropic_of_five_le_finrank hRank hindR
  obtain ⟨φ, hφx⟩ := exists_dual_eq_one_of_primitive hprim
  let _ : L.IsNondegenerate := ⟨hUni.nondegenerate⟩
  obtain ⟨w₀, hw₀⟩ := (L.isUnimodular_iff_integralForm_bijective.mp hUni).2 φ
  have hxw₀ : L.integralForm x w₀ = 1 := by
    rw [L.isSymm_integralForm.eq x w₀]; exact LinearMap.congr_fun hw₀ x |>.trans hφx
  obtain ⟨c, hc⟩ := (L.even_integralNorm_iff w₀).mpr (L.isEven_iff_forall_norm.mp hEven w₀)
  have hww : L.integralForm w₀ w₀ = 2 * c := by
    rw [← L.integralNorm_apply, hc]; ring
  let y : L := w₀ - c • x
  have hxy : L.integralForm x y = 1 := by
    dsimp [y]; rw [map_sub, map_smul, hxw₀, hx0, smul_eq_mul, mul_zero, sub_zero]
  have hyx : L.integralForm y x = 1 := by rw [L.isSymm_integralForm.eq y x, hxy]
  have hyy : L.integralForm y y = 0 := by
    dsimp [y]
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hwx : L.integralForm w₀ x = 1 := by rw [L.isSymm_integralForm.eq w₀ x, hxw₀]
    rw [hww, hxw₀, hwx, hx0]; ring
  let f : (Fin 2 → ℤ) →ₗ[ℤ] L :=
    { toFun := fun a ↦ a 0 • x + a 1 • y
      map_add' := fun a b ↦ by simp [add_smul]; abel
      map_smul' := fun r a ↦ by simp [mul_smul, smul_add] }
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have hsub : (a 0 - b 0) • x + (a 1 - b 1) • y = 0 := by
      have := sub_eq_zero.mpr hab; simpa [f, sub_smul, add_sub_add_comm] using this
    have h0 := congrArg (fun z ↦ L.integralForm z y) hsub
    have h1 := congrArg (fun z ↦ L.integralForm z x) hsub
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, hx0, hxy, hyx, hyy, mul_one, mul_zero, add_zero,
      zero_add] at h0 h1
    ext i; fin_cases i <;> dsimp <;> omega
  let S : Submodule ℤ L := LinearMap.range f
  let eS : (Fin 2 → ℤ) ≃ₗ[ℤ] S := LinearEquiv.ofInjective f hfinj
  have hbijS : Function.Bijective (L.integralForm.restrict S) := by
    have heval (p q : Fin 2 → ℤ) :
        (L.integralForm.restrict S (eS p)) (eS q) = p 0 * q 1 + p 1 * q 0 := by
      change L.integralForm (p 0 • x + p 1 • y) (q 0 • x + q 1 • y) = _
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hx0, hxy, hyx, hyy]; ring
    constructor
    · intro u v huv
      obtain ⟨a, rfl⟩ := eS.surjective u; obtain ⟨b, rfl⟩ := eS.surjective v
      apply congrArg eS
      have h0 := LinearMap.congr_fun huv (eS ![0, 1])
      have h1 := LinearMap.congr_fun huv (eS ![1, 0])
      rw [heval, heval] at h0 h1
      ext i; fin_cases i <;> simp at h0 h1 ⊢ <;> omega
    · intro ψ
      let a : Fin 2 → ℤ := ![ψ (eS ![0, 1]), ψ (eS ![1, 0])]
      refine ⟨eS a, LinearMap.ext fun u ↦ ?_⟩
      obtain ⟨q, rfl⟩ := eS.surjective u
      have hq : q = q 0 • ![1, 0] + q 1 • ![0, 1] := by ext i; fin_cases i <;> simp
      rw [heval, hq, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      simp [a]; ring
  let LS := TauCeti.IntegralLattice.ofIntegralForm (L.integralForm.restrict S)
    (L.isSymm_integralForm.restrict S)
  let L' := TauCeti.IntegralLattice.ofIntegralForm
    (L.integralForm.restrict (L.integralForm.orthogonal S))
    (L.isSymm_integralForm.restrict (L.integralForm.orthogonal S))
  let eSplit : TauCeti.IntegralLattice.Isometry (LS.orthogonalSum L') L :=
    L.orthogonalSplittingIsometry S hbijS
  let bLS : Module.Basis (Fin 2) ℤ LS :=
    (Pi.basisFun ℤ (Fin 2)).map
      (eS.trans (TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv _ _))
  have eHyp : TauCeti.IntegralLattice.Isometry LS TauCeti.IntegralLattice.hyperbolicPlane := by
    refine TauCeti.IntegralLattice.Isometry.ofGramMatrixEq bLS
      TauCeti.IntegralLattice.hyperbolicPlaneBasis ?_
    rw [TauCeti.IntegralLattice.gramMatrix_hyperbolicPlaneBasis]; ext i j
    rw [LS.gramMatrix_apply]
    simp only [LS, bLS, Module.Basis.map_apply, LinearEquiv.trans_apply,
      TauCeti.IntegralLattice.ofIntegralForm.integralForm_carrierEquiv,
      LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]
    have heS (v : Fin 2 → ℤ) : (eS v : L) = f v := rfl
    rw [heS, heS]; fin_cases i <;> fin_cases j <;> simp [f, hx0, hxy, hyx, hyy]
  let eTot : TauCeti.IntegralLattice.Isometry L
      (TauCeti.IntegralLattice.hyperbolicPlane.orthogonalSum L') :=
    eSplit.symm.trans (eHyp.orthogonalSum (.refl L'))
  have hEvenSum : (TauCeti.IntegralLattice.hyperbolicPlane.orthogonalSum L').IsEven :=
    (TauCeti.IntegralLattice.Isometry.isEven_iff eTot).mp hEven
  have hEven' : L'.IsEven := ((TauCeti.IntegralLattice.isEven_orthogonalSum_iff _ _).mp hEvenSum).2
  have hUniSum : (TauCeti.IntegralLattice.hyperbolicPlane.orthogonalSum L').IsUnimodular :=
    (TauCeti.IntegralLattice.Isometry.isUnimodular_iff eTot).mp hUni
  have hUni' : L'.IsUnimodular := by
    rw [TauCeti.IntegralLattice.isUnimodular_iff_discriminant_eq_one] at hUniSum ⊢
    rw [TauCeti.IntegralLattice.discriminant_orthogonalSum,
      TauCeti.IntegralLattice.hyperbolicPlane_discriminant, one_mul] at hUniSum
    exact hUniSum
  have hp := TauCeti.IntegralLattice.sigPos_eq_of_equivalent ⟨eTot.toIsometryEquiv⟩
  have hn := TauCeti.IntegralLattice.sigNeg_eq_of_equivalent ⟨eTot.toIsometryEquiv⟩
  rw [TauCeti.IntegralLattice.sigPos_orthogonalSum] at hp
  rw [TauCeti.IntegralLattice.sigNeg_orthogonalSum] at hn
  have hp1 : TauCeti.IntegralLattice.hyperbolicPlane.sigPos = 1 :=
    congrArg Prod.fst TauCeti.IntegralLattice.hyperbolicPlane_signature
  have hn1 : TauCeti.IntegralLattice.hyperbolicPlane.sigNeg = 1 :=
    congrArg (Prod.snd ∘ Prod.snd) TauCeti.IntegralLattice.hyperbolicPlane_signature
  rw [hp1] at hp; rw [hn1] at hn
  have hp' : L'.sigPos + 1 = L.sigPos := by omega
  have hn' : L'.sigNeg + 1 = L.sigNeg := by omega
  exact ⟨_, _, _, L', hEven', hUni', hp', hn', ⟨eTot⟩⟩

private def orthSumCongrLeft {R : Type u} [CommRing R] {I : RingWithInvolution R}
    {P₁ P₂ : QuadraticFormSpace I} (e : P₁.Isometry P₂) (Q : QuadraticFormSpace I) :
    (P₁.orthSum Q).Isometry (P₂.orthSum Q) where
  hom := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks e.hom 0 0 1)
  inv := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks e.inv 0 0 1)
  skew := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks e.skew 0 0 0)
  hom_mul_inv := by
    dsimp [Matrix.reindex]; rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [e.hom_mul_inv, Matrix.fromBlocks_one]
  inv_mul_hom := by
    dsimp [Matrix.reindex]; rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [e.inv_mul_hom, Matrix.fromBlocks_one]
  preserve_psi := by
    rw [qf_orthSum_psi P₁ Q, qf_orthSum_psi P₂ Q, invConj_reindex, epsDual_reindex]
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, invConj_fromBlocks,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [invConj_zero, invConj_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add]
    rw [e.preserve_psi]
    ext i j; obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
    rcases a with a | a <;> rcases b with b | b <;> simp [epsDual_apply]

private theorem peel_hyperbolic_to_e8 :
    ∀ (t : ℕ) {V : Type u} [AddCommGroup V] [Module ℚ V] (L : TauCeti.IntegralLattice V),
      L.IsEven → L.IsUnimodular → L.sigPos = t + 8 → L.sigNeg = t →
      Nonempty (TauCeti.IntegralLattice.Isometry L
        (toIntLattice ((quadraticHyperbolic (.commPlus ℤ) t).orthSum e8QuadraticSpace)))
  | 0, _, _, _, L, hEven, hUni, hPos, hNeg => by
    have hNull : L.sigNull = 0 := by
      by_contra hne
      have hdeg := L.isDegenerate_iff_sigNull_pos.mpr (Nat.pos_of_ne_zero hne)
      exact L.isDegenerate_iff_not_nondegenerate.mp hdeg hUni.nondegenerate
    have hPD : L.IsPosDef :=
      L.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mpr ⟨hNull, hNeg⟩
    have hsum := L.signature_sum_eq_finrank
    rw [← L.finrank_carrier, hPos, hNull, hNeg] at hsum
    obtain ⟨eE8⟩ := hPD.nonempty_isometry_typeE₈RootLattice_of_isEven hUni hEven (by omega)
    let e08 : Fin ((0 + 0) + e8QuadraticSpace.rank) ≃ Fin e8QuadraticSpace.rank :=
      finCongr (Nat.zero_add 8)
    let qIso : ((quadraticHyperbolic (.commPlus ℤ) 0).orthSum e8QuadraticSpace).Isometry
        e8QuadraticSpace := by
      refine permQuadIso e08 ?_
      rw [qf_orthSum_psi]; ext i j
      dsimp only [e08, Matrix.submatrix_apply, Matrix.reindex_apply]
      have hsum_eq (x : Fin e8QuadraticSpace.rank) :
          finSumFinEquiv.symm ((finCongr (Nat.zero_add 8) :
            Fin ((0 + 0) + e8QuadraticSpace.rank) ≃ Fin e8QuadraticSpace.rank).symm x) =
            Sum.inr x := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
        ext; dsimp [finCongr, Fin.natAdd]; omega
      rw [hsum_eq i, hsum_eq j]; rfl
    exact ⟨eE8.symm.trans (e8ToTypeE8Iso.symm.trans (latticeIsoOfQuadIso qIso))⟩
  | t + 1, _, _, _, L, hEven, hUni, hPos, hNeg => by
    have hsum := L.signature_sum_eq_finrank
    rw [← L.finrank_carrier] at hsum
    obtain ⟨W, _, _, L', hEven', hUni', hp', hn', ⟨eSplit⟩⟩ :=
      split_hyperbolicPlane_of_indefinite L hEven hUni (by omega) (by omega) (by omega)
    obtain ⟨eIH⟩ := peel_hyperbolic_to_e8 t L' hEven' hUni' (by omega) (by omega)
    have hisoH : ((quadraticHyperbolic (.commPlus ℤ) 1).orthSum
        ((quadraticHyperbolic (.commPlus ℤ) t).orthSum e8QuadraticSpace)).Isometry
        ((quadraticHyperbolic (.commPlus ℤ) (t + 1)).orthSum e8QuadraticSpace) := by
      let hMain := (quadraticHyperbolicAddIso (R := ℤ) t 1).symm
      let eL : Fin (1 + 1) ⊕ (Fin (t + t) ⊕ Fin e8QuadraticSpace.rank) ≃
          Fin ((1 + 1) + ((t + t) + e8QuadraticSpace.rank)) :=
        (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
      let eR : (Fin (t + t) ⊕ Fin (1 + 1)) ⊕ Fin e8QuadraticSpace.rank ≃
          Fin (((t + t) + (1 + 1)) + e8QuadraticSpace.rank) :=
        (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
      let eMid : Fin (1 + 1) ⊕ (Fin (t + t) ⊕ Fin e8QuadraticSpace.rank) ≃
          (Fin (t + t) ⊕ Fin (1 + 1)) ⊕ Fin e8QuadraticSpace.rank :=
        (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _))
      let eAssoc : ((quadraticHyperbolic (.commPlus ℤ) 1).orthSum
          ((quadraticHyperbolic (.commPlus ℤ) t).orthSum e8QuadraticSpace)).Isometry
          (((quadraticHyperbolic (.commPlus ℤ) t).orthSum
            (quadraticHyperbolic (.commPlus ℤ) 1)).orthSum e8QuadraticSpace) := by
        refine permQuadIso (eL.symm.trans (eMid.trans eR)) ?_
        rw [qf_orthSum_psi, qf_orthSum_psi, qf_orthSum_psi, qf_orthSum_psi]
        ext i j
        obtain ⟨a, rfl⟩ := eR.surjective i; obtain ⟨b, rfl⟩ := eR.surjective j
        dsimp only [eL, eR, Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.trans_apply,
          Equiv.symm_trans_apply, Equiv.symm_symm]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, eMid, Equiv.sumAssoc]
      exact eAssoc.trans (orthSumCongrLeft hMain e8QuadraticSpace)
    exact ⟨eSplit.trans ((hyperbolicOneLatticeIso.symm.orthogonalSum eIH).trans
      ((toIntLatticeOrthSumIso _ _).symm.trans (latticeIsoOfQuadIso hisoH).symm))⟩

/-- **Simply Connected Degree-$0$ Surgery Group Isomorphism**
$\frac{1}{8}\mathrm{sgn} : L_0^h(\mathbb{Z}) \xrightarrow{\sim} \mathbb{Z}$ generated by
$[E_8]$ (`e8QuadraticSpace`) (Wall, *Surgery on Compact Manifolds*, Theorem 5.4;
Milnor–Husemoller, *Symmetric Bilinear Forms*, Chapter II, Theorem 5.3). -/
def l0IntEquivInt : wallLGroup .h (.commPlus ℤ) 0 ≃+ ℤ :=
  let invMap : ℤ →+ evenWallLGroup .h (.commPlus ℤ) :=
    zmultiplesHom _ (freeWallOf e8QuadraticSpace)
  let evenEquiv : evenWallLGroup .h (.commPlus ℤ) ≃+ ℤ :=
    AddMonoidHom.toAddEquiv divEightSigHom invMap
      (DFunLike.ext _ _ fun z ↦ by
        have he8 : divEightSigHom (freeWallOf e8QuadraticSpace) = 1 := by
          rw [divEightSigHom_freeWallOf, sig_e8QuadraticSpace.1, sig_e8QuadraticSpace.2]; norm_num
        change invMap (divEightSigHom z) = z
        suffices hker : ∀ w : evenWallLGroup .h (.commPlus ℤ), divEightSigHom w = 0 → w = 0 by
          have hdiff : divEightSigHom (z - invMap (divEightSigHom z)) = 0 := by
            rw [map_sub]; dsimp [invMap]; rw [map_zsmul, he8, smul_eq_mul, mul_one, sub_self]
          exact (sub_eq_zero.mp (hker _ hdiff)).symm
        intro w hw; obtain ⟨F, rfl⟩ := exists_freeWallOf_eq w
        obtain ⟨d, hd⟩ := evenUnimodular_signature_dvd_eight (toIntLattice F)
          (isEven_toIntLattice F) (isUnimodular_toIntLattice F)
        have hd0 : d = 0 := by
          rw [divEightSigHom_freeWallOf, hd, Int.mul_ediv_cancel_left _ (by norm_num)] at hw
          exact hw
        have hsig_eq : (toIntLattice F).sigPos = (toIntLattice F).sigNeg := by
          rw [hd0, mul_zero] at hd; omega
        let m := (toIntLattice F).sigNeg
        let Stab := (F.orthSum e8QuadraticSpace).orthSum (quadraticHyperbolic (.commPlus ℤ) 1)
        have hStab_pos : (toIntLattice Stab).sigPos = (m + 1) + 8 := by
          rw [(sig_toIntLattice_orthSum _ _).1, (sig_toIntLattice_orthSum _ _).1,
            sig_e8QuadraticSpace.1, sig_hyperbolicOneLattice.1, hsig_eq]
        have hStab_neg : (toIntLattice Stab).sigNeg = m + 1 := by
          rw [(sig_toIntLattice_orthSum _ _).2, (sig_toIntLattice_orthSum _ _).2,
            sig_e8QuadraticSpace.2, sig_hyperbolicOneLattice.2]
        obtain ⟨ePeel⟩ := peel_hyperbolic_to_e8 (m + 1) (toIntLattice Stab)
          (isEven_toIntLattice Stab) (isUnimodular_toIntLattice Stab) hStab_pos hStab_neg
        have hwall := freeWallOf_congr (quadIsoOfLatticeIso ePeel); dsimp only [Stab] at hwall
        rw [freeWallOf_orthSum, freeWallOf_orthSum, freeWallOf_orthSum, freeWallOf_hyperbolic,
          freeWallOf_hyperbolic, add_zero, zero_add] at hwall
        exact add_right_cancel (hwall.trans (zero_add _).symm))
      (DFunLike.ext _ _ fun n ↦ by
        have he8 : divEightSigHom (freeWallOf e8QuadraticSpace) = 1 := by
          rw [divEightSigHom_freeWallOf, sig_e8QuadraticSpace.1, sig_e8QuadraticSpace.2]; norm_num
        change divEightSigHom (n • freeWallOf e8QuadraticSpace) = n
        rw [map_zsmul, he8, smul_eq_mul, mul_one])
  (wallLGroupMod4Congr .h (.commPlus ℤ) (by decide : modFourFin 0 = ⟨0, by decide⟩)).trans evenEquiv

theorem l0_int_equiv_int : Nonempty (wallLGroup .h (.commPlus ℤ) 0 ≃+ ℤ) :=
  ⟨l0IntEquivInt⟩

/-- Combined simply connected even surgery group isomorphisms
$(L_2^h(\mathbb{Z}) \simeq_+ \mathbb{Z}/2\mathbb{Z}) \times (L_0^h(\mathbb{Z}) \simeq_+
\mathbb{Z})$. -/
def l2AndL0IntEquiv :
    (wallLGroup .h (.commPlus ℤ) 2 ≃+ ZMod 2) × (wallLGroup .h (.commPlus ℤ) 0 ≃+ ℤ) :=
  (l2IntEquivZMod2, l0IntEquivInt)

theorem l2_and_l0_int_equiv :
    Nonempty ((wallLGroup .h (.commPlus ℤ) 2 ≃+ ZMod 2) ×
      (wallLGroup .h (.commPlus ℤ) 0 ≃+ ℤ)) :=
  ⟨l2AndL0IntEquiv⟩

end SignatureAndE8

end SurgeryLGroup
