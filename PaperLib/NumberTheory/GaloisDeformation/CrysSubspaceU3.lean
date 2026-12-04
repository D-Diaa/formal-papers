module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Crystalline Selmer Subspaces for Multiprime Reducible Rank-3 Unitary Representations

Following Bellaïche (2003), Theorem 1, and Bellaïche–Chenevier (2009), §1.5, Theorem 6.8.4,
Chapter 8, and Theorem 8.4.2, this module formalizes upper-triangular rank-3 Galois extensions of
a character $\chi_1$ by a two-dimensional representation $\rho_2$, polarized conjugate-self-dual
unitary involution compatibility, Bloch–Kato unramified and Fontaine–Laffaille crystalline local
Selmer conditions, and $t$-dimensional crystalline Selmer subspaces inside
$H^1_f(G, \mathrm{Hom}(\chi_1, \rho_2))$ spanned by $t$ transversal minimal-prime cocycles.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.CrysSubspaceU3

private theorem vec2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  exacts [h0, h1]

private theorem mat3_ext {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01, h02]
  · fin_cases j
    exacts [h10, h11, h12]
  · fin_cases j
    exacts [h20, h21, h22]

section InternalRingHelpers
variable {R : Type*} [CommRing R]
private theorem mulVec_fin2_apply (M : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) (i : Fin 2) :
    M.mulVec v i = M i 0 * v 0 + M i 1 * v 1 := Fin.sum_univ_two fun j ↦ M i j * v j
private theorem mul_fin2_apply (A B : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply]
  exact Fin.sum_univ_two fun k ↦ A i k * B k j
private theorem mul_fin3_apply (A B : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply]
  exact Fin.sum_univ_three fun k ↦ A i k * B k j
private theorem dotProduct_mulVec_transpose (u : Fin 2 → R) (M : Matrix (Fin 2) (Fin 2) R)
    (v : Fin 2 → R) : dotProduct u (M.mulVec v) = dotProduct (M.transpose.mulVec u) v := by
  simp only [dotProduct, Fin.sum_univ_two, mulVec_fin2_apply, Matrix.transpose_apply]
  ring
private def upperTri3 (A : Matrix (Fin 2) (Fin 2) R) (u : Fin 2 → R) (d : R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![A 0 0, A 0 1, u 0], ![A 1 0, A 1 1, u 1], ![0, 0, d]]
private theorem upperTri3_one : upperTri3 (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 :=
  mat3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem upperTri3_mul (A₁ A₂ : Matrix (Fin 2) (Fin 2) R)
    (u₁ u₂ : Fin 2 → R) (d₁ d₂ : R) :
    upperTri3 A₁ u₁ d₁ * upperTri3 A₂ u₂ d₂ =
      upperTri3 (A₁ * A₂) (A₁.mulVec u₂ + d₂ • u₁) (d₁ * d₂) := by
  refine mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [upperTri3, mul_fin3_apply, mul_fin2_apply, mulVec_fin2_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
end InternalRingHelpers

/-! ### 1. Rank-3 Upper-Triangular Extension Cocycles, Coboundaries, and Unitary Duality -/

/-- A pair $(\rho_2, \chi_1)$ of a rank-2 representation and a unit-valued character. -/
structure ExtRepresentationPair (K G : Type*) [CommRing K] [Monoid G] where
  /-- Upper-left two-dimensional representation $\rho_2 : G \to \mathrm{GL}_2(K)$. -/
  rho2 : G →* Matrix.GeneralLinearGroup (Fin 2) K
  /-- Lower-right character $\chi_1 : G \to K^\times$. -/
  chi1 : G →* Kˣ

section ExtensionAlgebra
variable {K G : Type*} [CommRing K] [Monoid G]
/-- Extensionality for `ExtRepresentationPair`. -/
@[scoped ext]
theorem extRepresentationPair_ext {P₁ P₂ : ExtRepresentationPair K G}
    (hρ : P₁.rho2 = P₂.rho2) (hχ : P₁.chi1 = P₂.chi1) : P₁ = P₂ := by
  rcases P₁ with ⟨_, _⟩
  rcases P₂ with ⟨_, _⟩
  congr
/-- Block upper-triangular $3 \times 3$ matrix $E_c(g)$ with blocks $\rho_2(g), c(g), \chi_1(g)$. -/
def extBlockMatrix (P : ExtRepresentationPair K G) (c : G → Fin 2 → K) (g : G) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![(P.rho2 g).val 0 0, (P.rho2 g).val 0 1, c g 0],
    ![(P.rho2 g).val 1 0, (P.rho2 g).val 1 1, c g 1], ![0, 0, (P.chi1 g).val]]
private theorem extBlockMatrix_eq_upperTri3 (P : ExtRepresentationPair K G)
    (c : G → Fin 2 → K) (g : G) :
    extBlockMatrix P c g = upperTri3 (P.rho2 g).val (c g) (P.chi1 g).val := rfl
/-- Upper-right $2 \times 1$ column entry of `extBlockMatrix P c g`. -/
@[scoped simp]
theorem extBlockMatrix_castSucc_two (P : ExtRepresentationPair K G)
    (c : G → Fin 2 → K) (g : G) (i : Fin 2) : extBlockMatrix P c g i.castSucc 2 = c g i := by
  fin_cases i
  exacts [rfl, rfl]
/-- Matrix trace of `extBlockMatrix P c g` equals $\mathrm{tr}(\rho_2(g)) + \chi_1(g)$. -/
theorem trace_extBlockMatrix (P : ExtRepresentationPair K G) (c : G → Fin 2 → K) (g : G) :
    (extBlockMatrix P c g).trace = ((P.rho2 g).val).trace + (P.chi1 g).val := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  rfl
/-- Matrix determinant of `extBlockMatrix P c g` equals $\det(\rho_2(g)) \cdot \chi_1(g)$. -/
theorem det_extBlockMatrix (P : ExtRepresentationPair K G) (c : G → Fin 2 → K) (g : G) :
    (extBlockMatrix P c g).det = ((P.rho2 g).val).det * (P.chi1 g).val := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [extBlockMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring
/-- Twisted $1$-cocycle law $c(gh) = \rho_2(g)\,c(h) + \chi_1(h)\,c(g)$ for all $g, h \in G$. -/
def IsExtCocycle (P : ExtRepresentationPair K G) (c : G → Fin 2 → K) : Prop :=
  ∀ g h : G, c (g * h) = (P.rho2 g).val.mulVec (c h) + (P.chi1 h).val • c g
/-- Multiplicativity of $E_c$ is equivalent to the twisted $1$-cocycle law `IsExtCocycle P c`. -/
theorem extBlockMatrix_mul_iff_isExtCocycle (P : ExtRepresentationPair K G) (c : G → Fin 2 → K) :
    (∀ g h : G, extBlockMatrix P c (g * h) = extBlockMatrix P c g * extBlockMatrix P c h) ↔
      IsExtCocycle P c := by
  refine ⟨fun hmul g h ↦ ?_, fun hc g h ↦ ?_⟩
  · have heq := hmul g h
    rw [extBlockMatrix_eq_upperTri3, extBlockMatrix_eq_upperTri3, extBlockMatrix_eq_upperTri3,
      upperTri3_mul] at heq
    exact vec2_ext (congrArg (fun M ↦ M 0 2) heq) (congrArg (fun M ↦ M 1 2) heq)
  · rw [extBlockMatrix_eq_upperTri3, extBlockMatrix_eq_upperTri3, extBlockMatrix_eq_upperTri3,
      upperTri3_mul, ← Units.val_mul, ← map_mul, ← Units.val_mul, ← map_mul, hc g h]
/-- Every twisted $1$-cocycle vanishes at $1 \in G$. -/
theorem isExtCocycle_map_one {P : ExtRepresentationPair K G} {c : G → Fin 2 → K}
    (hc : IsExtCocycle P c) : c 1 = 0 := by
  have h1 := hc 1 1
  have hχ1 : (P.chi1 1).val = 1 := by rw [map_one, Units.val_one]
  rw [mul_one, map_one, Units.val_one, Matrix.one_mulVec, hχ1, one_smul] at h1
  calc c 1 = c 1 + c 1 - c 1 := (add_sub_cancel_right (c 1) (c 1)).symm
    _ = c 1 - c 1 := by rw [← h1]
    _ = 0 := sub_self (c 1)
/-- For any cocycle `c`, `extBlockMatrix P c 1` is the $3 \times 3$ identity matrix. -/
theorem extBlockMatrix_one_of_isExtCocycle {P : ExtRepresentationPair K G} {c : G → Fin 2 → K}
    (hc : IsExtCocycle P c) : extBlockMatrix P c 1 = 1 := by
  rw [extBlockMatrix_eq_upperTri3, isExtCocycle_map_one hc, map_one, Units.val_one, map_one,
    Units.val_one, upperTri3_one]
/-- Explicit block upper-triangular inverse matrix of `extBlockMatrix P c g`. -/
def extBlockInvMatrix (P : ExtRepresentationPair K G) (c : G → Fin 2 → K) (g : G) :
    Matrix (Fin 3) (Fin 3) K :=
  let Ainv : Matrix (Fin 2) (Fin 2) K := (P.rho2 g).inv
  let dinv : K := (P.chi1 g).inv
  let u : Fin 2 → K := -(dinv • Ainv.mulVec (c g))
  Matrix.of ![![Ainv 0 0, Ainv 0 1, u 0], ![Ainv 1 0, Ainv 1 1, u 1], ![0, 0, dinv]]
/-- Right inverse identity `extBlockMatrix P c g * extBlockInvMatrix P c g = 1`. -/
theorem extBlockMatrix_mul_extBlockInvMatrix (P : ExtRepresentationPair K G)
    (c : G → Fin 2 → K) (g : G) : extBlockMatrix P c g * extBlockInvMatrix P c g = 1 := by
  change upperTri3 (P.rho2 g).val (c g) (P.chi1 g).val *
      upperTri3 (P.rho2 g).inv (-((P.chi1 g).inv • (P.rho2 g).inv.mulVec (c g)))
        (P.chi1 g).inv = 1
  rw [upperTri3_mul, (P.rho2 g).val_inv, (P.chi1 g).val_inv, Matrix.mulVec_neg,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, (P.rho2 g).val_inv, Matrix.one_mulVec,
    neg_add_cancel, upperTri3_one]
/-- Left inverse identity `extBlockInvMatrix P c g * extBlockMatrix P c g = 1`. -/
theorem extBlockInvMatrix_mul_extBlockMatrix (P : ExtRepresentationPair K G)
    (c : G → Fin 2 → K) (g : G) : extBlockInvMatrix P c g * extBlockMatrix P c g = 1 := by
  change upperTri3 (P.rho2 g).inv (-((P.chi1 g).inv • (P.rho2 g).inv.mulVec (c g)))
      (P.chi1 g).inv * upperTri3 (P.rho2 g).val (c g) (P.chi1 g).val = 1
  rw [upperTri3_mul, (P.rho2 g).inv_val, (P.chi1 g).inv_val]
  have hcol : (P.rho2 g).inv.mulVec (c g) +
      (P.chi1 g).val • (-((P.chi1 g).inv • (P.rho2 g).inv.mulVec (c g))) = 0 := by
    rw [smul_neg, smul_smul, (P.chi1 g).val_inv, one_smul, add_neg_cancel]
  rw [hcol, upperTri3_one]
/-- Rank-3 upper-triangular representation $G \to \mathrm{GL}_3(K)$ attached to a cocycle `c`. -/
def extGL3Representation (P : ExtRepresentationPair K G) (c : G → Fin 2 → K)
    (hc : IsExtCocycle P c) : G →* Matrix.GeneralLinearGroup (Fin 3) K where
  toFun g := ⟨extBlockMatrix P c g, extBlockInvMatrix P c g,
    extBlockMatrix_mul_extBlockInvMatrix P c g, extBlockInvMatrix_mul_extBlockMatrix P c g⟩
  map_one' := Units.ext (extBlockMatrix_one_of_isExtCocycle hc)
  map_mul' g h := Units.ext ((extBlockMatrix_mul_iff_isExtCocycle P c).mpr hc g h)
/-- Underlying $3 \times 3$ matrix of `extGL3Representation P c hc g`. -/
@[scoped simp]
theorem extGL3Representation_val (P : ExtRepresentationPair K G) (c : G → Fin 2 → K)
    (hc : IsExtCocycle P c) (g : G) :
    (extGL3Representation P c hc g).val = extBlockMatrix P c g := rfl
/-- Determinant of `extGL3Representation P c hc g` equals $\det(\rho_2(g)) \cdot \chi_1(g)$. -/
theorem det_extGL3Representation (P : ExtRepresentationPair K G) (c : G → Fin 2 → K)
    (hc : IsExtCocycle P c) (g : G) :
    ((extGL3Representation P c hc g).val).det = ((P.rho2 g).val).det * (P.chi1 g).val :=
  det_extBlockMatrix P c g
/-- The $K$-submodule $Z^1(G, \mathrm{Hom}(\chi_1, \rho_2)) \le (G \to \mathrm{Fin}\,2 \to K)$. -/
def extCocycleSubmodule (P : ExtRepresentationPair K G) : Submodule K (G → Fin 2 → K) where
  carrier := {c | IsExtCocycle P c}
  zero_mem' := fun _ _ ↦ by simp only [Pi.zero_apply, Matrix.mulVec_zero, smul_zero, add_zero]
  add_mem' {c₁ c₂} hc₁ hc₂ := fun g h ↦ by
    simp only [Pi.add_apply, hc₁ g h, hc₂ g h, Matrix.mulVec_add, smul_add]
    abel
  smul_mem' r {c} hc := fun g h ↦ by
    simp only [Pi.smul_apply, hc g h, Matrix.mulVec_smul, smul_add]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
/-- Membership in `extCocycleSubmodule P` is equivalent to `IsExtCocycle P c`. -/
@[scoped simp]
theorem mem_extCocycleSubmodule_iff (P : ExtRepresentationPair K G) (c : G → Fin 2 → K) :
    c ∈ extCocycleSubmodule P ↔ IsExtCocycle P c := Iff.rfl
/-- The $K$-linear coboundary operator $\delta(v)(g) = \chi_1(g)\,v - \rho_2(g)\,v$. -/
def coboundaryLinearMap (P : ExtRepresentationPair K G) : (Fin 2 → K) →ₗ[K] (G → Fin 2 → K) where
  toFun v g := (P.chi1 g).val • v - (P.rho2 g).val.mulVec v
  map_add' _ _ := by
    ext g i
    simp only [Pi.add_apply, Pi.sub_apply, smul_add, Matrix.mulVec_add]
    abel
  map_smul' _ _ := by
    ext g i
    simp only [Pi.smul_apply, Pi.sub_apply, RingHom.id_apply, Matrix.mulVec_smul, smul_eq_mul]
    ring
/-- Pointwise evaluation of `coboundaryLinearMap P v g`. -/
@[scoped simp]
theorem coboundaryLinearMap_apply (P : ExtRepresentationPair K G) (v : Fin 2 → K) (g : G) :
    coboundaryLinearMap P v g = (P.chi1 g).val • v - (P.rho2 g).val.mulVec v := rfl
/-- Every coboundary `coboundaryLinearMap P v` satisfies `IsExtCocycle P`. -/
theorem isExtCocycle_coboundaryLinearMap (P : ExtRepresentationPair K G) (v : Fin 2 → K) :
    IsExtCocycle P (coboundaryLinearMap P v) := by
  intro g h
  have hρ : (P.rho2 (g * h)).val = (P.rho2 g).val * (P.rho2 h).val := by rw [map_mul, Units.val_mul]
  have hχ : (P.chi1 (g * h)).val = (P.chi1 g).val * (P.chi1 h).val := by rw [map_mul, Units.val_mul]
  simp only [coboundaryLinearMap_apply, hρ, hχ, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, smul_sub]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
/-- The $K$-submodule $B^1(G, \mathrm{Hom}(\chi_1, \rho_2)) \le (G \to \mathrm{Fin}\,2 \to K)$. -/
def extCoboundarySubmodule (P : ExtRepresentationPair K G) : Submodule K (G → Fin 2 → K) :=
  LinearMap.range (coboundaryLinearMap P)
/-- Every coboundary is a cocycle: $B^1 \le Z^1$. -/
theorem range_coboundary_le_cocycles (P : ExtRepresentationPair K G) :
    extCoboundarySubmodule P ≤ extCocycleSubmodule P := by
  rintro _ ⟨v, rfl⟩
  exact isExtCocycle_coboundaryLinearMap P v
/-- Corestricted $K$-linear coboundary map $(\mathrm{Fin}\,2 \to K) \to_K Z^1$. -/
def coboundaryToCocycleLinearMap (P : ExtRepresentationPair K G) :
    (Fin 2 → K) →ₗ[K] extCocycleSubmodule P where
  toFun v := ⟨coboundaryLinearMap P v, isExtCocycle_coboundaryLinearMap P v⟩
  map_add' v w := Subtype.ext (map_add (coboundaryLinearMap P) v w)
  map_smul' r v := Subtype.ext (map_smul (coboundaryLinearMap P) r v)
/-- The $K$-submodule of coboundaries inside $Z^1(G, \mathrm{Hom}(\chi_1, \rho_2))$. -/
def coboundaryInCocycleSubmodule (P : ExtRepresentationPair K G) :
    Submodule K (extCocycleSubmodule P) := LinearMap.range (coboundaryToCocycleLinearMap P)
/-- Membership in `coboundaryInCocycleSubmodule P`. -/
@[scoped simp]
theorem mem_coboundaryInCocycleSubmodule_iff (P : ExtRepresentationPair K G)
    (c : extCocycleSubmodule P) :
    c ∈ coboundaryInCocycleSubmodule P ↔ ∃ v : Fin 2 → K, coboundaryLinearMap P v = c.1 :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩⟩
end ExtensionAlgebra

/-- Unipotent $3 \times 3$ block upper-triangular matrix $U(v)$. -/
def unipotentUpperMatrix (K : Type*) [CommRing K] (v : Fin 2 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![1, 0, v 0], ![0, 1, v 1], ![0, 0, 1]]
private theorem unipotentUpperMatrix_eq_upperTri3 {K : Type*} [CommRing K] (v : Fin 2 → K) :
    unipotentUpperMatrix K v = upperTri3 1 v 1 := rfl
/-- Multiplicativity $U(v + w) = U(v) U(w)$ for unipotent upper-triangular matrices. -/
theorem unipotentUpperMatrix_add {K : Type*} [CommRing K] (v w : Fin 2 → K) :
    unipotentUpperMatrix K (v + w) = unipotentUpperMatrix K v * unipotentUpperMatrix K w := by
  rw [unipotentUpperMatrix_eq_upperTri3, unipotentUpperMatrix_eq_upperTri3,
    unipotentUpperMatrix_eq_upperTri3, upperTri3_mul, mul_one, mul_one, Matrix.one_mulVec,
    one_smul, add_comm]
/-- Evaluating `unipotentUpperMatrix K` at $0$ gives the $3 \times 3$ identity matrix. -/
@[scoped simp]
theorem unipotentUpperMatrix_zero {K : Type*} [CommRing K] : unipotentUpperMatrix K 0 = 1 :=
  upperTri3_one
/-- Unipotent block matrix $U(v)$ packaged in $\mathrm{GL}_3(K)$ with inverse $U(-v)$. -/
def unipotentUpperGL3 (K : Type*) [CommRing K] (v : Fin 2 → K) :
    Matrix.GeneralLinearGroup (Fin 3) K :=
  ⟨unipotentUpperMatrix K v, unipotentUpperMatrix K (-v),
    by rw [← unipotentUpperMatrix_add, add_neg_cancel, unipotentUpperMatrix_zero],
    by rw [← unipotentUpperMatrix_add, neg_add_cancel, unipotentUpperMatrix_zero]⟩

section ExtensionCohomology
variable {K G : Type*} [CommRing K] [Monoid G]
/-- Unipotent conjugation identity $U(v) E_c(g) U(v)^{-1} = E_{c + \delta v}(g)$. -/
theorem unipotentUpperGL3_conj_extBlockMatrix (P : ExtRepresentationPair K G)
    (c : G → Fin 2 → K) (v : Fin 2 → K) (g : G) :
    (unipotentUpperGL3 K v).val * extBlockMatrix P c g * (unipotentUpperGL3 K v).inv =
      extBlockMatrix P (c + coboundaryLinearMap P v) g := by
  change upperTri3 1 v 1 * upperTri3 (P.rho2 g).val (c g) (P.chi1 g).val * upperTri3 1 (-v) 1 =
    upperTri3 (P.rho2 g).val (c g + coboundaryLinearMap P v g) (P.chi1 g).val
  rw [upperTri3_mul, upperTri3_mul, Matrix.one_mul, Matrix.mul_one, one_mul, mul_one,
    Matrix.one_mulVec, one_smul, Matrix.mulVec_neg, coboundaryLinearMap_apply]
  congr 1
  abel
/-- Unipotent block conjugacy of $E_{c_1}$ and $E_{c_2}$ is equivalent to $c_2 - c_1 \in B^1$. -/
theorem exists_unipotentConj_iff_sub_mem_coboundary (P : ExtRepresentationPair K G)
    (c₁ c₂ : G → Fin 2 → K) :
    (∃ v : Fin 2 → K, ∀ g : G,
      (unipotentUpperGL3 K v).val * extBlockMatrix P c₁ g * (unipotentUpperGL3 K v).inv =
        extBlockMatrix P c₂ g) ↔ c₂ - c₁ ∈ extCoboundarySubmodule P := by
  refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨v, fun g ↦ by
    rw [unipotentUpperGL3_conj_extBlockMatrix, hv, add_sub_cancel]⟩⟩
  rintro ⟨v, hv⟩
  refine ⟨v, ?_⟩
  ext g i
  have hg := hv g
  rw [unipotentUpperGL3_conj_extBlockMatrix] at hg
  have hi := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M i.castSucc 2) hg
  rw [extBlockMatrix_castSucc_two, extBlockMatrix_castSucc_two] at hi
  change c₁ g i + coboundaryLinearMap P v g i = c₂ g i at hi
  simp only [Pi.sub_apply, ← hi]
  ring
/-- First extension cohomology $H^1(G, \mathrm{Hom}(\chi_1, \rho_2)) := Z^1 \mathbin{/} B^1$. -/
def extCohomology (P : ExtRepresentationPair K G) : Type _ :=
  extCocycleSubmodule P ⧸ coboundaryInCocycleSubmodule P
/-- Additive commutative group structure on `extCohomology P`. -/
scoped instance instAddCommGroupExtCohomology (P : ExtRepresentationPair K G) :
    AddCommGroup (extCohomology P) :=
  inferInstanceAs (AddCommGroup (extCocycleSubmodule P ⧸ coboundaryInCocycleSubmodule P))
/-- $K$-module structure on `extCohomology P`. -/
scoped instance instModuleExtCohomology (P : ExtRepresentationPair K G) :
    Module K (extCohomology P) :=
  inferInstanceAs (Module K (extCocycleSubmodule P ⧸ coboundaryInCocycleSubmodule P))
/-- Finite-dimensionality of `extCohomology P` over a field when $G$ is finite. -/
scoped instance instFiniteDimensionalExtCohomology {F : Type*} [Field F] [Finite G]
    (P : ExtRepresentationPair F G) : FiniteDimensional F (extCohomology P) :=
  inferInstanceAs (FiniteDimensional F (extCocycleSubmodule P ⧸ coboundaryInCocycleSubmodule P))
/-- Canonical $K$-linear quotient projection $Z^1 \to_K H^1(G, \mathrm{Hom}(\chi_1, \rho_2))$. -/
def extCohomologyMk (P : ExtRepresentationPair K G) : extCocycleSubmodule P →ₗ[K] extCohomology P :=
  (coboundaryInCocycleSubmodule P).mkQ
/-- `extCohomologyMk P` is surjective. -/
theorem surjective_extCohomologyMk (P : ExtRepresentationPair K G) :
    Function.Surjective (extCohomologyMk P) := Submodule.mkQ_surjective _
/-- The kernel of `extCohomologyMk P` is `coboundaryInCocycleSubmodule P`. -/
theorem ker_extCohomologyMk (P : ExtRepresentationPair K G) :
    LinearMap.ker (extCohomologyMk P) = coboundaryInCocycleSubmodule P := Submodule.ker_mkQ _
/-- Every coboundary projects to $0$ in `extCohomology P`. -/
@[scoped simp]
theorem extCohomologyMk_coboundary (P : ExtRepresentationPair K G) (v : Fin 2 → K) :
    extCohomologyMk P (coboundaryToCocycleLinearMap P v) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
/-- A cocycle projects to $0$ in `extCohomology P` if and only if it is a coboundary. -/
theorem extCohomologyMk_eq_zero_iff (P : ExtRepresentationPair K G) (c : extCocycleSubmodule P) :
    extCohomologyMk P c = 0 ↔ ∃ v : Fin 2 → K, coboundaryLinearMap P v = c.1 := by
  change Submodule.Quotient.mk c = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_coboundaryInCocycleSubmodule_iff]
/-- Cohomology equality is equivalent to unipotent block conjugacy of $E_{c_1}$ and $E_{c_2}$. -/
theorem extCohomologyMk_eq_iff_unipotentConj (P : ExtRepresentationPair K G)
    (c₁ c₂ : extCocycleSubmodule P) :
    extCohomologyMk P c₁ = extCohomologyMk P c₂ ↔
      ∃ v : Fin 2 → K, ∀ g : G,
        (unipotentUpperGL3 K v).val * extBlockMatrix P c₁.1 g * (unipotentUpperGL3 K v).inv =
          extBlockMatrix P c₂.1 g := by
  rw [exists_unipotentConj_iff_sub_mem_coboundary, eq_comm, ← sub_eq_zero, ← map_sub,
    extCohomologyMk_eq_zero_iff]
  rfl
end ExtensionCohomology

/-- Unitary polarization data $(\tau_G, \sigma, J_2)$ on $(G, K)$ and the rank-2 factor. -/
structure PolarizedUnitaryPairing (K G : Type*) [CommRing K] [Monoid G] where
  /-- Group anti-involution $\tau_G : G \to G$. -/
  antiInv : G → G
  /-- Coefficient ring involution $\sigma : K \to+* K$. -/
  conjRing : K →+* K
  /-- Nondegenerate $2 \times 2$ form $J_2 \in \mathrm{GL}_2(K)$ polarizing $\rho_2$. -/
  hermForm : Matrix.GeneralLinearGroup (Fin 2) K

section PolarizedUnitaryAPI
variable {K G : Type*} [CommRing K] [Monoid G]
/-- Extensionality for `PolarizedUnitaryPairing`. -/
@[scoped ext]
theorem polarizedUnitaryPairing_ext {U₁ U₂ : PolarizedUnitaryPairing K G}
    (ha : U₁.antiInv = U₂.antiInv) (hc : U₁.conjRing = U₂.conjRing)
    (hh : U₁.hermForm = U₂.hermForm) : U₁ = U₂ := by
  rcases U₁ with ⟨_, _, _⟩
  rcases U₂ with ⟨_, _, _⟩
  congr
/-- Conjugate-self-duality compatibility of $(\rho_2, \chi_1)$ with $(\tau_G, \sigma, J_2)$. -/
def IsPolarizedExtPair (P : ExtRepresentationPair K G) (U : PolarizedUnitaryPairing K G) : Prop :=
  (∀ g h : G, U.antiInv (g * h) = U.antiInv h * U.antiInv g) ∧
    (∀ g : G, U.antiInv (U.antiInv g) = g) ∧ (∀ x : K, U.conjRing (U.conjRing x) = x) ∧
    (∀ g : G, U.hermForm.val * ((P.rho2 (U.antiInv g)).val.map U.conjRing) =
        (P.rho2 g).val.transpose * U.hermForm.val ∧
      U.conjRing ((P.chi1 (U.antiInv g)).val) = (P.chi1 g).val)
/-- Lower-left $1 \times 2$ block cocycle condition for $\ell : G \to \mathrm{Fin}\,2 \to K$. -/
def IsLowerExtCocycle (P : ExtRepresentationPair K G) (ℓ : G → Fin 2 → K) : Prop :=
  ∀ g h : G, ℓ (g * h) = ((P.rho2 h).val.transpose).mulVec (ℓ g) + (P.chi1 g).val • ℓ h
/-- Conjugate-dual lower-left cochain $c^\dagger(g) := J_2\,\sigma(c(\tau_G(g)))$. -/
def polarizedDualCochain (U : PolarizedUnitaryPairing K G) (c : G → Fin 2 → K) : G → Fin 2 → K :=
  fun g ↦ U.hermForm.val.mulVec (fun i ↦ U.conjRing (c (U.antiInv g) i))
/-- Lower-left principal coboundary $g \mapsto \chi_1(g)\,w - \rho_2(g)^T\,w$. -/
def lowerCoboundaryMap (P : ExtRepresentationPair K G) (w : Fin 2 → K) (g : G) : Fin 2 → K :=
  (P.chi1 g).val • w - ((P.rho2 g).val.transpose).mulVec w
/-- Under `IsPolarizedExtPair P U`, `polarizedDualCochain U` maps cocycles to lower cocycles. -/
theorem isLowerExtCocycle_polarizedDualCochain {P : ExtRepresentationPair K G}
    {U : PolarizedUnitaryPairing K G} (hPU : IsPolarizedExtPair P U) {c : G → Fin 2 → K}
    (hc : IsExtCocycle P c) : IsLowerExtCocycle P (polarizedDualCochain U c) := by
  intro g h
  rcases hPU with ⟨hanti, _, _, hpol⟩
  have hmap : (fun i ↦ U.conjRing (c (U.antiInv (g * h)) i)) =
      ((P.rho2 (U.antiInv h)).val.map U.conjRing).mulVec
        (fun i ↦ U.conjRing (c (U.antiInv g) i)) +
      (P.chi1 g).val • (fun i ↦ U.conjRing (c (U.antiInv h) i)) := by
    rw [hanti g h]
    ext i
    have hi := congrFun (hc (U.antiInv h) (U.antiInv g)) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_fin2_apply] at hi ⊢
    rw [hi, map_add, map_add, map_mul, map_mul, map_mul, (hpol g).2]
    rfl
  simp only [polarizedDualCochain]
  rw [hmap, Matrix.mulVec_add, Matrix.mulVec_mulVec, (hpol h).1, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_smul]
/-- Under `IsPolarizedExtPair P U`, `polarizedDualCochain U` maps coboundaries to lower ones. -/
theorem polarizedDualCochain_coboundary {P : ExtRepresentationPair K G}
    {U : PolarizedUnitaryPairing K G} (hPU : IsPolarizedExtPair P U) (v : Fin 2 → K) :
    polarizedDualCochain U (coboundaryLinearMap P v) =
      lowerCoboundaryMap P (U.hermForm.val.mulVec (fun i ↦ U.conjRing (v i))) := by
  rcases hPU with ⟨_, _, _, hpol⟩
  ext g i
  have hstep : (fun j ↦ U.conjRing (coboundaryLinearMap P v (U.antiInv g) j)) =
      (P.chi1 g).val • (fun j ↦ U.conjRing (v j)) -
        ((P.rho2 (U.antiInv g)).val.map U.conjRing).mulVec (fun j ↦ U.conjRing (v j)) := by
    ext j
    simp only [coboundaryLinearMap_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mulVec_fin2_apply, map_sub, map_add, map_mul, (hpol g).2]
    rfl
  have hvec : U.hermForm.val.mulVec
        (fun j ↦ U.conjRing (coboundaryLinearMap P v (U.antiInv g) j)) =
      lowerCoboundaryMap P (U.hermForm.val.mulVec (fun j ↦ U.conjRing (v j))) g := by
    rw [hstep, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, (hpol g).1,
      ← Matrix.mulVec_mulVec]
    rfl
  exact congrFun hvec i
end PolarizedUnitaryAPI

/-! ### 2. Bloch–Kato Local Selmer Conditions & Fontaine–Laffaille Purity -/

section RestrictionAndWeights
variable {K G H : Type*} [CommRing K] [Monoid G] [Monoid H]
/-- Pullback of an `ExtRepresentationPair` along $\iota : H \to^* G$. -/
def pullbackExtPair (P : ExtRepresentationPair K G) (ι : H →* G) : ExtRepresentationPair K H :=
  ⟨P.rho2.comp ι, P.chi1.comp ι⟩
/-- $K$-linear restriction of cocycles along $\iota : H \to^* G$. -/
def restrictCocycleLinearMap (P : ExtRepresentationPair K G) (ι : H →* G) :
    extCocycleSubmodule P →ₗ[K] extCocycleSubmodule (pullbackExtPair P ι) where
  toFun c := ⟨fun h ↦ c.1 (ι h), fun h₁ h₂ ↦ by
    change c.1 (ι (h₁ * h₂)) =
      (P.rho2 (ι h₁)).val.mulVec (c.1 (ι h₂)) + (P.chi1 (ι h₂)).val • c.1 (ι h₁)
    rw [map_mul]
    exact c.2 (ι h₁) (ι h₂)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Restriction of cocycles maps global coboundaries into local coboundaries. -/
theorem coboundary_le_comap_restrictCocycle (P : ExtRepresentationPair K G) (ι : H →* G) :
    coboundaryInCocycleSubmodule P ≤
      (coboundaryInCocycleSubmodule (pullbackExtPair P ι)).comap
        (restrictCocycleLinearMap P ι) := by
  rintro _ ⟨v, rfl⟩
  rw [Submodule.mem_comap, mem_coboundaryInCocycleSubmodule_iff]
  exact ⟨v, rfl⟩
/-- $K$-linear restriction map on extension cohomology along $\iota : H \to^* G$. -/
def restrictCohomologyLinearMap (P : ExtRepresentationPair K G) (ι : H →* G) :
    extCohomology P →ₗ[K] extCohomology (pullbackExtPair P ι) :=
  Submodule.mapQ (coboundaryInCocycleSubmodule P)
    (coboundaryInCocycleSubmodule (pullbackExtPair P ι))
    (restrictCocycleLinearMap P ι) (coboundary_le_comap_restrictCocycle P ι)
/-- Evaluation of `restrictCohomologyLinearMap P ι` on `extCohomologyMk P c`. -/
@[scoped simp]
theorem restrictCohomologyLinearMap_mk (P : ExtRepresentationPair K G) (ι : H →* G)
    (c : extCocycleSubmodule P) :
    restrictCohomologyLinearMap P ι (extCohomologyMk P c) =
      extCohomologyMk (pullbackExtPair P ι) (restrictCocycleLinearMap P ι c) := rfl
/-- When $\rho_2(g) = 1$ and $\chi_1(g) = 1$, every coboundary vanishes at $g$. -/
theorem coboundaryLinearMap_eq_zero_of_unramified {P : ExtRepresentationPair K G} {g : G}
    (hρ : P.rho2 g = 1) (hχ : P.chi1 g = 1) (v : Fin 2 → K) : coboundaryLinearMap P v g = 0 := by
  rw [coboundaryLinearMap_apply, hρ, hχ, Units.val_one, Units.val_one, one_smul,
    Matrix.one_mulVec, sub_self]
/-- Fontaine–Laffaille regular Hodge–Tate weight condition ($5 \le p$, $w_3 + 2 \le p + w_1$). -/
def IsFontaineLaffailleRegular (p w1 w2 w3 : ℕ) : Prop :=
  5 ≤ p ∧ w1 < w2 ∧ w2 < w3 ∧ w3 + 2 ≤ p + w1
/-- Guarded subtraction reformulation $w_3 - w_1 + 2 \le p$ when $w_1 \le w_3$. -/
theorem isFontaineLaffailleRegular_iff_sub {p w1 w2 w3 : ℕ} (hw13 : w1 ≤ w3) :
    IsFontaineLaffailleRegular p w1 w2 w3 ↔
      5 ≤ p ∧ w1 < w2 ∧ w2 < w3 ∧ w3 - w1 + 2 ≤ p := by
  unfold IsFontaineLaffailleRegular
  omega
/-- Primes $p < 5$ fail `IsFontaineLaffailleRegular`. -/
theorem not_isFontaineLaffailleRegular_of_lt_five {p w1 w2 w3 : ℕ} (hp : p < 5) :
    ¬ IsFontaineLaffailleRegular p w1 w2 w3 := fun h ↦ absurd h.1 (by omega)
/-- Weight triples with $p + w_1 < w_3 + 2$ fail `IsFontaineLaffailleRegular`. -/
theorem not_isFontaineLaffailleRegular_of_span_gt {p w1 w2 w3 : ℕ} (hspan : p + w1 < w3 + 2) :
    ¬ IsFontaineLaffailleRegular p w1 w2 w3 := fun h ↦ absurd h.2.2.2 (by omega)
end RestrictionAndWeights

/-- Global Bloch–Kato local Selmer data specifying residue prime $p$, Hodge–Tate weights,
inertia homomorphisms outside $S$, and decomposition data at $v \mid p$. -/
structure BlochKatoSelmerFilter (K G : Type*) [CommRing K] [Monoid G]
    (W V : Type*) (Iw : W → Type*) [∀ w, Monoid (Iw w)]
    (Gv : V → Type*) [∀ v, Monoid (Gv v)] where
  /-- Residue characteristic $p$. -/
  primeP : ℕ
  /-- Lowest Hodge–Tate weight $w_1$. -/
  weight1 : ℕ
  /-- Middle Hodge–Tate weight $w_2$. -/
  weight2 : ℕ
  /-- Highest Hodge–Tate weight $w_3$. -/
  weight3 : ℕ
  /-- Local inertia homomorphisms $\iota_w : I_w \to^* G$ for places $w \notin S$. -/
  inertiaHom : ∀ w : W, Iw w →* G
  /-- Local decomposition homomorphisms $\iota_v : G_v \to^* G$ for places $v \mid p$. -/
  decompHom : ∀ v : V, Gv v →* G
  /-- Local crystalline inertia elements $\gamma_v \in G_v$ at $v \mid p$. -/
  crysInertElem : ∀ v : V, Gv v
  /-- Local crystalline Frobenius elements $\varphi_v \in G_v$ at $v \mid p$. -/
  crysFrobElem : ∀ v : V, Gv v
  /-- Local Hodge filtration covectors $h_v \in K^2$ cutting out crystalline extensions at $v$. -/
  hodgeCovector : V → Fin 2 → K

section BlochKatoFilterAPI
variable {K G W V : Type*} [CommRing K] [Monoid G]
  {Iw : W → Type*} [∀ w, Monoid (Iw w)] {Gv : V → Type*} [∀ v, Monoid (Gv v)]
/-- Compatibility of `P` with `F`: Fontaine–Laffaille regularity, unramifiedness outside $S$,
crystalline inertia triviality, and Hodge–Frobenius eigenvector compatibility at $v \mid p$. -/
def IsBlochKatoCompatible (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) : Prop :=
  IsFontaineLaffailleRegular F.primeP F.weight1 F.weight2 F.weight3 ∧
    (∀ (w : W) (γ : Iw w), P.rho2 (F.inertiaHom w γ) = 1 ∧ P.chi1 (F.inertiaHom w γ) = 1) ∧
    (∀ v : V, P.rho2 (F.decompHom v (F.crysInertElem v)) = 1 ∧
      P.chi1 (F.decompHom v (F.crysInertElem v)) = 1) ∧
    (∀ v : V,
      ((P.rho2 (F.decompHom v (F.crysFrobElem v))).val.transpose).mulVec (F.hodgeCovector v) =
        (P.chi1 (F.decompHom v (F.crysFrobElem v))).val • F.hodgeCovector v)
/-- Unramified cohomology submodule $H^1_{\mathrm{ur}}(G, \mathrm{Hom}(\chi_1, \rho_2)) \le H^1$. -/
def unramifiedCohomologySubmodule (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) : Submodule K (extCohomology P) where
  carrier := {ξ | ∀ w : W, restrictCohomologyLinearMap P (F.inertiaHom w) ξ = 0}
  zero_mem' := fun w ↦ map_zero (restrictCohomologyLinearMap P (F.inertiaHom w))
  add_mem' {ξ₁ ξ₂} h₁ h₂ := fun w ↦ by rw [map_add, h₁ w, h₂ w, add_zero]
  smul_mem' r {ξ} hξ := fun w ↦ by rw [map_smul, hξ w, smul_zero]
/-- Membership in `unramifiedCohomologySubmodule P F`. -/
@[scoped simp]
theorem mem_unramifiedCohomologySubmodule_iff (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) (ξ : extCohomology P) :
    ξ ∈ unramifiedCohomologySubmodule P F ↔
      ∀ w : W, restrictCohomologyLinearMap P (F.inertiaHom w) ξ = 0 := Iff.rfl
/-- Under unramifiedness outside $S$, $[c] \in H^1_{\mathrm{ur}}$ iff $c$ vanishes on all $I_w$. -/
theorem extCohomologyMk_mem_unramified_iff {P : ExtRepresentationPair K G}
    {F : BlochKatoSelmerFilter K G W V Iw Gv}
    (hur : ∀ (w : W) (γ : Iw w), P.rho2 (F.inertiaHom w γ) = 1 ∧ P.chi1 (F.inertiaHom w γ) = 1)
    (c : extCocycleSubmodule P) :
    extCohomologyMk P c ∈ unramifiedCohomologySubmodule P F ↔
      ∀ (w : W) (γ : Iw w), c.1 (F.inertiaHom w γ) = 0 := by
  rw [mem_unramifiedCohomologySubmodule_iff]
  refine ⟨fun h w γ ↦ ?_, fun h w ↦ ?_⟩
  · have hw := h w
    rw [restrictCohomologyLinearMap_mk, extCohomologyMk_eq_zero_iff] at hw
    rcases hw with ⟨v, hv⟩
    have hvγ := congrFun hv γ
    have hz : coboundaryLinearMap (pullbackExtPair P (F.inertiaHom w)) v γ = 0 :=
      coboundaryLinearMap_eq_zero_of_unramified (hur w γ).1 (hur w γ).2 v
    rw [hz] at hvγ
    exact hvγ.symm
  · rw [restrictCohomologyLinearMap_mk, extCohomologyMk_eq_zero_iff]
    refine ⟨0, ?_⟩
    ext γ i
    rw [map_zero]
    exact (congrFun (h w γ) i).symm
/-- Local Fontaine–Laffaille crystalline cocycle submodule $Z^1_f(G_v) \le Z^1(G_v)$. -/
def localCrysCocycleSubmodule (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) (v : V) :
    Submodule K (extCocycleSubmodule (pullbackExtPair P (F.decompHom v))) where
  carrier := {cv | cv.1 (F.crysInertElem v) = 0 ∧
    dotProduct (F.hodgeCovector v) (cv.1 (F.crysFrobElem v)) = 0}
  zero_mem' := ⟨rfl, dotProduct_zero (F.hodgeCovector v)⟩
  add_mem' {c₁ c₂} h₁ h₂ := ⟨by simp [h₁.1, h₂.1],
    by simp [dotProduct_add, h₁.2, h₂.2]⟩
  smul_mem' r {cv} hcv := ⟨by simp [hcv.1],
    by simp [dotProduct_smul, hcv.2]⟩
/-- Membership in `localCrysCocycleSubmodule P F v`. -/
@[scoped simp]
theorem mem_localCrysCocycleSubmodule_iff (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) (v : V)
    (cv : extCocycleSubmodule (pullbackExtPair P (F.decompHom v))) :
    cv ∈ localCrysCocycleSubmodule P F v ↔ cv.1 (F.crysInertElem v) = 0 ∧
      dotProduct (F.hodgeCovector v) (cv.1 (F.crysFrobElem v)) = 0 := Iff.rfl
/-- Under `IsBlochKatoCompatible P F`, $B^1(G_v) \le Z^1_f(G_v)$. -/
theorem coboundary_le_localCrysCocycleSubmodule {P : ExtRepresentationPair K G}
    {F : BlochKatoSelmerFilter K G W V Iw Gv} (hcomp : IsBlochKatoCompatible P F) (v : V) :
    coboundaryInCocycleSubmodule (pullbackExtPair P (F.decompHom v)) ≤
      localCrysCocycleSubmodule P F v := by
  rintro _ ⟨u, rfl⟩
  rw [mem_localCrysCocycleSubmodule_iff]
  refine ⟨coboundaryLinearMap_eq_zero_of_unramified (hcomp.2.2.1 v).1 (hcomp.2.2.1 v).2 u, ?_⟩
  change dotProduct (F.hodgeCovector v)
    (coboundaryLinearMap (pullbackExtPair P (F.decompHom v)) u (F.crysFrobElem v)) = 0
  rw [coboundaryLinearMap_apply, dotProduct_sub, dotProduct_smul, dotProduct_mulVec_transpose]
  have heig : ((pullbackExtPair P (F.decompHom v)).rho2 (F.crysFrobElem v)).val.transpose.mulVec
      (F.hodgeCovector v) =
      ((pullbackExtPair P (F.decompHom v)).chi1 (F.crysFrobElem v)).val • F.hodgeCovector v :=
    hcomp.2.2.2 v
  rw [heig, smul_dotProduct, sub_self]
/-- Local Fontaine–Laffaille crystalline cohomology subspace $H^1_f(G_v) \le H^1(G_v)$. -/
def localCrysCohomologySubmodule (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) (v : V) :
    Submodule K (extCohomology (pullbackExtPair P (F.decompHom v))) :=
  (localCrysCocycleSubmodule P F v).map (extCohomologyMk (pullbackExtPair P (F.decompHom v)))
/-- Under `IsBlochKatoCompatible P F`, `[cv] ∈ H^1_f(G_v)` iff `cv ∈ Z^1_f(G_v)`. -/
theorem extCohomologyMk_mem_localCrys_iff {P : ExtRepresentationPair K G}
    {F : BlochKatoSelmerFilter K G W V Iw Gv} (hcomp : IsBlochKatoCompatible P F) (v : V)
    (cv : extCocycleSubmodule (pullbackExtPair P (F.decompHom v))) :
    extCohomologyMk (pullbackExtPair P (F.decompHom v)) cv ∈
        localCrysCohomologySubmodule P F v ↔ cv ∈ localCrysCocycleSubmodule P F v := by
  refine ⟨?_, fun hcv ↦ ⟨cv, hcv, rfl⟩⟩
  rintro ⟨w, hw, heq⟩
  have hdiff : cv - w ∈ coboundaryInCocycleSubmodule (pullbackExtPair P (F.decompHom v)) := by
    rw [← ker_extCohomologyMk, LinearMap.mem_ker, map_sub, heq, sub_self]
  have hsum := (localCrysCocycleSubmodule P F v).add_mem
    (coboundary_le_localCrysCocycleSubmodule hcomp v hdiff) hw
  rwa [sub_add_cancel] at hsum
/-- Global Bloch–Kato crystalline Selmer submodule $H^1_f \le H^1$. -/
def crysSelmerH1 (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) : Submodule K (extCohomology P) where
  carrier := {ξ | (∀ w : W, restrictCohomologyLinearMap P (F.inertiaHom w) ξ = 0) ∧
    (∀ v : V, restrictCohomologyLinearMap P (F.decompHom v) ξ ∈ localCrysCohomologySubmodule P F v)}
  zero_mem' := ⟨fun w ↦ map_zero _, fun v ↦
    (map_zero (restrictCohomologyLinearMap P (F.decompHom v))).symm ▸
      (localCrysCohomologySubmodule P F v).zero_mem⟩
  add_mem' {ξ₁ ξ₂} h₁ h₂ := ⟨fun w ↦ by rw [map_add, h₁.1 w, h₂.1 w, add_zero], fun v ↦
    (map_add (restrictCohomologyLinearMap P (F.decompHom v)) ξ₁ ξ₂).symm ▸
      (localCrysCohomologySubmodule P F v).add_mem (h₁.2 v) (h₂.2 v)⟩
  smul_mem' r {ξ} hξ := ⟨fun w ↦ by rw [map_smul, hξ.1 w, smul_zero], fun v ↦
    (map_smul (restrictCohomologyLinearMap P (F.decompHom v)) r ξ).symm ▸
      (localCrysCohomologySubmodule P F v).smul_mem r (hξ.2 v)⟩
/-- Membership characterization for `crysSelmerH1 P F`. -/
@[scoped simp]
theorem mem_crysSelmerH1_iff (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) (ξ : extCohomology P) :
    ξ ∈ crysSelmerH1 P F ↔ (∀ w : W, restrictCohomologyLinearMap P (F.inertiaHom w) ξ = 0) ∧
      (∀ v : V, restrictCohomologyLinearMap P (F.decompHom v) ξ ∈
        localCrysCohomologySubmodule P F v) := Iff.rfl
/-- Inclusion $H^1_f \le H^1_{\mathrm{ur}}$. -/
theorem crysSelmerH1_le_unramifiedCohomology (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) :
    crysSelmerH1 P F ≤ unramifiedCohomologySubmodule P F := fun _ hξ ↦ hξ.1
/-- Representative-independent cocycle criterion for `[c] ∈ crysSelmerH1 P F`. -/
@[scoped simp]
theorem extCohomologyMk_mem_crysSelmerH1_iff {P : ExtRepresentationPair K G}
    {F : BlochKatoSelmerFilter K G W V Iw Gv}
    (hcomp : IsBlochKatoCompatible P F) (c : extCocycleSubmodule P) :
    extCohomologyMk P c ∈ crysSelmerH1 P F ↔
      (∀ (w : W) (γ : Iw w), c.1 (F.inertiaHom w γ) = 0) ∧
      (∀ v : V, c.1 (F.decompHom v (F.crysInertElem v)) = 0 ∧
        dotProduct (F.hodgeCovector v) (c.1 (F.decompHom v (F.crysFrobElem v))) = 0) := by
  rw [mem_crysSelmerH1_iff, ← mem_unramifiedCohomologySubmodule_iff,
    extCohomologyMk_mem_unramified_iff hcomp.2.1]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [restrictCohomologyLinearMap_mk, extCohomologyMk_mem_localCrys_iff hcomp v,
    mem_localCrysCocycleSubmodule_iff]
  rfl
/-- Global crystalline cocycle submodule $Z^1_f(G) \le (G \to \mathrm{Fin}\,2 \to K)$. -/
def globalCrysCocycleSubmodule (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) : Submodule K (G → Fin 2 → K) :=
  ((crysSelmerH1 P F).comap (extCohomologyMk P)).map (extCocycleSubmodule P).subtype
/-- Inclusion $Z^1_f(G) \le Z^1(G)$. -/
theorem globalCrysCocycle_le_cocycles (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) :
    globalCrysCocycleSubmodule P F ≤ extCocycleSubmodule P := by
  rintro _ ⟨c, _, rfl⟩
  exact c.2
/-- Inclusion $B^1(G) \le Z^1_f(G)$. -/
theorem coboundary_le_globalCrysCocycle (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) :
    extCoboundarySubmodule P ≤ globalCrysCocycleSubmodule P F := by
  rintro _ ⟨v, rfl⟩
  refine ⟨coboundaryToCocycleLinearMap P v, ?_, rfl⟩
  change extCohomologyMk P (coboundaryToCocycleLinearMap P v) ∈ crysSelmerH1 P F
  rw [extCohomologyMk_coboundary]
  exact (crysSelmerH1 P F).zero_mem
/-- Canonical surjective $K$-linear projection $Z^1_f(G) \to_K H^1_f(G)$. -/
def globalCrysToSelmerLinearMap (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) :
    globalCrysCocycleSubmodule P F →ₗ[K] crysSelmerH1 P F where
  toFun c := ⟨extCohomologyMk P ⟨c.1, globalCrysCocycle_le_cocycles P F c.2⟩, by
    rcases c.2 with ⟨c₀, hc₀, heq⟩
    have hsub : (⟨c.1, globalCrysCocycle_le_cocycles P F c.2⟩ : extCocycleSubmodule P) = c₀ :=
      Subtype.ext heq.symm
    rw [hsub]
    exact hc₀⟩
  map_add' c₁ c₂ := Subtype.ext (map_add (extCohomologyMk P)
    ⟨c₁.1, globalCrysCocycle_le_cocycles P F c₁.2⟩ ⟨c₂.1, globalCrysCocycle_le_cocycles P F c₂.2⟩)
  map_smul' r c := Subtype.ext (map_smul (extCohomologyMk P) r
    ⟨c.1, globalCrysCocycle_le_cocycles P F c.2⟩)
/-- `globalCrysToSelmerLinearMap P F` is surjective. -/
theorem surjective_globalCrysToSelmerLinearMap (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) :
    Function.Surjective (globalCrysToSelmerLinearMap P F) := by
  intro ξ
  rcases surjective_extCohomologyMk P ξ.1 with ⟨c, hc⟩
  refine ⟨⟨c.1, ⟨c, ?_, rfl⟩⟩, Subtype.ext hc⟩
  change extCohomologyMk P c ∈ crysSelmerH1 P F
  rw [hc]
  exact ξ.2
/-- Exactness of $0 \to B^1(G) \to Z^1_f(G) \to H^1_f(G) \to 0$. -/
theorem ker_globalCrysToSelmerLinearMap (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) :
    LinearMap.ker (globalCrysToSelmerLinearMap P F) =
      (extCoboundarySubmodule P).comap (globalCrysCocycleSubmodule P F).subtype := by
  ext c
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change extCohomologyMk P ⟨c.1, globalCrysCocycle_le_cocycles P F c.2⟩ = 0 ↔ _
  rw [extCohomologyMk_eq_zero_iff, Submodule.mem_comap]
  rfl
/-- Canonical $K$-linear isomorphism $Z^1_f(G) \mathbin{/} B^1(G) \simeq_K H^1_f(G)$. -/
noncomputable def globalCrysQuotientEquivSelmer (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) :
    (globalCrysCocycleSubmodule P F ⧸ LinearMap.ker (globalCrysToSelmerLinearMap P F)) ≃ₗ[K]
      crysSelmerH1 P F :=
  (globalCrysToSelmerLinearMap P F).quotKerEquivOfSurjective
    (surjective_globalCrysToSelmerLinearMap P F)
/-- Evaluation of `globalCrysQuotientEquivSelmer P F` on a quotient class. -/
@[scoped simp]
theorem globalCrysQuotientEquivSelmer_mk (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) (c : globalCrysCocycleSubmodule P F) :
    globalCrysQuotientEquivSelmer P F (Submodule.Quotient.mk c) =
      globalCrysToSelmerLinearMap P F c := rfl
/-- Bijectivity of `globalCrysQuotientEquivSelmer P F`. -/
theorem bijective_globalCrysQuotientEquivSelmer (P : ExtRepresentationPair K G)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) :
    Function.Bijective (globalCrysQuotientEquivSelmer P F) :=
  (globalCrysQuotientEquivSelmer P F).bijective
end BlochKatoFilterAPI

/-- Functoriality under injective linear maps into `crysSelmerH1`. -/
theorem finrank_le_of_injective_into_crysSelmerH1 {K G U W V : Type*} [Field K] [Monoid G]
    [AddCommGroup U] [Module K U] {Iw : W → Type*} [∀ w, Monoid (Iw w)]
    {Gv : V → Type*} [∀ v, Monoid (Gv v)]
    (P : ExtRepresentationPair K G) (F : BlochKatoSelmerFilter K G W V Iw Gv)
    [FiniteDimensional K (crysSelmerH1 P F)]
    (L : U →ₗ[K] crysSelmerH1 P F) (hL : Function.Injective L) :
    Module.finrank K U ≤ Module.finrank K (crysSelmerH1 P F) :=
  LinearMap.finrank_le_finrank_of_injective hL

/-! ### 3. Bellaïche–Chenevier Independent Crystalline $H^1_f$ Subspace from $t$ Minimal Primes -/

/-- Dual evaluation matrix $A_{i, j} = \varphi_j(v_i)$ against $t$ linear functionals. -/
def dualPairingMatrix {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {t : ℕ}
    (v : Fin t → M) (φ : Fin t → (M →ₗ[K] K)) : Matrix (Fin t) (Fin t) K :=
  Matrix.of fun i j ↦ φ j (v i)
/-- Entrywise evaluation of `dualPairingMatrix v φ`. -/
@[scoped simp]
theorem dualPairingMatrix_apply {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    {t : ℕ} (v : Fin t → M) (φ : Fin t → (M →ₗ[K] K)) (i j : Fin t) :
    dualPairingMatrix v φ i j = φ j (v i) := rfl
/-- Dual-functional transversality: `IsUnit (dualPairingMatrix v φ).det` implies independence. -/
theorem linearIndependent_of_isUnit_det_pairing
    {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {t : ℕ}
    {v : Fin t → M} {φ : Fin t → (M →ₗ[K] K)}
    (hdet : IsUnit (dualPairingMatrix v φ).det) : LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let A := dualPairingMatrix v φ
  have hmul : A.transpose.mulVec a = 0 := by
    ext j
    simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      dualPairingMatrix_apply, Pi.zero_apply]
    have hj := congrArg (φ j) ha
    rw [map_sum, map_zero] at hj
    simpa only [map_smul, smul_eq_mul, mul_comm (a _)] using hj
  have hadj : (A.transpose.adjugate * A.transpose).mulVec a = 0 := by
    rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  intro i
  have hi := congrFun hadj i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  rcases hdet with ⟨u, hu⟩
  change A.det * a i = 0 at hi
  rw [← hu] at hi
  have hcan := congrArg (fun x : K ↦ u.inv * x) hi
  simp only [mul_zero] at hcan
  rw [← mul_assoc, u.inv_val, one_mul] at hcan
  exact hcan
/-- Determinant of an upper-triangular $t \times t$ matrix with unit diagonal entries is a unit. -/
theorem isUnit_det_of_upperTriangular_units {K : Type*} [CommRing K] {t : ℕ}
    {A : Matrix (Fin t) (Fin t) K} (htri : A.BlockTriangular id)
    (hdiag : ∀ i : Fin t, IsUnit (A i i)) : IsUnit A.det := by
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_induction (fun i : Fin t ↦ A i i) IsUnit (fun _ _ ↦ IsUnit.mul)
    isUnit_one (fun i _ ↦ hdiag i)

/-- Multiprime cocycle and Frobenius-dual separation family of rank $t$. -/
structure MultiprimeCocycleFamily (K G : Type*) [CommRing K] [Monoid G] (t : ℕ) where
  /-- Underlying reducible residual pair $(\rho_2, \chi_1)$. -/
  pair : ExtRepresentationPair K G
  /-- Off-diagonal congruence cochains $c_i : G \to \mathrm{Fin}\,2 \to K$. -/
  cocycle : Fin t → G → Fin 2 → K
  /-- Frobenius elements $g_j \in G$ separating the minimal-prime cocycle classes. -/
  frobElem : Fin t → G
  /-- Dual covectors $\ell_j \in K^2$ pairing against $c_i(g_j)$. -/
  dualCovec : Fin t → Fin 2 → K

section MultiprimeFamilyAPI
variable {K G W V : Type*} [CommRing K] [Monoid G] {t : ℕ}
  {Iw : W → Type*} [∀ w, Monoid (Iw w)] {Gv : V → Type*} [∀ v, Monoid (Gv v)]
/-- Extensionality for `MultiprimeCocycleFamily`. -/
@[scoped ext]
theorem multiprimeCocycleFamily_ext {M₁ M₂ : MultiprimeCocycleFamily K G t}
    (hp : M₁.pair = M₂.pair) (hc : M₁.cocycle = M₂.cocycle)
    (hf : M₁.frobElem = M₂.frobElem) (hd : M₁.dualCovec = M₂.dualCovec) : M₁ = M₂ := by
  rcases M₁ with ⟨_, _, _, _⟩
  rcases M₂ with ⟨_, _, _, _⟩
  congr
/-- Every component cochain $c_i$ satisfies `IsExtCocycle M.pair`. -/
def HasMultiprimeCocycles (M : MultiprimeCocycleFamily K G t) : Prop :=
  ∀ i : Fin t, IsExtCocycle M.pair (M.cocycle i)
/-- Frobenius-covector invariance $(\rho_2(g_j))^T \ell_j = \chi_1(g_j)\,\ell_j$. -/
def HasFrobDualInvariance (M : MultiprimeCocycleFamily K G t) : Prop :=
  ∀ j : Fin t, ((M.pair.rho2 (M.frobElem j)).val.transpose).mulVec (M.dualCovec j) =
    (M.pair.chi1 (M.frobElem j)).val • M.dualCovec j
/-- Local unramified and crystalline Selmer admissibility of all minimal-prime cocycles $c_i$. -/
def IsLocallyCrysFamily (M : MultiprimeCocycleFamily K G t)
    (F : BlochKatoSelmerFilter K G W V Iw Gv) : Prop :=
  ∀ i : Fin t, (∀ (w : W) (γ : Iw w), M.cocycle i (F.inertiaHom w γ) = 0) ∧
    (∀ v : V, M.cocycle i (F.decompHom v (F.crysInertElem v)) = 0 ∧
      dotProduct (F.hodgeCovector v) (M.cocycle i (F.decompHom v (F.crysFrobElem v))) = 0)
/-- The $j$-th Frobenius cochain evaluation functional $c \mapsto \ell_j \cdot c(g_j)$. -/
def frobCochainFunctional (M : MultiprimeCocycleFamily K G t) (j : Fin t) :
    (G → Fin 2 → K) →ₗ[K] K where
  toFun c := dotProduct (M.dualCovec j) (c (M.frobElem j))
  map_add' _ _ := dotProduct_add (M.dualCovec j) _ _
  map_smul' r _ := dotProduct_smul r (M.dualCovec j) _
/-- Under `HasFrobDualInvariance M`, `frobCochainFunctional M j` vanishes on coboundaries. -/
theorem frobCochainFunctional_coboundary_eq_zero {M : MultiprimeCocycleFamily K G t}
    (hinv : HasFrobDualInvariance M) (j : Fin t) (v : Fin 2 → K) :
    frobCochainFunctional M j (coboundaryLinearMap M.pair v) = 0 := by
  change dotProduct (M.dualCovec j) (coboundaryLinearMap M.pair v (M.frobElem j)) = 0
  rw [coboundaryLinearMap_apply, dotProduct_sub, dotProduct_smul, dotProduct_mulVec_transpose,
    hinv j, smul_dotProduct, sub_self]
/-- Induced $j$-th Frobenius linear functional $\lambda_j : H^1 \to_K K$ modulo coboundaries. -/
def frobCohomologyFunctional {M : MultiprimeCocycleFamily K G t}
    (hinv : HasFrobDualInvariance M) (j : Fin t) : extCohomology M.pair →ₗ[K] K :=
  Submodule.liftQ (coboundaryInCocycleSubmodule M.pair)
    ((frobCochainFunctional M j).comp (extCocycleSubmodule M.pair).subtype)
    (by
      rintro _ ⟨v, rfl⟩
      exact frobCochainFunctional_coboundary_eq_zero hinv j v)
/-- Evaluation of `frobCohomologyFunctional hinv j` on `[c]`. -/
@[scoped simp]
theorem frobCohomologyFunctional_mk {M : MultiprimeCocycleFamily K G t}
    (hinv : HasFrobDualInvariance M) (j : Fin t) (c : extCocycleSubmodule M.pair) :
    frobCohomologyFunctional hinv j (extCohomologyMk M.pair c) =
      dotProduct (M.dualCovec j) (c.1 (M.frobElem j)) := rfl
/-- Concrete $t \times t$ Frobenius pairing matrix $M_{i, j} = \ell_j \cdot c_i(g_j)$. -/
def frobPairingMatrix (M : MultiprimeCocycleFamily K G t) : Matrix (Fin t) (Fin t) K :=
  Matrix.of fun i j ↦ dotProduct (M.dualCovec j) (M.cocycle i (M.frobElem j))
/-- Entrywise evaluation of `frobPairingMatrix M`. -/
@[scoped simp]
theorem frobPairingMatrix_apply (M : MultiprimeCocycleFamily K G t) (i j : Fin t) :
    frobPairingMatrix M i j = dotProduct (M.dualCovec j) (M.cocycle i (M.frobElem j)) := rfl
/-- Cohomology class family $[c_i] \in H^1(G, \mathrm{Hom}(\chi_1, \rho_2))$. -/
def multiprimeClassFamily {M : MultiprimeCocycleFamily K G t}
    (hcoc : HasMultiprimeCocycles M) (i : Fin t) : extCohomology M.pair :=
  extCohomologyMk M.pair ⟨M.cocycle i, hcoc i⟩
/-- Identification of `frobPairingMatrix M` with `dualPairingMatrix`. -/
theorem frobPairingMatrix_eq_dualPairingMatrix {M : MultiprimeCocycleFamily K G t}
    (hcoc : HasMultiprimeCocycles M) (hinv : HasFrobDualInvariance M) :
    frobPairingMatrix M =
      dualPairingMatrix (multiprimeClassFamily hcoc) (frobCohomologyFunctional hinv) :=
  Matrix.ext fun _ _ ↦ rfl
/-- Bellaïche–Chenevier Theorem 6.8.4(a) / 8.4.2(a): every class $[c_i]$ lies in $H^1_f$. -/
theorem multiprimeClassFamily_mem_crysSelmerH1 {M : MultiprimeCocycleFamily K G t}
    {F : BlochKatoSelmerFilter K G W V Iw Gv} (hcoc : HasMultiprimeCocycles M)
    (hcomp : IsBlochKatoCompatible M.pair F) (hloc : IsLocallyCrysFamily M F) (i : Fin t) :
    multiprimeClassFamily hcoc i ∈ crysSelmerH1 M.pair F :=
  (extCohomologyMk_mem_crysSelmerH1_iff hcomp ⟨M.cocycle i, hcoc i⟩).mpr (hloc i)
/-- Crystalline Selmer class family $[c_i] \in H^1_f(G, \mathrm{Hom}(\chi_1, \rho_2))$. -/
def multiprimeSelmerFamily {M : MultiprimeCocycleFamily K G t}
    {F : BlochKatoSelmerFilter K G W V Iw Gv} (hcoc : HasMultiprimeCocycles M)
    (hcomp : IsBlochKatoCompatible M.pair F) (hloc : IsLocallyCrysFamily M F) (i : Fin t) :
    crysSelmerH1 M.pair F :=
  ⟨multiprimeClassFamily hcoc i, multiprimeClassFamily_mem_crysSelmerH1 hcoc hcomp hloc i⟩
/-- Spanned crystalline $K$-submodule $W_{\mathrm{crys}} \le H^1_f$. -/
def crysSpanSubspace {M : MultiprimeCocycleFamily K G t}
    {F : BlochKatoSelmerFilter K G W V Iw Gv} (hcoc : HasMultiprimeCocycles M)
    (hcomp : IsBlochKatoCompatible M.pair F) (hloc : IsLocallyCrysFamily M F) :
    Submodule K (crysSelmerH1 M.pair F) :=
  Submodule.span K (Set.range (multiprimeSelmerFamily hcoc hcomp hloc))
/-- Linear independence of `[c_i]` in $H^1$ when `IsUnit (frobPairingMatrix M).det`. -/
theorem linearIndependent_multiprimeClassFamily {M : MultiprimeCocycleFamily K G t}
    (hcoc : HasMultiprimeCocycles M) (hinv : HasFrobDualInvariance M)
    (hdet : IsUnit (frobPairingMatrix M).det) :
    LinearIndependent K (multiprimeClassFamily hcoc) :=
  linearIndependent_of_isUnit_det_pairing (frobPairingMatrix_eq_dualPairingMatrix hcoc hinv ▸ hdet)
/-- Bellaïche–Chenevier Theorem 6.8.4(b) / 8.4.2(b): `LinearIndependent K` inside $H^1_f$. -/
theorem linearIndependent_multiprimeSelmerFamily {M : MultiprimeCocycleFamily K G t}
    {F : BlochKatoSelmerFilter K G W V Iw Gv} (hcoc : HasMultiprimeCocycles M)
    (hinv : HasFrobDualInvariance M) (hcomp : IsBlochKatoCompatible M.pair F)
    (hloc : IsLocallyCrysFamily M F) (hdet : IsUnit (frobPairingMatrix M).det) :
    LinearIndependent K (multiprimeSelmerFamily hcoc hcomp hloc) :=
  LinearIndependent.of_comp (crysSelmerH1 M.pair F).subtype
    (linearIndependent_multiprimeClassFamily hcoc hinv hdet)
end MultiprimeFamilyAPI

section FieldDimensionBounds
variable {K G W V : Type*} [Field K] [Monoid G] {t : ℕ}
  {Iw : W → Type*} [∀ w, Monoid (Iw w)] {Gv : V → Type*} [∀ v, Monoid (Gv v)]
/-- Bellaïche–Chenevier Theorem 6.8.4(c) / 8.4.2(c): $\mathrm{finrank}_K W_{\mathrm{crys}} = t$. -/
theorem finrank_crysSpanSubspace_eq {M : MultiprimeCocycleFamily K G t}
    {F : BlochKatoSelmerFilter K G W V Iw Gv} [FiniteDimensional K (crysSelmerH1 M.pair F)]
    (hcoc : HasMultiprimeCocycles M) (hinv : HasFrobDualInvariance M)
    (hcomp : IsBlochKatoCompatible M.pair F) (hloc : IsLocallyCrysFamily M F)
    (hdet : IsUnit (frobPairingMatrix M).det) :
    FiniteDimensional K (crysSpanSubspace hcoc hcomp hloc) ∧
      Module.finrank K (crysSpanSubspace hcoc hcomp hloc) = t :=
  ⟨inferInstance, by
    rw [crysSpanSubspace,
      finrank_span_eq_card (linearIndependent_multiprimeSelmerFamily hcoc hinv hcomp hloc hdet),
      Fintype.card_fin]⟩
/-- Bellaïche–Chenevier Selmer dimension lower bound: $t \le \mathrm{finrank}_K H^1_f$. -/
theorem bellaiche_chenevier_selmer_finrank_ge {M : MultiprimeCocycleFamily K G t}
    {F : BlochKatoSelmerFilter K G W V Iw Gv} [FiniteDimensional K (crysSelmerH1 M.pair F)]
    (ht : 2 ≤ t) (hcoc : HasMultiprimeCocycles M) (hinv : HasFrobDualInvariance M)
    (hcomp : IsBlochKatoCompatible M.pair F) (hloc : IsLocallyCrysFamily M F)
    (hdet : IsUnit (frobPairingMatrix M).det) :
    2 ≤ t ∧ t ≤ Module.finrank K (crysSelmerH1 M.pair F) :=
  ⟨ht, le_of_eq_of_le (finrank_crysSpanSubspace_eq hcoc hinv hcomp hloc hdet).2.symm
    (Submodule.finrank_le (crysSpanSubspace hcoc hcomp hloc))⟩
/-- Upper-triangular prime-by-prime specialization of Bellaïche–Chenevier Theorem 6.8.4 / 8.4.2. -/
theorem selmer_finrank_ge_of_upperTriangular {M : MultiprimeCocycleFamily K G t}
    {F : BlochKatoSelmerFilter K G W V Iw Gv} [FiniteDimensional K (crysSelmerH1 M.pair F)]
    (ht : 2 ≤ t) (hcoc : HasMultiprimeCocycles M) (hinv : HasFrobDualInvariance M)
    (hcomp : IsBlochKatoCompatible M.pair F) (hloc : IsLocallyCrysFamily M F)
    (htri : (frobPairingMatrix M).BlockTriangular id)
    (hdiag : ∀ i : Fin t, frobPairingMatrix M i i ≠ 0) :
    Module.finrank K (crysSpanSubspace hcoc hcomp hloc) = t ∧
      t ≤ Module.finrank K (crysSelmerH1 M.pair F) := by
  have hdet := isUnit_det_of_upperTriangular_units htri fun i ↦ (hdiag i).isUnit
  exact ⟨(finrank_crysSpanSubspace_eq hcoc hinv hcomp hloc hdet).2,
    (bellaiche_chenevier_selmer_finrank_ge ht hcoc hinv hcomp hloc hdet).2⟩
end FieldDimensionBounds

/-! ### 4. Concrete Ground Realizations (`ZMod 5`, `ZMod 7`) -/

/-- Prime `Fact` instance for `5`, enabling `Field (ZMod 5)`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Prime `Fact` instance for `7`, enabling `Field (ZMod 7)`. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- Ground `ExtRepresentationPair` over `ZMod 5` on $(\mathbb{Z}/5\mathbb{Z})^3$. -/
def zmod5ExtPair : ExtRepresentationPair (ZMod 5) (Multiplicative (Fin 3 → ZMod 5)) := ⟨1, 1⟩
/-- Ground `PolarizedUnitaryPairing` over `ZMod 5` with form $\mathrm{diag}(1, -1)$. -/
def zmod5PolarizedPairing :
    PolarizedUnitaryPairing (ZMod 5) (Multiplicative (Fin 3 → ZMod 5)) :=
  ⟨fun g ↦ Multiplicative.ofAdd (-Multiplicative.toAdd g), RingHom.id (ZMod 5),
    ⟨Matrix.of ![![1, 0], ![0, -1]], Matrix.of ![![1, 0], ![0, -1]], by decide, by decide⟩⟩
/-- Ground `BlochKatoSelmerFilter` over `ZMod 5` with Fontaine–Laffaille weights $(0, 1, 2)$. -/
def zmod5SelmerFilter :
    BlochKatoSelmerFilter (ZMod 5) (Multiplicative (Fin 3 → ZMod 5)) (Fin 2) (Fin 2)
      (fun _ ↦ Multiplicative (Fin 2 → ZMod 5)) (fun _ ↦ Multiplicative (Fin 2 → ZMod 5)) where
  primeP := 5
  weight1 := 0
  weight2 := 1
  weight3 := 2
  inertiaHom _ :=
    { toFun := fun u ↦ Multiplicative.ofAdd ![0, 0, Multiplicative.toAdd u 0]
      map_one' := by decide
      map_mul' := fun _ _ ↦ by
        apply Multiplicative.toAdd.injective
        ext i
        fin_cases i
        exacts [by simp, by simp, rfl] }
  decompHom _ :=
    { toFun := fun y ↦ Multiplicative.ofAdd ![Multiplicative.toAdd y 0, Multiplicative.toAdd y 1, 0]
      map_one' := by decide
      map_mul' := fun _ _ ↦ by
        apply Multiplicative.toAdd.injective
        ext i
        fin_cases i
        exacts [rfl, rfl, by simp] }
  crysInertElem _ := 1
  crysFrobElem v := if v = 0 then Multiplicative.ofAdd ![1, 0] else Multiplicative.ofAdd ![0, 1]
  hodgeCovector _ := ![0, 1]
/-- Ground `MultiprimeCocycleFamily` over `ZMod 5` ($t = 2$) with upper-triangular pairing. -/
def zmod5MultiprimeFamily :
    MultiprimeCocycleFamily (ZMod 5) (Multiplicative (Fin 3 → ZMod 5)) 2 where
  pair := zmod5ExtPair
  cocycle i g :=
    let x := Multiplicative.toAdd g
    if i = 0 then ![x 0 + 2 * x 1, 0] else ![x 1, 0]
  frobElem j := if j = 0 then Multiplicative.ofAdd ![1, 0, 0] else Multiplicative.ofAdd ![0, 1, 0]
  dualCovec _ := ![1, 0]
private theorem isExtCocycle_zmod5_firstCoord
    (f : (Fin 3 → ZMod 5) → ZMod 5) (hf : ∀ x y, f (x + y) = f x + f y) :
    IsExtCocycle zmod5ExtPair (fun g ↦ ![f (Multiplicative.toAdd g), 0]) := by
  intro g h
  have h1 : (zmod5ExtPair.rho2 g).val = 1 := rfl
  have hc1 : (zmod5ExtPair.chi1 h).val = 1 := rfl
  refine vec2_ext ?_ ?_
  · change f (Multiplicative.toAdd (g * h)) =
      ((zmod5ExtPair.rho2 g).val.mulVec ![f (Multiplicative.toAdd h), 0] +
        (zmod5ExtPair.chi1 h).val • ![f (Multiplicative.toAdd g), 0]) 0
    rw [toAdd_mul, hf, h1, hc1, Matrix.one_mulVec, one_smul]
    simp only [Pi.add_apply, Matrix.cons_val_zero]
    ring
  · change (0 : ZMod 5) =
      ((zmod5ExtPair.rho2 g).val.mulVec ![f (Multiplicative.toAdd h), 0] +
        (zmod5ExtPair.chi1 h).val • ![f (Multiplicative.toAdd g), 0]) 1
    rw [h1, hc1, Matrix.one_mulVec, one_smul]
    rfl
/-- Fontaine–Laffaille regularity of the `ZMod 5` ground weights $(0, 1, 2)$. -/
theorem isFontaineLaffailleRegular_zmod5 :
    IsFontaineLaffailleRegular zmod5SelmerFilter.primeP zmod5SelmerFilter.weight1
      zmod5SelmerFilter.weight2 zmod5SelmerFilter.weight3 := by
  unfold IsFontaineLaffailleRegular
  decide
/-- Polarized conjugate-self-dual compatibility of `zmod5ExtPair` and `zmod5PolarizedPairing`. -/
theorem isPolarizedExtPair_zmod5 : IsPolarizedExtPair zmod5ExtPair zmod5PolarizedPairing := by
  refine ⟨fun g h ↦ ?_, fun g ↦ ?_, fun _ ↦ rfl, fun g ↦ ⟨?_, rfl⟩⟩
  · apply Multiplicative.toAdd.injective
    simp only [zmod5PolarizedPairing, toAdd_mul, toAdd_ofAdd, neg_add_rev, add_comm]
  · apply Multiplicative.toAdd.injective
    simp only [zmod5PolarizedPairing, toAdd_ofAdd, neg_neg]
  · have h1 : (zmod5ExtPair.rho2 (zmod5PolarizedPairing.antiInv g)).val = 1 := rfl
    have h2 : (zmod5ExtPair.rho2 g).val = 1 := rfl
    rw [h1, h2]
    decide
/-- Bloch–Kato local compatibility of `zmod5ExtPair` with `zmod5SelmerFilter`. -/
theorem isBlochKatoCompatible_zmod5 : IsBlochKatoCompatible zmod5ExtPair zmod5SelmerFilter :=
  ⟨isFontaineLaffailleRegular_zmod5, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩, by decide⟩
/-- Cocycle property for both components of `zmod5MultiprimeFamily`. -/
theorem hasMultiprimeCocycles_zmod5 : HasMultiprimeCocycles zmod5MultiprimeFamily := by
  intro i
  fin_cases i
  · exact isExtCocycle_zmod5_firstCoord (fun x ↦ x 0 + 2 * x 1) (fun x y ↦ by
      simp only [Pi.add_apply]
      ring)
  · exact isExtCocycle_zmod5_firstCoord (fun x ↦ x 1) (fun _ _ ↦ rfl)
/-- Frobenius-covector invariance for `zmod5MultiprimeFamily`. -/
theorem hasFrobDualInvariance_zmod5 : HasFrobDualInvariance zmod5MultiprimeFamily := by
  unfold HasFrobDualInvariance
  decide
/-- Local unramified and crystalline Selmer admissibility for `zmod5MultiprimeFamily`. -/
theorem isLocallyCrysFamily_zmod5 :
    IsLocallyCrysFamily zmod5MultiprimeFamily zmod5SelmerFilter := by
  intro i
  fin_cases i
  exacts [⟨fun _ _ ↦ vec2_ext (by simp [zmod5MultiprimeFamily, zmod5SelmerFilter]) rfl, by decide⟩,
    ⟨fun _ _ ↦ vec2_ext rfl rfl, by decide⟩]
/-- Ground verification over `ZMod 5` ($t = 2$, weights $(0, 1, 2)$): proves
$2 \le \mathrm{finrank}_{\mathbb{F}_5} H^1_f$. -/
theorem zmod5_crysSubspace_selmer_rank_ge_two :
    FiniteDimensional (ZMod 5) (crysSelmerH1 zmod5ExtPair zmod5SelmerFilter) ∧
      IsUnit (dualPairingMatrix (multiprimeClassFamily hasMultiprimeCocycles_zmod5)
        (frobCohomologyFunctional hasFrobDualInvariance_zmod5)).det ∧
      Module.finrank (ZMod 5)
        (crysSpanSubspace hasMultiprimeCocycles_zmod5 isBlochKatoCompatible_zmod5
          isLocallyCrysFamily_zmod5) = 2 ∧
      2 ≤ Module.finrank (ZMod 5) (crysSelmerH1 zmod5ExtPair zmod5SelmerFilter) := by
  have hdet_eq : (frobPairingMatrix zmod5MultiprimeFamily).det = 1 := by decide
  have hdet : IsUnit (frobPairingMatrix zmod5MultiprimeFamily).det := hdet_eq ▸ isUnit_one
  have hdual : IsUnit (dualPairingMatrix (multiprimeClassFamily hasMultiprimeCocycles_zmod5)
      (frobCohomologyFunctional hasFrobDualInvariance_zmod5)).det := by
    rwa [← frobPairingMatrix_eq_dualPairingMatrix]
  exact ⟨inferInstance, hdual,
    (finrank_crysSpanSubspace_eq hasMultiprimeCocycles_zmod5 hasFrobDualInvariance_zmod5
      isBlochKatoCompatible_zmod5 isLocallyCrysFamily_zmod5 hdet).2,
    (bellaiche_chenevier_selmer_finrank_ge (by decide) hasMultiprimeCocycles_zmod5
      hasFrobDualInvariance_zmod5 isBlochKatoCompatible_zmod5 isLocallyCrysFamily_zmod5 hdet).2⟩
/-- Second ground `ExtRepresentationPair` over `ZMod 7` with non-trivial unipotent $\rho_2$. -/
def zmod7ExtPair : ExtRepresentationPair (ZMod 7) (Multiplicative (Fin 4 → ZMod 7)) where
  rho2 :=
    { toFun := fun g ↦
        let a := Multiplicative.toAdd g 0
        ⟨Matrix.of ![![1, a], ![0, 1]], Matrix.of ![![1, -a], ![0, 1]],
          (show ∀ b : ZMod 7,
            Matrix.of ![![1, b], ![0, 1]] * Matrix.of ![![1, -b], ![0, 1]] = 1 by decide) a,
          (show ∀ b : ZMod 7,
            Matrix.of ![![1, -b], ![0, 1]] * Matrix.of ![![1, b], ![0, 1]] = 1 by decide) a⟩
      map_one' := by decide
      map_mul' := fun g h ↦ Units.ext <| by
        change Matrix.of ![![1, Multiplicative.toAdd (g * h) 0], ![0, 1]] =
          Matrix.of ![![1, Multiplicative.toAdd g 0], ![0, 1]] *
            Matrix.of ![![1, Multiplicative.toAdd h 0], ![0, 1]]
        rw [toAdd_mul, Pi.add_apply]
        exact (show ∀ a b : ZMod 7, Matrix.of ![![1, a + b], ![0, 1]] =
          Matrix.of ![![1, a], ![0, 1]] * Matrix.of ![![1, b], ![0, 1]] by decide)
          (Multiplicative.toAdd g 0) (Multiplicative.toAdd h 0) }
  chi1 := 1
/-- Non-diagonal symplectic `PolarizedUnitaryPairing` over `ZMod 7`. -/
def zmod7PolarizedPairing :
    PolarizedUnitaryPairing (ZMod 7) (Multiplicative (Fin 4 → ZMod 7)) :=
  ⟨fun g ↦ Multiplicative.ofAdd (-Multiplicative.toAdd g), RingHom.id (ZMod 7),
    ⟨Matrix.of ![![0, 1], ![-1, 0]], Matrix.of ![![0, -1], ![1, 0]], by decide, by decide⟩⟩
/-- Ground `BlochKatoSelmerFilter` over `ZMod 7` with Fontaine–Laffaille weights $(0, 2, 4)$. -/
def zmod7SelmerFilter :
    BlochKatoSelmerFilter (ZMod 7) (Multiplicative (Fin 4 → ZMod 7)) (Fin 2) (Fin 2)
      (fun _ ↦ Multiplicative (Fin 2 → ZMod 7)) (fun _ ↦ Multiplicative (Fin 2 → ZMod 7)) where
  primeP := 7
  weight1 := 0
  weight2 := 2
  weight3 := 4
  inertiaHom _ := 1
  decompHom _ :=
    { toFun := fun y ↦
        Multiplicative.ofAdd ![Multiplicative.toAdd y 0, Multiplicative.toAdd y 1, 0, 0]
      map_one' := by decide
      map_mul' := fun _ _ ↦ by
        apply Multiplicative.toAdd.injective
        ext i
        fin_cases i
        exacts [rfl, rfl, by simp, by simp] }
  crysInertElem _ := 1
  crysFrobElem _ := Multiplicative.ofAdd ![1, 0]
  hodgeCovector _ := ![0, 1]
/-- Ground `MultiprimeCocycleFamily` over `ZMod 7` ($t = 3$) with pairing determinant $6$. -/
def zmod7MultiprimeFamily :
    MultiprimeCocycleFamily (ZMod 7) (Multiplicative (Fin 4 → ZMod 7)) 3 where
  pair := zmod7ExtPair
  cocycle i g :=
    let x := Multiplicative.toAdd g
    match i with
    | ⟨0, _⟩ => ![x 1 + 2 * x 2 + x 3, 0]
    | ⟨1, _⟩ => ![3 * x 2 + 4 * x 3, 0]
    | ⟨2, _⟩ => ![2 * x 3, 0]
  frobElem j :=
    match j with
    | ⟨0, _⟩ => Multiplicative.ofAdd ![0, 1, 0, 0]
    | ⟨1, _⟩ => Multiplicative.ofAdd ![0, 0, 1, 0]
    | ⟨2, _⟩ => Multiplicative.ofAdd ![0, 0, 0, 1]
  dualCovec _ := ![1, 0]
/-- Polarized conjugate-self-dual compatibility of `zmod7ExtPair` and `zmod7PolarizedPairing`. -/
theorem isPolarizedExtPair_zmod7 : IsPolarizedExtPair zmod7ExtPair zmod7PolarizedPairing := by
  refine ⟨fun g h ↦ ?_, fun g ↦ ?_, fun _ ↦ rfl, fun g ↦ ⟨?_, rfl⟩⟩
  · apply Multiplicative.toAdd.injective
    simp only [zmod7PolarizedPairing, toAdd_mul, toAdd_ofAdd, neg_add_rev, add_comm]
  · apply Multiplicative.toAdd.injective
    simp only [zmod7PolarizedPairing, toAdd_ofAdd, neg_neg]
  · exact (show ∀ a : ZMod 7,
      Matrix.of ![![0, 1], ![-1, 0]] *
        (Matrix.of ![![1, -a], ![0, 1]]).map (RingHom.id (ZMod 7)) =
      (Matrix.of ![![1, a], ![0, 1]]).transpose * Matrix.of ![![0, 1], ![-1, 0]] by decide)
      (Multiplicative.toAdd g 0)
/-- Fontaine–Laffaille regularity of the `ZMod 7` ground weights $(0, 2, 4)$. -/
theorem isFontaineLaffailleRegular_zmod7 :
    IsFontaineLaffailleRegular zmod7SelmerFilter.primeP zmod7SelmerFilter.weight1
      zmod7SelmerFilter.weight2 zmod7SelmerFilter.weight3 := by
  unfold IsFontaineLaffailleRegular
  decide
/-- Bloch–Kato local compatibility of `zmod7ExtPair` with `zmod7SelmerFilter`. -/
theorem isBlochKatoCompatible_zmod7 : IsBlochKatoCompatible zmod7ExtPair zmod7SelmerFilter :=
  ⟨isFontaineLaffailleRegular_zmod7, fun _ _ ↦ ⟨map_one zmod7ExtPair.rho2, rfl⟩,
    by decide, by decide⟩
private theorem isExtCocycle_zmod7_firstCoord
    (f : (Fin 4 → ZMod 7) → ZMod 7) (hf : ∀ x y, f (x + y) = f x + f y) :
    IsExtCocycle zmod7ExtPair (fun g ↦ ![f (Multiplicative.toAdd g), 0]) := by
  intro g h
  refine vec2_ext ?_ ?_
  · change f (Multiplicative.toAdd (g * h)) =
      (zmod7ExtPair.rho2 g).val.mulVec ![f (Multiplicative.toAdd h), 0] 0 +
        1 * f (Multiplicative.toAdd g)
    rw [toAdd_mul, hf, mulVec_fin2_apply]
    change f (Multiplicative.toAdd g) + f (Multiplicative.toAdd h) =
      1 * f (Multiplicative.toAdd h) + Multiplicative.toAdd g 0 * 0 + 1 * f (Multiplicative.toAdd g)
    ring
  · change (0 : ZMod 7) =
      (zmod7ExtPair.rho2 g).val.mulVec ![f (Multiplicative.toAdd h), 0] 1 + 1 * 0
    rw [mulVec_fin2_apply]
    change (0 : ZMod 7) = 0 * f (Multiplicative.toAdd h) + 1 * 0 + 1 * 0
    ring
private theorem coboundary_zmod7_neg_e1 :
    coboundaryLinearMap zmod7ExtPair ![0, -1] =
      fun g : Multiplicative (Fin 4 → ZMod 7) ↦ ![Multiplicative.toAdd g 0, 0] := by
  funext g
  refine vec2_ext ?_ ?_
  · change 1 * 0 - (zmod7ExtPair.rho2 g).val.mulVec ![0, -1] 0 = Multiplicative.toAdd g 0
    rw [mulVec_fin2_apply]
    change 1 * 0 - (1 * 0 + Multiplicative.toAdd g 0 * (-1)) = Multiplicative.toAdd g 0
    ring
  · change 1 * (-1) - (zmod7ExtPair.rho2 g).val.mulVec ![0, -1] 1 = 0
    rw [mulVec_fin2_apply]
    change 1 * (-1) - (0 * 0 + 1 * (-1)) = 0
    ring
/-- Cocycle property for all three components of `zmod7MultiprimeFamily`. -/
theorem hasMultiprimeCocycles_zmod7 : HasMultiprimeCocycles zmod7MultiprimeFamily := by
  intro i
  fin_cases i
  · exact isExtCocycle_zmod7_firstCoord (fun x ↦ x 1 + 2 * x 2 + x 3) (fun x y ↦ by
      simp only [Pi.add_apply]
      ring)
  · exact isExtCocycle_zmod7_firstCoord (fun x ↦ 3 * x 2 + 4 * x 3) (fun x y ↦ by
      simp only [Pi.add_apply]
      ring)
  · exact isExtCocycle_zmod7_firstCoord (fun x ↦ 2 * x 3) (fun x y ↦ by
      simp only [Pi.add_apply]
      ring)
/-- Frobenius-covector invariance for `zmod7MultiprimeFamily`. -/
theorem hasFrobDualInvariance_zmod7 : HasFrobDualInvariance zmod7MultiprimeFamily := by
  unfold HasFrobDualInvariance
  decide
/-- Local unramified and crystalline Selmer admissibility for `zmod7MultiprimeFamily`. -/
theorem isLocallyCrysFamily_zmod7 :
    IsLocallyCrysFamily zmod7MultiprimeFamily zmod7SelmerFilter := by
  intro i
  fin_cases i
  exacts [⟨fun _ _ ↦ vec2_ext (by simp [zmod7MultiprimeFamily, zmod7SelmerFilter]) rfl, by decide⟩,
    ⟨fun _ _ ↦ vec2_ext (by simp [zmod7MultiprimeFamily, zmod7SelmerFilter]) rfl, by decide⟩,
    ⟨fun _ _ ↦ vec2_ext (by simp [zmod7MultiprimeFamily, zmod7SelmerFilter]) rfl, by decide⟩]
/-- Ground verification over `ZMod 7` ($t = 3$, weights $(0, 2, 4)$): proves
$3 \le \mathrm{finrank}_{\mathbb{F}_7} H^1_f$. -/
theorem zmod7_crysSubspace_selmer_rank_ge_three :
    FiniteDimensional (ZMod 7) (crysSelmerH1 zmod7ExtPair zmod7SelmerFilter) ∧
      zmod7ExtPair.rho2 ≠ 1 ∧ (frobPairingMatrix zmod7MultiprimeFamily).det = 6 ∧
      3 ≤ Module.finrank (ZMod 7) (crysSelmerH1 zmod7ExtPair zmod7SelmerFilter) := by
  have hρ_ne : zmod7ExtPair.rho2 ≠ 1 := fun h1 ↦ absurd
    (congrArg (fun φ : Multiplicative (Fin 4 → ZMod 7) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)
      ↦ (φ (Multiplicative.ofAdd ![1, 0, 0, 0])).val 0 1) h1) (by decide)
  have hdet_eq : (frobPairingMatrix zmod7MultiprimeFamily).det = 6 := by decide
  have hdet : IsUnit (frobPairingMatrix zmod7MultiprimeFamily).det :=
    hdet_eq ▸ (show (6 : ZMod 7) ≠ 0 by decide).isUnit
  exact ⟨inferInstance, hρ_ne, hdet_eq,
    (bellaiche_chenevier_selmer_finrank_ge (by decide) hasMultiprimeCocycles_zmod7
      hasFrobDualInvariance_zmod7 isBlochKatoCompatible_zmod7 isLocallyCrysFamily_zmod7 hdet).2⟩

/-! ### 5. Four Hypothesis-Sharpness Theorems -/

/-- Sharpness (a), general criterion: two distinct minimal-prime cocycles $i_1 \neq i_2$ satisfying
$c_{i_2} = a \bullet c_{i_1} + \delta v$ fail `LinearIndependent K` in $H^1_f$. -/
theorem not_linearIndependent_of_collinear
    {K G W V : Type*} [Field K] [Monoid G] {t : ℕ}
    {Iw : W → Type*} [∀ w, Monoid (Iw w)] {Gv : V → Type*} [∀ v, Monoid (Gv v)]
    {M : MultiprimeCocycleFamily K G t} {F : BlochKatoSelmerFilter K G W V Iw Gv}
    (hcoc : HasMultiprimeCocycles M) (hcomp : IsBlochKatoCompatible M.pair F)
    (hloc : IsLocallyCrysFamily M F) {i₁ i₂ : Fin t} (hne : i₁ ≠ i₂) (a : K) (v : Fin 2 → K)
    (hcol : M.cocycle i₂ = a • M.cocycle i₁ + coboundaryLinearMap M.pair v) :
    ¬ LinearIndependent K (multiprimeSelmerFamily hcoc hcomp hloc) := by
  intro hli
  let s := multiprimeSelmerFamily hcoc hcomp hloc
  have hclass : s i₂ = a • s i₁ := by
    apply Subtype.ext
    change extCohomologyMk M.pair ⟨M.cocycle i₂, hcoc i₂⟩ =
      a • extCohomologyMk M.pair ⟨M.cocycle i₁, hcoc i₁⟩
    have hsub : (⟨M.cocycle i₂, hcoc i₂⟩ : extCocycleSubmodule M.pair) =
        a • ⟨M.cocycle i₁, hcoc i₁⟩ + coboundaryToCocycleLinearMap M.pair v := Subtype.ext hcol
    rw [hsub, map_add, map_smul, extCohomologyMk_coboundary, add_zero]
  rw [linearIndependent_iff] at hli
  let g : Fin t →₀ K := Finsupp.single i₂ 1 - Finsupp.single i₁ a
  have hg0 : Finsupp.linearCombination K s g = 0 := by
    simp only [g, map_sub, Finsupp.linearCombination_single, one_smul, hclass, sub_self]
  have hge := congrArg (fun f : Fin t →₀ K ↦ f i₂) (hli g hg0)
  simp only [g, Finsupp.coe_sub, Finsupp.coe_zero, Pi.sub_apply, Pi.zero_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, sub_zero] at hge
  exact one_ne_zero hge
/-- Ground collinear family over `ZMod 7` ($t = 2$) with $c_1 = 3 \cdot c_0 + \delta(0, -1)$. -/
def zmod7CollinearFamily :
    MultiprimeCocycleFamily (ZMod 7) (Multiplicative (Fin 4 → ZMod 7)) 2 where
  pair := zmod7ExtPair
  cocycle i g :=
    let x := Multiplicative.toAdd g
    if i = 0 then ![x 1, 0] else ![3 * x 1 + x 0, 0]
  frobElem j :=
    if j = 0 then Multiplicative.ofAdd ![0, 1, 0, 0] else Multiplicative.ofAdd ![0, 0, 1, 0]
  dualCovec _ := ![1, 0]
/-- Cocycle verification for `zmod7CollinearFamily`. -/
theorem hasMultiprimeCocycles_zmod7Collinear : HasMultiprimeCocycles zmod7CollinearFamily := by
  intro i
  fin_cases i
  · exact isExtCocycle_zmod7_firstCoord (fun x ↦ x 1) (fun _ _ ↦ rfl)
  · exact isExtCocycle_zmod7_firstCoord (fun x ↦ 3 * x 1 + x 0) (fun x y ↦ by
      simp only [Pi.add_apply]
      ring)
/-- Local crystalline admissibility for `zmod7CollinearFamily`. -/
theorem isLocallyCrysFamily_zmod7Collinear :
    IsLocallyCrysFamily zmod7CollinearFamily zmod7SelmerFilter := by
  intro i
  fin_cases i
  exacts [⟨fun _ _ ↦ vec2_ext rfl rfl, by decide⟩,
    ⟨fun _ _ ↦ vec2_ext (by simp [zmod7CollinearFamily, zmod7SelmerFilter]) rfl, by decide⟩]
/-- Sharpness (a), concrete `ZMod 7` realization: $c_1 \neq 3 \cdot c_0$ as functions, yet
$c_1 = 3 \cdot c_0 + \delta(0, -1)$ forces failure of `LinearIndependent (ZMod 7)` in $H^1_f$. -/
theorem not_linearIndependent_zmod7CollinearFamily :
    zmod7CollinearFamily.cocycle 1 ≠ (3 : ZMod 7) • zmod7CollinearFamily.cocycle 0 ∧
      ¬ LinearIndependent (ZMod 7)
        (multiprimeSelmerFamily hasMultiprimeCocycles_zmod7Collinear
          isBlochKatoCompatible_zmod7 isLocallyCrysFamily_zmod7Collinear) := by
  refine ⟨fun heq ↦ absurd (congrFun (congrFun heq (Multiplicative.ofAdd ![1, 0, 0, 0])) 0)
    (by decide), not_linearIndependent_of_collinear hasMultiprimeCocycles_zmod7Collinear
      isBlochKatoCompatible_zmod7 isLocallyCrysFamily_zmod7Collinear
      (i₁ := 0) (i₂ := 1) (by decide) 3 ![0, -1] ?_⟩
  change zmod7CollinearFamily.cocycle 1 =
    (3 : ZMod 7) • zmod7CollinearFamily.cocycle 0 + coboundaryLinearMap zmod7ExtPair ![0, -1]
  rw [coboundary_zmod7_neg_e1]
  funext g
  exact vec2_ext rfl (by simp [zmod7CollinearFamily])
/-- Ground inertia-ramified cocycle $c_{\mathrm{ram}}(x) = (x_2, 0)^T$ over `ZMod 5`. -/
def zmod5RamifiedCocycle : extCocycleSubmodule zmod5ExtPair :=
  ⟨fun g ↦ ![Multiplicative.toAdd g 2, 0], fun g h ↦ by
    have h1 : (zmod5ExtPair.rho2 g).val = 1 := rfl
    have hc1 : (zmod5ExtPair.chi1 h).val = 1 := rfl
    ext i
    fin_cases i
    · change Multiplicative.toAdd (g * h) 2 =
        ((zmod5ExtPair.rho2 g).val.mulVec ![Multiplicative.toAdd h 2, 0] +
          (zmod5ExtPair.chi1 h).val • ![Multiplicative.toAdd g 2, 0]) 0
      rw [toAdd_mul, h1, hc1, Matrix.one_mulVec, one_smul]
      simp only [Pi.add_apply, Matrix.cons_val_zero]
      ring
    · change (0 : ZMod 5) =
        ((zmod5ExtPair.rho2 g).val.mulVec ![Multiplicative.toAdd h 2, 0] +
          (zmod5ExtPair.chi1 h).val • ![Multiplicative.toAdd g 2, 0]) 1
      rw [h1, hc1, Matrix.one_mulVec, one_smul]
      rfl⟩
/-- Sharpness (b): `zmod5RamifiedCocycle` defines a non-zero class in $H^1$ that is crystalline at
all $v \mid 5$, yet ramified at $w = 0 \notin S$, landing in $H^1 \setminus H^1_f$. -/
theorem zmod5RamifiedCocycle_not_mem_crysSelmerH1 :
    extCohomologyMk zmod5ExtPair zmod5RamifiedCocycle ≠ 0 ∧
      (∀ v : Fin 2,
        restrictCohomologyLinearMap zmod5ExtPair (zmod5SelmerFilter.decompHom v)
          (extCohomologyMk zmod5ExtPair zmod5RamifiedCocycle) ∈
          localCrysCohomologySubmodule zmod5ExtPair zmod5SelmerFilter v) ∧
      extCohomologyMk zmod5ExtPair zmod5RamifiedCocycle ∉
        unramifiedCohomologySubmodule zmod5ExtPair zmod5SelmerFilter ∧
      extCohomologyMk zmod5ExtPair zmod5RamifiedCocycle ∉
        crysSelmerH1 zmod5ExtPair zmod5SelmerFilter := by
  refine ⟨?_, fun v ↦ ?_, fun hur ↦ ?_, fun hsel ↦ ?_⟩
  · intro h0
    rcases (extCohomologyMk_eq_zero_iff _ _).mp h0 with ⟨v, hv⟩
    have heval := congrFun (congrFun hv (Multiplicative.ofAdd ![0, 0, 1])) 0
    have hz := coboundaryLinearMap_eq_zero_of_unramified (P := zmod5ExtPair)
      (g := Multiplicative.ofAdd ![0, 0, 1]) rfl rfl v
    rw [congrFun hz 0] at heval
    exact absurd heval.symm (by decide)
  · rw [restrictCohomologyLinearMap_mk,
      extCohomologyMk_mem_localCrys_iff isBlochKatoCompatible_zmod5 v,
      mem_localCrysCocycleSubmodule_iff]
    fin_cases v
    exacts [by decide, by decide]
  · rw [extCohomologyMk_mem_unramified_iff isBlochKatoCompatible_zmod5.2.1] at hur
    exact absurd (congrFun (hur 0 (Multiplicative.ofAdd ![1, 0])) 0) (by decide)
  · have hram := ((extCohomologyMk_mem_crysSelmerH1_iff isBlochKatoCompatible_zmod5 _).mp
      hsel).1 0 (Multiplicative.ofAdd ![1, 0])
    exact absurd (congrFun hram 0) (by decide)
/-- Ground quadratic non-crystalline cocycle $c_{\mathrm{quad}}(x) = (4 x_0^2, x_0)^T$ over
`ZMod 7`. -/
def zmod7QuadraticNonCrysCocycle : extCocycleSubmodule zmod7ExtPair :=
  ⟨fun g ↦ ![4 * Multiplicative.toAdd g 0 * Multiplicative.toAdd g 0, Multiplicative.toAdd g 0],
    fun g h ↦ by
      change (![4 * Multiplicative.toAdd (g * h) 0 * Multiplicative.toAdd (g * h) 0,
          Multiplicative.toAdd (g * h) 0] : Fin 2 → ZMod 7) =
        (Matrix.of ![![1, Multiplicative.toAdd g 0], ![0, 1]]).mulVec
          ![4 * Multiplicative.toAdd h 0 * Multiplicative.toAdd h 0, Multiplicative.toAdd h 0] +
          (1 : ZMod 7) • ![4 * Multiplicative.toAdd g 0 * Multiplicative.toAdd g 0,
            Multiplicative.toAdd g 0]
      rw [toAdd_mul, Pi.add_apply]
      exact (show ∀ a b : ZMod 7, (![4 * (a + b) * (a + b), a + b] : Fin 2 → ZMod 7) =
        (Matrix.of ![![1, a], ![0, 1]]).mulVec ![4 * b * b, b] + (1 : ZMod 7) • ![4 * a * a, a]
        by decide) (Multiplicative.toAdd g 0) (Multiplicative.toAdd h 0)⟩
/-- Sharpness (c): `zmod7QuadraticNonCrysCocycle` is unramified outside $S$, yet violates
Fontaine–Laffaille purity at $v = 0 \mid 7$, landing in $H^1_{\mathrm{ur}} \setminus H^1_f$. -/
theorem zmod7QuadraticCocycle_not_mem_crysSelmer :
    extCohomologyMk zmod7ExtPair zmod7QuadraticNonCrysCocycle ∈
      unramifiedCohomologySubmodule zmod7ExtPair zmod7SelmerFilter ∧
      extCohomologyMk zmod7ExtPair zmod7QuadraticNonCrysCocycle ∉
        crysSelmerH1 zmod7ExtPair zmod7SelmerFilter := by
  refine ⟨?_, fun hsel ↦ absurd
    (((extCohomologyMk_mem_crysSelmerH1_iff isBlochKatoCompatible_zmod7 _).mp hsel).2 0).2
    (by decide)⟩
  rw [extCohomologyMk_mem_unramified_iff isBlochKatoCompatible_zmod7.2.1]
  intro _ _
  exact vec2_ext (by simp [zmod7QuadraticNonCrysCocycle, zmod7SelmerFilter]) rfl
/-- Sharpness (d), general criterion: if some $c_{i_0} = \delta v$, then $[c_{i_0}] = 0 \in H^1_f$
and `LinearIndependent K` fails. -/
theorem not_linearIndependent_of_mem_coboundary
    {K G W V : Type*} [Field K] [Monoid G] {t : ℕ}
    {Iw : W → Type*} [∀ w, Monoid (Iw w)] {Gv : V → Type*} [∀ v, Monoid (Gv v)]
    {M : MultiprimeCocycleFamily K G t} {F : BlochKatoSelmerFilter K G W V Iw Gv}
    (hcoc : HasMultiprimeCocycles M) (hcomp : IsBlochKatoCompatible M.pair F)
    (hloc : IsLocallyCrysFamily M F) (i₀ : Fin t) (v : Fin 2 → K)
    (hcob : M.cocycle i₀ = coboundaryLinearMap M.pair v) :
    multiprimeSelmerFamily hcoc hcomp hloc i₀ = 0 ∧
      ¬ LinearIndependent K (multiprimeSelmerFamily hcoc hcomp hloc) := by
  have hzero : multiprimeSelmerFamily hcoc hcomp hloc i₀ = 0 := by
    apply Subtype.ext
    change extCohomologyMk M.pair ⟨M.cocycle i₀, hcoc i₀⟩ = 0
    rw [extCohomologyMk_eq_zero_iff]
    exact ⟨v, hcob.symm⟩
  exact ⟨hzero, fun hli ↦ absurd hzero (hli.ne_zero i₀)⟩
/-- Ground family over `ZMod 7` ($t = 2$) with $c_0(x) = (x_0, 0)^T = \delta(0, -1)(x) \neq 0$. -/
def zmod7PureCoboundaryFamily :
    MultiprimeCocycleFamily (ZMod 7) (Multiplicative (Fin 4 → ZMod 7)) 2 where
  pair := zmod7ExtPair
  cocycle i g :=
    let x := Multiplicative.toAdd g
    if i = 0 then ![x 0, 0] else ![x 1, 0]
  frobElem j :=
    if j = 0 then Multiplicative.ofAdd ![0, 1, 0, 0] else Multiplicative.ofAdd ![0, 0, 1, 0]
  dualCovec _ := ![1, 0]
/-- Cocycle verification for `zmod7PureCoboundaryFamily`. -/
theorem hasMultiprimeCocycles_zmod7PureCoboundary :
    HasMultiprimeCocycles zmod7PureCoboundaryFamily := by
  intro i
  fin_cases i
  exacts [isExtCocycle_zmod7_firstCoord (fun x ↦ x 0) (fun _ _ ↦ rfl),
    isExtCocycle_zmod7_firstCoord (fun x ↦ x 1) (fun _ _ ↦ rfl)]
/-- Local crystalline admissibility for `zmod7PureCoboundaryFamily`. -/
theorem isLocallyCrysFamily_zmod7PureCoboundary :
    IsLocallyCrysFamily zmod7PureCoboundaryFamily zmod7SelmerFilter := by
  intro i
  fin_cases i
  exacts [⟨fun _ _ ↦ vec2_ext rfl rfl, by decide⟩, ⟨fun _ _ ↦ vec2_ext rfl rfl, by decide⟩]
/-- Sharpness (d), concrete `ZMod 7` realization: $c_0 = \delta(0, -1) \neq 0$ as a cocycle, yet
$[c_0] = 0 \in H^1_f$ and `LinearIndependent (ZMod 7)` fails. -/
theorem not_linearIndependent_zmod7PureCoboundary :
    zmod7PureCoboundaryFamily.cocycle 0 ≠ 0 ∧
      multiprimeSelmerFamily hasMultiprimeCocycles_zmod7PureCoboundary
        isBlochKatoCompatible_zmod7 isLocallyCrysFamily_zmod7PureCoboundary 0 = 0 ∧
      ¬ LinearIndependent (ZMod 7)
        (multiprimeSelmerFamily hasMultiprimeCocycles_zmod7PureCoboundary
          isBlochKatoCompatible_zmod7 isLocallyCrysFamily_zmod7PureCoboundary) := by
  have hcob : zmod7PureCoboundaryFamily.cocycle 0 =
      coboundaryLinearMap zmod7ExtPair ![0, -1] := by
    rw [coboundary_zmod7_neg_e1]
    rfl
  have hres := not_linearIndependent_of_mem_coboundary hasMultiprimeCocycles_zmod7PureCoboundary
    isBlochKatoCompatible_zmod7 isLocallyCrysFamily_zmod7PureCoboundary 0 ![0, -1] hcob
  exact ⟨fun hz ↦ absurd (congrFun (congrFun hz (Multiplicative.ofAdd ![1, 0, 0, 0])) 0)
    (by decide), hres.1, hres.2⟩

end NumberTheory.GaloisDeformation.CrysSubspaceU3
