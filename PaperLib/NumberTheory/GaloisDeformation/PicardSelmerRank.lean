module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Picard Endoscopic Generalized Matrix Algebras and Bloch-Kato Selmer Rank Bounds

This module develops Joël Bellaïche and Gaëtan Chenevier's construction of nonzero Bloch-Kato
extension classes in $H^1_f(F, \mathrm{Hom}(\chi, \rho_f))$ from endoscopic congruences between
quasi-split Picard $U(2, 1)$ and definite $U(3)$: diagonal Hermitian signature matrices and
Rogawski signs, twisted $\mathrm{Hom}(\chi, \rho_f)$ modules and inhomogeneous $H^1$, bordered
$(r, 1)$ Picard generalized matrix algebras with spanning/row-stabilizer injectivity and Nakayama
nonvanishing, Fontaine-Bloch-Kato crystalline $\mathrm{Ext}^1_f$ and non-critical triangulations,
Caraiani inertia trivialization, two-sided global Selmer bounds, and five sharpness theorems.

## References

* J. Bellaïche and G. Chenevier, *Formes non tempérées pour $U(3)$ et conjectures de Bloch-Kato*,
  Ann. Sci. École Norm. Sup. (4) **37** (2004), 611–662, Theorems 1 and 2.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Chapters 1, 2, 6 (Theorem 6.8.4), and 8.
-/

@[expose] public section

open scoped BigOperators

namespace NumberTheory.GaloisDeformation.PicardSelmerRank

private theorem vec2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
private theorem vec3_ext {α : Type*} {u v : Fin 3 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v := funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
private theorem mat2_ext {α : Type*} {M N : Matrix (Fin 2) (Fin 2) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := Matrix.ext fun
  | ⟨0, _⟩, ⟨0, _⟩ => h00 | ⟨0, _⟩, ⟨1, _⟩ => h01
  | ⟨1, _⟩, ⟨0, _⟩ => h10 | ⟨1, _⟩, ⟨1, _⟩ => h11

/-! ### 1. Hermitian signature matrices, balanced Hodge triples, and Rogawski signs -/

/-- Canonical diagonal Hermitian signature matrix $J_{p, q} = \mathrm{diag}(I_p, -I_q)$. -/
def hermitianSigMatrix (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℤ :=
  Matrix.diagonal (Fin.addCases (fun _ : Fin p ↦ (1 : ℤ)) (fun _ : Fin q ↦ (-1 : ℤ)))
/-- Doubled Rogawski endoscopic packet multiplicity $1 - \det(J_{p, q}) \varepsilon$. -/
def doubledRogawskiMult (p q : ℕ) (rootSign : ℤ) : ℤ :=
  1 - Matrix.det (hermitianSigMatrix p q) * rootSign
/-- Balanced regular three-weight predicate $w_0 < w_1 < w_2$ placing $\chi$ at middle weight. -/
def IsBalancedWeightTriple (w : Fin 3 → ℤ) : Prop := w 0 < w 1 ∧ w 1 < w 2
/-- Relative Hodge-Tate jump pair $(w_0 - w_1,\, w_2 - w_1)$ of $\mathrm{Hom}(\chi, \rho_f)$. -/
def relativeHodgeJumps (w : Fin 3 → ℤ) : Fin 2 → ℤ := ![w 0 - w 1, w 2 - w 1]
/-- Exact Landherr determinant formula $\det(J_{p, q}) = (-1)^q$. -/
@[scoped simp] theorem det_hermitianSigMatrix (p q : ℕ) :
    Matrix.det (hermitianSigMatrix p q) = (-1 : ℤ) ^ q := by
  unfold hermitianSigMatrix
  rw [Matrix.det_diagonal, Fin.prod_univ_add]
  simp
/-- Multiplicative involution `det(J_{p, q}) * det(J_{p, q}) = 1`. -/
@[scoped simp] theorem det_hermitianSigMatrix_mul_self (p q : ℕ) :
    Matrix.det (hermitianSigMatrix p q) * Matrix.det (hermitianSigMatrix p q) = 1 := by
  rw [det_hermitianSigMatrix, ← pow_add]
  exact Even.neg_one_pow ⟨q, rfl⟩
/-- Opposite signs $w_0 - w_1 < 0 < w_2 - w_1$ of relative Hodge-Tate jumps. -/
theorem relativeHodgeJumps_opposite_signs {w : Fin 3 → ℤ} (hw : IsBalancedWeightTriple w) :
    relativeHodgeJumps w 0 < 0 ∧ 0 < relativeHodgeJumps w 1 ∧
      relativeHodgeJumps w 0 < relativeHodgeJumps w 1 := by
  rcases hw with ⟨h01, h12⟩
  simp only [relativeHodgeJumps, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by linarith, by linarith⟩
/-- Sign dichotomy between quasi-split Picard $U(2, 1)$ and definite $U(3, 0)$. -/
theorem picard_definite_rogawski_dichotomy (rootSign : ℤ) :
    Matrix.det (hermitianSigMatrix 2 1) = -1 ∧ Matrix.det (hermitianSigMatrix 3 0) = 1 ∧
      doubledRogawskiMult 2 1 rootSign + doubledRogawskiMult 3 0 rootSign = 2 ∧
      doubledRogawskiMult 3 0 (-1) = 2 := by
  have hd21 : Matrix.det (hermitianSigMatrix 2 1) = -1 :=
    (det_hermitianSigMatrix 2 1).trans (by norm_num)
  have hd30 : Matrix.det (hermitianSigMatrix 3 0) = 1 :=
    (det_hermitianSigMatrix 3 0).trans (by norm_num)
  refine ⟨hd21, hd30, ?_, ?_⟩
  · simp only [doubledRogawskiMult, hd21, hd30]
    ring
  · norm_num [doubledRogawskiMult, hd30]
/-- Concrete balanced regular Hodge-Tate triple $(-2, 0, 3)$ for a Picard modular packet. -/
def picardBalancedWeights : Fin 3 → ℤ := ![-2, 0, 3]
/-- Closed ground verification for `picardBalancedWeights` and `hermitianSigMatrix 2 1`. -/
theorem picardBalancedWeights_verified :
    relativeHodgeJumps picardBalancedWeights 0 = -2 ∧
      relativeHodgeJumps picardBalancedWeights 1 = 3 ∧
      doubledRogawskiMult 2 1 (-1) = 0 ∧
      IsBalancedWeightTriple picardBalancedWeights := by
  refine ⟨rfl, rfl, ?_, ⟨by norm_num [picardBalancedWeights], by norm_num [picardBalancedWeights]⟩⟩
  norm_num [doubledRogawskiMult, det_hermitianSigMatrix]

/-! ### 2. Twisted $\mathrm{Hom}(\chi, \rho_f)$ representation and degree-one group cohomology -/

/-- Carrier of the twisted Galois representation $\mathrm{Hom}_L(\chi, \rho_f)$ of rank $r$. -/
structure PicardTwistedHom {r : ℕ} {G L : Type*} [Group G] [CommRing L]
    (cuspRep : G →* Matrix.GeneralLinearGroup (Fin r) L) (endoChar : G →* Lˣ) (M : Type*) where
  /-- Underlying column vector in `Fin r → M`. -/
  toVec : Fin r → M
section TwistedInstances
variable {r : ℕ} {G L : Type*} [Group G] [CommRing L]
  {cuspRep : G →* Matrix.GeneralLinearGroup (Fin r) L} {endoChar : G →* Lˣ}
/-- Extensionality for `PicardTwistedHom`. -/
@[scoped ext] theorem PicardTwistedHom.ext {M : Type*} {x y : PicardTwistedHom cuspRep endoChar M}
    (h : x.toVec = y.toVec) : x = y := by
  cases x with | mk _ => cases y with | mk _ => congr
/-- Additive commutative group structure on `PicardTwistedHom`. -/
scoped instance instAddCommGroupPicardTwistedHom {M : Type*} [AddCommGroup M] :
    AddCommGroup (PicardTwistedHom cuspRep endoChar M) :=
  { zero := ⟨0⟩, add := fun x y ↦ ⟨x.toVec + y.toVec⟩, neg := fun x ↦ ⟨-x.toVec⟩,
    sub := fun x y ↦ ⟨x.toVec - y.toVec⟩, nsmul := fun n x ↦ ⟨n • x.toVec⟩,
    zsmul := fun z x ↦ ⟨z • x.toVec⟩,
    add_assoc := fun _ _ _ ↦ PicardTwistedHom.ext (add_assoc _ _ _),
    zero_add := fun _ ↦ PicardTwistedHom.ext (zero_add _),
    add_zero := fun _ ↦ PicardTwistedHom.ext (add_zero _),
    nsmul_zero := fun _ ↦ PicardTwistedHom.ext (zero_smul ℕ _),
    nsmul_succ := fun _ _ ↦ PicardTwistedHom.ext (succ_nsmul _ _),
    sub_eq_add_neg := fun _ _ ↦ PicardTwistedHom.ext (sub_eq_add_neg _ _),
    zsmul_zero' := fun _ ↦ PicardTwistedHom.ext (zero_zsmul _),
    zsmul_succ' := fun _ _ ↦ PicardTwistedHom.ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ PicardTwistedHom.ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ PicardTwistedHom.ext (neg_add_cancel _),
    add_comm := fun _ _ ↦ PicardTwistedHom.ext (add_comm _ _) }
/-- Coordinatewise `R`-module structure on `PicardTwistedHom`. -/
scoped instance instModulePicardTwistedHom {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] : Module R (PicardTwistedHom cuspRep endoChar M) :=
  { smul := fun c x ↦ ⟨c • x.toVec⟩,
    one_smul := fun _ ↦ PicardTwistedHom.ext (one_smul R _),
    mul_smul := fun _ _ _ ↦ PicardTwistedHom.ext (mul_smul _ _ _),
    smul_zero := fun _ ↦ PicardTwistedHom.ext (smul_zero _),
    smul_add := fun _ _ _ ↦ PicardTwistedHom.ext (smul_add _ _ _),
    add_smul := fun _ _ _ ↦ PicardTwistedHom.ext (add_smul _ _ _),
    zero_smul := fun _ ↦ PicardTwistedHom.ext (zero_smul R _) }
/-- Twisted Galois action $g \bullet v = \chi(g)^{-1} \rho_f(g) v$ on `PicardTwistedHom`. -/
scoped instance instDistribMulActionPicardTwistedHom {M : Type*} [AddCommGroup M] [Module L M] :
    DistribMulAction G (PicardTwistedHom cuspRep endoChar M) where
  smul g x := ⟨fun i ↦
    (↑(endoChar g)⁻¹ : L) • ∑ j : Fin r, (cuspRep g : Matrix (Fin r) (Fin r) L) i j • x.toVec j⟩
  one_smul x := PicardTwistedHom.ext <| funext fun i ↦ by
    have h1 : (cuspRep 1 : Matrix (Fin r) (Fin r) L) = 1 := congrArg Units.val (map_one cuspRep)
    have h2 : (↑(endoChar 1)⁻¹ : L) = 1 := by rw [map_one, inv_one, Units.val_one]
    change (↑(endoChar 1)⁻¹ : L) •
        ∑ j : Fin r, (cuspRep 1 : Matrix (Fin r) (Fin r) L) i j • x.toVec j = x.toVec i
    rw [h1, h2, one_smul, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Matrix.one_apply_ne (Ne.symm hji), zero_smul]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  mul_smul g h x := PicardTwistedHom.ext <| funext fun i ↦ by
    let Cg : Matrix (Fin r) (Fin r) L := cuspRep g
    let Ch : Matrix (Fin r) (Fin r) L := cuspRep h
    have h1 : (cuspRep (g * h) : Matrix (Fin r) (Fin r) L) = Cg * Ch :=
      congrArg Units.val (map_mul cuspRep g h)
    have h2 : (↑(endoChar (g * h))⁻¹ : L) = (↑(endoChar g)⁻¹ : L) * (↑(endoChar h)⁻¹ : L) := by
      rw [map_mul, mul_inv, Units.val_mul]
    have hcommL : ∀ (a b : L) (m : M), a • (b • m) = b • (a • m) := fun a b m ↦ by
      rw [← mul_smul, mul_comm, mul_smul]
    change (↑(endoChar (g * h))⁻¹ : L) •
        ∑ k : Fin r, (cuspRep (g * h) : Matrix (Fin r) (Fin r) L) i k • x.toVec k =
      (↑(endoChar g)⁻¹ : L) • ∑ j : Fin r, Cg i j •
        ((↑(endoChar h)⁻¹ : L) • ∑ k : Fin r, Ch j k • x.toVec k)
    rw [h1, h2, mul_smul]
    congr 1
    have hL : ∑ k : Fin r, ((Cg * Ch) i k) • x.toVec k =
        ∑ j : Fin r, ∑ k : Fin r, (Cg i j * Ch j k) • x.toVec k := by
      simp_rw [Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_comm
    rw [hL, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcommL (Cg i j) (↑(endoChar h)⁻¹ : L)]
    congr 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_smul (Cg i j) (Ch j k) (x.toVec k)
  smul_zero g := PicardTwistedHom.ext <| funext fun i ↦ by
    change (↑(endoChar g)⁻¹ : L) •
      ∑ j : Fin r, (cuspRep g : Matrix (Fin r) (Fin r) L) i j • (0 : M) = 0
    simp
  smul_add g x y := PicardTwistedHom.ext <| funext fun i ↦ by
    let Cg : Matrix (Fin r) (Fin r) L := cuspRep g
    change (↑(endoChar g)⁻¹ : L) • ∑ j : Fin r, Cg i j • (x.toVec j + y.toVec j) =
      ((↑(endoChar g)⁻¹ : L) • ∑ j : Fin r, Cg i j • x.toVec j) +
        ((↑(endoChar g)⁻¹ : L) • ∑ j : Fin r, Cg i j • y.toVec j)
    simp_rw [smul_add, Finset.sum_add_distrib, smul_add]
private theorem tower_smul_comm {R M : Type*} [CommRing R] [Algebra R L]
    [AddCommGroup M] [Module R M] [Module L M] [IsScalarTower R L M]
    (c : R) (l : L) (m : M) : l • (c • m) = c • (l • m) := by
  rw [← algebraMap_smul L c m, smul_smul, mul_comm, ← smul_smul, algebraMap_smul]
/-- Commutativity between the twisted `G`-action and `R`-scalar multiplication along `R → L → M`. -/
scoped instance instSMulCommClassPicardTwistedHom {R M : Type*} [CommRing R] [Algebra R L]
    [AddCommGroup M] [Module R M] [Module L M] [IsScalarTower R L M] :
    SMulCommClass G R (PicardTwistedHom cuspRep endoChar M) where
  smul_comm g c x := PicardTwistedHom.ext <| funext fun i ↦ by
    let Cg : Matrix (Fin r) (Fin r) L := cuspRep g
    change (↑(endoChar g)⁻¹ : L) • ∑ j : Fin r, Cg i j • (c • x.toVec j) =
      c • ((↑(endoChar g)⁻¹ : L) • ∑ j : Fin r, Cg i j • x.toVec j)
    have hsum : ∑ j : Fin r, Cg i j • (c • x.toVec j) =
        c • ∑ j : Fin r, Cg i j • x.toVec j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ tower_smul_comm c (Cg i j) (x.toVec j)
    rw [hsum, tower_smul_comm]
/-- Simp evaluation of the twisted `G`-action on `PicardTwistedHom` at coordinate `i`. -/
@[scoped simp] theorem toVec_smul_group {M : Type*} [AddCommGroup M] [Module L M]
    (g : G) (x : PicardTwistedHom cuspRep endoChar M) (i : Fin r) :
    (g • x).toVec i = (↑(endoChar g)⁻¹ : L) •
      ∑ j : Fin r, (cuspRep g : Matrix (Fin r) (Fin r) L) i j • x.toVec j := rfl
end TwistedInstances
/-- Unipotent shearing representation `Multiplicative ℤ →* GL₂(ℚ)`. -/
def shearCuspRepQ : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℚ where
  toFun g :=
    { val := Matrix.of ![![1, Int.cast (Multiplicative.toAdd g)], ![0, 1]],
      inv := Matrix.of ![![1, -Int.cast (Multiplicative.toAdd g)], ![0, 1]],
      val_inv := Matrix.ext fun
        | ⟨0, _⟩, ⟨0, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two]
        | ⟨0, _⟩, ⟨1, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two]
        | ⟨1, _⟩, ⟨0, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two]
        | ⟨1, _⟩, ⟨1, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two],
      inv_val := Matrix.ext fun
        | ⟨0, _⟩, ⟨0, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two]
        | ⟨0, _⟩, ⟨1, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two]
        | ⟨1, _⟩, ⟨0, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two]
        | ⟨1, _⟩, ⟨1, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two] }
  map_one' := Units.ext <| Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => by simp
    | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl
  map_mul' g h := Units.ext <| Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two]
    | ⟨0, _⟩, ⟨1, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    | ⟨1, _⟩, ⟨0, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two]
    | ⟨1, _⟩, ⟨1, _⟩ => by simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Dyadic character `Multiplicative ℤ →* ℚˣ` sending $m \mapsto 2^m$. -/
def dyadicCharQ : Multiplicative ℤ →* ℚˣ where
  toFun g := (Units.mk0 (2 : ℚ) (by norm_num)) ^ Multiplicative.toAdd g
  map_one' := by simp
  map_mul' g h := by rw [toAdd_mul, zpow_add]
/-- Closed ground producer 1 for `PicardTwistedHom` over `ℚ`: vector `(3, -4)`. -/
def twistedHomFirstQ : PicardTwistedHom shearCuspRepQ dyadicCharQ ℚ := ⟨![3, -4]⟩
/-- Closed ground producer 2 for `PicardTwistedHom` over `ℚ`: vector `(-2, 5)`. -/
def twistedHomSecondQ : PicardTwistedHom shearCuspRepQ dyadicCharQ ℚ := ⟨![-2, 5]⟩
/-- Closed ground evaluation of the twisted Galois action on both ground vectors. -/
theorem twistedHomGround_eval :
    (Multiplicative.ofAdd (1 : ℤ) • twistedHomFirstQ).toVec 0 = -1 / 2 ∧
      (Multiplicative.ofAdd (1 : ℤ) • twistedHomFirstQ).toVec 1 = -2 ∧
      (Multiplicative.ofAdd (2 : ℤ) • twistedHomSecondQ).toVec 0 = 2 ∧
      (Multiplicative.ofAdd (2 : ℤ) • twistedHomSecondQ).toVec 1 = 5 / 4 := by
  have hc1 : (↑(dyadicCharQ (Multiplicative.ofAdd 1))⁻¹ : ℚ) = 1 / 2 := by
    change (↑((Units.mk0 (2 : ℚ) (by norm_num) ^ (1 : ℤ))⁻¹) : ℚ) = 1 / 2
    rw [zpow_one]
    norm_num
  have hc2 : (↑(dyadicCharQ (Multiplicative.ofAdd 2))⁻¹ : ℚ) = 1 / 4 := by
    change (↑((Units.mk0 (2 : ℚ) (by norm_num) ^ (2 : ℤ))⁻¹) : ℚ) = 1 / 4
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toVec_smul_group, hc1, Fin.sum_univ_two]
    simp [shearCuspRepQ, twistedHomFirstQ, smul_eq_mul]
    norm_num
  · rw [toVec_smul_group, hc1, Fin.sum_univ_two]
    simp [shearCuspRepQ, twistedHomFirstQ, smul_eq_mul]
    norm_num
  · rw [toVec_smul_group, hc2, Fin.sum_univ_two]
    simp [shearCuspRepQ, twistedHomSecondQ, smul_eq_mul]
    norm_num
  · rw [toVec_smul_group, hc2, Fin.sum_univ_two]
    simp [shearCuspRepQ, twistedHomSecondQ, smul_eq_mul]
    norm_num
/-- Inhomogeneous degree-one $1$-cocycle predicate $c(gh) = c(g) + g \bullet c(h)$. -/
def IsInhomCocycle (G N : Type*) [Mul G] [AddCommGroup N] [DistribSMul G N] (c : G → N) : Prop :=
  ∀ g h : G, c (g * h) = c g + g • c h
/-- Submodule $Z^1(G, N) \le (G \to N)$ of inhomogeneous $1$-cocycles over $R$. -/
def cocycleSubmodule (R G N : Type*) [Semiring R] [Mul G] [AddCommGroup N] [Module R N]
    [DistribSMul G N] [SMulCommClass G R N] : Submodule R (G → N) where
  carrier := {c | IsInhomCocycle G N c}
  zero_mem' _ _ := by simp
  add_mem' {c₁ c₂} h₁ h₂ g h := by
    simp only [Pi.add_apply, h₁ g h, h₂ g h, smul_add]
    abel
  smul_mem' r c hc g h := by simp only [Pi.smul_apply, hc g h, smul_add, smul_comm g r (c h)]
section DegreeOneCohomology
variable (R G N : Type*) [Ring R] [Group G] [AddCommGroup N] [Module R N]
  [DistribMulAction G N] [SMulCommClass G R N]
/-- Principal $1$-coboundary $R$-linear map $N \to Z^1(G, N)$. -/
def coboundaryLinearMap : N →ₗ[R] cocycleSubmodule R G N where
  toFun x := ⟨fun g ↦ g • x - x, fun g h ↦ by
    dsimp only
    rw [mul_smul, smul_sub]
    abel⟩
  map_add' x y := Subtype.ext <| funext fun g ↦ by
    change g • (x + y) - (x + y) = (g • x - x) + (g • y - y)
    rw [smul_add]
    abel
  map_smul' r x := Subtype.ext <| funext fun g ↦ by
    change g • (r • x) - r • x = r • (g • x - x)
    rw [smul_sub, smul_comm g r x]
/-- Submodule $B^1(G, N) \le Z^1(G, N)$ of principal $1$-coboundaries. -/
def coboundarySubmodule : Submodule R (cocycleSubmodule R G N) :=
  LinearMap.range (coboundaryLinearMap R G N)
/-- Algebraic degree-one group cohomology $R$-module $H^1(G, N) = Z^1(G, N) / B^1(G, N)$. -/
def CohomologyH1 : Type _ := cocycleSubmodule R G N ⧸ coboundarySubmodule R G N
end DegreeOneCohomology
section CohomologyInstances
variable {R G N : Type*} [Ring R] [Group G] [AddCommGroup N] [Module R N]
  [DistribMulAction G N] [SMulCommClass G R N]
/-- Quotient `AddCommGroup` structure on `CohomologyH1`. -/
scoped instance instAddCommGroupCohomologyH1 : AddCommGroup (CohomologyH1 R G N) :=
  Submodule.Quotient.addCommGroup (coboundarySubmodule R G N)
/-- Quotient `Module R` structure on `CohomologyH1`. -/
scoped instance instModuleCohomologyH1 : Module R (CohomologyH1 R G N) :=
  Submodule.Quotient.module (coboundarySubmodule R G N)
end CohomologyInstances
/-- Canonical $R$-linear cohomology projection $Z^1(G, N) \to H^1(G, N)$. -/
def cohomologyClassMk (R G N : Type*) [Ring R] [Group G] [AddCommGroup N] [Module R N]
    [DistribMulAction G N] [SMulCommClass G R N] :
    cocycleSubmodule R G N →ₗ[R] CohomologyH1 R G N :=
  Submodule.mkQ (coboundarySubmodule R G N)
/-- Restriction $R$-linear map $H^1(G, N) \to H^1(H, N)$ to a subgroup $H \le G$. -/
def restrictCohomologyH1 (R : Type*) {G : Type*} [Group G] (H : Subgroup G) (N : Type*)
    [Ring R] [AddCommGroup N] [Module R N] [DistribMulAction G N]
    [SMulCommClass G R N] : CohomologyH1 R G N →ₗ[R] CohomologyH1 R H N :=
  Submodule.mapQ (coboundarySubmodule R G N) (coboundarySubmodule R H N)
    { toFun := fun z ↦ ⟨fun h ↦ z.1 h.1, fun h₁ h₂ ↦ z.2 h₁.1 h₂.1⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ ⟨x, hx⟩ ↦ ⟨x, hx ▸ rfl⟩)
section CohomologyAPI
variable {R G N : Type*} [Ring R] [Group G] [AddCommGroup N] [Module R N]
  [DistribMulAction G N] [SMulCommClass G R N]
/-- Coboundary membership and exact vanishing criterion for `cohomologyClassMk`. -/
theorem cohomologyClassMk_eq_zero_iff (z : cocycleSubmodule R G N) :
    (∀ x : N, coboundaryLinearMap R G N x ∈ coboundarySubmodule R G N) ∧
      (cohomologyClassMk R G N z = 0 ↔ ∃ x : N, ∀ g : G, z.1 g = g • x - x) := by
  refine ⟨fun x ↦ ⟨x, rfl⟩, ?_⟩
  change Submodule.Quotient.mk (p := coboundarySubmodule R G N) z = 0 ↔
    ∃ x : N, ∀ g : G, z.1 g = g • x - x
  rw [Submodule.Quotient.mk_eq_zero, coboundarySubmodule, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun g ↦ (congrFun (congrArg Subtype.val hx) g).symm⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext (funext fun g ↦ (hx g).symm)⟩⟩
/-- Every $1$-cocycle vanishes at $1$, and restriction to $H \le G$ vanishes when $z|_H = 0$. -/
theorem restrictCohomologyH1_eq_zero_of_forall_mem (H : Subgroup G) (z : cocycleSubmodule R G N)
    (hvan : ∀ g : G, g ∈ H → z.1 g = 0) :
    z.1 1 = 0 ∧ restrictCohomologyH1 R H N (cohomologyClassMk R G N z) = 0 := by
  have h1 : z.1 1 = 0 := by
    have hz := z.2 1 1
    rw [mul_one, one_smul] at hz
    exact add_left_cancel (hz.symm.trans (add_zero (z.1 1)).symm)
  refine ⟨h1, ?_⟩
  change Submodule.Quotient.mk (p := coboundarySubmodule R H N) ⟨fun h ↦ z.1 h.1, _⟩ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨0, Subtype.ext (funext fun h ↦ ?_)⟩
  change (h : G) • (0 : N) - 0 = z.1 h.1
  rw [smul_zero, sub_zero, hvan h.1 h.2]
end CohomologyAPI

/-! ### 3. Bordered $(r, 1)$ Picard generalized matrix algebras and Nakayama nonvanishing -/

/-- Element of a bordered $(r, 1)$ Picard generalized matrix algebra over $R$. -/
structure PicardGMA {R B C : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (r : ℕ) (μ : B →ₗ[R] C →ₗ[R] R) where
  /-- Upper-left $r \times r$ cuspidal block in $M_r(R)$. -/
  cuspBlock : Matrix (Fin r) (Fin r) R
  /-- Upper-right $r \times 1$ extension column with entries in $B$. -/
  upperCol : Fin r → B
  /-- Lower-left $1 \times r$ co-extension row with entries in $C$. -/
  lowerRow : Fin r → C
  /-- Lower-right $1 \times 1$ endoscopic scalar entry in $R$. -/
  endoDiag : R

section PicardGMABasic
variable {R B C : Type*} [CommRing R] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {r : ℕ} {μ : B →ₗ[R] C →ₗ[R] R}

/-- Extensionality for `PicardGMA`. -/
@[scoped ext] theorem PicardGMA.ext {X Y : PicardGMA r μ} (hc : X.cuspBlock = Y.cuspBlock)
    (hu : X.upperCol = Y.upperCol) (hl : X.lowerRow = Y.lowerRow) (he : X.endoDiag = Y.endoDiag) :
    X = Y := by cases X with | mk _ _ _ _ => cases Y with | mk _ _ _ _ => congr
/-- Multiplicative identity element $\mathrm{diag}(I_r, 1)$ of `PicardGMA r μ`. -/
def picardOne (r : ℕ) (μ : B →ₗ[R] C →ₗ[R] R) : PicardGMA r μ := ⟨1, 0, 0, 1⟩
/-- Bordered $(r, 1)$ generalized matrix multiplication on `PicardGMA r μ`. -/
def picardMul (X Y : PicardGMA r μ) : PicardGMA r μ where
  cuspBlock := Matrix.of fun i j ↦
    (X.cuspBlock * Y.cuspBlock) i j + μ (X.upperCol i) (Y.lowerRow j)
  upperCol i := (∑ k : Fin r, X.cuspBlock i k • Y.upperCol k) + Y.endoDiag • X.upperCol i
  lowerRow j := (∑ k : Fin r, Y.cuspBlock k j • X.lowerRow k) + X.endoDiag • Y.lowerRow j
  endoDiag := (∑ k : Fin r, μ (Y.upperCol k) (X.lowerRow k)) + X.endoDiag * Y.endoDiag
/-- Iterated natural-number power $X^n$ in `PicardGMA r μ`. -/
def picardNatPow (X : PicardGMA r μ) : ℕ → PicardGMA r μ
  | 0 => picardOne r μ
  | n + 1 => picardMul (picardNatPow X n) X
/-- Trace functional $\mathrm{tr}(A) + d \in R$ on `PicardGMA r μ`. -/
def picardTrace (X : PicardGMA r μ) : R := Matrix.trace X.cuspBlock + X.endoDiag
/-- Reducibility ideal $I_{\mathrm{red}}(\mu) \triangleleft R$ generated by all $\mu(b, c)$. -/
def reducibilityIdeal (μ : B →ₗ[R] C →ₗ[R] R) : Ideal R :=
  Ideal.span {x : R | ∃ (b : B) (c : C), μ b c = x}
/-- Bellaïche-Chenevier generalized matrix algebra associativity condition `(GMA2)` on $\mu$. -/
def IsGMAPairing (μ : B →ₗ[R] C →ₗ[R] R) : Prop :=
  (∀ (b₁ b₂ : B) (c : C), μ b₁ c • b₂ = μ b₂ c • b₁) ∧
    (∀ (b : B) (c₁ c₂ : C), μ b c₁ • c₂ = μ b c₂ • c₁)
/-- Multiplicative representation predicate `ρ(1) = 1` and `ρ(gh) = ρ(g) ρ(h)` into `PicardGMA`. -/
def IsGMARepresentation {G : Type*} [Group G] (μ : B →ₗ[R] C →ₗ[R] R) (ρ : G → PicardGMA r μ) :
    Prop := ρ 1 = picardOne r μ ∧ ∀ g h : G, ρ (g * h) = picardMul (ρ g) (ρ h)

/-- Left and right identity laws for `picardOne` under `picardMul`. -/
@[scoped simp] theorem picardMul_one_and_one_picardMul (X : PicardGMA r μ) :
    picardMul X (picardOne r μ) = X ∧ picardMul (picardOne r μ) X = X := by
  refine ⟨PicardGMA.ext ?_ (funext fun i ↦ by simp [picardMul, picardOne]) ?_
      (by simp [picardMul, picardOne]),
    PicardGMA.ext ?_ ?_ (funext fun j ↦ by simp [picardMul, picardOne])
      (by simp [picardMul, picardOne])⟩
  · ext i j
    simp [picardMul, picardOne]
  · funext j
    change (∑ k : Fin r, (1 : Matrix (Fin r) (Fin r) R) k j • X.lowerRow k) +
        X.endoDiag • (0 : C) = X.lowerRow j
    rw [smul_zero, add_zero, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [Matrix.one_apply_ne hkj, zero_smul]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · ext i j
    simp [picardMul, picardOne]
  · funext i
    change (∑ k : Fin r, (1 : Matrix (Fin r) (Fin r) R) i k • X.upperCol k) +
        X.endoDiag • (0 : B) = X.upperCol i
    rw [smul_zero, add_zero, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      rw [Matrix.one_apply_ne (Ne.symm hki), zero_smul]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
/-- Associativity of `picardMul` whenever $\mu$ satisfies `IsGMAPairing`. -/
theorem picardMul_assoc_of_isGMAPairing (hμ : IsGMAPairing μ) (X Y Z : PicardGMA r μ) :
    picardMul (picardMul X Y) Z = picardMul X (picardMul Y Z) := by
  rcases hμ with ⟨hB, hC⟩
  apply PicardGMA.ext
  · ext i l
    simp only [picardMul, Matrix.of_apply, Matrix.mul_apply, map_add, map_sum, map_smul,
      LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j k ↦ X.cuspBlock i k * (Y.cuspBlock k j * Z.cuspBlock j l)),
      show ∑ k : Fin r, Z.cuspBlock k l * μ (X.upperCol i) (Y.lowerRow k) =
        ∑ k : Fin r, μ (X.upperCol i) (Y.lowerRow k) * Z.cuspBlock k l from
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]
    abel
  · funext i
    simp only [picardMul, Matrix.of_apply, Matrix.mul_apply]
    simp_rw [add_smul, Finset.sum_smul, smul_add, Finset.smul_sum, Finset.sum_add_distrib,
      ← mul_smul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j ↦ (X.cuspBlock i j * Y.cuspBlock j k) • Z.upperCol k),
      show ∑ k : Fin r, μ (X.upperCol i) (Y.lowerRow k) • Z.upperCol k =
        ∑ k : Fin r, μ (Z.upperCol k) (Y.lowerRow k) • X.upperCol i from
          Finset.sum_congr rfl fun k _ ↦ hB (X.upperCol i) (Z.upperCol k) (Y.lowerRow k),
      show ∑ k : Fin r, (Z.endoDiag * X.cuspBlock i k) • Y.upperCol k =
        ∑ k : Fin r, (X.cuspBlock i k * Z.endoDiag) • Y.upperCol k from
          Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm],
      show (Z.endoDiag * Y.endoDiag) • X.upperCol i = (Y.endoDiag * Z.endoDiag) • X.upperCol i by
        rw [mul_comm]]
    abel
  · funext l
    simp only [picardMul, Matrix.of_apply, Matrix.mul_apply]
    simp_rw [add_smul, Finset.sum_smul, smul_add, Finset.smul_sum, Finset.sum_add_distrib,
      ← mul_smul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j k ↦ (Z.cuspBlock j l * Y.cuspBlock k j) • X.lowerRow k)]
    have hswap : ∀ k j : Fin r, (Z.cuspBlock j l * Y.cuspBlock k j) • X.lowerRow k =
        (Y.cuspBlock k j * Z.cuspBlock j l) • X.lowerRow k := fun k j ↦ by rw [mul_comm]
    simp_rw [hswap]
    rw [show ∑ j : Fin r, μ (Y.upperCol j) (Z.lowerRow l) • X.lowerRow j =
        ∑ j : Fin r, μ (Y.upperCol j) (X.lowerRow j) • Z.lowerRow l from
          Finset.sum_congr rfl fun j _ ↦ hC (Y.upperCol j) (Z.lowerRow l) (X.lowerRow j),
      show ∑ j : Fin r, (Z.cuspBlock j l * X.endoDiag) • Y.lowerRow j =
        ∑ j : Fin r, (X.endoDiag * Z.cuspBlock j l) • Y.lowerRow j from
          Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]]
    abel
  · simp only [picardMul, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j k ↦ Y.cuspBlock k j * μ (Z.upperCol j) (X.lowerRow k)),
      show ∑ k : Fin r, μ (Y.upperCol k) (X.lowerRow k) * Z.endoDiag =
        ∑ k : Fin r, Z.endoDiag * μ (Y.upperCol k) (X.lowerRow k) from
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]
    abel
/-- Addition law `picardNatPow X (m + n) = picardMul (picardNatPow X m) (picardNatPow X n)`. -/
theorem picardNatPow_add (hμ : IsGMAPairing μ) (X : PicardGMA r μ) (m n : ℕ) :
    picardNatPow X (m + n) = picardMul (picardNatPow X m) (picardNatPow X n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    exact ((picardMul_one_and_one_picardMul (picardNatPow X m)).1).symm
  | succ k ih =>
    rw [Nat.add_succ]
    change picardMul (picardNatPow X (m + k)) X =
      picardMul (picardNatPow X m) (picardMul (picardNatPow X k) X)
    rw [ih, picardMul_assoc_of_isGMAPairing hμ]
/-- Every $\mu(b, c)$ lies in `reducibilityIdeal μ`, which vanishes iff $\mu = 0$. -/
theorem mem_reducibilityIdeal_and_eq_bot_iff (μ : B →ₗ[R] C →ₗ[R] R) :
    (∀ (b : B) (c : C), μ b c ∈ reducibilityIdeal μ) ∧
      (reducibilityIdeal μ = ⊥ ↔ μ = 0) := by
  have hmem : ∀ (b : B) (c : C), μ b c ∈ reducibilityIdeal μ := fun b c ↦
    Ideal.subset_span ⟨b, c, rfl⟩
  refine ⟨hmem, ⟨fun hbot ↦ LinearMap.ext fun b ↦ LinearMap.ext fun c ↦
    Ideal.mem_bot.mp (hbot ▸ hmem b c), fun hzero ↦ ?_⟩⟩
  rw [reducibilityIdeal, Ideal.span_eq_bot]
  rintro x ⟨b, c, rfl⟩
  simp [hzero]
end PicardGMABasic
section PicardGMAExtension
variable {G R L B C M : Type*} [Group G] [CommRing R] [CommRing L] [Algebra R L]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup M] [Module R M] [Module L M] [IsScalarTower R L M]
  {r : ℕ} {μ : B →ₗ[R] C →ₗ[R] R}
private theorem map_cuspBlock_mul_mod {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) (X Y : PicardGMA r μ) :
    (picardMul X Y).cuspBlock.map (algebraMap R L) =
      X.cuspBlock.map (algebraMap R L) * Y.cuspBlock.map (algebraMap R L) := by
  ext i j
  simp only [picardMul, Matrix.map_apply, Matrix.of_apply, map_add, Matrix.mul_apply, map_sum,
    map_mul]
  rw [hIL _ (hI ((mem_reducibilityIdeal_and_eq_bot_iff μ).1 _ _)), add_zero]
private theorem map_endoDiag_mul_mod {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) (X Y : PicardGMA r μ) :
    algebraMap R L (picardMul X Y).endoDiag =
      algebraMap R L X.endoDiag * algebraMap R L Y.endoDiag := by
  simp only [picardMul, map_add, map_sum, map_mul]
  rw [Finset.sum_eq_zero fun k _ ↦ hIL _ (hI ((mem_reducibilityIdeal_and_eq_bot_iff μ).1 _ _)),
    zero_add]
private theorem map_one_cuspBlock (μ : B →ₗ[R] C →ₗ[R] R) :
    ((picardOne r μ).cuspBlock.map (algebraMap R L) : Matrix (Fin r) (Fin r) L) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [picardOne]
  · simp [picardOne, Matrix.one_apply_ne hij]
/-- Residual cuspidal representation $\bar{\rho}_f : G \to \mathrm{GL}_r(L)$ modulo $I$. -/
def cuspRepOfGMA {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) {ρ : G → PicardGMA r μ}
    (hρ : IsGMARepresentation μ ρ) : G →* Matrix.GeneralLinearGroup (Fin r) L where
  toFun g :=
    { val := (ρ g).cuspBlock.map (algebraMap R L), inv := (ρ g⁻¹).cuspBlock.map (algebraMap R L),
      val_inv := by
        rw [← map_cuspBlock_mul_mod hI hIL, ← hρ.2 g g⁻¹, mul_inv_cancel, hρ.1,
          map_one_cuspBlock (L := L) μ],
      inv_val := by
        rw [← map_cuspBlock_mul_mod hI hIL, ← hρ.2 g⁻¹ g, inv_mul_cancel, hρ.1,
          map_one_cuspBlock (L := L) μ] }
  map_one' := Units.ext <| by
    change (ρ 1).cuspBlock.map (algebraMap R L) = 1
    rw [hρ.1, map_one_cuspBlock (L := L) μ]
  map_mul' g h := Units.ext <| by
    change (ρ (g * h)).cuspBlock.map (algebraMap R L) =
      (ρ g).cuspBlock.map (algebraMap R L) * (ρ h).cuspBlock.map (algebraMap R L)
    rw [hρ.2 g h, map_cuspBlock_mul_mod hI hIL]
/-- Residual endoscopic character $\bar{\chi} : G \to L^\times$ modulo $I$. -/
def endoCharOfGMA {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) {ρ : G → PicardGMA r μ}
    (hρ : IsGMARepresentation μ ρ) : G →* Lˣ where
  toFun g :=
    { val := algebraMap R L (ρ g).endoDiag, inv := algebraMap R L (ρ g⁻¹).endoDiag,
      val_inv := by
        rw [← map_endoDiag_mul_mod hI hIL, ← hρ.2 g g⁻¹, mul_inv_cancel, hρ.1]
        simp [picardOne],
      inv_val := by
        rw [← map_endoDiag_mul_mod hI hIL, ← hρ.2 g⁻¹ g, inv_mul_cancel, hρ.1]
        simp [picardOne] }
  map_one' := Units.ext <| by
    change algebraMap R L (ρ 1).endoDiag = 1
    rw [hρ.1]
    simp [picardOne]
  map_mul' g h := Units.ext <| by
    change algebraMap R L (ρ (g * h)).endoDiag =
      algebraMap R L (ρ g).endoDiag * algebraMap R L (ρ h).endoDiag
    rw [hρ.2 g h, map_endoDiag_mul_mod hI hIL]
/-- Residual trace splitting modulo $I$. -/
theorem map_picardTrace_eq_trace_add_char {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) {ρ : G → PicardGMA r μ}
    (hρ : IsGMARepresentation μ ρ) (g : G) :
    algebraMap R L (picardTrace (ρ g)) =
      Matrix.trace (cuspRepOfGMA hI hIL hρ g : Matrix (Fin r) (Fin r) L) +
        (endoCharOfGMA hI hIL hρ g : L) := by
  unfold picardTrace
  rw [map_add]
  congr 1
  simp [Matrix.trace, cuspRepOfGMA]
/-- Bellaïche-Chenevier inhomogeneous $1$-cochain $c_\varphi(g)_i$. -/
def extCochain {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) {ρ : G → PicardGMA r μ}
    (hρ : IsGMARepresentation μ ρ) (φ : B →ₗ[R] M) (g : G) :
    PicardTwistedHom (cuspRepOfGMA hI hIL hρ) (endoCharOfGMA hI hIL hρ) M :=
  ⟨fun i ↦ (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) • φ ((ρ g).upperCol i)⟩

/-- Every `extCochain` satisfies the inhomogeneous $1$-cocycle law. -/
theorem isInhomCocycle_extCochain {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) {ρ : G → PicardGMA r μ}
    (hρ : IsGMARepresentation μ ρ) (φ : B →ₗ[R] M) :
    IsInhomCocycle G (PicardTwistedHom (cuspRepOfGMA hI hIL hρ) (endoCharOfGMA hI hIL hρ) M)
      (extCochain hI hIL hρ φ) := by
  intro g h
  apply PicardTwistedHom.ext
  funext i
  change (extCochain hI hIL hρ φ (g * h)).toVec i =
    (extCochain hI hIL hρ φ g).toVec i + (g • extCochain hI hIL hρ φ h).toVec i
  rw [toVec_smul_group]
  simp only [extCochain]
  have hup : (ρ (g * h)).upperCol i =
      (∑ k : Fin r, (ρ g).cuspBlock i k • (ρ h).upperCol k) + (ρ h).endoDiag • (ρ g).upperCol i :=
    congrFun (congrArg PicardGMA.upperCol (hρ.2 g h)) i
  have hchi_mul : (↑(endoCharOfGMA hI hIL hρ (g * h))⁻¹ : L) =
      (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) * (↑(endoCharOfGMA hI hIL hρ h)⁻¹ : L) := by
    rw [map_mul, mul_inv, Units.val_mul]
  rw [hup, map_add, map_sum, map_smul, hchi_mul, smul_add]
  have hterm2 : ((↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) *
        (↑(endoCharOfGMA hI hIL hρ h)⁻¹ : L)) • ((ρ h).endoDiag • φ ((ρ g).upperCol i)) =
      (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) • φ ((ρ g).upperCol i) := by
    have hcancel : (↑(endoCharOfGMA hI hIL hρ h)⁻¹ : L) * algebraMap R L (ρ h).endoDiag = 1 :=
      Units.inv_mul (endoCharOfGMA hI hIL hρ h)
    rw [← algebraMap_smul L (ρ h).endoDiag, smul_smul, mul_assoc, hcancel, mul_one]
  have hterm1 : ((↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) * (↑(endoCharOfGMA hI hIL hρ h)⁻¹ : L)) •
        (∑ k : Fin r, φ ((ρ g).cuspBlock i k • (ρ h).upperCol k)) =
      (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) •
        ∑ k : Fin r, (cuspRepOfGMA hI hIL hρ g : Matrix (Fin r) (Fin r) L) i k •
          ((↑(endoCharOfGMA hI hIL hρ h)⁻¹ : L) • φ ((ρ h).upperCol k)) := by
    rw [mul_smul, Finset.smul_sum]
    refine congrArg ((↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [map_smul, ← algebraMap_smul L ((ρ g).cuspBlock i k), ← mul_smul, mul_comm, mul_smul]
    rfl
  rw [hterm1, hterm2, add_comm]

/-- Bellaïche-Chenevier $R$-linear extension cohomology homomorphism $\iota_{\mathrm{BC}}$. -/
def extClassMap {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) {ρ : G → PicardGMA r μ}
    (hρ : IsGMARepresentation μ ρ) :
    (B →ₗ[R] M) →ₗ[R]
      CohomologyH1 R G (PicardTwistedHom (cuspRepOfGMA hI hIL hρ) (endoCharOfGMA hI hIL hρ) M) :=
  (cohomologyClassMk R G
    (PicardTwistedHom (cuspRepOfGMA hI hIL hρ) (endoCharOfGMA hI hIL hρ) M)).comp
    ({ toFun := fun φ ↦ ⟨extCochain hI hIL hρ φ, isInhomCocycle_extCochain hI hIL hρ φ⟩,
       map_add' := fun φ₁ φ₂ ↦ Subtype.ext <| funext fun g ↦
         PicardTwistedHom.ext <| funext fun i ↦ smul_add (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L)
           (φ₁ ((ρ g).upperCol i)) (φ₂ ((ρ g).upperCol i)),
       map_smul' := fun c φ ↦ Subtype.ext <| funext fun g ↦
         PicardTwistedHom.ext <| funext fun i ↦ by
           change (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) • (c • φ ((ρ g).upperCol i)) =
             c • ((↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) • φ ((ρ g).upperCol i))
           rw [← algebraMap_smul L c, smul_smul, mul_comm, ← smul_smul, algebraMap_smul] } :
      (B →ₗ[R] M) →ₗ[R] cocycleSubmodule R G
        (PicardTwistedHom (cuspRepOfGMA hI hIL hρ) (endoCharOfGMA hI hIL hρ) M))

/-- **Bellaïche-Chenevier GMA Spanning Injectivity Criterion** for `extClassMap`. -/
theorem extClassMap_injective_of_pure_span {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) {ρ : G → PicardGMA r μ} (hρ : IsGMARepresentation μ ρ)
    (hspan : ∀ b : B, ∃ (ι : Type) (s : Finset ι) (c : ι → R) (g : ι → G) (i₀ : Fin r),
      (∑ t ∈ s, c t • (ρ (g t)).upperCol i₀ = b) ∧
        (∀ j : Fin r, ∑ t ∈ s, algebraMap R L (c t) *
          (cuspRepOfGMA hI hIL hρ (g t) : Matrix (Fin r) (Fin r) L) i₀ j = 0) ∧
        (∑ t ∈ s, algebraMap R L (c t) * (endoCharOfGMA hI hIL hρ (g t) : L) = 0)) :
    Function.Injective (extClassMap (M := M) hI hIL hρ) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  rw [extClassMap, LinearMap.comp_apply, (cohomologyClassMk_eq_zero_iff _).2] at hφ
  rcases hφ with ⟨v₀, hv₀⟩
  have hrel : ∀ (g : G) (i : Fin r), φ ((ρ g).upperCol i) =
      (∑ j : Fin r, (cuspRepOfGMA hI hIL hρ g : Matrix (Fin r) (Fin r) L) i j • v₀.toVec j) -
        (endoCharOfGMA hI hIL hρ g : L) • v₀.toVec i := fun g i ↦ by
    have hgi : (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) • φ ((ρ g).upperCol i) =
        (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) •
          (∑ j : Fin r, (cuspRepOfGMA hI hIL hρ g : Matrix (Fin r) (Fin r) L) i j • v₀.toVec j) -
        v₀.toVec i := congrFun (congrArg PicardTwistedHom.toVec (hv₀ g)) i
    have hmul := congrArg ((endoCharOfGMA hI hIL hρ g : L) • ·) hgi
    rw [smul_sub, smul_smul, smul_smul, Units.mul_inv (endoCharOfGMA hI hIL hρ g),
      one_smul, one_smul] at hmul
    exact hmul
  ext b
  rcases hspan b with ⟨ι, s, c, g, i₀, hb, hA, hD⟩
  rw [← hb, map_sum]
  have hsum : ∑ t ∈ s, φ (c t • (ρ (g t)).upperCol i₀) =
      (∑ j : Fin r, (∑ t ∈ s, algebraMap R L (c t) *
        (cuspRepOfGMA hI hIL hρ (g t) : Matrix (Fin r) (Fin r) L) i₀ j) • v₀.toVec j) -
      (∑ t ∈ s, algebraMap R L (c t) * (endoCharOfGMA hI hIL hρ (g t) : L)) • v₀.toVec i₀ := by
    simp_rw [map_smul, hrel, ← algebraMap_smul L (c _), smul_sub, Finset.sum_sub_distrib,
      Finset.smul_sum, smul_smul]
    refine congrArg₂ (· - ·) ?_ (Finset.sum_smul).symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul).symm
  rw [hsum]
  simp [hA, hD]

/-- **Row-Stabilizer Shearing Injectivity Criterion** for `extClassMap`. -/
theorem extClassMap_injective_of_row_stabilizer {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) {ρ : G → PicardGMA r μ}
    (hρ : IsGMARepresentation μ ρ) (g₀ : G) (i₀ : Fin r)
    (hrow : ∀ j : Fin r, (cuspRepOfGMA hI hIL hρ g₀ : Matrix (Fin r) (Fin r) L) i₀ j =
      if i₀ = j then (endoCharOfGMA hI hIL hρ g₀ : L) else 0)
    (hgen : ∀ φ : B →ₗ[R] M, φ ((ρ g₀).upperCol i₀) = 0 → φ = 0) :
    Function.Injective (extClassMap (M := M) hI hIL hρ) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  rw [extClassMap, LinearMap.comp_apply, (cohomologyClassMk_eq_zero_iff _).2] at hφ
  rcases hφ with ⟨v₀, hv₀⟩
  have hgi := congrFun (congrArg PicardTwistedHom.toVec (hv₀ g₀)) i₀
  change (↑(endoCharOfGMA hI hIL hρ g₀)⁻¹ : L) • φ ((ρ g₀).upperCol i₀) =
    (↑(endoCharOfGMA hI hIL hρ g₀)⁻¹ : L) •
      (∑ j : Fin r, (cuspRepOfGMA hI hIL hρ g₀ : Matrix (Fin r) (Fin r) L) i₀ j • v₀.toVec j) -
    v₀.toVec i₀ at hgi
  have hsum : ∑ j : Fin r,
      (cuspRepOfGMA hI hIL hρ g₀ : Matrix (Fin r) (Fin r) L) i₀ j • v₀.toVec j =
        (endoCharOfGMA hI hIL hρ g₀ : L) • v₀.toVec i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp [hrow i₀]
    · intro j _ hji
      simp [hrow j, Ne.symm hji]
    · exact fun hi ↦ absurd (Finset.mem_univ i₀) hi
  rw [hsum, smul_smul, Units.inv_mul, one_smul, sub_self] at hgi
  have hmul := congrArg ((endoCharOfGMA hI hIL hρ g₀ : L) • ·) hgi
  rw [smul_zero, smul_smul, Units.mul_inv, one_smul] at hmul
  exact hgen φ hmul
end PicardGMAExtension

private theorem exists_dual_ne_zero_of_field {k Q : Type*} [Field k] [AddCommGroup Q]
    [Module k Q] {q₀ : Q} (hq₀ : q₀ ≠ 0) : ∃ ψ : Module.Dual k Q, ψ q₀ ≠ 0 :=
  Module.Projective.exists_dual_ne_zero k hq₀

/-- **Nakayama Residue-Dual Nonvanishing Theorem** over any local ring $(R, \mathfrak{m}_R)$. -/
theorem exists_nonzero_extClass_of_nakayama {G R B C : Type*} [Group G] [CommRing R]
    [IsLocalRing R] [AddCommGroup B] [Module R B] [Module.Finite R B] [Nontrivial B]
    [AddCommGroup C] [Module R C] {r : ℕ} {μ : B →ₗ[R] C →ₗ[R] R}
    (hI : reducibilityIdeal μ ≤ IsLocalRing.maximalIdeal R)
    {ρ : G → PicardGMA r μ} (hρ : IsGMARepresentation μ ρ)
    (hinj : Function.Injective
      (extClassMap (L := IsLocalRing.ResidueField R) (M := IsLocalRing.ResidueField R)
        hI (fun _ hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr hx) hρ)) :
    ∃ φ : B →ₗ[R] IsLocalRing.ResidueField R, φ ≠ 0 ∧
      extClassMap (L := IsLocalRing.ResidueField R) (M := IsLocalRing.ResidueField R)
        hI (fun _ hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr hx) hρ φ ≠ 0 := by
  let mR : Ideal R := IsLocalRing.maximalIdeal R
  let N : Submodule R B := mR • (⊤ : Submodule R B)
  have hN_ne_top : N ≠ ⊤ := fun htop ↦ top_ne_bot <|
    Submodule.eq_bot_of_le_smul_of_le_jacobson mR ⊤ Module.Finite.fg_top htop.symm.le
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).symm.le
  rcases not_forall.mp (fun hall ↦ hN_ne_top (eq_top_iff.mpr fun b _ ↦ hall b)) with ⟨b₀, hb₀⟩
  let k := IsLocalRing.ResidueField R
  let Q := B ⧸ N
  have hsmul_zero : ∀ x ∈ mR, ∀ q : Q, x • q = 0 := fun x hx q ↦
    Quotient.inductionOn' q fun b ↦
      (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.smul_mem_smul hx trivial)
  let modQ : Module k Q :=
    { smul := fun c q ↦ Quotient.liftOn' c (fun r ↦ r • q) fun r₁ r₂ hr ↦ by
        have h0 : (r₁ - r₂) • q = 0 :=
          hsmul_zero (r₁ - r₂) (Ideal.Quotient.eq.mp (Quotient.sound hr)) q
        rw [sub_smul] at h0
        exact sub_eq_zero.mp h0,
      one_smul := fun x ↦ one_smul R x,
      mul_smul := fun c₁ c₂ x ↦
        Quotient.inductionOn' c₁ fun r₁ ↦ Quotient.inductionOn' c₂ fun r₂ ↦ mul_smul r₁ r₂ x,
      smul_zero := fun c ↦ Quotient.inductionOn' c fun r ↦ smul_zero r,
      smul_add := fun c x y ↦ Quotient.inductionOn' c fun r ↦ smul_add r x y,
      add_smul := fun c₁ c₂ x ↦
        Quotient.inductionOn' c₁ fun r₁ ↦ Quotient.inductionOn' c₂ fun r₂ ↦ add_smul r₁ r₂ x,
      zero_smul := fun x ↦ zero_smul R x }
  have hq₀ : (Submodule.Quotient.mk b₀ : Q) ≠ 0 :=
    fun h0 ↦ hb₀ ((Submodule.Quotient.mk_eq_zero N).mp h0)
  rcases @exists_dual_ne_zero_of_field k Q _ _ modQ (Submodule.Quotient.mk b₀) hq₀ with ⟨ψ, hψ⟩
  let φ : B →ₗ[R] k :=
    { toFun := fun b ↦ ψ (Submodule.Quotient.mk b),
      map_add' := fun b₁ b₂ ↦ by rw [Submodule.Quotient.mk_add, ψ.map_add],
      map_smul' := fun r b ↦ by
        rw [RingHom.id_apply, Submodule.Quotient.mk_smul]
        exact ψ.map_smul (IsLocalRing.residue R r) (Submodule.Quotient.mk b) }
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hψ (by simpa [φ] using congrArg (fun f : B →ₗ[R] k ↦ f b₀) h0)
  exact ⟨φ, hφ_ne, fun hc0 ↦ hφ_ne (hinj (hc0.trans (map_zero _).symm))⟩

/-- Explicit $5$-adic congruence pairing $\mu_5(b, c) = 5bc$ on $B = C = \mathbb{Z}$. -/
def fiveCongruencePairing : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ where
  toFun b :=
    { toFun := fun c ↦ 5 * b * c, map_add' := fun _ _ ↦ by ring,
      map_smul' := fun r c ↦ show 5 * b * (r * c) = r * (5 * b * c) by ring }
  map_add' b₁ b₂ := LinearMap.ext fun c ↦
    show 5 * (b₁ + b₂) * c = 5 * b₁ * c + 5 * b₂ * c by ring
  map_smul' r b := LinearMap.ext fun c ↦ show 5 * (r * b) * c = r * (5 * b * c) by ring
/-- Closed ground producer 1 for `PicardGMA`: positive level-$5$ congruence generator. -/
def congruenceGenPos : PicardGMA 2 fiveCongruencePairing :=
  ⟨Matrix.of ![![6, 1], ![10, 1]], ![1, 2], ![1, 0], 1⟩
/-- Closed ground producer 2 for `PicardGMA`: explicit inverse level-$5$ congruence generator. -/
def congruenceGenNeg : PicardGMA 2 fiveCongruencePairing :=
  ⟨Matrix.of ![![1, -1], ![0, 1]], ![1, -2], ![-1, 1], -4⟩
private theorem isGMAPairing_fiveCongruencePairing : IsGMAPairing fiveCongruencePairing := by
  refine ⟨fun b₁ b₂ c ↦ ?_, fun b c₁ c₂ ↦ ?_⟩
  · exact show (5 * b₁ * c) * b₂ = (5 * b₂ * c) * b₁ by ring
  · exact show (5 * b * c₁) * c₂ = (5 * b * c₂) * c₁ by ring
private theorem congruenceGen_mul_inverses :
    picardMul congruenceGenPos congruenceGenNeg = picardOne 2 fiveCongruencePairing ∧
      picardMul congruenceGenNeg congruenceGenPos = picardOne 2 fiveCongruencePairing :=
  ⟨PicardGMA.ext (mat2_ext rfl rfl rfl rfl) (vec2_ext rfl rfl) (vec2_ext rfl rfl) rfl,
   PicardGMA.ext (mat2_ext rfl rfl rfl rfl) (vec2_ext rfl rfl) (vec2_ext rfl rfl) rfl⟩
/-- Computable $\mathbb{Z}$-power representation generated by level-$5$ generators. -/
def congruencePicardRep (g : Multiplicative ℤ) : PicardGMA 2 fiveCongruencePairing :=
  match Multiplicative.toAdd g with
  | Int.ofNat n => picardNatPow congruenceGenPos n
  | Int.negSucc n => picardNatPow congruenceGenNeg (n + 1)
private theorem congruencePicardRep_succ (z : ℤ) :
    congruencePicardRep (Multiplicative.ofAdd (z + 1)) =
      picardMul (congruencePicardRep (Multiplicative.ofAdd z)) congruenceGenPos := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 from rfl]
      change picardOne 2 fiveCongruencePairing =
        picardMul (picardMul (picardOne 2 fiveCongruencePairing) congruenceGenNeg) congruenceGenPos
      rw [(picardMul_one_and_one_picardMul congruenceGenNeg).2, congruenceGen_mul_inverses.2]
    | succ m =>
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
      change picardNatPow congruenceGenNeg (m + 1) =
        picardMul (picardMul (picardNatPow congruenceGenNeg (m + 1)) congruenceGenNeg)
          congruenceGenPos
      rw [picardMul_assoc_of_isGMAPairing isGMAPairing_fiveCongruencePairing,
        congruenceGen_mul_inverses.2, (picardMul_one_and_one_picardMul _).1]
private theorem congruencePicardRep_pred (z : ℤ) :
    congruencePicardRep (Multiplicative.ofAdd (z - 1)) =
      picardMul (congruencePicardRep (Multiplicative.ofAdd z)) congruenceGenNeg := by
  have h1 := congruencePicardRep_succ (z - 1)
  rw [sub_add_cancel] at h1
  have h2 := congrArg (fun W ↦ picardMul W congruenceGenNeg) h1
  rw [picardMul_assoc_of_isGMAPairing isGMAPairing_fiveCongruencePairing,
    congruenceGen_mul_inverses.1, (picardMul_one_and_one_picardMul _).1] at h2
  exact h2.symm
/-- `congruencePicardRep` satisfies `IsGMARepresentation` over `fiveCongruencePairing`. -/
theorem isGMARep_congruencePicardRep :
    IsGMARepresentation fiveCongruencePairing congruencePicardRep := by
  refine ⟨rfl, fun g h ↦ ?_⟩
  rw [← ofAdd_toAdd h]
  induction Multiplicative.toAdd h using Int.induction_on with
  | zero =>
    change congruencePicardRep (g * 1) = picardMul (congruencePicardRep g) (congruencePicardRep 1)
    rw [mul_one]
    exact ((picardMul_one_and_one_picardMul (congruencePicardRep g)).1).symm
  | succ n ih =>
    change congruencePicardRep (Multiplicative.ofAdd (Multiplicative.toAdd g + (n : ℤ))) =
      picardMul (congruencePicardRep g) (congruencePicardRep (Multiplicative.ofAdd (n : ℤ))) at ih
    change congruencePicardRep (Multiplicative.ofAdd (Multiplicative.toAdd g + ((n : ℤ) + 1))) =
      picardMul (congruencePicardRep g) (congruencePicardRep (Multiplicative.ofAdd ((n : ℤ) + 1)))
    rw [← add_assoc, congruencePicardRep_succ, congruencePicardRep_succ, ih,
      picardMul_assoc_of_isGMAPairing isGMAPairing_fiveCongruencePairing]
  | pred n ih =>
    let zn : ℤ := -(n : ℤ)
    change congruencePicardRep (Multiplicative.ofAdd (Multiplicative.toAdd g + zn)) =
      picardMul (congruencePicardRep g) (congruencePicardRep (Multiplicative.ofAdd zn)) at ih
    change congruencePicardRep (Multiplicative.ofAdd (Multiplicative.toAdd g + (zn - 1))) =
      picardMul (congruencePicardRep g) (congruencePicardRep (Multiplicative.ofAdd (zn - 1)))
    rw [show Multiplicative.toAdd g + (zn - 1) = (Multiplicative.toAdd g + zn) - 1 by ring,
      congruencePicardRep_pred, congruencePicardRep_pred, ih,
      picardMul_assoc_of_isGMAPairing isGMAPairing_fiveCongruencePairing]
/-- Containment `reducibilityIdeal fiveCongruencePairing ≤ Ideal.span {5}`. -/
theorem modFive_ideal_le : reducibilityIdeal fiveCongruencePairing ≤ Ideal.span {(5 : ℤ)} := by
  rw [reducibilityIdeal, Ideal.span_le]
  rintro x ⟨b, c, rfl⟩
  exact Ideal.mem_span_singleton.mpr ⟨b * c, show 5 * b * c = 5 * (b * c) by ring⟩
/-- Annihilation of `Ideal.span {5}` in `ZMod 5`. -/
theorem modFive_annihilates (x : ℤ) (hx : x ∈ Ideal.span {(5 : ℤ)}) :
    algebraMap ℤ (ZMod 5) x = 0 := by
  rcases Ideal.mem_span_singleton.mp hx with ⟨k, rfl⟩
  change ((5 * k : ℤ) : ZMod 5) = 0
  push_cast
  rw [show (5 : ZMod 5) = 0 from rfl, zero_mul]
/-- Closed ground verification of reducibility ideal, trace sum, pairing, and injectivity. -/
theorem congruencePicardRep_modFive_injective :
    reducibilityIdeal fiveCongruencePairing = Ideal.span {(5 : ℤ)} ∧
      picardTrace congruenceGenPos + picardTrace congruenceGenNeg = 6 ∧
      IsGMAPairing fiveCongruencePairing ∧
      Function.Injective (extClassMap (L := ZMod 5) (M := ZMod 5)
        modFive_ideal_le modFive_annihilates isGMARep_congruencePicardRep) := by
  have hred : reducibilityIdeal fiveCongruencePairing = Ideal.span {(5 : ℤ)} :=
    le_antisymm modFive_ideal_le <| by
      rw [Ideal.span_singleton_le_iff_mem]
      simpa [fiveCongruencePairing] using
        (mem_reducibilityIdeal_and_eq_bot_iff fiveCongruencePairing).1 1 1
  have htr : picardTrace congruenceGenPos + picardTrace congruenceGenNeg = 6 := by
    simp [picardTrace, congruenceGenPos, congruenceGenNeg, Matrix.trace, Fin.sum_univ_two]
  refine ⟨hred, htr, isGMAPairing_fiveCongruencePairing,
    extClassMap_injective_of_row_stabilizer modFive_ideal_le modFive_annihilates
      isGMARep_congruencePicardRep (Multiplicative.ofAdd 1) 1 ?_ ?_⟩
  · intro j
    fin_cases j
    · exact rfl
    · rfl
  · intro φ hφ2
    have h2 : φ 2 = 0 := by
      simpa [congruencePicardRep, picardNatPow, congruenceGenPos, picardOne, picardMul] using hφ2
    have h21 : (2 : ZMod 5) * φ 1 = 0 := by
      have hsm := φ.map_smul (2 : ℤ) (1 : ℤ)
      rw [smul_eq_mul, mul_one, zsmul_eq_mul] at hsm
      simpa [hsm] using h2
    have hinv := congrArg ((3 : ZMod 5) * ·) h21
    rw [mul_zero, ← mul_assoc, show (3 : ZMod 5) * 2 = 1 from rfl, one_mul] at hinv
    refine LinearMap.ext fun z ↦ ?_
    rw [show φ z = z • φ 1 by simpa using φ.map_smul z (1 : ℤ), hinv, smul_zero]
    rfl

/-! ### 4. Fontaine-Bloch-Kato crystalline $\mathrm{Ext}^1_f$ and distinct-weight triangulations -/

/-- Filtered $\varphi$-module datum on $D_{\mathrm{cris}}(\mathrm{Hom}(\chi_w, \rho_{f, w}))$. -/
structure PicardPhiFiltration (K D : Type*) [Field K] [AddCommGroup D] [Module K D] where
  /-- Normalized crystalline Frobenius endomorphism $\psi : D \to D$. -/
  frobenius : D →ₗ[K] D
  /-- Step-zero Hodge filtration subspace $\mathrm{Fil}^0 D \le D$. -/
  filZero : Submodule K D
  /-- Trianguline Frobenius line $L_1 \le D$. -/
  triangLine : Submodule K D

section CrystallineExt
variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D]

/-- Extensionality for `PicardPhiFiltration`. -/
@[scoped ext] theorem PicardPhiFiltration.ext {P₁ P₂ : PicardPhiFiltration K D}
    (hf : P₁.frobenius = P₂.frobenius) (hz : P₁.filZero = P₂.filZero)
    (ht : P₁.triangLine = P₂.triangLine) : P₁ = P₂ := by
  cases P₁ with | mk _ _ _ => cases P₂ with | mk _ _ _ => congr
/-- Fontaine-Bloch-Kato two-term crystalline differential $\delta_P$. -/
def crystallineDeltaMap (P : PicardPhiFiltration K D) : D →ₗ[K] (D ⧸ P.filZero) × D :=
  P.filZero.mkQ.prod (P.frobenius - LinearMap.id)
/-- Crystalline degree-zero invariant subspace $H^0_f(P) = \ker(\delta) \le D$. -/
def crystallineH0Submodule (P : PicardPhiFiltration K D) : Submodule K D :=
  LinearMap.ker (crystallineDeltaMap P)
/-- Bloch-Kato crystalline extension quotient of $(D / \mathrm{Fil}^0 D) \times D$ by $\delta$. -/
def CrystallineExt1 (P : PicardPhiFiltration K D) : Type _ :=
  ((D ⧸ P.filZero) × D) ⧸ LinearMap.range (crystallineDeltaMap P)
/-- Quotient `AddCommGroup` structure on `CrystallineExt1`. -/
scoped instance instAddCommGroupCrystallineExt1 (P : PicardPhiFiltration K D) :
    AddCommGroup (CrystallineExt1 P) :=
  Submodule.Quotient.addCommGroup (LinearMap.range (crystallineDeltaMap P))
/-- Quotient `Module K` structure on `CrystallineExt1`. -/
scoped instance instModuleCrystallineExt1 (P : PicardPhiFiltration K D) :
    Module K (CrystallineExt1 P) :=
  Submodule.Quotient.module (LinearMap.range (crystallineDeltaMap P))
/-- Finite-dimensionality of `CrystallineExt1 P` when $D$ is finite-dimensional over $K$. -/
scoped instance instFiniteDimensionalCrystallineExt1 [FiniteDimensional K D]
    (P : PicardPhiFiltration K D) : FiniteDimensional K (CrystallineExt1 P) :=
  inferInstanceAs
    (FiniteDimensional K (((D ⧸ P.filZero) × D) ⧸ LinearMap.range (crystallineDeltaMap P)))
/-- Purity / eigenvalue-disjointness condition $\ker(\psi - \mathrm{id}_D) = \bot$. -/
def IsPurityDisjoint (P : PicardPhiFiltration K D) : Prop :=
  LinearMap.ker (P.frobenius - LinearMap.id) = ⊥
/-- Balanced Picard Hodge condition $\dim_K D = 2$ and $\dim_K \mathrm{Fil}^0 D = 1$. -/
def IsBalancedFiltration (P : PicardPhiFiltration K D) : Prop :=
  FiniteDimensional K D ∧ Module.finrank K D = 2 ∧ Module.finrank K P.filZero = 1
/-- Non-critical $\varphi$-stable triangulation condition (Bellaïche-Chenevier Definition 2.4.3). -/
def IsNonCriticalTriang (P : PicardPhiFiltration K D) : Prop :=
  (∀ x ∈ P.triangLine, P.frobenius x ∈ P.triangLine) ∧
    P.triangLine ≠ ⊥ ∧ P.triangLine ⊓ P.filZero = ⊥
/-- Trianguline-to-crystalline comparison map $L_1 \to \mathrm{Ext}^1_{\mathrm{cris}}(P)$. -/
def triangToCrisMap (P : PicardPhiFiltration K D) : P.triangLine →ₗ[K] CrystallineExt1 P :=
  (Submodule.mkQ (LinearMap.range (crystallineDeltaMap P))).comp
    ((LinearMap.inr K (D ⧸ P.filZero) D).comp P.triangLine.subtype)

/-- Identification of $H^0_f(P)$ with $\mathrm{Fil}^0 D \cap \ker(\psi - \mathrm{id}_D)$. -/
@[scoped simp] theorem crystallineH0Submodule_eq_inf (P : PicardPhiFiltration K D) :
    crystallineH0Submodule P = P.filZero ⊓ LinearMap.ker (P.frobenius - LinearMap.id) := by
  ext x
  simp [crystallineH0Submodule, crystallineDeltaMap]
/-- **Bloch-Kato Crystalline Euler-Poincaré Formula** for `CrystallineExt1`. -/
theorem finrank_crystallineExt1_euler_poincare [FiniteDimensional K D]
    (P : PicardPhiFiltration K D) :
    Module.finrank K (LinearMap.range (crystallineDeltaMap P)) +
        Module.finrank K (crystallineH0Submodule P) = Module.finrank K D ∧
      Module.finrank K (CrystallineExt1 P) + Module.finrank K P.filZero =
        Module.finrank K D + Module.finrank K (crystallineH0Submodule P) := by
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range (crystallineDeltaMap P))
  have hprod : Module.finrank K ((D ⧸ P.filZero) × D) =
      Module.finrank K (D ⧸ P.filZero) + Module.finrank K D := Module.finrank_prod
  have hfil := Submodule.finrank_quotient_add_finrank P.filZero
  have hrn : Module.finrank K (LinearMap.range (crystallineDeltaMap P)) +
      Module.finrank K (crystallineH0Submodule P) = Module.finrank K D :=
    LinearMap.finrank_range_add_finrank_ker (crystallineDeltaMap P)
  change Module.finrank K (CrystallineExt1 P) +
      Module.finrank K (LinearMap.range (crystallineDeltaMap P)) =
    Module.finrank K ((D ⧸ P.filZero) × D) at hquot
  exact ⟨hrn, by omega⟩
/-- **Balanced Picard Rank-One Crystalline $\mathrm{Ext}^1_f$ Theorem**. -/
theorem finrank_crystallineExt1_balanced_and_dominant [FiniteDimensional K D]
    (P : PicardPhiFiltration K D) (hp : IsPurityDisjoint P) :
    (IsBalancedFiltration P → Module.finrank K (CrystallineExt1 P) = 1) ∧
      (P.filZero = ⊥ → Module.finrank K (CrystallineExt1 P) = Module.finrank K D) := by
  have hh0 : crystallineH0Submodule P = ⊥ := by rw [crystallineH0Submodule_eq_inf, hp, inf_bot_eq]
  have hep := (finrank_crystallineExt1_euler_poincare P).2
  rw [hh0, finrank_bot, add_zero] at hep
  refine ⟨fun ⟨_, hd, hf⟩ ↦ by omega, fun hbot ↦ ?_⟩
  rw [hbot, finrank_bot, add_zero] at hep
  exact hep
/-- **Bellaïche-Chenevier Non-Critical Triangulation Isomorphism Theorem**. -/
theorem triangToCrisMap_injective_and_bijective [FiniteDimensional K D]
    (P : PicardPhiFiltration K D) (hp : IsPurityDisjoint P) (hnc : IsNonCriticalTriang P) :
    Function.Injective (triangToCrisMap P) ∧
      (IsBalancedFiltration P → Function.Bijective (triangToCrisMap P)) := by
  rcases hnc with ⟨hstab, hne, hdisj⟩
  let φL : P.triangLine →ₗ[K] P.triangLine :=
    { toFun := fun u ↦ ⟨P.frobenius u.1 - u.1, P.triangLine.sub_mem (hstab u.1 u.2) u.2⟩,
      map_add' := fun u₁ u₂ ↦ Subtype.ext <| by
        change P.frobenius (u₁.1 + u₂.1) - (u₁.1 + u₂.1) =
          (P.frobenius u₁.1 - u₁.1) + (P.frobenius u₂.1 - u₂.1)
        rw [map_add]
        abel,
      map_smul' := fun c u ↦ Subtype.ext <| by
        change P.frobenius (c • u.1) - c • u.1 = c • (P.frobenius u.1 - u.1)
        rw [map_smul, smul_sub] }
  have hφL_inj : Function.Injective φL := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hmem : u.1 ∈ LinearMap.ker (P.frobenius - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
      exact congrArg Subtype.val hu
    rw [hp, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hφL_surj : Function.Surjective φL := LinearMap.surjective_of_injective hφL_inj
  have hinj : Function.Injective (triangToCrisMap P) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    rcases hφL_surj u with ⟨x, hx⟩
    have hx_val : P.frobenius x.1 - x.1 = u.1 := congrArg Subtype.val hx
    change Submodule.Quotient.mk (p := LinearMap.range (crystallineDeltaMap P)) (0, u.1) = 0 at hu
    rw [Submodule.Quotient.mk_eq_zero] at hu
    rcases hu with ⟨y, hy⟩
    have hy2 : P.frobenius y - y = u.1 := congrArg Prod.snd hy
    have hdiff : y - x.1 ∈ LinearMap.ker (P.frobenius - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
        sub_sub_sub_comm, hy2, hx_val, sub_self]
    rw [hp, Submodule.mem_bot, sub_eq_zero] at hdiff
    have hx_fil : x.1 ∈ P.filZero :=
      hdiff ▸ (Submodule.Quotient.mk_eq_zero P.filZero).mp (congrArg Prod.fst hy)
    have hx_bot : x.1 ∈ P.triangLine ⊓ P.filZero := ⟨x.2, hx_fil⟩
    rw [hdisj, Submodule.mem_bot] at hx_bot
    rw [← hx, show x = 0 from Subtype.ext hx_bot, map_zero]
  refine ⟨hinj, fun hb ↦ ⟨hinj, ?_⟩⟩
  have hdim_ext := (finrank_crystallineExt1_balanced_and_dominant P hp).1 hb
  have hle1 : Module.finrank K P.triangLine ≤ 1 :=
    hdim_ext ▸ LinearMap.finrank_le_finrank_of_injective hinj
  have hge1 : 1 ≤ Module.finrank K P.triangLine := Submodule.one_le_finrank_iff.mpr hne
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp hinj
end CrystallineExt

/-- Closed ground producer 1 for `PicardPhiFiltration`: non-critical upper-triangular module. -/
def picardCrisNonCriticalQ : PicardPhiFiltration ℚ (Fin 2 → ℚ) where
  frobenius := Matrix.mulVecLin (Matrix.of ![![3, 1], ![0, 5]])
  filZero := Submodule.span ℚ {(![1, 2] : Fin 2 → ℚ)}
  triangLine := Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)}
/-- Closed ground producer 2 for `PicardPhiFiltration`: non-critical diagonal module. -/
def picardCrisDiagonalQ : PicardPhiFiltration ℚ (Fin 2 → ℚ) where
  frobenius := Matrix.mulVecLin (Matrix.of ![![2, 0], ![0, 7]])
  filZero := Submodule.span ℚ {(![0, 1] : Fin 2 → ℚ)}
  triangLine := Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)}

private theorem isPure_and_nonCrit_upper (a b d f0 f1 : ℚ) (ha : a ≠ 1) (hd : d ≠ 1)
    (hf1 : f1 ≠ 0) :
    let P : PicardPhiFiltration ℚ (Fin 2 → ℚ) :=
      { frobenius := Matrix.mulVecLin (Matrix.of ![![a, b], ![0, d]]),
        filZero := Submodule.span ℚ {(![f0, f1] : Fin 2 → ℚ)},
        triangLine := Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)} }
    IsPurityDisjoint P ∧ IsNonCriticalTriang P ∧ IsBalancedFiltration P := by
  intro P
  have hp : IsPurityDisjoint P := eq_bot_iff.mpr fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    have h1 : x 1 = 0 := (mul_eq_zero.mp (show (d - 1) * x 1 = 0 by
      have e1 : d * x 1 = x 1 := by
        simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 1
      linarith)).resolve_left (sub_ne_zero.mpr hd)
    have h0 : x 0 = 0 := (mul_eq_zero.mp (show (a - 1) * x 0 = 0 by
      have e0 : a * x 0 + b * x 1 = x 0 := by
        simpa [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0
      rw [h1, mul_zero, add_zero] at e0
      linarith)).resolve_left (sub_ne_zero.mpr ha)
    exact (Submodule.mem_bot ℚ).mpr (vec2_ext h0 h1)
  have hnc : IsNonCriticalTriang P := by
    refine ⟨fun x hx ↦ ?_, fun hbot ↦ ?_, eq_bot_iff.mpr fun x ⟨hL, hF⟩ ↦ ?_⟩
    · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨a * c, vec2_ext ?_ (by simp [P])⟩
      simp [P]
      ring
    · have hm : (![1, 0] : Fin 2 → ℚ) ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) :=
        hbot ▸ Submodule.mem_span_singleton_self _
      norm_num at hm
    · rcases Submodule.mem_span_singleton.mp hL with ⟨u, hu⟩
      rcases Submodule.mem_span_singleton.mp hF with ⟨v, hv⟩
      have hv1 : v * f1 = 0 := by simpa using (congrFun (hu.trans hv.symm) 1).symm
      rw [← hv, (mul_eq_zero.mp hv1).resolve_right hf1, zero_smul]
      exact Submodule.zero_mem ⊥
  exact ⟨hp, hnc, ⟨inferInstance, by simp,
    finrank_span_singleton (v := (![f0, f1] : Fin 2 → ℚ)) fun h0 ↦ hf1 (congrFun h0 1)⟩⟩

/-- Closed ground verification of purity, non-criticality, and bijectivity of `triangToCrisMap`. -/
theorem picardCrisGround_bijective :
    IsPurityDisjoint picardCrisNonCriticalQ ∧
      IsNonCriticalTriang picardCrisNonCriticalQ ∧
      Function.Bijective (triangToCrisMap picardCrisNonCriticalQ) ∧
      Function.Bijective (triangToCrisMap picardCrisDiagonalQ) := by
  rcases isPure_and_nonCrit_upper 3 1 5 1 2 (by norm_num) (by norm_num) (by norm_num) with
    ⟨hp1, hnc1, hb1⟩
  rcases isPure_and_nonCrit_upper 2 0 7 0 1 (by norm_num) (by norm_num) (by norm_num) with
    ⟨hp2, hnc2, hb2⟩
  exact ⟨hp1, hnc1, (triangToCrisMap_injective_and_bijective _ hp1 hnc1).2 hb1,
    (triangToCrisMap_injective_and_bijective _ hp2 hnc2).2 hb2⟩

/-! ### 5. Caraiani inertia trivialization, global Bloch-Kato Selmer bounds, and sharpness -/

/-- Global-to-local Bloch-Kato Selmer frame `(locMap, localFinite, extMap)`. -/
structure PicardSelmerFrame (L Bdual Hglob : Type*) {V : Type*} (Hloc : V → Type*)
    [CommRing L] [AddCommGroup Bdual] [Module L Bdual] [AddCommGroup Hglob] [Module L Hglob]
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module L (Hloc v)] where
  /-- Localization maps $\mathrm{res}_v : H_{\mathrm{glob}} \to H_{\mathrm{loc}}(v)$. -/
  locMap : ∀ v : V, Hglob →ₗ[L] Hloc v
  /-- Local Bloch-Kato finite subspaces $H^1_f(G_v, V) \le H_{\mathrm{loc}}(v)$. -/
  localFinite : ∀ v : V, Submodule L (Hloc v)
  /-- Global GMA extension homomorphism $B_{\mathrm{dual}} \to H_{\mathrm{glob}}$. -/
  extMap : Bdual →ₗ[L] Hglob

section GlobalSelmer
variable {L Bdual Hglob : Type*} {V : Type*} {Hloc : V → Type*}
  [CommRing L] [AddCommGroup Bdual] [Module L Bdual] [AddCommGroup Hglob] [Module L Hglob]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module L (Hloc v)]

/-- Extensionality for `PicardSelmerFrame`. -/
@[scoped ext] theorem PicardSelmerFrame.ext {F₁ F₂ : PicardSelmerFrame L Bdual Hglob Hloc}
    (hl : F₁.locMap = F₂.locMap) (hf : F₁.localFinite = F₂.localFinite)
    (he : F₁.extMap = F₂.extMap) : F₁ = F₂ := by
  cases F₁ with | mk _ _ _ => cases F₂ with | mk _ _ _ => congr
/-- Global Bloch-Kato Selmer submodule $H^1_f = \bigcap_v \mathrm{res}_v^{-1}(H^1_f(v))$. -/
def blochKatoSelmer (F : PicardSelmerFrame L Bdual Hglob Hloc) : Submodule L Hglob :=
  ⨅ v : V, (F.localFinite v).comap (F.locMap v)
/-- Strict Tate-Shafarevich kernel $\amalg^1 = \bigcap_v \ker(\mathrm{res}_v) \le H^1_f$. -/
def strictShafarevich (F : PicardSelmerFrame L Bdual Hglob Hloc) : Submodule L Hglob :=
  ⨅ v : V, LinearMap.ker (F.locMap v)
/-- Product local obstruction map $H_{\mathrm{glob}} \to \prod_v H_{\mathrm{loc}}(v) / H^1_f(v)$. -/
def localObstructionMap (F : PicardSelmerFrame L Bdual Hglob Hloc) :
    Hglob →ₗ[L] ∀ v : V, Hloc v ⧸ F.localFinite v :=
  LinearMap.pi fun v ↦ (F.localFinite v).mkQ.comp (F.locMap v)
/-- Faithful local-global Selmer admissibility of `F`. -/
def IsFaithfulSelmerFrame (F : PicardSelmerFrame L Bdual Hglob Hloc) : Prop :=
  Function.Injective F.extMap ∧ ∀ (φ : Bdual) (v : V), F.locMap v (F.extMap φ) ∈ F.localFinite v
/-- Exact characterization of `blochKatoSelmer F` as $\ker(\mathrm{localObstructionMap}(F))$. -/
@[scoped simp]
theorem blochKatoSelmer_eq_ker_obstruction (F : PicardSelmerFrame L Bdual Hglob Hloc) :
    blochKatoSelmer F = LinearMap.ker (localObstructionMap F) := by
  ext x
  simp [blochKatoSelmer, localObstructionMap, funext_iff]
end GlobalSelmer
/-- **Caraiani Unramified Inertia Vanishing** outside $S$. -/
theorem caraiani_inertia_restriction_zero {G R L B C M : Type*} [Group G] [CommRing R]
    [CommRing L] [Algebra R L] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup M] [Module R M] [Module L M] [IsScalarTower R L M]
    {r : ℕ} {μ : B →ₗ[R] C →ₗ[R] R} {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) {ρ : G → PicardGMA r μ}
    (hρ : IsGMARepresentation μ ρ) (Iv : Subgroup G)
    (hunram : ∀ g : G, g ∈ Iv → ∀ i : Fin r, (ρ g).upperCol i = 0) (φ : B →ₗ[R] M) :
    restrictCohomologyH1 R Iv
      (PicardTwistedHom (cuspRepOfGMA hI hIL hρ) (endoCharOfGMA hI hIL hρ) M)
      (extClassMap hI hIL hρ φ) = 0 := by
  refine (restrictCohomologyH1_eq_zero_of_forall_mem (R := R) Iv
    ⟨extCochain hI hIL hρ φ, isInhomCocycle_extCochain hI hIL hρ φ⟩ fun g hg ↦ ?_).2
  apply PicardTwistedHom.ext
  funext i
  change (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) • φ ((ρ g).upperCol i) = 0
  rw [hunram g hg i, map_zero, smul_zero]
/-- **Two-Sided Bellaïche-Chenevier Bloch-Kato Selmer Dimension Sandwich**. -/
theorem finrank_blochKatoSelmer_sandwich {L Bdual Hglob : Type*} {V : Type*} [Fintype V]
    {Hloc : V → Type*} [Field L] [AddCommGroup Bdual] [Module L Bdual]
    [AddCommGroup Hglob] [Module L Hglob] [FiniteDimensional L Hglob]
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module L (Hloc v)] [∀ v, FiniteDimensional L (Hloc v)]
    (F : PicardSelmerFrame L Bdual Hglob Hloc) (hF : IsFaithfulSelmerFrame F) :
    Module.finrank L Bdual ≤ Module.finrank L (blochKatoSelmer F) ∧
      Module.finrank L (blochKatoSelmer F) ≤
        Module.finrank L (strictShafarevich F) + ∑ v : V, Module.finrank L (F.localFinite v) := by
  rcases hF with ⟨hinj, hloc⟩
  let toSel : Bdual →ₗ[L] blochKatoSelmer F :=
    F.extMap.codRestrict (blochKatoSelmer F) fun φ ↦ by
      change F.extMap φ ∈ ⨅ v : V, (F.localFinite v).comap (F.locMap v)
      rw [Submodule.mem_iInf]
      exact fun v ↦ hloc φ v
  have hlow : Module.finrank L Bdual ≤ Module.finrank L (blochKatoSelmer F) :=
    LinearMap.finrank_le_finrank_of_injective (f := toSel) fun x y hxy ↦
      hinj (congrArg Subtype.val hxy)
  let resSel : blochKatoSelmer F →ₗ[L] ∀ v : V, F.localFinite v :=
    LinearMap.pi fun v ↦
      { toFun := fun x ↦ ⟨F.locMap v x.1, by
          have hx : x.1 ∈ ⨅ w : V, (F.localFinite w).comap (F.locMap w) := x.2
          rw [Submodule.mem_iInf] at hx
          exact hx v⟩,
        map_add' := fun x y ↦ Subtype.ext (map_add (F.locMap v) x.1 y.1),
        map_smul' := fun c x ↦ Subtype.ext (map_smul (F.locMap v) c x.1) }
  have hrn := LinearMap.finrank_range_add_finrank_ker resSel
  have hrange_le : Module.finrank L (LinearMap.range resSel) ≤
      ∑ v : V, Module.finrank L (F.localFinite v) :=
    (Submodule.finrank_le _).trans (Module.finrank_pi_fintype L).le
  let kerToSha : LinearMap.ker resSel →ₗ[L] strictShafarevich F :=
    { toFun := fun x ↦ ⟨x.1.1, by
        change x.1.1 ∈ ⨅ v : V, LinearMap.ker (F.locMap v)
        rw [Submodule.mem_iInf]
        exact fun v ↦ congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp x.2) v)⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker_le : Module.finrank L (LinearMap.ker resSel) ≤
      Module.finrank L (strictShafarevich F) :=
    LinearMap.finrank_le_finrank_of_injective (f := kerToSha) fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : strictShafarevich F ↦ z.1) hxy))
  exact ⟨hlow, by omega⟩
/-- **Bellaïche-Chenevier Picard $U(3)$ Bloch-Kato Nonvanishing Theorem**. -/
theorem picard_selmer_nonvanishing_of_nakayama {G R B C : Type*} {V : Type*}
    {Hloc : V → Type*} [Group G] [CommRing R] [IsLocalRing R]
    [AddCommGroup B] [Module R B] [Module.Finite R B] [Nontrivial B]
    [AddCommGroup C] [Module R C] [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
    (μ : B →ₗ[R] C →ₗ[R] R) (hI : reducibilityIdeal μ ≤ IsLocalRing.maximalIdeal R)
    {ρ : G → PicardGMA 2 μ} (hρ : IsGMARepresentation μ ρ)
    (hinj : Function.Injective (extClassMap (L := IsLocalRing.ResidueField R)
      (M := IsLocalRing.ResidueField R) hI (fun _ hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr hx)
      hρ))
    (locMap : ∀ v : V, CohomologyH1 R G (PicardTwistedHom
      (cuspRepOfGMA (L := IsLocalRing.ResidueField R) hI
        (fun _ hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr hx) hρ)
      (endoCharOfGMA (L := IsLocalRing.ResidueField R) hI
        (fun _ hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr hx) hρ)
      (IsLocalRing.ResidueField R)) →ₗ[R] Hloc v)
    (localFinite : ∀ v : V, Submodule R (Hloc v))
    (hadm : ∀ (φ : B →ₗ[R] IsLocalRing.ResidueField R) (v : V),
      locMap v (extClassMap hI (fun _ hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr hx) hρ φ) ∈
        localFinite v) :
    ∃ c ∈ blochKatoSelmer
      ({ locMap := locMap, localFinite := localFinite,
         extMap := extClassMap hI (fun _ hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr hx) hρ } :
        PicardSelmerFrame R (B →ₗ[R] IsLocalRing.ResidueField R) _ Hloc), c ≠ 0 := by
  rcases exists_nonzero_extClass_of_nakayama hI hρ hinj with ⟨φ, _, hc_ne⟩
  refine ⟨extClassMap hI (fun _ hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr hx) hρ φ, ?_, hc_ne⟩
  change _ ∈ ⨅ v : V, (localFinite v).comap (locMap v)
  rw [Submodule.mem_iInf]
  exact fun v ↦ hadm φ v
/-- Closed ground producer 1 for `PicardSelmerFrame`: rank-$1$ Selmer frame over $\mathbb{Q}$. -/
def selmerFrameRankOneQ : PicardSelmerFrame ℚ ℚ (Fin 2 → ℚ) (fun _ : Fin 2 ↦ ℚ) where
  locMap v := LinearMap.proj v
  localFinite v := if v = 0 then ⊤ else ⊥
  extMap := LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 0
/-- Closed ground producer 2 for `PicardSelmerFrame`: rank-$2$ Selmer frame over $\mathbb{Q}$. -/
def selmerFrameRankTwoQ : PicardSelmerFrame ℚ (Fin 2 → ℚ) (Fin 3 → ℚ) (fun _ : Fin 3 ↦ ℚ) where
  locMap v := LinearMap.proj v
  localFinite v := if v = 2 then ⊥ else ⊤
  extMap := LinearMap.single ℚ (fun _ : Fin 3 ↦ ℚ) 0 ∘ₗ LinearMap.proj 0 +
    LinearMap.single ℚ (fun _ : Fin 3 ↦ ℚ) 1 ∘ₗ LinearMap.proj 1
/-- Exact closed ground dimensions for `selmerFrameRankOneQ` and `selmerFrameRankTwoQ`. -/
theorem selmerFrameGround_exact_ranks :
    Module.finrank ℚ (blochKatoSelmer selmerFrameRankOneQ) = 1 ∧
      Module.finrank ℚ (blochKatoSelmer selmerFrameRankTwoQ) = 2 ∧
      IsFaithfulSelmerFrame selmerFrameRankOneQ ∧
      IsFaithfulSelmerFrame selmerFrameRankTwoQ := by
  have hf1 : IsFaithfulSelmerFrame selmerFrameRankOneQ :=
    ⟨fun a b hab ↦ by simpa [selmerFrameRankOneQ] using congrFun hab 0, fun c ↦ fun
      | ⟨0, _⟩ => by simp [selmerFrameRankOneQ] | ⟨1, _⟩ => by simp [selmerFrameRankOneQ]⟩
  have hs1 := finrank_blochKatoSelmer_sandwich selmerFrameRankOneQ hf1
  have hsha1 : strictShafarevich selmerFrameRankOneQ = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    change x ∈ ⨅ v : Fin 2, LinearMap.ker (selmerFrameRankOneQ.locMap v) at hx
    rw [Submodule.mem_iInf] at hx
    exact (Submodule.mem_bot ℚ).mpr (vec2_ext (hx 0) (hx 1))
  have hdim1 : Module.finrank ℚ (blochKatoSelmer selmerFrameRankOneQ) = 1 := by
    have hq : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
    have hsh : Module.finrank ℚ (strictShafarevich selmerFrameRankOneQ) = 0 := by
      rw [hsha1, finrank_bot]
    have hsum : ∑ v : Fin 2, Module.finrank ℚ (selmerFrameRankOneQ.localFinite v) = 1 := by
      rw [Fin.sum_univ_two]
      change Module.finrank ℚ (⊤ : Submodule ℚ ℚ) + Module.finrank ℚ (⊥ : Submodule ℚ ℚ) = 1
      rw [finrank_top, Module.finrank_self, finrank_bot]
    omega
  have hf2 : IsFaithfulSelmerFrame selmerFrameRankTwoQ :=
    ⟨fun u w huw ↦ vec2_ext (by simpa [selmerFrameRankTwoQ] using congrFun huw 0)
      (by simpa [selmerFrameRankTwoQ] using congrFun huw 1), fun u ↦ fun
      | ⟨0, _⟩ => by simp [selmerFrameRankTwoQ] | ⟨1, _⟩ => by simp [selmerFrameRankTwoQ]
      | ⟨2, _⟩ => by simp [selmerFrameRankTwoQ]⟩
  have hs2 := finrank_blochKatoSelmer_sandwich selmerFrameRankTwoQ hf2
  have hsha2 : strictShafarevich selmerFrameRankTwoQ = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    change x ∈ ⨅ v : Fin 3, LinearMap.ker (selmerFrameRankTwoQ.locMap v) at hx
    rw [Submodule.mem_iInf] at hx
    exact (Submodule.mem_bot ℚ).mpr (vec3_ext (hx 0) (hx 1) (hx 2))
  have hdim2 : Module.finrank ℚ (blochKatoSelmer selmerFrameRankTwoQ) = 2 := by
    have hq2 : Module.finrank ℚ (Fin 2 → ℚ) = 2 := by simp
    have hsh : Module.finrank ℚ (strictShafarevich selmerFrameRankTwoQ) = 0 := by
      rw [hsha2, finrank_bot]
    have hsum : ∑ v : Fin 3, Module.finrank ℚ (selmerFrameRankTwoQ.localFinite v) = 2 := by
      rw [Fin.sum_univ_three]
      change Module.finrank ℚ (⊤ : Submodule ℚ ℚ) + Module.finrank ℚ (⊤ : Submodule ℚ ℚ) +
        Module.finrank ℚ (⊥ : Submodule ℚ ℚ) = 2
      rw [finrank_top, Module.finrank_self, finrank_bot]
    omega
  exact ⟨hdim1, hdim2, hf1, hf2⟩
/-- **Sharpness 1 (Split GMA Coboundary Collapse)**: split conjugation forces `extClassMap = 0`. -/
theorem sharpness_split_gma_coboundary_zero {G R L B C M : Type*} [Group G] [CommRing R]
    [CommRing L] [Algebra R L] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup M] [Module R M] [Module L M] [IsScalarTower R L M]
    {r : ℕ} {μ : B →ₗ[R] C →ₗ[R] R} {I : Ideal R} (hI : reducibilityIdeal μ ≤ I)
    (hIL : ∀ x ∈ I, algebraMap R L x = 0) {ρ : G → PicardGMA r μ}
    (hρ : IsGMARepresentation μ ρ) (b₀ : Fin r → B)
    (hsplit : ∀ (g : G) (i : Fin r),
      (ρ g).upperCol i = (∑ j : Fin r, (ρ g).cuspBlock i j • b₀ j) - (ρ g).endoDiag • b₀ i)
    (φ : B →ₗ[R] M) : extClassMap hI hIL hρ φ = 0 := by
  rw [extClassMap, LinearMap.comp_apply, (cohomologyClassMk_eq_zero_iff _).2]
  refine ⟨⟨fun i ↦ φ (b₀ i)⟩, fun g ↦ PicardTwistedHom.ext <| funext fun i ↦ ?_⟩
  change (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) • φ ((ρ g).upperCol i) =
    (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) •
      (∑ j : Fin r, (cuspRepOfGMA hI hIL hρ g : Matrix (Fin r) (Fin r) L) i j • φ (b₀ j)) -
    φ (b₀ i)
  rw [hsplit g i, map_sub, map_sum, smul_sub]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, ← algebraMap_smul L ((ρ g).cuspBlock i j)]
      rfl
  · have hcancel : (↑(endoCharOfGMA hI hIL hρ g)⁻¹ : L) * algebraMap R L (ρ g).endoDiag = 1 :=
      Units.inv_mul (endoCharOfGMA hI hIL hρ g)
    rw [map_smul, ← algebraMap_smul L (ρ g).endoDiag, smul_smul, hcancel, one_smul]
/-- **Sharpness 2 (Ramified Inertia Exits Unramified Selmer)** on `congruencePicardRep`. -/
theorem sharpness_ramified_inertia_nonzero_res :
    ∃ φ : ℤ →ₗ[ℤ] ZMod 5,
      restrictCohomologyH1 ℤ (⊤ : Subgroup (Multiplicative ℤ))
        (PicardTwistedHom (cuspRepOfGMA (L := ZMod 5) modFive_ideal_le modFive_annihilates
            isGMARep_congruencePicardRep)
          (endoCharOfGMA (L := ZMod 5) modFive_ideal_le modFive_annihilates
            isGMARep_congruencePicardRep) (ZMod 5))
        (extClassMap (L := ZMod 5) (M := ZMod 5) modFive_ideal_le modFive_annihilates
          isGMARep_congruencePicardRep φ) ≠ 0 := by
  let ρf5 := cuspRepOfGMA (L := ZMod 5) modFive_ideal_le modFive_annihilates
    isGMARep_congruencePicardRep
  let χ5 := endoCharOfGMA (L := ZMod 5) modFive_ideal_le modFive_annihilates
    isGMARep_congruencePicardRep
  let Nmod := PicardTwistedHom ρf5 χ5 (ZMod 5)
  let φ₀ : ℤ →ₗ[ℤ] ZMod 5 :=
    { toFun := fun n ↦ (n : ZMod 5), map_add' := fun a b ↦ Int.cast_add a b,
      map_smul' := fun _ _ ↦ by simp [zsmul_eq_mul] }
  refine ⟨φ₀, fun hzero ↦ ?_⟩
  let zTop : cocycleSubmodule ℤ (⊤ : Subgroup (Multiplicative ℤ)) Nmod :=
    ⟨fun h ↦ extCochain modFive_ideal_le modFive_annihilates isGMARep_congruencePicardRep φ₀ h.1,
      fun h₁ h₂ ↦ isInhomCocycle_extCochain modFive_ideal_le modFive_annihilates
        isGMARep_congruencePicardRep φ₀ h₁.1 h₂.1⟩
  rcases (cohomologyClassMk_eq_zero_iff zTop).2.mp hzero with ⟨v₀, hv₀⟩
  have hg := congrFun (congrArg PicardTwistedHom.toVec (hv₀ ⟨Multiplicative.ofAdd 1, trivial⟩)) 1
  have hinv : (↑(χ5 (Multiplicative.ofAdd 1))⁻¹ : ZMod 5) = 1 := by
    rw [show χ5 (Multiplicative.ofAdd 1) = 1 from Units.ext rfl, inv_one, Units.val_one]
  have hL : (zTop.1 ⟨Multiplicative.ofAdd 1, trivial⟩).toVec 1 = (2 : ZMod 5) := by
    change (↑(χ5 (Multiplicative.ofAdd 1))⁻¹ : ZMod 5) •
      φ₀ ((congruencePicardRep (Multiplicative.ofAdd 1)).upperCol 1) = 2
    rw [hinv, one_smul]
    rfl
  have hR : ((⟨Multiplicative.ofAdd 1, trivial⟩ : (⊤ : Subgroup (Multiplicative ℤ))) • v₀ -
      v₀).toVec 1 = 0 := by
    change (↑(χ5 (Multiplicative.ofAdd 1))⁻¹ : ZMod 5) •
      (∑ j : Fin 2, (ρf5 (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 j •
        v₀.toVec j) - v₀.toVec 1 = 0
    have h10 : (ρf5 (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = 0 := rfl
    have h11 : (ρf5 (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 1 = 1 := rfl
    rw [hinv, one_smul, Fin.sum_univ_two, h10, h11, zero_smul, one_smul, zero_add, sub_self]
  rw [hL, hR] at hg
  exact nomatch congrArg ZMod.val hg
/-- Critical $\varphi$-triangulated crystalline module with $L_1 = \mathrm{Fil}^0 D$. -/
def picardCrisCriticalQ : PicardPhiFiltration ℚ (Fin 2 → ℚ) where
  frobenius := picardCrisNonCriticalQ.frobenius
  filZero := Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)}
  triangLine := Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)}
/-- **Sharpness 3 (Critical Triangulation Kills Crystalline Extension Map)**. -/
theorem sharpness_critical_triang_map_zero :
    IsPurityDisjoint picardCrisCriticalQ ∧
      Module.finrank ℚ (CrystallineExt1 picardCrisCriticalQ) = 1 ∧
      triangToCrisMap picardCrisCriticalQ = 0 := by
  have hp : IsPurityDisjoint picardCrisCriticalQ := picardCrisGround_bijective.1
  have hb : IsBalancedFiltration picardCrisCriticalQ :=
    ⟨inferInstance, by simp, finrank_span_singleton (v := (![1, 0] : Fin 2 → ℚ)) fun h0 ↦ by
      have h1 := congrFun h0 0
      norm_num at h1⟩
  refine ⟨hp, (finrank_crystallineExt1_balanced_and_dominant _ hp).1 hb, ?_⟩
  ext ⟨u, hu⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  change Submodule.Quotient.mk (p := LinearMap.range (crystallineDeltaMap picardCrisCriticalQ))
    (0, c • (![1, 0] : Fin 2 → ℚ)) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨(c / 2) • (![1, 0] : Fin 2 → ℚ), Prod.ext ?_ ?_⟩
  · change picardCrisCriticalQ.filZero.mkQ ((c / 2) • (![1, 0] : Fin 2 → ℚ)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton.mpr ⟨c / 2, rfl⟩
  · change picardCrisCriticalQ.frobenius ((c / 2) • (![1, 0] : Fin 2 → ℚ)) -
        (c / 2) • (![1, 0] : Fin 2 → ℚ) = c • (![1, 0] : Fin 2 → ℚ)
    refine vec2_ext ?_ (by simp [picardCrisCriticalQ, picardCrisNonCriticalQ])
    simp [picardCrisCriticalQ, picardCrisNonCriticalQ]
    ring
/-- **Sharpness 4 (Subdominant Hodge Regime Forces Zero Crystalline $\mathrm{Ext}^1_f$)**. -/
theorem sharpness_subdominant_hodge_ext_zero {K D : Type*} [Field K] [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] (P : PicardPhiFiltration K D) (hp : IsPurityDisjoint P)
    (htop : P.filZero = ⊤) : Module.finrank K (CrystallineExt1 P) = 0 := by
  have hh0 : crystallineH0Submodule P = ⊥ := by rw [crystallineH0Submodule_eq_inf, hp, inf_bot_eq]
  have hep := (finrank_crystallineExt1_euler_poincare P).2
  rw [hh0, finrank_bot, add_zero, htop, finrank_top] at hep
  omega
/-- **Sharpness 5 (Frobenius Eigenvalue Collision Inflates Crystalline $\mathrm{Ext}^1_f$)**. -/
theorem sharpness_eigenvalue_collision_ext_two :
    ∃ P : PicardPhiFiltration ℚ (Fin 2 → ℚ),
      IsBalancedFiltration P ∧ ¬ IsPurityDisjoint P ∧
        Module.finrank ℚ (CrystallineExt1 P) = 2 := by
  let P : PicardPhiFiltration ℚ (Fin 2 → ℚ) :=
    { frobenius := Matrix.mulVecLin (Matrix.of ![![1, 0], ![0, 3]]),
      filZero := Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)},
      triangLine := Submodule.span ℚ {(![0, 1] : Fin 2 → ℚ)} }
  have hbal : IsBalancedFiltration P :=
    ⟨inferInstance, by simp, finrank_span_singleton (v := (![1, 0] : Fin 2 → ℚ)) fun h0 ↦ by
      have h1 := congrFun h0 0
      norm_num at h1⟩
  have hker_eq : crystallineH0Submodule P = P.filZero := by
    rw [crystallineH0Submodule_eq_inf, inf_eq_left]
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact vec2_ext (by simp [P]) (by simp [P])
  have hnot_pure : ¬ IsPurityDisjoint P := fun hp ↦ by
    have hm : (![1, 0] : Fin 2 → ℚ) ∈ LinearMap.ker (P.frobenius - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      exact vec2_ext (by simp [P]) (by simp [P])
    rw [hp, Submodule.mem_bot] at hm
    norm_num at hm
  have hep := (finrank_crystallineExt1_euler_poincare P).2
  rw [hker_eq, hbal.2.1, hbal.2.2] at hep
  exact ⟨P, hbal, hnot_pure, by omega⟩
end NumberTheory.GaloisDeformation.PicardSelmerRank
