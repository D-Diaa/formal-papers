/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelKoecherBase

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Satake--Baily--Borel Boundary Stratification and Tits Building of $\mathrm{Sp}_4$

Boundary geometry of the genus-$2$ Siegel modular threefold
$\mathcal{A}_2^* = \mathcal{A}_2 \sqcup \mathcal{A}_1 \sqcup \mathcal{A}_0$: the concrete
symplectic group $\mathrm{Sp}_4(R)$ on $R^{\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,2}$, the
spherical Tits building $\Delta(\mathrm{Sp}_4, K)$ of isotropic lines, Lagrangian planes, and
isotropic flags in $K^4$, the standard Siegel parabolic $P_S$, Klingen parabolic $P_K$, and Borel
subgroup $B = P_S \cap P_K$ with their strict incidence poset, explicit Levi quotients
($M_S \simeq \mathrm{GL}_2$, $M_K \simeq \mathrm{SL}_2 \times \mathbb{G}_m$) and unipotent
radicals ($N_S \simeq \mathrm{Sym}_2$, $N_K \simeq \mathrm{Heis}_3$), Witt transitivity over
arbitrary fields $K$, integral transitivity of $\mathrm{Sp}_4(\mathbb{Z})$ on rational isotropic
flags, and the Satake--Baily--Borel stratification
$\mathcal{A}_2^* = \mathcal{A}_2 \sqcup \mathcal{A}_1 \sqcup \mathcal{A}_0$, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `satakeSympJ`, `satakeOmega`, `SatakeSp4`: standard split symplectic form $J_2$ on
  $R^{\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,2}$ and $\mathrm{Sp}_4(R)$ with `ofBlocks` and
  `mapRingHom`.
* `IsSatakeIsotropic`, `satakeOrth`, `SatakeIsoLine`, `SatakeLagrangian`, `SatakeIsoFlag`,
  `SatakeIsoSubspace`: isotropic subspaces, symplectic orthogonality, and Tits building poset.
* `siegelParabolic`, `satakeKlingenParabolic`, `borelParabolic`: standard parabolics stabilizing
  $P_0 = \langle e_1, e_2 \rangle$, $L_0 = \langle e_2 \rangle$, and $L_0 \subset P_0$.
* `siegelLeviEmbed`, `siegelLeviProj`, `siegelUnipotent`, `siegelUnipotentEmbed`,
  `klingenLeviEmbed`, `satakeKlingenLeviProj`, `klingenUnipotent`, `klingenHeisenberg`,
  `satakeSL2PairEmbed`: Levi quotients, unipotent radicals, and diagonal $\mathrm{SL}_2^2$.
* `SatakeCuspStratum`, `satakeStratumOfIsoSubspace`: Satake--Baily--Borel stratification
  $\mathcal{A}_2^* = \mathcal{A}_2 \sqcup \mathcal{A}_1 \sqcup \mathcal{A}_0$.

## Main results

* `SatakeSp4.mulVec_preserves_omega`, `SatakeSp4.block_relations`,
  `finrank_add_finrank_satakeOrth`, `finrank_le_two_of_isSatakeIsotropic`,
  `exists_lagrangian_of_isoLine`, `exists_two_isoLines_of_lagrangian`.
* `mem_siegelParabolic_iff`, `mem_klingenParabolic_iff`, `mem_borelParabolic_iff_fix_flag`,
  `parabolic_diamond_strict`, `siegelParabolic_levi_decomp`, `siegelUnipotent_comm`,
  `klingenHeisenberg_mul`, `klingenHeisenberg_commutator`, `klingenParabolic_levi_decomp`.
* `sp4_transitive_isoFlag`, `sp4_transitive_isoLine`, `sp4_transitive_lagrangian`,
  `sp4_int_transitive_primitive_vec`, `sp4_int_transitive_rat_isoFlag`,
  `same_stratum_iff_sp4_int_orbit`.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, Berlin,
  1983, Ch. I--II, doi:10.1007/978-3-642-68649-8.
* H. Klingen, *Introductory Lectures on Siegel Modular Forms*, Cambridge Studies in Advanced
  Mathematics **20**, Cambridge University Press, 1990, §3, doi:10.1017/CBO9780511619878.
* W. L. Baily and A. Borel, *Compactification of arithmetic quotients of bounded symmetric
  domains*, Ann. of Math. **84** (1966), 442--528, doi:10.2307/1970457.
* J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Universitext, Springer, Berlin, 2008, Part 3, §4, doi:10.1007/978-3-540-74119-0.
-/

public section
namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold
open scoped Matrix
/-! ### 1. Symplectic Space $(R^4, \omega)$ and Concrete Group $\mathrm{Sp}_4(R)$ -/
section SymplecticGroup4
/-- Coordinate index type for the split $4$-dimensional symplectic space $R^2 \oplus R^2$. -/
abbrev SatakeIdx4 : Type := Fin 2 ⊕ Fin 2
/-- Fast explicit $2 \times 2$ matrix constructor for block symplectic calculations. -/
private def satMat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
private theorem satMat2_transpose {R : Type*} (a b c d : R) :
    (satMat2 a b c d)ᵀ = satMat2 a c b d := by ext i j; fin_cases i <;> fin_cases j <;> rfl
private theorem satMat2_mul {R : Type*} [CommRing R] (a b c d e f g h : R) :
    satMat2 a b c d * satMat2 e f g h =
      satMat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [satMat2, Matrix.mul_apply, Fin.sum_univ_two]
private theorem satMat2_add {R : Type*} [Add R] (a b c d e f g h : R) :
    satMat2 a b c d + satMat2 e f g h = satMat2 (a + e) (b + f) (c + g) (d + h) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private theorem satMat2_sub {R : Type*} [Sub R] (a b c d e f g h : R) :
    satMat2 a b c d - satMat2 e f g h = satMat2 (a - e) (b - f) (c - g) (d - h) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private theorem satMat2_one {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 2) (Fin 2) R) = satMat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [satMat2]
private theorem satMat2_zero {R : Type*} [Zero R] :
    (0 : Matrix (Fin 2) (Fin 2) R) = satMat2 0 0 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private theorem satMat2_eq {R : Type*} {a b c d e f g h : R}
    (ha : a = e) (hb : b = f) (hc : c = g) (hd : d = h) :
    satMat2 a b c d = satMat2 e f g h := by rw [ha, hb, hc, hd]
/-- Standard split symplectic matrix $J_2 = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$. -/
def satakeSympJ (R : Type*) [CommRing R] : Matrix SatakeIdx4 SatakeIdx4 R :=
  Matrix.fromBlocks 0 1 (-1) 0
/-- Skew-symmetry $J_2^T = -J_2$. -/
theorem satakeSympJ_transpose (R : Type*) [CommRing R] : (satakeSympJ R)ᵀ = -satakeSympJ R := by
  simp [satakeSympJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
/-- Involution identity $J_2^2 = -I_4$. -/
theorem satakeSympJ_mul_self (R : Type*) [CommRing R] : satakeSympJ R * satakeSympJ R = -1 := by
  simp [satakeSympJ, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
/-- Standard split symplectic alternating form on $R^{\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,2}$. -/
def satakeOmega {R : Type*} [CommRing R] (v w : SatakeIdx4 → R) : R :=
  v (Sum.inl 0) * w (Sum.inr 0) + v (Sum.inl 1) * w (Sum.inr 1) -
    v (Sum.inr 0) * w (Sum.inl 0) - v (Sum.inr 1) * w (Sum.inl 1)
/-- Matrix bilinear form expression $\omega(v, w) = v^T J_2 w$. -/
theorem satakeOmega_eq_dotProduct {R : Type*} [CommRing R] (v w : SatakeIdx4 → R) :
    satakeOmega v w = dotProduct v (satakeSympJ R *ᵥ w) := by
  simp only [satakeOmega, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
    satakeSympJ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply]
  norm_num; ring
@[simp] theorem satakeOmega_self {R : Type*} [CommRing R] (v : SatakeIdx4 → R) :
    satakeOmega v v = 0 := by simp only [satakeOmega]; ring
/-- Skew-symmetry $\omega(w, v) = -\omega(v, w)$. -/
theorem satakeOmega_skew {R : Type*} [CommRing R] (v w : SatakeIdx4 → R) :
    satakeOmega w v = -satakeOmega v w := by simp only [satakeOmega]; ring
/-- Left additivity of $\omega$. -/
theorem satakeOmega_add_left {R : Type*} [CommRing R] (u v w : SatakeIdx4 → R) :
    satakeOmega (u + v) w = satakeOmega u w + satakeOmega v w := by
  simp only [satakeOmega, Pi.add_apply]; ring
/-- Right additivity of $\omega$. -/
theorem satakeOmega_add_right {R : Type*} [CommRing R] (u v w : SatakeIdx4 → R) :
    satakeOmega u (v + w) = satakeOmega u v + satakeOmega u w := by
  simp only [satakeOmega, Pi.add_apply]; ring
/-- Left scalar linearity of $\omega$. -/
theorem satakeOmega_smul_left {R : Type*} [CommRing R] (c : R) (v w : SatakeIdx4 → R) :
    satakeOmega (c • v) w = c * satakeOmega v w := by
  simp only [satakeOmega, Pi.smul_apply, smul_eq_mul]; ring
/-- Right scalar linearity of $\omega$. -/
theorem satakeOmega_smul_right {R : Type*} [CommRing R] (c : R) (v w : SatakeIdx4 → R) :
    satakeOmega v (c • w) = c * satakeOmega v w := by
  simp only [satakeOmega, Pi.smul_apply, smul_eq_mul]; ring
/-- Standard symplectic basis vector $e_1$. -/
def satakeE1 (R : Type*) [CommRing R] : SatakeIdx4 → R := Pi.single (Sum.inl 0) 1
/-- Standard symplectic basis vector $e_2$. -/
def satakeE2 (R : Type*) [CommRing R] : SatakeIdx4 → R := Pi.single (Sum.inl 1) 1
/-- Standard symplectic basis vector $f_1$. -/
def satakeF1 (R : Type*) [CommRing R] : SatakeIdx4 → R := Pi.single (Sum.inr 0) 1
/-- Standard symplectic basis vector $f_2$. -/
def satakeF2 (R : Type*) [CommRing R] : SatakeIdx4 → R := Pi.single (Sum.inr 1) 1
/-- Concrete symplectic group $\mathrm{Sp}_4(R) = \{ g \in M_4(R) \mid g^T J_2 g = J_2 \}$. -/
@[ext] structure SatakeSp4 (R : Type*) [CommRing R] where
  /-- Underlying $4 \times 4$ block matrix on $\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,2$. -/
  val : Matrix SatakeIdx4 SatakeIdx4 R
  /-- Symplectic preservation identity $g^T J_2 g = J_2$. -/
  symp : valᵀ * satakeSympJ R * val = satakeSympJ R
namespace SatakeSp4
variable {R : Type*} [CommRing R]
/-- Left inverse formula $(-J_2 g^T J_2) g = I_4$. -/
theorem inv_mul_val (g : SatakeSp4 R) : (-satakeSympJ R * g.valᵀ * satakeSympJ R) * g.val = 1 := by
  calc (-satakeSympJ R * g.valᵀ * satakeSympJ R) * g.val
      = -satakeSympJ R * (g.valᵀ * satakeSympJ R * g.val) := by
        simp only [Matrix.mul_assoc, Matrix.neg_mul]
    _ = 1 := by rw [g.symp, Matrix.neg_mul, satakeSympJ_mul_self, neg_neg]
/-- Right inverse formula $g (-J_2 g^T J_2) = I_4$. -/
theorem val_mul_inv (g : SatakeSp4 R) : g.val * (-satakeSympJ R * g.valᵀ * satakeSympJ R) = 1 :=
  mul_eq_one_comm.mp g.inv_mul_val
/-- Dual symplectic identity $g J_2 g^T = J_2$. -/
theorem symp_right (g : SatakeSp4 R) : g.val * satakeSympJ R * g.valᵀ = satakeSympJ R := by
  have h1 := congrArg (· * satakeSympJ R) g.val_mul_inv; rw [Matrix.one_mul] at h1
  calc g.val * satakeSympJ R * g.valᵀ
      = -(g.val * satakeSympJ R * g.valᵀ * (satakeSympJ R * satakeSympJ R)) := by
        rw [satakeSympJ_mul_self]; simp
    _ = g.val * (-satakeSympJ R * g.valᵀ * satakeSympJ R) * satakeSympJ R := by
        simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
    _ = satakeSympJ R := h1
/-- Group structure on $\mathrm{Sp}_4(R)$. -/
instance instGroup : Group (SatakeSp4 R) where
  one := ⟨1, by simp⟩
  mul g h := ⟨g.val * h.val, by
    rw [Matrix.transpose_mul]
    calc h.valᵀ * g.valᵀ * satakeSympJ R * (g.val * h.val)
        = h.valᵀ * (g.valᵀ * satakeSympJ R * g.val) * h.val := by simp only [Matrix.mul_assoc]
      _ = satakeSympJ R := by rw [g.symp, h.symp]⟩
  inv g := ⟨-satakeSympJ R * g.valᵀ * satakeSympJ R, by
    have hT : (-satakeSympJ R * g.valᵀ * satakeSympJ R)ᵀ =
        -satakeSympJ R * g.val * satakeSympJ R := by
      simp only [Matrix.transpose_mul, Matrix.transpose_neg, satakeSympJ_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hT]; simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [← Matrix.mul_assoc (satakeSympJ R) (satakeSympJ R), satakeSympJ_mul_self]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul]
    rw [← Matrix.mul_assoc g.val (satakeSympJ R),
      ← Matrix.mul_assoc (g.val * satakeSympJ R) g.valᵀ, g.symp_right,
      ← Matrix.mul_assoc (satakeSympJ R), satakeSympJ_mul_self]; simp⟩
  mul_assoc a b c := SatakeSp4.ext (Matrix.mul_assoc a.val b.val c.val)
  one_mul a := SatakeSp4.ext (Matrix.one_mul a.val)
  mul_one a := SatakeSp4.ext (Matrix.mul_one a.val)
  inv_mul_cancel a := SatakeSp4.ext a.inv_mul_val
@[simp] theorem val_one : (1 : SatakeSp4 R).val = 1 := by rfl
@[simp] theorem val_mul (g h : SatakeSp4 R) : (g * h).val = g.val * h.val := by rfl
@[simp] theorem inv_val_mul (g : SatakeSp4 R) : g⁻¹.val * g.val = 1 := g.inv_mul_val
@[simp] theorem val_mul_inv_val (g : SatakeSp4 R) : g.val * g⁻¹.val = 1 := g.val_mul_inv
/-- Upper-left $2 \times 2$ block $A$. -/
def blockA (g : SatakeSp4 R) : Matrix (Fin 2) (Fin 2) R := Matrix.toBlocks₁₁ g.val
/-- Upper-right $2 \times 2$ block $B$. -/
def blockB (g : SatakeSp4 R) : Matrix (Fin 2) (Fin 2) R := Matrix.toBlocks₁₂ g.val
/-- Lower-left $2 \times 2$ block $C$. -/
def blockC (g : SatakeSp4 R) : Matrix (Fin 2) (Fin 2) R := Matrix.toBlocks₂₁ g.val
/-- Lower-right $2 \times 2$ block $D$. -/
def blockD (g : SatakeSp4 R) : Matrix (Fin 2) (Fin 2) R := Matrix.toBlocks₂₂ g.val
/-- Block reconstruction $g = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$. -/
theorem val_eq_fromBlocks (g : SatakeSp4 R) :
    g.val = Matrix.fromBlocks g.blockA g.blockB g.blockC g.blockD :=
  (Matrix.fromBlocks_toBlocks g.val).symm
/-- Construct a symplectic matrix from four $2 \times 2$ blocks satisfying
$A^T C = C^T A$, $B^T D = D^T B$, and $A^T D - C^T B = I_2$. -/
def ofBlocks (A B C D : Matrix (Fin 2) (Fin 2) R)
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hADBC : Aᵀ * D - Cᵀ * B = 1) :
    SatakeSp4 R where
  val := Matrix.fromBlocks A B C D
  symp := by
    rw [Matrix.fromBlocks_transpose, satakeSympJ, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    have hBCDA : Bᵀ * C - Dᵀ * A = -1 := by
      have hT := congrArg Matrix.transpose hADBC
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_one] at hT
      simpa [neg_sub] using congrArg Neg.neg hT
    simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, zero_add, add_zero]
    congr 1 <;> rw [neg_add_eq_sub] <;> first | rwa [sub_eq_zero] | assumption
/-- Classical symplectic block relations for any $g \in \mathrm{Sp}_4(R)$. -/
theorem block_relations (g : SatakeSp4 R) :
    g.blockAᵀ * g.blockC = g.blockCᵀ * g.blockA ∧
      g.blockBᵀ * g.blockD = g.blockDᵀ * g.blockB ∧
      g.blockAᵀ * g.blockD - g.blockCᵀ * g.blockB = 1 := by
  have h := g.symp
  rw [g.val_eq_fromBlocks, Matrix.fromBlocks_transpose, satakeSympJ, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, zero_add,
    add_zero] at h
  have h11 := congrArg Matrix.toBlocks₁₁ h; have h12 := congrArg Matrix.toBlocks₁₂ h
  have h22 := congrArg Matrix.toBlocks₂₂ h
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₂, neg_add_eq_sub] at h11 h12 h22
  exact ⟨sub_eq_zero.mp h11, sub_eq_zero.mp h22, h12⟩
/-- Functorial ring base change $\mathrm{Sp}_4(R) \to \mathrm{Sp}_4(S)$. -/
def mapRingHom {S : Type*} [CommRing S] (f : R →+* S) : SatakeSp4 R →* SatakeSp4 S where
  toFun g := ⟨g.val.map f, by
    have hJ : (satakeSympJ R).map f = satakeSympJ S := by
      simp [satakeSympJ, Matrix.fromBlocks_map, Matrix.map_neg, Matrix.map_one]
    rw [← hJ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, g.symp]⟩
  map_one' := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
/-- Symplectic preservation on vectors: $\omega(g v, g w) = \omega(v, w)$. -/
theorem mulVec_preserves_omega (g : SatakeSp4 R) (v w : SatakeIdx4 → R) :
    satakeOmega (g.val *ᵥ v) (g.val *ᵥ w) = satakeOmega v w := by
  rw [satakeOmega_eq_dotProduct, satakeOmega_eq_dotProduct, ← Matrix.vecMul_transpose,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, g.symp, ← Matrix.dotProduct_mulVec]
end SatakeSp4
end SymplecticGroup4
/-! ### 2. Isotropic Subspaces, Tits Building $\Delta(\mathrm{Sp}_4, K)$, and Incidence Poset -/
section TitsBuilding
variable {K : Type*} [Field K]
/-- Predicate asserting that a subspace $W \subseteq K^4$ is isotropic for $\omega$. -/
def IsSatakeIsotropic (W : Submodule K (SatakeIdx4 → K)) : Prop :=
  ∀ v ∈ W, ∀ w ∈ W, satakeOmega v w = 0
/-- Symplectic orthogonal complement $W^\perp = \{ v \mid \forall w \in W,\, \omega(v, w) = 0 \}$.
-/
def satakeOrth (W : Submodule K (SatakeIdx4 → K)) : Submodule K (SatakeIdx4 → K) where
  carrier := {v | ∀ w ∈ W, satakeOmega v w = 0}
  add_mem' {u v} hu hv w hw := by rw [satakeOmega_add_left, hu w hw, hv w hw, add_zero]
  zero_mem' w _ := by simp [satakeOmega]
  smul_mem' c {v} hv w hw := by rw [satakeOmega_smul_left, hv w hw, mul_zero]
/-- Isotropy is equivalent to $W \le W^\perp$. -/
theorem isSatakeIsotropic_iff_le_orth (W : Submodule K (SatakeIdx4 → K)) :
    IsSatakeIsotropic W ↔ W ≤ satakeOrth W := Iff.rfl
/-- Every linear functional $\ell : K^4 \to K$ is represented by a vector $v \in K^4$ via
$\ell(w) = \omega(v, w)$. -/
theorem exists_vec_satakeOmega_eq (ℓ : (SatakeIdx4 → K) →ₗ[K] K) :
    ∃ v : SatakeIdx4 → K, ∀ w : SatakeIdx4 → K, satakeOmega v w = ℓ w := by
  let v : SatakeIdx4 → K := fun i ↦ match i with
    | Sum.inl 0 => ℓ (satakeF1 K) | Sum.inl 1 => ℓ (satakeF2 K)
    | Sum.inr 0 => -ℓ (satakeE1 K) | Sum.inr 1 => -ℓ (satakeE2 K)
  refine ⟨v, fun w ↦ ?_⟩
  have hw : w = w (Sum.inl 0) • satakeE1 K + w (Sum.inl 1) • satakeE2 K +
      w (Sum.inr 0) • satakeF1 K + w (Sum.inr 1) • satakeF2 K := by
    ext i; rcases i with i | i <;> fin_cases i <;> simp [satakeE1, satakeE2, satakeF1, satakeF2]
  conv_rhs => rw [hw]
  simp only [map_add, map_smul, smul_eq_mul, satakeOmega, v]; ring
/-- Symplectic orthogonal complement dimension law: $\dim_K W + \dim_K W^\perp = 4$. -/
theorem finrank_add_finrank_satakeOrth (W : Submodule K (SatakeIdx4 → K)) :
    Module.finrank K W + Module.finrank K (satakeOrth W) = 4 := by
  let m := Module.finrank K W; let b := Module.finBasis K W
  let φ : (SatakeIdx4 → K) →ₗ[K] (Fin m → K) :=
    { toFun := fun v i ↦ satakeOmega v (b i).val
      map_add' := fun u v ↦ by ext i; exact satakeOmega_add_left u v (b i).val
      map_smul' := fun c v ↦ by ext i; exact satakeOmega_smul_left c v (b i).val }
  have hker : LinearMap.ker φ = satakeOrth W := by
    ext v; simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, satakeOrth, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    refine ⟨fun hv w hw ↦ ?_, fun hv i ↦ hv (b i).val (b i).property⟩
    have hrepr : ∑ i : Fin m, (b.repr ⟨w, hw⟩ i) • (b i).val = w := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
    let ψ : (SatakeIdx4 → K) →ₗ[K] K :=
      { toFun := satakeOmega v, map_add' := satakeOmega_add_right v,
        map_smul' := fun c w ↦ satakeOmega_smul_right c v w }
    change ψ w = 0
    rw [← hrepr, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, smul_eq_mul]; exact mul_eq_zero_of_right _ (hv i)
  have hsurj : Function.Surjective φ := fun c ↦ by
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
    obtain ⟨v, hv⟩ := exists_vec_satakeOmega_eq
      ((b.constr K c).comp (Submodule.projectionOnto W Q hQ))
    refine ⟨v, funext fun i ↦ ?_⟩
    change satakeOmega v (b i).val = c i
    rw [hv (b i).val]; simp [Submodule.projectionOnto_apply_left hQ (b i)]
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  have h4 : Module.finrank K (SatakeIdx4 → K) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card]; decide
  rw [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, Module.finrank_fin_fun, h4] at hrank
  exact hrank
/-- Every isotropic subspace of $K^4$ has dimension at most $2$. -/
theorem finrank_le_two_of_isSatakeIsotropic {W : Submodule K (SatakeIdx4 → K)}
    (hW : IsSatakeIsotropic W) : Module.finrank K W ≤ 2 := by
  have hle : Module.finrank K W ≤ Module.finrank K (satakeOrth W) := Submodule.finrank_mono hW
  have hsum := finrank_add_finrank_satakeOrth W; omega
/-- Every $1$-dimensional subspace of $K^4$ is isotropic. -/
theorem isSatakeIsotropic_of_finrank_eq_one {W : Submodule K (SatakeIdx4 → K)}
    (hW : Module.finrank K W = 1) : IsSatakeIsotropic W := by
  obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) (fun h ↦ by
    rw [h, finrank_bot] at hW; omega)
  have hEq : K ∙ u = W := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr huW) (by rw [finrank_span_singleton hu0, hW])
  intro v hv w hw; rw [← hEq, Submodule.mem_span_singleton] at hv hw
  rcases hv with ⟨a, rfl⟩; rcases hw with ⟨b, rfl⟩
  rw [satakeOmega_smul_left, satakeOmega_smul_right, satakeOmega_self, mul_zero, mul_zero]
end TitsBuilding
section TitsBuildingStructures
/-- An isotropic line $L \subset K^4$ (type-$1$ vertex of $\Delta(\mathrm{Sp}_4, K)$). -/
@[ext] structure SatakeIsoLine (K : Type*) [Field K] where
  /-- Underlying $1$-dimensional subspace. -/
  sub : Submodule K (SatakeIdx4 → K)
  /-- Dimension $\dim_K L = 1$. -/
  finrank_eq_one : Module.finrank K sub = 1
/-- Every `SatakeIsoLine` is isotropic. -/
theorem SatakeIsoLine.isIsotropic {K : Type*} [Field K] (L : SatakeIsoLine K) :
    IsSatakeIsotropic L.sub :=
  isSatakeIsotropic_of_finrank_eq_one L.finrank_eq_one
/-- A Lagrangian plane $P \subset K^4$ (type-$2$ vertex of $\Delta(\mathrm{Sp}_4, K)$). -/
@[ext] structure SatakeLagrangian (K : Type*) [Field K] where
  /-- Underlying $2$-dimensional isotropic subspace. -/
  sub : Submodule K (SatakeIdx4 → K)
  /-- Dimension $\dim_K P = 2$. -/
  finrank_eq_two : Module.finrank K sub = 2
  /-- Isotropy condition. -/
  isotropic : IsSatakeIsotropic sub
/-- Self-duality of Lagrangian planes: $P^\perp = P$. -/
theorem SatakeLagrangian.orth_eq_self {K : Type*} [Field K] (P : SatakeLagrangian K) :
    satakeOrth P.sub = P.sub :=
  (Submodule.eq_of_le_of_finrank_eq P.isotropic
    (by linarith [finrank_add_finrank_satakeOrth P.sub, P.finrank_eq_two])).symm
/-- An isotropic flag (chamber) $L \subset P$ of $\Delta(\mathrm{Sp}_4, K)$. -/
@[ext] structure SatakeIsoFlag (K : Type*) [Field K] where
  /-- Isotropic line $L$. -/
  line : SatakeIsoLine K
  /-- Lagrangian plane $P$. -/
  plane : SatakeLagrangian K
  /-- Flag incidence $L \subseteq P$. -/
  le : line.sub ≤ plane.sub
/-- Isotropic subspace in $K^4$, forming the incidence poset of $\Delta(\mathrm{Sp}_4, K)$
augmented by $0$. -/
@[ext] structure SatakeIsoSubspace (K : Type*) [Field K] where
  /-- Underlying isotropic subspace $W \subseteq K^4$. -/
  sub : Submodule K (SatakeIdx4 → K)
  /-- Isotropy predicate. -/
  isotropic : IsSatakeIsotropic sub
instance instPartialOrderSatakeIsoSubspace {K : Type*} [Field K] :
    PartialOrder (SatakeIsoSubspace K) where
  le A B := A.sub ≤ B.sub
  le_refl A := le_refl A.sub
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := SatakeIsoSubspace.ext (le_antisymm h1 h2)
/-- Standard isotropic line $L_0 = K e_2 \subset K^4$. -/
def stdIsoLine (K : Type*) [Field K] : SatakeIsoLine K where
  sub := K ∙ satakeE2 K
  finrank_eq_one := finrank_span_singleton (fun h ↦ by
    have := congrFun h (Sum.inl 1); simp [satakeE2] at this)
private theorem mem_stdLagSpan_iff {K : Type*} [Field K] (v : SatakeIdx4 → K) :
    v ∈ Submodule.span K {satakeE1 K, satakeE2 K} ↔ v (Sum.inr 0) = 0 ∧ v (Sum.inr 1) = 0 := by
  constructor
  · exact fun hv ↦ Submodule.span_induction
      (fun x hx ↦ by rcases hx with rfl | rfl <;> simp [satakeE1, satakeE2]) (by simp)
      (fun _ _ _ _ hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩)
      (fun _ _ _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩) hv
  · intro ⟨h2, h3⟩
    have hv : v = v (Sum.inl 0) • satakeE1 K + v (Sum.inl 1) • satakeE2 K := by
      ext i; rcases i with i | i <;> fin_cases i <;> simp [satakeE1, satakeE2, h2, h3]
    rw [hv]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
/-- Standard Lagrangian plane $P_0 = \mathrm{span}_K \{e_1, e_2\} \subset K^4$. -/
def stdLagrangian (K : Type*) [Field K] : SatakeLagrangian K where
  sub := Submodule.span K {satakeE1 K, satakeE2 K}
  finrank_eq_two := by
    let f : Fin 2 → SatakeIdx4 → K := fun i ↦ if i = 0 then satakeE1 K else satakeE2 K
    have hli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
      · simpa [f, Fin.sum_univ_two, satakeE1, satakeE2] using congrFun hc (Sum.inl 0)
      · simpa [f, Fin.sum_univ_two, satakeE1, satakeE2] using congrFun hc (Sum.inl 1)
    have hrange : Set.range f = {satakeE1 K, satakeE2 K} := by
      ext x; simp [f, Fin.exists_fin_two, eq_comm]
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  isotropic := fun v hv w hw ↦ by
    have hv' := (mem_stdLagSpan_iff v).mp hv; have hw' := (mem_stdLagSpan_iff w).mp hw
    simp [satakeOmega, hv'.1, hv'.2, hw'.1, hw'.2]
/-- Coordinate characterization of $P_0$: $v \in P_0 \iff v_{R,0} = 0 \land v_{R,1} = 0$. -/
theorem mem_stdLagrangian_iff {K : Type*} [Field K] (v : SatakeIdx4 → K) :
    v ∈ (stdLagrangian K).sub ↔ v (Sum.inr 0) = 0 ∧ v (Sum.inr 1) = 0 :=
  mem_stdLagSpan_iff v
/-- Coordinate characterization of $L_0$:
$v \in L_0 \iff v_{L,0} = 0 \land v_{R,0} = 0 \land v_{R,1} = 0$. -/
theorem mem_stdIsoLine_iff {K : Type*} [Field K] (v : SatakeIdx4 → K) :
    v ∈ (stdIsoLine K).sub ↔ v (Sum.inl 0) = 0 ∧ v (Sum.inr 0) = 0 ∧ v (Sum.inr 1) = 0 := by
  simp only [stdIsoLine, Submodule.mem_span_singleton]
  refine ⟨by rintro ⟨c, rfl⟩; simp [satakeE2], fun ⟨h0, h2, h3⟩ ↦ ⟨v (Sum.inl 1), ?_⟩⟩
  ext i; rcases i with i | i <;> fin_cases i <;> simp [satakeE2, h0, h2, h3]
/-- Standard chamber $L_0 \subset P_0$ of $\Delta(\mathrm{Sp}_4, K)$. -/
def stdIsoFlag (K : Type*) [Field K] : SatakeIsoFlag K :=
  ⟨stdIsoLine K, stdLagrangian K, fun v hv ↦ (mem_stdLagrangian_iff v).mpr
    ⟨((mem_stdIsoLine_iff v).mp hv).2.1, ((mem_stdIsoLine_iff v).mp hv).2.2⟩⟩
end TitsBuildingStructures
section TitsBuildingAction
variable {K : Type*} [Field K]
/-- Action of $g \in \mathrm{Sp}_4(K)$ on subspaces of $K^4$. -/
def SatakeSp4.mapSubmodule (g : SatakeSp4 K) (W : Submodule K (SatakeIdx4 → K)) :
    Submodule K (SatakeIdx4 → K) := W.map (Matrix.toLin' g.val)
@[simp] theorem SatakeSp4.mapSubmodule_one (W : Submodule K (SatakeIdx4 → K)) :
    (1 : SatakeSp4 K).mapSubmodule W = W := by simp [SatakeSp4.mapSubmodule]
/-- Multiplicativity of the subspace action. -/
theorem SatakeSp4.mapSubmodule_mul (g h : SatakeSp4 K) (W : Submodule K (SatakeIdx4 → K)) :
    (g * h).mapSubmodule W = g.mapSubmodule (h.mapSubmodule W) := by
  simp only [SatakeSp4.mapSubmodule, SatakeSp4.val_mul, Matrix.toLin'_mul, Submodule.map_comp]
/-- Subspace action preserves isotropy. -/
theorem SatakeSp4.mapSubmodule_isIsotropic (g : SatakeSp4 K) {W : Submodule K (SatakeIdx4 → K)}
    (hW : IsSatakeIsotropic W) : IsSatakeIsotropic (g.mapSubmodule W) := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  change satakeOmega (g.val *ᵥ v) (g.val *ᵥ w) = 0
  rw [g.mulVec_preserves_omega]; exact hW v hv w hw
/-- Subspace action preserves dimension. -/
theorem SatakeSp4.finrank_mapSubmodule (g : SatakeSp4 K) (W : Submodule K (SatakeIdx4 → K)) :
    Module.finrank K (g.mapSubmodule W) = Module.finrank K W := by
  let f : W →ₗ[K] g.mapSubmodule W :=
    { toFun := fun x ↦ ⟨g.val *ᵥ x.val, ⟨x.val, x.property, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add g.val x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul g.val c x.val) }
  exact (LinearEquiv.ofBijective f
    ⟨fun x y h ↦ Subtype.ext (by
        simpa [f, Matrix.mulVec_mulVec, g.inv_val_mul] using
          congrArg (g⁻¹.val *ᵥ ·) (congrArg Subtype.val h)),
     fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩).finrank_eq.symm
/-- $\mathrm{Sp}_4(K)$-action on isotropic lines. -/
def SatakeSp4.actLine (g : SatakeSp4 K) (L : SatakeIsoLine K) : SatakeIsoLine K :=
  ⟨g.mapSubmodule L.sub, by rw [g.finrank_mapSubmodule, L.finrank_eq_one]⟩
/-- $\mathrm{Sp}_4(K)$-action on Lagrangian planes. -/
def SatakeSp4.actLag (g : SatakeSp4 K) (P : SatakeLagrangian K) : SatakeLagrangian K :=
  ⟨g.mapSubmodule P.sub, by rw [g.finrank_mapSubmodule, P.finrank_eq_two],
    g.mapSubmodule_isIsotropic P.isotropic⟩
/-- $\mathrm{Sp}_4(K)$-action on isotropic flags (chambers). -/
def SatakeSp4.actFlag (g : SatakeSp4 K) (F : SatakeIsoFlag K) : SatakeIsoFlag K :=
  ⟨g.actLine F.line, g.actLag F.plane, Submodule.map_mono F.le⟩
/-- Every isotropic line $L \subset K^4$ lies in at least one Lagrangian plane $P$. -/
theorem exists_lagrangian_of_isoLine (L : SatakeIsoLine K) :
    ∃ P : SatakeLagrangian K, L.sub ≤ P.sub := by
  have horth : Module.finrank K (satakeOrth L.sub) = 3 := by
    linarith [finrank_add_finrank_satakeOrth L.sub, L.finrank_eq_one]
  have hlt : L.sub < satakeOrth L.sub := lt_of_le_of_ne L.isIsotropic fun h ↦ by
    have h1 := L.finrank_eq_one; rw [h, horth] at h1; omega
  obtain ⟨w, hwOrth, hwNotL⟩ := IsConcreteLE.exists_of_lt hlt
  have hdisj : Disjoint L.sub (K ∙ w) := Submodule.disjoint_def.mpr fun x hxL hxw ↦ by
    rcases Submodule.mem_span_singleton.mp hxw with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem L.sub c⁻¹ hxL)
        hwNotL
  have hw0 : w ≠ 0 := fun h ↦ hwNotL (h ▸ L.sub.zero_mem)
  have hdim : Module.finrank K ↥(L.sub ⊔ K ∙ w) = 2 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq L.sub (K ∙ w)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, L.finrank_eq_one,
      finrank_span_singleton hw0] at hmod; exact hmod
  refine ⟨⟨L.sub ⊔ K ∙ w, hdim, fun u hu v hv ↦ ?_⟩, le_sup_left⟩
  rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, _, hu₂, rfl⟩
  rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, _, hv₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu₂ with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv₂ with ⟨b, rfl⟩
  simp only [satakeOmega_add_left, satakeOmega_add_right, satakeOmega_smul_left,
    satakeOmega_smul_right, satakeOmega_self]
  rw [L.isIsotropic u₁ hu₁ v₁ hv₁, satakeOmega_skew w u₁, hwOrth u₁ hu₁, hwOrth v₁ hv₁]; ring
/-- Thickness of $\Delta(\mathrm{Sp}_4, K)$: every Lagrangian plane contains at least two
distinct isotropic lines. -/
theorem exists_two_isoLines_of_lagrangian (P : SatakeLagrangian K) :
    ∃ L₁ L₂ : SatakeIsoLine K, L₁ ≠ L₂ ∧ L₁.sub ≤ P.sub ∧ L₂.sub ≤ P.sub := by
  let b := Module.finBasisOfFinrankEq K P.sub P.finrank_eq_two
  let L₁ : SatakeIsoLine K :=
    ⟨K ∙ (b 0).val, finrank_span_singleton fun h ↦ b.ne_zero 0 (Subtype.ext h)⟩
  let L₂ : SatakeIsoLine K :=
    ⟨K ∙ (b 1).val, finrank_span_singleton fun h ↦ b.ne_zero 1 (Subtype.ext h)⟩
  refine ⟨L₁, L₂, fun heq ↦ ?_, (Submodule.span_singleton_le_iff_mem _ _).mpr (b 0).property,
    (Submodule.span_singleton_le_iff_mem _ _).mpr (b 1).property⟩
  have hmem : (b 1).val ∈ K ∙ (b 0).val := by
    have hm : (b 1).val ∈ L₂.sub := Submodule.subset_span rfl; rwa [← heq] at hm
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  simpa using (Fintype.linearIndependent_iff.mp b.linearIndependent)
    (fun i : Fin 2 ↦ if i = 0 then c else -1) (Subtype.ext (by simp [Fin.sum_univ_two, hc])) 1
end TitsBuildingAction
/-! ### 3. Siegel Parabolic $P_S$, Klingen Parabolic $P_K$, and Parabolic Incidence Poset -/
section ParabolicSubgroups
/-- Helper constructing the stabilizer subgroup of a subspace $W \subseteq K^4$ under
$\mathrm{Sp}_4(K)$. -/
private def sp4SubspaceStab {K : Type*} [Field K] (W : Submodule K (SatakeIdx4 → K)) :
    Subgroup (SatakeSp4 K) where
  carrier := {g | g.mapSubmodule W = W}
  one_mem' := SatakeSp4.mapSubmodule_one W
  mul_mem' {g h} hg hh := by
    change (g * h).mapSubmodule W = W; rw [SatakeSp4.mapSubmodule_mul, hh, hg]
  inv_mem' {g} hg := by
    have hg' : g.mapSubmodule W = W := hg
    change g⁻¹.mapSubmodule W = W
    conv_lhs => rw [← hg']
    rw [← SatakeSp4.mapSubmodule_mul, inv_mul_cancel, SatakeSp4.mapSubmodule_one]
/-- Standard Siegel parabolic subgroup $P_S(K) = \mathrm{Stab}_{\mathrm{Sp}_4(K)}(P_0)$. -/
def siegelParabolic (K : Type*) [Field K] : Subgroup (SatakeSp4 K) :=
  sp4SubspaceStab (stdLagrangian K).sub
/-- Block-matrix characterization of the Siegel parabolic: $g \in P_S(K) \iff C(g) = 0$. -/
theorem mem_siegelParabolic_iff {K : Type*} [Field K] (g : SatakeSp4 K) :
    g ∈ siegelParabolic K ↔ g.blockC = 0 := by
  constructor
  · intro hg
    have h1 := (mem_stdLagrangian_iff (g.val *ᵥ satakeE1 K)).mp
      (hg ▸ ⟨satakeE1 K, Submodule.subset_span (by simp), rfl⟩)
    have h2 := (mem_stdLagrangian_iff (g.val *ᵥ satakeE2 K)).mp
      (hg ▸ ⟨satakeE2 K, Submodule.subset_span (by simp), rfl⟩)
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      satakeE1, satakeE2] at h1 h2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [SatakeSp4.blockC, Matrix.toBlocks₂₁, h1.1, h1.2, h2.1, h2.2]
  · intro hC
    refine Submodule.eq_of_le_of_finrank_eq ?_ (g.finrank_mapSubmodule _)
    rintro _ ⟨v, hv, rfl⟩
    have hv' := (mem_stdLagrangian_iff v).mp hv
    have hCij : ∀ i j : Fin 2, g.val (Sum.inr i) (Sum.inl j) = 0 := fun i j ↦ by
      simpa [SatakeSp4.blockC, Matrix.toBlocks₂₁] using congrFun (congrFun hC i) j
    rw [mem_stdLagrangian_iff]; change (g.val *ᵥ v) (Sum.inr 0) = 0 ∧ (g.val *ᵥ v) (Sum.inr 1) = 0
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hCij, hv'.1, hv'.2]
/-- Standard Klingen parabolic subgroup $P_K(K) = \mathrm{Stab}_{\mathrm{Sp}_4(K)}(L_0)$. -/
def satakeKlingenParabolic (K : Type*) [Field K] : Subgroup (SatakeSp4 K) :=
  sp4SubspaceStab (stdIsoLine K).sub
/-- Entrywise characterization of the Klingen parabolic:
$g \in P_K(K) \iff A_{0,1} = C_{0,1} = C_{1,1} = 0$. -/
theorem mem_klingenParabolic_iff {K : Type*} [Field K] (g : SatakeSp4 K) :
    g ∈ satakeKlingenParabolic K ↔ g.blockA 0 1 = 0 ∧ g.blockC 0 1 = 0 ∧ g.blockC 1 1 = 0 := by
  constructor
  · intro hg
    have h := (mem_stdIsoLine_iff (g.val *ᵥ satakeE2 K)).mp
      (hg ▸ ⟨satakeE2 K, Submodule.subset_span rfl, rfl⟩)
    simpa [SatakeSp4.blockA, SatakeSp4.blockC, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, satakeE2] using h
  · intro ⟨h01, hc01, hc11⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_ (g.finrank_mapSubmodule _)
    rintro _ ⟨v, hv, rfl⟩
    have hv' := (mem_stdIsoLine_iff v).mp hv
    have ha01 : g.val (Sum.inl 0) (Sum.inl 1) = 0 := h01
    have h21 : g.val (Sum.inr 0) (Sum.inl 1) = 0 := hc01
    have h31 : g.val (Sum.inr 1) (Sum.inl 1) = 0 := hc11
    rw [mem_stdIsoLine_iff]
    change (g.val *ᵥ v) (Sum.inl 0) = 0 ∧ (g.val *ᵥ v) (Sum.inr 0) = 0 ∧
      (g.val *ᵥ v) (Sum.inr 1) = 0
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      ha01, h21, h31, hv'.1, hv'.2.1, hv'.2.2]
/-- Automatic structural zeros and Levi determinant identities for $g \in P_K(K)$. -/
theorem klingenParabolic_entries {K : Type*} [Field K] {g : SatakeSp4 K}
    (hg : g ∈ satakeKlingenParabolic K) :
    g.blockC 1 0 = 0 ∧ g.blockD 1 0 = 0 ∧ g.blockA 1 1 * g.blockD 1 1 = 1 ∧
      g.blockA 0 0 * g.blockD 0 0 - g.blockB 0 0 * g.blockC 0 0 = 1 := by
  obtain ⟨ha01, hc01, hc11⟩ := (mem_klingenParabolic_iff g).mp hg
  obtain ⟨hAC, _, hADBC⟩ := g.block_relations
  have h10 := congrFun (congrFun hAC 1) 0; have h10' := congrFun (congrFun hADBC 1) 0
  have h11' := congrFun (congrFun hADBC 1) 1; have h00' := congrFun (congrFun hADBC 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
    Fin.sum_univ_two, ha01, hc01, hc11, zero_mul, zero_add, add_zero,
    sub_zero] at h10 h10' h11' h00'
  have hA11_ne : g.blockA 1 1 ≠ 0 := left_ne_zero_of_mul_eq_one (by simpa using h11')
  have hc10 : g.blockC 1 0 = 0 := (mul_eq_zero.mp (by simpa using h10)).resolve_left hA11_ne
  have hd10 : g.blockD 1 0 = 0 := (mul_eq_zero.mp (by simpa using h10')).resolve_left hA11_ne
  rw [hc10, hd10] at h00'
  refine ⟨hc10, hd10, by simpa using h11', ?_⟩
  simp only [mul_zero, zero_mul, add_zero, ↓reduceIte] at h00'
  simpa [mul_comm (g.blockC 0 0)] using h00'
/-- Standard Borel subgroup $B(K) = P_S(K) \cap P_K(K)$. -/
def borelParabolic (K : Type*) [Field K] : Subgroup (SatakeSp4 K) :=
  siegelParabolic K ⊓ satakeKlingenParabolic K
/-- The Borel subgroup is the exact stabilizer of the standard chamber $L_0 \subset P_0$. -/
theorem mem_borelParabolic_iff_fix_flag {K : Type*} [Field K] (g : SatakeSp4 K) :
    g ∈ borelParabolic K ↔ g.actFlag (stdIsoFlag K) = stdIsoFlag K :=
  ⟨fun ⟨hS, hK⟩ ↦ SatakeIsoFlag.ext (SatakeIsoLine.ext hK) (SatakeLagrangian.ext hS),
    fun hF ↦ ⟨congrArg (fun x : SatakeIsoFlag K ↦ x.plane.sub) hF,
      congrArg (fun x : SatakeIsoFlag K ↦ x.line.sub) hF⟩⟩
/-- Siegel Weyl element $\mathrm{diag}(S, S) \in P_S \setminus P_K$. -/
def satakeSiegelSwap (R : Type*) [CommRing R] : SatakeSp4 R :=
  SatakeSp4.ofBlocks (satMat2 0 (-1) 1 0) 0 0 (satMat2 0 (-1) 1 0) (by simp) (by simp) (by
    rw [Matrix.transpose_zero, Matrix.zero_mul, sub_zero, satMat2_transpose, satMat2_mul,
      satMat2_one]; congr 1 <;> ring)
/-- Klingen $\mathrm{SL}_2$-Weyl element in $P_K \setminus P_S$. -/
def satakeKlingenWeyl (R : Type*) [CommRing R] : SatakeSp4 R :=
  SatakeSp4.ofBlocks (satMat2 0 0 0 1) (satMat2 (-1) 0 0 0) (satMat2 1 0 0 0) (satMat2 0 0 0 1)
    (by rw [satMat2_transpose, satMat2_transpose, satMat2_mul, satMat2_mul]; congr 1 <;> ring)
    (by rw [satMat2_transpose, satMat2_transpose, satMat2_mul, satMat2_mul]; congr 1 <;> ring)
    (by rw [satMat2_transpose, satMat2_transpose, satMat2_mul, satMat2_mul, satMat2_sub,
      satMat2_one]; congr 1 <;> ring)
/-- **Parabolic Incidence Diamond**: over any field $K$, $P_S(K)$ and $P_K(K)$ are strictly
incomparable proper subgroups strictly containing $B(K) = P_S(K) \cap P_K(K)$. -/
theorem parabolic_diamond_strict {K : Type*} [Field K] :
    borelParabolic K < siegelParabolic K ∧ borelParabolic K < satakeKlingenParabolic K ∧
      siegelParabolic K < ⊤ ∧ satakeKlingenParabolic K < ⊤ ∧
      ¬ (siegelParabolic K ≤ satakeKlingenParabolic K) ∧
      ¬ (satakeKlingenParabolic K ≤ siegelParabolic K) := by
  have hS_in : satakeSiegelSwap K ∈ siegelParabolic K := by
    rw [mem_siegelParabolic_iff]; simp [satakeSiegelSwap, SatakeSp4.ofBlocks, SatakeSp4.blockC]
  have hS_notK : satakeSiegelSwap K ∉ satakeKlingenParabolic K := by
    rw [mem_klingenParabolic_iff]
    simp [satakeSiegelSwap, SatakeSp4.ofBlocks, SatakeSp4.blockA, satMat2]
  have hK_in : satakeKlingenWeyl K ∈ satakeKlingenParabolic K := by
    rw [mem_klingenParabolic_iff]
    simp [satakeKlingenWeyl, SatakeSp4.ofBlocks, SatakeSp4.blockA, SatakeSp4.blockC, satMat2]
  have hK_notS : satakeKlingenWeyl K ∉ siegelParabolic K := fun h ↦ by
    have := congrFun (congrFun ((mem_siegelParabolic_iff _).mp h) 0) 0
    simp [satakeKlingenWeyl, SatakeSp4.ofBlocks, SatakeSp4.blockC, satMat2] at this
  exact ⟨lt_of_le_of_ne inf_le_left fun heq ↦ hS_notK (by rw [← heq] at hS_in; exact hS_in.2),
    lt_of_le_of_ne inf_le_right fun heq ↦ hK_notS (by rw [← heq] at hK_in; exact hK_in.1),
    lt_top_iff_ne_top.mpr fun htop ↦ hK_notS (by rw [htop]; trivial),
    lt_top_iff_ne_top.mpr fun htop ↦ hS_notK (by rw [htop]; trivial),
    fun hle ↦ hS_notK (hle hS_in), fun hle ↦ hK_notS (hle hK_in)⟩
end ParabolicSubgroups
/-! ### 4. Levi Quotients and Unipotent Radicals of $P_S$ and $P_K$ -/
section LeviAndUnipotent
/-- Abstract split-extension Levi decomposition helper for parabolic subgroups $P = M \ltimes N$.
-/
private theorem parabolic_semidirect_decomp {G M : Type*} [Group G] [Group M]
    (P : Subgroup G) (ι : M →* G) (π : P →* M) (hmem : ∀ m, ι m ∈ P)
    (hsplit : ∀ m, π ⟨ι m, hmem m⟩ = m) {g : G} (hg : g ∈ P) :
    ∃! p : M × G, p.2 ∈ π.ker.map P.subtype ∧ g = ι p.1 * p.2 := by
  let m := π ⟨g, hg⟩; let u := (ι m)⁻¹ * g
  have huP : u ∈ P := P.mul_mem (P.inv_mem (hmem m)) hg
  have huker : π ⟨u, huP⟩ = 1 := by
    have hmul : (⟨u, huP⟩ : P) = (⟨ι m, hmem m⟩ : P)⁻¹ * ⟨g, hg⟩ := by ext : 1; rfl
    rw [hmul, map_mul, map_inv, hsplit, inv_mul_cancel]
  refine ⟨(m, u), ⟨⟨⟨u, huP⟩, huker, rfl⟩, by simp [u]⟩, ?_⟩
  rintro ⟨m', u'⟩ ⟨⟨⟨u'', hu''P⟩, hu''ker, rfl⟩, hEq⟩
  have hproj : π ⟨g, hg⟩ = m' := by
    have hg_eq : (⟨g, hg⟩ : P) = ⟨ι m', hmem m'⟩ * ⟨u'', hu''P⟩ := by ext : 1; exact hEq
    rw [hg_eq, map_mul, hsplit, hu''ker, mul_one]
  have hm : m' = m := hproj.symm; subst hm
  exact Prod.ext rfl (by simpa [u] using (congrArg ((ι m)⁻¹ * ·) hEq).symm)
/-- Siegel Levi embedding $\mathrm{GL}_2(R) \hookrightarrow \mathrm{Sp}_4(R)$,
$A \mapsto \mathrm{diag}(A, (A^{-1})^T)$. -/
def siegelLeviEmbed (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R →* SatakeSp4 R where
  toFun A := SatakeSp4.ofBlocks A.val 0 0 A⁻¹.valᵀ (by simp) (by simp) (by
    rw [Matrix.transpose_zero, Matrix.zero_mul, sub_zero, ← Matrix.transpose_mul, Units.inv_mul,
      Matrix.transpose_one])
  map_one' := SatakeSp4.ext (by simp [SatakeSp4.ofBlocks, ← Matrix.fromBlocks_one])
  map_mul' A B := SatakeSp4.ext (by
    simp [SatakeSp4.ofBlocks, Matrix.fromBlocks_multiply, mul_inv_rev, Matrix.transpose_mul])
/-- Injectivity of the Siegel Levi embedding. -/
theorem siegelLeviEmbed_injective (R : Type*) [CommRing R] :
    Function.Injective (siegelLeviEmbed R) := fun _ _ h ↦
  Units.ext (by
    simpa [siegelLeviEmbed, SatakeSp4.ofBlocks, SatakeSp4.blockA] using
      congrArg SatakeSp4.blockA h)
/-- The Siegel Levi embedding lands inside $P_S(K)$. -/
theorem siegelLeviEmbed_mem_siegelParabolic {K : Type*} [Field K]
    (A : Matrix.GeneralLinearGroup (Fin 2) K) :
    siegelLeviEmbed K A ∈ siegelParabolic K := by
  rw [mem_siegelParabolic_iff]; simp [siegelLeviEmbed, SatakeSp4.ofBlocks, SatakeSp4.blockC]
/-- For $g \in P_S(K)$, $A(g)^T D(g) = I_2$. -/
theorem siegelParabolic_blockA_mul_blockD {K : Type*} [Field K] {g : SatakeSp4 K}
    (hg : g ∈ siegelParabolic K) : g.blockAᵀ * g.blockD = 1 := by
  have h := g.block_relations.2.2
  rwa [(mem_siegelParabolic_iff g).mp hg, Matrix.transpose_zero, Matrix.zero_mul, sub_zero] at h
/-- Siegel Levi quotient homomorphism $P_S(K) \to \mathrm{GL}_2(K)$, $g \mapsto A(g)$. -/
def siegelLeviProj (K : Type*) [Field K] :
    siegelParabolic K →* Matrix.GeneralLinearGroup (Fin 2) K where
  toFun g :=
    let hAD := siegelParabolic_blockA_mul_blockD g.property
    ⟨g.val.blockA, g.val.blockDᵀ,
      by rw [← Matrix.transpose_transpose g.val.blockA, ← Matrix.transpose_mul,
        mul_eq_one_comm.mp hAD, Matrix.transpose_one],
      by rw [← Matrix.transpose_transpose g.val.blockA, ← Matrix.transpose_mul,
        hAD, Matrix.transpose_one]⟩
  map_one' := Units.ext (by
    change (1 : SatakeSp4 K).blockA = 1
    rw [SatakeSp4.blockA, SatakeSp4.val_one, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁])
  map_mul' g h := Units.ext (by
    change (g.val * h.val).blockA = g.val.blockA * h.val.blockA
    rw [SatakeSp4.blockA, SatakeSp4.val_mul, g.val.val_eq_fromBlocks, h.val.val_eq_fromBlocks,
      Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
      (mem_siegelParabolic_iff h.val).mp h.property, Matrix.mul_zero, add_zero])
/-- Exact splitting $\pi_S \circ \iota_S = \mathrm{id}_{\mathrm{GL}_2(K)}$. -/
theorem siegelLeviProj_comp_embed {K : Type*} [Field K]
    (A : Matrix.GeneralLinearGroup (Fin 2) K) :
    siegelLeviProj K ⟨siegelLeviEmbed K A, siegelLeviEmbed_mem_siegelParabolic A⟩ = A :=
  Units.ext (by simp [siegelLeviProj, siegelLeviEmbed, SatakeSp4.ofBlocks, SatakeSp4.blockA])
/-- Siegel unipotent element $u_S(B) = \begin{pmatrix} I_2 & B \\ 0 & I_2 \end{pmatrix}$ for
symmetric $B = B^T$. -/
def siegelUnipotentEmbed {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R)
    (hB : Bᵀ = B) : SatakeSp4 R :=
  SatakeSp4.ofBlocks 1 B 0 1 (by simp) (by simp [hB]) (by simp)
/-- Additive-to-multiplicative law for $N_S \simeq \mathrm{Sym}_2(R)$. -/
theorem siegelUnipotentEmbed_mul {R : Type*} [CommRing R]
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) (h₁ : B₁ᵀ = B₁) (h₂ : B₂ᵀ = B₂) :
    siegelUnipotentEmbed B₁ h₁ * siegelUnipotentEmbed B₂ h₂ =
      siegelUnipotentEmbed (B₁ + B₂) (by rw [Matrix.transpose_add, h₁, h₂]) :=
  SatakeSp4.ext (by
    simp [siegelUnipotentEmbed, SatakeSp4.ofBlocks, Matrix.fromBlocks_multiply, add_comm])
/-- Siegel unipotent radical $N_S(K) = \ker(\pi_S) \le P_S(K)$. -/
def siegelUnipotent (K : Type*) [Field K] : Subgroup (SatakeSp4 K) :=
  (siegelLeviProj K).ker.map (siegelParabolic K).subtype
/-- Exact characterization of $N_S(K)$. -/
theorem mem_siegelUnipotent_iff {K : Type*} [Field K] (u : SatakeSp4 K) :
    u ∈ siegelUnipotent K ↔ ∃ (B : Matrix (Fin 2) (Fin 2) K) (hB : Bᵀ = B),
      u = siegelUnipotentEmbed B hB := by
  constructor
  · rintro ⟨⟨g, hgS⟩, hker, rfl⟩
    have hA : g.blockA = 1 := congrArg Units.val hker
    have hC : g.blockC = 0 := (mem_siegelParabolic_iff g).mp hgS
    have hD : g.blockD = 1 := by
      have := siegelParabolic_blockA_mul_blockD hgS
      rwa [hA, Matrix.transpose_one, Matrix.one_mul] at this
    have hB : g.blockBᵀ = g.blockB := by
      have := g.block_relations.2.1
      rwa [hD, Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul] at this
    exact ⟨g.blockB, hB, SatakeSp4.ext (by
      dsimp only [Subgroup.coe_subtype]; rw [g.val_eq_fromBlocks, hA, hC, hD]; rfl)⟩
  · rintro ⟨B, hB, rfl⟩
    refine ⟨⟨siegelUnipotentEmbed B hB, by
      rw [mem_siegelParabolic_iff]
      simp [siegelUnipotentEmbed, SatakeSp4.ofBlocks, SatakeSp4.blockC]⟩,
      Units.ext (by simp [siegelLeviProj, siegelUnipotentEmbed, SatakeSp4.ofBlocks,
        SatakeSp4.blockA]), rfl⟩
/-- Commutativity of the Siegel unipotent radical $N_S(K)$. -/
theorem siegelUnipotent_comm {K : Type*} [Field K] {u v : SatakeSp4 K}
    (hu : u ∈ siegelUnipotent K) (hv : v ∈ siegelUnipotent K) : u * v = v * u := by
  obtain ⟨B₁, h₁, rfl⟩ := (mem_siegelUnipotent_iff u).mp hu
  obtain ⟨B₂, h₂, rfl⟩ := (mem_siegelUnipotent_iff v).mp hv
  rw [siegelUnipotentEmbed_mul, siegelUnipotentEmbed_mul]; congr 1; exact add_comm B₁ B₂
/-- **Siegel Parabolic Levi Decomposition** $P_S(K) = M_S(K) \ltimes N_S(K)$. -/
theorem siegelParabolic_levi_decomp {K : Type*} [Field K] {g : SatakeSp4 K}
    (hg : g ∈ siegelParabolic K) :
    ∃! p : Matrix.GeneralLinearGroup (Fin 2) K × SatakeSp4 K,
      p.2 ∈ siegelUnipotent K ∧ g = siegelLeviEmbed K p.1 * p.2 :=
  parabolic_semidirect_decomp (siegelParabolic K) (siegelLeviEmbed K) (siegelLeviProj K)
    siegelLeviEmbed_mem_siegelParabolic siegelLeviProj_comp_embed hg
/-- Klingen Levi embedding $\mathrm{SL}_2(R) \times R^\times \hookrightarrow \mathrm{Sp}_4(R)$. -/
def klingenLeviEmbed (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R × Rˣ →* SatakeSp4 R where
  toFun p :=
    SatakeSp4.ofBlocks (satMat2 (p.1.val 0 0) 0 0 (p.2 : R)) (satMat2 (p.1.val 0 1) 0 0 0)
      (satMat2 (p.1.val 1 0) 0 0 0) (satMat2 (p.1.val 1 1) 0 0 ((p.2⁻¹ : Rˣ) : R))
      (by rw [satMat2_transpose, satMat2_transpose, satMat2_mul, satMat2_mul]; congr 1 <;> ring)
      (by rw [satMat2_transpose, satMat2_transpose, satMat2_mul, satMat2_mul]; congr 1 <;> ring)
      (by
        have hdet : p.1.val 0 0 * p.1.val 1 1 - p.1.val 0 1 * p.1.val 1 0 = 1 := by
          have := p.1.prop; rwa [Matrix.det_fin_two] at this
        have hlu : (p.2 : R) * ((p.2⁻¹ : Rˣ) : R) = 1 := Units.mul_inv p.2
        rw [satMat2_transpose, satMat2_transpose, satMat2_mul, satMat2_mul, satMat2_sub,
          satMat2_one]
        exact satMat2_eq (Eq.trans (by ring) hdet) (by ring) (by ring) (Eq.trans (by ring) hlu))
  map_one' := SatakeSp4.ext (by
    rw [SatakeSp4.val_one, ← Matrix.fromBlocks_one]
    simp only [SatakeSp4.ofBlocks, Prod.fst_one, Prod.snd_one, Matrix.SpecialLinearGroup.coe_one,
      Units.val_one, inv_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), satMat2_one, satMat2_zero])
  map_mul' p q := SatakeSp4.ext (by
    simp only [SatakeSp4.val_mul, SatakeSp4.ofBlocks, Prod.fst_mul, Prod.snd_mul,
      Matrix.fromBlocks_multiply, satMat2_mul, satMat2_add, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Units.val_mul, mul_inv_rev]; congr 1 <;> congr 1 <;> ring)
/-- Injectivity of the Klingen Levi embedding. -/
theorem klingenLeviEmbed_injective (R : Type*) [CommRing R] :
    Function.Injective (klingenLeviEmbed R) := by
  intro ⟨A, l₁⟩ ⟨B, l₂⟩ h; refine Prod.ext (Subtype.ext ?_) (Units.ext ?_)
  · ext i j; fin_cases i <;> fin_cases j
    · simpa [klingenLeviEmbed, SatakeSp4.ofBlocks, satMat2, SatakeSp4.blockA] using
        congrFun (congrFun (congrArg SatakeSp4.blockA h) 0) 0
    · simpa [klingenLeviEmbed, SatakeSp4.ofBlocks, satMat2, SatakeSp4.blockB] using
        congrFun (congrFun (congrArg SatakeSp4.blockB h) 0) 0
    · simpa [klingenLeviEmbed, SatakeSp4.ofBlocks, satMat2, SatakeSp4.blockC] using
        congrFun (congrFun (congrArg SatakeSp4.blockC h) 0) 0
    · simpa [klingenLeviEmbed, SatakeSp4.ofBlocks, satMat2, SatakeSp4.blockD] using
        congrFun (congrFun (congrArg SatakeSp4.blockD h) 0) 0
  · simpa [klingenLeviEmbed, SatakeSp4.ofBlocks, SatakeSp4.blockA, satMat2] using
      congrFun (congrFun (congrArg SatakeSp4.blockA h) 1) 1
/-- The Klingen Levi embedding lands inside $P_K(K)$. -/
theorem klingenLeviEmbed_mem_klingenParabolic {K : Type*} [Field K]
    (p : Matrix.SpecialLinearGroup (Fin 2) K × Kˣ) :
    klingenLeviEmbed K p ∈ satakeKlingenParabolic K := by
  rw [mem_klingenParabolic_iff]
  simp [klingenLeviEmbed, SatakeSp4.ofBlocks, SatakeSp4.blockA, SatakeSp4.blockC, satMat2]
/-- Klingen Levi quotient homomorphism $P_K(K) \to \mathrm{SL}_2(K) \times K^\times$. -/
def satakeKlingenLeviProj (K : Type*) [Field K] :
    satakeKlingenParabolic K →* Matrix.SpecialLinearGroup (Fin 2) K × Kˣ where
  toFun g :=
    let hent := klingenParabolic_entries g.property
    (⟨satMat2 (g.val.blockA 0 0) (g.val.blockB 0 0) (g.val.blockC 0 0) (g.val.blockD 0 0),
        by rw [Matrix.det_fin_two]; simpa [satMat2] using hent.2.2.2⟩,
      ⟨g.val.blockA 1 1, g.val.blockD 1 1, hent.2.2.1, by rw [mul_comm]; exact hent.2.2.1⟩)
  map_one' := Prod.ext (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [SatakeSp4.blockA, SatakeSp4.blockB, SatakeSp4.blockC, SatakeSp4.blockD, satMat2,
        SatakeSp4.val_one, ← Matrix.fromBlocks_one]))
    (Units.ext (by simp [SatakeSp4.blockA, SatakeSp4.val_one, ← Matrix.fromBlocks_one]))
  map_mul' g h := by
    obtain ⟨ga01, gc01, gc11⟩ := (mem_klingenParabolic_iff g.val).mp g.property
    obtain ⟨gc10, gd10, _, _⟩ := klingenParabolic_entries g.property
    obtain ⟨ha01, hc01, hc11⟩ := (mem_klingenParabolic_iff h.val).mp h.property
    obtain ⟨hc10, hd10, _, _⟩ := klingenParabolic_entries h.property
    have hmul : (g.val * h.val).val =
        Matrix.fromBlocks (g.val.blockA * h.val.blockA + g.val.blockB * h.val.blockC)
          (g.val.blockA * h.val.blockB + g.val.blockB * h.val.blockD)
          (g.val.blockC * h.val.blockA + g.val.blockD * h.val.blockC)
          (g.val.blockC * h.val.blockB + g.val.blockD * h.val.blockD) := by
      rw [SatakeSp4.val_mul, g.val.val_eq_fromBlocks, h.val.val_eq_fromBlocks,
        Matrix.fromBlocks_multiply]
    have hA := congrArg Matrix.toBlocks₁₁ hmul; have hB := congrArg Matrix.toBlocks₁₂ hmul
    have hC := congrArg Matrix.toBlocks₂₁ hmul; have hD := congrArg Matrix.toBlocks₂₂ hmul
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂] at hA hB hC hD
    simp only [SatakeSp4.blockA, SatakeSp4.blockB, SatakeSp4.blockC,
      SatakeSp4.blockD] at ga01 gc01 gc11 gc10 gd10 ha01 hc01 hc11 hc10 hd10 hA hB hC hD
    refine Prod.ext (Subtype.ext ?_) (Units.ext ?_)
    · change satMat2 ((g.val * h.val).blockA 0 0) ((g.val * h.val).blockB 0 0)
          ((g.val * h.val).blockC 0 0) ((g.val * h.val).blockD 0 0) =
        satMat2 (g.val.blockA 0 0) (g.val.blockB 0 0) (g.val.blockC 0 0) (g.val.blockD 0 0) *
        satMat2 (h.val.blockA 0 0) (h.val.blockB 0 0) (h.val.blockC 0 0) (h.val.blockD 0 0)
      rw [satMat2_mul]; simp only [SatakeSp4.blockA, SatakeSp4.blockB, SatakeSp4.blockC,
        SatakeSp4.blockD, hA, hB, hC, hD]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [satMat2, Matrix.mul_apply, ga01, gc01, hc10, hd10]
    · change (g.val * h.val).blockA 1 1 = g.val.blockA 1 1 * h.val.blockA 1 1
      simp only [SatakeSp4.blockA, hA]; simp [Matrix.mul_apply, hc01, hc11, ha01]
/-- Exact splitting $\pi_K \circ \iota_K = \mathrm{id}$. -/
theorem klingenLeviProj_comp_embed {K : Type*} [Field K]
    (p : Matrix.SpecialLinearGroup (Fin 2) K × Kˣ) :
    satakeKlingenLeviProj K ⟨klingenLeviEmbed K p, klingenLeviEmbed_mem_klingenParabolic p⟩ = p :=
  Prod.ext (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [satakeKlingenLeviProj, klingenLeviEmbed, SatakeSp4.ofBlocks, satMat2, SatakeSp4.blockA,
        SatakeSp4.blockB, SatakeSp4.blockC, SatakeSp4.blockD]))
    (Units.ext (by simp [satakeKlingenLeviProj, klingenLeviEmbed, SatakeSp4.ofBlocks,
      SatakeSp4.blockA,
      satMat2]))
/-- $3$-dimensional Heisenberg unipotent element $h(x, y, z) \in N_K(R)$. -/
def klingenHeisenberg {R : Type*} [CommRing R] (x y z : R) : SatakeSp4 R :=
  SatakeSp4.ofBlocks (satMat2 1 0 x 1) (satMat2 0 y y z) 0 (satMat2 1 (-x) 0 1) (by simp)
    (by rw [satMat2_transpose, satMat2_transpose, satMat2_mul, satMat2_mul]; congr 1 <;> ring)
    (by rw [Matrix.transpose_zero, Matrix.zero_mul, sub_zero, satMat2_transpose, satMat2_mul,
      satMat2_one]; congr 1 <;> ring)
/-- Exact Heisenberg group law in $N_K$:
$h(x_1, y_1, z_1) h(x_2, y_2, z_2) = h(x_1 + x_2, y_1 + y_2, z_1 + z_2 + x_1 y_2 - y_1 x_2)$. -/
theorem klingenHeisenberg_mul {R : Type*} [CommRing R] (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    klingenHeisenberg x₁ y₁ z₁ * klingenHeisenberg x₂ y₂ z₂ =
      klingenHeisenberg (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ + x₁ * y₂ - y₁ * x₂) :=
  SatakeSp4.ext (by
    simp only [SatakeSp4.val_mul, klingenHeisenberg, SatakeSp4.ofBlocks, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, satMat2_mul, satMat2_add]
    congr 1 <;> (congr 1 <;> ring))
/-- Explicit inverse in the Heisenberg group: $h(x, y, z)^{-1} = h(-x, -y, -z)$. -/
theorem klingenHeisenberg_inv {R : Type*} [CommRing R] (x y z : R) :
    (klingenHeisenberg x y z)⁻¹ = klingenHeisenberg (-x) (-y) (-z) := by
  apply inv_eq_of_mul_eq_one_right; rw [klingenHeisenberg_mul]
  apply SatakeSp4.ext; rw [SatakeSp4.val_one, ← Matrix.fromBlocks_one]
  simp only [klingenHeisenberg, SatakeSp4.ofBlocks, satMat2_one, satMat2_zero]
  congr 1 <;> (congr 1 <;> ring)
/-- Exact Heisenberg commutator law:
$[h(x_1, y_1, z_1), h(x_2, y_2, z_2)] = h(0, 0, 2(x_1 y_2 - y_1 x_2))$. -/
theorem klingenHeisenberg_commutator {R : Type*} [CommRing R] (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    klingenHeisenberg x₁ y₁ z₁ * klingenHeisenberg x₂ y₂ z₂ *
        (klingenHeisenberg x₁ y₁ z₁)⁻¹ * (klingenHeisenberg x₂ y₂ z₂)⁻¹ =
      klingenHeisenberg 0 0 (2 * (x₁ * y₂ - y₁ * x₂)) := by
  rw [klingenHeisenberg_inv, klingenHeisenberg_inv, klingenHeisenberg_mul,
    klingenHeisenberg_mul, klingenHeisenberg_mul]; congr 1 <;> ring
/-- Center of $N_K$ coincides with the Siegel-Klingen translation subgroup in $N_S \cap N_K$. -/
theorem klingenHeisenberg_center_eq_siegelUnipotent {R : Type*} [CommRing R] (z : R) :
    klingenHeisenberg 0 0 z =
      siegelUnipotentEmbed (Matrix.diagonal ![0, z]) (Matrix.diagonal_transpose _) :=
  SatakeSp4.ext (by
    simp only [klingenHeisenberg, siegelUnipotentEmbed, SatakeSp4.ofBlocks, satMat2_one, neg_zero]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [satMat2])
/-- Klingen unipotent radical $N_K(K) = \ker(\pi_K) \le P_K(K)$. -/
def klingenUnipotent (K : Type*) [Field K] : Subgroup (SatakeSp4 K) :=
  (satakeKlingenLeviProj K).ker.map (satakeKlingenParabolic K).subtype
/-- Exact characterization of $N_K(K)$ as the Heisenberg group $\{ h(x, y, z) \}$. -/
theorem mem_klingenUnipotent_iff {K : Type*} [Field K] (u : SatakeSp4 K) :
    u ∈ klingenUnipotent K ↔ ∃ x y z : K, u = klingenHeisenberg x y z := by
  constructor
  · rintro ⟨⟨g, hgK⟩, hker, rfl⟩
    obtain ⟨ha01, hc01, hc11⟩ := (mem_klingenParabolic_iff g).mp hgK
    obtain ⟨hc10, hd10, hA11D11, _⟩ := klingenParabolic_entries hgK
    have hM := congrArg (fun p ↦ p.1.val) hker
    have ha00 : g.blockA 0 0 = 1 := by
      simpa [satakeKlingenLeviProj, satMat2] using congrFun (congrFun hM 0) 0
    have hb00 : g.blockB 0 0 = 0 := by
      simpa [satakeKlingenLeviProj, satMat2] using congrFun (congrFun hM 0) 1
    have hc00 : g.blockC 0 0 = 0 := by
      simpa [satakeKlingenLeviProj, satMat2] using congrFun (congrFun hM 1) 0
    have hd00 : g.blockD 0 0 = 1 := by
      simpa [satakeKlingenLeviProj, satMat2] using congrFun (congrFun hM 1) 1
    have ha11 : g.blockA 1 1 = 1 := by
      simpa [satakeKlingenLeviProj] using congrArg (fun p ↦ (p.2 : K)) hker
    have hd11 : g.blockD 1 1 = 1 := by rwa [ha11, one_mul] at hA11D11
    have hC0 : g.blockC = 0 := by ext i j; fin_cases i <;> fin_cases j <;> assumption
    obtain ⟨_, hBD, hADBC⟩ := g.block_relations
    rw [hC0, Matrix.transpose_zero, Matrix.zero_mul, sub_zero] at hADBC
    have hd01 : g.blockD 0 1 = -g.blockA 1 0 := by
      have h01 := congrFun (congrFun hADBC 0) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, ha00, hd11, one_mul,
        mul_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
      exact eq_neg_of_add_eq_zero_left h01
    have hb01 : g.blockB 0 1 = g.blockB 1 0 := by
      have h01 := congrFun (congrFun hBD 0) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hb00, hd00, hd10,
        hd11, zero_mul, add_zero, zero_add, mul_one, one_mul] at h01
      exact h01.symm
    refine ⟨g.blockA 1 0, g.blockB 1 0, g.blockB 1 1, SatakeSp4.ext ?_⟩
    dsimp only [Subgroup.coe_subtype]; rw [g.val_eq_fromBlocks, hC0]
    simp only [klingenHeisenberg, SatakeSp4.ofBlocks]; congr 1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [satMat2, ha00, ha01, ha11]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [satMat2, hb00, hb01]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [satMat2, hd00, hd01, hd10, hd11]
  · rintro ⟨x, y, z, rfl⟩
    refine ⟨⟨klingenHeisenberg x y z, by
      rw [mem_klingenParabolic_iff]
      simp [klingenHeisenberg, SatakeSp4.ofBlocks, SatakeSp4.blockA, SatakeSp4.blockC, satMat2]⟩,
      Prod.ext (Subtype.ext ?_) (Units.ext ?_), rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [satakeKlingenLeviProj, klingenHeisenberg, SatakeSp4.ofBlocks, satMat2,
          SatakeSp4.blockA, SatakeSp4.blockB, SatakeSp4.blockC, SatakeSp4.blockD]
    · simp [satakeKlingenLeviProj, klingenHeisenberg, SatakeSp4.ofBlocks, SatakeSp4.blockA, satMat2]
/-- **Klingen Parabolic Levi Decomposition** $P_K(K) = M_K(K) \ltimes N_K(K)$. -/
theorem klingenParabolic_levi_decomp {K : Type*} [Field K] {g : SatakeSp4 K}
    (hg : g ∈ satakeKlingenParabolic K) :
    ∃! p : (Matrix.SpecialLinearGroup (Fin 2) K × Kˣ) × SatakeSp4 K,
      p.2 ∈ klingenUnipotent K ∧ g = klingenLeviEmbed K p.1 * p.2 :=
  parabolic_semidirect_decomp (satakeKlingenParabolic K) (klingenLeviEmbed K)
    (satakeKlingenLeviProj K)
    klingenLeviEmbed_mem_klingenParabolic klingenLeviProj_comp_embed hg
end LeviAndUnipotent
/-! ### 5. Witt Transitivity, Integral Transitivity, and Satake--Baily--Borel Stratification -/
section TransitivityAndStratification
variable {K : Type*} [Field K]
/-- Construct $g \in \mathrm{Sp}_4(K)$ directly from a symplectic basis $(v_1, v_2, w_1, w_2)$. -/
private def sp4OfSympBasis (v₁ v₂ w₁ w₂ : SatakeIdx4 → K)
    (hv : satakeOmega v₁ v₂ = 0) (hw : satakeOmega w₁ w₂ = 0)
    (h11 : satakeOmega v₁ w₁ = 1) (h12 : satakeOmega v₁ w₂ = 0)
    (h21 : satakeOmega v₂ w₁ = 0) (h22 : satakeOmega v₂ w₂ = 1) : SatakeSp4 K :=
  SatakeSp4.ofBlocks
    (satMat2 (v₁ (Sum.inl 0)) (v₂ (Sum.inl 0)) (v₁ (Sum.inl 1)) (v₂ (Sum.inl 1)))
    (satMat2 (w₁ (Sum.inl 0)) (w₂ (Sum.inl 0)) (w₁ (Sum.inl 1)) (w₂ (Sum.inl 1)))
    (satMat2 (v₁ (Sum.inr 0)) (v₂ (Sum.inr 0)) (v₁ (Sum.inr 1)) (v₂ (Sum.inr 1)))
    (satMat2 (w₁ (Sum.inr 0)) (w₂ (Sum.inr 0)) (w₁ (Sum.inr 1)) (w₂ (Sum.inr 1)))
    (by simp only [satMat2_transpose, satMat2_mul]; simp only [satakeOmega] at hv
        exact satMat2_eq (by ring) (sub_eq_zero.mp (Eq.trans (by ring) hv))
          (sub_eq_zero.mp (Eq.trans (by ring) (neg_eq_zero.mpr hv))) (by ring))
    (by simp only [satMat2_transpose, satMat2_mul]; simp only [satakeOmega] at hw
        exact satMat2_eq (by ring) (sub_eq_zero.mp (Eq.trans (by ring) hw))
          (sub_eq_zero.mp (Eq.trans (by ring) (neg_eq_zero.mpr hw))) (by ring))
    (by simp only [satMat2_transpose, satMat2_mul, satMat2_sub, satMat2_one]
        simp only [satakeOmega] at h11 h12 h21 h22
        exact satMat2_eq (by rw [← h11]; ring) (by rw [← h12]; ring)
          (by rw [← h21]; ring) (by rw [← h22]; ring))

/-- **Witt Transitivity on Isotropic Flags**: over any field $K$, $\mathrm{Sp}_4(K)$ acts
transitively on chambers of $\Delta(\mathrm{Sp}_4, K)$. -/
theorem sp4_transitive_isoFlag (F : SatakeIsoFlag K) :
    ∃ g : SatakeSp4 K, g.actFlag (stdIsoFlag K) = F := by
  obtain ⟨v₂, hv₂L, hv₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := F.line.sub) (fun h ↦ by
    have := F.line.finrank_eq_one; rw [h, finrank_bot] at this; omega)
  have hL_eq : K ∙ v₂ = F.line.sub := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₂L)
    (by rw [finrank_span_singleton hv₂0, F.line.finrank_eq_one])
  obtain ⟨v₁, hv₁P, hv₁notL⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne F.le fun h ↦ by
    have h1 := F.line.finrank_eq_one; rw [h, F.plane.finrank_eq_two] at h1; omega)
  have hv₂P : v₂ ∈ F.plane.sub := F.le hv₂L
  let vpair : Fin 2 → F.plane.sub :=
    fun i ↦ ⟨if i = 0 then v₁ else v₂, by fin_cases i <;> assumption⟩
  have hli : LinearIndependent K vpair := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hsum : c 0 • v₁ + c 1 • v₂ = 0 := by
      simpa [Fin.sum_univ_two, vpair] using congrArg Subtype.val hc
    have hc0 : c 0 = 0 := by
      by_contra hne
      have hv1_eq : v₁ = (-(c 0)⁻¹ * c 1) • v₂ := by
        simpa [smul_smul, inv_mul_cancel₀ hne] using
          congrArg ((c 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum)
      exact hv₁notL (hL_eq ▸ Submodule.mem_span_singleton.mpr ⟨-(c 0)⁻¹ * c 1, hv1_eq.symm⟩)
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add, smul_eq_zero] at hsum; exact hsum.resolve_right hv₂0
    fin_cases i <;> assumption
  let bP : Module.Basis (Fin 2) K F.plane.sub := Module.Basis.mk hli
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli, Fintype.card_fin, F.plane.finrank_eq_two])).ge
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl F.plane.sub
  let pP := Submodule.projectionOnto F.plane.sub Q hQ
  obtain ⟨u₁, hu₁⟩ := exists_vec_satakeOmega_eq
    ((bP.constr K fun i ↦ if i = 0 then -1 else 0).comp pP)
  obtain ⟨u₂, hu₂⟩ := exists_vec_satakeOmega_eq
    ((bP.constr K fun i ↦ if i = 1 then -1 else 0).comp pP)
  have hb0 : pP v₁ = bP 0 := by
    have h0 : (bP 0).val = v₁ := by simp [bP, vpair]
    rw [← h0]; exact Submodule.projectionOnto_apply_left hQ (bP 0)
  have hb1 : pP v₂ = bP 1 := by
    have h1 : (bP 1).val = v₂ := by simp [bP, vpair]
    rw [← h1]; exact Submodule.projectionOnto_apply_left hQ (bP 1)
  have h11 : satakeOmega v₁ u₁ = 1 := by rw [satakeOmega_skew, hu₁ v₁]; simp [hb0]
  have h21 : satakeOmega v₂ u₁ = 0 := by rw [satakeOmega_skew, hu₁ v₂]; simp [hb1]
  have h12 : satakeOmega v₁ u₂ = 0 := by rw [satakeOmega_skew, hu₂ v₁]; simp [hb0]
  have h22 : satakeOmega v₂ u₂ = 1 := by rw [satakeOmega_skew, hu₂ v₂]; simp [hb1]
  have hv12 : satakeOmega v₁ v₂ = 0 := F.plane.isotropic v₁ hv₁P v₂ hv₂P
  let g := sp4OfSympBasis v₁ v₂ u₁ (u₂ + satakeOmega u₁ u₂ • v₁) hv12
    (by rw [satakeOmega_add_right, satakeOmega_smul_right, satakeOmega_skew v₁ u₁, h11]; ring)
    h11 (by rw [satakeOmega_add_right, satakeOmega_smul_right, satakeOmega_self, h12]; ring)
    h21 (by rw [satakeOmega_add_right, satakeOmega_smul_right, satakeOmega_skew v₁ v₂, hv12, h22]
            ring)
  have hge1 : g.val *ᵥ satakeE1 K = v₁ := by
    ext i; rcases i with i | i <;> fin_cases i <;> simp [g, sp4OfSympBasis, SatakeSp4.ofBlocks,
      satMat2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, satakeE1]
  have hge2 : g.val *ᵥ satakeE2 K = v₂ := by
    ext i; rcases i with i | i <;> fin_cases i <;> simp [g, sp4OfSympBasis, SatakeSp4.ofBlocks,
      satMat2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, satakeE2]
  refine ⟨g, SatakeIsoFlag.ext (SatakeIsoLine.ext ?_) (SatakeLagrangian.ext ?_)⟩
  · change g.mapSubmodule (stdIsoLine K).sub = F.line.sub
    rw [← hL_eq, stdIsoLine, SatakeSp4.mapSubmodule, Submodule.map_span, Set.image_singleton]
    change K ∙ (g.val *ᵥ satakeE2 K) = K ∙ v₂; rw [hge2]
  · change g.mapSubmodule (stdLagrangian K).sub = F.plane.sub
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (by rw [g.finrank_mapSubmodule, (stdLagrangian K).finrank_eq_two, F.plane.finrank_eq_two])
    rw [stdLagrangian, SatakeSp4.mapSubmodule, Submodule.map_span, Set.image_pair]
    change Submodule.span K {g.val *ᵥ satakeE1 K, g.val *ᵥ satakeE2 K} ≤ F.plane.sub
    rw [hge1, hge2, Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
/-- **Witt Transitivity on Isotropic Lines**: $\mathrm{Sp}_4(K)$ acts transitively on
`SatakeIsoLine K`. -/
theorem sp4_transitive_isoLine (L : SatakeIsoLine K) :
    ∃ g : SatakeSp4 K, g.actLine (stdIsoLine K) = L := by
  obtain ⟨P, hLP⟩ := exists_lagrangian_of_isoLine L
  obtain ⟨g, hg⟩ := sp4_transitive_isoFlag ⟨L, P, hLP⟩; exact ⟨g, congrArg SatakeIsoFlag.line hg⟩
/-- **Witt Transitivity on Lagrangian Planes**: $\mathrm{Sp}_4(K)$ acts transitively on
`SatakeLagrangian K`. -/
theorem sp4_transitive_lagrangian (P : SatakeLagrangian K) :
    ∃ g : SatakeSp4 K, g.actLag (stdLagrangian K) = P := by
  obtain ⟨L, _, _, hLP, _⟩ := exists_two_isoLines_of_lagrangian P
  obtain ⟨g, hg⟩ := sp4_transitive_isoFlag ⟨L, P, hLP⟩; exact ⟨g, congrArg SatakeIsoFlag.plane hg⟩
/-- Block-diagonal embedding $\mathrm{SL}_2(R) \times \mathrm{SL}_2(R) \hookrightarrow
\mathrm{Sp}_4(R)$ acting independently on $(e_1, f_1)$ and $(e_2, f_2)$. -/
def satakeSL2PairEmbed (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R × Matrix.SpecialLinearGroup (Fin 2) R →* SatakeSp4 R where
  toFun p :=
    SatakeSp4.ofBlocks (satMat2 (p.1.val 0 0) 0 0 (p.2.val 0 0))
      (satMat2 (p.1.val 0 1) 0 0 (p.2.val 0 1)) (satMat2 (p.1.val 1 0) 0 0 (p.2.val 1 0))
      (satMat2 (p.1.val 1 1) 0 0 (p.2.val 1 1))
      (by rw [satMat2_transpose, satMat2_transpose, satMat2_mul, satMat2_mul]; congr 1 <;> ring)
      (by rw [satMat2_transpose, satMat2_transpose, satMat2_mul, satMat2_mul]; congr 1 <;> ring)
      (by
        have hA : p.1.val 0 0 * p.1.val 1 1 - p.1.val 0 1 * p.1.val 1 0 = 1 := by
          have := p.1.prop; rwa [Matrix.det_fin_two] at this
        have hB : p.2.val 0 0 * p.2.val 1 1 - p.2.val 0 1 * p.2.val 1 0 = 1 := by
          have := p.2.prop; rwa [Matrix.det_fin_two] at this
        rw [satMat2_transpose, satMat2_transpose, satMat2_mul, satMat2_mul, satMat2_sub,
          satMat2_one]
        exact satMat2_eq (Eq.trans (by ring) hA) (by ring) (by ring) (Eq.trans (by ring) hB))
  map_one' := SatakeSp4.ext (by
    rw [SatakeSp4.val_one, ← Matrix.fromBlocks_one]
    simp only [SatakeSp4.ofBlocks, Prod.fst_one, Prod.snd_one, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), satMat2_one, satMat2_zero])
  map_mul' p q := SatakeSp4.ext (by
    simp only [SatakeSp4.val_mul, SatakeSp4.ofBlocks, Prod.fst_mul, Prod.snd_mul,
      Matrix.fromBlocks_multiply, satMat2_mul, satMat2_add, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two]; congr 1 <;> congr 1 <;> ring)
/-- Diagonal blocks of `satakeSL2PairEmbed R (A, B)`. -/
theorem satakeSL2PairEmbed_blocks {R : Type*} [CommRing R]
    (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    (satakeSL2PairEmbed R (A, B)).blockA = Matrix.diagonal ![A.val 0 0, B.val 0 0] ∧
      (satakeSL2PairEmbed R (A, B)).blockB = Matrix.diagonal ![A.val 0 1, B.val 0 1] ∧
      (satakeSL2PairEmbed R (A, B)).blockC = Matrix.diagonal ![A.val 1 0, B.val 1 0] ∧
      (satakeSL2PairEmbed R (A, B)).blockD = Matrix.diagonal ![A.val 1 1, B.val 1 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [satakeSL2PairEmbed, SatakeSp4.ofBlocks, SatakeSp4.blockA, SatakeSp4.blockB,
      SatakeSp4.blockC, SatakeSp4.blockD, satMat2])
/-- Conjugation by `satakeSiegelSwap` swaps the two $\mathrm{SL}_2$ factors. -/
theorem satakeSL2PairEmbed_conj_swap {R : Type*} [CommRing R]
    (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    satakeSiegelSwap R * satakeSL2PairEmbed R (A, B) * (satakeSiegelSwap R)⁻¹ =
      satakeSL2PairEmbed R (B, A) := by
  rw [mul_inv_eq_iff_eq_mul]; apply SatakeSp4.ext
  change Matrix.fromBlocks (satMat2 0 (-1) 1 0) 0 0 (satMat2 0 (-1) 1 0) *
      Matrix.fromBlocks (satMat2 (A.val 0 0) 0 0 (B.val 0 0)) (satMat2 (A.val 0 1) 0 0 (B.val 0 1))
        (satMat2 (A.val 1 0) 0 0 (B.val 1 0)) (satMat2 (A.val 1 1) 0 0 (B.val 1 1)) =
    Matrix.fromBlocks (satMat2 (B.val 0 0) 0 0 (A.val 0 0)) (satMat2 (B.val 0 1) 0 0 (A.val 0 1))
        (satMat2 (B.val 1 0) 0 0 (A.val 1 0)) (satMat2 (B.val 1 1) 0 0 (A.val 1 1)) *
      Matrix.fromBlocks (satMat2 0 (-1) 1 0) 0 0 (satMat2 0 (-1) 1 0)
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    satMat2_mul]
  congr 1 <;> (congr 1 <;> ring)
/-- Helper: reduce an integer pair $(a, b)$ to $(\gcd(a, b), 0)$ using $\mathrm{SL}_2(\mathbb{Z})$.
-/
private theorem exists_sl2_reduce_pair (a b : ℤ) :
    ∃ U : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      U.val 0 0 * a + U.val 0 1 * b = (Int.gcd a b : ℤ) ∧
      U.val 1 0 * a + U.val 1 1 * b = 0 := by
  by_cases hg : Int.gcd a b = 0
  · exact ⟨1, by simp [(Int.gcd_eq_zero_iff.mp hg).1, (Int.gcd_eq_zero_iff.mp hg).2],
      by simp [(Int.gcd_eq_zero_iff.mp hg).1, (Int.gcd_eq_zero_iff.mp hg).2]⟩
  · have hg_pos : 0 < Int.gcd a b := Nat.pos_of_ne_zero hg
    let d := Int.gcd a b; let p := a / (d : ℤ); let q := b / (d : ℤ)
    have hdp : (d : ℤ) * p = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left (a := a) (b := b))
    have hdq : (d : ℤ) * q = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right (a := a) (b := b))
    have hcop : Int.gcd p q = 1 := by
      have hmul : Int.gcd ((d : ℤ) * p) ((d : ℤ) * q) = d * Int.gcd p q := by
        rw [Int.gcd_mul_left, Int.natAbs_natCast]
      rw [hdp, hdq] at hmul; exact (Nat.mul_left_cancel hg_pos (by simpa [d] using hmul)).symm
    obtain ⟨V, hV0, hV1⟩ := exists_sl2_first_col_of_gcd_eq_one p q hcop
    have hinv : V⁻¹.val * V.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    refine ⟨V⁻¹, ?_, ?_⟩
    · have h00 := congrFun (congrFun hinv 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hV0, hV1, Matrix.one_apply_eq] at h00
      calc V⁻¹.val 0 0 * a + V⁻¹.val 0 1 * b
          = (d : ℤ) * (V⁻¹.val 0 0 * p + V⁻¹.val 0 1 * q) := by rw [← hdp, ← hdq]; ring
        _ = (d : ℤ) := by rw [h00, mul_one]
    · have h10 := congrFun (congrFun hinv 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hV0, hV1,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
      calc V⁻¹.val 1 0 * a + V⁻¹.val 1 1 * b
          = (d : ℤ) * (V⁻¹.val 1 0 * p + V⁻¹.val 1 1 * q) := by rw [← hdp, ← hdq]; ring
        _ = 0 := by rw [h10, mul_zero]
/-- **Integral Symplectic Transitivity on Primitive Vectors**: every primitive vector
$v \in \mathbb{Z}^4$ lies in the $\mathrm{Sp}_4(\mathbb{Z})$-orbit of $e_2$. -/
theorem sp4_int_transitive_primitive_vec (v : SatakeIdx4 → ℤ)
    (hprim : Int.gcd (Int.gcd (v (Sum.inl 0)) (v (Sum.inr 0)))
      (Int.gcd (v (Sum.inl 1)) (v (Sum.inr 1))) = 1) :
    ∃ g : SatakeSp4 ℤ, g.val *ᵥ satakeE2 ℤ = v := by
  obtain ⟨U₁, hU₁0, hU₁1⟩ := exists_sl2_reduce_pair (v (Sum.inl 0)) (v (Sum.inr 0))
  obtain ⟨U₂, hU₂0, hU₂1⟩ := exists_sl2_reduce_pair (v (Sum.inl 1)) (v (Sum.inr 1))
  let g₁ := satakeSL2PairEmbed ℤ (U₁, U₂)
  let d₁ : ℤ := (Int.gcd (v (Sum.inl 0)) (v (Sum.inr 0)) : ℤ)
  let d₂ : ℤ := (Int.gcd (v (Sum.inl 1)) (v (Sum.inr 1)) : ℤ)
  have hg₁v : g₁.val *ᵥ v = fun i ↦
      match i with | Sum.inl 0 => d₁ | Sum.inl 1 => d₂ | _ => 0 := by
    ext i; rcases i with i | i <;> fin_cases i <;>
      simp [g₁, satakeSL2PairEmbed, SatakeSp4.ofBlocks, satMat2, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two, hU₁0, hU₂0, hU₁1, hU₂1, d₁, d₂]
  have hd_cop : Int.gcd d₁ d₂ = 1 := by simpa [d₁, d₂] using hprim
  obtain ⟨W, hW0, hW1⟩ := exists_sl2_reduce_pair d₁ d₂
  let S : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨satMat2 0 (-1) 1 0, by rw [Matrix.det_fin_two]; simp [satMat2]⟩
  let g₂ := siegelLeviEmbed ℤ (Matrix.SpecialLinearGroup.toGL (S * W))
  have hg₂ : g₂.val *ᵥ (g₁.val *ᵥ v) = satakeE2 ℤ := by
    rw [hg₁v]
    have hW0' : W.val 0 0 * d₁ + W.val 0 1 * d₂ = 1 := by rw [hW0, hd_cop]; rfl
    have hSW : (Matrix.SpecialLinearGroup.toGL (S * W)).val = S.val * W.val :=
      Matrix.SpecialLinearGroup.coe_mul S W
    have hg₂_val : g₂.val = Matrix.fromBlocks (S.val * W.val) 0 0
        ((Matrix.SpecialLinearGroup.toGL (S * W))⁻¹.valᵀ) := by rw [← hSW]; rfl
    rw [hg₂_val]; ext i; rcases i with i | i <;> fin_cases i <;>
      simp [S, satMat2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.mul_apply, satakeE2] <;> linarith
  exact ⟨(g₂ * g₁)⁻¹, by rw [← hg₂, Matrix.mulVec_mulVec, ← SatakeSp4.val_mul,
    Matrix.mulVec_mulVec, ← SatakeSp4.val_mul, mul_assoc, inv_mul_cancel, SatakeSp4.val_one,
    Matrix.one_mulVec]⟩
/-- Helper: scale any nonzero rational vector $w \in \mathbb{Q}^4$ to a primitive integer vector.
-/
private theorem exists_primitive_int_vec (w : SatakeIdx4 → ℚ) (hw : w ≠ 0) :
    ∃ (v : SatakeIdx4 → ℤ) (c : ℚ), c ≠ 0 ∧
      Int.gcd (Int.gcd (v (Sum.inl 0)) (v (Sum.inr 0)))
        (Int.gcd (v (Sum.inl 1)) (v (Sum.inr 1))) = 1 ∧
      (fun i ↦ (v i : ℚ)) = c • w := by
  let D : ℕ := ∏ i : SatakeIdx4, (w i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (w i).pos
  let u : SatakeIdx4 → ℤ := fun i ↦ (w i).num * ((D / (w i).den : ℕ) : ℤ)
  have hu_eq : (fun i ↦ (u i : ℚ)) = (D : ℚ) • w := funext fun i ↦ by
    have hmulN : (w i).den * (D / (w i).den) = D :=
      Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hmul : ((w i).den : ℚ) * ((D / (w i).den : ℕ) : ℚ) = (D : ℚ) := by exact_mod_cast hmulN
    have hden_ne : ((w i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w i).den_nz
    simp only [u, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [← Rat.num_div_den (w i), ← hmul]
    field_simp [hden_ne]
  let g1 := Int.gcd (u (Sum.inl 0)) (u (Sum.inr 0))
  let g2 := Int.gcd (u (Sum.inl 1)) (u (Sum.inr 1))
  let g := Int.gcd g1 g2
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
    have h1 : g1 = 0 := by exact_mod_cast (Int.gcd_eq_zero_iff.mp hg0).1
    have h2 : g2 = 0 := by exact_mod_cast (Int.gcd_eq_zero_iff.mp hg0).2
    have hu0 := (Int.gcd_eq_zero_iff.mp h1).1; have hu2 := (Int.gcd_eq_zero_iff.mp h1).2
    have hu1 := (Int.gcd_eq_zero_iff.mp h2).1; have hu3 := (Int.gcd_eq_zero_iff.mp h2).2
    apply hw; ext i
    have hDi : (D : ℚ) * w i = (u i : ℚ) := (congrFun hu_eq i).symm
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
    have hui : u i = 0 := by
      rcases i with i | i <;> fin_cases i
      · exact hu0
      · exact hu1
      · exact hu2
      · exact hu3
    rw [hui, Int.cast_zero] at hDi; exact (mul_eq_zero.mp hDi).resolve_left hD_ne
  have hgv : ∀ i : SatakeIdx4, (g : ℤ) * (u i / (g : ℤ)) = u i := fun i ↦
    Int.mul_ediv_cancel' (by
      have hg1 : (g : ℤ) ∣ (g1 : ℤ) := Int.gcd_dvd_left (a := (g1 : ℤ)) (b := (g2 : ℤ))
      have hg2 : (g : ℤ) ∣ (g2 : ℤ) := Int.gcd_dvd_right (a := (g1 : ℤ)) (b := (g2 : ℤ))
      rcases i with i | i <;> fin_cases i
      · exact dvd_trans hg1 (Int.gcd_dvd_left (a := u (Sum.inl 0)) (b := u (Sum.inr 0)))
      · exact dvd_trans hg2 (Int.gcd_dvd_left (a := u (Sum.inl 1)) (b := u (Sum.inr 1)))
      · exact dvd_trans hg1 (Int.gcd_dvd_right (a := u (Sum.inl 0)) (b := u (Sum.inr 0)))
      · exact dvd_trans hg2 (Int.gcd_dvd_right (a := u (Sum.inl 1)) (b := u (Sum.inr 1))))
  let v : SatakeIdx4 → ℤ := fun i ↦ u i / (g : ℤ)
  have hprim : Int.gcd (Int.gcd (v (Sum.inl 0)) (v (Sum.inr 0)))
      (Int.gcd (v (Sum.inl 1)) (v (Sum.inr 1))) = 1 := by
    have ha : (g1 : ℤ) = (g : ℤ) * (Int.gcd (v (Sum.inl 0)) (v (Sum.inr 0)) : ℤ) := by
      have := Int.gcd_mul_left (g : ℤ) (v (Sum.inl 0)) (v (Sum.inr 0))
      rw [hgv, hgv, Int.natAbs_natCast] at this; exact_mod_cast this
    have hb : (g2 : ℤ) = (g : ℤ) * (Int.gcd (v (Sum.inl 1)) (v (Sum.inr 1)) : ℤ) := by
      have := Int.gcd_mul_left (g : ℤ) (v (Sum.inl 1)) (v (Sum.inr 1))
      rw [hgv, hgv, Int.natAbs_natCast] at this; exact_mod_cast this
    have hc := Int.gcd_mul_left (g : ℤ) (Int.gcd (v (Sum.inl 0)) (v (Sum.inr 0)) : ℤ)
      (Int.gcd (v (Sum.inl 1)) (v (Sum.inr 1)) : ℤ)
    rw [← ha, ← hb, Int.natAbs_natCast] at hc
    exact (Nat.mul_left_cancel hg_pos (by simpa [g] using hc)).symm
  refine ⟨v, (D : ℚ) / (g : ℚ), by positivity, hprim, funext fun i ↦ ?_⟩
  have h1 : (g : ℚ) * (v i : ℚ) = (u i : ℚ) := by exact_mod_cast hgv i
  have h2 : (u i : ℚ) = (D : ℚ) * w i := congrFun hu_eq i
  have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
  simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hgQ]; linarith
/-- **Integral Transitivity of $\Gamma_2 = \mathrm{Sp}_4(\mathbb{Z})$ on Rational Isotropic
Flags**: $\mathrm{Sp}_4(\mathbb{Z})$ acts transitively on `SatakeIsoFlag ℚ`. -/
theorem sp4_int_transitive_rat_isoFlag (F : SatakeIsoFlag ℚ) :
    ∃ g : SatakeSp4 ℤ, (g.mapRingHom (Int.castRingHom ℚ)).actFlag (stdIsoFlag ℚ) = F := by
  obtain ⟨w, hwL, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := F.line.sub) (fun h ↦ by
    have := F.line.finrank_eq_one; rw [h, finrank_bot] at this; omega)
  obtain ⟨v, c, hc0, hprim, hv_eq⟩ := exists_primitive_int_vec w hw0
  obtain ⟨g₁, hg₁⟩ := sp4_int_transitive_primitive_vec v hprim
  let g₁Q := g₁.mapRingHom (Int.castRingHom ℚ)
  have hg₁_line : g₁Q.actLine (stdIsoLine ℚ) = F.line := by
    apply SatakeIsoLine.ext
    have hvec : g₁Q.val *ᵥ satakeE2 ℚ = c • w := by
      rw [← hv_eq]; ext i
      have hiQ : ((g₁.val *ᵥ satakeE2 ℤ) i : ℚ) = (v i : ℚ) := by exact_mod_cast congrFun hg₁ i
      simpa [g₁Q, SatakeSp4.mapRingHom, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, satakeE2] using hiQ
    have hspan_eq : ℚ ∙ (c • w) = F.line.sub := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (F.line.sub.smul_mem c hwL))
      (by rw [finrank_span_singleton (smul_ne_zero hc0 hw0), F.line.finrank_eq_one])
    change g₁Q.mapSubmodule (stdIsoLine ℚ).sub = F.line.sub
    rw [← hspan_eq, stdIsoLine, SatakeSp4.mapSubmodule, Submodule.map_span, Set.image_singleton]
    change ℚ ∙ (g₁Q.val *ᵥ satakeE2 ℚ) = ℚ ∙ (c • w); rw [hvec]
  let P' := g₁Q⁻¹.actLag F.plane
  have he2P' : satakeE2 ℚ ∈ P'.sub :=
    ⟨g₁Q.val *ᵥ satakeE2 ℚ, F.le (hg₁_line ▸ ⟨satakeE2 ℚ, Submodule.subset_span rfl, rfl⟩), by
      change g₁Q⁻¹.val *ᵥ (g₁Q.val *ᵥ satakeE2 ℚ) = satakeE2 ℚ
      rw [Matrix.mulVec_mulVec, g₁Q.inv_val_mul, Matrix.one_mulVec]⟩
  obtain ⟨u, huP', hunotL⟩ := IsConcreteLE.exists_of_lt
    (lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr he2P') fun h ↦ by
      have h1 : Module.finrank ℚ (ℚ ∙ satakeE2 ℚ) = 1 := (stdIsoLine ℚ).finrank_eq_one
      rw [h, P'.finrank_eq_two] at h1; omega)
  let u' := u - u (Sum.inl 1) • satakeE2 ℚ
  have hu'P' : u' ∈ P'.sub := P'.sub.sub_mem huP' (P'.sub.smul_mem _ he2P')
  have hu'1 : u' (Sum.inl 1) = 0 := by simp [u', satakeE2]
  have hu'3 : u' (Sum.inr 1) = 0 := by
    simpa [satakeOmega, satakeE2] using P'.isotropic (satakeE2 ℚ) he2P' u' hu'P'
  obtain ⟨z, c₂, _, hzprim, hz_eq⟩ := exists_primitive_int_vec u' fun h0 ↦ hunotL (by
    rw [sub_eq_zero.mp h0]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hz1 : z (Sum.inl 1) = 0 := by simpa [hu'1] using congrFun hz_eq (Sum.inl 1)
  have hz3 : z (Sum.inr 1) = 0 := by simpa [hu'3] using congrFun hz_eq (Sum.inr 1)
  obtain ⟨A, hA0, hA1⟩ := exists_sl2_first_col_of_gcd_eq_one (z (Sum.inl 0)) (z (Sum.inr 0))
    (by simpa [hz1, hz3] using hzprim)
  let g₂ := satakeSL2PairEmbed ℤ (A, 1)
  let g₂Q := g₂.mapRingHom (Int.castRingHom ℚ)
  have hg₂_e2 : g₂Q.val *ᵥ satakeE2 ℚ = satakeE2 ℚ := by
    ext i; rcases i with i | i <;> fin_cases i <;> simp [g₂Q, g₂, SatakeSp4.mapRingHom,
      satakeSL2PairEmbed, SatakeSp4.ofBlocks, satMat2, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two, satakeE2]
  have hg₂_e1 : g₂Q.val *ᵥ satakeE1 ℚ = c₂ • u' := by
    rw [← hz_eq]; ext i; rcases i with i | i <;> fin_cases i <;> simp [g₂Q, g₂,
      SatakeSp4.mapRingHom, satakeSL2PairEmbed, SatakeSp4.ofBlocks, satMat2, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, satakeE1, hA0, hA1, hz1, hz3]
  have hg₂_lag : g₂Q.mapSubmodule (stdLagrangian ℚ).sub = P'.sub := by
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (by rw [g₂Q.finrank_mapSubmodule, (stdLagrangian ℚ).finrank_eq_two, P'.finrank_eq_two])
    rw [stdLagrangian, SatakeSp4.mapSubmodule, Submodule.map_span, Set.image_pair]
    change Submodule.span ℚ {g₂Q.val *ᵥ satakeE1 ℚ, g₂Q.val *ᵥ satakeE2 ℚ} ≤ P'.sub
    rw [hg₂_e1, hg₂_e2, Submodule.span_le]
    rintro x (rfl | rfl)
    · exact P'.sub.smul_mem c₂ hu'P'
    · exact he2P'
  refine ⟨g₁ * g₂, SatakeIsoFlag.ext (SatakeIsoLine.ext ?_) (SatakeLagrangian.ext ?_)⟩
  · change ((g₁ * g₂).mapRingHom (Int.castRingHom ℚ)).mapSubmodule (stdIsoLine ℚ).sub = F.line.sub
    rw [map_mul, SatakeSp4.mapSubmodule_mul]
    have hg₂L : g₂Q.mapSubmodule (stdIsoLine ℚ).sub = (stdIsoLine ℚ).sub := by
      rw [stdIsoLine, SatakeSp4.mapSubmodule, Submodule.map_span, Set.image_singleton]
      change ℚ ∙ (g₂Q.val *ᵥ satakeE2 ℚ) = ℚ ∙ satakeE2 ℚ; rw [hg₂_e2]
    change g₁Q.mapSubmodule (g₂Q.mapSubmodule (stdIsoLine ℚ).sub) = F.line.sub
    rw [hg₂L]; exact congrArg SatakeIsoLine.sub hg₁_line
  · change ((g₁ * g₂).mapRingHom (Int.castRingHom ℚ)).mapSubmodule (stdLagrangian ℚ).sub =
      F.plane.sub
    rw [map_mul, SatakeSp4.mapSubmodule_mul]
    change g₁Q.mapSubmodule (g₂Q.mapSubmodule (stdLagrangian ℚ).sub) = F.plane.sub
    rw [hg₂_lag]; change g₁Q.mapSubmodule (g₁Q⁻¹.mapSubmodule F.plane.sub) = F.plane.sub
    rw [← SatakeSp4.mapSubmodule_mul, mul_inv_cancel, SatakeSp4.mapSubmodule_one]
/-- Integral transitivity of $\mathrm{Sp}_4(\mathbb{Z})$ on rational isotropic lines. -/
theorem sp4_int_transitive_rat_isoLine (L : SatakeIsoLine ℚ) :
    ∃ g : SatakeSp4 ℤ, (g.mapRingHom (Int.castRingHom ℚ)).actLine (stdIsoLine ℚ) = L := by
  obtain ⟨P, hLP⟩ := exists_lagrangian_of_isoLine L
  obtain ⟨g, hg⟩ := sp4_int_transitive_rat_isoFlag ⟨L, P, hLP⟩
  exact ⟨g, congrArg SatakeIsoFlag.line hg⟩
/-- Integral transitivity of $\mathrm{Sp}_4(\mathbb{Z})$ on rational Lagrangian planes. -/
theorem sp4_int_transitive_rat_lagrangian (P : SatakeLagrangian ℚ) :
    ∃ g : SatakeSp4 ℤ, (g.mapRingHom (Int.castRingHom ℚ)).actLag (stdLagrangian ℚ) = P := by
  obtain ⟨L, _, _, hLP, _⟩ := exists_two_isoLines_of_lagrangian P
  obtain ⟨g, hg⟩ := sp4_int_transitive_rat_isoFlag ⟨L, P, hLP⟩
  exact ⟨g, congrArg SatakeIsoFlag.plane hg⟩
/-- The three strata of $\mathcal{A}_2^* = \mathcal{A}_2 \sqcup \mathcal{A}_1 \sqcup \mathcal{A}_0$.
-/
inductive SatakeCuspStratum : Type
  /-- $0$-dimensional Siegel cusp $\mathcal{A}_0$. -/
  | siegelCuspA0
  /-- $1$-dimensional modular-curve Klingen cusp $\mathcal{A}_1$. -/
  | klingenCuspA1
  /-- $3$-dimensional open Siegel modular threefold $\mathcal{A}_2$. -/
  | interiorA2
  deriving DecidableEq
namespace SatakeCuspStratum
/-- Closure-order rank $\mathcal{A}_0 \mapsto 0$, $\mathcal{A}_1 \mapsto 1$,
$\mathcal{A}_2 \mapsto 2$. -/
def closureRank : SatakeCuspStratum → ℕ
  | siegelCuspA0 => 0 | klingenCuspA1 => 1 | interiorA2 => 2
/-- Complex dimension in $\mathcal{A}_2^*$: $0, 1, 3$. -/
def complexDim : SatakeCuspStratum → ℕ
  | siegelCuspA0 => 0 | klingenCuspA1 => 1 | interiorA2 => 3
/-- Complex codimension in $\mathcal{A}_2^*$: $3, 2, 0$. -/
def codim : SatakeCuspStratum → ℕ
  | siegelCuspA0 => 3 | klingenCuspA1 => 2 | interiorA2 => 0
/-- Dimension of the associated isotropic subspace in $\mathbb{Q}^4$: $2, 1, 0$. -/
def isotropicDim : SatakeCuspStratum → ℕ
  | siegelCuspA0 => 2 | klingenCuspA1 => 1 | interiorA2 => 0
/-- Closure specialization linear order $\mathcal{A}_0 < \mathcal{A}_1 < \mathcal{A}_2$. -/
instance instLinearOrder : LinearOrder SatakeCuspStratum where
  le a b := a.closureRank ≤ b.closureRank
  le_refl a := le_refl a.closureRank
  le_trans _ _ _ := le_trans
  le_antisymm a b h1 h2 := by cases a <;> cases b <;> simp [closureRank] at h1 h2 ⊢
  le_total a b := le_total a.closureRank b.closureRank
  toDecidableLE a b := inferInstanceAs (Decidable (a.closureRank ≤ b.closureRank))
/-- Dimension-plus-codimension identity $\dim_{\mathbb{C}}(S) + \mathrm{codim}(S) = 3$. -/
theorem complexDim_add_codim (S : SatakeCuspStratum) : S.complexDim + S.codim = 3 := by
  cases S <;> rfl
/-- Strict closure ordering $\mathcal{A}_0 < \mathcal{A}_1$ between Siegel and Klingen cusps. -/
theorem siegelCuspA0_lt_klingenCuspA1 :
    SatakeCuspStratum.siegelCuspA0 < SatakeCuspStratum.klingenCuspA1 := by decide
end SatakeCuspStratum
/-- Canonical stratum classification map from rational isotropic subspaces of $\mathbb{Q}^4$ to
$\mathcal{A}_2^* = \mathcal{A}_2 \sqcup \mathcal{A}_1 \sqcup \mathcal{A}_0$. -/
noncomputable def satakeStratumOfIsoSubspace (W : SatakeIsoSubspace ℚ) : SatakeCuspStratum :=
  if Module.finrank ℚ W.sub = 0 then .interiorA2
  else if Module.finrank ℚ W.sub = 1 then .klingenCuspA1
  else .siegelCuspA0
/-- Exact correspondence between `isotropicDim` and $\dim_{\mathbb{Q}} W$. -/
theorem isotropicDim_satakeStratumOfIsoSubspace (W : SatakeIsoSubspace ℚ) :
    (satakeStratumOfIsoSubspace W).isotropicDim = Module.finrank ℚ W.sub := by
  have hle : Module.finrank ℚ W.sub ≤ 2 := finrank_le_two_of_isSatakeIsotropic W.isotropic
  unfold satakeStratumOfIsoSubspace; split_ifs with h0 h1
  · simp [SatakeCuspStratum.isotropicDim, h0]
  · simp [SatakeCuspStratum.isotropicDim, h1]
  · have h2 : Module.finrank ℚ W.sub = 2 := by omega
    simp [SatakeCuspStratum.isotropicDim, h2]
/-- **Closure Order Reversal**: inclusion $W_1 \le W_2$ of rational isotropic subspaces reverses
the Satake--Baily--Borel closure order ($F_{W_2} \subseteq \overline{F_{W_1}}$). -/
theorem satakeStratumOfIsoSubspace_antitone {W₁ W₂ : SatakeIsoSubspace ℚ} (h : W₁ ≤ W₂) :
    satakeStratumOfIsoSubspace W₂ ≤ satakeStratumOfIsoSubspace W₁ := by
  have hle : Module.finrank ℚ W₁.sub ≤ Module.finrank ℚ W₂.sub := Submodule.finrank_mono h
  have h1 := isotropicDim_satakeStratumOfIsoSubspace W₁
  have h2 := isotropicDim_satakeStratumOfIsoSubspace W₂
  cases hs1 : satakeStratumOfIsoSubspace W₁ <;> cases hs2 : satakeStratumOfIsoSubspace W₂ <;>
    simp [hs1, hs2, SatakeCuspStratum.isotropicDim] at h1 h2 <;>
    change SatakeCuspStratum.closureRank _ ≤ SatakeCuspStratum.closureRank _ <;>
    simp [SatakeCuspStratum.closureRank] <;> omega
private theorem sp4_int_orbit_of_std {U W₁ W₂ : Submodule ℚ (SatakeIdx4 → ℚ)}
    (g₁ g₂ : SatakeSp4 ℤ)
    (h1 : (g₁.mapRingHom (Int.castRingHom ℚ)).mapSubmodule U = W₁)
    (h2 : (g₂.mapRingHom (Int.castRingHom ℚ)).mapSubmodule U = W₂) :
    ((g₂ * g₁⁻¹).mapRingHom (Int.castRingHom ℚ)).mapSubmodule W₁ = W₂ := by
  rw [← h1, ← SatakeSp4.mapSubmodule_mul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one, h2]
/-- **Satake--Baily--Borel Orbit Stratification Theorem**: two rational isotropic subspaces
$W_1, W_2 \subset \mathbb{Q}^4$ determine the same stratum of
$\mathcal{A}_2^* = \mathcal{A}_2 \sqcup \mathcal{A}_1 \sqcup \mathcal{A}_0$ if and only if they
lie in the same $\mathrm{Sp}_4(\mathbb{Z})$-orbit. -/
theorem same_stratum_iff_sp4_int_orbit (W₁ W₂ : SatakeIsoSubspace ℚ) :
    satakeStratumOfIsoSubspace W₁ = satakeStratumOfIsoSubspace W₂ ↔
      ∃ g : SatakeSp4 ℤ, (g.mapRingHom (Int.castRingHom ℚ)).mapSubmodule W₁.sub = W₂.sub := by
  constructor
  · intro hstr
    have hdim : Module.finrank ℚ W₁.sub = Module.finrank ℚ W₂.sub := by
      rw [← isotropicDim_satakeStratumOfIsoSubspace W₁,
        ← isotropicDim_satakeStratumOfIsoSubspace W₂, hstr]
    have hle : Module.finrank ℚ W₁.sub ≤ 2 := finrank_le_two_of_isSatakeIsotropic W₁.isotropic
    by_cases h0 : Module.finrank ℚ W₁.sub = 0
    · have hW1 : W₁.sub = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hW2 : W₂.sub = ⊥ := Submodule.finrank_eq_zero.mp (hdim ▸ h0)
      exact ⟨1, by rw [map_one, SatakeSp4.mapSubmodule_one, hW1, hW2]⟩
    · by_cases h1 : Module.finrank ℚ W₁.sub = 1
      · obtain ⟨g₁, hg₁⟩ := sp4_int_transitive_rat_isoLine ⟨W₁.sub, h1⟩
        obtain ⟨g₂, hg₂⟩ := sp4_int_transitive_rat_isoLine ⟨W₂.sub, hdim ▸ h1⟩
        exact ⟨g₂ * g₁⁻¹, sp4_int_orbit_of_std g₁ g₂ (congrArg SatakeIsoLine.sub hg₁)
          (congrArg SatakeIsoLine.sub hg₂)⟩
      · have h2 : Module.finrank ℚ W₁.sub = 2 := by omega
        obtain ⟨g₁, hg₁⟩ := sp4_int_transitive_rat_lagrangian ⟨W₁.sub, h2, W₁.isotropic⟩
        obtain ⟨g₂, hg₂⟩ := sp4_int_transitive_rat_lagrangian ⟨W₂.sub, hdim ▸ h2, W₂.isotropic⟩
        exact ⟨g₂ * g₁⁻¹, sp4_int_orbit_of_std g₁ g₂ (congrArg SatakeLagrangian.sub hg₁)
          (congrArg SatakeLagrangian.sub hg₂)⟩
  · rintro ⟨g, hg⟩; unfold satakeStratumOfIsoSubspace; rw [← hg, SatakeSp4.finrank_mapSubmodule]
end TransitivityAndStratification
end PaperLib.NumberTheory.Automorphic.SiegelThreefold
