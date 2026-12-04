module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic

/-!
# Eischen Boundary Cusp Restriction and Serre-Tate Faithfulness on Unitary Groups

This module formalizes the comparison between algebraic boundary Fourier-Jacobi expansions and
multivariate formal Serre-Tate power series along an ordinary boundary cusp stratum of a unitary
Shimura variety of signature `(r, s)` (`2 ≤ r`, `2 ≤ s`) at an odd prime `p ≥ 3` and prime-power
congruence level `p ^ m` (`1 ≤ m`), following H. Hida (2004, Ch. 8, Sec. 8.3), E. Eischen (2015,
*Trans. Amer. Math. Soc.* 368, Sec. 3, and *J. Number Theory* 147, Theorem 3.2), G. Faltings and
C.-L. Chai (1990, Ch. V, Theorem 1.5), and K.-W. Lan (2013, Theorem 5.2.7.14).
-/

@[expose] public section

namespace AlgebraicGeometry.AbelianVarieties.EischenCuspMatch

universe u v

-- Section 1: Unitary Signature Arithmetic & Cusp Exponent Matrix Equivalence

/-- Formal Serre-Tate deformation rank `r * s` for unitary signature `(r, s)`. -/
def serreTateRank (r s : ℕ) : ℕ := r * s
/-- Total abelian dimension `r + s` for unitary signature `(r, s)`. -/
def unitaryDim (r s : ℕ) : ℕ := r + s
/-- Unfolding rule for `serreTateRank`. -/
@[scoped simp] theorem serreTateRank_apply (r s : ℕ) : serreTateRank r s = r * s := rfl
/-- Non-degenerate signature `2 ≤ r` and `2 ≤ s` forces Serre-Tate rank at least `4`. -/
theorem four_le_serreTateRank {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) : 4 ≤ serreTateRank r s :=
  Nat.mul_le_mul hr hs
/-- Non-degenerate signature `2 ≤ r` and `2 ≤ s` forces unitary dimension at least `4`. -/
theorem four_le_unitaryDim {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) : 4 ≤ unitaryDim r s :=
  Nat.add_le_add hr hs
/-- Cardinality of `Fin r × Fin s` equals `serreTateRank r s`. -/
theorem card_cuspIndex (r s : ℕ) : Fintype.card (Fin r × Fin s) = serreTateRank r s := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, serreTateRank_apply]
private theorem distinct_diag_cuspIndex {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ((⟨0, by omega⟩ : Fin r), (⟨0, by omega⟩ : Fin s)) ≠
      ((⟨1, by omega⟩ : Fin r), (⟨1, by omega⟩ : Fin s)) :=
  fun h => Nat.zero_ne_one (congrArg (fun p : Fin r × Fin s => p.1.val) h)
private theorem distinct_offDiag_cuspIndex {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ((⟨0, by omega⟩ : Fin r), (⟨1, by omega⟩ : Fin s)) ≠
      ((⟨1, by omega⟩ : Fin r), (⟨0, by omega⟩ : Fin s)) :=
  fun h => Nat.zero_ne_one (congrArg (fun p : Fin r × Fin s => p.1.val) h)
/-- Prime-power modulus `p ^ m` is at least `3` whenever `3 ≤ p` and `1 ≤ m`. -/
theorem three_le_prime_pow {p m : ℕ} (hp3 : 3 ≤ p) (hm : 1 ≤ m) : 3 ≤ p ^ m := by
  have h1 : p ^ 1 ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  rw [pow_one] at h1
  exact le_trans hp3 h1
private theorem odd_prime_pow {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (m : ℕ) : Odd (p ^ m) :=
  Odd.pow (hp.odd_of_ne_two (by omega))
/-- Over any commutative ring `W`, the residue of `2` in `W ⧸ Ideal.span {(p : W) ^ m}` is a
unit whenever `p` is prime with `3 ≤ p`. -/
theorem two_isUnit_quotient_pm {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (m : ℕ)
    (W : Type u) [CommRing W] :
    IsUnit (Ideal.Quotient.mk (Ideal.span {((p : W) ^ m)}) 2) := by
  obtain ⟨k, hk⟩ := odd_prime_pow hp hp3 m
  let π := Ideal.Quotient.mk (Ideal.span {((p : W) ^ m)})
  have hcast : ((p : W) ^ m) = 2 * (k : W) + 1 := by
    have hnat : ((p ^ m : ℕ) : W) = ((2 * k + 1 : ℕ) : W) := congrArg Nat.cast hk
    push_cast at hnat
    exact hnat
  have hpm_zero : π (2 * (k : W) + 1) = 0 := by
    rw [← hcast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hmul : π 2 * π (-(k : W)) = 1 := by
    rw [← map_mul, show (2 : W) * (-(k : W)) = 1 - (2 * (k : W) + 1) by ring,
      map_sub, map_one, hpm_zero, sub_zero]
  exact ⟨⟨π 2, π (-(k : W)), hmul, mul_comm (π (-(k : W))) (π 2) ▸ hmul⟩, rfl⟩
/-- Additive equivalence between `(r × s)`-matrices of natural exponents and multi-indices. -/
noncomputable def cuspMatrixEquiv (r s : ℕ) :
    Matrix (Fin r) (Fin s) ℕ ≃+ ((Fin r × Fin s) →₀ ℕ) where
  toFun B := Finsupp.equivFunOnFinite.symm (fun ij => B ij.1 ij.2)
  invFun β := Matrix.of (fun i j => β (i, j))
  left_inv B := Matrix.ext fun i j => by simp
  right_inv β := Finsupp.ext fun ⟨i, j⟩ => by simp
  map_add' B₁ B₂ := Finsupp.ext fun ⟨i, j⟩ => by simp
/-- Entrywise evaluation of `cuspMatrixEquiv`. -/
@[scoped simp]
theorem cuspMatrixEquiv_apply {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℕ) (i : Fin r) (j : Fin s) :
    cuspMatrixEquiv r s B (i, j) = B i j := by
  change (Finsupp.equivFunOnFinite.symm (fun ij : Fin r × Fin s => B ij.1 ij.2)) (i, j) = B i j
  simp
/-- Total degree of `cuspMatrixEquiv r s B` equals the double sum of all entries of `B`. -/
theorem degree_cuspMatrixEquiv {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℕ) :
    (cuspMatrixEquiv r s B).degree = ∑ i : Fin r, ∑ j : Fin s, B i j := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [cuspMatrixEquiv_apply, smul_eq_mul, mul_one]
  · exact fun _ => zero_smul ℕ 1

-- Section 2: Formal Multiplicative Torus Units & Period-Lattice Transitions

/-- Formal multiplicative torus unit `1 + T_{a}` in `(MvPowerSeries (Fin r × Fin s) W)ˣ`. -/
noncomputable def torusUnit {r s : ℕ} {W : Type u} [CommRing W]
    (a : Fin r × Fin s) : (MvPowerSeries (Fin r × Fin s) W)ˣ where
  val := 1 + MvPowerSeries.X a
  inv := MvPowerSeries.invOfUnit (1 + MvPowerSeries.X a) 1
  val_inv := MvPowerSeries.mul_invOfUnit (1 + MvPowerSeries.X a) 1 (by simp)
  inv_val := MvPowerSeries.invOfUnit_mul (1 + MvPowerSeries.X a) 1 (by simp)
/-- Underlying formal power series of `torusUnit a`. -/
@[scoped simp] theorem coe_torusUnit {r s : ℕ} {W : Type u} [CommRing W] (a : Fin r × Fin s) :
    (torusUnit (W := W) a).val = 1 + MvPowerSeries.X a := rfl
/-- Multiplicative formal-torus character `∏ b, (1 + T_b)^{ℓ(b)}` attached to weight `ℓ`. -/
noncomputable def torusChar {r s : ℕ} {W : Type u} [CommRing W]
    (ℓ : (Fin r × Fin s) → ℤ) : (MvPowerSeries (Fin r × Fin s) W)ˣ :=
  ∏ b : Fin r × Fin s, torusUnit (W := W) b ^ ℓ b
/-- Multiplicativity of `torusChar` with respect to addition of lattice weights. -/
theorem torusChar_add {r s : ℕ} {W : Type u} [CommRing W] (ℓ₁ ℓ₂ : (Fin r × Fin s) → ℤ) :
    torusChar (W := W) (ℓ₁ + ℓ₂) = torusChar (W := W) ℓ₁ * torusChar (W := W) ℓ₂ := by
  unfold torusChar
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun b _ => zpow_add (torusUnit b) (ℓ₁ b) (ℓ₂ b)
/-- Every formal-torus character `torusChar ℓ` has constant coefficient `1`. -/
theorem constantCoeff_torusChar {r s : ℕ} {W : Type u} [CommRing W] (ℓ : (Fin r × Fin s) → ℤ) :
    MvPowerSeries.constantCoeff (torusChar (W := W) ℓ).val = 1 := by
  have hc : ∀ b : Fin r × Fin s,
      Units.map (MvPowerSeries.constantCoeff (σ := Fin r × Fin s) (R := W)).toMonoidHom
        (torusUnit b) = 1 := fun b => by
    apply Units.ext
    simp [coe_torusUnit]
  have hmap :
      Units.map (MvPowerSeries.constantCoeff (σ := Fin r × Fin s) (R := W)).toMonoidHom
        (torusChar ℓ) = 1 := by
    unfold torusChar
    rw [map_prod]
    refine Finset.prod_eq_one fun b _ => ?_
    rw [map_zpow, hc b, one_zpow]
  exact congrArg Units.val hmap
/-- Base change along `φ : W →+* W'` commutes with `torusChar`. -/
theorem map_torusChar {r s : ℕ} {W : Type u} {W' : Type v} [CommRing W] [CommRing W']
    (φ : W →+* W') (ℓ : (Fin r × Fin s) → ℤ) :
    MvPowerSeries.map φ (torusChar (W := W) ℓ).val = (torusChar (W := W') ℓ).val := by
  have hm : ∀ b : Fin r × Fin s,
      Units.map (MvPowerSeries.map φ).toMonoidHom (torusUnit (W := W) b) =
        torusUnit (W := W') b := fun b => by
    apply Units.ext
    change MvPowerSeries.map φ (1 + MvPowerSeries.X b) = 1 + MvPowerSeries.X b
    rw [map_add, map_one, MvPowerSeries.map_X]
  have hunit :
      Units.map (MvPowerSeries.map φ).toMonoidHom (torusChar (W := W) ℓ) =
        torusChar (W := W') ℓ := by
    unfold torusChar
    rw [map_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [map_zpow, hm b]
  exact congrArg Units.val hunit
/-- Centered formal-torus coordinate substitution `a ↦ (∏ b, (1 + T_b)^{L(a,b)}) - 1`. -/
noncomputable def latticeSubst {r s : ℕ} {W : Type u} [CommRing W]
    (L : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) (a : Fin r × Fin s) :
    MvPowerSeries (Fin r × Fin s) W := (torusChar (W := W) (fun b => L a b)).val - 1
/-- Formal substitutability of `latticeSubst L` in `MvPowerSeries (Fin r × Fin s) W`. -/
theorem hasSubst_latticeSubst {r s : ℕ} {W : Type u} [CommRing W]
    (L : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) :
    MvPowerSeries.HasSubst (latticeSubst (W := W) L) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun a => ?_
  unfold latticeSubst
  rw [map_sub, constantCoeff_torusChar, map_one, sub_self]
/-- `W`-algebra endomorphism on formal power series induced by period-lattice matrix `L`. -/
noncomputable def torusRestrict {r s : ℕ} {W : Type u} [CommRing W]
    (L : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) :
    MvPowerSeries (Fin r × Fin s) W →ₐ[W] MvPowerSeries (Fin r × Fin s) W :=
  MvPowerSeries.substAlgHom (hasSubst_latticeSubst (W := W) L)
/-- Evaluation of `torusRestrict L` on coordinate generator `X a`. -/
@[scoped simp] theorem torusRestrict_X {r s : ℕ} {W : Type u} [CommRing W]
    (L : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) (a : Fin r × Fin s) :
    torusRestrict L (MvPowerSeries.X a : MvPowerSeries (Fin r × Fin s) W) =
      latticeSubst (W := W) L a := MvPowerSeries.substAlgHom_X (hasSubst_latticeSubst L) a
private theorem torusChar_one_row {r s : ℕ} {W : Type u} [CommRing W] (a : Fin r × Fin s) :
    (torusChar (W := W) (fun b => (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) a b)).val =
      1 + MvPowerSeries.X a := by
  classical
  unfold torusChar
  rw [Finset.prod_eq_single a]
  · simp [coe_torusUnit]
  · intro b _ hba
    dsimp only
    rw [Matrix.one_apply_ne (Ne.symm hba), zpow_zero]
  · exact fun ha => absurd (Finset.mem_univ a) ha
private theorem latticeSubst_one {r s : ℕ} {W : Type u} [CommRing W] (a : Fin r × Fin s) :
    latticeSubst (W := W) (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) a =
      MvPowerSeries.X a := by
  unfold latticeSubst
  rw [torusChar_one_row, add_sub_cancel_left]
/-- For the identity lattice matrix `1`, `torusRestrict 1` is the identity map. -/
@[scoped simp] theorem torusRestrict_one {r s : ℕ} {W : Type u} [CommRing W]
    (f : MvPowerSeries (Fin r × Fin s) W) :
    torusRestrict (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) f = f := by
  unfold torusRestrict
  rw [MvPowerSeries.substAlgHom_apply, funext (latticeSubst_one (W := W))]
  exact congrFun MvPowerSeries.subst_self f
private theorem unit_zpow_sum {G ι : Type*} [CommGroup G] (s : Finset ι) (u : G) (f : ι → ℤ) :
    (∏ i ∈ s, u ^ f i) = u ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
private theorem prod_zpow_int {G ι : Type*} [CommGroup G] (s : Finset ι) (f : ι → G) (z : ℤ) :
    (∏ i ∈ s, f i) ^ z = ∏ i ∈ s, f i ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, mul_zpow, ih, Finset.prod_insert ha]
private theorem torusRestrict_latticeSubst {r s : ℕ} {W : Type u} [CommRing W]
    (L₁ L₂ : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) (a : Fin r × Fin s) :
    torusRestrict L₂ (latticeSubst (W := W) L₁ a) = latticeSubst (W := W) (L₁ * L₂) a := by
  have htunit : ∀ b : Fin r × Fin s,
      Units.map (torusRestrict (W := W) L₂).toRingHom.toMonoidHom (torusUnit b) =
        torusChar (fun c => L₂ b c) := fun b => by
    apply Units.ext
    change torusRestrict L₂ (1 + MvPowerSeries.X b) = (torusChar (W := W) (fun c => L₂ b c)).val
    rw [map_add, map_one, torusRestrict_X]
    unfold latticeSubst
    ring
  unfold latticeSubst
  rw [map_sub, map_one]
  congr 1
  have hunit :
      Units.map (torusRestrict (W := W) L₂).toRingHom.toMonoidHom
        (torusChar (fun b => L₁ a b)) = torusChar (fun c => (L₁ * L₂) a c) := by
    unfold torusChar
    rw [map_prod]
    simp only [map_zpow, htunit]
    unfold torusChar
    have hpow : ∀ b : Fin r × Fin s,
        (∏ c : Fin r × Fin s, torusUnit (W := W) c ^ L₂ b c) ^ L₁ a b =
          ∏ c : Fin r × Fin s, torusUnit (W := W) c ^ (L₁ a b * L₂ b c) := fun b => by
      rw [prod_zpow_int]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [← zpow_mul, mul_comm]
    simp_rw [hpow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [unit_zpow_sum]
    rfl
  exact congrArg Units.val hunit
/-- Functoriality of `torusRestrict`: applying `L₁` followed by `L₂` equals `L₁ * L₂`. -/
theorem torusRestrict_comp_apply {r s : ℕ} {W : Type u} [CommRing W]
    (L₁ L₂ : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) (f : MvPowerSeries (Fin r × Fin s) W) :
    torusRestrict L₂ (torusRestrict L₁ f) = torusRestrict (L₁ * L₂) f := by
  unfold torusRestrict
  rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_comp_subst_apply
      (hasSubst_latticeSubst L₁) (hasSubst_latticeSubst L₂) f]
  have hfun : (fun a => MvPowerSeries.subst (latticeSubst (W := W) L₂)
      (latticeSubst (W := W) L₁ a)) = latticeSubst (W := W) (L₁ * L₂) := by
    funext a
    rw [← MvPowerSeries.substAlgHom_apply (hasSubst_latticeSubst L₂)]
    exact torusRestrict_latticeSubst L₁ L₂ a
  rw [hfun]
/-- Base-change naturality of `torusRestrict L` along any ring homomorphism `φ : W →+* W'`. -/
theorem map_torusRestrict {r s : ℕ} {W : Type u} {W' : Type v} [CommRing W] [CommRing W']
    (φ : W →+* W') (L : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ)
    (f : MvPowerSeries (Fin r × Fin s) W) :
    MvPowerSeries.map φ (torusRestrict L f) = torusRestrict L (MvPowerSeries.map φ f) := by
  unfold torusRestrict
  rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.map_subst (hasSubst_latticeSubst L)]
  have hfun : (fun a => (latticeSubst (W := W) L a).map φ) = latticeSubst (W := W') L := by
    funext a
    unfold latticeSubst
    rw [map_sub, map_one, map_torusChar]
  rw [hfun]
/-- Exact `W`-algebra equivalence on `MvPowerSeries (Fin r × Fin s) W` attached to `g ∈ GL(Fin r
× Fin s, ℤ)`. -/
noncomputable def torusEquiv {r s : ℕ} {W : Type u} [CommRing W]
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ) :
    MvPowerSeries (Fin r × Fin s) W ≃ₐ[W] MvPowerSeries (Fin r × Fin s) W :=
  AlgEquiv.ofAlgHom (torusRestrict g.val) (torusRestrict (g⁻¹).val)
    (AlgHom.ext fun f => by
      rw [AlgHom.comp_apply, AlgHom.id_apply, torusRestrict_comp_apply, Units.inv_mul,
        torusRestrict_one])
    (AlgHom.ext fun f => by
      rw [AlgHom.comp_apply, AlgHom.id_apply, torusRestrict_comp_apply, Units.mul_inv,
        torusRestrict_one])
/-- Forward evaluation of `torusEquiv g`. -/
@[scoped simp] theorem torusEquiv_apply {r s : ℕ} {W : Type u} [CommRing W]
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ) (f : MvPowerSeries (Fin r × Fin s) W) :
    torusEquiv g f = torusRestrict g.val f := rfl
/-- Kronecker-product period-lattice isomorphism in `GL(Fin r × Fin s, ℤ)` induced by `(P, Q) ∈
GL(Fin r, ℤ) × GL(Fin s, ℤ)`. -/
def unitaryLattice {r s : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin r) ℤ) (Q : Matrix.GeneralLinearGroup (Fin s) ℤ) :
    Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ where
  val := Matrix.kroneckerMap (· * ·) P.val Q.val
  inv := Matrix.kroneckerMap (· * ·) (P⁻¹).val (Q⁻¹).val
  val_inv := by
    rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Units.mul_inv, Matrix.one_kronecker_one]
  inv_val := by
    rw [← Matrix.mul_kronecker_mul, Units.inv_mul, Units.inv_mul, Matrix.one_kronecker_one]
/-- Multiplicativity of `unitaryLattice` in both unitary factors. -/
theorem unitaryLattice_mul {r s : ℕ} (P₁ P₂ : Matrix.GeneralLinearGroup (Fin r) ℤ)
    (Q₁ Q₂ : Matrix.GeneralLinearGroup (Fin s) ℤ) :
    unitaryLattice (P₁ * P₂) (Q₁ * Q₂) = unitaryLattice P₁ Q₁ * unitaryLattice P₂ Q₂ := by
  apply Units.ext
  exact Matrix.mul_kronecker_mul P₁.val P₂.val Q₁.val Q₂.val

-- Section 3: Algebraic Fourier-Jacobi Restriction & Binomial Taylor Formula

/-- Unipotent centering `W`-algebra automorphism of `MvPolynomial (Fin r × Fin s) W` sending
`q_{a} ↦ 1 + u_{a}` with inverse `u_{a} ↦ q_{a} - 1`. -/
noncomputable def centerPoly {r s : ℕ} {W : Type u} [CommRing W] :
    MvPolynomial (Fin r × Fin s) W ≃ₐ[W] MvPolynomial (Fin r × Fin s) W := AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun a => (1 : MvPolynomial (Fin r × Fin s) W) + MvPolynomial.X a))
    (MvPolynomial.aeval (fun a => (MvPolynomial.X a : MvPolynomial (Fin r × Fin s) W) - 1))
    (MvPolynomial.algHom_ext fun a => by simp)
    (MvPolynomial.algHom_ext fun a => by simp)
/-- Action of `centerPoly` on coordinate variable `X a`. -/
@[scoped simp] theorem centerPoly_X {r s : ℕ} {W : Type u} [CommRing W] (a : Fin r × Fin s) :
    centerPoly (MvPolynomial.X a : MvPolynomial (Fin r × Fin s) W) = 1 + MvPolynomial.X a := by
  simp [centerPoly]
/-- Base-change compatibility of `centerPoly` along any ring homomorphism `φ : W →+* W'`. -/
theorem map_centerPoly {r s : ℕ} {W : Type u} {W' : Type v} [CommRing W] [CommRing W']
    (φ : W →+* W') (P : MvPolynomial (Fin r × Fin s) W) :
    MvPolynomial.map φ (centerPoly P) = centerPoly (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [centerPoly]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.map_X, centerPoly_X,
      centerPoly_X, map_add, map_one, MvPolynomial.map_X]
/-- Concrete `W`-algebra restriction homomorphism sending an algebraic boundary Fourier-Jacobi
expansion `∑_β a_β q^β` to its `(r × s)`-variable formal Serre-Tate expansion along `L`. -/
noncomputable def cuspRestrict {r s : ℕ} {W : Type u} [CommRing W]
    (L : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) :
    MvPolynomial (Fin r × Fin s) W →ₐ[W] MvPowerSeries (Fin r × Fin s) W :=
  MvPolynomial.aeval (fun a : Fin r × Fin s => (torusChar (W := W) (fun b => L a b)).val)
/-- Evaluation of `cuspRestrict L` on a single boundary `q`-variable `X a`. -/
@[scoped simp] theorem cuspRestrict_X {r s : ℕ} {W : Type u} [CommRing W]
    (L : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) (a : Fin r × Fin s) :
    cuspRestrict L (MvPolynomial.X a : MvPolynomial (Fin r × Fin s) W) =
      (torusChar (W := W) (fun b => L a b)).val := by
  simp [cuspRestrict]
/-- Factorization of `cuspRestrict L` through `centerPoly` and `torusRestrict L`. -/
theorem cuspRestrict_eq_torusRestrict_centerPoly {r s : ℕ} {W : Type u} [CommRing W]
    (L : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) (P : MvPolynomial (Fin r × Fin s) W) :
    cuspRestrict L P = torusRestrict L ((centerPoly P : MvPolynomial (Fin r × Fin s) W) :
        MvPowerSeries (Fin r × Fin s) W) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [cuspRestrict, centerPoly, torusRestrict, MvPowerSeries.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, MvPolynomial.coe_mul, map_mul, hp, cuspRestrict_X,
      centerPoly_X, MvPolynomial.coe_add, MvPolynomial.coe_one, MvPolynomial.coe_X,
      map_add, map_one, torusRestrict_X]
    unfold latticeSubst
    ring
/-- Base-change compatibility of `cuspRestrict L` along any ring homomorphism `φ : W →+* W'`. -/
theorem map_cuspRestrict {r s : ℕ} {W : Type u} {W' : Type v} [CommRing W] [CommRing W']
    (φ : W →+* W') (L : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ)
    (P : MvPolynomial (Fin r × Fin s) W) :
    MvPowerSeries.map φ (cuspRestrict L P) = cuspRestrict L (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [cuspRestrict, MvPowerSeries.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, map_mul,
      hp, cuspRestrict_X, cuspRestrict_X, map_torusChar]
/-- Multivariate binomial transition entry `∏_{a} Nat.choose (β a) (α a)`. -/
def binomialEntry {r s : ℕ} (β α : (Fin r × Fin s) →₀ ℕ) : ℕ :=
  ∏ a : Fin r × Fin s, Nat.choose (β a) (α a)
/-- Diagonal entries of `binomialEntry` equal `1`. -/
@[scoped simp]
theorem binomialEntry_self {r s : ℕ} (β : (Fin r × Fin s) →₀ ℕ) : binomialEntry β β = 1 :=
  Finset.prod_eq_one fun a _ => Nat.choose_self (β a)
/-- Upper-triangular vanishing of `binomialEntry β α` whenever `¬ (α ≤ β)`. -/
theorem binomialEntry_eq_zero_of_not_le {r s : ℕ}
    {β α : (Fin r × Fin s) →₀ ℕ} (h : ¬ α ≤ β) : binomialEntry β α = 0 := by
  classical
  have hex : ∃ a : Fin r × Fin s, β a < α a := by
    by_contra hall
    push Not at hall
    exact h hall
  obtain ⟨a, ha⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ a) (Nat.choose_eq_zero_of_lt ha)
private theorem coeff_prod_one_add_X_pow {σ W : Type*} [CommRing W] [DecidableEq σ]
    (s : Finset σ) (β α : σ →₀ ℕ) :
    (∏ a ∈ s, (1 + MvPolynomial.X a : MvPolynomial σ W) ^ β a).coeff α =
      if α.support ⊆ s then ∏ a ∈ s, (Nat.choose (β a) (α a) : W) else 0 := by
  induction s using Finset.induction_on generalizing α with
  | empty =>
    simp only [Finset.prod_empty, Finset.subset_empty, Finsupp.support_eq_empty,
      MvPolynomial.coeff_one]
    by_cases hα : α = 0
    · subst hα
      simp
    · rw [ite_eq_right_iff.mpr fun h => absurd h.symm hα,
        ite_eq_right_iff.mpr fun h => absurd h hα]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, add_comm (1 : MvPolynomial σ W), add_pow]
    simp only [one_pow, mul_one, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hterm : ∀ k ∈ Finset.range (β a + 1),
        (((MvPolynomial.X a ^ k * (Nat.choose (β a) k : MvPolynomial σ W)) *
            ∏ x ∈ t, (1 + MvPolynomial.X x) ^ β x).coeff α) =
          if k = α a ∧ α.support ⊆ insert a t then
            (Nat.choose (β a) k : W) * ∏ x ∈ t, (Nat.choose (β x) (α x) : W)
          else 0 := by
      intro k _
      have hmon : (MvPolynomial.X a ^ k * (Nat.choose (β a) k : MvPolynomial σ W)) =
          MvPolynomial.monomial (Finsupp.single a k) (Nat.choose (β a) k : W) := by
        rw [mul_comm, ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, MvPolynomial.coeff_monomial_mul']
      split_ifs with hle hcond hcond2
      · rw [ih (α - Finsupp.single a k)]
        have hsupp : (α - Finsupp.single a k).support ⊆ t := fun b hb => by
          rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hb
          by_cases hba : b = a
          · subst hba
            rw [Finsupp.single_eq_same, hcond.1, Nat.sub_self] at hb
            exact absurd rfl hb
          · rw [Finsupp.single_eq_of_ne hba, Nat.sub_zero] at hb
            exact Finset.mem_of_mem_insert_of_ne (hcond.2 (Finsupp.mem_support_iff.mpr hb)) hba
        rw [ite_eq_left_iff.mpr fun hn => absurd hsupp hn]
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxa : x ≠ a := fun h => ha (h ▸ hx)
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxa, Nat.sub_zero]
      · rw [ih (α - Finsupp.single a k)]
        split_ifs with hsupp
        · exfalso
          apply hcond
          refine ⟨?_, fun b hb => ?_⟩
          · have h1 : k ≤ α a := by simpa using hle a
            have hnot : a ∉ (α - Finsupp.single a k).support := fun hm => ha (hsupp hm)
            rw [Finsupp.mem_support_iff, not_not, Finsupp.tsub_apply,
              Finsupp.single_eq_same] at hnot
            omega
          · by_cases hba : b = a
            · subst hba
              exact Finset.mem_insert_self b t
            · rw [Finsupp.mem_support_iff] at hb
              refine Finset.mem_insert_of_mem (hsupp (Finsupp.mem_support_iff.mpr ?_))
              rwa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hba, Nat.sub_zero]
        · exact mul_zero _
      · exfalso
        apply hle
        intro b
        by_cases hba : b = a
        · subst hba
          rw [Finsupp.single_eq_same, hcond2.1]
        · rw [Finsupp.single_eq_of_ne hba]
          exact Nat.zero_le _
      · rfl
    rw [Finset.sum_congr rfl hterm]
    by_cases hall : α.support ⊆ insert a t
    · rw [ite_eq_left_iff.mpr fun hn => absurd hall hn, Finset.prod_insert ha]
      by_cases hle : α a < β a + 1
      · rw [Finset.sum_eq_single (α a)]
        · exact ite_eq_left_iff.mpr fun hn => absurd ⟨rfl, hall⟩ hn
        · exact fun k _ hk => ite_eq_right_iff.mpr fun h => absurd h.1 hk
        · exact fun hm => absurd (Finset.mem_range.mpr hle) hm
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
        exact Finset.sum_eq_zero fun k hk => ite_eq_right_iff.mpr fun h => by
          have hklt := Finset.mem_range.mp hk
          omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h hall]
      exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun h => absurd h.2 hall
/-- Exact Serre-Tate Taylor coefficient formula for an unshifted cusp monomial `c * q^β` under
`cuspRestrict 1`: the `α`-th coefficient equals `c * binomialEntry β α`. -/
theorem coeff_cuspRestrict_one_monomial {r s : ℕ} {W : Type u} [CommRing W]
    (β α : (Fin r × Fin s) →₀ ℕ) (c : W) :
    MvPowerSeries.coeff α
      (cuspRestrict (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ)
        (MvPolynomial.monomial β c)) = c * (binomialEntry β α : W) := by
  rw [cuspRestrict_eq_torusRestrict_centerPoly, torusRestrict_one, MvPolynomial.coeff_coe]
  have hcp : centerPoly (MvPolynomial.monomial β c : MvPolynomial (Fin r × Fin s) W) =
      MvPolynomial.C c * ∏ a : Fin r × Fin s, (1 + MvPolynomial.X a) ^ β a := by
    unfold centerPoly
    simp only [AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    congr 1
    exact Finsupp.prod_fintype _ _ fun _ => pow_zero _
  rw [hcp, MvPolynomial.coeff_C_mul, coeff_prod_one_add_X_pow,
    ite_eq_left_iff.mpr fun hn => absurd (Finset.subset_univ _) hn]
  unfold binomialEntry
  rw [Nat.cast_prod]
/-- Diagonal unit property and upper-triangular support of `cuspRestrict 1` on cusp monomials. -/
theorem coeff_cuspRestrict_one_monomial_diag {r s : ℕ} {W : Type u} [CommRing W]
    (β : (Fin r × Fin s) →₀ ℕ) (c : W) :
    MvPowerSeries.coeff β
        (cuspRestrict (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ)
          (MvPolynomial.monomial β c)) = c ∧ ∀ α : (Fin r × Fin s) →₀ ℕ, ¬ α ≤ β →
        MvPowerSeries.coeff α
          (cuspRestrict (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ)
            (MvPolynomial.monomial β c)) = 0 := by
  refine ⟨?_, fun α h => ?_⟩
  · rw [coeff_cuspRestrict_one_monomial, binomialEntry_self, Nat.cast_one, mul_one]
  · rw [coeff_cuspRestrict_one_monomial, binomialEntry_eq_zero_of_not_le h,
      Nat.cast_zero, mul_zero]

-- Section 4: Boundary Euler Derivations & Katz-Serre-Tate Torus Derivations

/-- Invariant boundary cusp Euler derivation `q_{a} ∂ / ∂ q_{a}` on `MvPolynomial`. -/
noncomputable def cuspDeriv {r s : ℕ} {W : Type u} [CommRing W] (a : Fin r × Fin s) :
    Derivation W (MvPolynomial (Fin r × Fin s) W) (MvPolynomial (Fin r × Fin s) W) :=
  (MvPolynomial.X a : MvPolynomial (Fin r × Fin s) W) • MvPolynomial.pderiv a
/-- Invariant Katz-Serre-Tate formal-torus derivation `(1 + T_{b}) ∂ / ∂ T_{b}`. -/
noncomputable def katzDeriv {r s : ℕ} {W : Type u} [CommRing W] (b : Fin r × Fin s) :
    Derivation W (MvPowerSeries (Fin r × Fin s) W) (MvPowerSeries (Fin r × Fin s) W) :=
  ((1 : MvPowerSeries (Fin r × Fin s) W) + MvPowerSeries.X b) • MvPowerSeries.pderiv b
/-- Eigenvalue action of `cuspDeriv a` on a Fourier-Jacobi cusp monomial `c * q^β`. -/
theorem cuspDeriv_monomial {r s : ℕ} {W : Type u} [CommRing W]
    (a : Fin r × Fin s) (β : (Fin r × Fin s) →₀ ℕ) (c : W) :
    cuspDeriv a (MvPolynomial.monomial β c) = MvPolynomial.monomial β ((β a : W) * c) := by
  classical
  change (MvPolynomial.X a : MvPolynomial (Fin r × Fin s) W) *
    MvPolynomial.pderiv a (MvPolynomial.monomial β c) = _
  rw [MvPolynomial.pderiv_monomial]
  by_cases hβ : β a = 0
  · simp [hβ]
  · have hle : Finsupp.single a 1 ≤ β := fun x => by
      by_cases hxa : x = a
      · subst hxa
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hxa]
        exact Nat.zero_le _
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_tsub_cancel_of_le hle,
      one_mul, mul_comm]
/-- Pairwise commutativity of the boundary cusp Euler derivations. -/
theorem cuspDeriv_commute {r s : ℕ} {W : Type u} [CommRing W]
    (a b : Fin r × Fin s) (P : MvPolynomial (Fin r × Fin s) W) :
    cuspDeriv a (cuspDeriv b P) = cuspDeriv b (cuspDeriv a P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [cuspDeriv_monomial, cuspDeriv_monomial, cuspDeriv_monomial, cuspDeriv_monomial]
    congr 1
    ring
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
private theorem derivation_nat_pow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (x : A) (c : R) (hx : D x = c • x) (n : ℕ) :
    D (x ^ n) = ((n : R) * c) • (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D.leibniz, ih, hx, smul_eq_mul, smul_eq_mul,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    push_cast
    ring
private theorem derivation_unit_zpow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (u : Aˣ) (c : R) (hu : D u.val = c • u.val) (z : ℤ) :
    D (u ^ z).val = ((z : R) * c) • (u ^ z).val := by
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    simpa using derivation_nat_pow D u.val c hu n
  | negSucc n =>
    have hinv : D (u⁻¹).val = (-c) • (u⁻¹).val := by
      have h1 : D (u.val * (u⁻¹).val) = 0 := by rw [Units.mul_inv, D.map_one_eq_zero]
      rw [D.leibniz, hu, smul_eq_mul, smul_eq_mul, Algebra.smul_def] at h1
      have h2 := congrArg (fun x => (u⁻¹).val * x) h1
      simp only [mul_zero, mul_add, ← mul_assoc, Units.inv_mul, one_mul] at h2
      have h3 : (u⁻¹).val * (u⁻¹).val * algebraMap R A c * u.val =
          algebraMap R A c * (u⁻¹).val := by
        rw [show (u⁻¹).val * (u⁻¹).val * algebraMap R A c * u.val =
          algebraMap R A c * (u⁻¹).val * (u.val * (u⁻¹).val) by ring, Units.mul_inv, mul_one]
      rw [h3] at h2
      rw [Algebra.smul_def, map_neg]
      linear_combination h2
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val,
      derivation_nat_pow D (u⁻¹).val (-c) hinv (n + 1), Algebra.smul_def, Algebra.smul_def]
    push_cast
    ring
private theorem derivation_finset_prod_eigen {R A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) (s : Finset ι) (f : ι → A) (w : ι → R)
    (hf : ∀ i ∈ s, D (f i) = w i • f i) :
    D (∏ i ∈ s, f i) = (∑ i ∈ s, w i) • (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, D.leibniz,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      hf a (Finset.mem_insert_self a t), smul_eq_mul, smul_eq_mul,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_add]
    ring
private theorem units_val_prod {M ι : Type*} [CommMonoid M] (s : Finset ι) (f : ι → Mˣ) :
    (∏ i ∈ s, f i).val = ∏ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Units.val_mul, ih, Finset.prod_insert ha]
/-- Eigenvalue action of `katzDeriv b` on any formal-torus character `torusChar ℓ`. -/
theorem katzDeriv_torusChar {r s : ℕ} {W : Type u} [CommRing W]
    (b : Fin r × Fin s) (ℓ : (Fin r × Fin s) → ℤ) :
    katzDeriv b (torusChar (W := W) ℓ).val = (ℓ b : W) • (torusChar (W := W) ℓ).val := by
  classical
  unfold torusChar
  rw [units_val_prod]
  let w : Fin r × Fin s → W := fun c => if c = b then (ℓ c : W) else 0
  have heigen : ∀ c ∈ (Finset.univ : Finset (Fin r × Fin s)),
      katzDeriv b (torusUnit (W := W) c ^ ℓ c).val =
        w c • (torusUnit (W := W) c ^ ℓ c).val := by
    intro c _
    by_cases hcb : c = b
    · subst hcb
      have h1 : katzDeriv c (torusUnit (W := W) c).val =
          (1 : W) • (torusUnit (W := W) c).val := by
        rw [one_smul]
        change ((1 : MvPowerSeries (Fin r × Fin s) W) + MvPowerSeries.X c) *
          MvPowerSeries.pderiv c (1 + MvPowerSeries.X c) = 1 + MvPowerSeries.X c
        rw [map_add, MvPowerSeries.pderiv_one, MvPowerSeries.pderiv_X_self, zero_add, mul_one]
      rw [derivation_unit_zpow (katzDeriv c) (torusUnit c) (1 : W) h1 (ℓ c)]
      simp [w]
    · have h0 : katzDeriv b (torusUnit (W := W) c).val =
          (0 : W) • (torusUnit (W := W) c).val := by
        rw [zero_smul]
        change ((1 : MvPowerSeries (Fin r × Fin s) W) + MvPowerSeries.X b) *
          MvPowerSeries.pderiv b (1 + MvPowerSeries.X c) = 0
        rw [map_add, MvPowerSeries.pderiv_one, MvPowerSeries.pderiv_X_of_ne hcb,
          add_zero, mul_zero]
      rw [derivation_unit_zpow (katzDeriv b) (torusUnit c) (0 : W) h0 (ℓ c)]
      simp [w, hcb]
  rw [derivation_finset_prod_eigen (katzDeriv b) Finset.univ _ w heigen]
  have hsum : (∑ c : Fin r × Fin s, w c) = (ℓ b : W) := by simp [w]
  rw [hsum]
/-- Eischen intertwining formula (Trans. Amer. Math. Soc. 368, Section 3): `katzDeriv b`
intertwines `cuspRestrict L` with `∑_{a} L(a, b) • cuspDeriv a`. -/
theorem katzDeriv_cuspRestrict {r s : ℕ} {W : Type u} [CommRing W]
    (L : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ)
    (b : Fin r × Fin s) (P : MvPolynomial (Fin r × Fin s) W) :
    katzDeriv b (cuspRestrict L P) =
      ∑ a : Fin r × Fin s, (L a b : W) • cuspRestrict L (cuspDeriv a P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : cuspRestrict L (MvPolynomial.C c : MvPolynomial (Fin r × Fin s) W) =
        MvPowerSeries.C c := by simp [cuspRestrict, MvPowerSeries.algebraMap_apply]
    have hkc : katzDeriv b (MvPowerSeries.C c : MvPowerSeries (Fin r × Fin s) W) = 0 := by
      change ((1 : MvPowerSeries (Fin r × Fin s) W) + MvPowerSeries.X b) *
        MvPowerSeries.pderiv b (MvPowerSeries.C c) = 0
      rw [MvPowerSeries.pderiv_C, mul_zero]
    rw [hc, hkc]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hcd : cuspDeriv a (MvPolynomial.C c : MvPolynomial (Fin r × Fin s) W) = 0 := by
      change (MvPolynomial.X a : MvPolynomial (Fin r × Fin s) W) *
        MvPolynomial.pderiv a (MvPolynomial.C c) = 0
      rw [MvPolynomial.pderiv_C, mul_zero]
    rw [hcd, map_zero, smul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_add, map_add, smul_add]
  | mul_X p a₀ hp =>
    classical
    rw [map_mul, (katzDeriv b).leibniz, hp, cuspRestrict_X, katzDeriv_torusChar]
    have hderivX : ∀ a : Fin r × Fin s, cuspDeriv a (p * MvPolynomial.X a₀) =
          p * cuspDeriv a (MvPolynomial.X a₀) + MvPolynomial.X a₀ * cuspDeriv a p :=
      fun a => (cuspDeriv a).leibniz p (MvPolynomial.X a₀)
    simp_rw [hderivX, map_add, map_mul, smul_add]
    rw [Finset.sum_add_distrib]
    have hfirst :
        (∑ a : Fin r × Fin s,
          (L a b : W) • (cuspRestrict L p * cuspRestrict L (cuspDeriv a (MvPolynomial.X a₀)))) =
          cuspRestrict L p * ((L a₀ b : W) • (torusChar (W := W) (fun c => L a₀ c)).val) := by
      rw [Finset.sum_eq_single a₀]
      · have hself : cuspDeriv a₀ (MvPolynomial.X a₀ : MvPolynomial (Fin r × Fin s) W) =
            MvPolynomial.X a₀ := by
          change MvPolynomial.X a₀ * MvPolynomial.pderiv a₀ (MvPolynomial.X a₀) = _
          rw [MvPolynomial.pderiv_X_self, mul_one]
        rw [hself, cuspRestrict_X, mul_smul_comm]
      · intro a _ ha
        have hne : cuspDeriv a (MvPolynomial.X a₀ : MvPolynomial (Fin r × Fin s) W) = 0 := by
          change MvPolynomial.X a * MvPolynomial.pderiv a (MvPolynomial.X a₀) = 0
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm ha), mul_zero]
        rw [hne, map_zero, mul_zero, smul_zero]
      · exact fun hm => absurd (Finset.mem_univ a₀) hm
    have hsecond :
        (∑ a : Fin r × Fin s,
          (L a b : W) • (cuspRestrict L (MvPolynomial.X a₀) * cuspRestrict L (cuspDeriv a p))) =
          (torusChar (W := W) (fun c => L a₀ c)).val *
            ∑ a : Fin r × Fin s, (L a b : W) • cuspRestrict L (cuspDeriv a p) := by
      rw [cuspRestrict_X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => (mul_smul_comm _ _ _).symm
    rw [hfirst, hsecond]
    simp only [smul_eq_mul]
/-- Unipotent intertwining specialization: for `L = 1`, `katzDeriv b` intertwines `cuspRestrict
1` directly with `cuspDeriv b`. -/
theorem katzDeriv_cuspRestrict_one {r s : ℕ} {W : Type u} [CommRing W]
    (b : Fin r × Fin s) (P : MvPolynomial (Fin r × Fin s) W) :
    katzDeriv b (cuspRestrict (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) P) =
      cuspRestrict (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) (cuspDeriv b P) := by
  classical
  rw [katzDeriv_cuspRestrict, Finset.sum_eq_single b]
  · simp
  · intro a _ hab
    rw [Matrix.one_apply_ne hab, Int.cast_zero, zero_smul]
  · exact fun hm => absurd (Finset.mem_univ b) hm

-- Section 5: Mod-p^m Faithfulness Principle, Subring Descent & Period Scaling

/-- Full formal power series ideal-membership faithfulness under any `g ∈ GL(Fin r × Fin s, ℤ)`. -/
theorem torusEquiv_coeff_mem_ideal_iff {r s : ℕ} {W : Type u} [CommRing W]
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ)
    (I : Ideal W) (f : MvPowerSeries (Fin r × Fin s) W) :
    (∀ β : (Fin r × Fin s) →₀ ℕ, MvPowerSeries.coeff β f ∈ I) ↔
      (∀ α : (Fin r × Fin s) →₀ ℕ, MvPowerSeries.coeff α (torusEquiv g f) ∈ I) := by
  let π := Ideal.Quotient.mk I
  have hzero : ∀ h : MvPowerSeries (Fin r × Fin s) W,
      (∀ d, MvPowerSeries.coeff d h ∈ I) ↔ MvPowerSeries.map π h = 0 := fun h => by
    rw [MvPowerSeries.eq_zero_iff_forall_coeff_zero]
    refine ⟨fun hd d => ?_, fun hd d => ?_⟩
    · rw [MvPowerSeries.coeff_map]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hd d)
    · have h1 := hd d
      rw [MvPowerSeries.coeff_map] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  rw [hzero f, hzero (torusEquiv g f), torusEquiv_apply, map_torusRestrict, ← torusEquiv_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => (torusEquiv g).map_eq_zero_iff.mp h⟩
/-- Ideal-membership faithfulness for algebraic boundary Fourier-Jacobi expansions (Eischen, J.
Number Theory 147, Theorem 3.2, general ideal form). -/
theorem cuspRestrict_coeff_mem_ideal_iff {r s : ℕ} {W : Type u} [CommRing W]
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ)
    (I : Ideal W) (P : MvPolynomial (Fin r × Fin s) W) :
    (∀ β : (Fin r × Fin s) →₀ ℕ, P.coeff β ∈ I) ↔
      (∀ α : (Fin r × Fin s) →₀ ℕ, MvPowerSeries.coeff α (cuspRestrict g.val P) ∈ I) := by
  rw [cuspRestrict_eq_torusRestrict_centerPoly, ← torusEquiv_apply,
    ← torusEquiv_coeff_mem_ideal_iff g I]
  simp_rw [MvPolynomial.coeff_coe]
  let π := Ideal.Quotient.mk I
  have hpoly : ∀ Q : MvPolynomial (Fin r × Fin s) W,
      (∀ β, Q.coeff β ∈ I) ↔ MvPolynomial.map π Q = 0 := fun Q => by
    rw [MvPolynomial.ext_iff]
    refine ⟨fun h β => ?_, fun h β => ?_⟩
    · rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h β)
    · have hβ := h β
      rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hβ
      exact Ideal.Quotient.eq_zero_iff_mem.mp hβ
  rw [hpoly P, hpoly (centerPoly P), map_centerPoly]
  exact ⟨fun h => by rw [h, map_zero], fun h => centerPoly.map_eq_zero_iff.mp h⟩
/-- Injectivity of `cuspRestrict g.val` over any commutative ring `W`. -/
theorem cuspRestrict_injective {r s : ℕ} {W : Type u} [CommRing W]
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ) :
    Function.Injective (cuspRestrict (W := W) g.val) := by
  intro P₁ P₂ h
  have hbot : ∀ α : (Fin r × Fin s) →₀ ℕ,
      MvPowerSeries.coeff α (cuspRestrict g.val (P₁ - P₂)) ∈ (⊥ : Ideal W) := fun α => by
    rw [map_sub, h, sub_self, MvPowerSeries.coeff_zero]
    exact Submodule.zero_mem ⊥
  have hcoeff := (cuspRestrict_coeff_mem_ideal_iff g (⊥ : Ideal W) (P₁ - P₂)).mpr hbot
  apply sub_eq_zero.mp
  ext β
  exact Ideal.mem_bot.mp (hcoeff β)
private theorem cuspRestrict_dvd_iff {r s : ℕ} {W : Type u} [CommRing W]
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ)
    (d : W) (P : MvPolynomial (Fin r × Fin s) W) :
    (∀ β : (Fin r × Fin s) →₀ ℕ, d ∣ P.coeff β) ↔
      (∀ α : (Fin r × Fin s) →₀ ℕ, d ∣ MvPowerSeries.coeff α (cuspRestrict g.val P)) := by
  simpa only [Ideal.mem_span_singleton] using
    cuspRestrict_coeff_mem_ideal_iff g (Ideal.span {d}) P
/-- Eischen's ordinary mod-`p ^ m` cusp-to-Serre-Tate matching principle for unitary signature
`(r, s)` (`2 ≤ r`, `2 ≤ s`) at an odd prime `p ≥ 3` and level `1 ≤ m` (J. Number Theory 147,
Theorem 3.2; Hida Ch. 8 Section 8.3). -/
theorem eischen_ordinary_cusp_match {r s p m : ℕ} {W : Type u} [CommRing W]
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m)
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ) (P : MvPolynomial (Fin r × Fin s) W) :
    4 ≤ Fintype.card (Fin r × Fin s) ∧ Odd (p ^ m) ∧ 3 ≤ p ^ m ∧
      ((∀ β : (Fin r × Fin s) →₀ ℕ, ((p : W) ^ m) ∣ P.coeff β) ↔ (∀ α : (Fin r × Fin s) →₀ ℕ,
          ((p : W) ^ m) ∣ MvPowerSeries.coeff α (cuspRestrict g.val P))) :=
  ⟨(card_cuspIndex r s).symm ▸ four_le_serreTateRank hr hs, odd_prime_pow hp hp3 m,
    three_le_prime_pow hp3 hm, cuspRestrict_dvd_iff g ((p : W) ^ m) P⟩
/-- Congruence-preservation corollary along an ordinary unitary cusp modulo `p ^ m`. -/
theorem eischen_cusp_congruence_iff {r s : ℕ} {W : Type u} [CommRing W]
    (p m : ℕ) (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ)
    (P₁ P₂ : MvPolynomial (Fin r × Fin s) W) :
    (∀ β : (Fin r × Fin s) →₀ ℕ, ((p : W) ^ m) ∣ (P₁.coeff β - P₂.coeff β)) ↔
      (∀ α : (Fin r × Fin s) →₀ ℕ, ((p : W) ^ m) ∣
          (MvPowerSeries.coeff α (cuspRestrict g.val P₁) -
            MvPowerSeries.coeff α (cuspRestrict g.val P₂))) := by
  simpa only [MvPolynomial.coeff_sub, map_sub] using
    cuspRestrict_dvd_iff g ((p : W) ^ m) (P₁ - P₂)
/-- Odd-prime half-trace mod-`p ^ m` faithfulness: since `2` is invertible modulo `p ^ m` for
`p` prime with `3 ≤ p`, mod-`p ^ m` vanishing of `2 * P.coeff β` for all `β` is equivalent to
mod-`p ^ m` vanishing of `cuspRestrict g.val P`. -/
theorem odd_prime_double_cusp_vanishing_iff {r s p : ℕ} {W : Type u} [CommRing W]
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (m : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ) (P : MvPolynomial (Fin r × Fin s) W) :
    (∀ β : (Fin r × Fin s) →₀ ℕ, ((p : W) ^ m) ∣ (2 * P.coeff β)) ↔ (∀ α : (Fin r × Fin s) →₀ ℕ,
        ((p : W) ^ m) ∣ MvPowerSeries.coeff α (cuspRestrict g.val P)) := by
  rw [← cuspRestrict_dvd_iff g ((p : W) ^ m) P]
  let I : Ideal W := Ideal.span {((p : W) ^ m)}
  let π := Ideal.Quotient.mk I
  obtain ⟨u, hu⟩ := two_isUnit_quotient_pm hp hp3 m W
  refine ⟨fun h β => ?_, fun h β => ?_⟩
  · have hq : π (2 * P.coeff β) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h β))
    rw [map_mul, ← hu] at hq
    have hzero : π (P.coeff β) = 0 := by
      simpa [← mul_assoc] using congrArg (fun x => (u⁻¹ : (W ⧸ I)ˣ).val * x) hq
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  · obtain ⟨k, hk⟩ := h β
    refine ⟨2 * k, ?_⟩
    rw [hk]
    ring
private theorem torusEquiv_mem_subring_iff {r s : ℕ} {W : Type u} [CommRing W]
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ)
    (A : Subring W) (f : MvPowerSeries (Fin r × Fin s) W) :
    (∀ β : (Fin r × Fin s) →₀ ℕ, MvPowerSeries.coeff β f ∈ A) ↔
      (∀ α : (Fin r × Fin s) →₀ ℕ, MvPowerSeries.coeff α (torusEquiv g f) ∈ A) := by
  have fwd : ∀ (h : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ)
      (φ : MvPowerSeries (Fin r × Fin s) W), (∀ β, MvPowerSeries.coeff β φ ∈ A) →
        ∀ α, MvPowerSeries.coeff α (torusEquiv h φ) ∈ A := fun h φ hφ α => by
    let φA : MvPowerSeries (Fin r × Fin s) A := φ.toSubring A hφ
    rw [← MvPowerSeries.map_toSubring φ A hφ, torusEquiv_apply, ← map_torusRestrict,
      MvPowerSeries.coeff_map]
    exact (MvPowerSeries.coeff α (torusRestrict h.val φA)).prop
  refine ⟨fwd g f, fun h β => ?_⟩
  have hsymm := fwd g⁻¹ (torusEquiv g f) h β
  have hcancel : torusEquiv g⁻¹ (torusEquiv g f) = f := by
    change torusRestrict (g⁻¹).val (torusRestrict g.val f) = f
    rw [torusRestrict_comp_apply, Units.mul_inv, torusRestrict_one]
  rwa [hcancel] at hsymm
/-- Subring integrality and rationality descent for boundary Fourier-Jacobi expansions (Hida
Section 8.3, Eischen Section 3). -/
theorem cuspRestrict_mem_subring_iff {r s : ℕ} {W : Type u} [CommRing W]
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ)
    (A : Subring W) (P : MvPolynomial (Fin r × Fin s) W) :
    (∀ β : (Fin r × Fin s) →₀ ℕ, P.coeff β ∈ A) ↔
      (∀ α : (Fin r × Fin s) →₀ ℕ, MvPowerSeries.coeff α (cuspRestrict g.val P) ∈ A) := by
  rw [cuspRestrict_eq_torusRestrict_centerPoly, ← torusEquiv_apply,
    ← torusEquiv_mem_subring_iff g A]
  simp_rw [MvPolynomial.coeff_coe]
  have hpoly : ∀ (e : ∀ {R : Type u} [CommRing R],
        MvPolynomial (Fin r × Fin s) R →ₐ[R] MvPolynomial (Fin r × Fin s) R),
      (∀ (Q : MvPolynomial (Fin r × Fin s) A),
        MvPolynomial.map A.subtype (e Q) = e (MvPolynomial.map A.subtype Q)) →
      ∀ (Q : MvPolynomial (Fin r × Fin s) W),
        (∀ β, Q.coeff β ∈ A) → ∀ β, (e Q).coeff β ∈ A := fun e hnat Q hQ β => by
    classical
    let QA : MvPolynomial (Fin r × Fin s) A :=
      ∑ d ∈ Q.support, MvPolynomial.monomial d ⟨Q.coeff d, hQ d⟩
    have hQA : MvPolynomial.map A.subtype QA = Q := by
      rw [map_sum]
      conv_rhs => rw [Q.as_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.map_monomial]
      rfl
    rw [← hQA, ← hnat QA, MvPolynomial.coeff_map]
    exact ((e QA).coeff β).prop
  refine ⟨hpoly (fun {_} [_] => centerPoly.toAlgHom) (map_centerPoly A.subtype) P, fun h β => ?_⟩
  have hrev := hpoly (fun {_} [_] => centerPoly.symm.toAlgHom)
    (fun Q => centerPoly.injective (by
      change centerPoly (MvPolynomial.map A.subtype (centerPoly.symm Q)) =
        centerPoly (centerPoly.symm (MvPolynomial.map A.subtype Q))
      rw [← map_centerPoly A.subtype, centerPoly.apply_symm_apply, centerPoly.apply_symm_apply]))
    (centerPoly P) h β
  simpa using hrev
/-- Coordinatewise `Kˣ`-period rescaling equivalence `T_{a} ↦ ω(a) * T_{a}` over a field `K`. -/
noncomputable def periodScale {r s : ℕ} {K : Type u} [Field K] (ω : (Fin r × Fin s) → Kˣ) :
    MvPowerSeries (Fin r × Fin s) K ≃ₐ[K] MvPowerSeries (Fin r × Fin s) K := AlgEquiv.ofAlgHom
    (MvPowerSeries.rescaleAlgHom (fun a => (ω a).val))
    (MvPowerSeries.rescaleAlgHom (fun a => ((ω a)⁻¹).val))
    (by rw [← MvPowerSeries.rescaleAlgHom_mul, show (fun a => ((ω a)⁻¹).val) *
      (fun a => (ω a).val) = 1 from funext fun a => Units.inv_mul (ω a),
      MvPowerSeries.rescaleAlgHom_one])
    (by rw [← MvPowerSeries.rescaleAlgHom_mul, show (fun a => (ω a).val) *
      (fun a => ((ω a)⁻¹).val) = 1 from funext fun a => Units.mul_inv (ω a),
      MvPowerSeries.rescaleAlgHom_one])
/-- Taylor coefficient formula for `periodScale ω f`. -/
theorem coeff_periodScale {r s : ℕ} {K : Type u} [Field K]
    (ω : (Fin r × Fin s) → Kˣ) (f : MvPowerSeries (Fin r × Fin s) K)
    (α : (Fin r × Fin s) →₀ ℕ) :
    MvPowerSeries.coeff α (periodScale ω f) =
      (α.prod fun a n => (ω a).val ^ n) * MvPowerSeries.coeff α f := by
  change MvPowerSeries.coeff α (MvPowerSeries.rescaleAlgHom _ f) = _
  rw [MvPowerSeries.rescaleAlgHom_apply, MvPowerSeries.coeff_rescale]
/-- Half-trace CM/cusp period normalization `((2 : Kˣ)⁻¹ * Ω) • cuspRestrict g.val P` over a
field `K` of characteristic zero with unit period `Ω : Kˣ`. -/
noncomputable def halfTraceScale {r s : ℕ} {K : Type u} [Field K] [CharZero K]
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ) (Ω : Kˣ)
    (P : MvPolynomial (Fin r × Fin s) K) : MvPowerSeries (Fin r × Fin s) K :=
  ((Units.mk0 (2 : K) two_ne_zero)⁻¹ * Ω).val • cuspRestrict g.val P
/-- Over `[Field K] [CharZero K]` with explicit unit period `Ω : Kˣ`, `halfTraceScale g Ω` is
injective on boundary Fourier-Jacobi expansions. -/
theorem halfTraceScale_injective {r s : ℕ} {K : Type u} [Field K] [CharZero K]
    (g : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ) (Ω : Kˣ) :
    Function.Injective (halfTraceScale g Ω) := by
  intro P₁ P₂ h
  unfold halfTraceScale at h
  exact cuspRestrict_injective g
    ((smul_right_inj ((Units.mk0 (2 : K) two_ne_zero)⁻¹ * Ω).ne_zero).mp h)

-- Section 6: Concrete Ordinary Cusp Charts & Algebraic Fourier-Jacobi Forms

/-- Concrete ordinary boundary cusp chart of unitary signature `(r, s)`. -/
structure OrdinaryCuspChart (r s : ℕ) where
  /-- Residue prime `p` of the ordinary locus. -/
  prime : ℕ
  /-- Prime-power congruence exponent `m` (modulus `p ^ m`). -/
  level : ℕ
  /-- Unimodular basis transition of the rank-`r` ordinary Tate-lattice summand. -/
  leftBasis : Matrix.GeneralLinearGroup (Fin r) ℤ
  /-- Unimodular basis transition of the rank-`s` dual ordinary Tate-lattice summand. -/
  rightBasis : Matrix.GeneralLinearGroup (Fin s) ℤ
/-- Congruence modulus `C.prime ^ C.level` of an `OrdinaryCuspChart`. -/
def chartModulus {r s : ℕ} (C : OrdinaryCuspChart r s) : ℕ := C.prime ^ C.level
/-- Induced `(r × s)`-rank period-lattice transition in `GL(Fin r × Fin s, ℤ)` of `C`. -/
def chartPeriod {r s : ℕ} (C : OrdinaryCuspChart r s) :
    Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ := unitaryLattice C.leftBasis C.rightBasis
/-- Boundary-to-Serre-Tate restriction algebra homomorphism attached to `C`. -/
noncomputable def chartRestrict {r s : ℕ} {W : Type u} [CommRing W] (C : OrdinaryCuspChart r s) :
    MvPolynomial (Fin r × Fin s) W →ₐ[W] MvPowerSeries (Fin r × Fin s) W :=
  cuspRestrict (W := W) (chartPeriod C).val
/-- Invertibility of `(chartPeriod C).val.det` and injectivity of `chartRestrict C`. -/
theorem chartRestrict_injective {r s : ℕ} {W : Type u} [CommRing W] (C : OrdinaryCuspChart r s) :
    IsUnit (Units.val (chartPeriod C)).det ∧ Function.Injective (chartRestrict (W := W) C) :=
  ⟨(Matrix.isUnit_iff_isUnit_det _).mp (chartPeriod C).isUnit,
    cuspRestrict_injective (chartPeriod C)⟩
/-- Admissibility predicate for an ordinary unitary cusp chart: `2 ≤ min r s`, odd prime
`C.prime ≥ 3`, and positive congruence level `1 ≤ C.level`. -/
def IsOrdinaryChart {r s : ℕ} (C : OrdinaryCuspChart r s) : Prop :=
  2 ≤ min r s ∧ Nat.Prime C.prime ∧ 3 ≤ C.prime ∧ 1 ≤ C.level
/-- Every boundary Fourier-Jacobi coefficient of `P` vanishes modulo `C.prime ^ C.level`. -/
def IsCuspZero {r s : ℕ} {W : Type u} [CommRing W]
    (C : OrdinaryCuspChart r s) (P : MvPolynomial (Fin r × Fin s) W) : Prop :=
  ∀ β : (Fin r × Fin s) →₀ ℕ, ((C.prime : W) ^ C.level) ∣ P.coeff β
/-- Every Serre-Tate Taylor coefficient of `chartRestrict C P` vanishes modulo `p ^ m`. -/
def IsTorusZero {r s : ℕ} {W : Type u} [CommRing W]
    (C : OrdinaryCuspChart r s) (P : MvPolynomial (Fin r × Fin s) W) : Prop :=
  ∀ α : (Fin r × Fin s) →₀ ℕ,
    ((C.prime : W) ^ C.level) ∣ MvPowerSeries.coeff α (chartRestrict C P)
/-- Chart-level Eischen faithfulness theorem. -/
theorem chart_vanishing_iff {r s : ℕ} {W : Type u} [CommRing W]
    (C : OrdinaryCuspChart r s) (P : MvPolynomial (Fin r × Fin s) W) :
    IsCuspZero C P ↔ IsTorusZero C P :=
  cuspRestrict_dvd_iff (chartPeriod C) ((C.prime : W) ^ C.level) P
/-- Odd-prime half-trace faithfulness on an admissible `OrdinaryCuspChart`. -/
theorem chart_double_vanishing_iff {r s : ℕ} {W : Type u} [CommRing W]
    {C : OrdinaryCuspChart r s} (hC : IsOrdinaryChart C) (P : MvPolynomial (Fin r × Fin s) W) :
    IsCuspZero C (2 * P) ↔ IsTorusZero C P := by
  obtain ⟨_, hp, hp3, _⟩ := hC
  have h2 : ∀ β : (Fin r × Fin s) →₀ ℕ, (2 * P).coeff β = 2 * P.coeff β := fun β => by
    have hnsmul : (2 : MvPolynomial (Fin r × Fin s) W) * P = (2 : ℕ) • P :=
      (nsmul_eq_mul 2 P).symm
    rw [hnsmul, MvPolynomial.coeff_smul, nsmul_eq_mul, Nat.cast_ofNat]
  unfold IsCuspZero IsTorusZero chartRestrict
  simp_rw [h2]
  exact odd_prime_double_cusp_vanishing_iff hp hp3 C.level (chartPeriod C) P
/-- Structural invariants of any admissible `OrdinaryCuspChart`. -/
theorem chart_invariants_of_ordinary {r s : ℕ} {C : OrdinaryCuspChart r s}
    (hC : IsOrdinaryChart C) :
    4 ≤ serreTateRank r s ∧ Odd (chartModulus C) ∧ 3 ≤ chartModulus C := by
  obtain ⟨hmin, hp, hp3, hm⟩ := hC
  exact ⟨four_le_serreTateRank (le_trans hmin (min_le_left r s))
      (le_trans hmin (min_le_right r s)),
    odd_prime_pow hp hp3 C.level, three_le_prime_pow hp3 hm⟩
/-- Concrete algebraic boundary Fourier-Jacobi form over `W` on an `OrdinaryCuspChart`. -/
structure FourierJacobiForm (r s : ℕ) (W : Type u) [CommRing W] where
  /-- Underlying ordinary boundary cusp chart. -/
  chart : OrdinaryCuspChart r s
  /-- Parallel automorphic weight `k`. -/
  weight : ℕ
  /-- Algebraic boundary Fourier-Jacobi `q`-expansion polynomial. -/
  qPoly : MvPolynomial (Fin r × Fin s) W
/-- Formal `(r × s)`-variable Serre-Tate expansion of `F : FourierJacobiForm r s W`. -/
noncomputable def formSeries {r s : ℕ} {W : Type u} [CommRing W]
    (F : FourierJacobiForm r s W) : MvPowerSeries (Fin r × Fin s) W :=
  chartRestrict F.chart F.qPoly
/-- Weight-normalized Serre-Tate expansion `(Ω ^ F.weight) • formSeries F` over a field `K`. -/
noncomputable def periodSeries {r s : ℕ} {K : Type u} [Field K]
    (F : FourierJacobiForm r s K) (Ω : Kˣ) : MvPowerSeries (Fin r × Fin s) K :=
  (Ω ^ F.weight).val • formSeries F
/-- Subring-integrality predicate for an algebraic `FourierJacobiForm`. -/
def IsIntegralForm {r s : ℕ} {W : Type u} [CommRing W]
    (F : FourierJacobiForm r s W) (A : Subring W) : Prop :=
  IsOrdinaryChart F.chart ∧ 1 ≤ F.weight ∧ ∀ β : (Fin r × Fin s) →₀ ℕ, F.qPoly.coeff β ∈ A
/-- Subring integrality of a `FourierJacobiForm` is detected equivalently on `formSeries F`. -/
theorem isIntegralForm_iff_formSeries {r s : ℕ} {W : Type u} [CommRing W]
    (F : FourierJacobiForm r s W) (A : Subring W) :
    IsIntegralForm F A ↔ (IsOrdinaryChart F.chart ∧ 1 ≤ F.weight ∧
        ∀ α : (Fin r × Fin s) →₀ ℕ, MvPowerSeries.coeff α (formSeries F) ∈ A) := by
  unfold IsIntegralForm formSeries chartRestrict
  rw [cuspRestrict_mem_subring_iff (chartPeriod F.chart) A F.qPoly]
/-- Over a field `K` with unit period `Ω : Kˣ`, `periodSeries F Ω = 0` iff `F.qPoly = 0`. -/
theorem periodSeries_eq_zero_iff {r s : ℕ} {K : Type u} [Field K]
    (F : FourierJacobiForm r s K) (Ω : Kˣ) : periodSeries F Ω = 0 ↔ F.qPoly = 0 := by
  unfold periodSeries formSeries chartRestrict
  rw [smul_eq_zero]
  refine ⟨fun h => ?_, fun h => Or.inr (by rw [h, map_zero])⟩
  rcases h with h0 | hser
  · exact absurd h0 (Ω ^ F.weight).ne_zero
  · exact cuspRestrict_injective (chartPeriod F.chart) (by rw [hser, map_zero])

-- Section 7: Sharpness & Necessity Obstructions

/-- Explicit degree-`N` diagonal probe Fourier-Jacobi expansion `(q_{0,0} - 1)^N + (q_{1,1} -
1)^N` constructed via `centerPoly.symm`. -/
noncomputable def jetProbePoly {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (N : ℕ) :
    MvPolynomial (Fin r × Fin s) ℤ := centerPoly.symm
    (MvPolynomial.X ((⟨0, by omega⟩ : Fin r), (⟨0, by omega⟩ : Fin s)) ^ N +
      MvPolynomial.X ((⟨1, by omega⟩ : Fin r), (⟨1, by omega⟩ : Fin s)) ^ N)
private theorem int_pow_not_dvd_one {p m : ℕ} (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    ¬ (((p : ℤ) ^ m) ∣ (1 : ℤ)) := by
  intro hdvd
  have hle : (p : ℤ) ^ m ≤ 1 := Int.le_of_dvd one_pos hdvd
  have hcast : (3 : ℤ) ≤ (p : ℤ) ^ m := by exact_mod_cast (three_le_prime_pow hp3 hm)
  omega
/-- Sharpness of infinite jet control (truncated finite-jet insufficiency): for every `N ≥ 1`,
`jetProbePoly hr hs N` has all Serre-Tate Taylor coefficients of total degree `< N` equal to
`0`, yet not all of its Fourier-Jacobi cusp coefficients are divisible by `p ^ m`. -/
theorem truncated_jet_insufficient_mod_pm {r s p m N : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hp3 : 3 ≤ p) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (∀ α : (Fin r × Fin s) →₀ ℕ, α.degree < N → MvPowerSeries.coeff α
        (cuspRestrict (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ)
          (jetProbePoly hr hs N)) = 0) ∧
      ¬ (∀ β : (Fin r × Fin s) →₀ ℕ, ((p : ℤ) ^ m) ∣ (jetProbePoly hr hs N).coeff β) := by
  let a0 : Fin r × Fin s := ((⟨0, by omega⟩ : Fin r), (⟨0, by omega⟩ : Fin s))
  let a1 : Fin r × Fin s := ((⟨1, by omega⟩ : Fin r), (⟨1, by omega⟩ : Fin s))
  have hneq : a0 ≠ a1 := distinct_diag_cuspIndex hr hs
  have hcr : cuspRestrict (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) (jetProbePoly hr hs N) =
      (MvPowerSeries.X a0 : MvPowerSeries (Fin r × Fin s) ℤ) ^ N +
        (MvPowerSeries.X a1 : MvPowerSeries (Fin r × Fin s) ℤ) ^ N := by
    unfold jetProbePoly
    rw [cuspRestrict_eq_torusRestrict_centerPoly, centerPoly.apply_symm_apply, torusRestrict_one,
      MvPolynomial.coe_add, MvPolynomial.coe_pow, MvPolynomial.coe_pow, MvPolynomial.coe_X,
      MvPolynomial.coe_X]
  refine ⟨fun α hα => ?_, fun hall => ?_⟩
  · classical
    rw [hcr, map_add, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
    have hne : ∀ a : Fin r × Fin s, α ≠ Finsupp.single a N := fun a heq => by
      rw [heq, Finsupp.degree_single] at hα
      omega
    rw [ite_eq_right_iff.mpr fun h => absurd h (hne a0),
      ite_eq_right_iff.mpr fun h => absurd h (hne a1), add_zero]
  · classical
    have hst := (cuspRestrict_dvd_iff (1 : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ)
      ((p : ℤ) ^ m) (jetProbePoly hr hs N)).mp hall (Finsupp.single a0 N)
    change ((p : ℤ) ^ m) ∣ MvPowerSeries.coeff (Finsupp.single a0 N)
      (cuspRestrict 1 (jetProbePoly hr hs N)) at hst
    have hne_s : Finsupp.single a0 N ≠ Finsupp.single a1 N := fun hs1 => by
      have hv := congrArg (fun f : (Fin r × Fin s) →₀ ℕ => f a0) hs1
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hneq] at hv
      omega
    rw [hcr, map_add, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial,
      ite_eq_left_iff.mpr fun h => absurd rfl h,
      ite_eq_right_iff.mpr fun h => absurd h hne_s, add_zero] at hst
    exact int_pow_not_dvd_one hp3 hm hst
/-- Non-ordinary Frobenius coordinate rescaling `T_{a} ↦ p * T_{a}` on formal power series. -/
noncomputable def frobeniusPullback {r s : ℕ} {W : Type u} [CommRing W]
    (p : ℕ) (f : MvPowerSeries (Fin r × Fin s) W) : MvPowerSeries (Fin r × Fin s) W :=
  MvPowerSeries.rescale (fun _ => (p : W)) f
/-- Varied off-diagonal Fourier-Jacobi polynomial `(q_{0,1} - 1) + 2 • (q_{1,0} - 1)`. -/
noncomputable def offDiagPoly {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    MvPolynomial (Fin r × Fin s) ℤ := centerPoly.symm
    (MvPolynomial.X ((⟨0, by omega⟩ : Fin r), (⟨1, by omega⟩ : Fin s)) +
      (2 : ℕ) • MvPolynomial.X ((⟨1, by omega⟩ : Fin r), (⟨0, by omega⟩ : Fin s)))
/-- Sharpness of ordinarity (non-ordinary `p`-divisible Jacobian collapse): under coordinate
scaling `T_{a} ↦ p * T_{a}` for an odd prime `p ≥ 3`, every Taylor coefficient of
`frobeniusPullback p (cuspRestrict 1 (offDiagPoly hr hs))` vanishes modulo `p`, yet it is
non-zero modulo `p ^ 2` and `offDiagPoly hr hs` does not vanish modulo `p` at the cusp. -/
theorem nonordinary_frobenius_obstruction {r s p : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (∀ α : (Fin r × Fin s) →₀ ℕ, (p : ℤ) ∣ MvPowerSeries.coeff α (frobeniusPullback p
        (cuspRestrict (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) (offDiagPoly hr hs)))) ∧
      ¬ (((p : ℤ) ^ 2) ∣ MvPowerSeries.coeff
        (Finsupp.single ((⟨0, by omega⟩ : Fin r), (⟨1, by omega⟩ : Fin s)) 1)
        (frobeniusPullback p
          (cuspRestrict (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) (offDiagPoly hr hs)))) ∧
      ¬ (∀ β : (Fin r × Fin s) →₀ ℕ, (p : ℤ) ∣ (offDiagPoly hr hs).coeff β) := by
  let b01 : Fin r × Fin s := ((⟨0, by omega⟩ : Fin r), (⟨1, by omega⟩ : Fin s))
  let b10 : Fin r × Fin s := ((⟨1, by omega⟩ : Fin r), (⟨0, by omega⟩ : Fin s))
  have hneq : b01 ≠ b10 := distinct_offDiag_cuspIndex hr hs
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcr : cuspRestrict (1 : Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ) (offDiagPoly hr hs) =
      MvPowerSeries.X b01 + (2 : ℕ) • MvPowerSeries.X b10 := by
    unfold offDiagPoly
    rw [cuspRestrict_eq_torusRestrict_centerPoly, centerPoly.apply_symm_apply, torusRestrict_one,
      MvPolynomial.coe_add, MvPolynomial.coe_X, two_smul ℕ, MvPolynomial.coe_add,
      MvPolynomial.coe_X, ← two_smul ℕ]
  have hs_ne : Finsupp.single b01 1 ≠ Finsupp.single b10 1 := fun hs1 => by
    have hv := congrArg (fun f : (Fin r × Fin s) →₀ ℕ => f b01) hs1
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hneq] at hv
    omega
  refine ⟨fun α => ?_, ?_, fun hall => ?_⟩
  · classical
    unfold frobeniusPullback
    rw [MvPowerSeries.coeff_rescale, hcr]
    by_cases hα0 : α = 0
    · subst hα0
      simp
    · obtain ⟨c, hc⟩ : ∃ c : Fin r × Fin s, α c ≠ 0 := by
        by_contra hall0
        push Not at hall0
        exact hα0 (Finsupp.ext hall0)
      refine dvd_mul_of_dvd_left ?_ _
      rw [Finsupp.prod]
      exact dvd_trans (dvd_pow_self (p : ℤ) hc)
        (Finset.dvd_prod_of_mem _ (Finsupp.mem_support_iff.mpr hc))
  · classical
    unfold frobeniusPullback
    rw [MvPowerSeries.coeff_rescale, hcr, map_add, map_nsmul, MvPowerSeries.coeff_X,
      MvPowerSeries.coeff_X, ite_eq_left_iff.mpr fun h => absurd rfl h,
      ite_eq_right_iff.mpr fun h => absurd h hs_ne, nsmul_zero, add_zero, mul_one,
      Finsupp.prod_single_index (h := fun _ m => (p : ℤ) ^ m) (pow_zero _), pow_one]
    intro hdvd
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (lt_of_lt_of_le (by decide) hp3)
    have hle : (p : ℤ) ^ 2 ≤ (p : ℤ) := Int.le_of_dvd hp_pos hdvd
    have hp3z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    nlinarith
  · classical
    have hst := (cuspRestrict_dvd_iff (1 : Matrix.GeneralLinearGroup (Fin r × Fin s) ℤ)
      ((p : ℤ) ^ 1) (offDiagPoly hr hs)).mp (by simpa [pow_one] using hall) (Finsupp.single b10 1)
    change ((p : ℤ) ^ 1) ∣ MvPowerSeries.coeff (Finsupp.single b10 1)
      (cuspRestrict 1 (offDiagPoly hr hs)) at hst
    rw [pow_one, hcr, map_add, map_nsmul, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X,
      ite_eq_right_iff.mpr fun h => absurd h.symm hs_ne,
      ite_eq_left_iff.mpr fun h => absurd rfl h, zero_add] at hst
    obtain ⟨k, hk⟩ := hp_odd
    have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide) (by simpa using hst)
    have hp3z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    omega

-- Section 8: Ground Producers in Signatures (2, 2) and (3, 2)

/-- Non-diagonal upper unipotent left basis in `GL(Fin 2, ℤ)` for signature `(2, 2)`. -/
def shearLeft22 : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![1, 2], ![0, 1]], Matrix.of ![![1, -2], ![0, 1]], by decide, by decide⟩
/-- Non-diagonal lower unipotent right basis in `GL(Fin 2, ℤ)` for signature `(2, 2)`. -/
def shearRight22 : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![1, 0], ![-1, 1]], Matrix.of ![![1, 0], ![1, 1]], by decide, by decide⟩
/-- Non-diagonal `3 × 3` unipotent left basis in `GL(Fin 3, ℤ)` for signature `(3, 2)`. -/
def shearLeft32 : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  ⟨Matrix.of ![![1, 1, 2], ![0, 1, -1], ![0, 0, 1]],
    Matrix.of ![![1, -1, -3], ![0, 1, 1], ![0, 0, 1]], by decide, by decide⟩
/-- Non-diagonal unimodular right basis in `GL(Fin 2, ℤ)` for signature `(3, 2)`. -/
def unimodRight32 : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![2, 1], ![1, 1]], Matrix.of ![![1, -1], ![-1, 2]], by decide, by decide⟩
/-- First closed canonical `OrdinaryCuspChart` ground producer in signature `(2, 2)` (`p = 3`). -/
def gu22Chart : OrdinaryCuspChart 2 2 := ⟨3, 2, shearLeft22, shearRight22⟩
/-- Second closed canonical `OrdinaryCuspChart` ground producer in signature `(3, 2)` (`p = 5`). -/
def gu32Chart : OrdinaryCuspChart 3 2 := ⟨5, 2, shearLeft32, unimodRight32⟩
/-- First closed non-congruent `FourierJacobiForm` ground producer on `gu22Chart` (weight `3`). -/
noncomputable def gu22Form : FourierJacobiForm 2 2 ℤ :=
  ⟨gu22Chart, 3, MvPolynomial.monomial (Finsupp.single ((0 : Fin 2), (0 : Fin 2)) 1) 2 +
    MvPolynomial.monomial (Finsupp.single ((0 : Fin 2), (1 : Fin 2)) 1 +
      Finsupp.single ((1 : Fin 2), (0 : Fin 2)) 1) 5 -
    MvPolynomial.monomial (Finsupp.single ((1 : Fin 2), (1 : Fin 2)) 1) 3⟩
/-- Closed mod-`9` vanishing `FourierJacobiForm` ground producer on `gu22Chart` (weight `5`). -/
noncomputable def gu22Vanishing : FourierJacobiForm 2 2 ℤ :=
  ⟨gu22Chart, 5, MvPolynomial.monomial (Finsupp.single ((0 : Fin 2), (0 : Fin 2)) 1) 9 -
    MvPolynomial.monomial (Finsupp.single ((0 : Fin 2), (1 : Fin 2)) 1) 18 +
    MvPolynomial.monomial (Finsupp.single ((1 : Fin 2), (1 : Fin 2)) 2) 27⟩
/-- Second closed non-congruent `FourierJacobiForm` ground producer on `gu32Chart` (weight `4`). -/
noncomputable def gu32Form : FourierJacobiForm 3 2 ℤ :=
  ⟨gu32Chart, 4, MvPolynomial.monomial (Finsupp.single ((0 : Fin 3), (0 : Fin 2)) 1) 3 -
    MvPolynomial.monomial (Finsupp.single ((1 : Fin 3), (1 : Fin 2)) 1) 4 +
    MvPolynomial.monomial (Finsupp.single ((2 : Fin 3), (0 : Fin 2)) 1 +
      Finsupp.single ((0 : Fin 3), (1 : Fin 2)) 1) 7 +
    MvPolynomial.monomial (Finsupp.single ((2 : Fin 3), (1 : Fin 2)) 1) 2⟩
/-- Closed mod-`25` vanishing `FourierJacobiForm` ground producer on `gu32Chart` (weight `6`). -/
noncomputable def gu32Vanishing : FourierJacobiForm 3 2 ℤ :=
  ⟨gu32Chart, 6, MvPolynomial.monomial (Finsupp.single ((0 : Fin 3), (0 : Fin 2)) 1) 25 +
    MvPolynomial.monomial (Finsupp.single ((1 : Fin 3), (0 : Fin 2)) 1) 50 -
    MvPolynomial.monomial (Finsupp.single ((2 : Fin 3), (1 : Fin 2)) 2) 75⟩
private theorem dvd_coeff_monomial {σ W : Type*} [CommRing W]
    {d c : W} (hd : d ∣ c) (m β : σ →₀ ℕ) :
    d ∣ MvPolynomial.lcoeff W β (MvPolynomial.monomial m c) := by
  classical
  rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
  split_ifs
  · exact hd
  · exact dvd_zero d
private theorem single_ne_of_eval_zero {σ : Type*} (m : σ →₀ ℕ) (a : σ)
    (hm : m a = 0) : m ≠ Finsupp.single a 1 := by
  intro heq
  have hv := congrArg (fun f : σ →₀ ℕ => f a) heq
  rw [hm, Finsupp.single_eq_same] at hv
  omega
/-- Explicit off-diagonal shear verification for `shearLeft22` and `shearRight22`. -/
theorem shear22_entries :
    Units.val shearLeft22 0 1 = 2 ∧ Units.val shearRight22 1 0 = -1 := by decide
/-- Explicit off-diagonal shear verification for `shearLeft32` and `unimodRight32`. -/
theorem shear32_entries :
    Units.val shearLeft32 0 2 = 2 ∧ Units.val unimodRight32 0 0 = 2 := by decide
/-- Standalone admissibility producer theorem for `gu22Chart`. -/
theorem isOrdinaryChart_gu22 : IsOrdinaryChart gu22Chart :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- Standalone admissibility producer theorem for `gu32Chart`. -/
theorem isOrdinaryChart_gu32 : IsOrdinaryChart gu32Chart :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- Modulus evaluation for `gu22Chart` (`9`) and `gu32Chart` (`25`). -/
theorem canonical_chart_moduli :
    chartModulus gu22Chart = 9 ∧ chartModulus gu32Chart = 25 := by decide
/-- Standalone subring-integrality producer theorem for `gu22Form`. -/
theorem isIntegralForm_gu22 : IsIntegralForm gu22Form ⊤ :=
  ⟨isOrdinaryChart_gu22, by decide, fun _ => Subring.mem_top _⟩
/-- Standalone subring-integrality producer theorem for `gu32Form`. -/
theorem isIntegralForm_gu32 : IsIntegralForm gu32Form ⊤ :=
  ⟨isOrdinaryChart_gu32, by decide, fun _ => Subring.mem_top _⟩
/-- Standalone cusp-vanishing producer theorem for `gu22Vanishing` modulo `9`. -/
theorem isCuspZero_gu22Vanishing :
    IsCuspZero gu22Chart (FourierJacobiForm.qPoly gu22Vanishing) := by
  intro β
  classical
  change (9 : ℤ) ∣ MvPolynomial.lcoeff ℤ β gu22Vanishing.qPoly
  unfold gu22Vanishing
  dsimp only
  rw [map_add, map_sub]
  exact dvd_add (dvd_sub (dvd_coeff_monomial ⟨1, by ring⟩ _ β)
    (dvd_coeff_monomial ⟨2, by ring⟩ _ β)) (dvd_coeff_monomial ⟨3, by ring⟩ _ β)
/-- Standalone Serre-Tate vanishing producer theorem for `gu22Vanishing` modulo `9`. -/
theorem isTorusZero_gu22Vanishing :
    IsTorusZero gu22Chart (FourierJacobiForm.qPoly gu22Vanishing) :=
  (chart_vanishing_iff gu22Chart (FourierJacobiForm.qPoly gu22Vanishing)).mp
    isCuspZero_gu22Vanishing
/-- Standalone cusp-vanishing producer theorem for `gu32Vanishing` modulo `25`. -/
theorem isCuspZero_gu32Vanishing :
    IsCuspZero gu32Chart (FourierJacobiForm.qPoly gu32Vanishing) := by
  intro β
  classical
  change (25 : ℤ) ∣ MvPolynomial.lcoeff ℤ β gu32Vanishing.qPoly
  unfold gu32Vanishing
  dsimp only
  rw [map_sub, map_add]
  exact dvd_sub (dvd_add (dvd_coeff_monomial ⟨1, by ring⟩ _ β)
    (dvd_coeff_monomial ⟨2, by ring⟩ _ β)) (dvd_coeff_monomial ⟨3, by ring⟩ _ β)
/-- Standalone Serre-Tate vanishing producer theorem for `gu32Vanishing` modulo `25`. -/
theorem isTorusZero_gu32Vanishing :
    IsTorusZero gu32Chart (FourierJacobiForm.qPoly gu32Vanishing) :=
  (chart_vanishing_iff gu32Chart (FourierJacobiForm.qPoly gu32Vanishing)).mp
    isCuspZero_gu32Vanishing
/-- Non-vanishing of `gu22Form` and `gu32Form` modulo their prime-power chart moduli (`9` and
`25`), hence non-vanishing of their formal Serre-Tate expansions modulo `9` and `25`. -/
theorem canonical_forms_nonvanishing_mod_pm :
    ¬ IsTorusZero gu22Chart gu22Form.qPoly ∧ ¬ IsTorusZero gu32Chart gu32Form.qPoly := by
  rw [← chart_vanishing_iff, ← chart_vanishing_iff]
  refine ⟨fun h22 => ?_, fun h32 => ?_⟩
  · have hc : (9 : ℤ) ∣ MvPolynomial.lcoeff ℤ (Finsupp.single (0, 0) 1) gu22Form.qPoly := h22 _
    have hval : MvPolynomial.lcoeff ℤ (Finsupp.single (0, 0) 1) gu22Form.qPoly = 2 := by
      classical
      unfold gu22Form
      dsimp only
      rw [map_sub, map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h => absurd rfl h,
        ite_eq_right_iff.mpr fun h => absurd h (single_ne_of_eval_zero _ (0, 0) (by simp)),
        ite_eq_right_iff.mpr fun h => absurd h (single_ne_of_eval_zero _ (0, 0) (by simp))]
      ring
    rw [hval] at hc
    omega
  · have hc : (25 : ℤ) ∣ MvPolynomial.lcoeff ℤ (Finsupp.single (0, 0) 1) gu32Form.qPoly := h32 _
    have hval : MvPolynomial.lcoeff ℤ (Finsupp.single (0, 0) 1) gu32Form.qPoly = 3 := by
      classical
      unfold gu32Form
      dsimp only
      rw [map_add, map_add, map_sub, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr fun h => absurd rfl h,
        ite_eq_right_iff.mpr fun h => absurd h (single_ne_of_eval_zero _ (0, 0) (by simp)),
        ite_eq_right_iff.mpr fun h => absurd h (single_ne_of_eval_zero _ (0, 0) (by simp)),
        ite_eq_right_iff.mpr fun h => absurd h (single_ne_of_eval_zero _ (0, 0) (by simp))]
      ring
    rw [hval] at hc
    omega

end AlgebraicGeometry.AbelianVarieties.EischenCuspMatch
