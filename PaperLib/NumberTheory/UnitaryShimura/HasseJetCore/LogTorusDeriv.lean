module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# Formal Serre--Tate Local Moduli Coordinates, Invariant Derivations, and Jet Calculus

Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Foundational formal power-series and differential-operator calculus for Serre--Tate local moduli of
ordinary unitary and PEL-type Barsotti--Tate groups (N. M. Katz 1973, Springer LNM 350, pp. 69--190,
N. Katz 1981, Springer LNM 868, pp. 138--202, W. Goldring and J.-S. Koskivirta 2019,
*Invent. Math.* 217, pp. 887--984):

1. **Formal Serre--Tate multiplicative torus coordinates** (`serreTateTorusParam`,
   `serreTateGeomInv`, `serreTateTorusUnit`, `UnitarySerreTateIdx`, `unitaryTorusParam`,
   `unitaryTorusUnit`): formal torus coordinates $q_i = 1 + X_i$ in
   $R[\![ X_\sigma ]\!]$, invertibility via constant coefficients and explicit
   alternating geometric series $g_i = \sum_{k \ge 0} (-1)^k X_i^k$, base-change naturality, and
   unitary signature-$(r, s)$ bilinear coordinate specialization of dimension $r s$.
2. **Katz--Serre--Tate invariant logarithmic derivations** (`serreTateDeriv`,
   `unitarySerreTateDeriv`): the commuting $R$-derivations $D_i = (1 + X_i)\,\partial_{X_i}$,
   exact multi-index coefficient formula
   $\mathrm{coeff}_d(D_i f) = \mathrm{coeff}_{d + e_i}(f)(d_i + 1) + \mathrm{coeff}_d(f) d_i$,
   kernel equivalence $\ker(D_i) = \ker(\partial_{X_i})$, torus character eigenfunction identities
   $D_i(q_i^m) = m q_i^m$ and $D_i((q_i^\times)^z) = z (q_i^\times)^z$, and pairwise Lie
   commutativity $[D_i, D_j] = 0$.
3. **Special fiber augmentation and multi-index Serre--Tate jets** (`originEval`,
   `serreTateTangent`, `serreTateListDeriv`, `serreTateMultiDeriv`): special-fiber evaluation
   $\mathrm{ev}_0 = \mathrm{constantCoeff} : R[\![ X_\sigma ]\!] \to_{\mathrm{Alg}} R$,
   first-order tangent identity $\mathrm{ev}_0(D_i f) = \mathrm{coeff}_{e_i}(f)$, second-order
   diagonal curvature shift $\mathrm{ev}_0(D_i^2 f) = 2\,\mathrm{coeff}_{2 e_i}(f) +
   \mathrm{coeff}_{e_i}(f)$, and multi-index operators $D^\alpha$ via permutation invariance.
4. **Characteristic-$p$ Frobenius annihilation and Cartier--Frobenius kernel**
   (`derivation_map_pow_charP`, `serreTateDeriv_pow_charP`, `serreTateDeriv_pow_charP_mul`,
   `forall_serreTateDeriv_eq_zero_iff_coeff`,
   `forall_serreTateDeriv_coe_zmod_eq_zero_iff_exists_pow`): $D_i(f^p) = 0$,
   $R[\![ X_\sigma^p ]\!]$-linearity $D_i(g^p h) = g^p D_i(h)$, $p^n$-power
   annihilation, truncated-jet constancy in degree $< p$, and exact polynomial $p$-th power
   characterization over $\mathbb{Z}/p\mathbb{Z}$.
5. **Unitary signature-$(1, 1)$ and $(2, 1)$ witnesses and sharpness counterexamples**
   (`sig11TorusWitness`, `sig21BilinearCharacter`, `int_serreTateDeriv_torusParam_sq_ne_zero`,
   `zmod3_serreTateDeriv_torusParam_sq_ne_zero`, `secondOrder_serreTateDeriv_ne_pderiv_at_origin`,
   `zmod4_kernel_not_char_divisible`).

## Main declarations

* `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateTorusParam`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateGeomInv`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateTorusUnit`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.UnitarySerreTateIdx`
* `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateDeriv`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.coeff_serreTateDeriv`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateDeriv_torusParam_pow`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateDeriv_comm`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.lie_serreTateDeriv`
* `NumberTheory.UnitaryShimura.HasseJetTransversality.originEval`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateTangent`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.originEval_serreTateDeriv`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateMultiDeriv`
* `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateDeriv_pow_charP`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.serreTateDeriv_pow_charP_mul`,
  `NumberTheory.UnitaryShimura.HasseJetTransversality.forall_serreTateDeriv_eq_zero_iff_coeff`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.HasseJetTransversality

open Finset Finsupp MvPowerSeries

/-! ### Part 1: Formal Serre--Tate Torus Parameters and Multiplicative Units -/

section TorusParameters

/-- The $i$-th formal Serre--Tate multiplicative torus parameter
$q_i = 1 + X_i \in R[\![ X_\sigma ]\!]$ centered at the identity section $q_i = 1$. -/
noncomputable def serreTateTorusParam {σ R : Type*} [CommRing R] (i : σ) : MvPowerSeries σ R :=
  1 + MvPowerSeries.X i
/-- Definitional expansion of `serreTateTorusParam` as $1 + X_i$. -/
theorem serreTateTorusParam_def {σ R : Type*} [CommRing R] (i : σ) :
    serreTateTorusParam (R := R) i = 1 + MvPowerSeries.X i := rfl
/-- Explicit alternating geometric series inverse
$g_i = \sum_{k = 0}^\infty (-1)^k X_i^k \in R[\![ X_\sigma ]\!]$ of the formal
Serre--Tate torus parameter $q_i = 1 + X_i$. -/
noncomputable def serreTateGeomInv {σ R : Type*} [CommRing R] (i : σ) : MvPowerSeries σ R :=
  fun d ↦ @ite R (d = Finsupp.single i (d i)) (Classical.propDecidable _) ((-1 : R) ^ d i) 0
/-- Definitional coefficient formula for `serreTateGeomInv` under decidable coordinate equality. -/
theorem serreTateGeomInv_def {σ R : Type*} [CommRing R] [DecidableEq σ] (i : σ) :
    serreTateGeomInv (R := R) i =
      fun d ↦ if d = Finsupp.single i (d i) then (-1 : R) ^ (d i) else 0 := by
  ext d
  change @ite R (d = Finsupp.single i (d i)) (Classical.propDecidable _) ((-1 : R) ^ d i) 0 = _
  congr
/-- Evaluation of the multi-index $d$-th coefficient of `serreTateGeomInv`. -/
theorem coeff_serreTateGeomInv {σ R : Type*} [CommRing R] [DecidableEq σ] (i : σ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (serreTateGeomInv (R := R) i) =
      if d = Finsupp.single i (d i) then (-1 : R) ^ (d i) else 0 := by
  rw [serreTateGeomInv_def]
  rfl
/-- Constant coefficient $\mathrm{coeff}_0(q_i) = 1$ of the formal torus parameter $q_i$. -/
@[scoped simp] theorem constantCoeff_serreTateTorusParam {σ R : Type*} [CommRing R] (i : σ) :
    MvPowerSeries.constantCoeff (serreTateTorusParam (R := R) i) = 1 := by
  rw [serreTateTorusParam_def, map_add, constantCoeff_one, constantCoeff_X, add_zero]
/-- Constant coefficient $\mathrm{coeff}_0(g_i) = 1$ of the geometric series inverse $g_i$. -/
@[scoped simp] theorem constantCoeff_serreTateGeomInv {σ R : Type*} [CommRing R] (i : σ) :
    MvPowerSeries.constantCoeff (serreTateGeomInv (R := R) i) = 1 := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_serreTateGeomInv]
  simp
/-- Zero-index monomial coefficient of `serreTateTorusParam`. -/
@[scoped simp] theorem coeff_zero_serreTateTorusParam {σ R : Type*} [CommRing R] (i : σ) :
    MvPowerSeries.coeff (0 : σ →₀ ℕ) (serreTateTorusParam (R := R) i) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_serreTateTorusParam]
/-- Diagonal linear coefficient $\mathrm{coeff}_{e_i}(q_i) = 1$. -/
@[scoped simp]
theorem coeff_single_one_serreTateTorusParam_self {σ R : Type*} [CommRing R] (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (serreTateTorusParam (R := R) i) = 1 := by
  classical
  rw [serreTateTorusParam_def, map_add, coeff_one, coeff_index_single_self_X]
  have hne : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := by
    intro h
    have h1 : (Finsupp.single i 1 : σ →₀ ℕ) i = 0 := by
      rw [h]
      rfl
    simp at h1
  rw [ite_eq_right hne, zero_add]
/-- Off-diagonal linear coefficient $\mathrm{coeff}_{e_j}(q_i) = 0$ for $j \ne i$. -/
theorem coeff_single_one_serreTateTorusParam_of_ne {σ R : Type*} [CommRing R]
    {i j : σ} (h : j ≠ i) :
    MvPowerSeries.coeff (Finsupp.single j 1) (serreTateTorusParam (R := R) i) = 0 := by
  classical
  rw [serreTateTorusParam_def, map_add, coeff_one, coeff_index_single_X]
  have hne : (Finsupp.single j 1 : σ →₀ ℕ) ≠ 0 := by
    intro hz
    have h1 : (Finsupp.single j 1 : σ →₀ ℕ) j = 0 := by
      rw [hz]
      rfl
    simp at h1
  rw [ite_eq_right hne, ite_eq_right h, add_zero]
/-- Pure-ray coefficient $\mathrm{coeff}_{k e_i}(g_i) = (-1)^k$ of `serreTateGeomInv`. -/
@[scoped simp] theorem coeff_single_serreTateGeomInv {σ R : Type*} [CommRing R] (i : σ) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single i k) (serreTateGeomInv (R := R) i) = (-1 : R) ^ k := by
  classical
  rw [coeff_serreTateGeomInv]
  simp
/-- Every formal Serre--Tate torus parameter $q_i = 1 + X_i$ is a multiplicative unit in
$R[\![ X_\sigma ]\!]$ via `MvPowerSeries.isUnit_iff_constantCoeff`. -/
theorem isUnit_serreTateTorusParam {σ R : Type*} [CommRing R] (i : σ) :
    IsUnit (serreTateTorusParam (R := R) i) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_serreTateTorusParam]
  exact isUnit_one
/-- Helper characterizing multi-indices supported on a single coordinate $i$ after subtracting
$e_i$. -/
private lemma single_support_sub_single_one {σ : Type*} {i : σ} {d : σ →₀ ℕ}
    (hle : Finsupp.single i 1 ≤ d) :
    (d - Finsupp.single i 1 =
        Finsupp.single i ((d - Finsupp.single i 1 : σ →₀ ℕ) i)) ↔
      d = Finsupp.single i (d i) := by
  classical
  constructor
  · intro h
    ext j
    by_cases hij : j = i
    · subst hij
      simp
    · have hj : (d - Finsupp.single i 1 : σ →₀ ℕ) j = 0 := by
        rw [h]
        simp [hij]
      simp [hij] at hj
      simp [hij, hj]
  · intro h
    ext j
    by_cases hij : j = i
    · subst hij
      simp
    · have hj : d j = 0 := by
        calc
          d j = (Finsupp.single i (d i)) j := congrArg (fun f : σ →₀ ℕ ↦ f j) h
          _ = 0 := by simp [hij]
      simp [hij, hj]
/-- Right geometric series identity $(1 + X_i) \cdot \sum_{k \ge 0} (-1)^k X_i^k = 1$ in
$R[\![ X_\sigma ]\!]$. -/
@[scoped simp] theorem serreTateTorusParam_mul_geomInv {σ R : Type*} [CommRing R] (i : σ) :
    serreTateTorusParam (R := R) i * serreTateGeomInv (R := R) i = 1 := by
  classical
  ext d
  rw [serreTateTorusParam_def, add_mul, one_mul, map_add, MvPowerSeries.X_def,
    MvPowerSeries.coeff_monomial_mul, one_mul, coeff_one]
  by_cases hd0 : d = 0
  · subst hd0
    have hnle : ¬ (Finsupp.single i 1 : σ →₀ ℕ) ≤ 0 := by
      intro hle
      have h1 : (1 : ℕ) ≤ 0 := by simpa using hle i
      omega
    rw [ite_eq_right hnle, ite_eq_left rfl, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_serreTateGeomInv, add_zero]
  · rw [ite_eq_right hd0]
    by_cases hsupp : d = Finsupp.single i (d i)
    · have hdi_ne : d i ≠ 0 := by
        intro hdi0
        apply hd0
        rw [hsupp, hdi0, Finsupp.single_zero]
      have hle : Finsupp.single i 1 ≤ d := by
        intro j
        by_cases hij : j = i
        · subst hij
          rw [Finsupp.single_eq_same]
          omega
        · simp [hij]
      rw [ite_eq_left hle, coeff_serreTateGeomInv, coeff_serreTateGeomInv, ite_eq_left hsupp]
      have hsupp' : d - Finsupp.single i 1 =
          Finsupp.single i ((d - Finsupp.single i 1 : σ →₀ ℕ) i) :=
        (single_support_sub_single_one hle).mpr hsupp
      rw [ite_eq_left hsupp']
      have hsub : (d - Finsupp.single i 1 : σ →₀ ℕ) i = d i - 1 := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [hsub]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdi_ne
      rw [hk, Nat.succ_sub_one, pow_succ]
      ring
    · rw [coeff_serreTateGeomInv, ite_eq_right hsupp, zero_add]
      by_cases hle : Finsupp.single i 1 ≤ d
      · rw [ite_eq_left hle, coeff_serreTateGeomInv]
        have hnsupp' : ¬ (d - Finsupp.single i 1 =
            Finsupp.single i ((d - Finsupp.single i 1 : σ →₀ ℕ) i)) := by
          intro h'
          exact hsupp ((single_support_sub_single_one hle).mp h')
        rw [ite_eq_right hnsupp']
      · rw [ite_eq_right hle]
/-- Left geometric series identity $\bigl(\sum_{k \ge 0} (-1)^k X_i^k\bigr) \cdot (1 + X_i) = 1$
in $R[\![ X_\sigma ]\!]$. -/
@[scoped simp] theorem serreTateGeomInv_mul_torusParam {σ R : Type*} [CommRing R] (i : σ) :
    serreTateGeomInv (R := R) i * serreTateTorusParam (R := R) i = 1 := by
  rw [mul_comm, serreTateTorusParam_mul_geomInv]
/-- The bundled formal Serre--Tate torus unit
$q_i^\times \in (R[\![ X_\sigma ]\!])^\times$ with underlying series $1 + X_i$ and
inverse `serreTateGeomInv i`. -/
noncomputable def serreTateTorusUnit {σ R : Type*} [CommRing R] (i : σ) :
    (MvPowerSeries σ R)ˣ where
  val := serreTateTorusParam i
  inv := serreTateGeomInv i
  val_inv := serreTateTorusParam_mul_geomInv i
  inv_val := serreTateGeomInv_mul_torusParam i
/-- Coercion of `serreTateTorusUnit` to `MvPowerSeries σ R`. -/
@[scoped simp] theorem serreTateTorusUnit_val {σ R : Type*} [CommRing R] (i : σ) :
    ((serreTateTorusUnit (R := R) i : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) =
      serreTateTorusParam i := rfl
/-- Coercion of the inverse `(serreTateTorusUnit i)⁻¹` to `MvPowerSeries σ R`. -/
@[scoped simp] theorem serreTateTorusUnit_inv_val {σ R : Type*} [CommRing R] (i : σ) :
    (((serreTateTorusUnit (R := R) i)⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) =
      serreTateGeomInv i := rfl
/-- Agreement between the explicit geometric series `serreTateGeomInv i` and the general recursive
power-series inverse `MvPowerSeries.invOfUnit`. -/
theorem serreTateGeomInv_eq_invOfUnit {σ R : Type*} [CommRing R] (i : σ) :
    serreTateGeomInv (R := R) i =
      MvPowerSeries.invOfUnit (serreTateTorusParam (R := R) i) 1 := by
  have hmul : serreTateTorusParam (R := R) i *
      MvPowerSeries.invOfUnit (serreTateTorusParam (R := R) i) 1 = 1 := by
    apply MvPowerSeries.mul_invOfUnit
    rw [constantCoeff_serreTateTorusParam, Units.val_one]
  calc
    serreTateGeomInv (R := R) i =
        serreTateGeomInv (R := R) i *
          (serreTateTorusParam (R := R) i *
            MvPowerSeries.invOfUnit (serreTateTorusParam (R := R) i) 1) := by
      rw [hmul, mul_one]
    _ = (serreTateGeomInv (R := R) i * serreTateTorusParam (R := R) i) *
          MvPowerSeries.invOfUnit (serreTateTorusParam (R := R) i) 1 := by
      rw [mul_assoc]
    _ = MvPowerSeries.invOfUnit (serreTateTorusParam (R := R) i) 1 := by
      rw [serreTateGeomInv_mul_torusParam, one_mul]
/-- Over any nontrivial commutative ring, $q_i = 1 + X_i \ne 0$. -/
theorem serreTateTorusParam_ne_zero {σ R : Type*} [CommRing R] [Nontrivial R] (i : σ) :
    serreTateTorusParam (R := R) i ≠ 0 :=
  (isUnit_serreTateTorusParam i).ne_zero
/-- Over any nontrivial commutative ring, distinct indices determine distinct torus parameters. -/
theorem serreTateTorusParam_inj {σ R : Type*} [CommRing R] [Nontrivial R] {i j : σ} :
    serreTateTorusParam (R := R) i = serreTateTorusParam (R := R) j ↔ i = j := by
  constructor
  · intro h
    have hX : (MvPowerSeries.X i : MvPowerSeries σ R) = MvPowerSeries.X j :=
      add_left_cancel (a := (1 : MvPowerSeries σ R)) h
    exact (MvPowerSeries.X_inj (R := R)).mp hX
  · intro h
    subst h
    rfl
/-- Base-change naturality of `serreTateTorusParam` along $\varphi : R \to+* S$. -/
@[scoped simp] theorem map_serreTateTorusParam {σ R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (i : σ) :
    MvPowerSeries.map φ (serreTateTorusParam i) = serreTateTorusParam i := by
  rw [serreTateTorusParam_def, map_add, map_one, MvPowerSeries.map_X, serreTateTorusParam_def]
/-- Base-change naturality of `serreTateGeomInv` along $\varphi : R \to+* S$. -/
@[scoped simp] theorem map_serreTateGeomInv {σ R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (i : σ) :
    MvPowerSeries.map φ (serreTateGeomInv i) = serreTateGeomInv i := by
  classical
  ext d
  rw [MvPowerSeries.coeff_map, coeff_serreTateGeomInv, coeff_serreTateGeomInv]
  by_cases h : d = Finsupp.single i (d i)
  · rw [ite_eq_left h, ite_eq_left h, map_pow, map_neg, map_one]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]
/-- Bilinear Serre--Tate coordinate index type $\mathrm{Fin}\,r \times \mathrm{Fin}\,s$ of an
ordinary unitary Barsotti--Tate group of signature $(r, s)$. -/
abbrev UnitarySerreTateIdx (r s : ℕ) : Type := Fin r × Fin s
/-- Cardinality of the unitary signature-$(r, s)$ Serre--Tate coordinate index set equals $r s$. -/
theorem card_unitarySerreTateIdx (r s : ℕ) :
    Fintype.card (UnitarySerreTateIdx r s) = r * s := by
  change Fintype.card (Fin r × Fin s) = r * s
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
/-- The $(a, b)$-th formal Serre--Tate torus parameter $q_{a, b} = 1 + X_{(a, b)}$ for unitary
signature $(r, s)$. -/
noncomputable def unitaryTorusParam {R : Type*} [CommRing R] (r s : ℕ)
    (a : Fin r) (b : Fin s) : MvPowerSeries (UnitarySerreTateIdx r s) R :=
  serreTateTorusParam (a, b)
/-- Definitional unfolding of `unitaryTorusParam`. -/
theorem unitaryTorusParam_def {R : Type*} [CommRing R] (r s : ℕ)
    (a : Fin r) (b : Fin s) :
    unitaryTorusParam (R := R) r s a b = serreTateTorusParam (a, b) := rfl
/-- Bundled multiplicative unit for the $(a, b)$-th unitary Serre--Tate torus parameter. -/
noncomputable def unitaryTorusUnit {R : Type*} [CommRing R] (r s : ℕ)
    (a : Fin r) (b : Fin s) : (MvPowerSeries (UnitarySerreTateIdx r s) R)ˣ :=
  serreTateTorusUnit (a, b)
/-- Coercion of `unitaryTorusUnit` to `unitaryTorusParam`. -/
@[scoped simp] theorem unitaryTorusUnit_val {R : Type*} [CommRing R] (r s : ℕ)
    (a : Fin r) (b : Fin s) :
    ((unitaryTorusUnit (R := R) r s a b :
        (MvPowerSeries (UnitarySerreTateIdx r s) R)ˣ) :
      MvPowerSeries (UnitarySerreTateIdx r s) R) =
      unitaryTorusParam r s a b := rfl
/-- Invertibility of every unitary signature-$(r, s)$ Serre--Tate torus parameter. -/
theorem isUnit_unitaryTorusParam {R : Type*} [CommRing R] (r s : ℕ)
    (a : Fin r) (b : Fin s) :
    IsUnit (unitaryTorusParam (R := R) r s a b) :=
  isUnit_serreTateTorusParam (a, b)

end TorusParameters

/-! ### Part 2: Invariant Logarithmic Derivations and Coordinate Eigenfunctions -/

section InvariantDerivations

/-- Formal partial derivatives on `MvPowerSeries σ R` commute pairwise for all coordinates
$i, j \in \sigma$. -/
theorem pderiv_comm {σ R : Type*} [CommRing R] (i j : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  by_cases hij : i = j
  · subst hij
    rfl
  · ext d
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
      MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
    have hdj : (d + Finsupp.single i 1 : σ →₀ ℕ) j = d j := by simp [hij]
    have hdi : (d + Finsupp.single j 1 : σ →₀ ℕ) i = d i := by
      have hji : j ≠ i := Ne.symm hij
      simp [hji]
    have hadd : d + Finsupp.single i 1 + Finsupp.single j 1 =
        d + Finsupp.single j 1 + Finsupp.single i 1 := by
      rw [add_right_comm]
    rw [hdj, hdi, hadd]
    ring
/-- Finite-product Leibniz rule for any $R$-derivation $\delta : \mathrm{Derivation}\,R\,A\,A$ over
a commutative $R$-algebra $A$. -/
theorem derivation_prod {R A α : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq α] (δ : Derivation R A A) (s : Finset α) (f : α → A) :
    δ (∏ a ∈ s, f a) = ∑ a ∈ s, δ (f a) * ∏ b ∈ s.erase a, f b := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Derivation.map_one_eq_zero]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum]
    have hrest :
        ∑ a ∈ s, f x * (δ (f a) * ∏ b ∈ s.erase a, f b) =
          ∑ a ∈ s, δ (f a) * ∏ b ∈ (insert x s).erase a, f b := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      have hne : x ≠ a := (ne_of_mem_of_not_mem ha hx).symm
      have hxmem : x ∉ s.erase a := fun hmem ↦ hx (Finset.mem_of_mem_erase hmem)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hxmem]
      ring
    rw [hrest, mul_comm (∏ a ∈ s, f a) (δ (f x)), add_comm]
/-- The $i$-th Katz--Serre--Tate invariant logarithmic derivation
$D_i = q_i \cdot \partial_{X_i} = (1 + X_i)\,\partial_{X_i}$ on
$R[\![ X_\sigma ]\!]$. -/
noncomputable def serreTateDeriv {σ R : Type*} [CommRing R] (i : σ) :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  serreTateTorusParam (R := R) i • MvPowerSeries.pderiv (R := R) i
/-- Definitional expansion of `serreTateDeriv` as
`serreTateTorusParam i • MvPowerSeries.pderiv i`. -/
theorem serreTateDeriv_def {σ R : Type*} [CommRing R] (i : σ) :
    serreTateDeriv (R := R) i =
      serreTateTorusParam (R := R) i • MvPowerSeries.pderiv (R := R) i := rfl
/-- Pointwise action of `serreTateDeriv i` as multiplication of `MvPowerSeries.pderiv i` by
`serreTateTorusParam i`. -/
theorem serreTateDeriv_apply {σ R : Type*} [CommRing R] (i : σ) (f : MvPowerSeries σ R) :
    serreTateDeriv i f = serreTateTorusParam i * MvPowerSeries.pderiv i f := by
  rw [serreTateDeriv_def, _root_.smul_apply, smul_eq_mul]
/-- Explicit coordinate formula $D_i(f) = (1 + X_i)\,\partial_{X_i} f$. -/
theorem serreTateDeriv_apply_one_add_X {σ R : Type*} [CommRing R] (i : σ)
    (f : MvPowerSeries σ R) :
    serreTateDeriv i f = (1 + MvPowerSeries.X i) * MvPowerSeries.pderiv i f := by
  rw [serreTateDeriv_apply, serreTateTorusParam_def]
/-- The $(a, b)$-th Katz--Serre--Tate invariant logarithmic derivation $D_{a,b}$ on the unitary
signature-$(r, s)$ deformation ring. -/
noncomputable def unitarySerreTateDeriv {R : Type*} [CommRing R] (r s : ℕ)
    (a : Fin r) (b : Fin s) :
    Derivation R (MvPowerSeries (UnitarySerreTateIdx r s) R)
      (MvPowerSeries (UnitarySerreTateIdx r s) R) :=
  serreTateDeriv (a, b)
/-- Definitional unfolding of `unitarySerreTateDeriv`. -/
theorem unitarySerreTateDeriv_def {R : Type*} [CommRing R] (r s : ℕ)
    (a : Fin r) (b : Fin s) :
    unitarySerreTateDeriv (R := R) r s a b = serreTateDeriv (a, b) := rfl

theorem serreTateDeriv_zero {σ R : Type*} [CommRing R] (i : σ) :
    serreTateDeriv i (0 : MvPowerSeries σ R) = 0 :=
  map_zero (serreTateDeriv i)
theorem serreTateDeriv_one {σ R : Type*} [CommRing R] (i : σ) :
    serreTateDeriv i (1 : MvPowerSeries σ R) = 0 :=
  Derivation.map_one_eq_zero (serreTateDeriv i)
@[scoped simp] theorem serreTateDeriv_C {σ R : Type*} [CommRing R] (i : σ) (r : R) :
    serreTateDeriv i (MvPowerSeries.C r : MvPowerSeries σ R) = 0 := by
  rw [serreTateDeriv_apply, MvPowerSeries.pderiv_C, mul_zero]
theorem serreTateDeriv_natCast {σ R : Type*} [CommRing R] (i : σ) (n : ℕ) :
    serreTateDeriv i (n : MvPowerSeries σ R) = 0 :=
  Derivation.map_natCast (serreTateDeriv (R := R) i) n
theorem serreTateDeriv_intCast {σ R : Type*} [CommRing R] (i : σ) (z : ℤ) :
    serreTateDeriv i (z : MvPowerSeries σ R) = 0 :=
  Derivation.map_intCast (serreTateDeriv (R := R) i) z
theorem serreTateDeriv_add {σ R : Type*} [CommRing R] (i : σ) (f g : MvPowerSeries σ R) :
    serreTateDeriv i (f + g) = serreTateDeriv i f + serreTateDeriv i g :=
  map_add (serreTateDeriv i) f g
theorem serreTateDeriv_neg {σ R : Type*} [CommRing R] (i : σ) (f : MvPowerSeries σ R) :
    serreTateDeriv i (-f) = -serreTateDeriv i f :=
  map_neg (serreTateDeriv i) f
theorem serreTateDeriv_sub {σ R : Type*} [CommRing R] (i : σ) (f g : MvPowerSeries σ R) :
    serreTateDeriv i (f - g) = serreTateDeriv i f - serreTateDeriv i g :=
  map_sub (serreTateDeriv i) f g
theorem serreTateDeriv_smul {σ R : Type*} [CommRing R] (i : σ) (c : R)
    (f : MvPowerSeries σ R) :
    serreTateDeriv i (c • f) = c • serreTateDeriv i f :=
  Derivation.map_smul (serreTateDeriv i) c f
theorem serreTateDeriv_C_mul {σ R : Type*} [CommRing R] (i : σ) (c : R)
    (f : MvPowerSeries σ R) :
    serreTateDeriv i (MvPowerSeries.C c * f) = MvPowerSeries.C c * serreTateDeriv i f := by
  rw [← MvPowerSeries.smul_eq_C_mul, serreTateDeriv_smul, MvPowerSeries.smul_eq_C_mul]
theorem serreTateDeriv_sum {σ R α : Type*} [CommRing R] (i : σ) (s : Finset α)
    (f : α → MvPowerSeries σ R) :
    serreTateDeriv i (∑ a ∈ s, f a) = ∑ a ∈ s, serreTateDeriv i (f a) :=
  map_sum (serreTateDeriv i) f s
theorem serreTateDeriv_leibniz {σ R : Type*} [CommRing R] (i : σ)
    (f g : MvPowerSeries σ R) :
    serreTateDeriv i (f * g) = f • serreTateDeriv i g + g • serreTateDeriv i f :=
  (serreTateDeriv i).leibniz f g
/-- Ring-form Leibniz product rule $D_i(fg) = D_i(f) g + f D_i(g)$ for `serreTateDeriv`. -/
theorem serreTateDeriv_mul {σ R : Type*} [CommRing R] (i : σ) (f g : MvPowerSeries σ R) :
    serreTateDeriv i (f * g) = serreTateDeriv i f * g + f * serreTateDeriv i g := by
  rw [serreTateDeriv_leibniz, smul_eq_mul, smul_eq_mul, mul_comm g (serreTateDeriv i f), add_comm]
/-- Power rule $D_i(f^n) = n f^{n - 1} D_i(f)$ for `serreTateDeriv`. -/
theorem serreTateDeriv_pow {σ R : Type*} [CommRing R] (i : σ)
    (f : MvPowerSeries σ R) (n : ℕ) :
    serreTateDeriv i (f ^ n) = (n : MvPowerSeries σ R) * f ^ (n - 1) * serreTateDeriv i f := by
  rw [(serreTateDeriv i).leibniz_pow f n, smul_eq_mul, nsmul_eq_mul, mul_assoc]
/-- Finite-product Leibniz rule for `serreTateDeriv`. -/
theorem serreTateDeriv_prod {σ R α : Type*} [CommRing R] [DecidableEq α] (i : σ)
    (s : Finset α) (f : α → MvPowerSeries σ R) :
    serreTateDeriv i (∏ a ∈ s, f a) =
      ∑ a ∈ s, serreTateDeriv i (f a) * ∏ b ∈ s.erase a, f b :=
  derivation_prod (serreTateDeriv i) s f
/-- Logarithmic inverse rule $D_i(u^{-1}) = -(u^{-1})^2 D_i(u)$ on units of
$R[\![ X_\sigma ]\!]$. -/
theorem serreTateDeriv_units_inv {σ R : Type*} [CommRing R] (i : σ)
    (u : (MvPowerSeries σ R)ˣ) :
    serreTateDeriv i (↑u⁻¹ : MvPowerSeries σ R) =
      -(↑u⁻¹ : MvPowerSeries σ R) ^ 2 * serreTateDeriv i u := by
  have h := (serreTateDeriv i).leibniz_of_mul_eq_one u.inv_mul
  simpa [smul_eq_mul] using h
/-- **Exact multi-index coefficient formula for `serreTateDeriv`**:
for every $d \in \mathbb{N}^{(\sigma)}$,
$\mathrm{coeff}_d(D_i f) = \mathrm{coeff}_{d + e_i}(f)(d_i + 1) + \mathrm{coeff}_d(f)\,d_i$. -/
theorem coeff_serreTateDeriv {σ R : Type*} [CommRing R] (i : σ)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (serreTateDeriv i f) =
      MvPowerSeries.coeff (d + Finsupp.single i 1) f * ((d i : R) + 1) +
        MvPowerSeries.coeff d f * (d i : R) := by
  rw [serreTateDeriv_apply_one_add_X, add_mul, one_mul, map_add, MvPowerSeries.coeff_pderiv,
    MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
  congr 1
  by_cases hdi : d i = 0
  · have hnle : ¬ Finsupp.single i 1 ≤ d := by
      intro hle
      have h1 : 1 ≤ d i := by simpa using hle i
      omega
    rw [ite_eq_right hnle, hdi, Nat.cast_zero, mul_zero]
  · have hle : Finsupp.single i 1 ≤ d := by
      intro j
      by_cases hij : j = i
      · subst hij
        rw [Finsupp.single_eq_same]
        omega
      · simp [hij]
    rw [ite_eq_left hle, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le hle]
    have hsub : (d - Finsupp.single i 1 : σ →₀ ℕ) i = d i - 1 := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [hsub]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdi
    rw [hk, Nat.succ_sub_one, Nat.cast_succ]
/-- Because $q_i = 1 + X_i$ is a unit in $R[\![ X_\sigma ]\!]$, the kernel of
`serreTateDeriv i` coincides identically with the kernel of `MvPowerSeries.pderiv i` over every
commutative ring $R$. -/
theorem serreTateDeriv_eq_zero_iff_pderiv_eq_zero {σ R : Type*} [CommRing R] (i : σ)
    (f : MvPowerSeries σ R) :
    serreTateDeriv i f = 0 ↔ MvPowerSeries.pderiv i f = 0 := by
  constructor
  · intro h
    calc
      MvPowerSeries.pderiv i f =
          (serreTateGeomInv i * serreTateTorusParam i) * MvPowerSeries.pderiv i f := by
        rw [serreTateGeomInv_mul_torusParam, one_mul]
      _ = serreTateGeomInv i * serreTateDeriv i f := by
        rw [mul_assoc, serreTateDeriv_apply]
      _ = 0 := by
        rw [h, mul_zero]
  · intro h
    rw [serreTateDeriv_apply, h, mul_zero]
/-- Extensionality by constant term and invariant logarithmic derivatives over rings with unique
division by nonzero positive integers. -/
theorem serreTateDeriv_ext {σ R : Type*} [CommRing R] [HasUniqueDiv R]
    {f g : MvPowerSeries σ R}
    (hD : ∀ i : σ, serreTateDeriv i f = serreTateDeriv i g)
    (hc : MvPowerSeries.constantCoeff f = MvPowerSeries.constantCoeff g) :
    f = g := by
  apply MvPowerSeries.pderiv.ext _ hc
  intro i
  have hsub : serreTateDeriv i (f - g) = 0 := by
    rw [serreTateDeriv_sub, hD i, sub_self]
  have hp : MvPowerSeries.pderiv i (f - g) = 0 :=
    (serreTateDeriv_eq_zero_iff_pderiv_eq_zero i (f - g)).mp hsub
  rw [map_sub, sub_eq_zero] at hp
  exact hp
/-- Diagonal action on additive coordinates: $D_i(X_i) = q_i = 1 + X_i$. -/
@[scoped simp] theorem serreTateDeriv_X_self {σ R : Type*} [CommRing R] (i : σ) :
    serreTateDeriv i (MvPowerSeries.X i : MvPowerSeries σ R) = serreTateTorusParam i := by
  rw [serreTateDeriv_apply, MvPowerSeries.pderiv_X_self, mul_one]
/-- Off-diagonal action on additive coordinates: $D_i(X_j) = 0$ for $j \ne i$. -/
@[scoped simp] theorem serreTateDeriv_X_of_ne {σ R : Type*} [CommRing R] {i j : σ} (h : j ≠ i) :
    serreTateDeriv i (MvPowerSeries.X j : MvPowerSeries σ R) = 0 := by
  rw [serreTateDeriv_apply, MvPowerSeries.pderiv_X_of_ne h, mul_zero]
/-- Kronecker-delta formula for $D_i(X_j)$ when $\sigma$ has decidable equality. -/
theorem serreTateDeriv_X {σ R : Type*} [CommRing R] [DecidableEq σ] (i j : σ) :
    serreTateDeriv i (MvPowerSeries.X j : MvPowerSeries σ R) =
      if j = i then serreTateTorusParam i else 0 := by
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl, serreTateDeriv_X_self]
  · rw [ite_eq_right h, serreTateDeriv_X_of_ne h]
/-- Fundamental eigenfunction law $D_i(q_i) = q_i$ on the $i$-th torus coordinate. -/
@[scoped simp] theorem serreTateDeriv_torusParam_self {σ R : Type*} [CommRing R] (i : σ) :
    serreTateDeriv i (serreTateTorusParam (R := R) i) = serreTateTorusParam i := by
  conv_lhs => rw [serreTateTorusParam_def]
  rw [serreTateDeriv_add, serreTateDeriv_one, serreTateDeriv_X_self, zero_add]
/-- Off-diagonal vanishing $D_i(q_j) = 0$ for $j \ne i$. -/
@[scoped simp]
theorem serreTateDeriv_torusParam_of_ne {σ R : Type*} [CommRing R] {i j : σ} (h : j ≠ i) :
    serreTateDeriv i (serreTateTorusParam (R := R) j) = 0 := by
  rw [serreTateTorusParam_def, serreTateDeriv_add, serreTateDeriv_one,
    serreTateDeriv_X_of_ne h, add_zero]
/-- Kronecker-delta formula for $D_i(q_j)$ when $\sigma$ has decidable equality. -/
theorem serreTateDeriv_torusParam {σ R : Type*} [CommRing R] [DecidableEq σ] (i j : σ) :
    serreTateDeriv i (serreTateTorusParam (R := R) j) =
      if j = i then serreTateTorusParam i else 0 := by
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl, serreTateDeriv_torusParam_self]
  · rw [ite_eq_right h, serreTateDeriv_torusParam_of_ne h]
/-- Eigenfunction identity $D_i(q_i^m) = m q_i^m$ for all $m \in \mathbb{N}$. -/
theorem serreTateDeriv_torusParam_pow {σ R : Type*} [CommRing R] (i : σ) (m : ℕ) :
    serreTateDeriv i (serreTateTorusParam (R := R) i ^ m) =
      (m : MvPowerSeries σ R) * serreTateTorusParam (R := R) i ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, serreTateDeriv_one, Nat.cast_zero, zero_mul]
  | succ m ih =>
    rw [pow_succ, serreTateDeriv_mul, ih, serreTateDeriv_torusParam_self, Nat.cast_succ]
    ring
/-- Off-diagonal power vanishing $D_i(q_j^m) = 0$ for $j \ne i$. -/
theorem serreTateDeriv_torusParam_pow_of_ne {σ R : Type*} [CommRing R] {i j : σ}
    (h : j ≠ i) (m : ℕ) :
    serreTateDeriv i (serreTateTorusParam (R := R) j ^ m) = 0 := by
  rw [serreTateDeriv_pow, serreTateDeriv_torusParam_of_ne h, mul_zero]
/-- Inverse eigenfunction identity $D_i(g_i) = -g_i$ on `serreTateGeomInv i`. -/
@[scoped simp] theorem serreTateDeriv_geomInv_self {σ R : Type*} [CommRing R] (i : σ) :
    serreTateDeriv i (serreTateGeomInv (R := R) i) = -serreTateGeomInv (R := R) i := by
  have h := serreTateDeriv_units_inv i (serreTateTorusUnit (R := R) i)
  rw [serreTateTorusUnit_inv_val, serreTateTorusUnit_val, serreTateDeriv_torusParam_self] at h
  rw [h, sq, neg_mul, mul_assoc, serreTateGeomInv_mul_torusParam, mul_one]
/-- Off-diagonal vanishing $D_i(g_j) = 0$ on `serreTateGeomInv j` for $j \ne i$. -/
@[scoped simp]
theorem serreTateDeriv_geomInv_of_ne {σ R : Type*} [CommRing R] {i j : σ} (h : j ≠ i) :
    serreTateDeriv i (serreTateGeomInv (R := R) j) = 0 := by
  have hinv := serreTateDeriv_units_inv i (serreTateTorusUnit (R := R) j)
  rw [serreTateTorusUnit_inv_val, serreTateTorusUnit_val,
    serreTateDeriv_torusParam_of_ne h, mul_zero] at hinv
  exact hinv
/-- Integer torus-character eigenfunction law $D_i((q_i^\times)^z) = z \cdot (q_i^\times)^z$ for
all $z \in \mathbb{Z}$. -/
theorem serreTateDeriv_torusUnit_zpow_self {σ R : Type*} [CommRing R] (i : σ) (z : ℤ) :
    serreTateDeriv i (((serreTateTorusUnit (R := R) i ^ z : (MvPowerSeries σ R)ˣ) :
        MvPowerSeries σ R)) =
      (z : MvPowerSeries σ R) *
        ((serreTateTorusUnit (R := R) i ^ z : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) := by
  cases z with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, serreTateTorusUnit_val,
      serreTateDeriv_torusParam_pow, Int.cast_natCast]
  | negSucc m =>
    have hval :
        (((serreTateTorusUnit (R := R) i ^ Int.negSucc m : (MvPowerSeries σ R)ˣ) :
            MvPowerSeries σ R)) =
          serreTateGeomInv (R := R) i ^ (m + 1) := by
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, serreTateTorusUnit_inv_val]
    rw [hval, serreTateDeriv_pow, serreTateDeriv_geomInv_self]
    have hpow :
        serreTateGeomInv (R := R) i ^ m * (-serreTateGeomInv (R := R) i) =
          -(serreTateGeomInv (R := R) i ^ (m + 1)) := by
      rw [pow_succ]
      ring
    rw [Nat.add_sub_cancel, mul_assoc, hpow, Int.cast_negSucc]
    ring
/-- Off-diagonal integer torus-character vanishing $D_i((q_j^\times)^z) = 0$ for $j \ne i$. -/
theorem serreTateDeriv_torusUnit_zpow_of_ne {σ R : Type*} [CommRing R] {i j : σ}
    (h : j ≠ i) (z : ℤ) :
    serreTateDeriv i (((serreTateTorusUnit (R := R) j ^ z : (MvPowerSeries σ R)ˣ) :
        MvPowerSeries σ R)) = 0 := by
  cases z with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, serreTateTorusUnit_val,
      serreTateDeriv_torusParam_pow_of_ne h]
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, serreTateTorusUnit_inv_val,
      serreTateDeriv_pow, serreTateDeriv_geomInv_of_ne h, mul_zero]
/-- **Pairwise commutativity of Katz--Serre--Tate invariant derivations**:
$D_i(D_j f) = D_j(D_i f)$ for all $i, j \in \sigma$ and $f \in R[\![ X_\sigma ]\!]$. -/
theorem serreTateDeriv_comm {σ R : Type*} [CommRing R] (i j : σ) (f : MvPowerSeries σ R) :
    serreTateDeriv i (serreTateDeriv j f) = serreTateDeriv j (serreTateDeriv i f) := by
  by_cases hij : i = j
  · subst hij
    rfl
  · have hpj : MvPowerSeries.pderiv i (serreTateTorusParam (R := R) j) = 0 :=
      (serreTateDeriv_eq_zero_iff_pderiv_eq_zero i _).mp
        (serreTateDeriv_torusParam_of_ne (Ne.symm hij))
    have hpi : MvPowerSeries.pderiv j (serreTateTorusParam (R := R) i) = 0 :=
      (serreTateDeriv_eq_zero_iff_pderiv_eq_zero j _).mp
        (serreTateDeriv_torusParam_of_ne hij)
    calc
      serreTateDeriv i (serreTateDeriv j f) =
          serreTateTorusParam i *
            MvPowerSeries.pderiv i (serreTateTorusParam j * MvPowerSeries.pderiv j f) := by
        rw [serreTateDeriv_apply, serreTateDeriv_apply]
      _ = serreTateTorusParam i *
            (serreTateTorusParam j * MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f)) := by
        rw [(MvPowerSeries.pderiv i).leibniz, smul_eq_mul, smul_eq_mul, hpj, mul_zero, add_zero]
      _ = serreTateTorusParam j *
            (serreTateTorusParam i * MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f)) := by
        rw [pderiv_comm i j f]
        ring
      _ = serreTateDeriv j (serreTateDeriv i f) := by
        rw [serreTateDeriv_apply, serreTateDeriv_apply, (MvPowerSeries.pderiv j).leibniz,
          smul_eq_mul, smul_eq_mul, hpi, mul_zero, add_zero]
/-- Vanishing of the Lie commutator bracket $[D_i, D_j] = 0$ in the Lie algebra
`Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)`. -/
@[scoped simp] theorem lie_serreTateDeriv {σ R : Type*} [CommRing R] (i j : σ) :
    ⁅serreTateDeriv (R := R) i, serreTateDeriv (R := R) j⁆ = 0 := by
  ext f
  rw [Derivation.commutator_apply, serreTateDeriv_comm, sub_self]
  rfl
/-- Commutativity of unitary signature-$(r, s)$ invariant derivations $D_{a_1, b_1}$ and
$D_{a_2, b_2}$. -/
theorem unitarySerreTateDeriv_comm {R : Type*} [CommRing R] (r s : ℕ)
    (a₁ a₂ : Fin r) (b₁ b₂ : Fin s)
    (f : MvPowerSeries (UnitarySerreTateIdx r s) R) :
    unitarySerreTateDeriv r s a₁ b₁ (unitarySerreTateDeriv r s a₂ b₂ f) =
      unitarySerreTateDeriv r s a₂ b₂ (unitarySerreTateDeriv r s a₁ b₁ f) :=
  serreTateDeriv_comm (a₁, b₁) (a₂, b₂) f

end InvariantDerivations

/-! ### Part 3: Special Fiber Augmentation and Multi-Index Serre--Tate Jets -/

section OriginAndMultiIndexJets

/-- The special-fiber origin evaluation (augmentation) homomorphism
$\mathrm{ev}_0 : R[\![ X_\sigma ]\!] \to_{\mathrm{Alg}} R$ sending each formal power
series $f$ to its constant term $f(0) = \mathrm{coeff}_0(f)$. -/
noncomputable def originEval {σ R : Type*} [CommRing R] : MvPowerSeries σ R →ₐ[R] R where
  toRingHom := MvPowerSeries.constantCoeff
  commutes' r := by
    rw [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      MonoidHom.coe_ofClass, ← MvPowerSeries.c_eq_algebraMap, constantCoeff_C]
    rfl
/-- Underlying ring homomorphism of `originEval` is `MvPowerSeries.constantCoeff`. -/
theorem originEval_def {σ R : Type*} [CommRing R] :
    (originEval (σ := σ) (R := R)).toRingHom = MvPowerSeries.constantCoeff := rfl
/-- Pointwise evaluation of `originEval` as `MvPowerSeries.constantCoeff`. -/
theorem originEval_apply {σ R : Type*} [CommRing R] (f : MvPowerSeries σ R) :
    originEval f = MvPowerSeries.constantCoeff f := rfl

@[scoped simp] theorem originEval_C {σ R : Type*} [CommRing R] (r : R) :
    originEval (MvPowerSeries.C r : MvPowerSeries σ R) = r := rfl
@[scoped simp] theorem originEval_X {σ R : Type*} [CommRing R] (i : σ) :
    originEval (MvPowerSeries.X i : MvPowerSeries σ R) = 0 := constantCoeff_X i
@[scoped simp] theorem originEval_torusParam {σ R : Type*} [CommRing R] (i : σ) :
    originEval (serreTateTorusParam (R := R) i) = 1 :=
  constantCoeff_serreTateTorusParam i
@[scoped simp] theorem originEval_geomInv {σ R : Type*} [CommRing R] (i : σ) :
    originEval (serreTateGeomInv (R := R) i) = 1 :=
  constantCoeff_serreTateGeomInv i
/-- At the origin $X = 0$, every integer power $(q_i^\times)^z$ evaluates to $1 \in R$. -/
@[scoped simp] theorem originEval_torusUnit_zpow {σ R : Type*} [CommRing R] (i : σ) (z : ℤ) :
    originEval (((serreTateTorusUnit (R := R) i ^ z : (MvPowerSeries σ R)ˣ) :
        MvPowerSeries σ R)) = 1 := by
  cases z with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, serreTateTorusUnit_val,
      map_pow, originEval_torusParam, one_pow]
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, serreTateTorusUnit_inv_val,
      map_pow, originEval_geomInv, one_pow]
/-- Origin evaluation of the formal partial derivative $\partial_{X_i} f$ extracts the linear
monomial coefficient $\mathrm{coeff}_{e_i}(f)$. -/
theorem originEval_pderiv {σ R : Type*} [CommRing R] (i : σ) (f : MvPowerSeries σ R) :
    originEval (MvPowerSeries.pderiv i f) = MvPowerSeries.coeff (Finsupp.single i 1) f := by
  rw [originEval_apply, ← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv,
    zero_add, Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one]
/-- **First-order Serre--Tate tangent extraction**: evaluating $D_i f = (1 + X_i)\,\partial_{X_i} f$
at the origin $X = 0$ extracts the exact linear Taylor coefficient $\mathrm{coeff}_{e_i}(f)$. -/
@[scoped simp] theorem originEval_serreTateDeriv {σ R : Type*} [CommRing R] (i : σ)
    (f : MvPowerSeries σ R) :
    originEval (serreTateDeriv i f) = MvPowerSeries.coeff (Finsupp.single i 1) f := by
  rw [originEval_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_serreTateDeriv,
    zero_add, Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one, mul_zero, add_zero]
/-- At first order at the origin, the invariant Serre--Tate operator $D_i$ agrees with the naive
partial derivative $\partial_{X_i}$. -/
theorem originEval_serreTateDeriv_eq_originEval_pderiv {σ R : Type*} [CommRing R] (i : σ)
    (f : MvPowerSeries σ R) :
    originEval (serreTateDeriv i f) = originEval (MvPowerSeries.pderiv i f) := by
  rw [originEval_serreTateDeriv, originEval_pderiv]
/-- The $i$-th first-order Serre--Tate tangent functional
$\tau_i : R[\![ X_\sigma ]\!] \to_R R$ given by $\tau_i(f) = \mathrm{ev}_0(D_i f)$. -/
noncomputable def serreTateTangent {σ R : Type*} [CommRing R] (i : σ) :
    MvPowerSeries σ R →ₗ[R] R :=
  (originEval (σ := σ) (R := R)).toLinearMap.comp (serreTateDeriv (R := R) i).toLinearMap
/-- Pointwise evaluation of `serreTateTangent` as `originEval (serreTateDeriv i f)`. -/
theorem serreTateTangent_apply {σ R : Type*} [CommRing R] (i : σ)
    (f : MvPowerSeries σ R) :
    serreTateTangent i f = originEval (serreTateDeriv i f) := rfl
/-- Identification of `serreTateTangent i f` with the linear Taylor coefficient
$\mathrm{coeff}_{e_i}(f)$. -/
theorem serreTateTangent_eq_coeff {σ R : Type*} [CommRing R] (i : σ)
    (f : MvPowerSeries σ R) :
    serreTateTangent i f = MvPowerSeries.coeff (Finsupp.single i 1) f :=
  originEval_serreTateDeriv i f

@[scoped simp] theorem serreTateTangent_C {σ R : Type*} [CommRing R] (i : σ) (r : R) :
    serreTateTangent i (MvPowerSeries.C r : MvPowerSeries σ R) = 0 := by
  rw [serreTateTangent_apply, serreTateDeriv_C, map_zero]
@[scoped simp] theorem serreTateTangent_X_self {σ R : Type*} [CommRing R] (i : σ) :
    serreTateTangent i (MvPowerSeries.X i : MvPowerSeries σ R) = 1 := by
  rw [serreTateTangent_apply, serreTateDeriv_X_self, originEval_torusParam]
@[scoped simp] theorem serreTateTangent_X_of_ne {σ R : Type*} [CommRing R] {i j : σ} (h : j ≠ i) :
    serreTateTangent i (MvPowerSeries.X j : MvPowerSeries σ R) = 0 := by
  rw [serreTateTangent_apply, serreTateDeriv_X_of_ne h, map_zero]
@[scoped simp] theorem serreTateTangent_torusParam_self {σ R : Type*} [CommRing R] (i : σ) :
    serreTateTangent i (serreTateTorusParam (R := R) i) = 1 := by
  rw [serreTateTangent_apply, serreTateDeriv_torusParam_self, originEval_torusParam]
@[scoped simp]
theorem serreTateTangent_torusParam_of_ne {σ R : Type*} [CommRing R] {i j : σ} (h : j ≠ i) :
    serreTateTangent i (serreTateTorusParam (R := R) j) = 0 := by
  rw [serreTateTangent_apply, serreTateDeriv_torusParam_of_ne h, map_zero]
/-- Pointed Leibniz derivation law at the origin:
$\tau_i(fg) = \mathrm{ev}_0(f)\,\tau_i(g) + \mathrm{ev}_0(g)\,\tau_i(f)$. -/
theorem serreTateTangent_mul {σ R : Type*} [CommRing R] (i : σ)
    (f g : MvPowerSeries σ R) :
    serreTateTangent i (f * g) =
      originEval f * serreTateTangent i g + originEval g * serreTateTangent i f := by
  rw [serreTateTangent_apply, serreTateDeriv_leibniz, map_add, smul_eq_mul, smul_eq_mul,
    map_mul, map_mul, serreTateTangent_apply, serreTateTangent_apply]
/-- Mixed second-order Serre--Tate jet at the origin for distinct coordinates $i \ne j$:
$\mathrm{ev}_0(D_i(D_j f)) = \mathrm{coeff}_{e_i + e_j}(f)$. -/
theorem originEval_serreTateDeriv_twice_of_ne {σ R : Type*} [CommRing R] {i j : σ}
    (hij : i ≠ j) (f : MvPowerSeries σ R) :
    originEval (serreTateDeriv i (serreTateDeriv j f)) =
      MvPowerSeries.coeff (Finsupp.single i 1 + Finsupp.single j 1) f := by
  rw [originEval_serreTateDeriv, coeff_serreTateDeriv]
  have h0 : (Finsupp.single i 1 : σ →₀ ℕ) j = 0 := Finsupp.single_eq_of_ne hij.symm
  rw [h0, Nat.cast_zero, zero_add, mul_one, mul_zero, add_zero]
/-- Diagonal second-order Serre--Tate jet at the origin:
$\mathrm{ev}_0(D_i(D_i f)) = 2\,\mathrm{coeff}_{2 e_i}(f) + \mathrm{coeff}_{e_i}(f)$. -/
theorem originEval_serreTateDeriv_twice_self {σ R : Type*} [CommRing R] (i : σ)
    (f : MvPowerSeries σ R) :
    originEval (serreTateDeriv i (serreTateDeriv i f)) =
      2 * MvPowerSeries.coeff (Finsupp.single i 2) f +
        MvPowerSeries.coeff (Finsupp.single i 1) f := by
  rw [originEval_serreTateDeriv, coeff_serreTateDeriv, ← Finsupp.single_add,
    Finsupp.single_eq_same]
  norm_num
  ring
/-- Iterated composition $D_L(f) = D_{i_1}(\cdots D_{i_k}(f)\cdots)$ along a coordinate word
$L : \mathrm{List}\,\sigma$. -/
noncomputable def serreTateListDeriv {σ R : Type*} [CommRing R] :
    List σ → MvPowerSeries σ R → MvPowerSeries σ R
  | [], f => f
  | i :: L, f => serreTateDeriv i (serreTateListDeriv L f)

@[scoped simp] theorem serreTateListDeriv_nil {σ R : Type*} [CommRing R] (f : MvPowerSeries σ R) :
    serreTateListDeriv ([] : List σ) f = f := rfl
@[scoped simp] theorem serreTateListDeriv_cons {σ R : Type*} [CommRing R] (i : σ) (L : List σ)
    (f : MvPowerSeries σ R) :
    serreTateListDeriv (i :: L) f = serreTateDeriv i (serreTateListDeriv L f) := rfl
/-- Word concatenation law $D_{L_1 \mathbin{+\!\!+} L_2}(f) = D_{L_1}(D_{L_2}(f))$. -/
theorem serreTateListDeriv_append {σ R : Type*} [CommRing R] (L₁ L₂ : List σ)
    (f : MvPowerSeries σ R) :
    serreTateListDeriv (L₁ ++ L₂) f =
      serreTateListDeriv L₁ (serreTateListDeriv L₂ f) := by
  induction L₁ with
  | nil => rfl
  | cons i L₁ ih =>
    rw [List.cons_append, serreTateListDeriv_cons, serreTateListDeriv_cons, ih]
/-- **Permutation invariance of iterated Serre--Tate derivations**: if $L_1 \sim L_2$ as lists,
then $D_{L_1}(f) = D_{L_2}(f)$. -/
theorem serreTateListDeriv_perm {σ R : Type*} [CommRing R] {L₁ L₂ : List σ}
    (hp : L₁.Perm L₂) (f : MvPowerSeries σ R) :
    serreTateListDeriv L₁ f = serreTateListDeriv L₂ f := by
  induction hp generalizing f with
  | nil => rfl
  | cons i _ ih =>
    rw [serreTateListDeriv_cons, serreTateListDeriv_cons, ih f]
  | swap i j L =>
    rw [serreTateListDeriv_cons, serreTateListDeriv_cons, serreTateListDeriv_cons,
      serreTateListDeriv_cons, serreTateDeriv_comm]
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ f).trans (ih₂ f)

theorem serreTateListDeriv_zero_val {σ R : Type*} [CommRing R] (L : List σ) :
    serreTateListDeriv L (0 : MvPowerSeries σ R) = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [serreTateListDeriv_cons, ih, serreTateDeriv_zero]
theorem serreTateListDeriv_add {σ R : Type*} [CommRing R] (L : List σ)
    (f g : MvPowerSeries σ R) :
    serreTateListDeriv L (f + g) = serreTateListDeriv L f + serreTateListDeriv L g := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [serreTateListDeriv_cons, serreTateListDeriv_cons, serreTateListDeriv_cons,
      ih, serreTateDeriv_add]
theorem serreTateListDeriv_smul {σ R : Type*} [CommRing R] (L : List σ) (c : R)
    (f : MvPowerSeries σ R) :
    serreTateListDeriv L (c • f) = c • serreTateListDeriv L f := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [serreTateListDeriv_cons, serreTateListDeriv_cons, ih, serreTateDeriv_smul]

private lemma multisetLift_add_multiset {σ R : Type*} [CommRing R] (m₁ m₂ : Multiset σ)
    (f : MvPowerSeries σ R) :
    Quotient.liftOn (m₁ + m₂) (fun L ↦ serreTateListDeriv L f)
        (fun _ _ hp ↦ serreTateListDeriv_perm hp f) =
      Quotient.liftOn m₁
        (fun L₁ ↦ serreTateListDeriv L₁
          (Quotient.liftOn m₂ (fun L₂ ↦ serreTateListDeriv L₂ f)
            (fun _ _ hp ↦ serreTateListDeriv_perm hp f)))
        (fun _ _ hp ↦ serreTateListDeriv_perm hp _) :=
  Quotient.inductionOn₂ m₁ m₂ (fun L₁ L₂ ↦ serreTateListDeriv_append L₁ L₂ f)
/-- Underlying function of the multi-index Serre--Tate differential operator $D^\alpha$ for
$\alpha \in \mathbb{N}^{(\sigma)}$, descended via `Quotient.liftOn` from `serreTateListDeriv`. -/
noncomputable def serreTateMultiDerivFun {σ R : Type*} [CommRing R] (α : σ →₀ ℕ)
    (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  Quotient.liftOn α.toMultiset (fun L ↦ serreTateListDeriv L f)
    (fun _ _ hp ↦ serreTateListDeriv_perm hp f)
/-- Bundled $R$-linear multi-index Serre--Tate differential operator
$D^\alpha : R[\![ X_\sigma ]\!] \to_R R[\![ X_\sigma ]\!]$ for
$\alpha \in \mathbb{N}^{(\sigma)}$. -/
noncomputable def serreTateMultiDeriv {σ R : Type*} [CommRing R] (α : σ →₀ ℕ) :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun := serreTateMultiDerivFun α
  map_add' f g := by
    unfold serreTateMultiDerivFun
    generalize α.toMultiset = m
    exact Quotient.inductionOn m (fun L ↦ serreTateListDeriv_add L f g)
  map_smul' c f := by
    unfold serreTateMultiDerivFun
    generalize α.toMultiset = m
    exact Quotient.inductionOn m (fun L ↦ serreTateListDeriv_smul L c f)
/-- Zero multi-index identity $D^0(f) = f$. -/
@[scoped simp] theorem serreTateMultiDeriv_zero {σ R : Type*} [CommRing R] (f : MvPowerSeries σ R) :
    serreTateMultiDeriv (0 : σ →₀ ℕ) f = f := by
  change serreTateMultiDerivFun 0 f = f
  unfold serreTateMultiDerivFun
  rw [Finsupp.toMultiset_zero]
  rfl
/-- Multi-index semigroup law $D^{\alpha + \beta}(f) = D^\alpha(D^\beta f)$. -/
theorem serreTateMultiDeriv_add {σ R : Type*} [CommRing R] (α β : σ →₀ ℕ)
    (f : MvPowerSeries σ R) :
    serreTateMultiDeriv (α + β) f =
      serreTateMultiDeriv α (serreTateMultiDeriv β f) := by
  change serreTateMultiDerivFun (α + β) f = serreTateMultiDerivFun α (serreTateMultiDerivFun β f)
  unfold serreTateMultiDerivFun
  rw [Finsupp.toMultiset_add]
  exact multisetLift_add_multiset α.toMultiset β.toMultiset f
/-- Order-$1$ coordinate multi-index identity $D^{e_i}(f) = D_i(f)$. -/
@[scoped simp] theorem serreTateMultiDeriv_single_one {σ R : Type*} [CommRing R] (i : σ)
    (f : MvPowerSeries σ R) :
    serreTateMultiDeriv (Finsupp.single i 1) f = serreTateDeriv i f := by
  change serreTateMultiDerivFun (Finsupp.single i 1) f = serreTateDeriv i f
  unfold serreTateMultiDerivFun
  rw [Finsupp.toMultiset_single, one_nsmul]
  rfl
/-- Pure coordinate ray identity $D^{k e_i}(f) = D_i^{[k]}(f)$. -/
theorem serreTateMultiDeriv_single {σ R : Type*} [CommRing R] (i : σ) (k : ℕ)
    (f : MvPowerSeries σ R) :
    serreTateMultiDeriv (Finsupp.single i k) f = (serreTateDeriv i)^[k] f := by
  induction k generalizing f with
  | zero =>
    rw [Finsupp.single_zero, serreTateMultiDeriv_zero, Function.iterate_zero_apply]
  | succ k ih =>
    have hsucc : Finsupp.single i (k + 1) = Finsupp.single i 1 + Finsupp.single i k := by
      rw [Nat.add_comm k 1, Finsupp.single_add]
    rw [hsucc, serreTateMultiDeriv_add, serreTateMultiDeriv_single_one, ih,
      Function.iterate_succ_apply']
/-- Commutativity of multi-index Serre--Tate differential operators $D^\alpha$ and $D^\beta$. -/
theorem serreTateMultiDeriv_comm {σ R : Type*} [CommRing R] (α β : σ →₀ ℕ)
    (f : MvPowerSeries σ R) :
    serreTateMultiDeriv α (serreTateMultiDeriv β f) =
      serreTateMultiDeriv β (serreTateMultiDeriv α f) := by
  rw [← serreTateMultiDeriv_add, add_comm, serreTateMultiDeriv_add]
/-- Order-$1$ multi-index jet extraction at the origin:
$\mathrm{ev}_0(D^{e_i} f) = \mathrm{coeff}_{e_i}(f)$. -/
theorem originEval_serreTateMultiDeriv_single_one {σ R : Type*} [CommRing R] (i : σ)
    (f : MvPowerSeries σ R) :
    originEval (serreTateMultiDeriv (Finsupp.single i 1) f) =
      MvPowerSeries.coeff (Finsupp.single i 1) f := by
  rw [serreTateMultiDeriv_single_one, originEval_serreTateDeriv]
/-- Iterated pure-ray eigenfunction law $D^{k e_i}(q_i^m) = m^k q_i^m$. -/
theorem serreTateMultiDeriv_single_torusParam_pow {σ R : Type*} [CommRing R] (i : σ)
    (k m : ℕ) :
    serreTateMultiDeriv (Finsupp.single i k) (serreTateTorusParam (R := R) i ^ m) =
      (m : MvPowerSeries σ R) ^ k * serreTateTorusParam (R := R) i ^ m := by
  rw [serreTateMultiDeriv_single]
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, serreTateDeriv_mul, serreTateDeriv_pow,
      serreTateDeriv_natCast, mul_zero, zero_mul, zero_add, serreTateDeriv_torusParam_pow,
      pow_succ]
    ring
/-- Origin jet of a torus character along a pure coordinate ray:
$\mathrm{ev}_0(D^{k e_i}(q_i^m)) = m^k$. -/
theorem originEval_serreTateMultiDeriv_single_torusParam_pow {σ R : Type*} [CommRing R]
    (i : σ) (k m : ℕ) :
    originEval (serreTateMultiDeriv (Finsupp.single i k)
      (serreTateTorusParam (R := R) i ^ m)) = (m : R) ^ k := by
  rw [serreTateMultiDeriv_single_torusParam_pow, map_mul, map_pow, map_natCast, map_pow,
    originEval_torusParam, one_pow, mul_one]

end OriginAndMultiIndexJets

/-! ### Part 4: Characteristic-$p$ Frobenius Annihilation and Kernel Structure -/

section CharacteristicP

/-- Over a commutative ring $R$ of characteristic $p$, every $R$-derivation $\delta : A \to M$
annihilates all $p$-th powers $a^p \in A$. -/
theorem derivation_map_pow_charP {R A M : Type*} [CommRing R] [CommRing A] [AddCommGroup M]
    [Algebra R A] [Module A M] [Module R M]
    (p : ℕ) [CharP R p] (δ : Derivation R A M) (a : A) :
    δ (a ^ p) = 0 := by
  rw [δ.leibniz_pow a p, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero R p, zero_smul]
/-- Formal partial differentiation $\partial_{X_i}$ annihilates $p$-th powers in characteristic
$p$. -/
theorem pderiv_pow_charP {σ R : Type*} [CommRing R] (p : ℕ) [CharP R p] (i : σ)
    (f : MvPowerSeries σ R) :
    MvPowerSeries.pderiv i (f ^ p) = 0 :=
  derivation_map_pow_charP p (MvPowerSeries.pderiv i) f
/-- **Characteristic-$p$ Frobenius annihilation**: $D_i(f^p) = 0$ for every formal power series
$f \in R[\![ X_\sigma ]\!]$ over a commutative ring $R$ of characteristic $p$. -/
theorem serreTateDeriv_pow_charP {σ R : Type*} [CommRing R] (p : ℕ) [CharP R p] (i : σ)
    (f : MvPowerSeries σ R) :
    serreTateDeriv i (f ^ p) = 0 :=
  derivation_map_pow_charP p (serreTateDeriv i) f
/-- **$R[\![ X_\sigma^p ]\!]$-linearity of `serreTateDeriv`**: in characteristic $p$,
$D_i(g^p \cdot h) = g^p \cdot D_i(h)$ for all $g, h \in R[\![ X_\sigma ]\!]$. -/
theorem serreTateDeriv_pow_charP_mul {σ R : Type*} [CommRing R] (p : ℕ) [CharP R p] (i : σ)
    (g h : MvPowerSeries σ R) :
    serreTateDeriv i (g ^ p * h) = g ^ p * serreTateDeriv i h := by
  rw [serreTateDeriv_mul, serreTateDeriv_pow_charP p i g, zero_mul, zero_add]
/-- Iterated $p^n$-power annihilation $D_i(f^{p^n}) = 0$ for every $n \ge 1$ in characteristic
$p$. -/
theorem serreTateDeriv_pow_charP_pow {σ R : Type*} [CommRing R] (p : ℕ) [CharP R p] (i : σ)
    (f : MvPowerSeries σ R) {n : ℕ} (hn : 1 ≤ n) :
    serreTateDeriv i (f ^ (p ^ n)) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ, pow_mul, serreTateDeriv_pow_charP p i (f ^ (p ^ k))]
/-- $R[\![ X_\sigma^{p^n} ]\!]$-linearity $D_i(g^{p^n} \cdot h) = g^{p^n} \cdot D_i(h)$
for every $n \ge 1$ in characteristic $p$. -/
theorem serreTateDeriv_pow_charP_pow_mul {σ R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (i : σ) (g h : MvPowerSeries σ R) {n : ℕ} (hn : 1 ≤ n) :
    serreTateDeriv i (g ^ (p ^ n) * h) = g ^ (p ^ n) * serreTateDeriv i h := by
  rw [serreTateDeriv_mul, serreTateDeriv_pow_charP_pow p i g hn, zero_mul, zero_add]
/-- Prime-characteristic Frobenius identity $(1 + X_i)^p = 1 + X_i^p$ on formal Serre--Tate torus
parameters. -/
theorem serreTateTorusParam_pow_charP {σ R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    [Fact p.Prime] (i : σ) :
    serreTateTorusParam (R := R) i ^ p = 1 + (MvPowerSeries.X i : MvPowerSeries σ R) ^ p := by
  have hchar : CharP (MvPowerSeries σ R) p := by
    refine ⟨fun n ↦ ?_⟩
    have hcast : (n : MvPowerSeries σ R) = MvPowerSeries.C (n : R) := by
      rw [MvPowerSeries.c_eq_algebraMap, map_natCast]
    rw [hcast, ← map_zero MvPowerSeries.C, MvPowerSeries.C_inj]
    exact CharP.cast_eq_zero_iff R p n
  let φ := @frobenius (MvPowerSeries σ R) _ p (@ExpChar.prime _ _ p Fact.out hchar)
  change φ (1 + MvPowerSeries.X i) = 1 + φ (MvPowerSeries.X i)
  rw [map_add, map_one]
/-- Vanishing of $D_j(q_i^{p^n})$ for all coordinates $i, j \in \sigma$ and $n \ge 1$ in
characteristic $p$. -/
theorem serreTateDeriv_torusParam_pow_charP_pow {σ R : Type*} [CommRing R] (p : ℕ)
    [CharP R p] (i j : σ) {n : ℕ} (hn : 1 ≤ n) :
    serreTateDeriv j (serreTateTorusParam (R := R) i ^ (p ^ n)) = 0 :=
  serreTateDeriv_pow_charP_pow p j (serreTateTorusParam i) hn
/-- Equality of the joint kernels $\bigcap_{i \in \sigma} \ker(D_i) = \bigcap_{i \in \sigma}
\ker(\partial_{X_i})$ over any commutative ring $R$. -/
theorem forall_serreTateDeriv_eq_zero_iff_forall_pderiv_eq_zero {σ R : Type*} [CommRing R]
    (f : MvPowerSeries σ R) :
    (∀ i : σ, serreTateDeriv i f = 0) ↔ ∀ i : σ, MvPowerSeries.pderiv i f = 0 :=
  forall_congr' fun i ↦ serreTateDeriv_eq_zero_iff_pderiv_eq_zero i f
/-- **Exact coefficient characterization of $\bigcap_{i \in \sigma} \ker(D_i)$ over commutative
rings without zero divisors of characteristic $p$**: $D_i f = 0$ for all $i \in \sigma$ if and only
if $\mathrm{coeff}_d(f) = 0$ for every multi-index $d$ having at least one coordinate $d_i$ not
divisible by $p$. -/
theorem forall_serreTateDeriv_eq_zero_iff_coeff {σ R : Type*} [CommRing R]
    [NoZeroDivisors R] (p : ℕ) [CharP R p] (f : MvPowerSeries σ R) :
    (∀ i : σ, serreTateDeriv i f = 0) ↔
      ∀ d : σ →₀ ℕ, (∃ i : σ, ¬ p ∣ d i) → MvPowerSeries.coeff d f = 0 := by
  rw [forall_serreTateDeriv_eq_zero_iff_forall_pderiv_eq_zero]
  constructor
  · intro h d ⟨i, hndvd⟩
    have hdi_ne : d i ≠ 0 := by
      intro h0
      rw [h0] at hndvd
      exact hndvd (dvd_zero p)
    have hle : Finsupp.single i 1 ≤ d := by
      intro j
      by_cases hij : j = i
      · subst hij
        rw [Finsupp.single_eq_same]
        omega
      · simp [hij]
    have hcoeff0 :
        MvPowerSeries.coeff (d - Finsupp.single i 1) (MvPowerSeries.pderiv i f) = 0 := by
      rw [h i, coeff_zero]
    rw [MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le hle] at hcoeff0
    have hsub : (((d - Finsupp.single i 1 : σ →₀ ℕ) i : R) + 1) = (d i : R) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdi_ne
      rw [hk, Nat.succ_sub_one, Nat.cast_succ]
    rw [hsub] at hcoeff0
    have hcast_ne : (d i : R) ≠ 0 :=
      fun hz ↦ hndvd ((CharP.cast_eq_zero_iff R p (d i)).mp hz)
    rcases mul_eq_zero.mp hcoeff0 with hcf | hcast
    · exact hcf
    · exact absurd hcast hcast_ne
  · intro h i
    ext m
    rw [MvPowerSeries.coeff_pderiv, coeff_zero]
    have hexp : (((m + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : R) = (m i : R) + 1 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    by_cases hdvd : p ∣ (m + Finsupp.single i 1 : σ →₀ ℕ) i
    · have hcast0 : (((m + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : R) = 0 :=
        (CharP.cast_eq_zero_iff R p _).mpr hdvd
      rw [← hexp, hcast0, mul_zero]
    · have hcf0 : MvPowerSeries.coeff (m + Finsupp.single i 1) f = 0 :=
        h (m + Finsupp.single i 1) ⟨i, hdvd⟩
      rw [hcf0, zero_mul]
/-- **Truncated-jet constancy below degree $p$**: over a commutative ring $R$ without zero divisors
of characteristic $p$, any series $f \in R[\![ X_\sigma ]\!]$ supported in total degree
$< p$ and annihilated by all $D_i$ equals its constant term $\mathrm{C}(\mathrm{ev}_0(f))$. -/
theorem eq_C_originEval_of_forall_serreTateDeriv_eq_zero_of_deg_lt {σ R : Type*}
    [CommRing R] [NoZeroDivisors R] (p : ℕ) [CharP R p]
    {f : MvPowerSeries σ R}
    (hdeg : ∀ d : σ →₀ ℕ, p ≤ d.degree → MvPowerSeries.coeff d f = 0)
    (hD : ∀ i : σ, serreTateDeriv i f = 0) :
    f = MvPowerSeries.C (originEval f) := by
  classical
  have hker := (forall_serreTateDeriv_eq_zero_iff_coeff p f).mp hD
  ext d
  rw [MvPowerSeries.coeff_C]
  by_cases hd0 : d = 0
  · subst hd0
    rw [ite_eq_left rfl, coeff_zero_eq_constantCoeff_apply, originEval_apply]
  · rw [ite_eq_right hd0]
    by_cases hlt : d.degree < p
    · obtain ⟨i, hi⟩ : ∃ i : σ, d i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hd0
        ext j
        exact hall j
      have hdile : d i ≤ d.degree := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum]
        have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
        calc
          d i = d i • (1 : ℕ) := by rw [smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ d.support, d x • (1 : ℕ) :=
            Finset.single_le_sum (f := fun x ↦ d x • (1 : ℕ)) (fun _ _ ↦ Nat.zero_le _) hmem
      have hndvd : ¬ p ∣ d i := by
        intro hdvd
        have hple : p ≤ d i := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hdvd
        omega
      exact hker d ⟨i, hndvd⟩
    · exact hdeg d (Nat.le_of_not_lt hlt)
/-- Compatibility between `serreTateDeriv` on coerced polynomials `P : MvPolynomial σ R` and
`MvPolynomial.pderiv`. -/
theorem serreTateDeriv_coe_eq_zero_iff_pderiv_eq_zero {σ R : Type*} [CommRing R] (i : σ)
    (P : MvPolynomial σ R) :
    serreTateDeriv i (P : MvPowerSeries σ R) = 0 ↔ MvPolynomial.pderiv i P = 0 := by
  rw [serreTateDeriv_eq_zero_iff_pderiv_eq_zero, MvPowerSeries.pderiv_coe]
  constructor
  · intro h
    ext d
    have hd := congrArg (MvPowerSeries.coeff d) h
    simpa [MvPolynomial.coeff_coe] using hd
  · intro h
    rw [h]
    ext d
    simp
/-- **Cartier--Frobenius polynomial kernel theorem over $\mathbb{Z}/p\mathbb{Z}$**: for prime $p$
and $P \in (\mathbb{Z}/p\mathbb{Z})[X_\sigma]$, $D_i(P) = 0$ for all $i \in \sigma$ if and only if
$P = Q^p$ for some polynomial $Q \in (\mathbb{Z}/p\mathbb{Z})[X_\sigma]$. -/
theorem forall_serreTateDeriv_coe_zmod_eq_zero_iff_exists_pow {σ : Type*} (p : ℕ)
    [Fact p.Prime] (P : MvPolynomial σ (ZMod p)) :
    (∀ i : σ, serreTateDeriv i (P : MvPowerSeries σ (ZMod p)) = 0) ↔
      ∃ Q : MvPolynomial σ (ZMod p), P = Q ^ p := by
  constructor
  · intro hD
    have hker :=
      (forall_serreTateDeriv_eq_zero_iff_coeff p (P : MvPowerSeries σ (ZMod p))).mp hD
    let divP : (σ →₀ ℕ) → (σ →₀ ℕ) :=
      fun d ↦ d.mapRange (fun n ↦ n / p) (Nat.zero_div p)
    let Q : MvPolynomial σ (ZMod p) :=
      ∑ d ∈ P.support, MvPolynomial.monomial (divP d) (P.coeff d)
    refine ⟨Q, ?_⟩
    have hcharPoly : CharP (MvPolynomial σ (ZMod p)) p := by
      refine ⟨fun n ↦ ?_⟩
      have hcast : (n : MvPolynomial σ (ZMod p)) = MvPolynomial.C (n : ZMod p) :=
        (_root_.map_natCast MvPolynomial.C n).symm
      rw [hcast, ← map_zero MvPolynomial.C, MvPolynomial.C_inj]
      exact CharP.cast_eq_zero_iff (ZMod p) p n
    have hQp :
        Q ^ p = ∑ d ∈ P.support, (MvPolynomial.monomial (divP d) (P.coeff d)) ^ p := by
      change @frobenius (MvPolynomial σ (ZMod p)) _ p
          (@ExpChar.prime _ _ p Fact.out hcharPoly) Q = _
      exact map_sum
        (@frobenius (MvPolynomial σ (ZMod p)) _ p
          (@ExpChar.prime _ _ p Fact.out hcharPoly))
        (fun d ↦ MvPolynomial.monomial (divP d) (P.coeff d)) P.support
    have hterms :
        ∑ d ∈ P.support, (MvPolynomial.monomial (divP d) (P.coeff d)) ^ p =
          ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hcoeff_ne : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hdvd_all : ∀ i : σ, p ∣ d i := by
        intro i
        by_contra hndvd
        have hzero := hker d ⟨i, hndvd⟩
        rw [MvPolynomial.coeff_coe] at hzero
        exact hcoeff_ne hzero
      have hsmul : p • divP d = d := by
        ext i
        rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
        exact Nat.mul_div_cancel' (hdvd_all i)
      have hmon_pow :
          (MvPolynomial.monomial (divP d) (P.coeff d)) ^ p =
            MvPolynomial.monomial (p • divP d) (P.coeff d ^ p) := by
        ext m
        rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow, MvPolynomial.coe_monomial,
          MvPowerSeries.monomial_pow, ← MvPolynomial.coe_monomial, MvPolynomial.coeff_coe]
      rw [hmon_pow, hsmul, ZMod.pow_card]
    rw [hQp, hterms, ← MvPolynomial.as_sum P]
  · rintro ⟨Q, rfl⟩ i
    rw [MvPolynomial.coe_pow]
    exact serreTateDeriv_pow_charP p i (Q : MvPowerSeries σ (ZMod p))

end CharacteristicP

/-! ### Part 5: Unitary Signature Witnesses and Characteristic Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- Concrete signature-$(1, 1)$ Serre--Tate torus witness $q_{0, 0} \in
\mathbb{Z}[\![ X_{\mathrm{Fin}\,1 \times \mathrm{Fin}\,1} ]\!]$. -/
noncomputable def sig11TorusWitness :
    MvPowerSeries (UnitarySerreTateIdx 1 1) ℤ :=
  unitaryTorusParam 1 1 0 0
/-- Joint verification of unit invertibility, eigenfunction action, and tangent extraction on
`sig11TorusWitness`. -/
theorem sig11TorusWitness_properties :
    Fintype.card (UnitarySerreTateIdx 1 1) = 1 ∧
      sig11TorusWitness * serreTateGeomInv ((0 : Fin 1), (0 : Fin 1)) = 1 ∧
      unitarySerreTateDeriv 1 1 0 0 sig11TorusWitness = sig11TorusWitness ∧
      originEval sig11TorusWitness = 1 ∧
      serreTateTangent ((0 : Fin 1), (0 : Fin 1)) sig11TorusWitness = 1 := by
  refine ⟨card_unitarySerreTateIdx 1 1, ?_, ?_, ?_, ?_⟩
  · exact serreTateTorusParam_mul_geomInv ((0 : Fin 1), (0 : Fin 1))
  · exact serreTateDeriv_torusParam_self ((0 : Fin 1), (0 : Fin 1))
  · exact originEval_torusParam ((0 : Fin 1), (0 : Fin 1))
  · exact serreTateTangent_torusParam_self ((0 : Fin 1), (0 : Fin 1))
/-- Concrete Picard-type signature-$(2, 1)$ bilinear torus character
$\chi = q_{0, 0}^2 q_{1, 0}^3 \in
\mathbb{Z}[\![ X_{\mathrm{Fin}\,2 \times \mathrm{Fin}\,1} ]\!]$. -/
noncomputable def sig21BilinearCharacter :
    MvPowerSeries (UnitarySerreTateIdx 2 1) ℤ :=
  unitaryTorusParam 2 1 0 0 ^ 2 * unitaryTorusParam 2 1 1 0 ^ 3
/-- Joint verification of multi-coordinate directional eigenvalues and mixed second-order jet on
`sig21BilinearCharacter`. -/
theorem sig21BilinearCharacter_properties :
    Fintype.card (UnitarySerreTateIdx 2 1) = 2 ∧
      IsUnit sig21BilinearCharacter ∧
      originEval sig21BilinearCharacter = 1 ∧
      serreTateTangent ((0 : Fin 2), (0 : Fin 1)) sig21BilinearCharacter = 2 ∧
      serreTateTangent ((1 : Fin 2), (0 : Fin 1)) sig21BilinearCharacter = 3 ∧
      originEval (unitarySerreTateDeriv 2 1 0 0
        (unitarySerreTateDeriv 2 1 1 0 sig21BilinearCharacter)) = 6 := by
  have hne : ((1 : Fin 2), (0 : Fin 1)) ≠ ((0 : Fin 2), (0 : Fin 1)) := by decide
  have hD0 :
      unitarySerreTateDeriv 2 1 0 0 sig21BilinearCharacter =
        (2 : ℕ) * sig21BilinearCharacter := by
    rw [sig21BilinearCharacter, unitarySerreTateDeriv_def, serreTateDeriv_mul,
      unitaryTorusParam_def, serreTateDeriv_torusParam_pow,
      unitaryTorusParam_def, serreTateDeriv_torusParam_pow_of_ne hne,
      mul_zero, add_zero]
    ring
  have hD1 :
      unitarySerreTateDeriv 2 1 1 0 sig21BilinearCharacter =
        (3 : ℕ) * sig21BilinearCharacter := by
    rw [sig21BilinearCharacter, unitarySerreTateDeriv_def, serreTateDeriv_mul,
      unitaryTorusParam_def, serreTateDeriv_torusParam_pow_of_ne hne.symm,
      unitaryTorusParam_def, serreTateDeriv_torusParam_pow, zero_mul, zero_add]
    ring
  have hev : originEval sig21BilinearCharacter = 1 := by
    rw [sig21BilinearCharacter, map_mul, map_pow, map_pow, unitaryTorusParam_def,
      unitaryTorusParam_def, originEval_torusParam, originEval_torusParam]
    norm_num
  refine ⟨card_unitarySerreTateIdx 2 1, ?_, hev, ?_, ?_, ?_⟩
  · exact IsUnit.mul (IsUnit.pow 2 (isUnit_unitaryTorusParam 2 1 0 0))
      (IsUnit.pow 3 (isUnit_unitaryTorusParam 2 1 1 0))
  · rw [serreTateTangent_apply, ← unitarySerreTateDeriv_def, hD0, map_mul,
      map_natCast, hev]
    norm_num
  · rw [serreTateTangent_apply, ← unitarySerreTateDeriv_def, hD1, map_mul,
      map_natCast, hev]
    norm_num
  · rw [hD1, unitarySerreTateDeriv_def, serreTateDeriv_mul,
      serreTateDeriv_natCast, ← unitarySerreTateDeriv_def, hD0,
      zero_mul, zero_add, map_mul, map_mul, map_natCast, map_natCast, hev]
    norm_num
/-- Characteristic-$p$ directional Frobenius witness on signature-$(2, 1)$ unitary coordinates over
$\mathbb{Z}/p\mathbb{Z}$: $q_{0,0}^p q_{1,0}$ is annihilated by $D_{0,0}$ while $D_{1,0}$ fixes it
with unit origin value $1 \ne 0$. -/
theorem sig21ZModP_frobenius_witness (p : ℕ) [Fact p.Prime] :
    let f : MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p) :=
      unitaryTorusParam 2 1 0 0 ^ p * unitaryTorusParam 2 1 1 0
    unitarySerreTateDeriv 2 1 0 0 f = 0 ∧
      unitarySerreTateDeriv 2 1 1 0 f = f ∧
      originEval f = 1 ∧
      f ≠ 0 := by
  dsimp only
  have hne : ((1 : Fin 2), (0 : Fin 1)) ≠ ((0 : Fin 2), (0 : Fin 1)) := by decide
  have hD0 :
      unitarySerreTateDeriv 2 1 0 0
          (unitaryTorusParam (R := ZMod p) 2 1 0 0 ^ p * unitaryTorusParam 2 1 1 0) = 0 := by
    rw [unitarySerreTateDeriv_def, unitaryTorusParam_def, unitaryTorusParam_def,
      serreTateDeriv_pow_charP_mul p, serreTateDeriv_torusParam_of_ne hne, mul_zero]
  have hD1 :
      unitarySerreTateDeriv 2 1 1 0
          (unitaryTorusParam (R := ZMod p) 2 1 0 0 ^ p * unitaryTorusParam 2 1 1 0) =
        unitaryTorusParam 2 1 0 0 ^ p * unitaryTorusParam 2 1 1 0 := by
    rw [unitarySerreTateDeriv_def, unitaryTorusParam_def, unitaryTorusParam_def,
      serreTateDeriv_pow_charP_mul p, serreTateDeriv_torusParam_self]
  have hev :
      originEval (unitaryTorusParam (R := ZMod p) 2 1 0 0 ^ p *
        unitaryTorusParam 2 1 1 0) = 1 := by
    rw [map_mul, map_pow, unitaryTorusParam_def, unitaryTorusParam_def,
      originEval_torusParam, originEval_torusParam, one_pow, mul_one]
  refine ⟨hD0, hD1, hev, ?_⟩
  intro hz
  rw [hz, map_zero] at hev
  exact zero_ne_one hev
/-- **Sharpness Theorem 1a (Characteristic-$0$ non-vanishing on squares)**: over $\mathbb{Z}$,
$D_i(q_i^2) \ne 0$ for every coordinate $i \in \sigma$. -/
theorem int_serreTateDeriv_torusParam_sq_ne_zero {σ : Type*} (i : σ) :
    serreTateDeriv i (serreTateTorusParam (R := ℤ) i ^ 2) ≠ 0 := by
  intro h
  have hev := congrArg originEval h
  rw [serreTateDeriv_torusParam_pow, map_mul, map_natCast, map_pow,
    originEval_torusParam, one_pow, mul_one, map_zero] at hev
  norm_num at hev
/-- **Sharpness Theorem 1b (Non-$p$-power sharpness in characteristic $3$)**: over
$\mathbb{Z}/3\mathbb{Z}$, $D_i(q_i^2) \ne 0$ whereas $D_i(q_i^3) = 0$. -/
theorem zmod3_serreTateDeriv_torusParam_sq_ne_zero {σ : Type*} (i : σ) :
    serreTateDeriv i (serreTateTorusParam (R := ZMod 3) i ^ 2) ≠ 0 ∧
      serreTateDeriv i (serreTateTorusParam (R := ZMod 3) i ^ 3) = 0 := by
  refine ⟨?_, serreTateDeriv_pow_charP 3 i (serreTateTorusParam i)⟩
  intro h
  have hev := congrArg originEval h
  rw [serreTateDeriv_torusParam_pow, map_mul, map_natCast, map_pow,
    originEval_torusParam, one_pow, mul_one, map_zero] at hev
  have h2 : ((2 : ℕ) : ZMod 3) ≠ 0 := by decide
  exact h2 hev
/-- **Sharpness Theorem 2 (Second-order curvature discrepancy at the origin)**: over any nontrivial
commutative ring $R$, $\mathrm{ev}_0(D_i(D_i X_i)) = 1 \ne 0 =
\mathrm{ev}_0(\partial_{X_i}(\partial_{X_i} X_i))$, proving that first-order jet agreement between
$D_i$ and $\partial_{X_i}$ does not extend to order $2$. -/
theorem secondOrder_serreTateDeriv_ne_pderiv_at_origin {σ R : Type*} [CommRing R]
    [Nontrivial R] (i : σ) :
    originEval (serreTateDeriv i (serreTateDeriv i (MvPowerSeries.X i : MvPowerSeries σ R))) = 1 ∧
      originEval (MvPowerSeries.pderiv i
        (MvPowerSeries.pderiv i (MvPowerSeries.X i : MvPowerSeries σ R))) = 0 ∧
      originEval (serreTateDeriv i (serreTateDeriv i (MvPowerSeries.X i : MvPowerSeries σ R))) ≠
        originEval (MvPowerSeries.pderiv i
          (MvPowerSeries.pderiv i (MvPowerSeries.X i : MvPowerSeries σ R))) := by
  have h1 :
      originEval (serreTateDeriv i
        (serreTateDeriv i (MvPowerSeries.X i : MvPowerSeries σ R))) = 1 := by
    rw [serreTateDeriv_X_self, serreTateDeriv_torusParam_self, originEval_torusParam]
  have h2 :
      originEval (MvPowerSeries.pderiv i
        (MvPowerSeries.pderiv i (MvPowerSeries.X i : MvPowerSeries σ R))) = 0 := by
    rw [MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_one, map_zero]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact one_ne_zero
/-- Explicit zero-divisor series $2 X_0^2 \in
(\mathbb{Z}/4\mathbb{Z})[\![ X_{\mathrm{Fin}\,1} ]\!]$. -/
noncomputable def zmod4NonPrimeKernelSeries :
    MvPowerSeries (Fin 1) (ZMod 4) :=
  MvPowerSeries.monomial (Finsupp.single 0 2) (2 : ZMod 4)
/-- **Sharpness Theorem 3 (Necessity of `NoZeroDivisors` in kernel characterization)**:
over $\mathbb{Z}/4\mathbb{Z}$ of characteristic $4$ (which has zero divisors $2 \cdot 2 = 0$), the
nonzero series $f = 2 X_0^2$ satisfies $D_i f = 0$ for all $i \in \mathrm{Fin}\,1$, yet
$\mathrm{coeff}_{2 e_0}(f) = 2 \ne 0$ while $4 \nmid 2$. -/
theorem zmod4_kernel_not_char_divisible :
    ¬ NoZeroDivisors (ZMod 4) ∧
      zmod4NonPrimeKernelSeries ≠ 0 ∧
      (∀ i : Fin 1, serreTateDeriv i zmod4NonPrimeKernelSeries = 0) ∧
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2) zmod4NonPrimeKernelSeries ≠ 0 ∧
      ¬ (4 ∣ (Finsupp.single (0 : Fin 1) 2) 0) := by
  have hcf :
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2) zmod4NonPrimeKernelSeries =
        (2 : ZMod 4) := by
    rw [zmod4NonPrimeKernelSeries, coeff_monomial_same]
  have hcf_ne :
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2) zmod4NonPrimeKernelSeries ≠ 0 := by
    rw [hcf]
    decide
  refine ⟨?_, ?_, ?_, hcf_ne, ?_⟩
  · intro hzd
    have hmul : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by decide
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h2 | h2
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)
  · intro hz
    apply hcf_ne
    rw [hz, coeff_zero]
  · intro i
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    rw [serreTateDeriv_eq_zero_iff_pderiv_eq_zero]
    ext d
    rw [MvPowerSeries.coeff_pderiv, coeff_zero, zmod4NonPrimeKernelSeries, coeff_monomial]
    by_cases hd : d + Finsupp.single (0 : Fin 1) 1 = Finsupp.single (0 : Fin 1) 2
    · rw [ite_eq_left hd]
      have hd0 : d 0 = 1 := by
        have hval := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) hd
        simp at hval
        omega
      rw [hd0]
      decide
    · rw [ite_eq_right hd, zero_mul]
  · rw [Finsupp.single_eq_same]
    decide

end ConcreteWitnessesAndSharpness

end NumberTheory.UnitaryShimura.HasseJetTransversality
