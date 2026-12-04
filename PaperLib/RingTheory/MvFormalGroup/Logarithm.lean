module

public import PaperLib.RingTheory.MvFormalGroup.ZSMul
public import PaperLib.RingTheory.MvPowerSeries.Derivation

import Mathlib.RingTheory.MvPowerSeries.Inverse
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.RingTheory.MvPowerSeries.HasseDeriv.Basic

/-!
# Formal Logarithms and Homomorphism Classification

This module develops the theory of formal logarithms and exponentials for commutative multivariate
formal group laws over commutative `ℚ`-algebras:

- **Additive rigidity over `ℚ`-algebras** (`MvFormalGroupHom.ofLinear`,
  `MvFormalGroupHom.toSeries_eq_linearFamily_jacobian`, `MvFormalGroupHom.eq_ofLinear_jacobian`,
  `MvFormalGroup.additiveHomEquiv`, `MvFormalGroup.additiveEndRingEquiv`): every formal group
  homomorphism `additive σ K → additive τ K` over a commutative `ℚ`-algebra `K` is linear.
- **Existence, uniqueness, and functoriality of the formal logarithm** (`MvFormalGroup.logSeries`,
  `MvFormalGroup.logIso`, `MvFormalGroup.expSeries`, `MvFormalGroup.expIso`,
  `MvFormalGroup.eq_logIso_of_isStrict`, `MvFormalGroup.evalPair_eq_expSeries_logSeries`,
  `MvFormalGroup.substComp_logSeries_hom`, `MvFormalGroup.homMatrixEquiv`,
  `MvFormalGroup.endMatrixRingEquiv`, `MvFormalGroup.map_logSeries`): every commutative
  `σ`-dimensional formal group law `F` over a commutative `ℚ`-algebra `K` admits a unique strict
  isomorphism `F.logIso : MvFormalGroupIso F (additive σ K)`, constructed by integrating the closed
  invariant `1`-form matrix `Ω = Ψ⁻¹` via `MvPowerSeries.radialPrimitive`.
- **Necessity of commutativity** (`MvFormalGroup.isComm_of_iso_additive`,
  `MvFormalGroup.affineProd`, `MvFormalGroup.not_isComm_affineProd`,
  `MvFormalGroup.isEmpty_iso_affineProd_additive`, `MvFormalGroup.isEmpty_iso_affineTwo_additive`):
  no non-commutative formal group law is isomorphic to `additive σ R`, yielding explicit
  obstructions in every dimension `n + 2`.
-/

public section

open MvPowerSeries

namespace MvFormalGroup

/-! ### Additive rigidity over commutative `ℚ`-algebras -/

section AdditiveRigidity

variable {σ τ υ R K : Type*}

/-- Every matrix `A : Matrix τ σ R` defines a linear formal group homomorphism
`additive σ R → additive τ R`. -/
noncomputable def MvFormalGroupHom.ofLinear [CommRing R] [Fintype σ] [Finite τ]
    [DecidableEq σ] [DecidableEq τ] (A : Matrix τ σ R) :
    MvFormalGroupHom (additive σ R) (additive τ R) where
  toSeries := linearFamily A
  zero_constantCoeff := constantCoeff_linearFamily A
  map_law := by
    have hx₀ : ∀ j, constantCoeff (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
      fun _ ↦ constantCoeff_X _
    have hy₀ : ∀ j, constantCoeff (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
      fun _ ↦ constantCoeff_X _
    have hsL : HasSubst (fun j : σ ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) :=
      hasSubst_of_constantCoeff_zero hx₀
    have hsR : HasSubst (fun j : σ ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R)) :=
      hasSubst_of_constantCoeff_zero hy₀
    have hL₀ : ∀ i, constantCoeff (subst (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R))
        (linearFamily A i)) = 0 := fun i ↦ by
      rw [← substComp_apply, constantCoeff_substComp (linearFamily A) hx₀,
        constantCoeff_linearFamily]
    have hR₀ : ∀ i, constantCoeff (subst (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))
        (linearFamily A i)) = 0 := fun i ↦ by
      rw [← substComp_apply, constantCoeff_substComp (linearFamily A) hy₀,
        constantCoeff_linearFamily]
    rw [additive_evalPair hL₀ hR₀]
    funext i
    rw [substComp_apply, Pi.add_apply, linearFamily_apply]
    have hsum_add : (additive σ R).toSeries =
        fun j : σ ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R) + X (Sum.inr j) :=
      funext (additive_toSeries (σ := σ) (R := R))
    have hadd_s : HasSubst (additive σ R).toSeries :=
      hasSubst_of_constantCoeff_zero (additive σ R).zero_constantCoeff
    rw [← substAlgHom_apply hadd_s, map_sum, ← substAlgHom_apply hsL, map_sum,
      ← substAlgHom_apply hsR, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, substAlgHom_X, hsum_add]
    simp_rw [substAlgHom_apply, subst_C]
    rw [mul_add]

@[simp, grind =] theorem MvFormalGroupHom.ofLinear_toSeries [CommRing R] [Fintype σ] [Finite τ]
    [DecidableEq σ] [DecidableEq τ] (A : Matrix τ σ R) :
    (MvFormalGroupHom.ofLinear (σ := σ) (τ := τ) (R := R) A).toSeries = linearFamily A := by
  rfl

@[simp] theorem MvFormalGroupHom.jacobian_ofLinear [CommRing R] [Fintype σ] [Finite τ]
    [DecidableEq σ] [DecidableEq τ] (A : Matrix τ σ R) :
    (MvFormalGroupHom.ofLinear (σ := σ) (τ := τ) (R := R) A).jacobian = A := by
  rw [jacobian_def, ofLinear_toSeries, originJacobian_linearFamily]

@[simp] theorem MvFormalGroupHom.ofLinear_zero [CommRing R] [Fintype σ] [Finite τ]
    [DecidableEq σ] [DecidableEq τ] :
    MvFormalGroupHom.ofLinear (σ := σ) (τ := τ) (R := R) 0 =
      MvFormalGroupHom.zero (additive σ R) (additive τ R) := by
  ext i d; simp [linearFamily_apply]

@[simp] theorem MvFormalGroupHom.ofLinear_one [CommRing R] [Fintype σ] [DecidableEq σ] :
    MvFormalGroupHom.ofLinear (σ := σ) (τ := σ) (R := R) 1 =
      MvFormalGroupHom.id (additive σ R) := by
  ext i d
  rw [MvFormalGroupHom.id_toSeries, ofLinear_toSeries, linearFamily_one]

@[simp] theorem MvFormalGroupHom.ofLinear_add [CommRing R] [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] (A B : Matrix τ σ R) :
    MvFormalGroupHom.ofLinear (σ := σ) (τ := τ) (R := R) (A + B) =
      MvFormalGroupHom.ofLinear A + MvFormalGroupHom.ofLinear B := by
  ext i d
  rw [MvFormalGroupHom.add_toSeries, ofLinear_toSeries, ofLinear_toSeries, ofLinear_toSeries,
    additive_evalPair (constantCoeff_linearFamily A) (constantCoeff_linearFamily B),
    Pi.add_apply, linearFamily_apply, linearFamily_apply, linearFamily_apply,
    ← Finset.sum_add_distrib]
  refine congrArg (coeff d) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Matrix.add_apply, map_add, add_mul]

@[simp] theorem MvFormalGroupHom.ofLinear_comp [CommRing R] [Fintype σ] [Fintype τ] [Finite υ]
    [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
    (B : Matrix υ τ R) (A : Matrix τ σ R) :
    (MvFormalGroupHom.ofLinear B).comp (MvFormalGroupHom.ofLinear A) =
      MvFormalGroupHom.ofLinear (σ := σ) (τ := υ) (R := R) (B * A) := by
  ext i d
  rw [MvFormalGroupHom.comp_toSeries, ofLinear_toSeries, ofLinear_toSeries, ofLinear_toSeries,
    substComp_linearFamily_linearFamily]

private lemma prod_C_mul_pow [CommRing K] {α : Type*} (c : K) (g : α → MvPowerSeries σ K)
    (e : α →₀ ℕ) :
    (e.prod fun j k ↦ (C c * g j) ^ k) =
      C (c ^ e.degree) * e.prod (fun j k ↦ g j ^ k) := by
  classical
  induction e using Finsupp.induction with
  | zero => simp
  | single_add a b e ha hb ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp only [Finsupp.prod_single_index, pow_zero]
    rw [ih, mul_pow, ← map_pow, map_add, Finsupp.degree_single, pow_add, map_mul]
    ring

private lemma prod_C_mul_X_pow [CommRing K] (c : K) (e : σ →₀ ℕ) :
    (e.prod fun j k ↦ (C c * (X j : MvPowerSeries σ K)) ^ k) =
      monomial e (c ^ e.degree) := by
  classical
  rw [prod_C_mul_pow]
  have hX : (e.prod fun j k ↦ (X j : MvPowerSeries σ K) ^ k) = monomial e 1 := by
    induction e using Finsupp.induction with
    | zero => simp
    | single_add a b e ha hb ih =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp only [Finsupp.prod_single_index, pow_zero]
      rw [ih, X_def, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one,
        monomial_mul_monomial, mul_one]
  rw [hX, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]

private lemma coeff_subst_C_mul_X [CommRing K] [Finite σ] (c : K)
    (g : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (subst (fun j : σ ↦ C c * (X j : MvPowerSeries σ K)) g) =
      c ^ d.degree * coeff d g := by
  classical
  have hc₀ : ∀ j : σ, constantCoeff (C c * (X j : MvPowerSeries σ K)) = 0 := fun j ↦ by simp
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hc₀)]
  have hterm : ∀ e : σ →₀ ℕ,
      coeff e g • coeff d (e.prod fun j k ↦ (C c * (X j : MvPowerSeries σ K)) ^ k) =
        if d = e then coeff d g * c ^ d.degree else 0 := fun e ↦ by
    rw [smul_eq_mul, prod_C_mul_X_pow, coeff_monomial]
    split_ifs with he
    · subst he; rfl
    · simp
  rw [finsum_congr (fun e ↦ hterm e),
    finsum_eq_single _ d (fun e he ↦ ite_eq_right (Ne.symm he)), ite_eq_left rfl, mul_comm]

private lemma subst_two_smul_X_eq_two_mul [CommRing K] [Finite σ] [Finite τ]
    [DecidableEq σ] [DecidableEq τ]
    (f : MvFormalGroupHom (additive σ K) (additive τ K)) (j : τ) :
    subst (fun i : σ ↦ C (2 : K) * (X i : MvPowerSeries σ K)) (f.toSeries j) =
      2 * f.toSeries j := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ K) = 0 := fun _ ↦ constantCoeff_X _
  have hmap := congrFun (f.map_evalPair hX₀ hX₀) j
  rw [additive_evalPair hX₀ hX₀, substComp_X_right,
    additive_evalPair f.zero_constantCoeff f.zero_constantCoeff] at hmap
  have hsum : (X + X : σ → MvPowerSeries σ K) = fun i ↦ C (2 : K) * X i := funext fun i ↦ by
    rw [Pi.add_apply, ← two_mul, map_ofNat]
  rw [substComp_apply, Pi.add_apply, hsum, ← two_mul] at hmap
  exact hmap

/-- **Additive rigidity over `ℚ`-algebras**: over a commutative `ℚ`-algebra `K`, every formal
group homomorphism `f : additive σ K → additive τ K` is linear: `f.toSeries = linearFamily
f.jacobian`. -/
theorem MvFormalGroupHom.toSeries_eq_linearFamily_jacobian [CommRing K] [Algebra ℚ K]
    [Fintype σ] [Finite τ] [DecidableEq σ] [DecidableEq τ]
    (f : MvFormalGroupHom (additive σ K) (additive τ K)) :
    f.toSeries = linearFamily f.jacobian := by
  classical
  funext j
  ext d
  rw [MvFormalGroupHom.jacobian_def, ← homogeneousComponent_one_eq_linearFamily,
    coeff_homogeneousComponent]
  split_ifs with hd1
  · rfl
  · rcases Nat.eq_zero_or_pos d.degree with hd0 | hdpos
    · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hd0
      subst hdz
      rw [coeff_zero_eq_constantCoeff, f.zero_constantCoeff]
    · have hd2 : 2 ≤ d.degree := by omega
      have h2eq := congrArg (coeff d) (subst_two_smul_X_eq_two_mul f j)
      rw [coeff_subst_C_mul_X, two_mul (f.toSeries j), map_add, ← two_mul (coeff d _)] at h2eq
      have hpow_ge : 2 < 2 ^ d.degree := by
        calc 2 < 2 ^ 2 := by decide
          _ ≤ 2 ^ d.degree := Nat.pow_le_pow_right (by decide) hd2
      have hdiff : ((2 ^ d.degree - 2 : ℕ) : K) * coeff d (f.toSeries j) = 0 := by
        have hsub := sub_eq_zero.mpr h2eq
        rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]
        have hmul : ((2 : K) ^ d.degree - 2) * coeff d (f.toSeries j) =
            (2 : K) ^ d.degree * coeff d (f.toSeries j) - 2 * coeff d (f.toSeries j) :=
          sub_mul _ _ _
        rw [hmul]
        exact hsub
      have hunit : IsUnit ((2 ^ d.degree - 2 : ℕ) : K) :=
        TauCeti.isUnit_natCast_of_ne_zero (by omega)
      exact hunit.mul_right_eq_zero.mp hdiff

/-- Every formal group homomorphism `additive σ K → additive τ K` over a commutative `ℚ`-algebra
`K` equals `MvFormalGroupHom.ofLinear f.jacobian`. -/
theorem MvFormalGroupHom.eq_ofLinear_jacobian [CommRing K] [Algebra ℚ K]
    [Fintype σ] [Finite τ] [DecidableEq σ] [DecidableEq τ]
    (f : MvFormalGroupHom (additive σ K) (additive τ K)) :
    f = MvFormalGroupHom.ofLinear f.jacobian :=
  MvFormalGroupHom.ext f.toSeries_eq_linearFamily_jacobian

/-- Over a commutative `ℚ`-algebra `K`, the origin Jacobian induces an additive equivalence
`MvFormalGroupHom (additive σ K) (additive τ K) ≃+ Matrix τ σ K`. -/
noncomputable def additiveHomEquiv [CommRing K] [Algebra ℚ K] [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] :
    MvFormalGroupHom (additive σ K) (additive τ K) ≃+ Matrix τ σ K where
  toFun f := f.jacobian
  invFun A := MvFormalGroupHom.ofLinear A
  left_inv f := f.eq_ofLinear_jacobian.symm
  right_inv A := MvFormalGroupHom.jacobian_ofLinear A
  map_add' f g := by
    rw [MvFormalGroupHom.jacobian_def, MvFormalGroupHom.add_toSeries,
      additive_evalPair f.zero_constantCoeff g.zero_constantCoeff]
    ext i j
    simp [originJacobian_apply]

@[simp] theorem additiveHomEquiv_apply [CommRing K] [Algebra ℚ K] [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (f : MvFormalGroupHom (additive σ K) (additive τ K)) :
    additiveHomEquiv f = f.jacobian := by rfl

@[simp] theorem additiveHomEquiv_symm_apply [CommRing K] [Algebra ℚ K] [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] (A : Matrix τ σ K) :
    (additiveHomEquiv (σ := σ) (τ := τ) (K := K)).symm A = MvFormalGroupHom.ofLinear A := by rfl

/-- Over a commutative `ℚ`-algebra `K`, the origin Jacobian induces a ring isomorphism
`MvFormalGroupHom (additive σ K) (additive σ K) ≃+* Matrix σ σ K`. -/
noncomputable def additiveEndRingEquiv [CommRing K] [Algebra ℚ K] [Fintype σ] [DecidableEq σ] :
    MvFormalGroupHom (additive σ K) (additive σ K) ≃+* Matrix σ σ K where
  toFun f := f.jacobian
  invFun A := MvFormalGroupHom.ofLinear A
  left_inv f := f.eq_ofLinear_jacobian.symm
  right_inv A := MvFormalGroupHom.jacobian_ofLinear A
  map_mul' g f := by
    change (g.comp f).jacobian = g.jacobian * f.jacobian
    exact MvFormalGroupHom.jacobian_comp g f
  map_add' f g := (additiveHomEquiv (σ := σ) (τ := σ) (K := K)).map_add f g

@[simp] theorem additiveEndRingEquiv_apply [CommRing K] [Algebra ℚ K] [Fintype σ] [DecidableEq σ]
    (f : MvFormalGroupHom (additive σ K) (additive σ K)) :
    additiveEndRingEquiv f = f.jacobian := by rfl

@[simp] theorem additiveEndRingEquiv_symm_apply [CommRing K] [Algebra ℚ K] [Fintype σ]
    [DecidableEq σ] (A : Matrix σ σ K) :
    (additiveEndRingEquiv (σ := σ) (K := K)).symm A = MvFormalGroupHom.ofLinear A := by rfl

end AdditiveRigidity

/-! ### Existence, uniqueness, and functoriality of the formal logarithm -/

section FormalLogarithm

variable {σ τ K L : Type*}

section Construction

private lemma subst_elim_zero_subst {σ K : Type*} [CommRing K] [Finite σ]
    (g : σ → MvPowerSeries (σ ⊕ σ) K)
    (hg : ∀ i, constantCoeff (g i) = 0) (h : MvPowerSeries (σ ⊕ σ) K) :
    subst (Sum.elim g (0 : σ → MvPowerSeries (σ ⊕ σ) K)) h =
      subst g (subst (Sum.elim (X : σ → MvPowerSeries σ K) (0 : σ → MvPowerSeries σ K)) h) := by
  have hx0 : HasSubst (Sum.elim (X : σ → MvPowerSeries σ K) (0 : σ → MvPowerSeries σ K)) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
  have hg_s : HasSubst g := hasSubst_of_constantCoeff_zero hg
  rw [subst_comp_subst_apply hx0 hg_s]
  congr 1
  funext s
  rcases s with j | j
  · simp [subst_X hg_s]
  · simp only [Sum.elim_inr, Pi.zero_apply]
    rw [← substAlgHom_apply hg_s, map_zero]

private lemma pderiv_apply_comm_inl_inr {σ K : Type*} [CommRing K] (k l : σ)
    (h : MvPowerSeries (σ ⊕ σ) K) :
    pderiv (Sum.inl k) (pderiv (Sum.inr l) h) = pderiv (Sum.inr l) (pderiv (Sum.inl k) h) := by
  simpa only [← hasseDeriv_single_one, ← LinearMap.comp_apply] using
    LinearMap.congr_fun (hasseDeriv_comm (R := K)
      (Finsupp.single (Sum.inl k) 1) (Finsupp.single (Sum.inr l) 1)) h

section
variable [CommRing K] [DecidableEq σ]

private noncomputable def psiMatrix (F : MvFormalGroup σ K) : Matrix σ σ (MvPowerSeries σ K) :=
  Matrix.of fun i j ↦ subst (Sum.elim X 0) (pderiv (Sum.inr j) (F.toSeries i))

private lemma psiMatrix_apply (F : MvFormalGroup σ K) (i j : σ) :
    psiMatrix F i j = subst (Sum.elim X 0) (pderiv (Sum.inr j) (F.toSeries i)) := by rfl

private lemma constantCoeff_psiMatrix [Finite σ] (F : MvFormalGroup σ K) :
    (psiMatrix F).map (constantCoeff (σ := σ) (R := K)) = 1 := by
  ext i j
  have hs : ∀ a : σ ⊕ σ, constantCoeff (Sum.elim (X : σ → MvPowerSeries σ K) 0 a) = 0 := by
    rintro (k | k) <;> simp
  rw [Matrix.map_apply, psiMatrix_apply,
    constantCoeff_subst_of_constantCoeff_zero (hasSubst_of_constantCoeff_zero hs) hs]
  have hv := congrArg (fun M : Matrix σ σ K ↦ M i j) F.verticalOriginJacobian_toSeries
  rwa [verticalOriginJacobian_apply, Matrix.one_apply] at hv

private lemma hasSubst_inl_inr [Finite σ] (F : MvFormalGroup σ K) : HasSubst F.toSeries :=
  hasSubst_of_constantCoeff_zero F.zero_constantCoeff

private lemma pderiv_evalPair_z_inr [Finite σ] (F : MvFormalGroup σ K) (i m : σ) :
    let x : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) K := fun j ↦ X (Sum.inl (Sum.inl j))
    let y : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) K := fun j ↦ X (Sum.inl (Sum.inr j))
    let z : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) K := fun j ↦ X (Sum.inr j)
    pderiv (Sum.inr m) (F.evalPair (F.evalPair x y) z i) =
      subst (Sum.elim (F.evalPair x y) z) (pderiv (Sum.inr m) (F.toSeries i)) := by
  classical
  cases nonempty_fintype σ
  intro x y z
  have hx₀ : ∀ j, constantCoeff (x j) = 0 := fun _ ↦ constantCoeff_X _
  have hy₀ : ∀ j, constantCoeff (y j) = 0 := fun _ ↦ constantCoeff_X _
  have hz₀ : ∀ j, constantCoeff (z j) = 0 := fun _ ↦ constantCoeff_X _
  have hxy₀ : ∀ j, constantCoeff (F.evalPair x y j) = 0 := F.constantCoeff_evalPair hx₀ hy₀
  have hxy_s : HasSubst (Sum.elim x y) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> [exact hx₀ j; exact hy₀ j])
  have hs : HasSubst (Sum.elim (F.evalPair x y) z) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> [exact hxy₀ j; exact hz₀ j])
  rw [evalPair_apply, pderiv_subst hs]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hleft : ∑ j : σ, subst (Sum.elim (F.evalPair x y) z)
        (pderiv (Sum.inl j) (F.toSeries i)) * pderiv (Sum.inr m) (F.evalPair x y j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hp0 : pderiv (Sum.inr m) (F.evalPair x y j) = 0 := by
      rw [evalPair_apply, pderiv_subst hxy_s]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rcases s with r | r
      · simp [x, pderiv_X_of_ne (Sum.inr_ne_inl.symm)]
      · simp [y, pderiv_X_of_ne (Sum.inr_ne_inl.symm)]
    rw [hp0, mul_zero]
  have hright : ∑ j : σ, subst (Sum.elim (F.evalPair x y) z)
        (pderiv (Sum.inr j) (F.toSeries i)) * pderiv (Sum.inr m) (z j) =
      subst (Sum.elim (F.evalPair x y) z) (pderiv (Sum.inr m) (F.toSeries i)) := by
    rw [Finset.sum_eq_single m]
    · simp [z, pderiv_X_self]
    · intro j _ hjm
      simp [z, pderiv_X_of_ne (fun h ↦ hjm (Sum.inr.inj h))]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hleft, zero_add, hright]

private lemma pderiv_evalPair_yz_inr [Fintype σ] (F : MvFormalGroup σ K) (i m : σ) :
    let x : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) K := fun j ↦ X (Sum.inl (Sum.inl j))
    let y : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) K := fun j ↦ X (Sum.inl (Sum.inr j))
    let z : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) K := fun j ↦ X (Sum.inr j)
    pderiv (Sum.inr m) (F.evalPair x (F.evalPair y z) i) =
      ∑ r : σ, subst (Sum.elim x (F.evalPair y z)) (pderiv (Sum.inr r) (F.toSeries i)) *
        subst (Sum.elim y z) (pderiv (Sum.inr m) (F.toSeries r)) := by
  classical
  intro x y z
  have hx₀ : ∀ j, constantCoeff (x j) = 0 := fun _ ↦ constantCoeff_X _
  have hy₀ : ∀ j, constantCoeff (y j) = 0 := fun _ ↦ constantCoeff_X _
  have hz₀ : ∀ j, constantCoeff (z j) = 0 := fun _ ↦ constantCoeff_X _
  have hyz₀ : ∀ j, constantCoeff (F.evalPair y z j) = 0 := F.constantCoeff_evalPair hy₀ hz₀
  have hyz_s : HasSubst (Sum.elim y z) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> [exact hy₀ j; exact hz₀ j])
  have hs : HasSubst (Sum.elim x (F.evalPair y z)) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> [exact hx₀ j; exact hyz₀ j])
  rw [evalPair_apply, pderiv_subst hs]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hleft : ∑ j : σ, subst (Sum.elim x (F.evalPair y z))
        (pderiv (Sum.inl j) (F.toSeries i)) * pderiv (Sum.inr m) (x j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [x, pderiv_X_of_ne]
  rw [hleft, zero_add]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [evalPair_apply, pderiv_subst hyz_s]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hy0 : ∑ j : σ, subst (Sum.elim y z) (pderiv (Sum.inl j) (F.toSeries r)) *
      pderiv (Sum.inr m) (y j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [y, pderiv_X_of_ne]
  rw [hy0, zero_add, Finset.sum_eq_single m]
  · simp [z, pderiv_X_self]
  · intro j _ hjm
    simp [z, pderiv_X_of_ne (fun h ↦ hjm (Sum.inr.inj h))]
  · intro hm; exact absurd (Finset.mem_univ m) hm

end

section
variable [CommRing K] [Fintype σ] [DecidableEq σ]

private noncomputable def omegaMatrix (F : MvFormalGroup σ K) : Matrix σ σ (MvPowerSeries σ K) :=
  (psiMatrix F)⁻¹

private lemma isUnit_det_psiMatrix (F : MvFormalGroup σ K) :
    IsUnit (psiMatrix F).det := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  have hdet : constantCoeff (psiMatrix F).det =
      ((psiMatrix F).map (constantCoeff (σ := σ) (R := K))).det := by
    simpa using (constantCoeff (σ := σ) (R := K)).map_det (psiMatrix F)
  rw [hdet, constantCoeff_psiMatrix, Matrix.det_one]
  exact isUnit_one

private lemma omegaMatrix_mul_psiMatrix (F : MvFormalGroup σ K) :
    omegaMatrix F * psiMatrix F = 1 :=
  Matrix.nonsing_inv_mul (psiMatrix F) (isUnit_det_psiMatrix F)

private lemma psiMatrix_mul_omegaMatrix (F : MvFormalGroup σ K) :
    psiMatrix F * omegaMatrix F = 1 :=
  Matrix.mul_nonsing_inv (psiMatrix F) (isUnit_det_psiMatrix F)

private lemma constantCoeff_omegaMatrix (F : MvFormalGroup σ K) :
    (omegaMatrix F).map (constantCoeff (σ := σ) (R := K)) = 1 := by
  have hmul : ((omegaMatrix F).map (constantCoeff (σ := σ) (R := K))) *
      ((psiMatrix F).map (constantCoeff (σ := σ) (R := K))) = 1 := by
    rw [← Matrix.map_mul, omegaMatrix_mul_psiMatrix]
    apply Matrix.ext; intro i j
    simp [Matrix.map_apply, Matrix.one_apply]
  rwa [constantCoeff_psiMatrix, Matrix.mul_one] at hmul

private lemma invDiffY (F : MvFormalGroup σ K) :
    (omegaMatrix F).map (substAlgHom F.hasSubst_inl_inr).toRingHom *
      Matrix.of (fun i j : σ ↦ pderiv (Sum.inr j) (F.toSeries i)) =
    (omegaMatrix F).map
      (substAlgHom (hasSubst_of_constantCoeff_zero
        (fun i ↦ constantCoeff_X (Sum.inr i : σ ⊕ σ)))).toRingHom := by
  let x : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) K := fun j ↦ X (Sum.inl (Sum.inl j))
  let y : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) K := fun j ↦ X (Sum.inl (Sum.inr j))
  let z : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) K := fun j ↦ X (Sum.inr j)
  have hx₀ : ∀ j, constantCoeff (x j) = 0 := fun _ ↦ constantCoeff_X _
  have hy₀ : ∀ j, constantCoeff (y j) = 0 := fun _ ↦ constantCoeff_X _
  have hz₀ : ∀ j, constantCoeff (z j) = 0 := fun _ ↦ constantCoeff_X _
  have hyR : ∀ j, constantCoeff (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) K) = 0 :=
    fun _ ↦ constantCoeff_X _
  have hxy₀ : ∀ j, constantCoeff (F.evalPair x y j) = 0 := F.constantCoeff_evalPair hx₀ hy₀
  have hyz₀ : ∀ j, constantCoeff (F.evalPair y z j) = 0 := F.constantCoeff_evalPair hy₀ hz₀
  let φ : (σ ⊕ σ) ⊕ σ → MvPowerSeries (σ ⊕ σ) K :=
    Sum.elim (Sum.elim (fun j ↦ X (Sum.inl j)) (fun j ↦ X (Sum.inr j))) 0
  have hφ₀ : ∀ s, constantCoeff (φ s) = 0 := by rintro ((j | j) | j) <;> simp [φ]
  have hφ : HasSubst φ := hasSubst_of_constantCoeff_zero hφ₀
  have hpsi_rel : (psiMatrix F).map (substAlgHom F.hasSubst_inl_inr).toRingHom =
      Matrix.of (fun i j : σ ↦ pderiv (Sum.inr j) (F.toSeries i)) *
        (psiMatrix F).map
          (substAlgHom (hasSubst_of_constantCoeff_zero hyR)).toRingHom := by
    apply Matrix.ext; intro i m
    have hassoc := congrArg (fun g ↦ subst φ (pderiv (Sum.inr m) g))
      (congrFun (F.evalPair_assoc hx₀ hy₀ hz₀) i)
    rw [pderiv_evalPair_z_inr F i m, pderiv_evalPair_yz_inr F i m] at hassoc
    have hL_ev : subst φ (subst (Sum.elim (F.evalPair x y) z) (pderiv (Sum.inr m) (F.toSeries i))) =
        subst F.toSeries (psiMatrix F i m) := by
      have hs1 : HasSubst (Sum.elim (F.evalPair x y) z) :=
        hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> [exact hxy₀ j; exact hz₀ j])
      rw [subst_comp_subst_apply hs1 hφ]
      have helim : (fun s : σ ⊕ σ ↦ subst φ (Sum.elim (F.evalPair x y) z s)) =
          Sum.elim F.toSeries 0 := by
        funext s; rcases s with j | j
        · simp only [Sum.elim_inl, evalPair_apply]
          have hxy_s : HasSubst (Sum.elim x y) :=
            hasSubst_of_constantCoeff_zero (by rintro (k | k) <;> [exact hx₀ k; exact hy₀ k])
          rw [subst_comp_subst_apply hxy_s hφ]
          have heq : (fun t : σ ⊕ σ ↦ subst φ (Sum.elim x y t)) = X := by
            funext t; rcases t with k | k <;> simp [x, y, φ, subst_X hφ]
          rw [heq, subst_self, id_eq]
        · simp [z, φ, subst_X hφ]
      rw [helim, subst_elim_zero_subst F.toSeries F.zero_constantCoeff, psiMatrix_apply]
    have hR_ev : subst φ (∑ r : σ, subst (Sum.elim x (F.evalPair y z))
          (pderiv (Sum.inr r) (F.toSeries i)) *
          subst (Sum.elim y z) (pderiv (Sum.inr m) (F.toSeries r))) =
        ∑ r : σ, pderiv (Sum.inr r) (F.toSeries i) *
          subst (fun j ↦ X (Sum.inr j)) (psiMatrix F r m) := by
      rw [← substAlgHom_apply hφ, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, substAlgHom_apply, substAlgHom_apply]
      have hsx : HasSubst (Sum.elim x (F.evalPair y z)) :=
        hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> [exact hx₀ j; exact hyz₀ j])
      have hsyz : HasSubst (Sum.elim y z) :=
        hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> [exact hy₀ j; exact hz₀ j])
      have h1 : (fun s : σ ⊕ σ ↦ subst φ (Sum.elim x (F.evalPair y z) s)) = X := by
        funext s; rcases s with j | j
        · simp [x, φ, subst_X hφ]
        · simp only [Sum.elim_inr, evalPair_apply, subst_comp_subst_apply hsyz hφ]
          have hyz0 : (fun t : σ ⊕ σ ↦ subst φ (Sum.elim y z t)) =
              Sum.elim (fun k ↦ X (Sum.inr k)) 0 := by
            funext t; rcases t with k | k <;> simp [y, z, φ, subst_X hφ]
          rw [hyz0, subst_elim_zero_subst (fun k ↦ X (Sum.inr k)) hyR]
          have h0 : subst (Sum.elim (X : σ → MvPowerSeries σ K) 0) (F.toSeries j) = X j := by
            simpa [evalPair_apply] using congrFun F.evalPair_zero_right j
          rw [h0, subst_X (hasSubst_of_constantCoeff_zero hyR)]
      have h2' : (fun s : σ ⊕ σ ↦ subst φ (Sum.elim y z s)) =
          Sum.elim (fun k ↦ X (Sum.inr k)) 0 := by
        funext s; rcases s with k | k <;> simp [y, z, φ, subst_X hφ]
      rw [subst_comp_subst_apply hsx hφ, h1, subst_self, id_eq, subst_comp_subst_apply hsyz hφ,
        h2', subst_elim_zero_subst (fun k ↦ X (Sum.inr k)) hyR, psiMatrix_apply]
    rw [hL_ev, hR_ev] at hassoc
    rw [Matrix.map_apply, Matrix.mul_apply]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
    refine hassoc.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    simp [Matrix.map_apply]
  have hom_psiL : (omegaMatrix F).map (substAlgHom F.hasSubst_inl_inr).toRingHom *
      (psiMatrix F).map (substAlgHom F.hasSubst_inl_inr).toRingHom = 1 := by
    rw [← Matrix.map_mul, omegaMatrix_mul_psiMatrix]
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero]
  have psi_omR : (psiMatrix F).map (substAlgHom (hasSubst_of_constantCoeff_zero hyR)).toRingHom *
      (omegaMatrix F).map (substAlgHom (hasSubst_of_constantCoeff_zero hyR)).toRingHom = 1 := by
    rw [← Matrix.map_mul, psiMatrix_mul_omegaMatrix]
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero]
  calc
    (omegaMatrix F).map (substAlgHom F.hasSubst_inl_inr).toRingHom *
        Matrix.of (fun i j : σ ↦ pderiv (Sum.inr j) (F.toSeries i))
      = ((omegaMatrix F).map (substAlgHom F.hasSubst_inl_inr).toRingHom *
          Matrix.of (fun i j : σ ↦ pderiv (Sum.inr j) (F.toSeries i))) *
          ((psiMatrix F).map (substAlgHom (hasSubst_of_constantCoeff_zero hyR)).toRingHom *
            (omegaMatrix F).map
              (substAlgHom (hasSubst_of_constantCoeff_zero hyR)).toRingHom) := by
        rw [psi_omR, Matrix.mul_one]
    _ = ((omegaMatrix F).map (substAlgHom F.hasSubst_inl_inr).toRingHom *
          (Matrix.of (fun i j : σ ↦ pderiv (Sum.inr j) (F.toSeries i)) *
            (psiMatrix F).map
              (substAlgHom (hasSubst_of_constantCoeff_zero hyR)).toRingHom)) *
          (omegaMatrix F).map
            (substAlgHom (hasSubst_of_constantCoeff_zero hyR)).toRingHom := by
        simp only [Matrix.mul_assoc]
    _ = ((omegaMatrix F).map (substAlgHom F.hasSubst_inl_inr).toRingHom *
          (psiMatrix F).map (substAlgHom F.hasSubst_inl_inr).toRingHom) *
          (omegaMatrix F).map
            (substAlgHom (hasSubst_of_constantCoeff_zero hyR)).toRingHom := by
        rw [← hpsi_rel]
    _ = (omegaMatrix F).map (substAlgHom (hasSubst_of_constantCoeff_zero hyR)).toRingHom := by
        rw [hom_psiL, Matrix.one_mul]

private lemma invDiffX (F : MvFormalGroup σ K) [F.IsComm] :
    (omegaMatrix F).map (substAlgHom F.hasSubst_inl_inr).toRingHom *
      Matrix.of (fun i j : σ ↦ pderiv (Sum.inl j) (F.toSeries i)) =
    (omegaMatrix F).map
      (substAlgHom (hasSubst_of_constantCoeff_zero
        (fun i ↦ constantCoeff_X (R := K) (Sum.inl i : σ ⊕ σ)))).toRingHom := by
  let swap : σ ⊕ σ → MvPowerSeries (σ ⊕ σ) K :=
    Sum.elim (fun i ↦ X (Sum.inr i)) (fun i ↦ X (Sum.inl i))
  have hswap₀ : ∀ s, constantCoeff (swap s) = 0 := by rintro (j | j) <;> simp [swap]
  have hswap : HasSubst swap := hasSubst_of_constantCoeff_zero hswap₀
  let φswap : MvPowerSeries (σ ⊕ σ) K →+* MvPowerSeries (σ ⊕ σ) K :=
    (substAlgHom hswap).toRingHom
  have hcomm_F : ∀ i, φswap (F.toSeries i) = F.toSeries i := fun i ↦ by
    simpa [φswap, swap, substAlgHom_apply, evalPair_apply] using
      congrFun (IsComm.comm (F := F)) i
  have hDX : Matrix.of (fun i j : σ ↦ pderiv (Sum.inl j) (F.toSeries i)) =
      (Matrix.of (fun i j : σ ↦ pderiv (Sum.inr j) (F.toSeries i))).map φswap := by
    apply Matrix.ext; intro i j
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply]
    conv_lhs => rw [← hcomm_F i]
    have hp : pderiv (Sum.inl j) (subst swap (F.toSeries i)) =
        subst swap (pderiv (Sum.inr j) (F.toSeries i)) := by
      rw [pderiv_subst hswap]
      simp only [Fintype.sum_sum_type]
      have hleft : ∑ r : σ, subst swap (pderiv (Sum.inl r) (F.toSeries i)) *
          pderiv (Sum.inl j) (swap (Sum.inl r)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [swap, pderiv_X_of_ne]
      rw [hleft, zero_add, Finset.sum_eq_single j]
      · simp [swap, pderiv_X_self]
      · intro r _ hrj
        simp [swap, pderiv_X_of_ne (fun h ↦ hrj (Sum.inl.inj h))]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simpa [φswap, substAlgHom_apply] using hp
  have hinvY_map := congrArg (Matrix.map · φswap) (invDiffY F)
  rw [Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← hDX] at hinvY_map
  have hom_L : ∀ g, φswap ((substAlgHom (R := K) F.hasSubst_inl_inr).toRingHom g) =
      (substAlgHom (R := K) F.hasSubst_inl_inr).toRingHom g := fun g ↦ by
    simp only [φswap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
    rw [subst_comp_subst_apply F.hasSubst_inl_inr hswap]
    congr 1; funext i
    rw [← substAlgHom_apply hswap]
    exact hcomm_F i
  have hom_R : ∀ g, φswap ((substAlgHom (R := K) (hasSubst_of_constantCoeff_zero
        (fun i ↦ constantCoeff_X (R := K) (Sum.inr i : σ ⊕ σ)))).toRingHom g) =
      (substAlgHom (R := K) (hasSubst_of_constantCoeff_zero
        (fun i ↦ constantCoeff_X (R := K) (Sum.inl i : σ ⊕ σ)))).toRingHom g := fun g ↦ by
    simp only [φswap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero
      (fun i ↦ constantCoeff_X (R := K) (Sum.inr i : σ ⊕ σ))) hswap]
    congr 1; funext i; simp [swap, subst_X hswap]
  apply Matrix.ext; intro i j
  have h_ij := congrArg (fun M : Matrix σ σ (MvPowerSeries (σ ⊕ σ) K) ↦ M i j) hinvY_map
  simpa only [Matrix.mul_apply, Matrix.map_apply, Function.comp_apply, hom_L, hom_R] using h_ij

private lemma isClosedOneForm_omegaMatrix (F : MvFormalGroup σ K) [F.IsComm] (i : σ) :
    IsClosedOneForm (omegaMatrix F i) := by
  intro k m
  let hxL := hasSubst_of_constantCoeff_zero (fun j ↦ constantCoeff_X (R := K) (Sum.inl j : σ ⊕ σ))
  let hyR := hasSubst_of_constantCoeff_zero (fun j ↦ constantCoeff_X (R := K) (Sum.inr j : σ ⊕ σ))
  let DXF : Matrix σ σ (MvPowerSeries (σ ⊕ σ) K) :=
    Matrix.of fun r s ↦ pderiv (Sum.inl s) (F.toSeries r)
  let DYF : Matrix σ σ (MvPowerSeries (σ ⊕ σ) K) :=
    Matrix.of fun r s ↦ pderiv (Sum.inr s) (F.toSeries r)
  have hcross : ∀ l : σ, ∑ r : σ,
      (pderiv k (omegaMatrix F i r) - pderiv r (omegaMatrix F i k)) * psiMatrix F r l = 0 := by
    intro l
    have hY_il := congrArg (fun M : Matrix σ σ (MvPowerSeries (σ ⊕ σ) K) ↦ M i l) (invDiffY F)
    have hX_ik := congrArg (fun M : Matrix σ σ (MvPowerSeries (σ ⊕ σ) K) ↦ M i k) (invDiffX F)
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, substAlgHom_apply] at hY_il hX_ik
    have hsumY : (∑ r : σ, subst F.toSeries (omegaMatrix F i r) * DYF r l) =
        subst (fun j ↦ X (Sum.inr j)) (omegaMatrix F i l) := hY_il
    have hsumX : (∑ s : σ, subst F.toSeries (omegaMatrix F i s) * DXF s k) =
        subst (fun j ↦ X (Sum.inl j)) (omegaMatrix F i k) := hX_ik
    have hdY : pderiv (Sum.inl k)
        (∑ r : σ, subst F.toSeries (omegaMatrix F i r) * DYF r l) = 0 := by
      rw [hsumY, pderiv_subst hyR]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [pderiv_X_of_ne]
    have hdX : pderiv (Sum.inr l)
        (∑ s : σ, subst F.toSeries (omegaMatrix F i s) * DXF s k) = 0 := by
      rw [hsumX, pderiv_subst hxL]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [pderiv_X_of_ne]
    rw [map_sum] at hdY hdX
    have hY_exp : ∑ r : σ, pderiv (Sum.inl k)
        (subst F.toSeries (omegaMatrix F i r) * DYF r l) =
        ∑ r : σ, ∑ s : σ, subst F.toSeries (pderiv s (omegaMatrix F i r)) * DXF s k * DYF r l +
          ∑ r : σ, subst F.toSeries (omegaMatrix F i r) * pderiv (Sum.inl k) (DYF r l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [(pderiv (Sum.inl k)).leibniz, smul_eq_mul, smul_eq_mul,
        pderiv_subst F.hasSubst_inl_inr, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change DYF r l * (subst F.toSeries (pderiv s (omegaMatrix F i r)) * DXF s k) =
        subst F.toSeries (pderiv s (omegaMatrix F i r)) * DXF s k * DYF r l
      ring
    have hX_exp : ∑ s : σ, pderiv (Sum.inr l)
        (subst F.toSeries (omegaMatrix F i s) * DXF s k) =
        ∑ r : σ, ∑ s : σ, subst F.toSeries (pderiv r (omegaMatrix F i s)) * DYF r l * DXF s k +
          ∑ s : σ, subst F.toSeries (omegaMatrix F i s) * pderiv (Sum.inr l) (DXF s k) := by
      have hterm : ∑ s : σ, pderiv (Sum.inr l)
          (subst F.toSeries (omegaMatrix F i s) * DXF s k) =
          ∑ s : σ, (∑ r : σ, subst F.toSeries (pderiv r (omegaMatrix F i s)) * DYF r l * DXF s k +
            subst F.toSeries (omegaMatrix F i s) * pderiv (Sum.inr l) (DXF s k)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [(pderiv (Sum.inr l)).leibniz, smul_eq_mul, smul_eq_mul,
          pderiv_subst F.hasSubst_inl_inr, Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change DXF s k * (subst F.toSeries (pderiv r (omegaMatrix F i s)) * DYF r l) =
          subst F.toSeries (pderiv r (omegaMatrix F i s)) * DYF r l * DXF s k
        ring
      rw [hterm, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    have hmixed : ∑ r : σ, subst F.toSeries (omegaMatrix F i r) * pderiv (Sum.inl k) (DYF r l) =
        ∑ s : σ, subst F.toSeries (omegaMatrix F i s) * pderiv (Sum.inr l) (DXF s k) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [show DYF r l = pderiv (Sum.inr l) (F.toSeries r) from rfl,
          show DXF r k = pderiv (Sum.inl k) (F.toSeries r) from rfl,
          pderiv_apply_comm_inl_inr k l]
    have hsub : ∑ r : σ, ∑ s : σ,
        (subst F.toSeries (pderiv s (omegaMatrix F i r)) -
          subst F.toSeries (pderiv r (omegaMatrix F i s))) * DXF s k * DYF r l = 0 := by
      have heq : (∑ r : σ, pderiv (Sum.inl k) (subst F.toSeries (omegaMatrix F i r) * DYF r l)) -
          (∑ s : σ, pderiv (Sum.inr l) (subst F.toSeries (omegaMatrix F i s) * DXF s k)) = 0 := by
        rw [hdY, hdX, sub_self]
      rw [hY_exp, hX_exp, hmixed] at heq
      have hsub_add : ∀ A B C : MvPowerSeries (σ ⊕ σ) K, (A + C) - (B + C) = A - B :=
        fun A B C ↦ by ring
      rw [hsub_add, ← Finset.sum_sub_distrib] at heq
      rw [← heq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    have hx0_s : HasSubst (Sum.elim (X : σ → MvPowerSeries σ K) (0 : σ → MvPowerSeries σ K)) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
    have hsub_ev := congrArg (subst (Sum.elim (X : σ → MvPowerSeries σ K)
      (0 : σ → MvPowerSeries σ K))) hsub
    simp_rw [← substAlgHom_apply hx0_s] at hsub_ev
    rw [map_zero, map_sum] at hsub_ev
    simp_rw [map_sum] at hsub_ev
    have hsubst_F : ∀ h : MvPowerSeries σ K,
        subst (Sum.elim (X : σ → MvPowerSeries σ K) 0) (subst F.toSeries h) = h := fun h ↦ by
      rw [subst_comp_subst_apply F.hasSubst_inl_inr hx0_s]
      have heq : (fun s ↦ subst (Sum.elim (X : σ → MvPowerSeries σ K) 0) (F.toSeries s)) = X := by
        funext s
        simpa [evalPair_apply] using congrFun F.evalPair_zero_right s
      rw [heq, subst_self, id_eq]
    have hsubst_DX : ∀ s : σ,
        subst (Sum.elim (X : σ → MvPowerSeries σ K) 0) (DXF s k) = if s = k then 1 else 0 :=
      fun s ↦ by
        have hp : pderiv k (subst (Sum.elim (X : σ → MvPowerSeries σ K) 0) (F.toSeries s)) =
            if k = s then 1 else 0 := by
          have h0 : subst (Sum.elim (X : σ → MvPowerSeries σ K) 0) (F.toSeries s) = X s := by
            simpa [evalPair_apply] using congrFun F.evalPair_zero_right s
          rw [h0, pderiv_X, Pi.single_apply]
          by_cases hks : k = s <;> simp [hks, Ne.symm]
        rw [pderiv_subst hx0_s, Fintype.sum_sum_type] at hp
        have hr0 : ∑ r : σ, subst (Sum.elim (X : σ → MvPowerSeries σ K) 0)
            (pderiv (Sum.inr r) (F.toSeries s)) *
            pderiv k (Sum.elim (X : σ → MvPowerSeries σ K) 0 (Sum.inr r)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by simp
        rw [hr0, add_zero, Finset.sum_eq_single k] at hp
        · simp only [Sum.elim_inl, pderiv_X_self, mul_one] at hp
          simpa [DXF, eq_comm] using hp
        · intro r _ hrk
          simp only [Sum.elim_inl]
          rw [pderiv_X, Pi.single_eq_of_ne hrk, mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    have hsubst_DY : ∀ r : σ,
        subst (Sum.elim (X : σ → MvPowerSeries σ K) 0) (DYF r l) = psiMatrix F r l :=
      fun r ↦ rfl
    have hcollapsed : ∑ r : σ, ∑ s : σ,
        (substAlgHom hx0_s) ((subst F.toSeries (pderiv s (omegaMatrix F i r)) -
          subst F.toSeries (pderiv r (omegaMatrix F i s))) * DXF s k * DYF r l) =
        ∑ r : σ, (pderiv k (omegaMatrix F i r) - pderiv r (omegaMatrix F i k)) *
          psiMatrix F r l := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp only [map_mul, map_sub, substAlgHom_apply, hsubst_F, hsubst_DX, hsubst_DY,
          ite_true, mul_one]
      · intro s _ hsk
        simp only [map_mul, map_sub, substAlgHom_apply, hsubst_F, hsubst_DX, hsubst_DY,
          ite_eq_right hsk, mul_zero, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rwa [hcollapsed] at hsub_ev
  have hsum_m : ∑ l : σ, (∑ r : σ,
      (pderiv k (omegaMatrix F i r) - pderiv r (omegaMatrix F i k)) * psiMatrix F r l) *
      omegaMatrix F l m = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by rw [hcross l, zero_mul]
  have hswap : ∑ l : σ, (∑ r : σ,
      (pderiv k (omegaMatrix F i r) - pderiv r (omegaMatrix F i k)) * psiMatrix F r l) *
      omegaMatrix F l m =
      ∑ r : σ, (pderiv k (omegaMatrix F i r) - pderiv r (omegaMatrix F i k)) *
        (psiMatrix F * omegaMatrix F) r m := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
  rw [hswap, psiMatrix_mul_omegaMatrix] at hsum_m
  rw [Finset.sum_eq_single m] at hsum_m
  · simp only [Matrix.one_apply_eq, mul_one, sub_eq_zero] at hsum_m
    exact hsum_m.symm
  · intro r _ hrm
    simp [Matrix.one_apply_ne hrm]
  · intro hm; exact absurd (Finset.mem_univ m) hm

end

end Construction

section LogTheory

variable [CommRing K] [Algebra ℚ K] [Fintype σ] [DecidableEq σ]

/-- The **formal logarithm series** `L_F : σ → MvPowerSeries σ K` of a commutative formal group law
`F` over a commutative `ℚ`-algebra `K`, constructed via the radial primitive of the closed
invariant `1`-form `Ω = Ψ⁻¹`. -/
noncomputable def logSeries (F : MvFormalGroup σ K) : σ → MvPowerSeries σ K :=
  fun i ↦ radialPrimitive (omegaMatrix F i)

private lemma logSeries_def (F : MvFormalGroup σ K) :
    F.logSeries = fun i ↦ radialPrimitive (omegaMatrix F i) := by rfl

@[simp] theorem constantCoeff_logSeries (F : MvFormalGroup σ K) (i : σ) :
    constantCoeff (F.logSeries i) = 0 :=
  constantCoeff_radialPrimitive _

private lemma pderiv_logSeries (F : MvFormalGroup σ K) [F.IsComm] (i j : σ) :
    pderiv j (F.logSeries i) = omegaMatrix F i j :=
  pderiv_radialPrimitive_of_isClosedOneForm (isClosedOneForm_omegaMatrix F i) j

@[simp] theorem originJacobian_logSeries (F : MvFormalGroup σ K) [F.IsComm] :
    originJacobian F.logSeries = 1 := by
  ext i j
  rw [originJacobian_apply, pderiv_logSeries]
  have h := congrArg (fun M : Matrix σ σ K ↦ M i j) (constantCoeff_omegaMatrix F)
  simpa [Matrix.map_apply] using h

private noncomputable def logHom (F : MvFormalGroup σ K) [F.IsComm] :
    MvFormalGroupHom F (additive σ K) where
  toSeries := F.logSeries
  zero_constantCoeff := F.constantCoeff_logSeries
  map_law := by
    have hx₀ : ∀ j, constantCoeff (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) K) = 0 :=
      fun _ ↦ constantCoeff_X _
    have hy₀ : ∀ j, constantCoeff (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) K) = 0 :=
      fun _ ↦ constantCoeff_X _
    have hsL : HasSubst (fun j : σ ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) K)) :=
      hasSubst_of_constantCoeff_zero hx₀
    have hsR : HasSubst (fun j : σ ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) K)) :=
      hasSubst_of_constantCoeff_zero hy₀
    have hL₀ : ∀ i, constantCoeff (subst (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) K))
        (F.logSeries i)) = 0 := fun i ↦ by
      rw [← substComp_apply, constantCoeff_substComp F.logSeries hx₀, F.constantCoeff_logSeries]
    have hR₀ : ∀ i, constantCoeff (subst (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) K))
        (F.logSeries i)) = 0 := fun i ↦ by
      rw [← substComp_apply, constantCoeff_substComp F.logSeries hy₀, F.constantCoeff_logSeries]
    rw [additive_evalPair hL₀ hR₀]
    funext i
    rw [substComp_apply, Pi.add_apply, ← sub_eq_zero]
    let H : MvPowerSeries (σ ⊕ σ) K :=
      subst F.toSeries (F.logSeries i) -
        (subst (fun j ↦ X (Sum.inl j)) (F.logSeries i) +
         subst (fun j ↦ X (Sum.inr j)) (F.logSeries i))
    have hH₀ : constantCoeff H = 0 := by
      simp only [H, map_sub, map_add, hL₀, hR₀, add_zero, sub_zero]
      rw [← substComp_apply, constantCoeff_substComp F.logSeries F.zero_constantCoeff,
        F.constantCoeff_logSeries]
    have hdiv : HasUniqueDiv K := HasUniqueDiv.of_module_rat K
    refine pderiv.ext (fun s ↦ ?_) (by rw [hH₀, map_zero])
    rw [map_zero]
    rcases s with k | k
    · have hX_ik := congrArg (fun M : Matrix σ σ (MvPowerSeries (σ ⊕ σ) K) ↦ M i k) (invDiffX F)
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, substAlgHom_apply] at hX_ik
      simp only [map_sub, map_add, pderiv_subst F.hasSubst_inl_inr, pderiv_subst hsL,
        pderiv_subst hsR]
      simp_rw [F.pderiv_logSeries i]
      have hR0 : ∑ j : σ, subst (fun m ↦ X (Sum.inr m)) (omegaMatrix F i j) *
          pderiv (Sum.inl k) (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) K) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [pderiv_X_of_ne]
      have hL1 : ∑ j : σ, subst (fun m ↦ X (Sum.inl m)) (omegaMatrix F i j) *
          pderiv (Sum.inl k) (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) K) =
          subst (fun m ↦ X (Sum.inl m)) (omegaMatrix F i k) := by
        rw [Finset.sum_eq_single k]
        · simp [pderiv_X_self]
        · intro j _ hjk; simp [pderiv_X_of_ne (fun h ↦ hjk (Sum.inl.inj h))]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hX_ik, hL1, hR0, add_zero, sub_self]
    · have hY_ik := congrArg (fun M : Matrix σ σ (MvPowerSeries (σ ⊕ σ) K) ↦ M i k) (invDiffY F)
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, substAlgHom_apply] at hY_ik
      simp only [map_sub, map_add, pderiv_subst F.hasSubst_inl_inr, pderiv_subst hsL,
        pderiv_subst hsR]
      simp_rw [F.pderiv_logSeries i]
      have hL0 : ∑ j : σ, subst (fun m ↦ X (Sum.inl m)) (omegaMatrix F i j) *
          pderiv (Sum.inr k) (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) K) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [pderiv_X_of_ne]
      have hR1 : ∑ j : σ, subst (fun m ↦ X (Sum.inr m)) (omegaMatrix F i j) *
          pderiv (Sum.inr k) (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) K) =
          subst (fun m ↦ X (Sum.inr m)) (omegaMatrix F i k) := by
        rw [Finset.sum_eq_single k]
        · simp [pderiv_X_self]
        · intro j _ hjk; simp [pderiv_X_of_ne (fun h ↦ hjk (Sum.inr.inj h))]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hY_ik, hL0, hR1, zero_add, sub_self]

/-- The **formal logarithm isomorphism** `F.logIso : MvFormalGroupIso F (additive σ K)` of a
commutative formal group law `F` over a commutative `ℚ`-algebra `K`. -/
noncomputable def logIso (F : MvFormalGroup σ K) [F.IsComm] :
    MvFormalGroupIso F (additive σ K) :=
  (logHom F).toIso (by
    rw [MvFormalGroupHom.jacobian_def]
    change IsUnit (originJacobian F.logSeries).det
    rw [F.originJacobian_logSeries, Matrix.det_one]
    exact isUnit_one)

@[simp] theorem logIso_toHom_toSeries (F : MvFormalGroup σ K) [F.IsComm] :
    (F.logIso.toHom).toSeries = F.logSeries := by
  rw [logIso, MvFormalGroupHom.toIso_toHom]
  rfl

@[simp] theorem jacobian_logIso_toHom (F : MvFormalGroup σ K) [F.IsComm] :
    F.logIso.toHom.jacobian = 1 := by
  simp [MvFormalGroupHom.jacobian_def]

/-- The formal logarithm isomorphism `F.logIso` is strict (`J(L_F) = 1`). -/
theorem isStrict_logIso (F : MvFormalGroup σ K) [F.IsComm] : F.logIso.IsStrict := by
  simp

/-- The **formal exponential isomorphism** `F.expIso : MvFormalGroupIso (additive σ K) F` of a
commutative formal group law `F` over a commutative `ℚ`-algebra `K`, defined as `F.logIso.symm`. -/
noncomputable def expIso (F : MvFormalGroup σ K) [F.IsComm] :
    MvFormalGroupIso (additive σ K) F :=
  F.logIso.symm

/-- The **formal exponential series** `E_F = L_F⁻¹ : σ → MvPowerSeries σ K` of a commutative
formal group law `F` over a commutative `ℚ`-algebra `K`. -/
noncomputable def expSeries (F : MvFormalGroup σ K) [F.IsComm] : σ → MvPowerSeries σ K :=
  F.expIso.toHom.toSeries

theorem expSeries_def (F : MvFormalGroup σ K) [F.IsComm] :
    F.expSeries = formalCoordInv F.logSeries := by
  rw [expSeries, expIso, MvFormalGroupIso.symm_toHom]
  exact MvFormalGroupHom.toIso_invHom_toSeries (logHom F) _

@[simp] theorem expIso_toHom_toSeries (F : MvFormalGroup σ K) [F.IsComm] :
    F.expIso.toHom.toSeries = F.expSeries := by rfl

@[simp] theorem logIso_invHom_toSeries (F : MvFormalGroup σ K) [F.IsComm] :
    F.logIso.invHom.toSeries = F.expSeries := by
  rw [expSeries, expIso, MvFormalGroupIso.symm_toHom]

@[simp] theorem constantCoeff_expSeries (F : MvFormalGroup σ K) [F.IsComm] (i : σ) :
    constantCoeff (F.expSeries i) = 0 :=
  F.expIso.toHom.zero_constantCoeff i

@[simp] theorem originJacobian_expSeries (F : MvFormalGroup σ K) [F.IsComm] :
    originJacobian F.expSeries = 1 := by
  rw [expSeries_def, originJacobian_formalCoordInv F.constantCoeff_logSeries (by simp),
    originJacobian_logSeries, inv_one]

@[simp] theorem jacobian_expIso_toHom (F : MvFormalGroup σ K) [F.IsComm] :
    F.expIso.toHom.jacobian = 1 := by
  simp [MvFormalGroupHom.jacobian_def]

/-- The formal exponential isomorphism `F.expIso` is strict (`J(E_F) = 1`). -/
theorem isStrict_expIso (F : MvFormalGroup σ K) [F.IsComm] : F.expIso.IsStrict :=
  F.logIso.isStrict_symm F.isStrict_logIso

@[simp] theorem substComp_logSeries_expSeries (F : MvFormalGroup σ K) [F.IsComm] :
    substComp F.logSeries F.expSeries = X := by
  simpa using congrArg MvFormalGroupHom.toSeries F.logIso.comp_inv

@[simp] theorem substComp_expSeries_logSeries (F : MvFormalGroup σ K) [F.IsComm] :
    substComp F.expSeries F.logSeries = X := by
  simpa using congrArg MvFormalGroupHom.toSeries F.logIso.inv_comp

/-- **Uniqueness of the formal logarithm**: every strict isomorphism
`e : MvFormalGroupIso F (additive σ K)` over a commutative `ℚ`-algebra `K` equals `F.logIso`. -/
theorem eq_logIso_of_isStrict (F : MvFormalGroup σ K) [F.IsComm]
    (e : MvFormalGroupIso F (additive σ K)) (he : e.IsStrict) :
    e = F.logIso := by
  have hcomp : e.toHom.comp F.expIso.toHom = MvFormalGroupHom.id (additive σ K) := by
    rw [MvFormalGroupHom.eq_ofLinear_jacobian (e.toHom.comp F.expIso.toHom)]
    have hj : (e.toHom.comp F.expIso.toHom).jacobian = 1 := by
      rw [MvFormalGroupHom.jacobian_comp, (MvFormalGroupIso.isStrict_iff e).mp he,
        (MvFormalGroupIso.isStrict_iff F.expIso).mp F.isStrict_expIso, mul_one]
    rw [hj, MvFormalGroupHom.ofLinear_one]
  have hexp_eq : F.expIso.toHom = F.logIso.invHom := by
    rw [expIso, MvFormalGroupIso.symm_toHom]
  have hto : e.toHom = F.logIso.toHom := by
    calc e.toHom = e.toHom.comp (MvFormalGroupHom.id F) := (MvFormalGroupHom.comp_id _).symm
      _ = e.toHom.comp (F.expIso.toHom.comp F.logIso.toHom) := by
        rw [hexp_eq, F.logIso.inv_comp]
      _ = (e.toHom.comp F.expIso.toHom).comp F.logIso.toHom :=
        (MvFormalGroupHom.comp_assoc _ _ _).symm
      _ = F.logIso.toHom := by rw [hcomp, MvFormalGroupHom.id_comp]
  have hinv : e.invHom = F.logIso.invHom := by
    calc e.invHom = (MvFormalGroupHom.id F).comp e.invHom := (MvFormalGroupHom.id_comp _).symm
      _ = (F.logIso.invHom.comp F.logIso.toHom).comp e.invHom := by rw [F.logIso.inv_comp]
      _ = F.logIso.invHom.comp (e.toHom.comp e.invHom) := by
        rw [MvFormalGroupHom.comp_assoc, hto]
      _ = F.logIso.invHom := by rw [e.comp_inv, MvFormalGroupHom.comp_id]
  exact MvFormalGroupIso.ext hto hinv

/-- Every commutative formal group law over a commutative `ℚ`-algebra splits through its formal
logarithm and exponential: `F(a, b) = E_F(L_F(a) + L_F(b))`. -/
theorem evalPair_eq_expSeries_logSeries (F : MvFormalGroup σ K) [F.IsComm]
    {a b : σ → MvPowerSeries τ K} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) :
    F.evalPair a b = substComp F.expSeries (substComp F.logSeries a + substComp F.logSeries b) := by
  have hL : substComp F.logSeries (F.evalPair a b) =
      substComp F.logSeries a + substComp F.logSeries b := by
    rw [← logIso_toHom_toSeries, F.logIso.toHom.map_evalPair ha hb,
      additive_evalPair (fun i ↦ by rw [constantCoeff_substComp _ ha]; simp)
        (fun i ↦ by rw [constantCoeff_substComp _ hb]; simp)]
  have hL₀ : ∀ i, constantCoeff (substComp F.logSeries (F.evalPair a b) i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp _ (F.constantCoeff_evalPair ha hb), constantCoeff_logSeries]
  rw [← hL,
    ← substComp_assoc F.expSeries F.constantCoeff_logSeries (F.constantCoeff_evalPair ha hb),
    substComp_expSeries_logSeries, X_substComp (F.constantCoeff_evalPair ha hb)]

/-- **Functoriality of the formal logarithm**: every formal group homomorphism `f : F → G` between
commutative formal group laws over a commutative `ℚ`-algebra `K` satisfies
`L_G ∘ f = J(f) * L_F`. -/
theorem substComp_logSeries_hom [Fintype τ] [DecidableEq τ]
    {F : MvFormalGroup σ K} {G : MvFormalGroup τ K} [F.IsComm] [G.IsComm]
    (f : MvFormalGroupHom F G) :
    substComp G.logSeries f.toSeries = substComp (linearFamily f.jacobian) F.logSeries := by
  let h : MvFormalGroupHom (additive σ K) (additive τ K) :=
    (G.logIso.toHom.comp f).comp F.expIso.toHom
  have hh := h.toSeries_eq_linearFamily_jacobian
  have hj : h.jacobian = f.jacobian := by
    simp [h, MvFormalGroupHom.jacobian_comp, (MvFormalGroupIso.isStrict_iff G.logIso).mp
      G.isStrict_logIso, (MvFormalGroupIso.isStrict_iff F.expIso).mp F.isStrict_expIso]
  rw [hj] at hh
  have hcomp := congrArg (fun u ↦ substComp u F.logSeries) hh
  have hLh : substComp h.toSeries F.logSeries = substComp G.logSeries f.toSeries := by
    simp only [h, MvFormalGroupHom.comp_toSeries, expIso_toHom_toSeries, logIso_toHom_toSeries]
    rw [substComp_assoc G.logSeries f.zero_constantCoeff F.constantCoeff_expSeries,
      substComp_assoc _ (fun i ↦ by
        rw [constantCoeff_substComp _ F.constantCoeff_expSeries, f.zero_constantCoeff])
        F.constantCoeff_logSeries,
      substComp_assoc f.toSeries F.constantCoeff_expSeries F.constantCoeff_logSeries,
      substComp_expSeries_logSeries, substComp_X_right]
  exact hLh.symm.trans hcomp

/-- Over a commutative `ℚ`-algebra `K`, the origin Jacobian induces an additive isomorphism
`MvFormalGroupHom F G ≃+ Matrix τ σ K` for all commutative formal group laws `F` and `G`. -/
noncomputable def homMatrixEquiv [Fintype τ] [DecidableEq τ]
    (F : MvFormalGroup σ K) (G : MvFormalGroup τ K) [F.IsComm] [G.IsComm] :
    MvFormalGroupHom F G ≃+ Matrix τ σ K where
  toFun f := f.jacobian
  invFun A := (G.expIso.toHom.comp (MvFormalGroupHom.ofLinear A)).comp F.logIso.toHom
  left_inv f := by
    ext i d
    have hlog := substComp_logSeries_hom f
    have happ := congrArg (fun u ↦ substComp G.expSeries u) hlog
    rw [← substComp_assoc G.expSeries G.constantCoeff_logSeries f.zero_constantCoeff,
      substComp_expSeries_logSeries, X_substComp f.zero_constantCoeff] at happ
    have hrhs : (substComp G.expSeries (substComp (linearFamily f.jacobian) F.logSeries)) =
        (((G.expIso.toHom.comp (MvFormalGroupHom.ofLinear f.jacobian)).comp
          F.logIso.toHom)).toSeries := by
      simp [MvFormalGroupHom.comp_toSeries, substComp_assoc G.expSeries
        (constantCoeff_linearFamily _) F.constantCoeff_logSeries]
    exact congrArg (coeff d) (congrFun (happ.trans hrhs).symm i)
  right_inv A := by
    simp [MvFormalGroupHom.jacobian_comp, (MvFormalGroupIso.isStrict_iff G.expIso).mp
      G.isStrict_expIso, (MvFormalGroupIso.isStrict_iff F.logIso).mp F.isStrict_logIso]
  map_add' f g := by
    rw [MvFormalGroupHom.jacobian_def, MvFormalGroupHom.add_toSeries,
      G.originJacobian_evalPair f.zero_constantCoeff g.zero_constantCoeff,
      ← MvFormalGroupHom.jacobian_def, ← MvFormalGroupHom.jacobian_def]

@[simp] theorem homMatrixEquiv_apply [Fintype τ] [DecidableEq τ]
    {F : MvFormalGroup σ K} {G : MvFormalGroup τ K} [F.IsComm] [G.IsComm]
    (f : MvFormalGroupHom F G) :
    homMatrixEquiv F G f = f.jacobian := by rfl

@[simp] theorem homMatrixEquiv_symm_apply [Fintype τ] [DecidableEq τ]
    {F : MvFormalGroup σ K} {G : MvFormalGroup τ K} [F.IsComm] [G.IsComm]
    (A : Matrix τ σ K) :
    (homMatrixEquiv F G).symm A =
      (G.expIso.toHom.comp (MvFormalGroupHom.ofLinear A)).comp F.logIso.toHom := by rfl

/-- Over a commutative `ℚ`-algebra `K`, the origin Jacobian induces a ring isomorphism
`MvFormalGroupHom F F ≃+* Matrix σ σ K` for every commutative formal group law `F`. -/
noncomputable def endMatrixRingEquiv (F : MvFormalGroup σ K) [F.IsComm] :
    MvFormalGroupHom F F ≃+* Matrix σ σ K where
  toFun f := f.jacobian
  invFun A := (F.expIso.toHom.comp (MvFormalGroupHom.ofLinear A)).comp F.logIso.toHom
  left_inv f := (homMatrixEquiv F F).left_inv f
  right_inv A := (homMatrixEquiv F F).right_inv A
  map_mul' g f := by
    change (g.comp f).jacobian = g.jacobian * f.jacobian
    exact MvFormalGroupHom.jacobian_comp g f
  map_add' f g := (homMatrixEquiv F F).map_add f g

@[simp] theorem endMatrixRingEquiv_apply {F : MvFormalGroup σ K} [F.IsComm]
    (f : MvFormalGroupHom F F) :
    endMatrixRingEquiv F f = f.jacobian := by rfl

@[simp] theorem endMatrixRingEquiv_symm_apply {F : MvFormalGroup σ K} [F.IsComm]
    (A : Matrix σ σ K) :
    (endMatrixRingEquiv F).symm A =
      (F.expIso.toHom.comp (MvFormalGroupHom.ofLinear A)).comp F.logIso.toHom := by rfl

@[simp] theorem logSeries_additive : (additive σ K).logSeries = X := by
  have heq := eq_logIso_of_isStrict (additive σ K) (MvFormalGroupIso.refl (additive σ K))
    (MvFormalGroupIso.isStrict_refl (additive σ K))
  simpa using congrArg (fun e ↦ e.toHom.toSeries) heq.symm

@[simp] theorem expSeries_additive : (additive σ K).expSeries = X := by
  have heq := eq_logIso_of_isStrict (additive σ K) (MvFormalGroupIso.refl (additive σ K))
    (MvFormalGroupIso.isStrict_refl (additive σ K))
  simpa using congrArg (fun e ↦ e.invHom.toSeries) heq.symm

/-- Base change along a ring homomorphism between commutative `ℚ`-algebras commutes with the
formal logarithm series. -/
@[simp] theorem map_logSeries [CommRing L] [Algebra ℚ L] (ψ : K →+* L)
    (F : MvFormalGroup σ K) [F.IsComm] (i : σ) :
    (F.map ψ).logSeries i = MvPowerSeries.map ψ (F.logSeries i) := by
  have hadd : (additive σ K).map ψ = additive σ L := map_additive ψ
  let e₀ : MvFormalGroupIso (F.map ψ) ((additive σ K).map ψ) := F.logIso.map ψ
  let e : MvFormalGroupIso (F.map ψ) (additive σ L) :=
    { toHom :=
        { toSeries := e₀.toHom.toSeries
          zero_constantCoeff := e₀.toHom.zero_constantCoeff
          map_law := by simpa [hadd] using e₀.toHom.map_law }
      invHom :=
        { toSeries := e₀.invHom.toSeries
          zero_constantCoeff := e₀.invHom.zero_constantCoeff
          map_law := by simpa [hadd] using e₀.invHom.map_law }
      comp_inv := by
        ext j d
        rw [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries]
        have h0 := congrFun (congrArg MvFormalGroupHom.toSeries e₀.comp_inv) j
        rw [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries] at h0
        exact congrArg (coeff d) h0
      inv_comp := by
        ext j d
        rw [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries]
        have h0 := congrFun (congrArg MvFormalGroupHom.toSeries e₀.inv_comp) j
        rw [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries] at h0
        exact congrArg (coeff d) h0 }
  have he_strict : e.IsStrict := by
    rw [MvFormalGroupIso.isStrict_iff, MvFormalGroupHom.jacobian_def]
    change originJacobian e₀.toHom.toSeries = 1
    rw [← MvFormalGroupHom.jacobian_def, ← MvFormalGroupIso.isStrict_iff]
    exact MvFormalGroupIso.isStrict_map ψ F.logIso F.isStrict_logIso
  have heq := eq_logIso_of_isStrict (F.map ψ) e he_strict
  have hser := congrFun (congrArg (fun iso ↦ iso.toHom.toSeries) heq) i
  rw [logIso_toHom_toSeries] at hser
  rw [← hser]
  change e₀.toHom.toSeries i = MvPowerSeries.map ψ (F.logSeries i)
  rw [show e₀ = F.logIso.map ψ from rfl, MvFormalGroupIso.map_toHom,
    MvFormalGroupHom.map_toSeries, logIso_toHom_toSeries]

/-- Base change along a ring homomorphism between commutative `ℚ`-algebras commutes with the
formal exponential series. -/
@[simp] theorem map_expSeries [CommRing L] [Algebra ℚ L] (ψ : K →+* L)
    (F : MvFormalGroup σ K) [F.IsComm] (i : σ) :
    (F.map ψ).expSeries i = MvPowerSeries.map ψ (F.expSeries i) := by
  have hadd : (additive σ K).map ψ = additive σ L := map_additive ψ
  let e₀ : MvFormalGroupIso (F.map ψ) ((additive σ K).map ψ) := F.logIso.map ψ
  let e : MvFormalGroupIso (F.map ψ) (additive σ L) :=
    { toHom :=
        { toSeries := e₀.toHom.toSeries
          zero_constantCoeff := e₀.toHom.zero_constantCoeff
          map_law := by simpa [hadd] using e₀.toHom.map_law }
      invHom :=
        { toSeries := e₀.invHom.toSeries
          zero_constantCoeff := e₀.invHom.zero_constantCoeff
          map_law := by simpa [hadd] using e₀.invHom.map_law }
      comp_inv := by
        ext j d
        rw [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries]
        have h0 := congrFun (congrArg MvFormalGroupHom.toSeries e₀.comp_inv) j
        rw [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries] at h0
        exact congrArg (coeff d) h0
      inv_comp := by
        ext j d
        rw [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries]
        have h0 := congrFun (congrArg MvFormalGroupHom.toSeries e₀.inv_comp) j
        rw [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries] at h0
        exact congrArg (coeff d) h0 }
  have he_strict : e.IsStrict := by
    rw [MvFormalGroupIso.isStrict_iff, MvFormalGroupHom.jacobian_def]
    change originJacobian e₀.toHom.toSeries = 1
    rw [← MvFormalGroupHom.jacobian_def, ← MvFormalGroupIso.isStrict_iff]
    exact MvFormalGroupIso.isStrict_map ψ F.logIso F.isStrict_logIso
  have heq := eq_logIso_of_isStrict (F.map ψ) e he_strict
  have hser := congrFun (congrArg (fun iso ↦ iso.invHom.toSeries) heq) i
  rw [logIso_invHom_toSeries] at hser
  rw [← hser]
  change e₀.invHom.toSeries i = MvPowerSeries.map ψ (F.expSeries i)
  rw [show e₀ = F.logIso.map ψ from rfl, MvFormalGroupIso.map_invHom,
    MvFormalGroupHom.map_toSeries, logIso_invHom_toSeries]

end LogTheory

end FormalLogarithm

/-! ### Commutativity obstruction for linearization -/

section CommutativityObstruction

/-- Any formal group law isomorphic to the additive formal group law `additive σ R` must be
commutative. -/
theorem isComm_of_iso_additive {σ R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]
    (F : MvFormalGroup σ R) (e : MvFormalGroupIso F (additive σ R)) : F.IsComm where
  comm := by
    have hx₀ : ∀ j, constantCoeff (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
      fun _ ↦ constantCoeff_X _
    have hy₀ : ∀ j, constantCoeff (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
      fun _ ↦ constantCoeff_X _
    have heL : ∀ i, constantCoeff (substComp e.toHom.toSeries
        (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) i) = 0 := fun i ↦ by
      rw [constantCoeff_substComp _ hx₀, e.toHom.zero_constantCoeff]
    have heR : ∀ i, constantCoeff (substComp e.toHom.toSeries
        (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R)) i) = 0 := fun i ↦ by
      rw [constantCoeff_substComp _ hy₀, e.toHom.zero_constantCoeff]
    have hL : F.evalPair (fun j ↦ X (Sum.inl j)) (fun j ↦ X (Sum.inr j)) =
        substComp e.invHom.toSeries ((additive σ R).evalPair
          (substComp e.toHom.toSeries (fun j ↦ X (Sum.inl j)))
          (substComp e.toHom.toSeries (fun j ↦ X (Sum.inr j)))) := by
      calc F.evalPair (fun j ↦ X (Sum.inl j)) (fun j ↦ X (Sum.inr j))
          = substComp (MvFormalGroupHom.id F).toSeries
              (F.evalPair (fun j ↦ X (Sum.inl j)) (fun j ↦ X (Sum.inr j))) := by
            rw [MvFormalGroupHom.id_toSeries, X_substComp (F.constantCoeff_evalPair hx₀ hy₀)]
        _ = substComp e.invHom.toSeries (substComp e.toHom.toSeries
              (F.evalPair (fun j ↦ X (Sum.inl j)) (fun j ↦ X (Sum.inr j)))) := by
            rw [← e.inv_comp, MvFormalGroupHom.comp_toSeries,
              substComp_assoc _ e.toHom.zero_constantCoeff (F.constantCoeff_evalPair hx₀ hy₀)]
        _ = substComp e.invHom.toSeries ((additive σ R).evalPair
              (substComp e.toHom.toSeries (fun j ↦ X (Sum.inl j)))
              (substComp e.toHom.toSeries (fun j ↦ X (Sum.inr j)))) := by
            rw [e.toHom.map_evalPair hx₀ hy₀]
    have hR : F.evalPair (fun j ↦ X (Sum.inr j)) (fun j ↦ X (Sum.inl j)) =
        substComp e.invHom.toSeries ((additive σ R).evalPair
          (substComp e.toHom.toSeries (fun j ↦ X (Sum.inr j)))
          (substComp e.toHom.toSeries (fun j ↦ X (Sum.inl j)))) := by
      calc F.evalPair (fun j ↦ X (Sum.inr j)) (fun j ↦ X (Sum.inl j))
          = substComp (MvFormalGroupHom.id F).toSeries
              (F.evalPair (fun j ↦ X (Sum.inr j)) (fun j ↦ X (Sum.inl j))) := by
            rw [MvFormalGroupHom.id_toSeries, X_substComp (F.constantCoeff_evalPair hy₀ hx₀)]
        _ = substComp e.invHom.toSeries (substComp e.toHom.toSeries
              (F.evalPair (fun j ↦ X (Sum.inr j)) (fun j ↦ X (Sum.inl j)))) := by
            rw [← e.inv_comp, MvFormalGroupHom.comp_toSeries,
              substComp_assoc _ e.toHom.zero_constantCoeff (F.constantCoeff_evalPair hy₀ hx₀)]
        _ = substComp e.invHom.toSeries ((additive σ R).evalPair
              (substComp e.toHom.toSeries (fun j ↦ X (Sum.inr j)))
              (substComp e.toHom.toSeries (fun j ↦ X (Sum.inl j)))) := by
            rw [e.toHom.map_evalPair hy₀ hx₀]
    rw [← evalPair_X_inl_X_inr F, hR, evalPair_comm (additive σ R) heL heR, ← hL]

private noncomputable def affineProdSeries (R : Type*) [CommRing R] (n : ℕ)
    (i : Fin (n + 2)) : MvPowerSeries (Fin (n + 2) ⊕ Fin (n + 2)) R :=
  if i.1 = 0 then
    X (Sum.inl (0 : Fin (n + 2))) + X (Sum.inr (0 : Fin (n + 2))) +
      X (Sum.inl (0 : Fin (n + 2))) * X (Sum.inr (0 : Fin (n + 2)))
  else if i.1 = 1 then
    X (Sum.inl (1 : Fin (n + 2))) + X (Sum.inr (1 : Fin (n + 2))) +
      X (Sum.inl (0 : Fin (n + 2))) * X (Sum.inr (1 : Fin (n + 2)))
  else
    X (Sum.inl i) + X (Sum.inr i)

/-- The `(n + 2)`-dimensional product formal group law `F_aff × G_a^n`, which is non-commutative
over every nontrivial commutative ring `R`. -/
noncomputable def affineProd (R : Type*) [CommRing R] (n : ℕ) :
    MvFormalGroup (Fin (n + 2)) R where
  toSeries := affineProdSeries R n
  zero_constantCoeff i := by
    dsimp [affineProdSeries]; split_ifs <;> simp
  lin_coeff_left i j := by
    have hmul0 : ∀ a b : Fin (n + 2), ∀ s : Fin (n + 2) ⊕ Fin (n + 2), coeff (Finsupp.single s 1)
        ((X (Sum.inl a) : MvPowerSeries (Fin (n + 2) ⊕ Fin (n + 2)) R) * X (Sum.inr b)) = 0 := by
      intro a b s
      rw [X_def, X_def, monomial_mul_monomial, mul_one, coeff_monomial]
      split_ifs with h
      · have h0 := congrArg (fun d : (Fin (n + 2) ⊕ Fin (n + 2)) →₀ ℕ ↦ d.degree) h
        simp [map_add] at h0
      · rfl
    have hinj : ∀ s t : Fin (n + 2),
        (Finsupp.single (Sum.inl s : Fin (n + 2) ⊕ Fin (n + 2)) 1 = Finsupp.single (Sum.inl t) 1 ↔
          s = t) := fun s t ↦ by
      rw [Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
      exact ⟨fun h ↦ Sum.inl.inj h, fun h ↦ congrArg Sum.inl h⟩
    have hne : ∀ s t : Fin (n + 2),
        Finsupp.single (Sum.inl s : Fin (n + 2) ⊕ Fin (n + 2)) 1 ≠ Finsupp.single (Sum.inr t) 1 :=
      fun s t h ↦ Sum.inl_ne_inr ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h)
    dsimp [affineProdSeries]
    by_cases hi0 : i.1 = 0
    · have hi : i = (0 : Fin (n + 2)) := Fin.ext hi0
      rw [ite_eq_left hi0, hi]
      simp [map_add, hmul0, coeff_X, hinj, hne, eq_comm]
    · by_cases hi1 : i.1 = 1
      · have hi : i = (1 : Fin (n + 2)) := Fin.ext (hi1.trans (Nat.mod_eq_of_lt (by omega)).symm)
        rw [ite_eq_right hi0, ite_eq_left hi1, hi]
        simp [map_add, hmul0, coeff_X, hinj, hne, eq_comm]
      · rw [ite_eq_right hi0, ite_eq_right hi1]
        simp [map_add, coeff_X, hinj, hne, eq_comm]
  lin_coeff_right i j := by
    have hmul0 : ∀ a b : Fin (n + 2), ∀ s : Fin (n + 2) ⊕ Fin (n + 2), coeff (Finsupp.single s 1)
        ((X (Sum.inl a) : MvPowerSeries (Fin (n + 2) ⊕ Fin (n + 2)) R) * X (Sum.inr b)) = 0 := by
      intro a b s
      rw [X_def, X_def, monomial_mul_monomial, mul_one, coeff_monomial]
      split_ifs with h
      · have h0 := congrArg (fun d : (Fin (n + 2) ⊕ Fin (n + 2)) →₀ ℕ ↦ d.degree) h
        simp [map_add] at h0
      · rfl
    have hinj : ∀ s t : Fin (n + 2),
        (Finsupp.single (Sum.inr s : Fin (n + 2) ⊕ Fin (n + 2)) 1 = Finsupp.single (Sum.inr t) 1 ↔
          s = t) := fun s t ↦ by
      rw [Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
      exact ⟨fun h ↦ Sum.inr.inj h, fun h ↦ congrArg Sum.inr h⟩
    have hne : ∀ s t : Fin (n + 2),
        Finsupp.single (Sum.inr s : Fin (n + 2) ⊕ Fin (n + 2)) 1 ≠ Finsupp.single (Sum.inl t) 1 :=
      fun s t h ↦ Sum.inr_ne_inl ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h)
    dsimp [affineProdSeries]
    by_cases hi0 : i.1 = 0
    · have hi : i = (0 : Fin (n + 2)) := Fin.ext hi0
      rw [ite_eq_left hi0, hi]
      simp [map_add, hmul0, coeff_X, hinj, hne, eq_comm]
    · by_cases hi1 : i.1 = 1
      · have hi : i = (1 : Fin (n + 2)) := Fin.ext (hi1.trans (Nat.mod_eq_of_lt (by omega)).symm)
        rw [ite_eq_right hi0, ite_eq_left hi1, hi]
        simp [map_add, hmul0, coeff_X, hinj, hne, eq_comm]
      · rw [ite_eq_right hi0, ite_eq_right hi1]
        simp [map_add, coeff_X, hinj, hne, eq_comm]
  assoc := by
    let F0 := affineProdSeries R n
    let x : Fin (n + 2) → MvPowerSeries ((Fin (n + 2) ⊕ Fin (n + 2)) ⊕ Fin (n + 2)) R :=
      fun i ↦ X (Sum.inl (Sum.inl i))
    let y : Fin (n + 2) → MvPowerSeries ((Fin (n + 2) ⊕ Fin (n + 2)) ⊕ Fin (n + 2)) R :=
      fun i ↦ X (Sum.inl (Sum.inr i))
    let z : Fin (n + 2) → MvPowerSeries ((Fin (n + 2) ⊕ Fin (n + 2)) ⊕ Fin (n + 2)) R :=
      fun i ↦ X (Sum.inr i)
    have hx₀ : ∀ i, constantCoeff (x i) = 0 := fun _ ↦ constantCoeff_X _
    have hy₀ : ∀ i, constantCoeff (y i) = 0 := fun _ ↦ constantCoeff_X _
    have hz₀ : ∀ i, constantCoeff (z i) = 0 := fun _ ↦ constantCoeff_X _
    have hF0 : ∀ i, constantCoeff (F0 i) = 0 := fun i ↦ by
      dsimp [F0, affineProdSeries]; split_ifs <;> simp
    have hxy : HasSubst (Sum.elim x y) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp [hx₀, hy₀])
    have hyz : HasSubst (Sum.elim y z) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp [hy₀, hz₀])
    have hL : HasSubst (Sum.elim (substComp F0 (Sum.elim x y)) z) :=
      hasSubst_of_constantCoeff_zero (by
        rintro (j | j)
        · rw [Sum.elim_inl,
            constantCoeff_substComp F0 (by rintro (k | k) <;> simp [hx₀, hy₀]), hF0]
        · exact constantCoeff_X _)
    have hR : HasSubst (Sum.elim x (substComp F0 (Sum.elim y z))) :=
      hasSubst_of_constantCoeff_zero (by
        rintro (j | j)
        · exact constantCoeff_X _
        · rw [Sum.elim_inr,
            constantCoeff_substComp F0 (by rintro (k | k) <;> simp [hy₀, hz₀]), hF0])
    have h0v : (0 : Fin (n + 2)).1 = 0 := rfl
    have h1v1 : (1 : Fin (n + 2)).1 = 1 :=
      Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ n))
    have h1v0 : (1 : Fin (n + 2)).1 ≠ 0 := by rw [h1v1]; exact one_ne_zero
    funext i
    simp only [substComp_apply]
    change subst (Sum.elim (substComp F0 (Sum.elim x y)) z) (affineProdSeries R n i) =
      subst (Sum.elim x (substComp F0 (Sum.elim y z))) (affineProdSeries R n i)
    have h0L : substComp F0 (Sum.elim x y) 0 = x 0 + y 0 + x 0 * y 0 := by
      rw [substComp_apply]
      dsimp only [F0, affineProdSeries]
      rw [ite_eq_left h0v]
      simp only [subst_add hxy, subst_mul hxy, subst_X hxy, Sum.elim_inl, Sum.elim_inr]
    have h0R : substComp F0 (Sum.elim y z) 0 = y 0 + z 0 + y 0 * z 0 := by
      rw [substComp_apply]
      dsimp only [F0, affineProdSeries]
      rw [ite_eq_left h0v]
      simp only [subst_add hyz, subst_mul hyz, subst_X hyz, Sum.elim_inl, Sum.elim_inr]
    have h1L : substComp F0 (Sum.elim x y) 1 = x 1 + y 1 + x 0 * y 1 := by
      rw [substComp_apply]
      dsimp only [F0, affineProdSeries]
      rw [ite_eq_right h1v0, ite_eq_left h1v1]
      simp only [subst_add hxy, subst_mul hxy, subst_X hxy, Sum.elim_inl, Sum.elim_inr]
    have h1R : substComp F0 (Sum.elim y z) 1 = y 1 + z 1 + y 0 * z 1 := by
      rw [substComp_apply]
      dsimp only [F0, affineProdSeries]
      rw [ite_eq_right h1v0, ite_eq_left h1v1]
      simp only [subst_add hyz, subst_mul hyz, subst_X hyz, Sum.elim_inl, Sum.elim_inr]
    by_cases hi0 : i.1 = 0
    · dsimp only [affineProdSeries]
      rw [ite_eq_left hi0]
      simp only [subst_add hL, subst_mul hL, subst_X hL, subst_add hR, subst_mul hR, subst_X hR,
        Sum.elim_inl, Sum.elim_inr, h0L, h0R]
      ring
    · by_cases hi1 : i.1 = 1
      · dsimp only [affineProdSeries]
        rw [ite_eq_right hi0, ite_eq_left hi1]
        simp only [subst_add hL, subst_mul hL, subst_X hL, subst_add hR, subst_mul hR, subst_X hR,
          Sum.elim_inl, Sum.elim_inr, h0L, h1L, h1R]
        ring
      · have hiL : substComp F0 (Sum.elim x y) i = x i + y i := by
          rw [substComp_apply]
          dsimp only [F0, affineProdSeries]
          rw [ite_eq_right hi0, ite_eq_right hi1, subst_add hxy, subst_X hxy, subst_X hxy,
            Sum.elim_inl, Sum.elim_inr]
        have hiR : substComp F0 (Sum.elim y z) i = y i + z i := by
          rw [substComp_apply]
          dsimp only [F0, affineProdSeries]
          rw [ite_eq_right hi0, ite_eq_right hi1, subst_add hyz, subst_X hyz, subst_X hyz,
            Sum.elim_inl, Sum.elim_inr]
        dsimp only [affineProdSeries]
        rw [ite_eq_right hi0, ite_eq_right hi1, subst_add hL, subst_X hL, subst_X hL,
          subst_add hR, subst_X hR, subst_X hR, Sum.elim_inl, Sum.elim_inr, Sum.elim_inl,
          Sum.elim_inr, hiL, hiR]
        ring

@[simp] theorem affineProd_toSeries (R : Type*) [CommRing R] (n : ℕ) (i : Fin (n + 2)) :
    (affineProd R n).toSeries i =
      if i.1 = 0 then
        X (Sum.inl (0 : Fin (n + 2))) + X (Sum.inr (0 : Fin (n + 2))) +
          X (Sum.inl (0 : Fin (n + 2))) * X (Sum.inr (0 : Fin (n + 2)))
      else if i.1 = 1 then
        X (Sum.inl (1 : Fin (n + 2))) + X (Sum.inr (1 : Fin (n + 2))) +
          X (Sum.inl (0 : Fin (n + 2))) * X (Sum.inr (1 : Fin (n + 2)))
      else
        X (Sum.inl i) + X (Sum.inr i) := by rfl

/-- Over every nontrivial commutative ring `R`, `affineProd R n` is non-commutative. -/
theorem not_isComm_affineProd {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    ¬ (affineProd R n).IsComm := by
  intro hcomm
  let i0 : Fin (n + 2) := 0
  let i1 : Fin (n + 2) := 1
  let d : (Fin (n + 2) ⊕ Fin (n + 2)) →₀ ℕ :=
    Finsupp.single (Sum.inl i0) 1 + Finsupp.single (Sum.inr i1) 1
  have hL := congrArg (coeff d) (congrFun hcomm.comm i1)
  have hs : HasSubst (Sum.elim
      (fun j : Fin (n + 2) ↦ (X (Sum.inr j) : MvPowerSeries (Fin (n + 2) ⊕ Fin (n + 2)) R))
      (fun j ↦ X (Sum.inl j))) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
  have h1v1 : i1.1 = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ n))
  have h1v0 : i1.1 ≠ 0 := by rw [h1v1]; exact one_ne_zero
  rw [evalPair_apply, affineProd_toSeries, ite_eq_right h1v0, ite_eq_left h1v1] at hL
  simp only [subst_add hs, subst_mul hs, subst_X hs, Sum.elim_inl, Sum.elim_inr] at hL
  have hdeg2 : d.degree = 2 := by
    dsimp [d]
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  have h1 : coeff d (X (Sum.inr i1) + X (Sum.inl i1) :
      MvPowerSeries (Fin (n + 2) ⊕ Fin (n + 2)) R) = 0 := by
    rw [map_add, coeff_X, coeff_X, ite_eq_right, ite_eq_right, add_zero]
    · intro hd; have := congrArg Finsupp.degree hd; simp [hdeg2] at this
    · intro hd; have := congrArg Finsupp.degree hd; simp [hdeg2] at this
  have h2 : coeff d (X (Sum.inl i1) + X (Sum.inr i1) :
      MvPowerSeries (Fin (n + 2) ⊕ Fin (n + 2)) R) = 0 := by
    rw [map_add, coeff_X, coeff_X, ite_eq_right, ite_eq_right, add_zero]
    · intro hd; have := congrArg Finsupp.degree hd; simp [hdeg2] at this
    · intro hd; have := congrArg Finsupp.degree hd; simp [hdeg2] at this
  have hLmul : coeff d ((X (Sum.inr i0) : MvPowerSeries (Fin (n + 2) ⊕ Fin (n + 2)) R) *
      X (Sum.inl i1)) = 0 := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
    intro hd
    have h0 := congrArg (fun f : (Fin (n + 2) ⊕ Fin (n + 2)) →₀ ℕ ↦ f (Sum.inl i0)) hd
    simp [d, i0, i1] at h0
  have hRmul : coeff d ((X (Sum.inl i0) : MvPowerSeries (Fin (n + 2) ⊕ Fin (n + 2)) R) *
      X (Sum.inr i1)) = 1 := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
  change coeff d (X (Sum.inr i1) + X (Sum.inl i1) +
      (X (Sum.inr i0) : MvPowerSeries (Fin (n + 2) ⊕ Fin (n + 2)) R) * X (Sum.inl i1)) =
    coeff d (X (Sum.inl i1) + X (Sum.inr i1) + X (Sum.inl i0) * X (Sum.inr i1)) at hL
  rw [map_add, h1, hLmul, add_zero, map_add, h2, hRmul, zero_add] at hL
  exact zero_ne_one hL

/-- Over any nontrivial commutative ring `R` and any `n : ℕ`, `affineProd R n` admits no
isomorphism to `additive (Fin (n + 2)) R`. -/
theorem isEmpty_iso_affineProd_additive {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    IsEmpty (MvFormalGroupIso (affineProd R n) (additive (Fin (n + 2)) R)) :=
  ⟨fun e ↦ not_isComm_affineProd n (isComm_of_iso_additive (affineProd R n) e)⟩

/-- Over any nontrivial commutative ring `R`, `affineTwo R` admits no isomorphism to
`additive (Fin 2) R`. -/
theorem isEmpty_iso_affineTwo_additive {R : Type*} [CommRing R] [Nontrivial R] :
    IsEmpty (MvFormalGroupIso (affineTwo R) (additive (Fin 2) R)) :=
  ⟨fun e ↦ not_isComm_affineTwo (isComm_of_iso_additive (affineTwo R) e)⟩

end CommutativityObstruction

end MvFormalGroup
