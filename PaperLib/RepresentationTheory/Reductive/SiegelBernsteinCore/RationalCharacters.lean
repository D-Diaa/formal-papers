module

public import PaperLib.Geometry.Lie.MatrixLieGroup.Basic
public import PaperLib.GroupTheory.ArithmeticLattice.Lattice
public import PaperLib.RepresentationTheory.ReductiveGroup.ArithmeticSubgroups
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.Bialgebra.GroupLike.Map
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Rational Characters, Matrix Exponentials, and Forward Lattice Criteria

For a closed linear algebraic `ℚ`-group `G = Spec(H)` cut out in `GL_{n, ℚ}` by a Hopf ideal
`I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)` with coordinate Hopf
algebra `H = O(GL_{n, ℚ}) / I`, this module develops the unconditional forward directions of the
Borel–Harish-Chandra and Godement lattice criteria under standard Lean axioms:

1. **Real evaluation and `G(ℤ)`-integrality**: `groupLikeRealHom I χ : G(ℝ) →* ℝˣ`
   is continuous and satisfies `|χ(γ)| = 1` and `χ(γ)^2 = 1` on `integralSubgroup I`.
2. **One-parameter matrix exponentials**: `matrixExp_mem_realPointsSubgroup` and
   `groupLikeRealHom_matrixExp` (`PaperLib.Matrix.expGL (t • X) ∈ G(ℝ)` and
   `χ(PaperLib.Matrix.expGL (t • X)) = Real.exp (t * d_quot χ)`).
3. **Unconditional forward Borel–Harish-Chandra**: `exists_abs_groupLikeRealHom_ne_one_of_ne_one`
   and `subsingleton_groupLike_of_isLattice` for geometrically connected / reductive `ℚ`-groups.
4. **Unconditional forward Godement and witnesses**:
   `forall_laurentBialgHom_eq_counit_of_isUniformLattice`,
   `subsingleton_laurentBialgHom_of_isUniformLattice`, `subsingleton_groupLike_of_isUniformLattice`,
   and self-contained witnesses on `SO_n`, `SL₂`, and `GL₁`.
-/

public section
open CategoryTheory Matrix MeasureTheory Topology WithConv
open _root_.HopfAlgebra
open scoped LaurentPolynomial Pointwise TensorProduct
namespace PaperLib.HopfAlgebra

private lemma realPointsMulEquiv_symm_apply_mk {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (g : ↥(realPointsSubgroup I)) (x : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) :
    ((realPointsMulEquiv I).symm g).ofConv (Ideal.Quotient.mkₐ ℚ I.toIdeal x) =
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) n).symm g.1).ofConv x := by
  have h := coe_realPointsMulEquiv_apply I ((realPointsMulEquiv I).symm g)
  rw [MulEquiv.apply_symm_apply] at h
  have h2 := congrArg (fun u ↦
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) n).symm u).ofConv x) h
  rw [MulEquiv.symm_apply_apply, TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply] at h2
  exact h2.symm

/-! ### 1. Real evaluation of rational characters and integrality on `G(ℤ)` -/
section RealCharacters
variable {n : ℕ} (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))

/-- Evaluation of a `ℚ`-rational character `χ : GroupLike ℚ (O(GL_{n,ℚ})/I)` on real points
`↥(realPointsSubgroup I) →* ℝˣ`. -/
noncomputable def groupLikeRealHom (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj) :
    ↥(realPointsSubgroup I) →* ℝˣ where
  toFun g := Units.map ((realPointsMulEquiv I).symm g).ofConv.toMonoidHom (GroupLike.toUnits ℚ χ)
  map_one' := by
    apply Units.ext
    change ((realPointsMulEquiv I).symm 1).ofConv (χ : (generalLinearQuotient ℚ n I).obj) = 1
    rw [map_one]
    have h1 : (1 : WithConv (CommHopfAlgCat.quotient
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) I →ₐ[ℚ] ℝ)).ofConv
        (χ : (generalLinearQuotient ℚ n I).obj) =
        algebraMap ℚ ℝ (Coalgebra.counit (R := ℚ) (χ : (generalLinearQuotient ℚ n I).obj)) := by
      simp [AlgHom.convOne_apply]
    rw [h1, χ.2.counit_eq_one, map_one]
  map_mul' g₁ g₂ := by
    apply Units.ext
    change ((realPointsMulEquiv I).symm (g₁ * g₂)).ofConv (χ : (generalLinearQuotient ℚ n I).obj) =
      ((realPointsMulEquiv I).symm g₁).ofConv (χ : (generalLinearQuotient ℚ n I).obj) *
        ((realPointsMulEquiv I).symm g₂).ofConv (χ : (generalLinearQuotient ℚ n I).obj)
    rw [map_mul, AlgHom.convMul_apply, χ.2.comul_eq_tmul_self]; simp

/-- Unfolding of `groupLikeRealHom` on an element `g`. -/
theorem groupLikeRealHom_def (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj)
    (g : ↥(realPointsSubgroup I)) :
    groupLikeRealHom I χ g =
      Units.map ((realPointsMulEquiv I).symm g).ofConv.toMonoidHom (GroupLike.toUnits ℚ χ) := by rfl

/-- Real value of `groupLikeRealHom I χ g`. -/
@[simp, grind =]
theorem groupLikeRealHom_apply (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj)
    (g : ↥(realPointsSubgroup I)) :
    ((groupLikeRealHom I χ g : ℝˣ) : ℝ) =
      ((realPointsMulEquiv I).symm g).ofConv (χ : (generalLinearQuotient ℚ n I).obj) := by rfl

/-- Inverse real value of `groupLikeRealHom I χ g`. -/
theorem groupLikeRealHom_inv_apply (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj)
    (g : ↥(realPointsSubgroup I)) :
    (((groupLikeRealHom I χ g)⁻¹ : ℝˣ) : ℝ) =
      ((realPointsMulEquiv I).symm g).ofConv ((χ⁻¹ : GroupLike ℚ _) : _) := by
  have h1 : ((groupLikeRealHom I χ g : ℝˣ) : ℝ) *
      ((realPointsMulEquiv I).symm g).ofConv ((χ⁻¹ : GroupLike ℚ _) : _) = 1 := by
    rw [groupLikeRealHom_apply, ← map_mul, ← GroupLike.val_mul, mul_inv_cancel,
      GroupLike.val_one, map_one]
  have h2 : ((groupLikeRealHom I χ g : ℝˣ) : ℝ) * (((groupLikeRealHom I χ g)⁻¹ : ℝˣ) : ℝ) = 1 := by
    exact_mod_cast Units.mul_inv (groupLikeRealHom I χ g)
  exact mul_left_cancel₀ (groupLikeRealHom I χ g).ne_zero (h2.trans h1.symm)

/-- The trivial rational character evaluates to the trivial homomorphism `1`. -/
@[simp]
theorem groupLikeRealHom_one :
    groupLikeRealHom I (1 : GroupLike ℚ (generalLinearQuotient ℚ n I).obj) = 1 := by
  ext g; simp [groupLikeRealHom_apply]

/-- `groupLikeRealHom` is multiplicative in the rational character. -/
@[simp]
theorem groupLikeRealHom_mul
    (χ₁ χ₂ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj) :
    groupLikeRealHom I (χ₁ * χ₂) = groupLikeRealHom I χ₁ * groupLikeRealHom I χ₂ := by
  ext g; simp [groupLikeRealHom_apply, GroupLike.val_mul, map_mul]

/-- Continuity of the real-valued coordinate `g ↦ (groupLikeRealHom I χ g : ℝ)`. -/
theorem continuous_coe_groupLikeRealHom
    (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj) :
    Continuous (fun g : ↥(realPointsSubgroup I) ↦ (groupLikeRealHom I χ g : ℝ)) := by
  have hsymm : Continuous (realPointsMulEquiv I).symm := by
    rw [← coe_realPointsContinuousMulEquiv I]
    exact (realPointsContinuousMulEquiv I).symm.continuous
  exact (TauCeti.PointTopology.continuous_eval_ofConv (k := ℚ) (R := ℝ) _).comp hsymm

/-- Continuity of `groupLikeRealHom I χ : ↥(realPointsSubgroup I) →* ℝˣ`. -/
theorem continuous_groupLikeRealHom
    (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj) :
    Continuous (groupLikeRealHom I χ) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_coe_groupLikeRealHom I χ, ?_⟩
  rw [show (fun g : ↥(realPointsSubgroup I) ↦ (((groupLikeRealHom I χ g)⁻¹ : ℝˣ) : ℝ)) =
    fun g ↦ (groupLikeRealHom I χ⁻¹ g : ℝ) from funext (groupLikeRealHom_inv_apply I χ)]
  exact continuous_coe_groupLikeRealHom I χ⁻¹

private noncomputable def glGen (n : ℕ) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) → TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n
  | .inl ij => TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℚ n
      (TauCeti.GeneralLinear.coordinateRingMap ℚ n (MvPolynomial.X ij))
  | .inr ij => HopfAlgebra.antipode ℚ (A := TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)
      (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℚ n
        (TauCeti.GeneralLinear.coordinateRingMap ℚ n (MvPolynomial.X ij)))

private lemma aeval_glGen_surjective (n : ℕ) :
    Function.Surjective (MvPolynomial.aeval (R := ℚ) (glGen n)) := by
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]; refine top_unique ?_
  rw [← TauCeti.GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X ℚ n,
    Algebra.adjoin_le_iff]
  rintro x (⟨ij, rfl⟩ | ⟨ij, rfl⟩)
  · exact Algebra.subset_adjoin ⟨.inl ij, rfl⟩
  · exact Algebra.subset_adjoin ⟨.inr ij, rfl⟩

private lemma point_apply_glGen {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin n) A) (k : (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := A) n).symm M).ofConv (glGen n k) =
      match k with
      | .inl ij => (M : Matrix (Fin n) (Fin n) A) ij.1 ij.2
      | .inr ij => (↑M⁻¹ : Matrix (Fin n) (Fin n) A) ij.1 ij.2 := by
  cases k with
  | inl ij => simp [glGen, TauCeti.GeneralLinear.pointsMulEquiv_symm_apply]
  | inr ij =>
    simpa [glGen] using (TauCeti.GeneralLinear.coe_inv_pointsMulEquiv_apply (R := ℚ) (A := A) n
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := A) n).symm M) ij.1 ij.2).symm

private lemma rat_den_eq_one_of_bounded_den_pow {D : ℕ} (hD : 0 < D) {q : ℚ}
    (hpow : ∀ k : ℕ, ∃ m : ℤ, (D : ℚ) * q ^ k = (m : ℚ)) : q.den = 1 := by
  by_contra hne; have hge : 2 ≤ q.den := by have := q.den_pos; omega
  obtain ⟨m, hm⟩ := hpow D
  have hden_ne : ((q.den : ℚ) ^ D) ≠ 0 := pow_ne_zero D (Nat.cast_ne_zero.mpr q.den_pos.ne')
  have hm' : (D : ℚ) * (q.num : ℚ) ^ D = (m : ℚ) * (q.den : ℚ) ^ D := by
    rw [← Rat.num_div_den q, div_pow, mul_div_assoc', div_eq_iff hden_ne] at hm; exact hm
  have hint : (D : ℤ) * q.num ^ D = m * (q.den : ℤ) ^ D := by exact_mod_cast hm'
  have hdvd_nat : q.den ^ D ∣ D * q.num.natAbs ^ D := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr
      (show ((q.den : ℤ) ^ D) ∣ (D : ℤ) * q.num ^ D from ⟨m, by linarith⟩)
  have hle : q.den ^ D ≤ D :=
    Nat.le_of_dvd hD ((q.reduced.symm.pow D D).dvd_of_dvd_mul_right hdvd_nat)
  have hlt : D < 2 ^ D := Nat.lt_two_pow_self
  have hpow_le : 2 ^ D ≤ q.den ^ D := Nat.pow_le_pow_left hge D; omega

private lemma exists_int_of_mem_integralSubgroup
    (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj)
    {g : ↥(realPointsSubgroup I)} (hg : g ∈ integralSubgroup I) :
    ∃ z : ℤ, ((groupLikeRealHom I χ g : ℝˣ) : ℝ) = (z : ℝ) := by
  classical
  let qI := Ideal.Quotient.mkₐ ℚ I.toIdeal
  obtain ⟨p, hp⟩ := ((Ideal.Quotient.mkₐ_surjective ℚ I.toIdeal).comp (aeval_glGen_surjective n))
    (χ : (generalLinearQuotient ℚ n I).obj)
  let D : ℕ := ∏ d ∈ p.support, (p.coeff d).den
  have hD_pos : 0 < D := Finset.prod_pos fun d _ ↦ (p.coeff d).den_pos
  have heval_int : ∀ h ∈ integralSubgroup I, ∃ qh : ℚ,
      ((groupLikeRealHom I χ h : ℝˣ) : ℝ) = (qh : ℝ) ∧ ∃ m : ℤ, (D : ℚ) * qh = (m : ℚ) := by
    intro h hh; obtain ⟨h₀, hh₀⟩ := mem_integralSubgroup_iff.mp hh
    let vZ : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℤ := fun k ↦ match k with
      | .inl ij => (h₀ : Matrix (Fin n) (Fin n) ℤ) ij.1 ij.2
      | .inr ij => (↑h₀⁻¹ : Matrix (Fin n) (Fin n) ℤ) ij.1 ij.2
    let qh : ℚ := MvPolynomial.aeval (fun k ↦ (vZ k : ℚ)) p
    have hv_eq : ∀ k, ((realPointsMulEquiv I).symm h).ofConv (qI (glGen n k)) = (vZ k : ℝ) := by
      intro k; rw [realPointsMulEquiv_symm_apply_mk, point_apply_glGen (A := ℝ) n h.1 k]
      cases k with
      | inl ij =>
        simpa [vZ, Matrix.GeneralLinearGroup.map_apply, Int.coe_castRingHom] using congrArg
          (fun u : Matrix.GeneralLinearGroup (Fin n) ℝ ↦ (u : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2)
          hh₀.symm
      | inr ij =>
        have hmi : Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) h₀⁻¹ = h.1⁻¹ := by
          rw [map_inv]; exact congrArg Inv.inv hh₀
        have hv := congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) ℝ ↦
          (u : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) hmi.symm
        change (↑h.1⁻¹ : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2 = _
        rw [hv, Matrix.GeneralLinearGroup.map_apply]; simp [vZ]
    have hreal : ((groupLikeRealHom I χ h : ℝˣ) : ℝ) = (qh : ℝ) := by
      rw [groupLikeRealHom_apply, ← hp, Function.comp_apply]
      have haeval : ((realPointsMulEquiv I).symm h).ofConv
          (qI (MvPolynomial.aeval (R := ℚ) (glGen n) p)) =
          MvPolynomial.aeval (fun k ↦ (vZ k : ℝ)) p := by
        change (((realPointsMulEquiv I).symm h).ofConv.comp
            (qI.comp (MvPolynomial.aeval (R := ℚ) (glGen n)))) p = _
        congr 1; apply MvPolynomial.algHom_ext; intro k; simp [hv_eq k]
      rw [haeval]
      change MvPolynomial.aeval (fun k ↦ (vZ k : ℝ)) p =
        ((Algebra.ofId ℚ ℝ).comp (MvPolynomial.aeval (fun k ↦ (vZ k : ℚ)))) p
      congr 1; apply MvPolynomial.algHom_ext; intro k; simp
    refine ⟨qh, hreal, ?_⟩
    have hterm : ∀ d ∈ p.support, ∃ m : ℤ, (D : ℚ) * MvPolynomial.aeval (fun k ↦ (vZ k : ℚ))
          (MvPolynomial.monomial d (p.coeff d)) = (m : ℚ) := fun d hd ↦ by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x ↦ (p.coeff x).den) hd
      refine ⟨(p.coeff d).num * (c : ℤ) * d.prod (fun k e ↦ (vZ k) ^ e), ?_⟩
      rw [MvPolynomial.aeval_monomial, ← mul_assoc]
      have hrat : (D : ℚ) * p.coeff d = ((p.coeff d).num * (c : ℤ) : ℚ) := by
        have hD_eq : D = (p.coeff d).den * c := hc; rw [hD_eq, Nat.cast_mul]; push_cast
        rw [mul_right_comm, mul_comm ((p.coeff d).den : ℚ) (p.coeff d), Rat.mul_den_eq_num]
      have hprod : (d.prod fun k e ↦ (vZ k : ℚ) ^ e) = ((d.prod fun k e ↦ vZ k ^ e : ℤ) : ℚ) := by
        simp [Finsupp.prod]
      change (D : ℚ) * p.coeff d * (d.prod fun k e ↦ (vZ k : ℚ) ^ e) = _
      rw [hrat, hprod]; push_cast; ring
    refine ⟨∑ d ∈ p.support.attach, (hterm d.1 d.2).choose, ?_⟩
    conv_lhs => rw [show qh = MvPolynomial.aeval (fun k ↦ (vZ k : ℚ)) p from rfl,
      p.as_sum, ← Finset.sum_attach p.support]
    rw [map_sum, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun d _ ↦ (hterm d.1 d.2).choose_spec
  obtain ⟨qg, hqg_real, _⟩ := heval_int g hg
  have hpow : ∀ k : ℕ, ∃ m : ℤ, (D : ℚ) * qg ^ k = (m : ℚ) := fun k ↦ by
    obtain ⟨qk, hqk_real, m, hm⟩ := heval_int (g ^ k) (pow_mem hg k)
    have hqk_eq : qk = qg ^ k := Rat.cast_injective (α := ℝ) <| by
      rw [← hqk_real, map_pow, Units.val_pow_eq_pow_val, hqg_real, Rat.cast_pow]
    exact ⟨m, hqk_eq ▸ hm⟩
  refine ⟨qg.num, ?_⟩
  rw [hqg_real, ← Rat.num_div_den qg, rat_den_eq_one_of_bounded_den_pow hD_pos hpow]; simp

/-- **Integrality of rational characters on `G(ℤ)`:** for every `g ∈ integralSubgroup I` and every
`χ : GroupLike ℚ (O(GL_{n,ℚ})/I)`, `|(groupLikeRealHom I χ g : ℝ)| = 1`. -/
theorem abs_groupLikeRealHom_eq_one_of_mem_integralSubgroup
    (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj)
    {g : ↥(realPointsSubgroup I)} (hg : g ∈ integralSubgroup I) :
    |((groupLikeRealHom I χ g : ℝˣ) : ℝ)| = 1 := by
  obtain ⟨z₁, hz₁⟩ := exists_int_of_mem_integralSubgroup I χ hg
  obtain ⟨z₂, hz₂⟩ := exists_int_of_mem_integralSubgroup I χ (inv_mem hg)
  have hprod_int : z₁ * z₂ = 1 := by
    have hprod : (z₁ : ℝ) * (z₂ : ℝ) = 1 := by
      rw [← hz₁, ← hz₂, map_inv]; exact_mod_cast Units.mul_inv (groupLikeRealHom I χ g)
    exact_mod_cast hprod
  rw [hz₁]; rcases Int.eq_one_or_neg_one_of_mul_eq_one hprod_int with rfl | rfl <;> norm_num

/-- Every `ℚ`-rational character satisfies `(χ(g))^2 = 1` on `integralSubgroup I`. -/
theorem sq_groupLikeRealHom_eq_one_of_mem_integralSubgroup
    (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj)
    {g : ↥(realPointsSubgroup I)} (hg : g ∈ integralSubgroup I) :
    ((groupLikeRealHom I χ g : ℝˣ) : ℝ) ^ 2 = 1 := by
  rw [← sq_abs, abs_groupLikeRealHom_eq_one_of_mem_integralSubgroup I χ hg, one_pow]

end RealCharacters

/-! ### 2. One-parameter matrix exponentials into `G(ℝ)` -/
section MatrixExponential

private noncomputable def matrixToEndCLM {n : ℕ} :
    Matrix (Fin n) (Fin n) ℝ ≃ₐ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := LinearMap.toMatrix'_toLin' A
  right_inv T := by
    ext v i; change Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap) v i = T v i
    rw [Matrix.toLin'_toMatrix']; rfl
  map_mul' A B := by ext v i; simp [Matrix.mulVec_mulVec]
  map_add' A B := by ext v i; simp
  commutes' r := by ext v i; simp [Algebra.algebraMap_eq_smul_one]

private lemma matrixToEndCLM_apply_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : matrixToEndCLM A (Pi.single j 1) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']

private lemma matrixToEndCLM_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixToEndCLM (NormedSpace.exp A) = NormedSpace.exp (matrixToEndCLM A) := by
  have hcont : Continuous (matrixToEndCLM (n := n)).symm := by
    refine continuous_matrix fun i j ↦ ?_
    have h : (fun T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦ (matrixToEndCLM (n := n)).symm T i j) =
        fun T ↦ T (Pi.single j 1) i := funext fun T ↦ by
      rw [← matrixToEndCLM_apply_single ((matrixToEndCLM (n := n)).symm T) i j,
        AlgEquiv.apply_symm_apply]
    rw [h]
    exact (continuous_apply i).comp
      (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1)).continuous
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (matrixToEndCLM A)).map
    (matrixToEndCLM (n := n)).symm.toAddMonoidHom hcont
  have hfun : (matrixToEndCLM (n := n)).symm.toAddMonoidHom ∘
      (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (matrixToEndCLM A) ^ k) =
      fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k := funext fun k ↦ by
    change (matrixToEndCLM (n := n)).symm (((k.factorial : ℝ)⁻¹) • (matrixToEndCLM A) ^ k) = _
    rw [map_smul, map_pow, AlgEquiv.symm_apply_apply]
  rw [hfun] at hs
  have hexp : NormedSpace.exp A = (matrixToEndCLM (n := n)).symm
      (NormedSpace.exp (matrixToEndCLM A)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]; exact hs.tsum_eq
  rw [hexp, AlgEquiv.apply_symm_apply]

private lemma matrixExp_smul_comm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) := by
  have h1 := (hasDerivAt_exp_smul_const (matrixToEndCLM A) t).unique
    (hasDerivAt_exp_smul_const' (matrixToEndCLM A) t)
  ext i j
  have h2 := congrArg (fun f : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦ f (Pi.single j 1) i) h1
  simpa [← map_smul, ← matrixToEndCLM_exp, ← map_mul, matrixToEndCLM_apply_single] using h2

private lemma hasDerivAt_matrixExp_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  let evalIJ : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1))
  have hcomp :=
    evalIJ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (matrixToEndCLM A) t)
  have hfun : (evalIJ ∘ fun u : ℝ ↦ NormedSpace.exp (u • matrixToEndCLM A)) =
      fun u : ℝ ↦ NormedSpace.exp (u • A) i j := funext fun u ↦ by
    simp only [Function.comp_def, evalIJ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply,
      ← map_smul, ← matrixToEndCLM_exp, matrixToEndCLM_apply_single]
  have hval : evalIJ (NormedSpace.exp (t • matrixToEndCLM A) * matrixToEndCLM A) =
      (NormedSpace.exp (t • A) * A) i j := by
    simp only [evalIJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply, ← map_smul, ← matrixToEndCLM_exp, ← map_mul,
      matrixToEndCLM_apply_single]
  rw [hfun, hval] at hcomp; exact hcomp

private lemma hasDerivAt_eval_matrixExp {n : ℕ}
    (d : Derivation ℝ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n)
      (TauCeti.Bialgebra.CounitAlgebra ℝ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) ℝ))
    (p : TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).symm
        (PaperLib.Matrix.expGL (u • TauCeti.GeneralLinear.tangentMatrix n d))).ofConv p)
      (((TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).symm
        (PaperLib.Matrix.expGL (t • TauCeti.GeneralLinear.tangentMatrix n d))).ofConv
        (TauCeti.Bialgebra.leftInvariantDerivation d p)) t := by
  let X := TauCeti.GeneralLinear.tangentMatrix n d
  let ev : ℝ → TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℝ := fun u ↦
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).symm
      (PaperLib.Matrix.expGL (u • X))).ofConv
  let D := TauCeti.Bialgebra.leftInvariantDerivation d
  let S : Subalgebra ℝ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n) :=
    { carrier := {q | ∀ u : ℝ, HasDerivAt (fun s ↦ ev s q) (ev u (D q)) u}
      mul_mem' := fun {a b} ha hb u ↦ by
        have hfun : (fun s ↦ ev s (a * b)) = fun s ↦ ev s a * ev s b := funext fun s ↦ map_mul _ _ _
        have hval : ev u (D (a * b)) = ev u (D a) * ev u b + ev u a * ev u (D b) := by
          rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]; ring
        rw [hfun, hval]; exact (ha u).mul (hb u)
      one_mem' := fun u ↦ by
        simpa [map_one, Derivation.map_one_eq_zero, map_zero] using hasDerivAt_const u (1 : ℝ)
      add_mem' := fun {a b} ha hb u ↦ by
        have hfun : (fun s ↦ ev s (a + b)) = fun s ↦ ev s a + ev s b := funext fun s ↦ map_add _ _ _
        rw [hfun, map_add, map_add]; exact (ha u).add (hb u)
      zero_mem' := fun u ↦ by simpa [map_zero] using hasDerivAt_const u (0 : ℝ)
      algebraMap_mem' := fun r u ↦ by
        simpa [AlgHom.commutes, Derivation.map_algebraMap, map_zero] using hasDerivAt_const u r }
  have hDG_entry : ∀ (i j : Fin n) (u : ℝ),
      ev u (D (TauCeti.GeneralLinear.genericMatrix ℝ n i j)) = (NormedSpace.exp (u • X) * X) i j :=
    fun i j u ↦ by
      rw [TauCeti.GeneralLinear.leftInvariantDerivation_genericMatrix, map_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, smul_eq_mul, mul_comm]; simp [ev, X,
          TauCeti.GeneralLinear.genericMatrix_apply,
          TauCeti.GeneralLinear.pointsMulEquiv_symm_apply]
  have hgenX : ∀ i j : Fin n, TauCeti.GeneralLinear.genericMatrix ℝ n i j ∈ S := fun i j u ↦ by
    have hfun : (fun s : ℝ ↦ ev s (TauCeti.GeneralLinear.genericMatrix ℝ n i j)) =
        fun s : ℝ ↦ NormedSpace.exp (s • X) i j := funext fun s ↦ by
      simp [ev, TauCeti.GeneralLinear.genericMatrix_apply,
        TauCeti.GeneralLinear.pointsMulEquiv_symm_apply]
    rw [hfun, hDG_entry i j u]; exact hasDerivAt_matrixExp_entry X u i j
  have hinv_eq : ∀ (a b : Fin n) (s : ℝ),
      ev s (HopfAlgebra.antipode ℝ (A := TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n)
        (TauCeti.GeneralLinear.genericMatrix ℝ n a b)) = NormedSpace.exp ((-s) • X) a b := by
    intro a b s
    have h1 := (TauCeti.GeneralLinear.coe_inv_pointsMulEquiv_apply (R := ℝ) (A := ℝ) n
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).symm
        (PaperLib.Matrix.expGL (s • X))) a b).symm
    rw [MulEquiv.apply_symm_apply, ← PaperLib.Matrix.expGL_neg, PaperLib.Matrix.coe_expGL,
      ← neg_smul] at h1
    simpa [ev, TauCeti.GeneralLinear.genericMatrix_apply] using h1
  have hgenInv : ∀ i j : Fin n,
      HopfAlgebra.antipode ℝ (A := TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n)
        (TauCeti.GeneralLinear.genericMatrix ℝ n i j) ∈ S := fun i j u ↦ by
    have hD_inv : ev u (D (HopfAlgebra.antipode ℝ
          (A := TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n)
          (TauCeti.GeneralLinear.genericMatrix ℝ n i j))) =
        -(NormedSpace.exp ((-u) • X) * X) i j := by
      let G := TauCeti.GeneralLinear.genericMatrix ℝ n
      let Ginv := G.map (HopfAlgebra.antipodeAlgHom (R := ℝ)
        (A := TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n))
      have hprod : Ginv * G = 1 := by
        rw [show Ginv = G⁻¹ from TauCeti.GeneralLinear.map_antipode_genericMatrix ℝ n]
        exact Matrix.nonsing_inv_mul G (TauCeti.GeneralLinear.isUnit_det_genericMatrix ℝ n)
      have hDG : (G.map D).map (ev u) = NormedSpace.exp (u • X) * X := by
        ext a b; exact hDG_entry a b u
      have hGev : G.map (ev u) = NormedSpace.exp (u • X) := by
        ext a b; simp [ev, G, TauCeti.GeneralLinear.genericMatrix_apply,
          TauCeti.GeneralLinear.pointsMulEquiv_symm_apply]
      have hGinvev : Ginv.map (ev u) = NormedSpace.exp ((-u) • X) := by ext a b; exact hinv_eq a b u
      have hleib : (Ginv.map D) * G + Ginv * (G.map D) = 0 := by
        ext a b
        have h0 : D ((Ginv * G) a b) = 0 := by rw [hprod, Matrix.one_apply]; split_ifs <;> simp
        rw [Matrix.mul_apply, map_sum] at h0
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
        rw [← Finset.sum_add_distrib, ← h0]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [D.leibniz, smul_eq_mul, smul_eq_mul]; ring
      have hev0 : ((Ginv.map D).map (ev u)) * (G.map (ev u)) +
          (Ginv.map (ev u)) * ((G.map D).map (ev u)) = 0 := by
        simpa [Matrix.map_add, Matrix.map_mul] using congrArg (Matrix.map · (ev u)) hleib
      rw [hGev, hGinvev, hDG] at hev0
      have hsolve : (Ginv.map D).map (ev u) = -(NormedSpace.exp ((-u) • X) * X) := by
        have h1 := congrArg (· * NormedSpace.exp ((-u) • X)) (eq_neg_of_add_eq_zero_left hev0)
        have hmul : NormedSpace.exp (u • X) * NormedSpace.exp ((-u) • X) = 1 := by
          rw [neg_smul]; exact Matrix.exp_mul_exp_neg (u • X)
        have hinv : NormedSpace.exp ((-u) • X) * NormedSpace.exp (u • X) = 1 := by
          rw [neg_smul]; exact Matrix.exp_neg_mul_exp (u • X)
        rw [Matrix.mul_assoc, hmul, Matrix.mul_one, neg_mul, ← Matrix.mul_assoc, hinv,
          Matrix.one_mul, ← matrixExp_smul_comm X (-u)] at h1; exact h1
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hsolve
    rw [funext (hinv_eq i j), hD_inv]
    simpa [Function.comp_def] using
      HasDerivAt.comp u (hasDerivAt_matrixExp_entry X (-u) i j) (hasDerivAt_neg u)
  have htop : S = ⊤ := top_unique <| by
    rw [← TauCeti.GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X ℝ n,
      Algebra.adjoin_le_iff]
    rintro x (⟨ij, rfl⟩ | ⟨ij, rfl⟩)
    · simpa [TauCeti.GeneralLinear.genericMatrix_apply] using hgenX ij.1 ij.2
    · simpa [TauCeti.GeneralLinear.genericMatrix_apply] using hgenInv ij.1 ij.2
  exact (htop ▸ trivial : p ∈ S) t

private lemma leftInvariantDerivation_mem_subcoalgebra {k C : Type*} [Field k] [CommRing C]
    [Bialgebra k C] (d : Derivation k C (TauCeti.Bialgebra.CounitAlgebra k C k))
    (V : TauCeti.Subcoalgebra k C) {x : C} (hx : x ∈ V) :
    TauCeti.Bialgebra.leftInvariantDerivation d x ∈ V := by
  rw [TauCeti.Bialgebra.leftInvariantDerivation_apply]
  obtain ⟨z, hz⟩ := V.comul_mem hx; rw [← hz]; clear hz
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.tensorComponent_tmul]
    exact SMulMemClass.smul_mem _ a.2
  | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv

private lemma ode_zero_of_linear {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → Fin m → ℝ) (hy0 : ∀ i, y 0 i = 0)
    (hderiv : ∀ t i, HasDerivAt (fun u ↦ y u i) ((C *ᵥ y t) i) t) :
    ∀ t i, y t i = 0 := by
  let z : ℝ → Fin m → ℝ := fun t ↦ NormedSpace.exp ((-t) • C) *ᵥ y t
  have hz_deriv : ∀ t i, HasDerivAt (fun u ↦ z u i) 0 t := fun t i ↦ by
    have hsum : HasDerivAt (fun u ↦ ∑ j : Fin m, NormedSpace.exp ((-u) • C) i j * y u j)
        (∑ j : Fin m, ((-(NormedSpace.exp ((-t) • C) * C)) i j * y t j +
          NormedSpace.exp ((-t) • C) i j * (C *ᵥ y t) j)) t :=
      HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.mul
        (by simpa [Function.comp_def] using
          HasDerivAt.comp t (hasDerivAt_matrixExp_entry C (-t) i j) (hasDerivAt_neg t)) (hderiv t j)
    have hzero : (∑ j : Fin m, ((-(NormedSpace.exp ((-t) • C) * C)) i j * y t j +
        NormedSpace.exp ((-t) • C) i j * (C *ᵥ y t) j)) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ j : Fin m, (-(NormedSpace.exp ((-t) • C) * C)) i j * y t j) =
          -(((NormedSpace.exp ((-t) • C) * C) *ᵥ y t) i) := by simp [Matrix.mulVec, dotProduct]
      have h2 : (∑ j : Fin m, NormedSpace.exp ((-t) • C) i j * (C *ᵥ y t) j) =
          (NormedSpace.exp ((-t) • C) *ᵥ (C *ᵥ y t)) i := by simp [Matrix.mulVec, dotProduct]
      rw [h1, h2, Matrix.mulVec_mulVec, neg_add_cancel]
    rw [hzero] at hsum; simpa [z, Matrix.mulVec, dotProduct] using hsum
  have hz_zero : ∀ t i, z t i = 0 := fun t i ↦ by
    rw [is_const_of_deriv_eq_zero (fun u ↦ (hz_deriv u i).differentiableAt)
      (fun u ↦ (hz_deriv u i).deriv) t 0]; simp [z, Matrix.mulVec, dotProduct, hy0]
  intro t i
  have hmul : NormedSpace.exp (t • C) * NormedSpace.exp ((-t) • C) = 1 := by
    rw [neg_smul]; exact Matrix.exp_mul_exp_neg (t • C)
  have hvec : y t = NormedSpace.exp (t • C) *ᵥ z t := by
    change y t = NormedSpace.exp (t • C) *ᵥ (NormedSpace.exp ((-t) • C) *ᵥ y t)
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  rw [hvec, show z t = 0 from funext (hz_zero t), Matrix.mulVec_zero, Pi.zero_apply]

private lemma pointsMulEquiv_symm_baseChange_eq {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) :
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm M).ofConv x =
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).symm M).ofConv
        ((TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso ℚ ℝ n).hom.hom (1 ⊗ₜ[ℚ] x)) := by
  let e := TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso ℚ ℝ n
  let evR := ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).symm M).ofConv
  let f₁ : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n →ₐ[ℚ] ℝ :=
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm M).ofConv
  let f₂ : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n →ₐ[ℚ] ℝ :=
    ((evR.comp e.hom.hom.toAlgHom).restrictScalars ℚ).comp Algebra.TensorProduct.includeRight
  have hfeq : f₁ = f₂ := by
    apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext; intro i j
    change f₁ _ = evR (e.hom.hom (1 ⊗ₜ[ℚ] _))
    rw [TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_X]
    simp [f₁, evR, TauCeti.GeneralLinear.pointsMulEquiv_symm_apply]
  exact DFunLike.congr_fun hfeq x

/-- **One-parameter matrix exponential into `G(ℝ)`:** for any Hopf ideal `I` of `O(GL_{n, ℚ})`
and any real tangent vector `d ∈ I.lieSubalgebra (B := ℝ)` with tangent matrix
`X = TauCeti.GeneralLinear.tangentMatrix n d`, the matrix exponential
`PaperLib.Matrix.expGL (t • X)` lies in `realPointsSubgroup I` for every `t : ℝ`. -/
theorem matrixExp_mem_realPointsSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (d : Derivation ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)
      (TauCeti.Bialgebra.CounitAlgebra ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) ℝ))
    (hd : d ∈ I.lieSubalgebra (B := ℝ)) (t : ℝ) :
    PaperLib.Matrix.expGL (t • TauCeti.GeneralLinear.tangentMatrix n d) ∈ realPointsSubgroup I := by
  classical
  let H_Q := TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n
  let H_R := TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n
  let e := TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso ℚ ℝ n
  let I_bc := TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := ℝ) I
  let I_R : TauCeti.HopfIdeal ℝ H_R := I_bc.map e.hom.hom
  let d_R := TauCeti.GeneralLinear.tangentCoefficientLieEquiv ℚ ℝ n d
  have hX : TauCeti.GeneralLinear.tangentMatrix n d_R = TauCeti.GeneralLinear.tangentMatrix n d :=
    TauCeti.GeneralLinear.tangentMatrix_tangentCoefficientLieEquiv ℚ ℝ n d
  have hd_bc : TauCeti.tangentBaseChangeLieEquiv (R := ℚ) (K := ℝ) d ∈
      I_bc.lieSubalgebra (B := ℝ) := by
    have hspan : I_bc.toIdeal = Ideal.span
        ((Algebra.TensorProduct.includeRight : H_Q →ₐ[ℚ] ℝ ⊗[ℚ] H_Q) '' (I.toIdeal : Set H_Q)) := by
      change (TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := ℝ) I).toIdeal = _
      rw [TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, Ideal.map]
    rw [TauCeti.HopfIdeal.mem_lieSubalgebra_iff_of_toIdeal_eq_span I_bc hspan]
    rintro _ ⟨x, hx, rfl⟩
    rw [Algebra.TensorProduct.includeRight_apply, TauCeti.tangentBaseChangeLieEquiv_tmul,
      (TauCeti.HopfIdeal.mem_lieSubalgebra_iff I d).mp hd x hx, map_zero, mul_zero, map_zero]
  have hd_R : d_R ∈ I_R.lieSubalgebra (B := ℝ) := by
    rw [TauCeti.HopfIdeal.lieSubalgebra_map, LieSubalgebra.mem_comap,
      TauCeti.derivationCompLieHom_apply,
      TauCeti.GeneralLinear.derivationComp_tangentCoefficientLieEquiv]; exact hd_bc
  let D := TauCeti.Bialgebra.leftInvariantDerivation d_R
  have hD_IR : ∀ y ∈ I_R, D y ∈ I_R := fun y hy ↦ by
    let mkR : H_R →ₐc[ℝ] H_R ⧸ I_R.toIdeal := Bialgebra.Quotient.mkBialgHom (R := ℝ) I_R.toIdeal
    let d_q := (I_R.quotientLieEquiv (B := ℝ)).symm ⟨d_R, hd_R⟩
    have hcomp : TauCeti.derivationComp (B := ℝ) mkR d_q = d_R := by
      have h1 := I_R.quotientLieEquiv_apply_coe (B := ℝ) d_q
      rw [LieEquiv.apply_symm_apply] at h1; rw [← TauCeti.HopfIdeal.quotientLieHom_apply, ← h1]
    have hq : mkR (D y) = 0 := by
      rw [show D y = TauCeti.Bialgebra.leftInvariantDerivation
          (TauCeti.derivationComp (B := ℝ) mkR d_q) y from by rw [hcomp],
        BialgHom.map_leftInvariantDerivation]
      have hy0 : mkR y = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (TauCeti.HopfIdeal.mem_toIdeal.mpr hy)
      rw [hy0, map_zero]
    exact TauCeti.HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  obtain ⟨S, hS⟩ :=
    (isNoetherianRing_iff_ideal_fg H_R).mp (Algebra.FiniteType.isNoetherianRing ℝ H_R) I_R.toIdeal
  obtain ⟨V, _, hSV⟩ := TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_of_setFinite
    (k := ℝ) (S : Set H_R) S.finite_toSet
  let W : Submodule ℝ H_R := V.toSubmodule ⊓ I_R.toIdeal.restrictScalars ℝ
  have hW_fin : FiniteDimensional ℝ W :=
    Submodule.finiteDimensional_inf_left V.toSubmodule (I_R.toIdeal.restrictScalars ℝ)
  have hSW : (S : Set H_R) ⊆ W := fun s hs ↦ ⟨hSV hs, by rw [← hS]; exact Ideal.subset_span hs⟩
  have hDW : ∀ w ∈ W, D w ∈ W := fun w hw ↦
    ⟨leftInvariantDerivation_mem_subcoalgebra d_R V hw.1, hD_IR w hw.2⟩
  let b := Module.finBasis ℝ W; let m := Module.finrank ℝ W
  let T : W →ₗ[ℝ] W := D.toLinearMap.restrict hDW
  let C : Matrix (Fin m) (Fin m) ℝ := (LinearMap.toMatrix b b T)ᵀ
  let X := TauCeti.GeneralLinear.tangentMatrix n d
  let evR : ℝ → H_R →ₐ[ℝ] ℝ := fun u ↦
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).symm
      (PaperLib.Matrix.expGL (u • X))).ofConv
  let y : ℝ → Fin m → ℝ := fun u i ↦ evR u (b i).1
  have hy0 : ∀ i : Fin m, y 0 i = 0 := fun i ↦ by
    have hev0 : evR 0 (b i).1 = Coalgebra.counit (R := ℝ) (b i).1 := by
      simp only [evR, zero_smul, PaperLib.Matrix.expGL_zero, map_one]
      simp [AlgHom.convOne_apply]
    rw [show y 0 i = evR 0 (b i).1 from rfl, hev0]; exact I_R.counit_eq_zero (b i).2.2
  have hderiv : ∀ u i, HasDerivAt (fun s ↦ y s i) ((C *ᵥ y u) i) u := fun u i ↦ by
    have h1 := hasDerivAt_eval_matrixExp d_R (b i).1 u; rw [hX] at h1
    have hT : D (b i).1 = ∑ j : Fin m, C i j • (b j).1 := by
      rw [show D (b i).1 = (T (b i) : H_R) from rfl, ← b.sum_repr (T (b i)), Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [C, LinearMap.toMatrix_apply]
    have hval : evR u (D (b i).1) = (C *ᵥ y u) i := by
      rw [hT, map_sum, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    rwa [hval] at h1
  have hy_zero := ode_zero_of_linear C y hy0 hderiv
  have hW_zero : ∀ w ∈ W, evR t w = 0 := fun w hw ↦ by
    have hw_eq : w = ∑ i : Fin m, (b.repr ⟨w, hw⟩ i) • (b i).1 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
    rw [hw_eq, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, smul_eq_mul, show evR t (b i).1 = y t i from rfl, hy_zero t i, mul_zero]
  have hIR_zero : ∀ z ∈ I_R.toIdeal, evR t z = 0 := fun z hz ↦ by
    rw [← hS] at hz
    refine Submodule.span_induction (fun s hs ↦ hW_zero s (hSW hs)) (map_zero _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hz
  rw [mem_realPointsSubgroup_iff]; intro x hx; rw [pointsMulEquiv_symm_baseChange_eq]
  exact hIR_zero _ (TauCeti.HopfIdeal.mem_toIdeal.mpr (TauCeti.HopfIdeal.mem_map_of_mem e.hom.hom
    (TauCeti.CommHopfAlgCat.one_tmul_mem_baseChangeHopfIdeal hx)))

/-- **Exponential formula for a rational character on a one-parameter subgroup:**
for `d ∈ I.lieSubalgebra (B := ℝ)` with tangent matrix `X` and quotient derivation
`d_quot := (I.quotientLieEquiv (B := ℝ)).symm ⟨d, hd⟩`,
`χ(PaperLib.Matrix.expGL (t • X)) = Real.exp (t * d_quot χ)`. -/
theorem groupLikeRealHom_matrixExp {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj)
    (d : Derivation ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)
      (TauCeti.Bialgebra.CounitAlgebra ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) ℝ))
    (hd : d ∈ I.lieSubalgebra (B := ℝ)) (t : ℝ) :
    ((groupLikeRealHom I χ
        ⟨PaperLib.Matrix.expGL (t • TauCeti.GeneralLinear.tangentMatrix n d),
          matrixExp_mem_realPointsSubgroup I d hd t⟩ : ℝˣ) : ℝ) =
      Real.exp (t * TauCeti.Bialgebra.CounitAlgebra.algEquivSelf ℚ _ ℝ
        ((I.quotientLieEquiv (B := ℝ)).symm ⟨d, hd⟩
          (χ : (generalLinearQuotient ℚ n I).obj))) := by
  let X := TauCeti.GeneralLinear.tangentMatrix n d
  let γ : ℝ → ↥(realPointsSubgroup I) := fun u ↦
    ⟨PaperLib.Matrix.expGL (u • X), matrixExp_mem_realPointsSubgroup I d hd u⟩
  let f : ℝ → ℝ := fun u ↦ ((groupLikeRealHom I χ (γ u) : ℝˣ) : ℝ)
  let c : ℝ := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf ℚ _ ℝ
    ((I.quotientLieEquiv (B := ℝ)).symm ⟨d, hd⟩ (χ : (generalLinearQuotient ℚ n I).obj))
  have hf0 : f 0 = 1 := by
    have hγ0 : γ 0 = 1 := Subtype.ext (by simp [γ])
    change ((groupLikeRealHom I χ (γ 0) : ℝˣ) : ℝ) = 1; rw [hγ0, map_one, Units.val_one]
  have hf_add : ∀ s u : ℝ, f (s + u) = f s * f u := fun s u ↦ by
    have hγ : γ (s + u) = γ s * γ u := Subtype.ext (PaperLib.Matrix.expGL_add_smul X s u)
    change ((groupLikeRealHom I χ (γ (s + u)) : ℝˣ) : ℝ) = _; rw [hγ, map_mul, Units.val_mul]
  obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mkₐ_surjective ℚ I.toIdeal
    (χ : (generalLinearQuotient ℚ n I).obj)
  let e := TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso ℚ ℝ n
  let d_R := TauCeti.GeneralLinear.tangentCoefficientLieEquiv ℚ ℝ n d
  have hX : TauCeti.GeneralLinear.tangentMatrix n d_R = X :=
    TauCeti.GeneralLinear.tangentMatrix_tangentCoefficientLieEquiv ℚ ℝ n d
  let x_R := e.hom.hom (1 ⊗ₜ[ℚ] x₀)
  have hf_eq : ∀ u : ℝ, f u = ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).symm
      (PaperLib.Matrix.expGL (u • X))).ofConv x_R := fun u ↦ by
    change ((realPointsMulEquiv I).symm (γ u)).ofConv (χ : (generalLinearQuotient ℚ n I).obj) = _
    rw [← hx₀, realPointsMulEquiv_symm_apply_mk, pointsMulEquiv_symm_baseChange_eq]
  have hderiv0 : HasDerivAt f c 0 := by
    have h0 := hasDerivAt_eval_matrixExp d_R x_R 0; rw [hX] at h0
    have hfun : (fun u : ℝ ↦ ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).symm
        (PaperLib.Matrix.expGL (u • X))).ofConv x_R) = f := (funext hf_eq).symm
    have hval : ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) n).symm
        (PaperLib.Matrix.expGL ((0 : ℝ) • X))).ofConv
        (TauCeti.Bialgebra.leftInvariantDerivation d_R x_R) = c := by
      rw [zero_smul, PaperLib.Matrix.expGL_zero, map_one]
      have h1 : (1 : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℝ)).ofConv
          (TauCeti.Bialgebra.leftInvariantDerivation d_R x_R) =
          Coalgebra.counit (R := ℝ) (TauCeti.Bialgebra.leftInvariantDerivation d_R x_R) := by
        rw [AlgHom.convOne_apply]; rfl
      rw [h1, TauCeti.Bialgebra.counit_leftInvariantDerivation]
      have h2 : TauCeti.Bialgebra.CounitAlgebra.algEquivSelf ℝ _ ℝ (d_R x_R) =
          TauCeti.Bialgebra.CounitAlgebra.algEquivSelf ℝ _ ℝ
            (TauCeti.derivationComp (B := ℝ) e.hom.hom d_R (1 ⊗ₜ[ℚ] x₀)) :=
        (TauCeti.algEquivSelf_derivationComp_apply (R := ℝ) (B := ℝ) e.hom.hom d_R _).symm
      rw [h2, TauCeti.GeneralLinear.derivationComp_tangentCoefficientLieEquiv,
        TauCeti.tangentBaseChangeLieEquiv_tmul, AlgEquiv.apply_symm_apply, one_mul]
      have h3 := I.quotientLieEquiv_symm_apply_mk (B := ℝ) ⟨d, hd⟩ x₀
      dsimp only [c]; rw [← hx₀, Ideal.Quotient.mkₐ_eq_mk, h3]
      exact (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_apply ℚ _ ℝ _).trans
        (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_apply ℚ _ ℝ _).symm
    rwa [hfun, hval] at h0
  have hderiv : ∀ u : ℝ, HasDerivAt f (f u * c) u := fun u ↦ by
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (s - u)) c u := by
      simpa [Function.comp_def, mul_one] using
        HasDerivAt.comp u (by simpa [sub_self] using hderiv0) ((hasDerivAt_id u).sub_const u)
    have heq : (fun s : ℝ ↦ f u * f (s - u)) = f := funext fun s ↦ by rw [← hf_add, add_sub_cancel]
    simpa [heq] using hcomp.const_mul (f u)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u * c) * f u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := fun u ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s * c) (-c) u := by
      simpa using (hasDerivAt_neg u).mul_const c
    have hm := (HasDerivAt.exp hlin).mul (hderiv u)
    rwa [show Real.exp (-u * c) * -c * f u + Real.exp (-u * c) * (f u * c) = 0 by ring] at hm
  have hgt : Real.exp (-t * c) * f t = 1 :=
    (is_const_of_deriv_eq_zero (fun u ↦ (hg_deriv u).differentiableAt)
      (fun u ↦ (hg_deriv u).deriv) t 0).trans (by simp [g, hf0])
  have hsolve := congrArg (Real.exp (t * c) * ·) hgt
  rw [← mul_assoc, ← Real.exp_add, mul_one, show t * c + -t * c = 0 by ring, Real.exp_zero,
    one_mul] at hsolve; exact hsolve

end MatrixExponential
/-! ### 3. Unconditional forward Borel–Harish-Chandra criterion -/
section ForwardBorelHarishChandra

private lemma isDomain_of_isReduced_of_irreducibleSpace {R : Type*} [CommRing R] [Nontrivial R]
    [IsReduced R] [IrreducibleSpace (PrimeSpectrum R)] : IsDomain R := by
  have hzero : ∀ x : R, Set.univ ⊆ PrimeSpectrum.zeroLocus ({x} : Set R) → x = 0 := fun x hx ↦
    IsReduced.eq_zero x (show x ∈ nilradical R by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]; intro P hP
      exact (PrimeSpectrum.mem_zeroLocus ⟨P, hP⟩ {x}).mp
        (hx (Set.mem_univ _)) (Set.mem_singleton x))
  have hnz : NoZeroDivisors R := ⟨fun {a b} hab ↦ by
    have hunion : PrimeSpectrum.zeroLocus ({a} : Set R) ∪ PrimeSpectrum.zeroLocus ({b} : Set R) =
        Set.univ := by
      ext p; simp only [Set.mem_union, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
        Set.mem_univ, iff_true]
      exact p.isPrime.mem_or_mem (by rw [hab]; exact p.asIdeal.zero_mem)
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp
        (PreirreducibleSpace.isPreirreducible_univ (X := PrimeSpectrum R))
        _ _ (PrimeSpectrum.isClosed_zeroLocus _) (PrimeSpectrum.isClosed_zeroLocus _)
        (by rw [hunion])) with ha | hb
    · exact Or.inl (hzero a ha)
    · exact Or.inr (hzero b hb)⟩
  exact NoZeroDivisors.to_isDomain R

private lemma derivation_laurent_eq_zero_of_apply_T_one {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (D : Derivation R (LaurentPolynomial R)
      (TauCeti.Bialgebra.CounitAlgebra R (LaurentPolynomial R) B))
    (h1 : D (LaurentPolynomial.T 1) = 0) : D = 0 := by
  have hneg1 : D (LaurentPolynomial.T (-1)) = 0 := by
    have hd := congrArg D (show LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) =
        (1 : LaurentPolynomial R) by rw [← LaurentPolynomial.T_add]; simp)
    rw [D.leibniz, h1, smul_zero, add_zero, Derivation.map_one_eq_zero] at hd
    have hsmul : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) •
        D (LaurentPolynomial.T (-1)) = D (LaurentPolynomial.T (-1)) := by
      apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R (LaurentPolynomial R) B).injective
      rw [TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul,
        ← TauCeti.MultiplicativeGroup.groupLikeT_val R,
        (TauCeti.MultiplicativeGroup.groupLikeT R).2.counit_eq_one, map_one, one_mul]
    rwa [hsmul] at hd
  have hT : ∀ m : ℤ, D (LaurentPolynomial.T m) = 0 := fun m ↦ by
    induction m using Int.induction_on with
    | zero => rw [LaurentPolynomial.T_zero, Derivation.map_one_eq_zero]
    | succ k hk => rw [LaurentPolynomial.T_add, D.leibniz, hk, h1, smul_zero, smul_zero, add_zero]
    | pred k hk =>
      rw [show (-(k : ℤ) - 1) = (-(k : ℤ)) + (-1) by ring, LaurentPolynomial.T_add,
        D.leibniz, hk, hneg1, smul_zero, smul_zero, add_zero]
  ext p; change D p = 0
  induction p using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, hf, hg, add_zero]
  | C_mul_T n a =>
    rw [show LaurentPolynomial.C a * LaurentPolynomial.T n = a • LaurentPolynomial.T n by
      rw [Algebra.smul_def]; rfl, D.map_smul, hT n, smul_zero]

private noncomputable def groupLikeToLaurentBialgHom {R H : Type*}
    [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] (g : GroupLike R H) :
    LaurentPolynomial R →ₐc[R] H :=
  (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := H)).comp
    ((MonoidAlgebra.mapDomainBialgHom R
      { toFun := fun m : Multiplicative ℤ ↦ g ^ Multiplicative.toAdd m
        map_one' := zpow_zero g, map_mul' := fun _ _ ↦ zpow_add g _ _ }).comp
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom)

private lemma groupLikeToLaurentBialgHom_T {R H : Type*}
    [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] (g : GroupLike R H) (n : ℤ) :
    groupLikeToLaurentBialgHom g (LaurentPolynomial.T n) = ((g ^ n : GroupLike R H) : H) := by
  rw [LaurentPolynomial.T]; simp [groupLikeToLaurentBialgHom, -LaurentPolynomial.single_eq_C_mul_T]

/-- **Nontriviality of real modulus for nontrivial rational characters on connected `ℚ`-groups:**
for any geometrically connected closed `ℚ`-subgroup `G = Spec(O(GL_{n,ℚ})/I)` and any
`χ ≠ 1` in `GroupLike ℚ H`, there exists `g : ↥(realPointsSubgroup I)` with
`|(groupLikeRealHom I χ g : ℝ)| ≠ 1`. -/
theorem exists_abs_groupLikeRealHom_ne_one_of_ne_one_of_connected {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hConn : TauCeti.geometricallyConnectedCommHopfAlgProperty ℚ
      (generalLinearQuotient ℚ n I).obj)
    (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj) (hχ : χ ≠ 1) :
    ∃ g : ↥(realPointsSubgroup I), |((groupLikeRealHom I χ g : ℝˣ) : ℝ)| ≠ 1 := by
  by_contra! hall
  let H := (generalLinearQuotient ℚ n I).obj
  have hkill : ∀ d : Derivation ℚ H (TauCeti.Bialgebra.CounitAlgebra ℚ H ℚ), d (χ : H) = 0 := by
    intro d
    let dR_q : Derivation ℚ H (TauCeti.Bialgebra.CounitAlgebra ℚ H ℝ) :=
      Derivation.mapValue (Algebra.ofId ℚ ℝ) d
    let dR := I.quotientLieHom (B := ℝ) dR_q
    have hdR : dR ∈ I.lieSubalgebra (B := ℝ) := by
      rw [show dR = (I.quotientLieEquiv (B := ℝ) dR_q : _) from
        (I.quotientLieEquiv_apply_coe (B := ℝ) dR_q).symm]
      exact (I.quotientLieEquiv (B := ℝ) dR_q).2
    let g₁ : ↥(realPointsSubgroup I) :=
      ⟨PaperLib.Matrix.expGL ((1 : ℝ) • TauCeti.GeneralLinear.tangentMatrix n dR),
        matrixExp_mem_realPointsSubgroup I dR hdR 1⟩
    have hexp := groupLikeRealHom_matrixExp I χ dR hdR 1
    have hsymm : (I.quotientLieEquiv (B := ℝ)).symm ⟨dR, hdR⟩ = dR_q := by
      have hval : I.quotientLieEquiv (B := ℝ) dR_q = ⟨dR, hdR⟩ :=
        Subtype.ext (I.quotientLieEquiv_apply_coe (B := ℝ) dR_q)
      rw [← hval, LieEquiv.symm_apply_apply]
    have hexp' : ((groupLikeRealHom I χ g₁ : ℝˣ) : ℝ) =
        Real.exp (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf ℚ H ℝ (dR_q (χ : H))) := by
      rw [hsymm, one_mul] at hexp; exact hexp
    have habs1 : |((groupLikeRealHom I χ g₁ : ℝˣ) : ℝ)| = 1 := hall g₁
    rw [hexp', abs_of_pos (Real.exp_pos _), Real.exp_eq_one_iff] at habs1
    have hrat : ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf ℚ H ℚ (d (χ : H)) : ℚ) : ℝ) = 0 := by
      have hmv : TauCeti.Bialgebra.CounitAlgebra.algEquivSelf ℚ H ℝ (dR_q (χ : H)) =
          ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf ℚ H ℚ (d (χ : H)) : ℚ) : ℝ) := by
        simpa [dR_q] using eq_ratCast (Algebra.ofId ℚ ℝ) (d (χ : H))
      rwa [hmv] at habs1
    exact (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf ℚ H ℚ).injective
      (by rw [map_zero]; exact Rat.cast_injective (α := ℝ) (by simpa using hrat))
  let φ : LaurentPolynomial ℚ →ₐc[ℚ] H := groupLikeToLaurentBialgHom χ
  let f : _root_.CommHopfAlgCat.of ℚ (LaurentPolynomial ℚ) ⟶ H := _root_.CommHopfAlgCat.ofHom φ
  let K : TauCeti.HopfIdeal ℚ H := TauCeti.CommHopfAlgCat.kernelHopfIdeal f
  have hK_ne_bot : K.toIdeal ≠ ⊥ := fun hbot ↦ by
    have hmem : (χ : H) - 1 ∈ K := by
      have hc : Coalgebra.counit (R := ℚ)
          ((LaurentPolynomial.T (1 : ℤ) - 1 : LaurentPolynomial ℚ)) = 0 := by
        rw [map_sub, Bialgebra.counit_one, ← TauCeti.MultiplicativeGroup.groupLikeT_val ℚ,
          (TauCeti.MultiplicativeGroup.groupLikeT ℚ).2.counit_eq_one, sub_self]
      simpa [f, φ, map_sub, map_one, groupLikeToLaurentBialgHom_T] using
        TauCeti.CommHopfAlgCat.mem_kernelHopfIdeal_of_mem_augmentation f hc
    have h0 : (χ : H) - 1 = 0 := by
      have hm := TauCeti.HopfIdeal.mem_toIdeal.mpr hmem; rwa [hbot, Ideal.mem_bot] at hm
    exact hχ (GroupLike.ext (sub_eq_zero.mp h0))
  have hK_lie_top : K.lieSubalgebra (B := ℚ) = ⊤ := by
    rw [TauCeti.CommHopfAlgCat.lieSubalgebra_kernelHopfIdeal]; ext d
    simp only [LieSubalgebra.mem_top, iff_true, LieIdeal.mem_toLieSubalgebra, LieHom.mem_ker,
      TauCeti.derivationCompLieHom_apply]
    apply derivation_laurent_eq_zero_of_apply_T_one
    apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf ℚ (LaurentPolynomial ℚ) ℚ).injective
    rw [TauCeti.algEquivSelf_derivationComp_apply, map_zero,
      show (f.hom : LaurentPolynomial ℚ →ₐ[ℚ] H) (LaurentPolynomial.T 1) = (χ : H) by
        simp [f, φ, groupLikeToLaurentBialgHom_T], hkill d, map_zero]
  have hfin_eq :
      Module.finrank ℚ (Derivation ℚ (H ⧸ K.toIdeal)
          (TauCeti.Bialgebra.CounitAlgebra ℚ (H ⧸ K.toIdeal) ℚ)) =
        Module.finrank ℚ (Derivation ℚ H (TauCeti.Bialgebra.CounitAlgebra ℚ H ℚ)) :=
    ((K.quotientLieEquiv (B := ℚ)).toLinearEquiv.trans
      ((LinearEquiv.ofEq _ ⊤ (by rw [hK_lie_top]; rfl)).trans Submodule.topEquiv)).finrank_eq
  have hdimH := TauCeti.HopfAlgebra.finrank_lie_eq_ringKrullDim_of_charZero ℚ H
  have hdimQ := TauCeti.HopfAlgebra.finrank_lie_eq_ringKrullDim_of_charZero ℚ (H ⧸ K.toIdeal)
  have _ : Nontrivial H := (Bialgebra.counitAlgHom ℚ H).toRingHom.domain_nontrivial
  have _ : IsReduced H := TauCeti.HopfAlgebra.isReduced_of_charZero ℚ H
  have _ : IrreducibleSpace (PrimeSpectrum H) :=
    TauCeti.geometricallyConnectedCommHopfAlgProperty.irreducibleSpace ℚ H hConn
  have _ : IsDomain H := isDomain_of_isReduced_of_irreducibleSpace
  have hstep : ringKrullDim (H ⧸ K.toIdeal) + 1 ≤ ringKrullDim (H ⧸ (⊥ : Ideal H)) :=
    TauCeti.ringKrullDim_quotient_add_one_le_of_lt (bot_lt_iff_ne_bot.mpr hK_ne_bot)
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot H), ← hdimQ, hfin_eq, ← hdimH] at hstep
  set d := Module.finrank ℚ (Derivation ℚ H (TauCeti.Bialgebra.CounitAlgebra ℚ H ℚ))
  have hnat : d + 1 ≤ d := by
    exact_mod_cast (show (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((d : ℕ) : ℕ∞) : WithBot ℕ∞) by
      simpa using hstep)
  omega

/-- Specialization of `exists_abs_groupLikeRealHom_ne_one_of_ne_one_of_connected` to connected
reductive `ℚ`-groups. -/
theorem exists_abs_groupLikeRealHom_ne_one_of_ne_one {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ (generalLinearQuotient ℚ n I))
    (χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj) (hχ : χ ≠ 1) :
    ∃ g : ↥(realPointsSubgroup I), |((groupLikeRealHom I χ g : ℝˣ) : ℝ)| ≠ 1 :=
  exists_abs_groupLikeRealHom_ne_one_of_ne_one_of_connected I hRed.geometricallyConnected χ hχ

/-- **Unconditional Forward Borel–Harish-Chandra (Connected `ℚ`-Groups):**
if `G = Spec(O(GL_{n,ℚ})/I)` is geometrically connected and an arithmetic subgroup `Γ ≤ G(ℝ)` is
a lattice for a Haar measure `μ`, then `G` admits no nontrivial `ℚ`-rational character. -/
theorem subsingleton_groupLike_of_isLattice_of_connected {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hConn : TauCeti.geometricallyConnectedCommHopfAlgProperty ℚ
      (generalLinearQuotient ℚ n I).obj)
    {Γ : Subgroup ↥(realPointsSubgroup I)} (hΓ : IsArithmeticSubgroupOf I Γ)
    (μ : Measure ↥(realPointsSubgroup I)) [μ.IsHaarMeasure]
    (hLat : Γ.IsLattice μ) :
    Subsingleton (GroupLike ℚ (generalLinearQuotient ℚ n I).obj) := by
  classical
  refine Subsingleton.intro fun χ₁ χ₂ ↦ ?_
  suffices hall : ∀ χ : GroupLike ℚ (generalLinearQuotient ℚ n I).obj, χ = 1 from
    (hall χ₁).trans (hall χ₂).symm
  intro χ; by_contra hχ
  have hLatZ : (integralSubgroup I).IsLattice μ :=
    ((isArithmeticSubgroupOf_iff.mp hΓ).isLattice_iff μ).mp hLat
  have _ : μ.IsMulRightInvariant := hLatZ.isMulRightInvariant
  let _ : DiscreteTopology (integralSubgroup I) := hLatZ.discreteTopology
  have _ : Countable (integralSubgroup I) := Subgroup.countable_of_discreteTopology _
  obtain ⟨F, hF_meas, _, hF_pair, hF_univ, hF_fd⟩ :=
    Subgroup.exists_borel_fundamentalDomain_of_discreteTopology (integralSubgroup I)
  have hF_lt_top : μ F < ⊤ := by rw [← (hF_fd μ).covolume_eq_volume μ]; exact hLatZ.covolume_lt_top
  obtain ⟨g₁, hg₁⟩ := exists_abs_groupLikeRealHom_ne_one_of_ne_one_of_connected I hConn χ hχ
  let φ : ↥(realPointsSubgroup I) → ℝ := fun g ↦ |((groupLikeRealHom I χ g : ℝˣ) : ℝ)|
  have hφ_cont : Continuous φ := (continuous_coe_groupLikeRealHom I χ).abs
  have hφ_pos : ∀ g, 0 < φ g := fun g ↦ abs_pos.mpr (groupLikeRealHom I χ g).ne_zero
  have hφ_mul : ∀ g h, φ (g * h) = φ g * φ h := fun g h ↦ by
    simp only [φ, map_mul, Units.val_mul, abs_mul]
  have hφ_inv : ∀ g, φ g⁻¹ = (φ g)⁻¹ := fun g ↦
    eq_inv_of_mul_eq_one_right (by rw [← hφ_mul, mul_inv_cancel]; simp [φ])
  have hφ_pow : ∀ g (k : ℕ), φ (g ^ k) = (φ g) ^ k := fun g k ↦ by
    induction k with | zero => simp [φ] | succ k ih => rw [pow_succ, hφ_mul, ih, pow_succ]
  have hφ_int : ∀ γ ∈ integralSubgroup I, φ γ = 1 :=
    fun _ hγ ↦ abs_groupLikeRealHom_eq_one_of_mem_integralSubgroup I χ hγ
  obtain ⟨g₀, hr⟩ : ∃ g₀ : ↥(realPointsSubgroup I), 1 < φ g₀ := by
    rcases lt_or_gt_of_ne hg₁ with hlt | hgt
    · exact ⟨g₁⁻¹, by rw [hφ_inv]; exact one_lt_inv_iff₀.mpr ⟨hφ_pos g₁, hlt⟩⟩
    · exact ⟨g₁, hgt⟩
  set r := φ g₀
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
    (isOpen_discrete ({(1 : integralSubgroup I)} : Set (integralSubgroup I)))
  have h1U : (1 : ↥(realPointsSubgroup I)) ∈ U := by
    change (1 : integralSubgroup I) ∈ Subtype.val ⁻¹' U; rw [hU_eq]; exact Set.mem_singleton _
  have hU_inter : ∀ γ ∈ integralSubgroup I, γ ∈ U → γ = 1 := fun γ hγ hγU ↦ by
    have hmem : (⟨γ, hγ⟩ : integralSubgroup I) ∈ Subtype.val ⁻¹' U := hγU
    rw [hU_eq, Set.mem_singleton_iff] at hmem; exact congrArg Subtype.val hmem
  have hpre : IsOpen ((fun p : ↥(realPointsSubgroup I) × ↥(realPointsSubgroup I) ↦
      p.1 * p.2⁻¹) ⁻¹' U) := hU_open.preimage (continuous_fst.mul continuous_snd.inv)
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, h1V₁, h1V₂, hV_sub⟩ :=
    isOpen_prod_iff.mp hpre 1 1 (by simpa using h1U)
  let V := V₁ ∩ V₂
  have hVV : ∀ x ∈ V, ∀ y ∈ V, x * y⁻¹ ∈ U :=
    fun x hx y hy ↦ hV_sub (show (x, y) ∈ V₁ ×ˢ V₂ from ⟨hx.1, hy.2⟩)
  let ε : ℝ := min ((r - 1) / (2 * (r + 1))) (1 / 2)
  have hε_pos : 0 < ε := lt_min (div_pos (by linarith) (by linarith)) (by norm_num)
  have h1m_pos : 0 < 1 - ε := by have := min_le_right ((r - 1) / (2 * (r + 1))) (1 / 2); linarith
  have hratio_lt : (1 + ε) / (1 - ε) < r := by
    rw [div_lt_iff₀ h1m_pos]
    have hmul : ε * (2 * (r + 1)) ≤ r - 1 :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (r + 1))).mp (min_le_left _ _); nlinarith
  let W : Set ↥(realPointsSubgroup I) := V ∩ φ ⁻¹' Set.Ioo (1 - ε) (1 + ε)
  have hW_open : IsOpen W := (hV₁_open.inter hV₂_open).inter (isOpen_Ioo.preimage hφ_cont)
  have h1W : (1 : ↥(realPointsSubgroup I)) ∈ W := ⟨⟨h1V₁, h1V₂⟩, by
    simp only [Set.mem_preimage, Set.mem_Ioo, φ, map_one, Units.val_one, abs_one]
    constructor <;> linarith⟩
  have hμW_pos : 0 < μ W := hW_open.measure_pos μ ⟨1, h1W⟩
  let A : ℕ → Set ↥(realPointsSubgroup I) := fun k ↦ (fun x ↦ x * (g₀ ^ k)⁻¹) ⁻¹' W
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (hW_open.preimage (continuous_mul_const (g₀ ^ k)⁻¹)).measurableSet
  have hμA : ∀ k, μ (A k) = μ W := fun k ↦ MeasureTheory.measure_preimage_mul_right μ (g₀ ^ k)⁻¹ W
  have hdisj : ∀ (k₁ k₂ : ℕ) (γ₁ γ₂ : integralSubgroup I),
      (γ₁ • A k₁ ∩ γ₂ • A k₂).Nonempty → k₁ = k₂ ∧ γ₁ = γ₂ := by
    intro k₁ k₂ γ₁ γ₂ ⟨x, ⟨a₁, ha₁, h₁⟩, ⟨a₂, ha₂, h₂⟩⟩
    set w₁ := a₁ * (g₀ ^ k₁)⁻¹; set w₂ := a₂ * (g₀ ^ k₂)⁻¹
    have hEqG : (γ₁ : ↥(realPointsSubgroup I)) * w₁ * g₀ ^ k₁ =
        (γ₂ : ↥(realPointsSubgroup I)) * w₂ * g₀ ^ k₂ := by
      have h1 : (γ₂ : ↥(realPointsSubgroup I)) * a₂ = (γ₁ : ↥(realPointsSubgroup I)) * a₁ :=
        h₂.trans h₁.symm
      rw [show a₁ = w₁ * g₀ ^ k₁ by simp [w₁], show a₂ = w₂ * g₀ ^ k₂ by simp [w₂]] at h1
      simpa [mul_assoc] using h1.symm
    have hφeq : φ w₁ * r ^ k₁ = φ w₂ * r ^ k₂ := by
      simpa [hφ_mul, hφ_pow, hφ_int _ γ₁.2, hφ_int _ γ₂.2, r] using congrArg φ hEqG
    have hstep_lt : ∀ {a b : ℕ} {u v : ↥(realPointsSubgroup I)},
        u ∈ W → v ∈ W → a < b → φ u * r ^ a = φ v * r ^ b → False :=
          fun {a b u v} hu hv hab hEq ↦ by
      have hr_le : r ≤ r ^ (b - a) :=
        (pow_one r).symm.le.trans (pow_le_pow_right₀ hr.le (Nat.sub_pos_of_lt hab))
      rw [show r ^ b = r ^ a * r ^ (b - a) by rw [← pow_add, Nat.add_sub_of_le hab.le],
        ← mul_assoc, mul_comm (φ v) (r ^ a), mul_assoc] at hEq
      have hrk_pos : 0 < r ^ a := pow_pos (by linarith) a
      have hcancel : φ u = φ v * r ^ (b - a) := by nlinarith [hEq]
      have : (1 - ε) * r < 1 + ε := by nlinarith [hu.2.2, hv.2.1]
      have : r < (1 + ε) / (1 - ε) := by rwa [lt_div_iff₀ h1m_pos, mul_comm]
      linarith
    have hk : k₁ = k₂ := by
      by_contra hkne; rcases lt_or_gt_of_ne hkne with hlt | hgt
      · exact hstep_lt ha₁ ha₂ hlt hφeq
      · exact hstep_lt ha₂ ha₁ hgt hφeq.symm
    subst hk; refine ⟨rfl, ?_⟩
    have hmul_eq : (γ₁ : ↥(realPointsSubgroup I)) * w₁ = (γ₂ : ↥(realPointsSubgroup I)) * w₂ :=
      mul_right_cancel hEqG
    have hquot : (γ₂ : ↥(realPointsSubgroup I))⁻¹ * (γ₁ : ↥(realPointsSubgroup I)) = w₂ * w₁⁻¹ := by
      calc (γ₂ : ↥(realPointsSubgroup I))⁻¹ * (γ₁ : ↥(realPointsSubgroup I))
          = (γ₂ : ↥(realPointsSubgroup I))⁻¹ * ((γ₁ : ↥(realPointsSubgroup I)) * w₁) * w₁⁻¹ := by
            group
        _ = (γ₂ : ↥(realPointsSubgroup I))⁻¹ * ((γ₂ : ↥(realPointsSubgroup I)) * w₂) * w₁⁻¹ := by
              rw [hmul_eq]
        _ = w₂ * w₁⁻¹ := by group
    exact Subtype.ext (inv_mul_eq_one.mp
      (hU_inter _ (mul_mem (inv_mem γ₂.2) γ₁.2) (hquot ▸ hVV w₂ ha₂.1 w₁ ha₁.1))).symm
  let S : ℕ → Set ↥(realPointsSubgroup I) := fun k ↦ F ∩ ⋃ γ : integralSubgroup I, γ • A k
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    hF_meas.inter (MeasurableSet.iUnion fun γ ↦ (hA_meas k).const_smul γ)
  have hS_pair : Pairwise fun k₁ k₂ ↦ Disjoint (S k₁) (S k₂) :=
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨γ₁, hγ₁⟩ := Set.mem_iUnion.mp hx₁.2; obtain ⟨γ₂, hγ₂⟩ := Set.mem_iUnion.mp hx₂.2
      exact hne (hdisj k₁ k₂ γ₁ γ₂ ⟨x, hγ₁, hγ₂⟩).1
  have hμS : ∀ k, μ (S k) = μ W := fun k ↦ by
    have hpair_γ : Pairwise fun γ₁ γ₂ : integralSubgroup I ↦
        Disjoint (F ∩ γ₁ • A k) (F ∩ γ₂ • A k) := fun γ₁ γ₂ hne ↦ Set.disjoint_left.mpr
      fun x hx₁ hx₂ ↦ hne (hdisj k k γ₁ γ₂ ⟨x, hx₁.2, hx₂.2⟩).2
    rw [show S k = ⋃ γ : integralSubgroup I, (F ∩ γ • A k) from Set.inter_iUnion _ _,
      measure_iUnion hpair_γ (fun γ ↦ hF_meas.inter ((hA_meas k).const_smul γ))]
    have hshift : ∀ γ : integralSubgroup I, μ (F ∩ γ • A k) = μ (γ⁻¹ • F ∩ A k) := fun γ ↦ by
      have hpre_eq : (fun x ↦ (γ : ↥(realPointsSubgroup I)) * x) ⁻¹' (F ∩ γ • A k) =
          γ⁻¹ • F ∩ A k := by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_smul_set]
        exact ⟨fun ⟨hxF, a, ha, hga⟩ ↦
            ⟨⟨_, hxF, by change (γ : ↥(realPointsSubgroup I))⁻¹ * (_ * x) = x; group⟩,
              (mul_left_cancel hga) ▸ ha⟩,
          fun ⟨⟨y, hyF, hyx⟩, hxA⟩ ↦ ⟨(show (γ : ↥(realPointsSubgroup I)) * x = y by
            have h1 : (γ : ↥(realPointsSubgroup I))⁻¹ * y = x := hyx; rw [← h1]; group) ▸ hyF,
            x, hxA, rfl⟩⟩
      rw [← hpre_eq, MeasureTheory.measure_preimage_mul μ (γ : ↥(realPointsSubgroup I))]
    simp_rw [hshift]
    have hinv_tsum : (∑' γ : integralSubgroup I, μ (γ⁻¹ • F ∩ A k)) =
        ∑' γ : integralSubgroup I, μ (γ • F ∩ A k) :=
      Equiv.tsum_eq (Equiv.inv (integralSubgroup I)) (fun γ ↦ μ (γ • F ∩ A k))
    rw [hinv_tsum]
    have hpair_F : Pairwise fun γ₁ γ₂ : integralSubgroup I ↦
        Disjoint (γ₁ • F ∩ A k) (γ₂ • F ∩ A k) :=
      fun γ₁ γ₂ hne ↦ (hF_pair hne).mono Set.inter_subset_left Set.inter_subset_left
    rw [← measure_iUnion hpair_F (fun γ ↦ (hF_meas.const_smul γ).inter (hA_meas k)),
      ← Set.iUnion_inter, hF_univ, Set.univ_inter, hμA k]
  have hle : (∑' _ : ℕ, μ W) ≤ μ F := calc
    (∑' _ : ℕ, μ W) = ∑' k : ℕ, μ (S k) := by simp_rw [hμS]
    _ = μ (⋃ k : ℕ, S k) := (measure_iUnion hS_pair hS_meas).symm
    _ ≤ μ F := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hμW_pos.ne'] at hle; exact hF_lt_top.not_ge hle

/-- **Unconditional Forward Borel–Harish-Chandra (Connected Reductive `ℚ`-Groups):**
if `G = Spec(O(GL_{n,ℚ})/I)` is connected reductive and an arithmetic subgroup `Γ ≤ G(ℝ)` is a
lattice for a Haar measure `μ`, then `G` admits no nontrivial `ℚ`-rational character. -/
theorem subsingleton_groupLike_of_isLattice {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ (generalLinearQuotient ℚ n I))
    {Γ : Subgroup ↥(realPointsSubgroup I)} (hΓ : IsArithmeticSubgroupOf I Γ)
    (μ : Measure ↥(realPointsSubgroup I)) [μ.IsHaarMeasure]
    (hLat : Γ.IsLattice μ) :
    Subsingleton (GroupLike ℚ (generalLinearQuotient ℚ n I).obj) :=
  subsingleton_groupLike_of_isLattice_of_connected I hRed.geometricallyConnected hΓ μ hLat

end ForwardBorelHarishChandra

/-! ### 4. Unconditional forward Godement criterion and witnesses -/
section ForwardGodement
/-- **Unconditional Forward Godement Criterion:**
for *any* closed linear algebraic `ℚ`-subgroup `G = Spec(O(GL_{n,ℚ})/I)` (with no reductivity
or connectedness assumption), if an arithmetic subgroup `Γ ≤ G(ℝ)` is a uniform lattice, then
every `ℚ`-bialgebra homomorphism `φ : O(GL_{n,ℚ})/I →ₐc[ℚ] ℚ[T; T⁻¹]` factors through the counit
(`ℚ`-anisotropy). -/
theorem forall_laurentBialgHom_eq_counit_of_isUniformLattice {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    {Γ : Subgroup ↥(realPointsSubgroup I)} (hΓ : IsArithmeticSubgroupOf I Γ)
    (hUnif : Γ.IsUniformLattice) :
    ∀ φ : (generalLinearQuotient ℚ n I).obj →ₐc[ℚ] LaurentPolynomial ℚ, ∀ h,
      φ h = algebraMap ℚ (LaurentPolynomial ℚ) (Coalgebra.counit (R := ℚ) h) := by
  have hUnifZ : (integralSubgroup I).IsUniformLattice :=
    (isArithmeticSubgroupOf_iff.mp hΓ).isUniformLattice_iff.mp hUnif
  have _ : (integralSubgroup I).IsCocompact := hUnifZ.toIsCocompact
  obtain ⟨K, hK_compact, hK_univ⟩ :=
    Subgroup.IsCocompact.exists_isCompact_mul_eq_univ (integralSubgroup I)
  by_contra hnot; push Not at hnot; obtain ⟨φ, h₀, hh₀⟩ := hnot
  let H_Q := TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n
  let M_Z := MonoidAlgebra ℚ (Multiplicative ℤ)
  let eL : LaurentPolynomial ℚ ≃ₐc[ℚ] M_Z := AddMonoidAlgebra.toMultiplicativeBialgEquiv ℚ ℚ ℤ
  let ψ : H_Q →ₐc[ℚ] M_Z := eL.toBialgHom.comp (φ.comp (CommHopfAlgCat.mkQuotient H_Q I).hom)
  have hψ_nt : ∃ i₀ j₀ : Fin n,
      ψ (TauCeti.GeneralLinear.genericMatrix ℚ n i₀ j₀) ≠
        algebraMap ℚ M_Z (Coalgebra.counit (R := ℚ)
          (TauCeti.GeneralLinear.genericMatrix ℚ n i₀ j₀)) := by
    by_contra! hall
    have hψ_eq : ψ = (Bialgebra.unitBialgHom ℚ M_Z).comp (Bialgebra.counitBialgHom ℚ H_Q) := by
      apply TauCeti.GeneralLinear.coordinateHopfAlgebra_bialgHom_ext; intro i j
      rw [← TauCeti.GeneralLinear.genericMatrix_apply]; exact hall i j
    obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mkₐ_surjective ℚ I.toIdeal h₀
    have hmk : (CommHopfAlgCat.mkQuotient H_Q I).hom x₀ = h₀ := hx₀
    have hcounit : Coalgebra.counit (R := ℚ) x₀ = Coalgebra.counit (R := ℚ) h₀ := by
      rw [← hmk]; exact (CoalgHomClass.counit_comp_apply _ x₀).symm
    have h2 : eL (φ h₀) =
        eL (algebraMap ℚ (LaurentPolynomial ℚ) (Coalgebra.counit (R := ℚ) h₀)) := calc
      eL (φ h₀) = ψ x₀ := by
            change _ = eL (φ ((CommHopfAlgCat.mkQuotient H_Q I).hom x₀)); rw [hmk]
      _ = algebraMap ℚ M_Z (Coalgebra.counit (R := ℚ) x₀) := DFunLike.congr_fun hψ_eq x₀
      _ = algebraMap ℚ M_Z (Coalgebra.counit (R := ℚ) h₀) := by rw [hcounit]
      _ = eL (algebraMap ℚ (LaurentPolynomial ℚ) (Coalgebra.counit (R := ℚ) h₀)) :=
            (AlgHomClass.commutes eL _).symm
    exact hh₀ (eL.injective h2)
  obtain ⟨i₀, j₀, hij₀⟩ := hψ_nt
  let _ : TauCeti.Comodule ℚ H_Q (Fin n → ℚ) := TauCeti.GeneralLinear.standardComodule ℚ n
  have hint := TauCeti.DiagonalizableGroup.isInternal_weightSpace (Fin n → ℚ) ψ.toCoalgHom
  have hex_wt : ∃ m : Multiplicative ℤ, m ≠ 1 ∧ ∃ v : Fin n → ℚ, v ≠ 0 ∧
      v ∈ TauCeti.DiagonalizableGroup.weightSpace (Fin n → ℚ) ψ.toCoalgHom m := by
    by_contra! hall
    have hle1 : ∀ v : Fin n → ℚ,
        v ∈ TauCeti.DiagonalizableGroup.weightSpace (Fin n → ℚ) ψ.toCoalgHom 1 := fun v ↦ by
      have hsup1 : (⨆ m : Multiplicative ℤ,
          TauCeti.DiagonalizableGroup.weightSpace (Fin n → ℚ) ψ.toCoalgHom m) ≤
          TauCeti.DiagonalizableGroup.weightSpace (Fin n → ℚ) ψ.toCoalgHom 1 :=
        iSup_le fun m ↦ if hm : m = 1 then hm ▸ le_rfl else fun u hu ↦ by
          rw [by_contra fun hnz ↦ hall m hm u hnz hu]; exact Submodule.zero_mem _
      have htop : (⨆ m : Multiplicative ℤ,
          TauCeti.DiagonalizableGroup.weightSpace (Fin n → ℚ) ψ.toCoalgHom m) = ⊤ := by
        let _ : DecidableEq (Multiplicative ℤ) := Classical.decEq _
        exact hint.submodule_iSup_eq_top
      exact hsup1 (htop.symm ▸ Submodule.mem_top)
    have hj₀ := hle1 (Pi.single j₀ (1 : ℚ))
    rw [TauCeti.DiagonalizableGroup.mem_weightSpace, TauCeti.GeneralLinear.standardComodule_coact,
      TauCeti.GeneralLinear.standardCoact_apply_basisFun, map_sum] at hj₀
    let proj : ((Fin n → ℚ) ⊗[ℚ] M_Z) →ₗ[ℚ] M_Z :=
      (TensorProduct.lid ℚ M_Z).toLinearMap.comp (LinearMap.rTensor M_Z (LinearMap.proj i₀))
    have hproj := congrArg proj hj₀
    simp only [proj, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.rTensor_tmul, LinearMap.proj_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
      Pi.single_apply] at hproj
    have hsum_eq : (∑ x : Fin n, (if i₀ = x then (1 : ℚ) else 0) •
        ψ.toLinearMap (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℚ n
          (TauCeti.GeneralLinear.coordinateRingMap ℚ n (MvPolynomial.X (x, j₀))))) =
        ψ (TauCeti.GeneralLinear.genericMatrix ℚ n i₀ j₀) := by
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, one_smul, TauCeti.GeneralLinear.genericMatrix_apply]; rfl
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hsum_eq] at hproj
    have hcounit_eq : Coalgebra.counit (R := ℚ) (TauCeti.GeneralLinear.genericMatrix ℚ n i₀ j₀) =
        if i₀ = j₀ then 1 else 0 := by
      simpa only [Matrix.map_apply, Bialgebra.counitAlgHom_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℚ ↦ M i₀ j₀)
          (TauCeti.GeneralLinear.map_counit_genericMatrix ℚ n)
    apply hij₀; rw [hcounit_eq, hproj]; by_cases hij : i₀ = j₀
    · subst hij; simp only [↓reduceIte, one_smul, map_one]; exact MonoidAlgebra.one_def.symm
    · simp [hij]
  obtain ⟨m_mul, hm_ne1, v, hv_ne0, hv_wt⟩ := hex_wt
  let m : ℤ := Multiplicative.toAdd m_mul
  have hm_ne0 : m ≠ 0 := fun h0 ↦ hm_ne1 (by simpa [m] using congrArg Multiplicative.ofAdd h0)
  let D : ℕ := ∏ i : Fin n, (v i).den
  have hD_ne0 : (D : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ ↦ (v i).den_pos).ne'
  let w : Fin n → ℤ := fun i ↦ (v i).num * ((D / (v i).den : ℕ) : ℤ)
  let wQ : Fin n → ℚ := fun i ↦ (w i : ℚ); let wR : Fin n → ℝ := fun i ↦ (w i : ℝ)
  have hwQ_eq : wQ = (D : ℚ) • v := by
    ext i; simp only [wQ, w, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hdvd : (v i).den ∣ D := Finset.dvd_prod_of_mem (fun j ↦ (v j).den) (Finset.mem_univ i)
    have hcast : ((v i).den : ℚ) * ((D / (v i).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast (mul_comm (v i).den (D / (v i).den)).trans (Nat.div_mul_cancel hdvd)
    rw [(Rat.mul_den_eq_num (v i)).symm, mul_assoc, hcast, mul_comm]
  have hw_ne0 : w ≠ 0 := fun h0 ↦ by
    have : wQ = 0 := by ext i; simp [wQ, h0]
    rw [hwQ_eq, smul_eq_zero] at this; exact hv_ne0 (this.resolve_left hD_ne0)
  have hwQ_wt : wQ ∈ TauCeti.DiagonalizableGroup.weightSpace (Fin n → ℚ) ψ.toCoalgHom m_mul :=
    hwQ_eq ▸ Submodule.smul_mem _ (D : ℚ) hv_wt
  have hw_coord : ∀ i : Fin n,
      ∑ j : Fin n, wQ j • ψ (TauCeti.GeneralLinear.genericMatrix ℚ n i j) =
        wQ i • MonoidAlgebra.single m_mul (1 : ℚ) := by
    rw [TauCeti.DiagonalizableGroup.mem_weightSpace,
      TauCeti.GeneralLinear.standardComodule_coact] at hwQ_wt
    have hw_exp : wQ = ∑ j : Fin n, wQ j • Pi.single j (1 : ℚ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hcoact : TauCeti.GeneralLinear.standardCoact ℚ n wQ = ∑ j : Fin n, ∑ k : Fin n,
        (Pi.single k (1 : ℚ) : Fin n → ℚ) ⊗ₜ[ℚ]
          (wQ j • TauCeti.GeneralLinear.genericMatrix ℚ n k j) := by
      conv_lhs => rw [hw_exp]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, TauCeti.GeneralLinear.standardCoact_apply_basisFun, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← TauCeti.GeneralLinear.genericMatrix_apply, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul]
    intro i
    let proj : ((Fin n → ℚ) ⊗[ℚ] M_Z) →ₗ[ℚ] M_Z :=
      (TensorProduct.lid ℚ M_Z).toLinearMap.comp (LinearMap.rTensor M_Z (LinearMap.proj i))
    have hproj := congrArg proj hwQ_wt; rw [hcoact, map_sum, map_sum] at hproj
    simp only [proj, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.rTensor_tmul, LinearMap.proj_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
      Pi.single_apply] at hproj
    have hlhs : (∑ j : Fin n, ∑ k : Fin n, (if i = k then (1 : ℚ) else 0) •
          ψ.toLinearMap (wQ j • TauCeti.GeneralLinear.genericMatrix ℚ n k j)) =
        ∑ j : Fin n, wQ j • ψ (TauCeti.GeneralLinear.genericMatrix ℚ n i j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_smul, map_smul]; rfl
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ i)).elim
    rwa [hlhs] at hproj
  let lam : ℝˣ → ↥(realPointsSubgroup I) := fun t ↦
    realPointsMulEquiv I (toConv ((TauCeti.laurentEval (R := ℚ) t).comp φ.toAlgHom))
  have hlam_mulVec : ∀ t : ℝˣ,
      ((lam t).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ wR = ((t ^ m : ℝˣ) : ℝ) • wR := fun t ↦ by
    let evM : M_Z →ₐ[ℚ] ℝ := (TauCeti.laurentEval (R := ℚ) t).comp eL.symm.toBialgHom.toAlgHom
    have hevM_ψ : ∀ x : H_Q, evM (ψ x) =
        ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm (lam t).1).ofConv x := by
      intro x
      rw [← realPointsMulEquiv_symm_apply_mk I (lam t) x,
        (realPointsMulEquiv I).symm_apply_apply _]
      change TauCeti.laurentEval (R := ℚ) t
        (eL.symm (eL (φ ((CommHopfAlgCat.mkQuotient H_Q I).hom x)))) =
        TauCeti.laurentEval (R := ℚ) t (φ (Ideal.Quotient.mkₐ ℚ I.toIdeal x))
      rw [BialgEquiv.symm_apply_apply]; rfl
    have hevM_single : evM (MonoidAlgebra.single m_mul (1 : ℚ)) = ((t ^ m : ℝˣ) : ℝ) := by
      have hT : eL.symm (MonoidAlgebra.single m_mul (1 : ℚ)) = LaurentPolynomial.T m := by
        have h1 : eL (LaurentPolynomial.T m) = MonoidAlgebra.single m_mul (1 : ℚ) := by
          rw [LaurentPolynomial.T, AddMonoidAlgebra.toMultiplicativeBialgEquiv_single]; simp [m]
        rw [← h1, BialgEquiv.symm_apply_apply]
      change TauCeti.laurentEval (R := ℚ) t (eL.symm (MonoidAlgebra.single m_mul (1 : ℚ))) = _
      rw [hT, TauCeti.laurentEval_T]
    ext i; have hi := congrArg evM (hw_coord i); rw [map_sum, map_smul, hevM_single] at hi
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hlhs : (∑ j : Fin n, evM (wQ j • ψ (TauCeti.GeneralLinear.genericMatrix ℚ n i j))) =
        ∑ j : Fin n, ((lam t).1 : Matrix (Fin n) (Fin n) ℝ) i j * wR j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, hevM_ψ, TauCeti.GeneralLinear.genericMatrix_apply,
          TauCeti.GeneralLinear.pointsMulEquiv_symm_apply,
          TauCeti.GeneralLinear.generalLinearToPoint_apply]
        simp only [Algebra.smul_def, eq_ratCast, wQ, wR, Rat.cast_intCast]; ring
    rw [hlhs] at hi; rw [hi, Algebra.smul_def, eq_ratCast]
    simp only [wQ, wR, Rat.cast_intCast]; ring
  let f : ↥(realPointsSubgroup I) → ℝ := fun c ↦
    ∑ i : Fin n, ∑ j : Fin n, |(↑c.1⁻¹ : Matrix (Fin n) (Fin n) ℝ) i j| * |wR j|
  have hinv_cont : Continuous (fun c : ↥(realPointsSubgroup I) ↦
      (↑c.1⁻¹ : Matrix (Fin n) (Fin n) ℝ)) :=
    Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)
  have hf_cont : Continuous f := by
    have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → ↥(realPointsSubgroup I) → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous (fun c ↦ ∑ i ∈ s, g i c) := fun s g hg ↦ by
      classical
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        rw [show (fun c ↦ ∑ i ∈ insert a s, g i c) = fun c ↦ g a c + ∑ i ∈ s, g i c from
          funext fun c ↦ Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    exact hsum _ _ fun i _ ↦ hsum _ _ fun j _ ↦
      ((hinv_cont.matrix_elem i j).abs).mul continuous_const
  obtain ⟨B, hB⟩ := (hK_compact.image hf_cont).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max B 0 + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := le_max_right B 0; linarith
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by have := le_max_right B 0; linarith
  have hN_ne0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  obtain ⟨t, ht_bound⟩ : ∃ t : ℝˣ, |((t ^ m : ℝˣ) : ℝ)| ≤ (N : ℝ)⁻¹ := by
    rcases lt_or_gt_of_ne hm_ne0 with hm_neg | hm_pos
    · refine ⟨Units.mk0 (N : ℝ) hN_ne0, ?_⟩
      rw [show m = -((-m).toNat : ℤ) by omega, _root_.zpow_neg, zpow_natCast,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      simp only [Units.val_mk0, abs_inv, abs_pow, abs_of_pos hN_pos, ← inv_pow]
      exact (pow_le_pow_of_le_one (inv_nonneg.mpr hN_pos.le)
        (inv_le_one_of_one_le₀ hN_gt1.le) (by omega)).trans (pow_one _).le
    · refine ⟨Units.mk0 (N : ℝ)⁻¹ (inv_ne_zero hN_ne0), ?_⟩
      rw [show m = (m.toNat : ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val]
      simp only [Units.val_mk0, abs_pow, abs_inv, abs_of_pos hN_pos]
      exact (pow_le_pow_of_le_one (inv_nonneg.mpr hN_pos.le)
        (inv_le_one_of_one_le₀ hN_gt1.le) (by omega)).trans (pow_one _).le
  obtain ⟨c, hcK, γ, hγ, hcγ⟩ := Set.mem_mul.mp
    (show lam t ∈ K * (integralSubgroup I : Set ↥(realPointsSubgroup I)) from
      hK_univ.symm ▸ Set.mem_univ (lam t))
  obtain ⟨γ₀, hγ₀⟩ := mem_integralSubgroup_iff.mp hγ
  have hγ_eq : (γ.1 : Matrix (Fin n) (Fin n) ℝ) = (↑c.1⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (lam t).1 :=
    congrArg (fun x : ↥(realPointsSubgroup I) ↦ (x.1 : Matrix (Fin n) (Fin n) ℝ))
      (eq_inv_mul_of_mul_eq hcγ)
  let u : Fin n → ℤ := (γ₀ : Matrix (Fin n) (Fin n) ℤ) *ᵥ w
  have hu_ne0 : u ≠ 0 := fun h0 ↦ hw_ne0 <| by
    have h1 : (↑γ₀⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ u = w := by simp [u, Matrix.mulVec_mulVec]
    rw [h0, Matrix.mulVec_zero] at h1; exact h1.symm
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin n, u i₁ ≠ 0 := by by_contra! hall; exact hu_ne0 (funext hall)
  have hu_real : ∀ i : Fin n, ((γ.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ wR) i = (u i : ℝ) := fun i ↦ by
    have hγm : (γ.1 : Matrix (Fin n) (Fin n) ℝ) =
        (γ₀ : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ) := by
      ext a b; simpa [Matrix.GeneralLinearGroup.map_apply] using congrArg
        (fun x : Matrix.GeneralLinearGroup (Fin n) ℝ ↦ (x : Matrix (Fin n) (Fin n) ℝ) a b) hγ₀.symm
    rw [hγm]; simp [u, wR, Matrix.mulVec, dotProduct]
  have hone_le : (1 : ℝ) ≤ ∑ i : Fin n, |((γ.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ wR) i| :=
    (show (1 : ℝ) ≤ |((γ.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ wR) i₁| by
      rw [hu_real i₁]; exact_mod_cast Int.one_le_abs hi₁).trans
      (Finset.single_le_sum (f := fun i : Fin n ↦ |((γ.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ wR) i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₁))
  have hupper : ∑ i : Fin n, |((γ.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ wR) i| ≤
      |((t ^ m : ℝˣ) : ℝ)| * f c := calc
    ∑ i : Fin n, |((γ.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ wR) i|
        = ∑ i : Fin n, |((t ^ m : ℝˣ) : ℝ) * ((↑c.1⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ wR) i| :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hγ_eq, ← Matrix.mulVec_mulVec, hlam_mulVec t, Matrix.mulVec_smul, Pi.smul_apply,
              smul_eq_mul]
    _ = |((t ^ m : ℝˣ) : ℝ)| * ∑ i : Fin n, |((↑c.1⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ wR) i| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ |((t ^ m : ℝˣ) : ℝ)| * f c := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
          simpa [Matrix.mulVec, dotProduct, abs_mul] using Finset.abs_sum_le_sum_abs
            (fun j : Fin n ↦ (↑c.1⁻¹ : Matrix (Fin n) (Fin n) ℝ) i j * wR j) Finset.univ)
          (abs_nonneg _)
  have hf_nonneg : 0 ≤ f c :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hlt1 : |((t ^ m : ℝˣ) : ℝ)| * f c < 1 :=
    (mul_le_mul ht_bound ((hB ⟨c, hcK, rfl⟩).trans (le_max_left B 0)) hf_nonneg
      (inv_nonneg.mpr hN_pos.le)).trans_lt <| by
      have h1 := mul_lt_mul_of_pos_left (by linarith : max B 0 < (N : ℝ)) (inv_pos.mpr hN_pos)
      rwa [inv_mul_cancel₀ hN_ne0] at h1
  linarith

/-- Subsingleton form of the unconditional forward Godement criterion: if an arithmetic subgroup
`Γ ≤ G(ℝ)` is a uniform lattice, then `O(GL_{n,ℚ})/I →ₐc[ℚ] ℚ[T; T⁻¹]` is a subsingleton. -/
theorem subsingleton_laurentBialgHom_of_isUniformLattice {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    {Γ : Subgroup ↥(realPointsSubgroup I)} (hΓ : IsArithmeticSubgroupOf I Γ)
    (hUnif : Γ.IsUniformLattice) :
    Subsingleton ((generalLinearQuotient ℚ n I).obj →ₐc[ℚ] LaurentPolynomial ℚ) :=
  (subsingleton_iff_forall_eq
    ((Bialgebra.unitBialgHom ℚ (LaurentPolynomial ℚ)).comp (Bialgebra.counitBialgHom ℚ _))).mpr
    fun φ ↦ BialgHom.ext (forall_laurentBialgHom_eq_counit_of_isUniformLattice I hΓ hUnif φ)

/-- Every connected reductive `ℚ`-group whose arithmetic subgroup is a uniform lattice has trivial
`ℚ`-character group (unconditionally under standard Lean axioms). -/
theorem subsingleton_groupLike_of_isUniformLattice {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ (generalLinearQuotient ℚ n I))
    {Γ : Subgroup ↥(realPointsSubgroup I)} (hΓ : IsArithmeticSubgroupOf I Γ)
    (hUnif : Γ.IsUniformLattice) :
    Subsingleton (GroupLike ℚ (generalLinearQuotient ℚ n I).obj) := by
  let μ : Measure ↥(realPointsSubgroup I) := Measure.haar
  exact subsingleton_groupLike_of_isLattice I hRed hΓ μ (Subgroup.IsUniformLattice.isLattice Γ μ)

/-! #### Concise unconditional non-degenerate witnesses (`SO_n`, `SL₂`, `GL₁`) -/

/-- **Witness 1 (`SO_n`):** for every `n : ℕ`, every `ℚ`-cocharacter
`O(SO_{n, ℚ}) →ₐc[ℚ] ℚ[T; T⁻¹]` is trivial, derived unconditionally from compactness of `SO_n(ℝ)`
and `forall_laurentBialgHom_eq_counit_of_isUniformLattice`. -/
theorem forall_laurentBialgHom_eq_counit_specialOrthogonal (n : ℕ) :
    ∀ φ : (generalLinearQuotient ℚ n (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n)).obj →ₐc[ℚ]
        LaurentPolynomial ℚ, ∀ h,
      φ h = algebraMap ℚ (LaurentPolynomial ℚ) (Coalgebra.counit (R := ℚ) h) := by
  have hmem_iff : ∀ g : Matrix.GeneralLinearGroup (Fin n) ℝ,
      g ∈ realPointsSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n) ↔
        (g : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := fun g ↦ by
    have h := TauCeti.SpecialOrthogonal.mem_definingPointsSubgroup_iff (R := ℚ) (A := ℝ) (n := n)
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm g)
    rwa [MulEquiv.apply_symm_apply, TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
      ← mem_realPointsSubgroup_iff] at h
  have _ : CompactSpace
      ↥(realPointsSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n)) := by
    let f : Matrix.specialOrthogonalGroup (Fin n) ℝ →
        ↥(realPointsSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n)) := fun s ↦
      ⟨⟨s.1, (s.1)ᵀ, (Matrix.mem_unitaryGroup_iff (A := s.1)).mp
          (Matrix.mem_specialOrthogonalGroup_iff.mp s.2).1,
        (Matrix.mem_unitaryGroup_iff' (A := s.1)).mp
          (Matrix.mem_specialOrthogonalGroup_iff.mp s.2).1⟩, (hmem_iff _).mpr s.2⟩
    have hf_cont : Continuous f := Continuous.subtype_mk (Units.continuous_iff.mpr
      ⟨continuous_subtype_val, continuous_subtype_val.matrix_transpose⟩) _
    have hf_surj : Function.Surjective f := fun g ↦
      ⟨⟨(g.1 : Matrix (Fin n) (Fin n) ℝ), (hmem_iff g.1).mp g.2⟩, by ext i j; rfl⟩
    exact Function.Surjective.compactSpace hf_cont hf_surj
  have hU : (integralSubgroup (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n)).IsUniformLattice :=
    (Subgroup.isUniformLattice_iff_isCocompact _).mpr ⟨inferInstance, inferInstance⟩
  exact forall_laurentBialgHom_eq_counit_of_isUniformLattice
    (TauCeti.SpecialOrthogonal.definingHopfIdeal ℚ n) (isArithmeticSubgroupOf_integralSubgroup _) hU

private def diagSL2 (A : Type*) [CommRing A] : Aˣ →* Matrix.SpecialLinearGroup (Fin 2) A where
  toFun u := ⟨!![(u : A), 0; 0, (↑u⁻¹ : A)], by simp [Matrix.det_fin_two_of]⟩
  map_one' := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    apply Subtype.ext
    change (!![((u * v : Aˣ) : A), 0; 0, (↑(u * v)⁻¹ : A)] : Matrix (Fin 2) (Fin 2) A) =
      !![(u : A), 0; 0, (↑u⁻¹ : A)] * !![(v : A), 0; 0, (↑v⁻¹ : A)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma diagSL2_apply (A : Type*) [CommRing A] (u : Aˣ) :
    (diagSL2 A u : Matrix (Fin 2) (Fin 2) A) = !![(u : A), 0; 0, (↑u⁻¹ : A)] := rfl

private lemma diagSL2_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (u : Aˣ) :
    diagSL2 B (Units.map φ.toMonoidHom u) = Matrix.SpecialLinearGroup.map φ (diagSL2 A u) := by
  apply Subtype.ext; ext i j
  change (diagSL2 B (Units.map φ.toMonoidHom u) : Matrix (Fin 2) (Fin 2) B) i j =
    φ ((diagSL2 A u : Matrix (Fin 2) (Fin 2) A) i j)
  rw [diagSL2_apply, diagSL2_apply]; fin_cases i <;> fin_cases j <;> simp

/-- **Witness 2 (`SL₂`):** no arithmetic subgroup of `SL₂(ℝ)` is a uniform lattice, derived
directly from `forall_laurentBialgHom_eq_counit_of_isUniformLattice` and the diagonal cocharacter
`t ↦ diag(t, t⁻¹)`. -/
theorem not_isUniformLattice_of_isArithmeticSubgroupOf_specialLinear_two
    {Γ : Subgroup ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ 2))}
    (hΓ : IsArithmeticSubgroupOf (TauCeti.SpecialLinear.definingHopfIdeal ℚ 2) Γ) :
    ¬ Γ.IsUniformLattice := fun hUnif ↦ by
  let Gm : CommHopfAlgCat.{0} ℚ := CommHopfAlgCat.of ℚ (LaurentPolynomial ℚ)
  let K : CommHopfAlgCat.{0} ℚ := TauCeti.SpecialLinear.coordinateHopfAlgebra ℚ 2
  let β : ∀ A : CommAlgCat.{0} ℚ, WithConv (Gm →ₐ[ℚ] A) →* WithConv (K →ₐ[ℚ] A) := fun A ↦
    ((TauCeti.SpecialLinear.pointsMulEquiv (R := ℚ) (A := A) 2).symm.toMonoidHom.comp
      (diagSL2 A)).comp
      (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := A)).toMonoidHom
  let α : TauCeti.HopfAlgebra.pointsFunctor (R := ℚ) (H := Gm) ⟶
      TauCeti.HopfAlgebra.pointsFunctor (R := ℚ) (H := K) :=
    { app := fun A ↦ GrpCat.ofHom (β A)
      naturality := fun {A B} f ↦ by
        apply GrpCat.hom_ext; ext (p : WithConv (Gm →ₐ[ℚ] A)) : 1
        change β B (AlgHom.mapValue (H := Gm) f.hom p) = AlgHom.mapValue (H := K) f.hom (β A p)
        dsimp only [β, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        rw [TauCeti.MultiplicativeGroup.pointsMulEquiv_mapValue,
          TauCeti.SpecialLinear.mapValue_pointsMulEquiv_symm_apply]
        exact congrArg _ (diagSL2_map f.hom.toRingHom _) }
  let ψ : K ⟶ Gm := TauCeti.CommHopfAlgCat.homOfPointsMap α
  have htriv := forall_laurentBialgHom_eq_counit_of_isUniformLattice _ hΓ hUnif ψ.hom
  let u₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let p₂ : WithConv (Gm →ₐ[ℚ] ℚ) :=
    (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℚ)).symm u₂
  have hp_one : β (CommAlgCat.of ℚ ℚ) p₂ = (1 : WithConv (K →ₐ[ℚ] ℚ)) := by
    change (α.app (CommAlgCat.of ℚ ℚ)).hom p₂ = (1 : WithConv (K →ₐ[ℚ] ℚ))
    rw [← TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap α]
    apply WithConv.ext; ext k
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply, htriv k, AlgHom.commutes,
      AlgHom.convOne_apply]
  have hmat := congrArg (fun q ↦
    ((TauCeti.SpecialLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 2 q :
      Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0) hp_one
  have hlhs : ((TauCeti.SpecialLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 2
      (β (CommAlgCat.of ℚ ℚ) p₂) : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 2 := by
    dsimp only [β, p₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, diagSL2_apply]; simp [u₂]
  have hrhs : ((TauCeti.SpecialLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 2 1 :
      Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1 := by simp
  linarith [hmat, hlhs, hrhs]

/-- **Witness 3 (`GL₁`):** no arithmetic subgroup of `GL₁(ℝ)` is a Haar lattice for any Haar
measure `μ`, derived directly from `subsingleton_groupLike_of_isLattice_of_connected` and the
determinant character in `GroupLike ℚ O(GL_{1, ℚ})`. -/
theorem not_isLattice_of_isArithmeticSubgroupOf_generalLinear_one
    {Γ : Subgroup ↥(realPointsSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1)))}
    (hΓ : IsArithmeticSubgroupOf
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1)) Γ)
    (μ : Measure ↥(realPointsSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1))))
    [μ.IsHaarMeasure] :
    ¬ Γ.IsLattice μ := fun hLat ↦ by
  have hConn : TauCeti.geometricallyConnectedCommHopfAlgProperty ℚ
      (generalLinearQuotient ℚ 1
        (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1))).obj :=
    (TauCeti.geometricallyConnectedCommHopfAlgProperty ℚ).prop_of_iso
      (CommHopfAlgCat.quotientBotIso (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1)).symm
      (TauCeti.GeneralLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra ℚ 1)
  have hsub := subsingleton_groupLike_of_isLattice_of_connected _ hConn hΓ μ hLat
  let d : GroupLike ℚ (generalLinearQuotient ℚ 1 ⊥).obj :=
    (CommHopfAlgCat.mkQuotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1) ⊥).hom.mapGroupLike
      (TauCeti.GeneralLinear.determinantGroupLike ℚ 1)
  let g₂ : ↥(realPointsSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1))) :=
    ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℝ) two_ne_zero), by
      simp [realPointsSubgroup_bot]⟩
  have hev := congrArg (fun χ : GroupLike ℚ _ ↦ ((groupLikeRealHom ⊥ χ g₂ : ℝˣ) : ℝ))
    (Subsingleton.elim d 1)
  rw [groupLikeRealHom_one, MonoidHom.one_apply, Units.val_one, groupLikeRealHom_apply] at hev
  dsimp only [d] at hev; rw [BialgHom.val_mapGroupLike] at hev
  change ((realPointsMulEquiv ⊥).symm g₂).ofConv
    (Ideal.Quotient.mkₐ ℚ _ (TauCeti.GeneralLinear.determinantGroupLike ℚ 1 : _)) = 1 at hev
  rw [realPointsMulEquiv_symm_apply_mk,
    TauCeti.GeneralLinear.point_apply_determinantGroupLike (R := ℚ) (A := ℝ),
    ← TauCeti.GeneralLinear.pointsMulEquiv_apply, MulEquiv.apply_symm_apply] at hev
  norm_num [g₂, Matrix.scalar_apply] at hev

end ForwardGodement
end PaperLib.HopfAlgebra
