module

public import Mathlib.FieldTheory.RatFunc.Defs
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.TateCuspExpansions

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure

/-!
# Exact Function-Field Degree of the Fine Modular Curve `Y₁(L)`

Building on `TateCuspExpansions` and `ModularCurveFiniteness`, this module constructs the rational
`j`-function homomorphism `y1JRatFuncHom : RatFunc K →ₐ[K] Y1FunctionField K L` (`4 ≤ L`) and
computes the exact extension degree over `K(j)` for every field `K` embedding into `CycloField L`
(in particular `K = ℚ` and `K = CycloField L`):

1. **Transcendence of the formal Tate `j`-invariant (`transcendental_tateCurveAt_j`)**: in
   `LaurentField (CycloField L)`, the Tate curve at `q₀ = u₀ ^ L` has `‖j(q₀)‖ = 2 ^ L > 1` while
   every nonzero constant has norm `1`, forcing `Transcendental (CycloField L) j(q₀)` by
   ultrametric leading-term dominance.
2. **Automatic injectivity (`injective_y1CoordRing_algHom_of_transcendental_j`)**: because
   `Y1CoordRing K L` is an integral domain finite over `K[j]`, any `K`-algebra homomorphism
   `Y1CoordRing K L →ₐ[K] Ω` into a field `Ω` sending `y1JInvariant K L` to a `K`-transcendental
   element is automatically injective and lifts to `Y1FunctionField K L →ₐ[RatFunc K] Ω`.
3. **Exact degree formula (`finrank_y1FunctionField_eq_sum_cuspWidth`)**: counting
   `RatFunc K`-embeddings of `Y1FunctionField K L` into
   `AlgebraicClosure (LaurentField (CycloField L))` from below via `tateClassifyingHom` and from
   above via `WeierstrassCurve.exists_variableChange_of_j_eq`,
   `WeierstrassCurve.torsion_addEquiv_prod`, and
   `PointedWeierstrassCurve.exists_smul_tateNormalForm_eq_iff` proves
   `Module.finrank (RatFunc K) (Y1FunctionField K L) = ∑ c : CuspIndex L, (cuspWidth c : ℕ)`.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§8.8–8.11.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer (2009), Chapter III.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial PowerSeries TauCeti
open scoped IntermediateField LaurentSeries TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### 1. Embedding `RatFunc K →ₐ[K] Y1FunctionField K L` and Transcendence of Tate `j` -/

section RatFuncAndTranscendence

/-- Complex embedding of `CycloField L`. -/
noncomputable def cycloFieldToComplex (L : ℕ) : CycloField L →+* ℂ :=
  (IsAlgClosed.lift (R := ℚ) (S := CycloField L) (M := ℂ)).toRingHom

private theorem y1JAlgHom_eq_aeval (R : Type) [CommRing R] (L : ℕ) [NeZero L] :
    y1JAlgHom R L = Polynomial.aeval (y1JInvariant R L) :=
  Polynomial.algHom_ext (by simp [y1JAlgHom_X])

private theorem liftAlgHom_algebraMap {R A B K : Type*} [CommRing R] [CommRing A]
    [Field B] [Field K] [Algebra R A] [Algebra R B] [Algebra R K] [Algebra A K]
    [IsFractionRing A K] [IsScalarTower R A K] {g : A →ₐ[R] B} (hg : Function.Injective g)
    (a : A) :
    IsFractionRing.liftAlgHom (K := K) hg (algebraMap A K a) = g a :=
  IsFractionRing.lift_algebraMap (K := K) hg a

private theorem injective_y1JAlgHom_toField {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    Function.Injective
      ((IsScalarTower.toAlgHom K (Y1CoordRing K L) (Y1FunctionField K L)).comp
        (y1JAlgHom K L)) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  have htr : Transcendental K (y1JInvariant K L) :=
    transcendental_y1JInvariant_of_ringHom_complex φ L h4
  have hj_inj : Function.Injective (y1JAlgHom K L) := by
    intro p q hpq
    have h0 : Polynomial.aeval (y1JInvariant K L) (p - q) = 0 := by
      rw [← y1JAlgHom_eq_aeval, map_sub, hpq, sub_self]
    exact sub_eq_zero.mp ((transcendental_iff.mp htr) (p - q) h0)
  exact (IsFractionRing.injective (Y1CoordRing K L) (Y1FunctionField K L)).comp hj_inj

/-- Canonical `K`-algebra homomorphism `RatFunc K →ₐ[K] Y1FunctionField K L` sending `RatFunc.X`
to `y1JInvariant K L`, for any field `K` embedding into `ℂ`. -/
noncomputable def y1JRatFuncHom {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    RatFunc K →ₐ[K] Y1FunctionField K L :=
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  IsFractionRing.liftAlgHom (injective_y1JAlgHom_toField φ L h4)

@[simp]
theorem y1JRatFuncHom_algebraMap {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (p : K[X]) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    y1JRatFuncHom φ L h4 (algebraMap K[X] (RatFunc K) p) =
      algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JAlgHom K L p) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  exact liftAlgHom_algebraMap (injective_y1JAlgHom_toField φ L h4) p

@[simp]
theorem y1JRatFuncHom_X {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    y1JRatFuncHom φ L h4 RatFunc.X =
      algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JInvariant K L) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  rw [← RatFunc.algebraMap_X, y1JRatFuncHom_algebraMap, y1JAlgHom_X]

/-- Constant embedding `K →+* LaurentField K`. -/
noncomputable def constToLaurentField (K : Type*) [Field K] : K →+* LaurentField K :=
  (WithAbs.equiv (laurentAbsVal K)).symm.toRingHom.comp HahnSeries.C

private theorem norm_constToLaurentField_eq_one {K : Type*} [Field K] {c : K} (hc : c ≠ 0) :
    ‖constToLaurentField K c‖ = 1 := by
  classical
  have hev : WithAbs.equiv (laurentAbsVal K) (constToLaurentField K c) = HahnSeries.C c :=
    RingEquiv.apply_symm_apply _ _
  have hne : (HahnSeries.C c : K⸨X⸩) ≠ 0 := by
    intro h0
    exact hc (by simpa using congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0)
  rw [laurentField_norm_eq, hev, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  have hsingle : (HahnSeries.C c : K⸨X⸩) = HahnSeries.single (0 : ℤ) c := rfl
  rw [hsingle, HahnSeries.order_single hc, neg_zero, zpow_zero]

private theorem norm_constToLaurentField_le_one {K : Type*} [Field K] (c : K) :
    ‖constToLaurentField K c‖ ≤ 1 := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [norm_constToLaurentField_eq_one hc]

private theorem norm_tateCurveAt_j_laurent (K : Type*) [Field K] (L : ℕ) [NeZero L] :
    ‖(TauCeti.tateCurveAt (laurentTateParam K L) (norm_laurentTateParam_lt_one K L)).j‖ =
      (2 : ℝ) ^ (L : ℤ) := by
  rw [TauCeti.norm_tateCurveAt_j, norm_laurentTateParam, ← zpow_neg, neg_neg]

/-- The formal Tate `j`-invariant `j(u₀^L) ∈ LaurentField K` is transcendental over `K`. -/
theorem transcendental_tateCurveAt_j (K : Type*) [Field K] (L : ℕ) [NeZero L] :
    let _ : Algebra K (LaurentField K) := (constToLaurentField K).toAlgebra
    Transcendental K
      (TauCeti.tateCurveAt (laurentTateParam K L) (norm_laurentTateParam_lt_one K L)).j := by
  let _ : Algebra K (LaurentField K) := (constToLaurentField K).toAlgebra
  set j₀ := (TauCeti.tateCurveAt (laurentTateParam K L) (norm_laurentTateParam_lt_one K L)).j
  have hj_norm : ‖j₀‖ = (2 : ℝ) ^ (L : ℤ) := norm_tateCurveAt_j_laurent K L
  have hj_gt : (1 : ℝ) < ‖j₀‖ := by
    rw [hj_norm]
    have hpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast NeZero.pos L
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := (zpow_zero 2).symm
      _ < (2 : ℝ) ^ (L : ℤ) := zpow_lt_zpow_right₀ (by norm_num) hpos
  rw [transcendental_iff]
  intro P hP_eval
  by_contra hP_ne
  set d := P.natDegree
  have hsum : Polynomial.aeval j₀ P =
      constToLaurentField K (P.coeff d) * j₀ ^ d +
        ∑ i ∈ Finset.range d, constToLaurentField K (P.coeff i) * j₀ ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have hlead_ne : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hlead_norm : ‖constToLaurentField K (P.coeff d) * j₀ ^ d‖ = ‖j₀‖ ^ d := by
    rw [norm_mul, norm_constToLaurentField_eq_one hlead_ne, one_mul, norm_pow]
  have htail_lt :
      ‖∑ i ∈ Finset.range d, constToLaurentField K (P.coeff i) * j₀ ^ i‖ < ‖j₀‖ ^ d := by
    have hbd : ∀ s : Finset ℕ, (∀ i ∈ s, i < d) →
        ‖∑ i ∈ s, constToLaurentField K (P.coeff i) * j₀ ^ i‖ < ‖j₀‖ ^ d := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.sum_empty, norm_zero]
        exact pow_pos (zero_lt_one.trans hj_gt) d
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        have ha_lt : a < d := hs a (Finset.mem_insert_self a s)
        have hterm : ‖constToLaurentField K (P.coeff a) * j₀ ^ a‖ < ‖j₀‖ ^ d := by
          rw [norm_mul, norm_pow]
          calc ‖constToLaurentField K (P.coeff a)‖ * ‖j₀‖ ^ a
              ≤ 1 * ‖j₀‖ ^ a := mul_le_mul_of_nonneg_right
                (norm_constToLaurentField_le_one _) (pow_nonneg (norm_nonneg _) a)
            _ = ‖j₀‖ ^ a := one_mul _
            _ < ‖j₀‖ ^ d := pow_lt_pow_right₀ hj_gt ha_lt
        have hrest := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hterm hrest)
    exact hbd (Finset.range d) fun i hi ↦ Finset.mem_range.mp hi
  rw [hsum] at hP_eval
  have heq : constToLaurentField K (P.coeff d) * j₀ ^ d =
      -(∑ i ∈ Finset.range d, constToLaurentField K (P.coeff i) * j₀ ^ i) :=
    eq_neg_of_add_eq_zero_left hP_eval
  have hnorm_eq := congrArg norm heq
  rw [hlead_norm, norm_neg] at hnorm_eq
  exact (ne_of_lt htail_lt) hnorm_eq.symm

/-- Automatic injectivity: any `K`-algebra homomorphism `Y1CoordRing K L →ₐ[K] Ω` into a field `Ω`
mapping `y1JInvariant K L` to a `K`-transcendental element is injective. -/
theorem injective_y1CoordRing_algHom_of_transcendental_j {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] (φ : K →+* ℂ) (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (τ : Y1CoordRing K L →ₐ[K] Ω) (htr : Transcendental K (τ (y1JInvariant K L))) :
    Function.Injective τ := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  have hfin : (y1JAlgHom K L).toRingHom.Finite :=
    ringHomFinite_y1JAlgHom_of_ringHom_complex φ L h4
  have hint : (y1JAlgHom K L).toRingHom.IsIntegral := RingHom.IsIntegral.of_finite hfin
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx_ne
  let _ : Algebra K[X] (Y1CoordRing K L) := (y1JAlgHom K L).toRingHom.toAlgebra
  have hmin_ex : ∃ n : ℕ, ∃ P : (K[X])[X], P ≠ 0 ∧ P.natDegree = n ∧
      Polynomial.eval₂ (y1JAlgHom K L).toRingHom x P = 0 := by
    obtain ⟨P, hP_monic, hP_eval⟩ := hint x
    exact ⟨P.natDegree, P, hP_monic.ne_zero, rfl, hP_eval⟩
  classical
  let n₀ := Nat.find hmin_ex
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hmin_ex
  have hP0_ne : P.coeff 0 ≠ 0 := by
    intro h0
    have hX_dvd : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨Q, hQ⟩ := hX_dvd
    have hQ_ne : Q ≠ 0 := fun h ↦ hP_ne (by rw [hQ, h, mul_zero])
    have hQ_deg : Q.natDegree < n₀ := by
      dsimp only [n₀]
      rw [← hP_deg, hQ, Polynomial.natDegree_X_mul hQ_ne]
      omega
    have hQ_eval : Polynomial.eval₂ (y1JAlgHom K L).toRingHom x Q = 0 := by
      have hmul : x * Polynomial.eval₂ (y1JAlgHom K L).toRingHom x Q = 0 := by
        simpa [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_X] using hP_eval
      exact (mul_eq_zero.mp hmul).resolve_left hx_ne
    exact Nat.find_min hmin_ex hQ_deg ⟨Q, hQ_ne, rfl, hQ_eval⟩
  have hτ0 : τ (y1JAlgHom K L (P.coeff 0)) = 0 := by
    have h1 : τ.toRingHom (Polynomial.eval₂ (y1JAlgHom K L).toRingHom x P) = 0 := by
      rw [hP_eval, map_zero]
    rw [Polynomial.hom_eval₂] at h1
    change Polynomial.eval₂ (τ.toRingHom.comp (y1JAlgHom K L).toRingHom) (τ x) P = 0 at h1
    rw [hx, Polynomial.eval₂_at_zero] at h1
    exact h1
  have haeval : Polynomial.aeval (τ (y1JInvariant K L)) (P.coeff 0) = 0 := by
    have hcomp : τ.comp (y1JAlgHom K L) = Polynomial.aeval (τ (y1JInvariant K L)) := by
      ext
      simp [y1JAlgHom_X]
    simpa only [← hcomp, AlgHom.comp_apply] using hτ0
  exact hP0_ne ((transcendental_iff.mp htr) (P.coeff 0) haeval)

end RatFuncAndTranscendence

/-! ### 2. Negation Variable Change on the Formal Tate Curve and Exact Function-Field Degree -/

section ExactDegree

/-- The negation change of variables `⟨-1, 0, -1, 0⟩` fixes any Weierstrass curve with
`(a₁, a₂, a₃) = (1, 0, 0)` and acts as point negation on its affine points. -/
private def tateNegVariableChange (F : Type*) [Field F] : WeierstrassCurve.VariableChange F :=
  ⟨-1, 0, -1, 0⟩

private theorem tateNegVariableChange_smul_curve {F : Type*} [Field F]
    (W : WeierstrassCurve F) (ha₁ : W.a₁ = 1) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) :
    tateNegVariableChange F • W = W := by
  ext
  · simp [WeierstrassCurve.variableChange_a₁, tateNegVariableChange, ha₁]; ring
  · simp [WeierstrassCurve.variableChange_a₂, tateNegVariableChange, ha₁, ha₂]
  · simp [WeierstrassCurve.variableChange_a₃, tateNegVariableChange, ha₃]
  · simp [WeierstrassCurve.variableChange_a₄, tateNegVariableChange, ha₁, ha₂, ha₃]; ring
  · simp [WeierstrassCurve.variableChange_a₆, tateNegVariableChange, ha₁, ha₂, ha₃]; ring

private theorem tateNegVariableChange_smul_pointed {F : Type*} [Field F]
    (W : WeierstrassCurve F) (ha₁ : W.a₁ = 1) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (Q : W.toAffine.Point) :
    tateNegVariableChange F • (⟨W, Q⟩ : PointedWeierstrassCurve F) = ⟨W, -Q⟩ := by
  have hW : tateNegVariableChange F • W = W := tateNegVariableChange_smul_curve W ha₁ ha₂ ha₃
  cases Q with
  | zero =>
    obtain ⟨Q', hQ'⟩ := PointedWeierstrassCurve.exists_eq_mk
      (X := tateNegVariableChange F • (⟨W, 0⟩ : PointedWeierstrassCurve F)) hW
    have h0 : Q' = 0 := by
      have hsz : (tateNegVariableChange F • (⟨W, 0⟩ : PointedWeierstrassCurve F)).point = 0 :=
        (PointedWeierstrassCurve.smul_point_eq_zero_iff _ _).mpr rfl
      rw [hQ'] at hsz
      exact hsz
    change tateNegVariableChange F • (⟨W, 0⟩ : PointedWeierstrassCurve F) = ⟨W, -0⟩
    rw [hQ', h0]
    simp
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some, PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff]
    refine ⟨hW, ?_, ?_⟩
    · simp [tateNegVariableChange]
    · simp only [tateNegVariableChange, Units.val_neg, Units.val_one, WeierstrassCurve.Affine.negY,
        ha₁, ha₃]
      ring

private theorem fractionRing_ringHom_ext {A K Ω : Type*} [CommRing A] [IsDomain A] [Field K]
    [Field Ω] [Algebra A K] [IsFractionRing A K] {f g : K →+* Ω}
    (h : ∀ a : A, f (algebraMap A K a) = g (algebraMap A K a)) : f = g := by
  ext x
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
  have hb0 : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbK : algebraMap A K b ≠ 0 := fun h0 ↦
    hb0 (IsFractionRing.injective A K (h0.trans (map_zero _).symm))
  have hb_ne : g (algebraMap A K b) ≠ 0 := fun h0 ↦
    hbK (g.injective (h0.trans (map_zero _).symm))
  apply mul_right_cancel₀ hb_ne
  have hspec : IsLocalization.mk' K a b * algebraMap A K b = algebraMap A K a := by
    rw [mul_comm]
    exact IsLocalization.mk'_spec' K a b
  calc f (IsLocalization.mk' K a b) * g (algebraMap A K b)
      = f (IsLocalization.mk' K a b) * f (algebraMap A K b) := by rw [h b]
    _ = f (algebraMap A K a) := by rw [← map_mul, hspec]
    _ = g (algebraMap A K a) := h a
    _ = g (IsLocalization.mk' K a b) * g (algebraMap A K b) := by rw [← map_mul, hspec]

/-- `Y1FunctionField K L` is finite-dimensional over `RatFunc K` via the `j`-invariant embedding. -/
theorem finiteDimensional_y1FunctionField_ratFunc {K : Type} [Field K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    let _ : Algebra (RatFunc K) (Y1FunctionField K L) :=
      (y1JRatFuncHom φℂ L h4).toRingHom.toAlgebra
    FiniteDimensional (RatFunc K) (Y1FunctionField K L) := by
  classical
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  let _ : Algebra (RatFunc K) (Y1FunctionField K L) :=
    (y1JRatFuncHom φℂ L h4).toRingHom.toAlgebra
  have hFF : TauCeti.IsFunctionField K (Y1FunctionField K L) :=
    isFunctionField_y1FunctionField_of_ringHom_complex φℂ L h4
  set jF : Y1FunctionField K L :=
    algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JInvariant K L)
  have htr_jF : Transcendental K jF := by
    rw [transcendental_iff]
    intro P hP_eval
    exact (transcendental_iff.mp (transcendental_y1JInvariant_of_ringHom_complex φℂ L h4)) P
      (IsFractionRing.injective (Y1CoordRing K L) (Y1FunctionField K L) (by
        rw [map_zero, ← hP_eval, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        rfl))
  have _ : FiniteDimensional K⟮jF⟯ (Y1FunctionField K L) := hFF.finiteDimensional_adjoin htr_jF
  have hle : K⟮jF⟯ ≤ (y1JRatFuncHom φℂ L h4).fieldRange :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨RatFunc.X, y1JRatFuncHom_X φℂ L h4⟩
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := K⟮jF⟯) (M := Y1FunctionField K L)
  let f : (Fin n → RatFunc K) →ₗ[RatFunc K] Y1FunctionField K L :=
    { toFun := fun g ↦ ∑ i, g i • b i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  refine Module.Finite.of_surjective f fun z ↦ ?_
  have hz : z ∈ Submodule.span K⟮jF⟯ (Set.range b) := hb.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, rfl⟩ := hz
  have hc : ∀ i, ∃ r : RatFunc K, y1JRatFuncHom φℂ L h4 r = (c i : Y1FunctionField K L) :=
    fun i ↦ hle (c i).2
  refine ⟨fun i ↦ (hc i).choose, ?_⟩
  change ∑ i, (hc i).choose • b i = ∑ i, c i • b i
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change y1JRatFuncHom φℂ L h4 (hc i).choose * b i = (c i : Y1FunctionField K L) * b i
  rw [(hc i).choose_spec]

private noncomputable def tateCoordHom {K Ω : Type} [Field K] [Field Ω]
    (φℂ : K →+* ℂ) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) [Algebra K Ω]
    (ψ_loc : PowerSeriesLoc (CycloBase L) →+* Ω)
    (hψ_away : ψ_loc.comp (awayIntToPowerSeriesLoc L) =
      (algebraMap K Ω).comp (IsLocalization.Away.lift (L : ℤ)
        (g := Int.castRingHom K) (by
          have _ : CharZero K := RingHom.charZero φℂ
          simpa using (Nat.cast_ne_zero (R := K).mpr (NeZero.ne L)).isUnit)))
    (p : ExactOrderPair L) : Y1CoordRing K L →ₐ[K] Ω :=
  have _ : CharZero K := RingHom.charZero φℂ
  have hLK : IsUnit (L : K) := (Nat.cast_ne_zero.mpr (NeZero.ne L)).isUnit
  have hL_away : IsUnit (L : Localization.Away (L : ℤ)) :=
    by simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (L : ℤ)) (L : ℤ)
  let R_away := Localization.Away (L : ℤ)
  let awayToK : R_away →+* K := IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom K)
    (by simpa using hLK)
  let _ : Algebra R_away K := awayToK.toAlgebra
  let _ : Algebra R_away Ω := ((algebraMap K Ω).comp awayToK).toAlgebra
  have _ : IsScalarTower R_away K Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eBase : K ⊗[R_away] Y1CoordRing R_away L ≃ₐ[K] Y1CoordRing K L :=
    y1CoordRingBaseChangeEquiv R_away K L h4 hL_away
  let _ : Algebra R_away Ω := ((algebraMap K Ω).comp awayToK).toAlgebra
  have _ : IsScalarTower R_away K Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g_away : Y1CoordRing R_away L →ₐ[R_away] Ω :=
    { toRingHom := ψ_loc.comp (tateClassifyingHom L h4 p).toRingHom
      commutes' := fun r ↦ by
        change ψ_loc (tateClassifyingHom L h4 p (algebraMap R_away _ r)) =
          algebraMap K Ω (awayToK r)
        rw [AlgHom.commutes]
        exact RingHom.congr_fun hψ_away r }
  (Algebra.TensorProduct.lift (Algebra.ofId K Ω) g_away (fun _ _ ↦ Commute.all _ _)).comp
    eBase.symm.toAlgHom

private theorem tateCoordHom_map {K Ω : Type} [Field K] [Field Ω]
    (φℂ : K →+* ℂ) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) [Algebra K Ω]
    (ψ_loc : PowerSeriesLoc (CycloBase L) →+* Ω)
    (hψ_away : ψ_loc.comp (awayIntToPowerSeriesLoc L) =
      (algebraMap K Ω).comp (IsLocalization.Away.lift (L : ℤ)
        (g := Int.castRingHom K) (by
          have _ : CharZero K := RingHom.charZero φℂ
          simpa using (Nat.cast_ne_zero (R := K).mpr (NeZero.ne L)).isUnit)))
    (p : ExactOrderPair L) (x : Y1CoordRing (Localization.Away (L : ℤ)) L) :
    tateCoordHom φℂ L h4 ψ_loc hψ_away p
        (y1CoordRingMap (IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom K) (by
          have _ : CharZero K := RingHom.charZero φℂ
          simpa using (Nat.cast_ne_zero (R := K).mpr (NeZero.ne L)).isUnit)) L h4 x) =
      ψ_loc (tateClassifyingHom L h4 p x) := by
  have _ : CharZero K := RingHom.charZero φℂ
  have hLK : IsUnit (L : K) := (Nat.cast_ne_zero.mpr (NeZero.ne L)).isUnit
  have hL_away : IsUnit (L : Localization.Away (L : ℤ)) :=
    by simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (L : ℤ)) (L : ℤ)
  let R_away := Localization.Away (L : ℤ)
  let awayToK : R_away →+* K := IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom K)
    (by simpa using hLK)
  let _ : Algebra R_away K := awayToK.toAlgebra
  let _ : Algebra R_away Ω := ((algebraMap K Ω).comp awayToK).toAlgebra
  have _ : IsScalarTower R_away K Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eBase : K ⊗[R_away] Y1CoordRing R_away L ≃ₐ[K] Y1CoordRing K L :=
    y1CoordRingBaseChangeEquiv R_away K L h4 hL_away
  have h1 : y1CoordRingMap awayToK L h4 x = eBase (1 ⊗ₜ[R_away] x) := by
    rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
    rfl
  dsimp only [tateCoordHom]
  rw [h1, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

private theorem tateCoordHom_neg {K Ω : Type} [Field K] [Field Ω]
    (φℂ : K →+* ℂ) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) [Algebra K Ω]
    (ψ_loc : PowerSeriesLoc (CycloBase L) →+* Ω)
    (hψ_away : ψ_loc.comp (awayIntToPowerSeriesLoc L) =
      (algebraMap K Ω).comp (IsLocalization.Away.lift (L : ℤ)
        (g := Int.castRingHom K) (by
          have _ : CharZero K := RingHom.charZero φℂ
          simpa using (Nat.cast_ne_zero (R := K).mpr (NeZero.ne L)).isUnit)))
    (p : ExactOrderPair L) :
    tateCoordHom φℂ L h4 ψ_loc hψ_away (negExactOrderPair p) =
      tateCoordHom φℂ L h4 ψ_loc hψ_away p := by
  have _ : CharZero K := RingHom.charZero φℂ
  have hLK : IsUnit (L : K) := (Nat.cast_ne_zero.mpr (NeZero.ne L)).isUnit
  have hL_away : IsUnit (L : Localization.Away (L : ℤ)) :=
    by simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (L : ℤ)) (L : ℤ)
  let R_away := Localization.Away (L : ℤ)
  let awayToK : R_away →+* K := IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom K)
    (by simpa using hLK)
  let _ : Algebra R_away K := awayToK.toAlgebra
  have hL_eq : (algebraMap R_away K) = awayToK := rfl
  let eBase : K ⊗[R_away] Y1CoordRing R_away L ≃ₐ[K] Y1CoordRing K L :=
    y1CoordRingBaseChangeEquiv R_away K L h4 hL_away
  apply AlgHom.ext
  intro y
  have hy : y = eBase (eBase.symm y) := (eBase.apply_symm_apply y).symm
  rw [hy]
  induction eBase.symm y using TensorProduct.inductionOn with
  | tmul c z =>
    rw [y1CoordRingBaseChangeEquiv_tmul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
      hL_eq, tateCoordHom_map, tateCoordHom_map, tateClassifyingHom_neg]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

private theorem card_algHom_ge_signedExactOrderPair {K Ω : Type} [Field K] [Field Ω]
    (φℂ : K →+* ℂ) (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    (ψ_loc : PowerSeriesLoc (CycloBase L) →+* Ω)
    (hψ_away : ψ_loc.comp (awayIntToPowerSeriesLoc L) =
      (algebraMap K Ω).comp (IsLocalization.Away.lift (L : ℤ)
        (g := Int.castRingHom K) (by
          have _ : CharZero K := RingHom.charZero φℂ
          simpa using (Nat.cast_ne_zero (R := K).mpr (NeZero.ne L)).isUnit)))
    (hj_eq : ψ_loc (tateCurveOverLoc (CycloBase L) L).j = algebraMap (RatFunc K) Ω RatFunc.X)
    (htr_jΩ : Transcendental K (algebraMap (RatFunc K) Ω RatFunc.X)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    let _ : Algebra (RatFunc K) (Y1FunctionField K L) :=
      (y1JRatFuncHom φℂ L h4).toRingHom.toAlgebra
    ∀ [Fintype (Y1FunctionField K L →ₐ[RatFunc K] Ω)],
      Fintype.card (SignedExactOrderPair L) ≤
        Fintype.card (Y1FunctionField K L →ₐ[RatFunc K] Ω) := by
  classical
  intro hdom halg hfin
  let _ := hdom
  let _ := halg
  have _ : CharZero K := RingHom.charZero φℂ
  have hLK : IsUnit (L : K) := (Nat.cast_ne_zero.mpr (NeZero.ne L)).isUnit
  let awayToK : Localization.Away (L : ℤ) →+* K :=
    IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom K) (by simpa using hLK)
  have htoCoordHom_j (p : ExactOrderPair L) :
      tateCoordHom φℂ L h4 ψ_loc hψ_away p (y1JInvariant K L) =
        algebraMap (RatFunc K) Ω RatFunc.X := by
    rw [← y1CoordRingMap_y1JInvariant awayToK L h4, tateCoordHom_map,
      tateClassifyingHom_y1JInvariant, hj_eq]
  have h_inj (p : ExactOrderPair L) :
      Function.Injective (tateCoordHom φℂ L h4 ψ_loc hψ_away p) :=
    injective_y1CoordRing_algHom_of_transcendental_j φℂ L h4 _ (by rwa [htoCoordHom_j])
  let toFieldHom (p : ExactOrderPair L) : Y1FunctionField K L →ₐ[RatFunc K] Ω :=
    let σK : Y1FunctionField K L →ₐ[K] Ω := IsFractionRing.liftAlgHom (h_inj p)
    { toRingHom := σK.toRingHom
      commutes' := fun r ↦ by
        have hpoly : ∀ f : K[X],
            (σK.toRingHom.comp (y1JRatFuncHom φℂ L h4).toRingHom)
                (algebraMap K[X] (RatFunc K) f) =
              (algebraMap (RatFunc K) Ω) (algebraMap K[X] (RatFunc K) f) := fun f ↦ by
          change σK (y1JRatFuncHom φℂ L h4 (algebraMap K[X] (RatFunc K) f)) =
            (IsScalarTower.toAlgHom K (RatFunc K) Ω) (algebraMap K[X] (RatFunc K) f)
          rw [y1JRatFuncHom_algebraMap, liftAlgHom_algebraMap (h_inj p)]
          have hcomp : (tateCoordHom φℂ L h4 ψ_loc hψ_away p).comp (y1JAlgHom K L) =
              (IsScalarTower.toAlgHom K (RatFunc K) Ω).comp
                (IsScalarTower.toAlgHom K K[X] (RatFunc K)) := by
            ext
            simp only [AlgHom.comp_apply, y1JAlgHom_X, IsScalarTower.coe_toAlgHom',
              RatFunc.algebraMap_X]
            exact htoCoordHom_j p
          exact AlgHom.congr_fun hcomp f
        exact RingHom.congr_fun (fractionRing_ringHom_ext (A := K[X]) (K := RatFunc K) hpoly) r }
  have htoFieldHom_apply (p : ExactOrderPair L) (u : Y1CoordRing K L) :
      toFieldHom p (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) u) =
        tateCoordHom φℂ L h4 ψ_loc hψ_away p u :=
    liftAlgHom_algebraMap (h_inj p) u
  have htoFieldHom_neg (p : ExactOrderPair L) :
      toFieldHom (negExactOrderPair p) = toFieldHom p := by
    have hap : ∀ u : Y1CoordRing K L,
        (toFieldHom (negExactOrderPair p)).toRingHom (algebraMap _ _ u) =
          (toFieldHom p).toRingHom (algebraMap _ _ u) := fun u ↦ by
      change toFieldHom (negExactOrderPair p) (algebraMap _ _ u) = toFieldHom p (algebraMap _ _ u)
      rw [htoFieldHom_apply, htoFieldHom_apply, tateCoordHom_neg]
    exact AlgHom.toRingHom_injective (fractionRing_ringHom_ext hap)
  let fwd : SignedExactOrderPair L → (Y1FunctionField K L →ₐ[RatFunc K] Ω) :=
    Quotient.lift toFieldHom fun p₁ p₂ h ↦ by
      rcases signedPairSetoid_r_iff.mp h with h1 | h2
      · rw [Subtype.ext h1]
      · have hp : p₁ = negExactOrderPair p₂ := Subtype.ext (by simp [h2])
        rw [hp, htoFieldHom_neg]
  have hfwd_inj : Function.Injective fwd := by
    intro s₁ s₂ hs
    refine Quotient.inductionOn₂ s₁ s₂ (fun p₁ p₂ h ↦ ?_) hs
    apply Quotient.sound
    apply signedPairSetoid_r_iff.mpr
    by_contra hne
    push Not at hne
    have hcomp_ne := tateClassifyingHom_comp_ne_of_ne_pm L h4 ψ_loc
      (Ne.symm hne.1) (fun h2 ↦ hne.2 (by rw [h2, neg_neg]))
    apply hcomp_ne
    refine RingHom.ext fun z ↦ ?_
    have h' : toFieldHom p₁ = toFieldHom p₂ := h
    have hz : toFieldHom p₁
        (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1CoordRingMap awayToK L h4 z)) =
      toFieldHom p₂
        (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1CoordRingMap awayToK L h4 z)) :=
      AlgHom.congr_fun h' _
    rw [htoFieldHom_apply, htoFieldHom_apply, tateCoordHom_map, tateCoordHom_map] at hz
    exact hz
  exact @Fintype.card_le_of_injective _ _ _ hfin fwd hfwd_inj

private theorem card_algHom_le_signedExactOrderPair {K Ω : Type} [Field K] [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (φℂ : K →+* ℂ) (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    (W_tate : WeierstrassCurve Ω) [W_tate.IsElliptic]
    (hW_a₁ : W_tate.a₁ = 1) (hW_a₂ : W_tate.a₂ = 0) (hW_a₃ : W_tate.a₃ = 0)
    (hW_j : W_tate.j = algebraMap (RatFunc K) Ω RatFunc.X) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    let _ : Algebra (RatFunc K) (Y1FunctionField K L) :=
      (y1JRatFuncHom φℂ L h4).toRingHom.toAlgebra
    ∀ [Fintype (Y1FunctionField K L →ₐ[RatFunc K] Ω)],
      Fintype.card (Y1FunctionField K L →ₐ[RatFunc K] Ω) ≤
        Fintype.card (SignedExactOrderPair L) := by
  classical
  intro hdom halg hfin
  let _ := hdom
  let _ := halg
  let _ := hfin
  have _ : CharZero K := RingHom.charZero φℂ
  have _ : IsScalarTower K (RatFunc K) (Y1FunctionField K L) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((y1JRatFuncHom φℂ L h4).commutes c).symm
  have hLK : IsUnit (L : K) := (Nat.cast_ne_zero.mpr (NeZero.ne L)).isUnit
  have hLΩ_ne : (L : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hLΩ : IsUnit (L : Ω) := hLΩ_ne.isUnit
  let eTors : AddSubgroup.torsionBy W_tate.toAffine.Point (L : ℤ) ≃+ ZMod L × ZMod L :=
    (W_tate.torsion_addEquiv_prod L hLΩ_ne).some
  let eKΩ : Ω ⊗[K] Y1CoordRing K L ≃ₐ[Ω] Y1CoordRing Ω L :=
    y1CoordRingBaseChangeEquiv K Ω L h4 hLK
  let extendToΩ (σ : Y1FunctionField K L →ₐ[RatFunc K] Ω) : Y1CoordRing Ω L →ₐ[Ω] Ω :=
    let σK : Y1CoordRing K L →ₐ[K] Ω :=
      (σ.restrictScalars K).comp (IsScalarTower.toAlgHom K (Y1CoordRing K L) (Y1FunctionField K L))
    (Algebra.TensorProduct.lift (Algebra.ofId Ω Ω) σK (fun _ _ ↦ Commute.all _ _)).comp
      eKΩ.symm.toAlgHom
  have hextendToΩ_map (σ : Y1FunctionField K L →ₐ[RatFunc K] Ω) (x : Y1CoordRing K L) :
      extendToΩ σ (y1CoordRingMap (algebraMap K Ω) L h4 x) =
        σ (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) x) := by
    have h1 : y1CoordRingMap (algebraMap K Ω) L h4 x = eKΩ (1 ⊗ₜ[K] x) := by
      rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
    dsimp only [extendToΩ]
    rw [h1, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hex_point (σ : Y1FunctionField K L →ₐ[RatFunc K] Ω) :
      ∃ (C : WeierstrassCurve.VariableChange Ω) (hb : extendToΩ σ (y1CoordB Ω L h4) ≠ 0)
        (Q : W_tate.toAffine.Point),
        C • PointedWeierstrassCurve.tateNormalForm (extendToΩ σ (y1CoordA Ω L h4)) hb =
          ⟨W_tate, Q⟩ ∧ addOrderOf Q = L := by
    have hmem := eval_y1Coord_mem_tateNormalFormExactOrder Ω L h4 hLΩ (extendToΩ σ)
    rw [PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff] at hmem
    obtain ⟨hb, hexact⟩ := hmem
    rw [PointedWeierstrassCurve.mem_exactOrder_iff] at hexact
    obtain ⟨hEll, hord⟩ := hexact
    rw [PointedWeierstrassCurve.tateNormalForm_curve] at hEll
    let _ : (WeierstrassCurve.tateNormalForm (extendToΩ σ (y1CoordA Ω L h4))
        (extendToΩ σ (y1CoordB Ω L h4))).IsElliptic := hEll
    have _ : (WeierstrassCurve.tateNormalForm (y1CoordA Ω L h4) (y1CoordB Ω L h4)).IsElliptic :=
      ⟨isUnit_tateNormalForm_y1Coord_Δ Ω L h4⟩
    have hj_ab : (WeierstrassCurve.tateNormalForm (extendToΩ σ (y1CoordA Ω L h4))
        (extendToΩ σ (y1CoordB Ω L h4))).j = W_tate.j := by
      have h1 := congrArg (extendToΩ σ) (y1JInvariant_eq_tateNormalForm_j Ω L h4)
      have hmap_curve : (WeierstrassCurve.tateNormalForm (y1CoordA Ω L h4)
          (y1CoordB Ω L h4)).map (extendToΩ σ).toRingHom =
          WeierstrassCurve.tateNormalForm (extendToΩ σ (y1CoordA Ω L h4))
            (extendToΩ σ (y1CoordB Ω L h4)) := by
        ext <;> simp
      have hgen_j : ∀ (V : WeierstrassCurve Ω) [V.IsElliptic],
          V = (WeierstrassCurve.tateNormalForm (y1CoordA Ω L h4)
            (y1CoordB Ω L h4)).map (extendToΩ σ).toRingHom →
          extendToΩ σ (WeierstrassCurve.tateNormalForm (y1CoordA Ω L h4)
            (y1CoordB Ω L h4)).j = V.j := by
        rintro _ _ rfl
        exact (WeierstrassCurve.map_j _ _).symm
      rw [hgen_j _ hmap_curve.symm] at h1
      rw [← h1, ← y1CoordRingMap_y1JInvariant (algebraMap K Ω) L h4, hextendToΩ_map,
        ← y1JRatFuncHom_X φℂ L h4, hW_j]
      exact σ.commutes RatFunc.X
    obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq _ _ hj_ab
    let X := C • PointedWeierstrassCurve.tateNormalForm (extendToΩ σ (y1CoordA Ω L h4)) hb
    have hX_curve : X.curve = W_tate := by simpa [X] using hC
    obtain ⟨Q, hXQ⟩ := PointedWeierstrassCurve.exists_eq_mk hX_curve
    have hQ_ord : addOrderOf Q = L := by
      have h1 := PointedWeierstrassCurve.addOrderOf_smul_point C
        (PointedWeierstrassCurve.tateNormalForm (extendToΩ σ (y1CoordA Ω L h4)) hb)
      have h2 : addOrderOf X.point = addOrderOf Q := by rw [hXQ]
      rw [← h2]
      exact h1.trans hord
    exact ⟨C, hb, Q, hXQ, hQ_ord⟩
  let bwd (σ : Y1FunctionField K L →ₐ[RatFunc K] Ω) : SignedExactOrderPair L :=
    let Q := (hex_point σ).choose_spec.choose_spec.choose
    have hQ_ord : addOrderOf Q = L := (hex_point σ).choose_spec.choose_spec.choose_spec.2
    have hQ_mem : Q ∈ AddSubgroup.torsionBy W_tate.toAffine.Point (L : ℤ) := by
      change (L : ℤ) • Q = 0
      rw [natCast_zsmul]
      exact (congrArg (· • Q) hQ_ord.symm).trans (addOrderOf_nsmul_eq_zero Q)
    have hord_pair : addOrderOf (eTors ⟨Q, hQ_mem⟩) = L := by
      rw [AddEquiv.addOrderOf_eq, ← AddSubgroup.addOrderOf_coe, hQ_ord]
    Quotient.mk (signedPairSetoid L) (⟨eTors ⟨Q, hQ_mem⟩, hord_pair⟩ : ExactOrderPair L)
  have hbwd_inj : Function.Injective bwd := by
    intro σ₁ σ₂ h12
    let C₁ := (hex_point σ₁).choose
    let hb₁ := (hex_point σ₁).choose_spec.choose
    let Q₁ := (hex_point σ₁).choose_spec.choose_spec.choose
    have hX₁ : C₁ • PointedWeierstrassCurve.tateNormalForm (extendToΩ σ₁ (y1CoordA Ω L h4)) hb₁ =
        ⟨W_tate, Q₁⟩ := (hex_point σ₁).choose_spec.choose_spec.choose_spec.1
    have hQ₁_ord : addOrderOf Q₁ = L := (hex_point σ₁).choose_spec.choose_spec.choose_spec.2
    have hQ₁_mem : Q₁ ∈ AddSubgroup.torsionBy W_tate.toAffine.Point (L : ℤ) := by
      change (L : ℤ) • Q₁ = 0
      rw [natCast_zsmul]
      exact (congrArg (· • Q₁) hQ₁_ord.symm).trans (addOrderOf_nsmul_eq_zero Q₁)
    let C₂ := (hex_point σ₂).choose
    let hb₂ := (hex_point σ₂).choose_spec.choose
    let Q₂ := (hex_point σ₂).choose_spec.choose_spec.choose
    have hX₂ : C₂ • PointedWeierstrassCurve.tateNormalForm (extendToΩ σ₂ (y1CoordA Ω L h4)) hb₂ =
        ⟨W_tate, Q₂⟩ := (hex_point σ₂).choose_spec.choose_spec.choose_spec.1
    have hQ₂_ord : addOrderOf Q₂ = L := (hex_point σ₂).choose_spec.choose_spec.choose_spec.2
    have hQ₂_mem : Q₂ ∈ AddSubgroup.torsionBy W_tate.toAffine.Point (L : ℤ) := by
      change (L : ℤ) • Q₂ = 0
      rw [natCast_zsmul]
      exact (congrArg (· • Q₂) hQ₂_ord.symm).trans (addOrderOf_nsmul_eq_zero Q₂)
    have hrel : eTors ⟨Q₁, hQ₁_mem⟩ = eTors ⟨Q₂, hQ₂_mem⟩ ∨
        eTors ⟨Q₁, hQ₁_mem⟩ = -eTors ⟨Q₂, hQ₂_mem⟩ :=
      (signedPairSetoid_r_iff).mp (Quotient.exact h12)
    have hAB : extendToΩ σ₁ (y1CoordA Ω L h4) = extendToΩ σ₂ (y1CoordA Ω L h4) ∧
        extendToΩ σ₁ (y1CoordB Ω L h4) = extendToΩ σ₂ (y1CoordB Ω L h4) := by
      rw [← PointedWeierstrassCurve.exists_smul_tateNormalForm_eq_iff hb₁ hb₂]
      rcases hrel with hpos | hneg
      · have hQ : Q₁ = Q₂ := congrArg Subtype.val (eTors.injective hpos)
        refine ⟨C₂⁻¹ * C₁, ?_⟩
        rw [mul_smul, hX₁, hQ, ← hX₂, inv_smul_smul]
      · have hQ : Q₁ = -Q₂ := by
          have := eTors.injective (hneg.trans (map_neg eTors _).symm)
          exact congrArg Subtype.val this
        refine ⟨C₂⁻¹ * tateNegVariableChange Ω * C₁, ?_⟩
        rw [mul_smul, mul_smul, hX₁, tateNegVariableChange_smul_pointed W_tate hW_a₁ hW_a₂ hW_a₃,
          hQ, neg_neg, ← hX₂, inv_smul_smul]
    have hext_eq : extendToΩ σ₁ = extendToΩ σ₂ :=
      y1CoordRing_algHom_ext L h4 hLΩ hAB.1 hAB.2
    have hap : ∀ u : Y1CoordRing K L,
        σ₁.toRingHom (algebraMap _ _ u) = σ₂.toRingHom (algebraMap _ _ u) := fun u ↦ by
      change σ₁ (algebraMap _ _ u) = σ₂ (algebraMap _ _ u)
      rw [← hextendToΩ_map σ₁ u, ← hextendToΩ_map σ₂ u, hext_eq]
    exact AlgHom.toRingHom_injective (fractionRing_ringHom_ext hap)
  exact @Fintype.card_le_of_injective _ _ hfin _ bwd hbwd_inj

/-- **Exact function-field degree of `Y₁(L)`**: for any field `K` embedding into `CycloField L`
(`4 ≤ L`), `[Y1FunctionField K L : RatFunc K] = ∑ c : CuspIndex L, (cuspWidth c : ℕ)`. -/
theorem finrank_y1FunctionField_eq_sum_cuspWidth {K : Type} [Field K]
    (L : ℕ) [NeZero L] (φ : K →+* CycloField L) (h4 : 4 ≤ L) :
    let φℂ : K →+* ℂ := (cycloFieldToComplex L).comp φ
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    let _ : Algebra (RatFunc K) (Y1FunctionField K L) :=
      (y1JRatFuncHom φℂ L h4).toRingHom.toAlgebra
    Module.finrank (RatFunc K) (Y1FunctionField K L) =
      ∑ c : CuspIndex L, (cuspWidth c : ℕ) := by
  classical
  let φℂ : K →+* ℂ := (cycloFieldToComplex L).comp φ
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  let _ : Algebra (RatFunc K) (Y1FunctionField K L) :=
    (y1JRatFuncHom φℂ L h4).toRingHom.toAlgebra
  have _ : CharZero K := RingHom.charZero φℂ
  have hLK : IsUnit (L : K) := (Nat.cast_ne_zero.mpr (NeZero.ne L)).isUnit
  let K₀ := CycloField L
  let L' := LaurentField K₀
  let Ω := AlgebraicClosure L'
  let q₀ := laurentTateParam K₀ L
  let hq₀ := norm_laurentTateParam_lt_one K₀ L
  let jL' : L' := (TauCeti.tateCurveAt q₀ hq₀).j
  let jΩ : Ω := algebraMap L' Ω jL'
  let ψK_L' : K →+* L' := (constToLaurentField K₀).comp φ
  let ψK : K →+* Ω := (algebraMap L' Ω).comp ψK_L'
  let _ : Algebra K Ω := ψK.toAlgebra
  have htr_jΩ : Transcendental K jΩ := by
    let _ : Algebra K₀ L' := (constToLaurentField K₀).toAlgebra
    have htr0 : Transcendental K₀ jL' := transcendental_tateCurveAt_j K₀ L
    rw [transcendental_iff]
    intro P hP_eval
    by_contra hP_ne
    have hmap : P.map φ = 0 := (transcendental_iff.mp htr0) (P.map φ) <| by
      apply (algebraMap L' Ω).injective
      rw [map_zero, ← hP_eval, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
        Polynomial.hom_eval₂]
      rfl
    exact Polynomial.map_ne_zero hP_ne hmap
  have haeval_inj : Function.Injective (Polynomial.aeval jΩ : K[X] →ₐ[K] Ω) := fun p q hpq ↦ by
    have h0 : Polynomial.aeval jΩ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    exact sub_eq_zero.mp ((transcendental_iff.mp htr_jΩ) (p - q) h0)
  let ratToΩ : RatFunc K →ₐ[K] Ω := IsFractionRing.liftAlgHom haeval_inj
  let _ : Algebra (RatFunc K) Ω := ratToΩ.toRingHom.toAlgebra
  have _ : IsScalarTower K (RatFunc K) Ω :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ratToΩ.commutes c).symm
  have hratToΩ_X : algebraMap (RatFunc K) Ω RatFunc.X = jΩ := by
    change ratToΩ RatFunc.X = jΩ
    rw [← RatFunc.algebraMap_X, liftAlgHom_algebraMap haeval_inj, Polynomial.aeval_X]
  have _ : FiniteDimensional (RatFunc K) (Y1FunctionField K L) :=
    finiteDimensional_y1FunctionField_ratFunc φℂ L h4
  have _ : CharZero (RatFunc K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  have _ : Algebra.IsSeparable (RatFunc K) (Y1FunctionField K L) := inferInstance
  have hcard_eq : Fintype.card (Y1FunctionField K L →ₐ[RatFunc K] Ω) =
      Module.finrank (RatFunc K) (Y1FunctionField K L) :=
    AlgHom.card (RatFunc K) (Y1FunctionField K L) Ω
  dsimp only
  rw [← hcard_eq, sum_cuspWidth]
  let D := CycloBase L
  let ψ_loc_L' : PowerSeriesLoc D →+* L' :=
    locPowerSeriesToLaurentField (algebraMap D K₀)
  let ψ_loc : PowerSeriesLoc D →+* Ω := (algebraMap L' Ω).comp ψ_loc_L'
  have hψ_away : ψ_loc.comp (awayIntToPowerSeriesLoc L) =
      (algebraMap K Ω).comp (IsLocalization.Away.lift (L : ℤ)
        (g := Int.castRingHom K) (by simpa using hLK)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ)) (RingHom.ext fun n ↦ ?_)
    simp
  have hj_eq : ψ_loc (tateCurveOverLoc D L).j = algebraMap (RatFunc K) Ω RatFunc.X := by
    rw [hratToΩ_X]
    change algebraMap L' Ω (ψ_loc_L' (tateCurveOverLoc D L).j) = algebraMap L' Ω jL'
    congr 1
    rw [← WeierstrassCurve.map_j]
    have hcurve := map_tateCurveOverLoc_eq_tateCurveAt (algebraMap D K₀) L
    have hgen : ∀ (V : WeierstrassCurve L') [V.IsElliptic],
        V = TauCeti.tateCurveAt q₀ hq₀ → V.j = jL' := by rintro _ _ rfl; rfl
    exact hgen _ hcurve
  have hle_low := card_algHom_ge_signedExactOrderPair (Ω := Ω) φℂ L h4 ψ_loc hψ_away hj_eq
    (by rwa [hratToΩ_X])
  let W_tate : WeierstrassCurve Ω := (tateCurveOverLoc D L).map ψ_loc
  have _ : CharZero Ω := ⟨fun a b h ↦ Nat.cast_injective (ψK.injective (by simpa using h))⟩
  have hW_j : W_tate.j = algebraMap (RatFunc K) Ω RatFunc.X := by
    change ((tateCurveOverLoc D L).map ψ_loc).j = _
    rw [WeierstrassCurve.map_j, hj_eq]
  have hle_high := card_algHom_le_signedExactOrderPair (Ω := Ω) φℂ L h4 W_tate
    (by simp [W_tate]) (by simp [W_tate]) (by simp [W_tate]) hW_j
  exact le_antisymm hle_high hle_low

end ExactDegree

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

end
