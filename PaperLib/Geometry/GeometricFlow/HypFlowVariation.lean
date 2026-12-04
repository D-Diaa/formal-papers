module

public import PaperLib.Geometry.GeometricFlow.HypChartArea
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PaperLib.Geometry.GeometricFlow.HypGaussMap

/-!
# Hyperbolic Flow Variation: Tubular Charts, Gauss Sphere Map, and Dual Radial Flow

Differential-geometric infrastructure (under standard Lean axioms) for smooth 1-parameter families
of strictly convex domains in hyperbolic space $\mathbb{H}^{n+1} \subset \mathbb{R}^{n+1, 1}$
and their polar dual spacelike graphs in de Sitter space $\mathbb{S}_+^{n, 1}$:

* Tubular frontier coordinates and Lorentzian Gram-determinant regularity
  (`PaperLib.SpaceForm.exists_hypChart_tubular_frontier`,
  `PaperLib.SpaceForm.continuous_lorentzGramDet`).
* The spherical Gauss map `PaperLib.SpaceForm.gaussSphereMap : HypAmbient n → S^n`.
* Smooth local Lorentz normal fields along smooth hyperbolic families
  (`PaperLib.SpaceForm.smoothLorentzNormalField_of_family`).
* Smoothness and radial evolution of the dual de Sitter graph family
  (`PaperLib.SpaceForm.isSmoothDeSitterFamily_of_dualGaussMap`).

## Main definitions

* `PaperLib.SpaceForm.gaussSphereMap`: unit-sphere Gauss map of a hyperbolic domain `K`.

## Main results

* `PaperLib.SpaceForm.exists_hypChart_tubular_frontier`: tubular neighborhood coordinates around
  a smooth boundary chart of `K ⊂ ℍ^{n+1}`.
* `PaperLib.SpaceForm.gaussSphereMap_eq_of_deSitterCoordPt`: compatibility of `gaussSphereMap`
  with warped de Sitter coordinates.
* `PaperLib.SpaceForm.smoothLorentzNormalField_of_family`: smooth local extension of the outward
  unit normal along a smooth family of strictly convex hyperbolic domains.
* `PaperLib.SpaceForm.isSmoothDeSitterFamily_of_dualGaussMap`: smoothness and radial evolution
  identity for the polar dual de Sitter graph family.

## References

* C. Gerhardt, *Curvature Problems*, International Press, Somerville, MA, 2006, Ch. 10.
* Y. Hu and H. Li, *Geometric inequalities for static convex domains in hyperbolic space*,
  Trans. Amer. Math. Soc. **375** (2022), no. 8, 5587–5615.
-/

public section
noncomputable section

open Filter Function Metric Module Set SpaceForm TauCeti
open scoped Matrix RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 0. Shared Private Lorentzian, Tubular, and Measure Helpers -/

private lemma lorentzForm_self_neg_one {n : ℕ} {x : DeSitterAmbient n}
    (hx : x ∈ TauCeti.hyperboloid (EuclideanAmbient n)) : TauCeti.lorentzForm x x = -1 := by
  have hm := (TauCeti.mem_hyperboloid.mp hx).2; rw [TauCeti.minkowskiNormSq_def] at hm
  rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith

private lemma lorentzForm_lin_comb_sq {n : ℕ} {a b : ℝ} {x y : DeSitterAmbient n}
    (hxx : TauCeti.lorentzForm x x = -1) (hyy : TauCeti.lorentzForm y y = 1)
    (hxy : TauCeti.lorentzForm x y = 0) :
    TauCeti.lorentzForm (a • x + b • y) (a • x + b • y) = b ^ 2 - a ^ 2 := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hxx, hyy, hxy,
    TauCeti.lorentzForm_comm y x]; ring

private lemma mem_hyperboloid_cosh_sinh_aux {n : ℕ} {x ν : DeSitterAmbient n}
    (hx : x ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (hν : TauCeti.lorentzForm ν ν = 1) (hxν : TauCeti.lorentzForm x ν = 0) (s : ℝ) :
    Real.cosh s • x + Real.sinh s • ν ∈ TauCeti.hyperboloid (EuclideanAmbient n) := by
  have hx' := TauCeti.mem_hyperboloid.mp hx
  have hv_lor : TauCeti.lorentzForm (Real.cosh s • x + Real.sinh s • ν)
      (Real.cosh s • x + Real.sinh s • ν) = -1 := by
    rw [lorentzForm_lin_comb_sq (lorentzForm_self_neg_one hx) hν hxν]
    linarith [Real.cosh_sq_sub_sinh_sq s]
  have hν_lt : |ν.1| < x.1 := by_contra fun hge ↦ by
    push Not at hge
    have horth : x.1 * ν.1 = ⟪x.2, ν.2⟫ := by rw [TauCeti.lorentzForm_apply] at hxν; linarith
    have hν_sq : ν.1 ^ 2 + 1 = ‖ν.2‖ ^ 2 := by
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hν; linarith
    have hx_sq : x.1 ^ 2 - 1 = ‖x.2‖ ^ 2 := by
      have hm := hx'.2; rw [TauCeti.minkowskiNormSq_def] at hm; linarith
    have hsq_le : x.1 ^ 2 * ν.1 ^ 2 ≤ ‖x.2‖ ^ 2 * ‖ν.2‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (horth ▸ abs_real_inner_le_norm x.2 ν.2) 2
      rwa [sq_abs, mul_pow, mul_pow] at this
    rw [← hx_sq, ← hν_sq] at hsq_le
    have hge2 : x.1 ^ 2 ≤ ν.1 ^ 2 := by
      have := pow_le_pow_left₀ hx'.1.le hge 2; rwa [sq_abs] at this
    nlinarith
  have hlt := neg_lt_of_abs_lt (show |Real.sinh s * ν.1| < Real.cosh s * x.1 by
    rw [abs_mul]; exact mul_lt_mul'' (by
      nlinarith [Real.cosh_sq_sub_sinh_sq s, Real.cosh_pos s, sq_abs (Real.sinh s)])
      hν_lt (abs_nonneg _) (abs_nonneg _))
  exact TauCeti.mem_hyperboloid.mpr ⟨by change 0 < Real.cosh s * x.1 + Real.sinh s * ν.1; linarith,
    by rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hv_lor
       rw [TauCeti.minkowskiNormSq_def]; linarith⟩

private lemma lorentzForm_pos_of_orth_hyp {n : ℕ} {x u : DeSitterAmbient n}
    (hx : x ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (horth : TauCeti.lorentzForm x u = 0) (hu : u ≠ 0) : 0 < TauCeti.lorentzForm u u := by
  have hx_sq : x.1 ^ 2 - 1 = ‖x.2‖ ^ 2 := by
    have hm := (TauCeti.mem_hyperboloid.mp hx).2; rw [TauCeti.minkowskiNormSq_def] at hm; linarith
  have hxo : x.1 * u.1 = ⟪x.2, u.2⟫ := by rw [TauCeti.lorentzForm_apply] at horth; linarith
  rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]
  by_cases hu1 : u.1 = 0
  · rw [hu1]; nlinarith [norm_pos_iff.mpr (fun h0 ↦ hu (Prod.ext hu1 h0))]
  · have hsq : x.1 ^ 2 * u.1 ^ 2 ≤ ‖x.2‖ ^ 2 * ‖u.2‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hxo ▸ abs_real_inner_le_norm x.2 u.2) 2
      rwa [sq_abs, mul_pow, mul_pow] at this
    rw [← hx_sq] at hsq; nlinarith [sq_pos_of_ne_zero hu1, sq_nonneg ‖u.2‖]

private lemma hasFDerivAt_lorentzForm_pair {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u v : V → DeSitterAmbient n} {du dv : V →L[ℝ] DeSitterAmbient n} {y : V}
    (hu : HasFDerivAt u du y) (hv : HasFDerivAt v dv y) :
    HasFDerivAt (fun z ↦ TauCeti.lorentzForm (u z) (v z))
      ((TauCeti.lorentzForm (u y)).comp dv + (TauCeti.lorentzForm (v y)).comp du) y := by
  have hu1 := (ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hu
  have hv1 := (ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hv
  have hu2 := (ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hu
  have hv2 := (ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.comp y hv
  refine (((hu2.inner ℝ hv2).sub (hu1.mul hv1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by
      simp [TauCeti.lorentzForm_apply])).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    fderivInnerCLM_apply, smul_eq_mul, TauCeti.lorentzForm_apply, Function.comp_apply,
    real_inner_comm (v y).2]; ring

private lemma lorentzForm_fderiv_self_zero {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {φ : V → DeSitterAmbient n} {y : V} (hφ_at : DifferentiableAt ℝ φ y) {c : ℝ}
    (hconst : ∀ᶠ z in 𝓝 y, TauCeti.lorentzForm (φ z) (φ z) = c) (v : V) :
    TauCeti.lorentzForm (φ y) (fderiv ℝ φ y v) = 0 := by
  have hev : (fun z ↦ TauCeti.lorentzForm (φ z) (φ z)) =ᶠ[𝓝 y] fun _ ↦ c := hconst
  have h0 : fderiv ℝ (fun z ↦ TauCeti.lorentzForm (φ z) (φ z)) y = 0 := by
    rw [hev.fderiv_eq]; simp
  have hv := congrArg (fun F : V →L[ℝ] ℝ ↦ F v)
    ((hasFDerivAt_lorentzForm_pair hφ_at.hasFDerivAt hφ_at.hasFDerivAt).fderiv.symm.trans h0)
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply] at hv; linarith

private lemma eq_normal_or_neg_of_orth_clm {n : ℕ} {p₀ ν₀ : DeSitterAmbient n}
    (hp₀ : p₀ ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (hν₀ : TauCeti.lorentzForm ν₀ ν₀ = 1) (hpν : TauCeti.lorentzForm p₀ ν₀ = 0)
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] DeSitterAmbient n} (hL_inj : Injective L)
    (hLp : ∀ v, TauCeti.lorentzForm p₀ (L v) = 0) (hLν : ∀ v, TauCeti.lorentzForm (L v) ν₀ = 0)
    {w : DeSitterAmbient n} (hw1 : TauCeti.lorentzForm w w = 1)
    (hwp : TauCeti.lorentzForm w p₀ = 0) (hwL : ∀ v, TauCeti.lorentzForm (L v) w = 0) :
    w = ν₀ ∨ w = -ν₀ := by
  let Dom := ℝ × ℝ × EuclideanSpace ℝ (Fin n)
  let T : Dom →ₗ[ℝ] DeSitterAmbient n :=
    { toFun := fun q ↦ q.1 • p₀ + q.2.1 • ν₀ + L q.2.2
      map_add' := fun a b ↦ by
        change (a.1 + b.1) • p₀ + (a.2.1 + b.2.1) • ν₀ + L (a.2.2 + b.2.2) = _
        rw [add_smul, add_smul, map_add]; abel
      map_smul' := fun c a ↦ by
        change (c * a.1) • p₀ + (c * a.2.1) • ν₀ + L (c • a.2.2) = _
        simp only [RingHom.id_apply, map_smul, smul_add, smul_smul] }
  have hT_inj : Injective T := fun a b hab ↦ by
    have hsub : (a - b).1 • p₀ + (a - b).2.1 • ν₀ + L (a - b).2.2 = 0 := by
      change T (a - b) = 0; rw [map_sub, hab, sub_self]
    have ha : (a - b).1 = 0 := by
      have h := congrArg (TauCeti.lorentzForm p₀) hsub
      simp only [map_add, map_smul, map_zero, lorentzForm_self_neg_one hp₀, hpν, hLp,
        smul_eq_mul, mul_zero, add_zero] at h; linarith
    have hb : (a - b).2.1 = 0 := by
      have h := congrArg (TauCeti.lorentzForm ν₀) hsub
      simp only [map_add, map_smul, map_zero, TauCeti.lorentzForm_comm ν₀ p₀, hpν, hν₀,
        TauCeti.lorentzForm_comm ν₀ (L _), hLν, smul_eq_mul, mul_zero, zero_add, add_zero,
        mul_one] at h; exact h
    have hc : (a - b).2.2 = 0 := by
      rw [ha, hb, zero_smul, zero_smul, add_zero, zero_add] at hsub
      exact hL_inj (hsub.trans (map_zero L).symm)
    exact sub_eq_zero.mp (Prod.ext ha (Prod.ext hb hc))
  have hdim : Module.finrank ℝ Dom = Module.finrank ℝ (DeSitterAmbient n) := by
    change Module.finrank ℝ (ℝ × ℝ × EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1)))
    simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega
  obtain ⟨⟨a, b, v⟩, hw_eq⟩ := (LinearEquiv.ofInjectiveOfFinrankEq T hT_inj hdim).surjective w
  change a • p₀ + b • ν₀ + L v = w at hw_eq
  have ha0 : a = 0 := by
    have h := congrArg (TauCeti.lorentzForm p₀) hw_eq
    simp only [map_add, map_smul, lorentzForm_self_neg_one hp₀, hpν, hLp, smul_eq_mul,
      mul_zero, add_zero, TauCeti.lorentzForm_comm p₀ w, hwp] at h; linarith
  have hLv0 : TauCeti.lorentzForm (L v) (L v) = 0 := by
    have h := congrArg (TauCeti.lorentzForm (L v)) hw_eq
    simp only [map_add, map_smul, TauCeti.lorentzForm_comm (L v) p₀, hLp, hLν, smul_eq_mul,
      mul_zero, add_zero, zero_add, hwL] at h; exact h
  have hv0 : L v = 0 := by_contra fun hne ↦ (lorentzForm_pos_of_orth_hyp hp₀ (hLp v) hne).ne' hLv0
  have hwb : w = b • ν₀ := by rw [← hw_eq, ha0, hv0, zero_smul, zero_add, add_zero]
  have hbsq : b ^ 2 = 1 := by
    rw [hwb, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hν₀, mul_one] at hw1
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hbsq.trans (one_pow 2).symm) with rfl | rfl
  · exact Or.inl (by simp [hwb])
  · exact Or.inr (by simp [hwb])

/-- A continuous linear map `L : ℝ^n → ℝ^{n+1, 1}` with nonzero Lorentzian Gram determinant is
injective. -/
theorem injective_of_lorentzGramDet_ne_zero {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] DeSitterAmbient n} (hdet : lorentzGramDet L ≠ 0) :
    Injective L := fun u v huv ↦ by
  suffices h0 : ∀ w : EuclideanSpace ℝ (Fin n), L w = 0 → w = 0 from
    sub_eq_zero.mp (h0 (u - v) (by rw [map_sub, huv, sub_self]))
  intro w hw; let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hbi : ∀ k : Fin n, b k = EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
    ext j; simp [b, EuclideanSpace.basisFun_apply]
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦
    TauCeti.lorentzForm (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1))
  have hG_mul : G *ᵥ (fun j ↦ (b.repr w) j) = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Pi.zero_apply]
    have hsum : ∑ j : Fin n, (b.repr w) j • EuclideanSpace.single j (1 : ℝ) = w := by
      simpa only [hbi] using b.sum_repr w
    have hl : TauCeti.lorentzForm (L (EuclideanSpace.single i 1)) (L w) = 0 := by
      rw [hw, map_zero]
    conv_rhs => rw [← hl, ← hsum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, smul_eq_mul]; ring
  have hw0 := Matrix.eq_zero_of_mulVec_eq_zero (by rwa [← lorentzGramDet_def]) hG_mul
  exact b.repr.injective (by ext j; exact congrFun hw0 j)

private lemma lorentzGramDet_ne_zero_of_injective_orth {n : ℕ} {p₀ : DeSitterAmbient n}
    (hp₀ : p₀ ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] DeSitterAmbient n} (hL_inj : Injective L)
    (hLp : ∀ v, TauCeti.lorentzForm p₀ (L v) = 0) : lorentzGramDet L ≠ 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hbi : ∀ k : Fin n, b k = EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
    ext j; simp [b, EuclideanSpace.basisFun_apply]
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦
    TauCeti.lorentzForm (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1))
  rw [lorentzGramDet_def]; change G.det ≠ 0; intro hdet0
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let v : EuclideanSpace ℝ (Fin n) := ∑ j : Fin n, c j • b j
  have hv_ne : v ≠ 0 := fun hv0 ↦ hc_ne (funext fun i ↦ by
    have hi : ⟪b i, v⟫ = 0 := by rw [hv0, inner_zero_right]
    rw [show ⟪b i, v⟫ = c i by
      simp only [v, inner_sum, real_inner_smul_right]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [b.orthonormal.2 hji.symm, mul_zero])
        (fun hi' ↦ absurd (Finset.mem_univ i) hi'), real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one]] at hi
    exact hi)
  have hLv_lor : TauCeti.lorentzForm (L v) (L v) = 0 := by
    have h1 : ∀ i : Fin n, TauCeti.lorentzForm (L (b i)) (L v) = 0 := fun i ↦ by
      have hi := congrFun hc_mul i
      simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Pi.zero_apply] at hi
      simpa only [v, hbi, map_sum, map_smul, smul_eq_mul, mul_comm] using hi
    simp only [v, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hcomm : ∑ j : Fin n, c j * TauCeti.lorentzForm (L (b j)) (L (b i)) =
          TauCeti.lorentzForm (L (b i)) (L v) := by
        simp only [v, map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [TauCeti.lorentzForm_comm]
      rw [hcomm, h1 i, mul_zero]
  exact (lorentzForm_pos_of_orth_hyp hp₀ (hLp v)
    (fun h0 ↦ hv_ne (hL_inj (h0.trans (map_zero L).symm)))).ne' hLv_lor

private lemma continuous_lorentzForm_pair {n : ℕ} {X : Type*} [TopologicalSpace X]
    {u v : X → DeSitterAmbient n} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ TauCeti.lorentzForm (u x) (v x)) := by
  simp_rw [TauCeti.lorentzForm_apply]; exact (hu.snd.inner hv.snd).sub (hu.fst.mul hv.fst)

private lemma continuousAt_lorentzForm_pair {n : ℕ} {X : Type*} [TopologicalSpace X]
    {u v : X → DeSitterAmbient n} {x₀ : X} (hu : ContinuousAt u x₀) (hv : ContinuousAt v x₀) :
    ContinuousAt (fun x ↦ TauCeti.lorentzForm (u x) (v x)) x₀ := by
  simp_rw [TauCeti.lorentzForm_apply]; exact (hu.snd.inner hv.snd).sub (hu.fst.mul hv.fst)

private lemma contDiffAt_lorentzForm_pair {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u v : V → DeSitterAmbient n} {x₀ : V}
    (hu : ContDiffAt ℝ ⊤ u x₀) (hv : ContDiffAt ℝ ⊤ v x₀) :
    ContDiffAt ℝ ⊤ (fun x ↦ TauCeti.lorentzForm (u x) (v x)) x₀ := by
  simp_rw [TauCeti.lorentzForm_apply]
  exact ((contDiffAt_snd.comp x₀ hu).inner ℝ (contDiffAt_snd.comp x₀ hv)).sub
    ((contDiffAt_fst.comp x₀ hu).mul (contDiffAt_fst.comp x₀ hv))

/-- Continuity of the Lorentzian Gram determinant `lorentzGramDet` on continuous linear maps
`ℝ^n → ℝ^{n+1, 1}`. -/
theorem continuous_lorentzGramDet (n : ℕ) : Continuous (lorentzGramDet (n := n)) := by
  classical
  have hfun : (lorentzGramDet (n := n)) = fun L ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n,
        TauCeti.lorentzForm (L (EuclideanSpace.single (σ i) 1))
          (L (EuclideanSpace.single i 1)) := by
    ext L; rw [lorentzGramDet_def, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun σ s hσ ih ↦ ?_
  simp only [Finset.sum_insert hσ]; refine (continuous_const.mul ?_).add ih
  refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun i t hi iht ↦ ?_
  simp only [Finset.prod_insert hi]
  exact (continuous_lorentzForm_pair
    (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single (σ i) (1 : ℝ))).continuous
    (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ))).continuous).mul iht

private lemma hyp_homeomorphEuclidean_symm_snd {n : ℕ} (p : HypAmbient n) :
    (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm
      (p.toHyperboloid : DeSitterAmbient n).2 = p := by
  rw [← HyperbolicSpace.homeomorphEuclidean_apply p, Homeomorph.symm_apply_apply]

private lemma tubular_scale_eq_one {n : ℕ} {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    {y : EuclideanSpace ℝ (Fin n)} {s t : ℝ} {m : DeSitterAmbient n}
    (hm : m ∈ TauCeti.hyperboloid (EuclideanAmbient n)) (ht : 0 < t)
    (hφ : φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n))
    (hν : TauCeti.lorentzForm (ν y) (ν y) = 1) (hφν : TauCeti.lorentzForm (φ y) (ν y) = 0)
    (hΦ : t • (Real.cosh s • φ y + Real.sinh s • ν y) = m) : t = 1 := by
  have hlor_c : TauCeti.lorentzForm (Real.cosh s • φ y + Real.sinh s • ν y)
      (Real.cosh s • φ y + Real.sinh s • ν y) = -1 := by
    rw [lorentzForm_lin_comb_sq (lorentzForm_self_neg_one hφ) hν hφν]
    linarith [Real.cosh_sq_sub_sinh_sq s]
  have h := congrArg (fun u ↦ TauCeti.lorentzForm u u) hΦ
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hlor_c,
    lorentzForm_self_neg_one hm] at h; nlinarith

/-- Smooth tubular neighborhood coordinates `(y, s, t) ↦ t • (cosh s • φ y + sinh s • ν y)`
around a smooth boundary chart `(φ, ν)` of `K ⊂ ℍ^{n+1}` at `p`. -/
theorem exists_hypChart_tubular_frontier {n : ℕ} {K : Set (HypAmbient n)}
    {p : HypAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hc : IsHypBoundaryChart K p φ ν) :
    let Dom := (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ
    ∃ (r δ : ℝ) (U : Set (HypAmbient n)) (Ψ : DeSitterAmbient n → Dom),
      0 < r ∧ 0 < δ ∧ φ 0 = (p.toHyperboloid : DeSitterAmbient n) ∧
      ContDiffOn ℝ ⊤ φ (Metric.ball 0 r) ∧ ContDiffOn ℝ ⊤ ν (Metric.ball 0 r) ∧
      (∀ v w, TauCeti.lorentzForm (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) = ⟪v, w⟫) ∧
      (∀ x ∈ U, ∃! q ∈ Metric.ball 0 r ×ˢ Ioo (-δ) δ,
        (x.toHyperboloid : DeSitterAmbient n) = Real.cosh q.2 • φ q.1 + Real.sinh q.2 • ν q.1) ∧
      (∀ y ∈ Metric.ball 0 r, ∀ s ∈ Ioo (-δ) δ, ∀ x : HypAmbient n,
        (x.toHyperboloid : DeSitterAmbient n) = Real.cosh s • φ y + Real.sinh s • ν y →
          x ∈ U ∧ (x ∈ K ↔ s ≤ 0)) ∧
      (∀ y ∈ Metric.ball 0 r, ∀ h : φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n),
        hypOfMem (φ y) h ∈ frontier K) ∧
      ContDiffAt ℝ ⊤ Ψ (p.toHyperboloid : DeSitterAmbient n) ∧
      Ψ (p.toHyperboloid : DeSitterAmbient n) = ((0, 0), 1) ∧
      (∀ v : DeSitterAmbient n,
        (fderiv ℝ Ψ (p.toHyperboloid : DeSitterAmbient n) v).1.2 = TauCeti.lorentzForm v (ν 0)) ∧
      (∀ᶠ x in 𝓝 p, x ∈ frontier K →
        (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1 ∈ Metric.ball 0 r ∧
        (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.2 = 0 ∧
        (x.toHyperboloid : DeSitterAmbient n) =
          φ (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1) ∧
      (∀ y ∈ Metric.ball 0 r, φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧
        TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (φ y) (ν y) = 0 ∧
        ∀ v, TauCeti.lorentzForm (fderiv ℝ φ y v) (ν y) = 0) := by
  intro Dom
  rcases hc with ⟨r, hr, δ, hδ, U, _, _, hφ0, hφd, hνd, hunit, hIso, huniq, hmem⟩
  have hfr_pt : ∀ y ∈ Metric.ball 0 r, ∀ h : φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n),
      hypOfMem (φ y) h ∈ frontier K := fun y hy hmem_y ↦ by
    have hK : hypOfMem (φ y) hmem_y ∈ K :=
      (hmem y hy 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ (hypOfMem (φ y) hmem_y) (by
        rw [coe_toHyperboloid_hypOfMem, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
          add_zero])).2.mpr le_rfl
    let γ : ℝ → HypAmbient n := fun s ↦ hypOfMem (Real.cosh s • φ y + Real.sinh s • ν y)
      (mem_hyperboloid_cosh_sinh_aux (hunit y hy).1 (hunit y hy).2.1 (hunit y hy).2.2.1 s)
    have hγ_cont : Continuous γ :=
      (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).isInducing.continuous_iff.mpr <| by
        rw [show (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)) ∘ γ =
            fun s ↦ (Real.cosh s • φ y + Real.sinh s • ν y).2 from funext fun s ↦ by
          simp only [Function.comp_apply, HyperbolicSpace.homeomorphEuclidean_apply, γ,
            coe_toHyperboloid_hypOfMem]]
        exact ((Real.continuous_cosh.smul continuous_const).add
          (Real.continuous_sinh.smul continuous_const)).snd
    have hγ0 : γ 0 = hypOfMem (φ y) hmem_y := hypAmbient_ext_toHyperboloid (by
      rw [coe_toHyperboloid_hypOfMem, coe_toHyperboloid_hypOfMem, Real.cosh_zero, Real.sinh_zero,
        one_smul, zero_smul, add_zero])
    have hc_clos : hypOfMem (φ y) hmem_y ∈ closure Kᶜ := mem_closure_iff_nhds.mpr fun V hV ↦ by
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ V :=
        nhdsWithin_le_nhds (hγ_cont.continuousAt.eventually (hγ0.symm ▸ hV))
      have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ Kᶜ :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun s hs hmem_s ↦ not_le_of_gt hs.1 <|
          (hmem y hy s ⟨(neg_lt_zero.mpr hδ).trans hs.1, hs.2⟩ (γ s)
            (coe_toHyperboloid_hypOfMem _)).2.mp hmem_s
      obtain ⟨s, hsV, hsK⟩ := (h1.and h2).exists; exact ⟨γ s, hsV, hsK⟩
    rw [closure_compl] at hc_clos; exact ⟨subset_closure hK, hc_clos⟩
  let a₀ : Dom := ((0, 0), 1)
  let Φ : Dom → DeSitterAmbient n :=
    fun q ↦ q.2 • (Real.cosh q.1.2 • φ q.1.1 + Real.sinh q.1.2 • ν q.1.1)
  have hφ_cd := hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hν_cd := hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hΦ_cd : ContDiffAt ℝ ⊤ Φ a₀ := contDiffAt_snd.smul
    (((Real.contDiff_cosh.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)).smul
      (hφ_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst))).add
      ((Real.contDiff_sinh.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)).smul
        (hν_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst))))
  let π11 : Dom →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π12 : Dom →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π2 : Dom →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ
  let DΦ_lin : Dom →L[ℝ] DeSitterAmbient n :=
    (fderiv ℝ φ 0).comp π11 + π12.smulRight (ν 0) + π2.smulRight (φ 0)
  have hΦ_deriv : HasFDerivAt Φ DΦ_lin a₀ := by
    refine (π2.hasFDerivAt.smul
      ((((Real.hasDerivAt_cosh (0 : ℝ)).comp_hasFDerivAt a₀ π12.hasFDerivAt).smul
        ((hφ_cd.differentiableAt (by simp)).hasFDerivAt.comp a₀ π11.hasFDerivAt)).add
        (((Real.hasDerivAt_sinh (0 : ℝ)).comp_hasFDerivAt a₀ π12.hasFDerivAt).smul
          ((hν_cd.differentiableAt (by simp)).hasFDerivAt.comp a₀ π11.hasFDerivAt)))).congr_fderiv
      (ContinuousLinearMap.ext fun dq ↦ ?_)
    change (1 : ℝ) • (Real.cosh 0 • fderiv ℝ φ 0 dq.1.1 + (Real.sinh 0 * dq.1.2) • φ 0 +
        (Real.sinh 0 • fderiv ℝ ν 0 dq.1.1 + (Real.cosh 0 * dq.1.2) • ν 0)) +
      dq.2 • (Real.cosh 0 • φ 0 + Real.sinh 0 • ν 0) =
      fderiv ℝ φ 0 dq.1.1 + dq.1.2 • ν 0 + dq.2 • φ 0
    simp [Real.cosh_zero, Real.sinh_zero]
  have hu0 := hunit 0 (Metric.mem_ball_self hr)
  have hφ0_orth := lorentzForm_fderiv_self_zero (hφ_cd.differentiableAt (by simp))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr)
      fun y hy ↦ lorentzForm_self_neg_one (hunit y hy).1)
  have hDΦ_inj : Injective DΦ_lin := fun q₁ q₂ hq ↦ by
    have hdq_eq : fderiv ℝ φ 0 (q₁ - q₂).1.1 + (q₁ - q₂).1.2 • ν 0 + (q₁ - q₂).2 • φ 0 = 0 := by
      change DΦ_lin (q₁ - q₂) = 0; rw [map_sub, hq, sub_self]
    have h1 : (q₁ - q₂).2 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (φ 0)) hdq_eq
      simp only [map_add, map_smul, map_zero, hφ0_orth, hu0.2.2.1,
        lorentzForm_self_neg_one hu0.1, smul_eq_mul, mul_zero, add_zero, zero_add] at h; linarith
    have h2 : (q₁ - q₂).1.2 = 0 := by
      have h := congrArg (TauCeti.lorentzForm (ν 0)) hdq_eq
      simp only [map_add, map_smul, map_zero, TauCeti.lorentzForm_comm (ν 0) (fderiv ℝ φ 0 _),
        hu0.2.2.2, hu0.2.1, TauCeti.lorentzForm_comm (ν 0) (φ 0), hu0.2.2.1, smul_eq_mul,
        mul_zero, zero_add, add_zero, mul_one] at h; exact h
    have h3 : (q₁ - q₂).1.1 = 0 := by
      rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hdq_eq
      exact inner_self_eq_zero.mp (by rw [← hIso, hdq_eq, map_zero])
    exact sub_eq_zero.mp (Prod.ext (Prod.ext h3 h2) h1)
  have hdim_eq : Module.finrank ℝ Dom = Module.finrank ℝ (DeSitterAmbient n) := by
    change Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) =
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1)))
    simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega
  let DΦ : Dom ≃L[ℝ] DeSitterAmbient n :=
    (LinearEquiv.ofInjectiveOfFinrankEq DΦ_lin.toLinearMap hDΦ_inj hdim_eq).toContinuousLinearEquiv
  have hΦ_hasDeriv : HasFDerivAt Φ (DΦ : Dom →L[ℝ] DeSitterAmbient n) a₀ := hΦ_deriv
  let Ψ := hΦ_cd.localInverse hΦ_hasDeriv (by simp)
  have hΦa0 : Φ a₀ = (p.toHyperboloid : DeSitterAmbient n) := by
    simp [Φ, a₀, Real.cosh_zero, Real.sinh_zero, hφ0]
  have hΨ_cd : ContDiffAt ℝ ⊤ Ψ (p.toHyperboloid : DeSitterAmbient n) := by
    rw [← hΦa0]; exact hΦ_cd.to_localInverse hΦ_hasDeriv (by simp)
  have hΨ_right : ∀ᶠ m in 𝓝 (p.toHyperboloid : DeSitterAmbient n), Φ (Ψ m) = m := by
    rw [← hΦa0]; exact (hΦ_cd.hasStrictFDerivAt hΦ_hasDeriv (by simp)).eventually_right_inverse
  have hΨ_left := (hΦ_cd.hasStrictFDerivAt hΦ_hasDeriv (by simp)).eventually_left_inverse
  have hΨ_p : Ψ (p.toHyperboloid : DeSitterAmbient n) = a₀ := by
    rw [← hΦa0]; exact hΨ_left.self_of_nhds
  have hΨ_fderiv : fderiv ℝ Ψ (p.toHyperboloid : DeSitterAmbient n) =
      (DΦ.symm : DeSitterAmbient n →L[ℝ] Dom) := by
    have heq := ((show HasFDerivAt Ψ (fderiv ℝ Ψ (Φ a₀)) (Φ a₀) by
      rw [hΦa0]; exact (hΨ_cd.differentiableAt (by simp)).hasFDerivAt).comp a₀ hΦ_hasDeriv).unique
      ((hasFDerivAt_id a₀).congr_of_eventuallyEq hΨ_left)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := congrArg (fun L : Dom →L[ℝ] Dom ↦ L (DΦ.symm v)) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hΦa0] at h1
    simpa [DΦ.apply_symm_apply] using h1
  have hΨ_ev_all : ∀ᶠ m in 𝓝 (p.toHyperboloid : DeSitterAmbient n), ContinuousAt Ψ m ∧
      ∀ hm : m ∈ TauCeti.hyperboloid (EuclideanAmbient n),
        (Ψ m).1.1 ∈ Metric.ball 0 r ∧ (Ψ m).1.2 ∈ Ioo (-δ) δ ∧
        m = Real.cosh (Ψ m).1.2 • φ (Ψ m).1.1 + Real.sinh (Ψ m).1.2 • ν (Ψ m).1.1 ∧
        (hypOfMem m hm ∈ K ↔ (Ψ m).1.2 ≤ 0) := by
    have ha := (continuousAt_fst.comp (continuousAt_fst.comp hΨ_cd.continuousAt)).eventually
      (by change Metric.ball 0 r ∈ 𝓝 (Ψ _).1.1; rw [hΨ_p]; exact Metric.ball_mem_nhds 0 hr)
    have hb := (continuousAt_snd.comp (continuousAt_fst.comp hΨ_cd.continuousAt)).eventually
      (by change Ioo (-δ) δ ∈ 𝓝 (Ψ _).1.2; rw [hΨ_p]; exact Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
    have hc' := (continuousAt_snd.comp hΨ_cd.continuousAt).eventually
      (by change {t : ℝ | 0 < t} ∈ 𝓝 (Ψ _).2; rw [hΨ_p]; exact lt_mem_nhds zero_lt_one)
    have hcont_ev : ∀ᶠ m in 𝓝 (p.toHyperboloid : DeSitterAmbient n), ContinuousAt Ψ m :=
      ((hΨ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).eventually (by simp)).mono
        fun _ h ↦ h.continuousAt
    filter_upwards [hcont_ev, ha, hb, hc', hΨ_right] with m hm_cont hy hs hτpos hΦeq
    refine ⟨hm_cont, fun hm ↦ ?_⟩
    have hpr := hunit (Ψ m).1.1 hy
    have hτ1 : (Ψ m).2 = 1 := tubular_scale_eq_one hm hτpos hpr.1 hpr.2.1 hpr.2.2.1 hΦeq
    have hmeq : m = Real.cosh (Ψ m).1.2 • φ (Ψ m).1.1 + Real.sinh (Ψ m).1.2 • ν (Ψ m).1.1 := by
      have h := hΦeq.symm; dsimp only [Φ] at h; rwa [hτ1, one_smul] at h
    exact ⟨hy, hs, hmeq, (hmem (Ψ m).1.1 hy (Ψ m).1.2 hs (hypOfMem m hm)
      ((coe_toHyperboloid_hypOfMem hm).trans hmeq)).2⟩
  obtain ⟨B, hB_nhds, hB_sub⟩ := eventually_iff_exists_mem.mp hΨ_ev_all
  obtain ⟨O, hO_sub, hO_open, hp_O⟩ := _root_.mem_nhds_iff.mp hB_nhds
  have hcontH := HyperbolicSpace.continuous_coe_toHyperboloid (n + 1) (-1)
  let W : Set (HypAmbient n) := {x | (x.toHyperboloid : DeSitterAmbient n) ∈ O}
  have hW_open : IsOpen W := hO_open.preimage hcontH
  have hW_mem : ∀ x ∈ W, (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1 ∈ Metric.ball 0 r ∧
      (x.toHyperboloid : DeSitterAmbient n) =
        Real.cosh (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.2 •
          φ (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1 +
        Real.sinh (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.2 •
          ν (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1 ∧
      (x ∈ K ↔ (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.2 ≤ 0) := fun x hx ↦ by
    obtain ⟨_, hprop⟩ := hB_sub (x.toHyperboloid : DeSitterAmbient n) (hO_sub hx)
    obtain ⟨hy, _, hmeq, hKiff⟩ := hprop x.toHyperboloid.2
    rw [show hypOfMem (x.toHyperboloid : DeSitterAmbient n) x.toHyperboloid.2 = x from
      hypAmbient_ext_toHyperboloid (coe_toHyperboloid_hypOfMem _)] at hKiff
    exact ⟨hy, hmeq, hKiff⟩
  refine ⟨r, δ, U, Ψ, hr, hδ, hφ0, hφd, hνd, hIso, huniq, hmem, hfr_pt, hΨ_cd, hΨ_p,
    fun v ↦ ?_, ?_, hunit⟩
  · rw [hΨ_fderiv]
    have h := congrArg (fun u ↦ TauCeti.lorentzForm u (ν 0)) (DΦ.apply_symm_apply v)
    change TauCeti.lorentzForm (fderiv ℝ φ 0 (DΦ.symm v).1.1 +
        (DΦ.symm v).1.2 • ν 0 + (DΦ.symm v).2 • φ 0) (ν 0) = _ at h
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu0.2.2.2, hu0.2.1,
      hu0.2.2.1, mul_zero, zero_add, add_zero, mul_one] at h; exact h
  · refine Filter.eventually_of_mem (hW_open.mem_nhds hp_O) fun x hxW hxfr ↦ ?_
    obtain ⟨hy, hmeq, _⟩ := hW_mem x hxW
    have hs_cont : ContinuousAt (fun z : HypAmbient n ↦
        (Ψ (z.toHyperboloid : DeSitterAmbient n)).1.2) x :=
      (continuousAt_snd.comp continuousAt_fst).comp
        (ContinuousAt.comp (g := Ψ)
          (f := fun z : HypAmbient n ↦ (z.toHyperboloid : DeSitterAmbient n))
          (hB_sub (x.toHyperboloid : DeSitterAmbient n) (hO_sub hxW)).1 hcontH.continuousAt)
    have hs0 : (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.2 = 0 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hxfr.2 (mem_interior_iff_mem_nhds.mpr <| by
          filter_upwards [hW_open.mem_nhds hxW,
            hs_cont.eventually (Iio_mem_nhds hlt)] with z hzW hzs
          exact (hW_mem z hzW).2.2.mpr (le_of_lt hzs))
      · refine (mem_closure_iff_nhds.not.mpr ?_) hxfr.1; push Not
        refine ⟨W ∩ {z | 0 < (Ψ (z.toHyperboloid : DeSitterAmbient n)).1.2},
          Filter.inter_mem (hW_open.mem_nhds hxW) (hs_cont.eventually (Ioi_mem_nhds hgt)), ?_⟩
        ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro ⟨hzW, hzs⟩ hzK; exact not_le_of_gt hzs ((hW_mem z hzW).2.2.mp hzK)
    rw [hs0, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero] at hmeq
    exact ⟨hy, hs0, hmeq⟩

private lemma exists_frontier_lorentzForm_neg {n : ℕ} {K : Set (HypAmbient n)}
    (hK : IsSmoothHypDomain K) {q : HypAmbient n} (hq : q ∈ frontier K) :
    ∃ q₁ ∈ frontier K,
      TauCeti.lorentzForm (q₁.toHyperboloid : DeSitterAmbient n) (hypUnitNormal K q) < 0 := by
  obtain ⟨φ, ν, hc⟩ := hK.2.2 q hq; rw [hypUnitNormal_eq_of_isHypBoundaryChart hc]
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, _, _, hunit, _, _, hmem⟩
  have hu0 := hunit 0 (Metric.mem_ball_self hr)
  let γ : ℝ → HypAmbient n := fun s ↦ hypOfMem (Real.cosh (-s) • φ 0 + Real.sinh (-s) • ν 0)
    (mem_hyperboloid_cosh_sinh_aux hu0.1 hu0.2.1 hu0.2.2.1 (-s))
  have hγ_cont : Continuous γ :=
    (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).isInducing.continuous_iff.mpr <| by
      rw [show (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)) ∘ γ =
          fun s ↦ (Real.cosh (-s) • φ 0 + Real.sinh (-s) • ν 0).2 from funext fun s ↦ by
        simp only [Function.comp_apply, HyperbolicSpace.homeomorphEuclidean_apply, γ,
          coe_toHyperboloid_hypOfMem]]
      exact (((Real.continuous_cosh.comp continuous_neg).smul continuous_const).add
        ((Real.continuous_sinh.comp continuous_neg).smul continuous_const)).snd
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ γ s ∈ K}
  have hδ2_mem : δ / 2 ∈ S := ⟨(half_pos hδ).le,
    ((hmem 0 (Metric.mem_ball_self hr) (-(δ / 2)) ⟨by linarith, by linarith⟩ (γ (δ / 2))
      (coe_toHyperboloid_hypOfMem _)).2).mpr (by linarith)⟩
  obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall q |>.mp hK.1.isBounded
  have hS_bdd : BddAbove S := ⟨max R 0, fun s hs ↦ by
    have hd_le : dist (γ s) q ≤ R := mem_closedBall.mp (hR_sub hs.2)
    have hch := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0) q (γ s)
    simp only [neg_neg, Real.sqrt_one, one_mul] at hch
    have hlor : TauCeti.lorentzForm (q.toHyperboloid : DeSitterAmbient n) (γ s).toHyperboloid =
        -Real.cosh s := by
      rw [coe_toHyperboloid_hypOfMem, ← hφ0, map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, lorentzForm_self_neg_one hu0.1, hu0.2.2.1, Real.cosh_neg]; ring
    rw [hlor, neg_neg] at hch
    have hds : dist q (γ s) = s := by
      have h1 := Real.cosh_le_cosh.mp hch.le; have h2 := Real.cosh_le_cosh.mp hch.symm.le
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hs.1] at h1 h2; exact le_antisymm h1 h2
    rw [dist_comm] at hd_le; exact (hds ▸ hd_le).trans (le_max_left R 0)⟩
  set smax := sSup S
  have hsmax_pos : 0 < smax := (half_pos hδ).trans_le (le_csSup hS_bdd hδ2_mem)
  have hsmax_mem : smax ∈ S :=
    (isClosed_Ici.inter (hK.1.isClosed.preimage hγ_cont)).csSup_mem ⟨δ / 2, hδ2_mem⟩ hS_bdd
  have hq₁_fr : γ smax ∈ frontier K := by
    have hc_clos : γ smax ∈ closure Kᶜ := mem_closure_iff_nhds.mpr fun V hV ↦ by
      have h1 : ∀ᶠ s in 𝓝[>] smax, γ s ∈ V :=
        nhdsWithin_le_nhds (hγ_cont.continuousAt.eventually hV)
      obtain ⟨s, hsV, hgt⟩ := (h1.and (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] smax, smax < s)).exists
      exact ⟨γ s, hsV, fun hK_s ↦ not_le_of_gt hgt
        (le_csSup hS_bdd ⟨(hsmax_pos.trans hgt).le, hK_s⟩)⟩
    rw [closure_compl] at hc_clos; exact ⟨subset_closure hsmax_mem.2, hc_clos⟩
  refine ⟨γ smax, hq₁_fr, ?_⟩
  rw [coe_toHyperboloid_hypOfMem, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, hu0.2.2.1, hu0.2.1, Real.sinh_neg]
  linarith [Real.sinh_pos_iff.mpr hsmax_pos]

private def unitSphereMk {n : ℕ} {x : EuclideanAmbient n} (hx : x ≠ 0) :
    Metric.sphere (0 : EuclideanAmbient n) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

/-! ### 1. The Spherical Gauss Map `gaussSphereMap` -/

/-- The spherical Gauss map `gaussSphereMap K p ∈ S^n` sending a smooth boundary point
`p ∈ frontier K` of `K ⊂ ℍ^{n+1}` to the normalized spatial component of its outward unit
normal `hypUnitNormal K p` (totalized to a fixed unit vector when `(hypUnitNormal K p).2 = 0`). -/
def gaussSphereMap {n : ℕ} (K : Set (HypAmbient n)) (p : HypAmbient n) :
    Metric.sphere (0 : EuclideanAmbient n) 1 :=
  if h : (hypUnitNormal K p).2 = 0 then
    ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℝ) 0,
      mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0)⟩
  else unitSphereMk h

theorem coe_gaussSphereMap_of_ne {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    (hne : (hypUnitNormal K p).2 ≠ 0) :
    (gaussSphereMap K p : EuclideanAmbient n) =
      ‖(hypUnitNormal K p).2‖⁻¹ • (hypUnitNormal K p).2 := by
  simp [gaussSphereMap, unitSphereMk, hne]

/-- At any smooth boundary point of `K ⊂ ℍ^{n+1}`, the spatial component of `hypUnitNormal K p`
is nonzero. -/
theorem hypUnitNormal_snd_ne_zero_of_chart {n : ℕ} {K : Set (HypAmbient n)} {p : HypAmbient n}
    (h : ∃ φ ν, IsHypBoundaryChart K p φ ν) : (hypUnitNormal K p).2 ≠ 0 := by
  have hlor := lorentzForm_hypUnitNormal_self K p h; intro h0
  rw [TauCeti.lorentzForm_apply, h0, inner_zero_left, zero_sub] at hlor
  nlinarith [sq_nonneg (hypUnitNormal K p).1]

/-- When `hypUnitNormal K p` is given in warped de Sitter coordinates by `deSitterCoordPt r θ`,
the spherical Gauss map `gaussSphereMap K p` recovers `θ`. -/
theorem gaussSphereMap_eq_of_deSitterCoordPt {n : ℕ} {K : Set (HypAmbient n)}
    {p : HypAmbient n} {r : ℝ} {θ : Metric.sphere (0 : EuclideanAmbient n) 1}
    (h : deSitterCoordPt r θ = hypUnitNormal K p) : gaussSphereMap K p = θ := by
  have hsnd : (hypUnitNormal K p).2 = Real.cosh r • (θ : EuclideanAmbient n) := by
    rw [← h, deSitterCoordPt_def]
  have hnorm : ‖(hypUnitNormal K p).2‖ = Real.cosh r := by
    rw [hsnd, norm_smul, Real.norm_of_nonneg (Real.cosh_pos r).le,
      norm_eq_of_mem_sphere θ, mul_one]
  have hne : (hypUnitNormal K p).2 ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]; exact (Real.cosh_pos r).ne'
  exact Subtype.ext (by
    rw [coe_gaussSphereMap_of_ne hne, hnorm, hsnd, smul_smul,
      inv_mul_cancel₀ (Real.cosh_pos r).ne', one_smul])

/-- Points outside `frontier K` admit no smooth hyperbolic boundary chart of `K`. -/
theorem not_exists_chart_of_notMem_frontier {n : ℕ} {K : Set (HypAmbient n)}
    {p : HypAmbient n} (hp : p ∉ frontier K) : ¬ ∃ φ ν, IsHypBoundaryChart K p φ ν := by
  rintro ⟨φ, ν, hc⟩
  obtain ⟨r, _, _, _, hr, _, hφ0, _, _, _, _, _, hfr, _, _, _, _, hunit⟩ :=
    exists_hypChart_tubular_frontier hc
  have h0 := hfr 0 (Metric.mem_ball_self hr) (hunit 0 (Metric.mem_ball_self hr)).1
  exact hp (by rwa [show hypOfMem (φ 0) _ = p from
    hypAmbient_ext_toHyperboloid ((coe_toHyperboloid_hypOfMem _).trans hφ0)] at h0)

/-- When `(hypUnitNormal K p).2 = 0`, `gaussSphereMap K p` takes its totalized default value. -/
theorem gaussSphereMap_eq_default_of_snd_zero {n : ℕ} {K : Set (HypAmbient n)}
    {p : HypAmbient n} (h0 : (hypUnitNormal K p).2 = 0) :
    gaussSphereMap K p = ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℝ) 0,
      mem_sphere_zero_iff_norm.mpr
        ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0)⟩ := by
  rw [gaussSphereMap, dite_eq_left h0]

/-! ### 2. Smooth Local Lorentz Normal Field along a Smooth Hyperbolic Family -/

/-- Along a smooth 1-parameter family of strictly convex hyperbolic domains satisfying the
supporting-hyperplane property, the outward unit normal admits a smooth local extension
`N : ℝ × EuclideanSpace ℝ (Fin n) → DeSitterAmbient n` around `(t, 0)` in chart coordinates. -/
theorem smoothLorentzNormalField_of_family {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (HypAmbient n)} {X : ℝ → DeSitterAmbient n → DeSitterAmbient n}
    (hfam : IsSmoothHypFamily I t₀ K X) (hstrict : ∀ t ∈ I, IsHypStrictConvex (K t))
    (hsupp_n : ∀ t ∈ I, ∀ x ∈ K t, ∀ q ∈ frontier (K t),
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (hypUnitNormal (K t) q) ≤ 0)
    {t : ℝ} (ht : t ∈ I) {p₀ : HypAmbient n} (hp₀ : p₀ ∈ frontier (K t₀))
    {φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hc : IsHypBoundaryChart (K t₀) p₀ φ ν) :
    ∃ N : ℝ × EuclideanSpace ℝ (Fin n) → DeSitterAmbient n,
      ContDiffAt ℝ ⊤ N (t, 0) ∧
      ∀ᶠ q in 𝓝 ((t, 0) : ℝ × EuclideanSpace ℝ (Fin n)), q.1 ∈ I →
        ∃ p_q ∈ frontier (K q.1),
          (p_q.toHyperboloid : DeSitterAmbient n) = X q.1 (φ q.2) ∧
          N q = hypUnitNormal (K q.1) p_q := by
  rcases hfam with ⟨_, _, _, hbij, hXcd, hXinj⟩
  obtain ⟨r, _, _, _, hr, _, hφ0, hφd, _, _, _, _, hfr_chart, _, _, _, _, hunit⟩ :=
    exists_hypChart_tubular_frontier hc
  let G : ℝ × EuclideanSpace ℝ (Fin n) → DeSitterAmbient n := fun q ↦ X q.1 (φ q.2)
  have hG_cd : ContDiffAt ℝ ⊤ G (t, 0) :=
    (show ContDiffAt ℝ ⊤ (Function.uncurry X) (t, φ 0) by
      rw [hφ0]; exact hXcd t ht p₀ hp₀).comp (t, 0)
      (contDiffAt_fst.prodMk ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).comp (t, 0)
        contDiffAt_snd))
  let inrL : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))
  let dG : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] DeSitterAmbient n :=
    fun q ↦ (fderiv ℝ G q).comp inrL
  have hdG_cd : ContDiffAt ℝ ⊤ dG (t, 0) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (ℝ × EuclideanSpace ℝ (Fin n))
      (DeSitterAmbient n)).flip inrL).contDiff.contDiffAt.comp (t, 0)
      (hG_cd.fderiv_right (by simp : (⊤ : WithTop ℕ∞) + 1 ≤ ⊤))
  have hdG_eq : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × EuclideanSpace ℝ (Fin n)),
      dG q = fderiv ℝ (fun y ↦ X q.1 (φ y)) q.2 := by
    have hdiff_ev : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × EuclideanSpace ℝ (Fin n)), DifferentiableAt ℝ G q :=
      ((hG_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).eventually (by simp)).mono
        fun _ h ↦ h.differentiableAt (by simp)
    filter_upwards [hdiff_ev] with q hq
    exact ((HasFDerivAt.comp (g := G) (f := fun y ↦ (q.1, y)) q.2 hq.hasFDerivAt
      ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [dG, inrL])).fderiv.symm
  let wVec : ℝ × EuclideanSpace ℝ (Fin n) → Fin (n + 1) → DeSitterAmbient n :=
    fun q ↦ Fin.cons (G q) (fun j : Fin n ↦ dG q (EuclideanSpace.single j 1))
  let W : ℝ × EuclideanSpace ℝ (Fin n) → DeSitterAmbient n := fun q ↦ lorentzWedgeNormal (wVec q)
  have hW_cd : ContDiffAt ℝ ⊤ W (t, 0) :=
    (contDiff_lorentzWedgeNormal n).contDiffAt.comp (t, 0) (contDiffAt_pi.mpr fun i ↦
      Fin.cases hG_cd (fun j ↦ (ContinuousLinearMap.apply ℝ (DeSitterAmbient n)
        (EuclideanSpace.single j (1 : ℝ))).contDiff.contDiffAt.comp (t, 0) hdG_cd) i)
  have hpt_of_I : ∀ s ∈ I, ∀ y ∈ Metric.ball 0 r,
      ∃ p_q ∈ frontier (K s), (p_q.toHyperboloid : DeSitterAmbient n) = X s (φ y) :=
    fun s hs y hy ↦ (hbij s hs).1 ⟨hypOfMem (φ y) (hunit y hy).1,
      hfr_chart y hy (hunit y hy).1, coe_toHyperboloid_hypOfMem _⟩
  obtain ⟨q_t, hqt_fr, hqt_eq⟩ := hpt_of_I t ht 0 (Metric.mem_ball_self hr)
  have hdG_t0_inj : Injective (dG (t, 0)) := by
    rw [hdG_eq.self_of_nhds]; exact hXinj t ht p₀ hp₀ φ ν hc
  have hGt0_orth : ∀ v : EuclideanSpace ℝ (Fin n),
      TauCeti.lorentzForm (G (t, 0)) (dG (t, 0) v) = 0 := fun v ↦ by
    rw [hdG_eq.self_of_nhds]
    exact lorentzForm_fderiv_self_zero (φ := fun y ↦ X t (φ y))
      ((hG_cd.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy ↦ by
        obtain ⟨p_y, _, hpy⟩ := hpt_of_I t ht y hy
        rw [← hpy]; exact lorentzForm_self_neg_one p_y.toHyperboloid.2) v
  have hW_t0_pos : 0 < TauCeti.lorentzForm (W (t, 0)) (W (t, 0)) := by
    refine lorentzForm_lorentzWedgeNormal_pos (w := wVec (t, 0))
      (by change X t (φ 0) ∈ _; rw [← hqt_eq]; exact q_t.toHyperboloid.2)
      (fun j ↦ hGt0_orth (EuclideanSpace.single j 1)) ?_
    have hbi : ∀ j : Fin n, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j =
        EuclideanSpace.single j (1 : ℝ) := fun j ↦ by ext k; simp [EuclideanSpace.basisFun_apply]
    simpa only [Function.comp_def, hbi, wVec, Fin.cons_succ, ContinuousLinearMap.coe_coe] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent).map'
        (dG (t, 0)).toLinearMap (LinearMap.ker_eq_bot.mpr hdG_t0_inj)
  let N₀ : ℝ × EuclideanSpace ℝ (Fin n) → DeSitterAmbient n :=
    fun q ↦ (Real.sqrt (TauCeti.lorentzForm (W q) (W q)))⁻¹ • W q
  have hN₀_cd : ContDiffAt ℝ ⊤ N₀ (t, 0) :=
    (((contDiffAt_lorentzForm_pair hW_cd hW_cd).sqrt hW_t0_pos.ne').inv
      (Real.sqrt_pos.mpr hW_t0_pos).ne').smul hW_cd
  have hN₀_pm : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × EuclideanSpace ℝ (Fin n)), q.1 ∈ I →
      ∃ p_q ∈ frontier (K q.1), (p_q.toHyperboloid : DeSitterAmbient n) = X q.1 (φ q.2) ∧
        (N₀ q = hypUnitNormal (K q.1) p_q ∨ N₀ q = -hypUnitNormal (K q.1) p_q) := by
    have hW_pos_ev : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × EuclideanSpace ℝ (Fin n)),
        0 < TauCeti.lorentzForm (W q) (W q) :=
      (continuousAt_lorentzForm_pair hW_cd.continuousAt hW_cd.continuousAt).eventually
        (Ioi_mem_nhds hW_t0_pos)
    have hgram_ne_ev : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × EuclideanSpace ℝ (Fin n)),
        lorentzGramDet (dG q) ≠ 0 :=
      ((continuous_lorentzGramDet n).continuousAt.comp hdG_cd.continuousAt).eventually
        (isOpen_ne.mem_nhds (lorentzGramDet_ne_zero_of_injective_orth
          (by change X t (φ 0) ∈ _; rw [← hqt_eq]; exact q_t.toHyperboloid.2)
          hdG_t0_inj hGt0_orth))
    have hball_ev : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × EuclideanSpace ℝ (Fin n)), q.2 ∈ Metric.ball 0 r :=
      continuousAt_snd.eventually (Metric.ball_mem_nhds 0 hr)
    have hG_diff_ev : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × EuclideanSpace ℝ (Fin n)),
        DifferentiableAt ℝ G q :=
      ((hG_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).eventually (by simp)).mono
        fun _ h ↦ h.differentiableAt (by simp)
    filter_upwards [hW_pos_ev, hgram_ne_ev, hball_ev, hdG_eq, hG_diff_ev] with
      q hW_pos hgram_ne hq2 hdGq hG_diff hq1
    obtain ⟨p_q, hpq_fr, hpq_eq⟩ := hpt_of_I q.1 hq1 q.2 hq2
    refine ⟨p_q, hpq_fr, hpq_eq, ?_⟩
    obtain ⟨φ_q, ν_q, hcq⟩ := (hstrict q.1 hq1).1.2.2 p_q hpq_fr
    rw [hypUnitNormal_eq_of_isHypBoundaryChart hcq]
    obtain ⟨rq, _, _, Ψ_q, hrq, _, hφq0, _, _, _, _, _, _, hΨq_cd, _, hΨq_s, hΨq_fr, hunit_q⟩ :=
      exists_hypChart_tubular_frontier hcq
    have hGq_diff : DifferentiableAt ℝ (fun y ↦ X q.1 (φ y)) q.2 :=
      DifferentiableAt.comp (g := G) (f := fun y ↦ (q.1, y)) q.2 hG_diff
        ((differentiableAt_const q.1).prodMk differentiableAt_id)
    have hGq_orth_p : ∀ v,
        TauCeti.lorentzForm (p_q.toHyperboloid : DeSitterAmbient n) (dG q v) = 0 := fun v ↦ by
      rw [hpq_eq, hdGq]
      exact lorentzForm_fderiv_self_zero hGq_diff
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hq2) fun y hy ↦ by
          obtain ⟨p_y, _, hpy⟩ := hpt_of_I q.1 hq1 y hy
          rw [← hpy]; exact lorentzForm_self_neg_one p_y.toHyperboloid.2) v
    have hGq_orth_ν : ∀ v, TauCeti.lorentzForm (dG q v) (ν_q 0) = 0 := fun v ↦ by
      rw [hdGq]
      let g_y : EuclideanSpace ℝ (Fin n) → HypAmbient n :=
        fun y ↦ (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm (X q.1 (φ y)).2
      have hg_cont : ContinuousAt g_y q.2 :=
        (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm.continuous.continuousAt.comp
          (continuousAt_snd.comp hGq_diff.continuousAt)
      have hg_q2 : g_y q.2 = p_q := by
        dsimp only [g_y]; rw [← hpq_eq, hyp_homeomorphEuclidean_symm_snd]
      have hσ_zero : (fun y ↦ (Ψ_q (X q.1 (φ y))).1.2) =ᶠ[𝓝 q.2] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hq2,
          hg_cont.eventually (hg_q2.symm ▸ hΨq_fr)] with y hy hgy_fr
        obtain ⟨p_y, hpy_fr, hpy_eq⟩ := hpt_of_I q.1 hq1 y hy
        have hgy_eq : g_y y = p_y := by
          dsimp only [g_y]; rw [← hpy_eq, hyp_homeomorphEuclidean_symm_snd]
        have hres := hgy_fr (hgy_eq ▸ hpy_fr); rw [hgy_eq, hpy_eq] at hres; exact hres.2.1
      have h0 : fderiv ℝ (fun y ↦ (Ψ_q (X q.1 (φ y))).1.2) q.2 = 0 := by
        rw [hσ_zero.fderiv_eq]; simp
      let π12 : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
      have hv := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) <|
        (π12.hasFDerivAt.comp q.2 ((show HasFDerivAt Ψ_q
          (fderiv ℝ Ψ_q (p_q.toHyperboloid : DeSitterAmbient n)) (X q.1 (φ q.2)) by
          rw [← hpq_eq]; exact (hΨq_cd.differentiableAt (by simp)).hasFDerivAt).comp q.2
          hGq_diff.hasFDerivAt)).fderiv.symm.trans h0
      simp only [ContinuousLinearMap.comp_apply, zero_apply, π12,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst'] at hv
      rwa [hΨq_s] at hv
    have huq0 := hunit_q 0 (Metric.mem_ball_self hrq)
    have hN₀_norm : TauCeti.lorentzForm (N₀ q) (N₀ q) = 1 := by
      dsimp only [N₀]
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hW_pos.le, inv_mul_cancel₀ hW_pos.ne']
    have hN₀_p : TauCeti.lorentzForm (N₀ q) (p_q.toHyperboloid : DeSitterAmbient n) = 0 := by
      dsimp only [N₀]; rw [map_smul, smul_apply, smul_eq_mul, hpq_eq]
      have h0 := lorentzForm_lorentzWedgeNormal_eq_zero (wVec q) 0
      simp only [wVec, Fin.cons_zero, G] at h0; rw [h0, mul_zero]
    have hN₀_L : ∀ v, TauCeti.lorentzForm (dG q v) (N₀ q) = 0 := fun v ↦ by
      rw [TauCeti.lorentzForm_comm]; dsimp only [N₀]; rw [map_smul, smul_apply, smul_eq_mul]
      have hbi : ∀ j : Fin n, (EuclideanSpace.basisFun (Fin n) ℝ) j =
          EuclideanSpace.single j (1 : ℝ) := fun j ↦ by ext k; simp [EuclideanSpace.basisFun_apply]
      have hsum : ∑ j : Fin n, ((EuclideanSpace.basisFun (Fin n) ℝ).repr v) j •
          EuclideanSpace.single j (1 : ℝ) = v := by
        simpa only [hbi] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
      rw [← hsum, map_sum, map_sum, Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, map_smul, smul_eq_mul]
        have hj := lorentzForm_lorentzWedgeNormal_eq_zero (wVec q) j.succ
        simp only [wVec, Fin.cons_succ] at hj; rw [hj, mul_zero], mul_zero]
    exact eq_normal_or_neg_of_orth_clm p_q.toHyperboloid.2 huq0.2.1 (hφq0 ▸ huq0.2.2.1)
      (injective_of_lorentzGramDet_ne_zero hgram_ne) hGq_orth_p hGq_orth_ν hN₀_norm hN₀_p hN₀_L
  obtain ⟨q₁, hq₁_fr, hq₁_neg⟩ := exists_frontier_lorentzForm_neg (hstrict t ht).1 hqt_fr
  obtain ⟨_, ⟨p₁, hp₁_fr, rfl⟩, hXp₁⟩ := (hbij t ht).2.2 ⟨q₁, hq₁_fr, rfl⟩
  dsimp only at hXp₁
  obtain ⟨p_t0, _, hp_t0_eq, hpm_t0⟩ := hN₀_pm.self_of_nhds ht
  rw [show p_t0 = q_t from hypAmbient_ext_toHyperboloid (hp_t0_eq.trans hqt_eq.symm)] at hpm_t0
  let ε : ℝ := if N₀ (t, 0) = hypUnitNormal (K t) q_t then 1 else -1
  have hε_eq : ε • N₀ (t, 0) = hypUnitNormal (K t) q_t := by
    dsimp only [ε]; split_ifs with h1
    · rw [one_smul, h1]
    · rw [neg_one_smul, hpm_t0.resolve_left h1, neg_neg]
  let N : ℝ × EuclideanSpace ℝ (Fin n) → DeSitterAmbient n := fun q ↦ ε • N₀ q
  have hN_cd : ContDiffAt ℝ ⊤ N (t, 0) := hN₀_cd.const_smul ε
  refine ⟨N, hN_cd, ?_⟩
  have hXp₁_cont : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      X q.1 (p₁.toHyperboloid : DeSitterAmbient n)) (t, 0) :=
    ContinuousAt.comp (g := Function.uncurry X)
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (q.1, (p₁.toHyperboloid : DeSitterAmbient n)))
      (hXcd t ht p₁ hp₁_fr).continuousAt (continuousAt_fst.prodMk continuousAt_const)
  have hneg_t0 :
      TauCeti.lorentzForm (X t (p₁.toHyperboloid : DeSitterAmbient n)) (N (t, 0)) < 0 := by
    rw [hXp₁]; change TauCeti.lorentzForm _ (ε • N₀ (t, 0)) < 0; rw [hε_eq]; exact hq₁_neg
  have hneg_ev : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × EuclideanSpace ℝ (Fin n)),
      TauCeti.lorentzForm (X q.1 (p₁.toHyperboloid : DeSitterAmbient n)) (N q) < 0 :=
    (continuousAt_lorentzForm_pair hXp₁_cont hN_cd.continuousAt).eventually (Iio_mem_nhds hneg_t0)
  filter_upwards [hN₀_pm, hneg_ev] with q hpm_q hneg_q hq1
  obtain ⟨p_q, hpq_fr, hpq_eq, hN₀_eq⟩ := hpm_q hq1
  refine ⟨p_q, hpq_fr, hpq_eq, ?_⟩
  have hNq_pm : N q = hypUnitNormal (K q.1) p_q ∨ N q = -hypUnitNormal (K q.1) p_q := by
    dsimp only [N, ε]; split_ifs
    · simpa [one_smul] using hN₀_eq
    · rcases hN₀_eq with h1 | h1
      · exact Or.inr (by rw [neg_one_smul, h1])
      · exact Or.inl (by rw [neg_one_smul, h1, neg_neg])
  rcases hNq_pm with hpos | hneg
  · exact hpos
  · exfalso
    obtain ⟨r_q, hrq_fr, hrq_eq⟩ := (hbij q.1 hq1).1 ⟨p₁, hp₁_fr, rfl⟩
    have hle := hsupp_n q.1 hq1 r_q ((hstrict q.1 hq1).1.1.isClosed.frontier_subset hrq_fr)
      p_q hpq_fr
    rw [hneg, map_neg, ← hrq_eq] at hneg_q; linarith

/-! ### 3. Smoothness and Radial Evolution of the Dual de Sitter Family -/

private lemma injective_fderiv_sphereMap_pullback {n : ℕ} {K : Set (HypAmbient n)}
    (hstrict : IsHypStrictConvex K) {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ}
    (hρ : IsSmoothDeSitterGraph ρ)
    (hsupp : ∀ x ∈ K, ∀ θ,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt (ρ θ) θ) ≤ 0)
    {q_t : HypAmbient n} (hqt_fr : q_t ∈ frontier K)
    {θ₀ : Metric.sphere (0 : EuclideanAmbient n) 1}
    (hqt_eq : (q_t.toHyperboloid : DeSitterAmbient n) = deSitterGraphUnitNormal ρ θ₀)
    {F νF : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hF0 : F 0 = (q_t.toHyperboloid : DeSitterAmbient n))
    (hF_cd : ContDiffAt ℝ ⊤ F 0) (hF_inj : Injective (fderiv ℝ F 0))
    (hνF_ev : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ∃ p_u ∈ frontier K, (p_u.toHyperboloid : DeSitterAmbient n) = F u ∧
        νF u = hypUnitNormal K p_u) :
    Injective (fderiv ℝ (fun u ↦ ‖(νF u).2‖⁻¹ • (νF u).2) 0) := by
  obtain ⟨φ_q, ν_q, hc_q⟩ := hstrict.1.2.2 q_t hqt_fr
  obtain ⟨r_q, δ_q, _, Ψ_q, hr_q, hδ_q, _, hφq_d, hνq_d, hIso_q, _, hmem_q, _, hΨq_cd, hΨq_p,
    _, hΨq_fr, hunit_q⟩ := exists_hypChart_tubular_frontier hc_q
  have hνq0 : ν_q 0 = deSitterCoordPt (ρ θ₀) θ₀ := by
    rw [← hypUnitNormal_eq_of_isHypBoundaryChart hc_q]
    exact hypUnitNormal_eq_deSitterCoordPt_of_dual hstrict hρ hsupp hqt_fr hqt_eq
  let y_q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u ↦ (Ψ_q (F u)).1.1
  have hyq_cd : ContDiffAt ℝ ⊤ y_q 0 := contDiffAt_fst.comp 0
    (contDiffAt_fst.comp 0 ((show ContDiffAt ℝ ⊤ Ψ_q (F 0) by rwa [hF0]).comp 0 hF_cd))
  have hyq0 : y_q 0 = 0 := by simp [y_q, hF0, hΨq_p]
  let g_u : EuclideanSpace ℝ (Fin n) → HypAmbient n :=
    fun u ↦ (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm (F u).2
  have hgu_cont : ContinuousAt g_u 0 :=
    (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm.continuous.continuousAt.comp
      (continuousAt_snd.comp hF_cd.continuousAt)
  have hgu0 : g_u 0 = q_t := by dsimp only [g_u]; rw [hF0, hyp_homeomorphEuclidean_symm_snd]
  have hgram_ev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      lorentzGramDet (fderiv ℝ φ_q z) ≠ 0 :=
    ((continuous_lorentzGramDet n).continuousAt.comp
      (((hφq_d.contDiffAt (Metric.ball_mem_nhds 0 hr_q)).fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousAt)).eventually
      (by dsimp only [Function.comp_apply]; rw [lorentzGramDet_of_orthonormal hIso_q]
          exact isOpen_ne.mem_nhds one_ne_zero)
  have hF_eq_ev : F =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] (φ_q ∘ y_q) := by
    filter_upwards [hνF_ev, hgu_cont.eventually (hgu0.symm ▸ hΨq_fr)] with u hu hgu_fr
    obtain ⟨p_u, hpu_fr, hpu_eq, _⟩ := hu
    have hgu_eq : g_u u = p_u := by
      dsimp only [g_u]; rw [← hpu_eq, hyp_homeomorphEuclidean_symm_snd]
    have hres := hgu_fr (hgu_eq ▸ hpu_fr); rw [hgu_eq, hpu_eq] at hres; exact hres.2.2
  have hνF_eq_ev : νF =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] (ν_q ∘ y_q) := by
    filter_upwards [hνF_ev, hgu_cont.eventually (hgu0.symm ▸ hΨq_fr),
      hyq_cd.continuousAt.eventually (by rw [hyq0]; exact hgram_ev),
      hyq_cd.continuousAt.eventually
        (by rw [hyq0]; exact Metric.ball_mem_nhds 0 hr_q)] with u hu hgu_fr hgram_u hyq_ball
    obtain ⟨p_u, hpu_fr, hpu_eq, hνu_eq⟩ := hu
    have hgu_eq : g_u u = p_u := by
      dsimp only [g_u]; rw [← hpu_eq, hyp_homeomorphEuclidean_symm_snd]
    have hres := hgu_fr (hgu_eq ▸ hpu_fr); rw [hgu_eq, hpu_eq] at hres
    obtain ⟨_, _, _, hnorm_eq⟩ := isHypBoundaryChart_shift hδ_q hφq_d hνq_d hunit_q
      (fun y hy s hs x hx ↦ (hmem_q y hy s hs x hx).2) hyq_ball
      (injective_of_lorentzGramDet_ne_zero hgram_u)
    have hpu_ofMem : hypOfMem (φ_q (y_q u)) (hunit_q (y_q u) hyq_ball).1 = p_u :=
      hypAmbient_ext_toHyperboloid ((coe_toHyperboloid_hypOfMem _).trans
        (hres.2.2.symm.trans hpu_eq.symm))
    rw [hνu_eq, ← hpu_ofMem, hnorm_eq]; rfl
  have hyq_inj : Injective (fderiv ℝ y_q 0) := by
    have hcomp_d : fderiv ℝ F 0 = (fderiv ℝ φ_q 0).comp (fderiv ℝ y_q 0) := by
      rw [hF_eq_ev.fderiv_eq]
      exact ((show HasFDerivAt φ_q (fderiv ℝ φ_q 0) (y_q 0) by
        rw [hyq0]; exact ((hφq_d.contDiffAt (Metric.ball_mem_nhds 0 hr_q)).differentiableAt
          (by simp)).hasFDerivAt).comp 0 (hyq_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    exact Injective.of_comp (f := fderiv ℝ φ_q 0)
      (by rwa [← ContinuousLinearMap.coe_comp, ← hcomp_d])
  let θ_q : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n := fun z ↦ ‖(ν_q z).2‖⁻¹ • (ν_q z).2
  have hθq_cd : ContDiffAt ℝ ⊤ θ_q 0 := by
    have hν2_cd := contDiffAt_snd.comp 0 (hνq_d.contDiffAt (Metric.ball_mem_nhds 0 hr_q))
    have hν2_ne : (ν_q 0).2 ≠ 0 := by
      rw [← hypUnitNormal_eq_of_isHypBoundaryChart hc_q]
      exact hypUnitNormal_snd_ne_zero_of_chart ⟨φ_q, ν_q, hc_q⟩
    exact ((hν2_cd.norm ℝ hν2_ne).inv (norm_ne_zero_iff.mpr hν2_ne)).smul hν2_cd
  have hθ_eq_ev : (fun u ↦ ‖(νF u).2‖⁻¹ • (νF u).2) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      (θ_q ∘ y_q) := hνF_eq_ev.mono fun u hu ↦ by
    dsimp only [θ_q, Function.comp_apply] at hu ⊢; rw [hu]
  rw [hθ_eq_ev.fderiv_eq, ((show HasFDerivAt θ_q (fderiv ℝ θ_q 0) (y_q 0) by
    rw [hyq0]; exact (hθq_cd.differentiableAt (by simp)).hasFDerivAt).comp 0
    (hyq_cd.differentiableAt (by simp)).hasFDerivAt).fderiv]
  exact (normDet_sphereMap_lorentz hc_q (hstrict.2 q_t hqt_fr) hρ hνq0 hqt_eq).1.comp hyq_inj

private lemma exists_local_dual_param {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (HypAmbient n)} {X : ℝ → DeSitterAmbient n → DeSitterAmbient n}
    (hfam : IsSmoothHypFamily I t₀ K X)
    (hstrict : ∀ t ∈ I, IsHypStrictConvex (K t) ∧ IsHyperbolicConvex (K t))
    {ρ : ℝ → Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ}
    (hρ : ∀ t ∈ I, IsSmoothDeSitterGraph (ρ t))
    (hsupp : ∀ t ∈ I, ∀ x ∈ K t, ∀ θ,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt (ρ t θ) θ) ≤ 0)
    (hdual : ∀ t ∈ I,
      (∀ p ∈ frontier (K t), ∃ θ, deSitterCoordPt (ρ t θ) θ = hypUnitNormal (K t) p) ∧
      (∀ θ, ∃ p ∈ frontier (K t),
        (p.toHyperboloid : DeSitterAmbient n) = deSitterGraphUnitNormal (ρ t) θ))
    {t : ℝ} (ht : t ∈ I) {x : EuclideanAmbient n} (hx : x ≠ 0) :
    ∃ (p₀ : HypAmbient n) (φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n)
      (u_loc : ℝ × EuclideanAmbient n → EuclideanSpace ℝ (Fin n))
      (G_loc : ℝ × EuclideanAmbient n → ℝ),
      p₀ ∈ frontier (K t₀) ∧ IsHypBoundaryChart (K t₀) p₀ φ ν ∧
      X t (φ 0) = deSitterGraphUnitNormal (ρ t) (unitSphereMk hx) ∧
      ContDiffAt ℝ ⊤ u_loc (t, x) ∧ u_loc (t, x) = 0 ∧ ContDiffAt ℝ ⊤ G_loc (t, x) ∧
      ∀ᶠ z in 𝓝 ((t, x) : ℝ × EuclideanAmbient n), z.1 ∈ I → z.2 ≠ 0 →
        sphereRadialExt (ρ z.1) z.2 = G_loc z ∧
        ∃ p_z ∈ frontier (K z.1), (p_z.toHyperboloid : DeSitterAmbient n) = X z.1 (φ (u_loc z)) ∧
          ∀ hz : z.2 ≠ 0, hypUnitNormal (K z.1) p_z =
            deSitterCoordPt (ρ z.1 (unitSphereMk hz)) (unitSphereMk hz) := by
  let θ₀ := unitSphereMk hx
  have hsupp_n : ∀ s ∈ I, ∀ y ∈ K s, ∀ q ∈ frontier (K s),
      TauCeti.lorentzForm (y.toHyperboloid : DeSitterAmbient n) (hypUnitNormal (K s) q) ≤ 0 := by
    intro s hs y hy q hq; obtain ⟨θ, hθ⟩ := (hdual s hs).1 q hq
    rw [← hθ]; exact hsupp s hs y hy θ
  obtain ⟨q_t, hqt_fr, hqt_eq⟩ := (hdual t ht).2 θ₀
  obtain ⟨_, ⟨p₀, hp₀_fr, rfl⟩, hXp₀⟩ := (hfam.2.2.2.1 t ht).2.2 ⟨q_t, hqt_fr, rfl⟩
  dsimp only at hXp₀
  obtain ⟨φ, ν, hc⟩ := (hstrict t₀ hfam.1).1.1.2.2 p₀ hp₀_fr
  obtain ⟨r, _, _, _, hr, _, hφ0, hφd, _⟩ := exists_hypChart_tubular_frontier hc
  obtain ⟨N, hN_cd, hN_ev⟩ := smoothLorentzNormalField_of_family hfam
    (fun s hs ↦ (hstrict s hs).1) hsupp_n ht hp₀_fr hc
  have hNt0 : N (t, 0) = deSitterCoordPt (ρ t θ₀) θ₀ := by
    obtain ⟨p_t0, _, hp_t0_eq, hN_t0⟩ := hN_ev.self_of_nhds ht
    rw [hN_t0, show p_t0 = q_t from hypAmbient_ext_toHyperboloid (by rw [hp_t0_eq, hφ0, hXp₀])]
    exact hypUnitNormal_eq_deSitterCoordPt_of_dual (hstrict t ht).1 (hρ t ht) (hsupp t ht)
      hqt_fr hqt_eq
  have hNt0_snd_ne : (N (t, 0)).2 ≠ 0 := by
    rw [hNt0, deSitterCoordPt_def]
    exact smul_ne_zero (Real.cosh_pos _).ne' fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere θ₀; simp [h0] at h1
  let Θ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanAmbient n := fun q ↦ ‖(N q).2‖⁻¹ • (N q).2
  have hΘ_cd : ContDiffAt ℝ ⊤ Θ (t, 0) :=
    (((contDiffAt_snd.comp (t, 0) hN_cd).norm ℝ hNt0_snd_ne).inv
      (norm_ne_zero_iff.mpr hNt0_snd_ne)).smul (contDiffAt_snd.comp (t, 0) hN_cd)
  have hΘ_t0 : Θ (t, 0) = (θ₀ : EuclideanAmbient n) := by
    dsimp only [Θ]; rw [hNt0, deSitterCoordPt_def, norm_smul,
      Real.norm_of_nonneg (Real.cosh_pos _).le, norm_eq_of_mem_sphere θ₀, mul_one, smul_smul,
      inv_mul_cancel₀ (Real.cosh_pos _).ne', one_smul]
  have hΘ_norm : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ‖Θ (t, y)‖ = 1 := by
    have hne_ev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), (N (t, y)).2 ≠ 0 :=
      (continuousAt_snd.comp (hN_cd.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id))).eventually (isOpen_ne.mem_nhds hNt0_snd_ne)
    filter_upwards [hne_ev] with y hy
    dsimp only [Θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hΘ_inj : Injective (fderiv ℝ (fun u ↦ Θ (t, u)) 0) := by
    have hF_cd : ContDiffAt ℝ ⊤ (fun u ↦ X t (φ u)) 0 :=
      ContDiffAt.comp (g := Function.uncurry X) (f := fun u ↦ (t, φ u)) 0
        (show ContDiffAt ℝ ⊤ (Function.uncurry X) (t, φ 0) by
          rw [hφ0]; exact hfam.2.2.2.2.1 t ht p₀ hp₀_fr)
        (contDiffAt_const.prodMk (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)))
    exact injective_fderiv_sphereMap_pullback (hstrict t ht).1 (hρ t ht) (hsupp t ht) hqt_fr
      hqt_eq (by rw [hφ0, hXp₀]) hF_cd (hfam.2.2.2.2.2 t ht p₀ hp₀_fr φ ν hc)
      (((continuousAt_const.prodMk continuousAt_id :
        ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (t, u)) 0).eventually hN_ev).mono
        fun _ hu ↦ hu ht)
  have hx_eq : ‖x‖ • Θ (t, 0) = x := by
    rw [hΘ_t0]; change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  obtain ⟨Φ, hΦ_cd, hΦ_tx, _, hΦ_right⟩ :=
    exists_localInverse_sphereMap (norm_pos_iff.mpr hx) hΘ_cd hΘ_norm hΘ_inj
  rw [hx_eq] at hΦ_cd hΦ_tx hΦ_right
  let u_loc : ℝ × EuclideanAmbient n → EuclideanSpace ℝ (Fin n) := fun z ↦ (Φ z).1.2
  let G_loc : ℝ × EuclideanAmbient n → ℝ := fun z ↦ Real.arsinh (N (z.1, u_loc z)).1
  have hu_cd : ContDiffAt ℝ ⊤ u_loc (t, x) :=
    contDiffAt_snd.comp (t, x) (contDiffAt_fst.comp (t, x) hΦ_cd)
  have hu_tx : u_loc (t, x) = 0 := by simp [u_loc, hΦ_tx]
  have hG_cd : ContDiffAt ℝ ⊤ G_loc (t, x) :=
    Real.contDiff_arsinh.contDiffAt.comp (t, x) (contDiffAt_fst.comp (t, x)
      ((show ContDiffAt ℝ ⊤ N (t, u_loc (t, x)) by rwa [hu_tx]).comp (t, x)
        (contDiffAt_fst.prodMk hu_cd)))
  refine ⟨p₀, φ, ν, u_loc, G_loc, hp₀_fr, hc, by rw [hφ0, hXp₀, hqt_eq], hu_cd, hu_tx, hG_cd, ?_⟩
  have hΦ2_pos : ∀ᶠ z in 𝓝 ((t, x) : ℝ × EuclideanAmbient n), 0 < (Φ z).2 :=
    (continuousAt_snd.comp hΦ_cd.continuousAt).eventually
      (by dsimp only [Function.comp_apply]; rw [hΦ_tx]; exact Ioi_mem_nhds (norm_pos_iff.mpr hx))
  have hN_pull : ∀ᶠ z in 𝓝 ((t, x) : ℝ × EuclideanAmbient n), z.1 ∈ I →
      ∃ p_z ∈ frontier (K z.1), (p_z.toHyperboloid : DeSitterAmbient n) = X z.1 (φ (u_loc z)) ∧
        N (z.1, u_loc z) = hypUnitNormal (K z.1) p_z :=
    ((continuousAt_fst.prodMk hu_cd.continuousAt : ContinuousAt (fun z ↦ (z.1, u_loc z))
      (t, x)).eventually (by dsimp only; rwa [hu_tx]))
  have hN_snd_ne : ∀ᶠ z in 𝓝 ((t, x) : ℝ × EuclideanAmbient n), (N (z.1, u_loc z)).2 ≠ 0 :=
    (ContinuousAt.comp (g := fun q ↦ (N q).2) (f := fun z ↦ (z.1, u_loc z))
      (show ContinuousAt (fun q ↦ (N q).2) (t, u_loc (t, x)) by
        rw [hu_tx]; exact continuousAt_snd.comp hN_cd.continuousAt)
      (continuousAt_fst.prodMk hu_cd.continuousAt)).eventually
      (by dsimp only [Function.comp_apply]; rw [hu_tx]; exact isOpen_ne.mem_nhds hNt0_snd_ne)
  filter_upwards [hΦ_right, hΦ2_pos, hN_pull, hN_snd_ne] with z hΨΦ hΦ2 hNz hNsnd hz1 hz2
  have hΦ11 : (Φ z).1.1 = z.1 := congrArg Prod.fst hΨΦ
  have hΦeq : (Φ z).2 • Θ (z.1, u_loc z) = z.2 := by
    have h := congrArg Prod.snd hΨΦ
    dsimp only at h; rwa [show (Φ z).1 = (z.1, u_loc z) from Prod.ext hΦ11 rfl] at h
  have hΘz_norm : ‖Θ (z.1, u_loc z)‖ = 1 := by
    dsimp only [Θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hNsnd)]
  have hnorm_z2 : ‖z.2‖ = (Φ z).2 := by
    rw [← hΦeq, norm_smul, Real.norm_of_nonneg hΦ2.le, hΘz_norm, mul_one]
  let θ_z := unitSphereMk hz2
  have hθz_eq : (θ_z : EuclideanAmbient n) = Θ (z.1, u_loc z) := by
    change ‖z.2‖⁻¹ • z.2 = Θ (z.1, u_loc z)
    rw [hnorm_z2, ← hΦeq, smul_smul, inv_mul_cancel₀ hΦ2.ne', one_smul]
  obtain ⟨p_z, hpz_fr, hpz_eq, hNz_eq⟩ := hNz hz1
  obtain ⟨θ', hθ'⟩ := (hdual z.1 hz1).1 p_z hpz_fr
  have hθ'_eq : θ' = θ_z := by
    rw [← gaussSphereMap_eq_of_deSitterCoordPt hθ']
    exact Subtype.ext (by rw [coe_gaussSphereMap_of_ne (by rw [← hNz_eq]; exact hNsnd),
      ← hNz_eq, hθz_eq])
  rw [hθ'_eq] at hθ'
  have hρ_eq : ρ z.1 θ_z = G_loc z := by
    have h1 : Real.sinh (ρ z.1 θ_z) = (N (z.1, u_loc z)).1 := by
      have := congrArg Prod.fst (hθ'.trans hNz_eq.symm); simpa [deSitterCoordPt_def] using this
    rw [← Real.arsinh_sinh (ρ z.1 θ_z), h1]
  refine ⟨?_, p_z, hpz_fr, hpz_eq, fun _ ↦ hθ'.symm⟩
  rw [sphereRadialExt_def, dite_eq_right hz2]; exact hρ_eq

/-- **Smoothness and radial evolution of the dual de Sitter family**: along a smooth 1-parameter
family of strictly convex geodesically convex hyperbolic domains with polar dual spacelike de
Sitter graphs `ρ t`, the dual family `ρ` is smooth (`IsSmoothDeSitterFamily I ρ`), and its radial
speed at `t₀` satisfies
`derivWithin (fun s ↦ ρ s θ) I t₀ = deSitterTilt (ρ t₀) θ * lorentzForm (∂_s X|_{t₀}) (ν_{t₀})`. -/
theorem isSmoothDeSitterFamily_of_dualGaussMap {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (HypAmbient n)} {X : ℝ → DeSitterAmbient n → DeSitterAmbient n}
    (hfam : IsSmoothHypFamily I t₀ K X)
    (hstrict : ∀ t ∈ I, IsHypStrictConvex (K t) ∧ IsHyperbolicConvex (K t))
    {ρ : ℝ → Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ}
    (hρ : ∀ t ∈ I, IsSmoothDeSitterGraph (ρ t))
    (hsupp : ∀ t ∈ I, ∀ x ∈ K t, ∀ θ,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt (ρ t θ) θ) ≤ 0)
    (hdual : ∀ t ∈ I,
      (∀ p ∈ frontier (K t), ∃ θ, deSitterCoordPt (ρ t θ) θ = hypUnitNormal (K t) p) ∧
      (∀ θ, ∃ p ∈ frontier (K t),
        (p.toHyperboloid : DeSitterAmbient n) = deSitterGraphUnitNormal (ρ t) θ)) :
    IsSmoothDeSitterFamily I ρ ∧
      ∀ p ∈ frontier (K t₀), ∀ θ,
        deSitterCoordPt (ρ t₀ θ) θ = hypUnitNormal (K t₀) p →
          derivWithin (fun s ↦ ρ s θ) I t₀ =
            deSitterTilt (ρ t₀) θ *
              TauCeti.lorentzForm (derivWithin (fun s ↦ X s p.toHyperboloid) I t₀)
                (hypUnitNormal (K t₀) p) := by
  refine ⟨⟨fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ?_, hρ⟩, fun p hp θ hθ ↦ ?_⟩
  · obtain ⟨_, _, _, _, G_loc, _, _, _, _, _, hG_cd, hG_ev⟩ :=
      exists_local_dual_param hfam hstrict hρ hsupp hdual ht hx
    refine hG_cd.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨ht, hx⟩
    rw [eventuallyEq_nhdsWithin_iff]
    exact hG_ev.mono fun z hz ⟨hz1, hz2⟩ ↦ (hz hz1 hz2).1
  · by_cases huniq : UniqueDiffWithinAt ℝ I t₀
    · have hθ_ne : (θ : EuclideanAmbient n) ≠ 0 := fun h0 ↦ by
        have h1 := norm_eq_of_mem_sphere θ; simp [h0] at h1
      obtain ⟨p₀, φ, ν, u_loc, G_loc, hp₀_fr, hc, hXp₀_eq, hu_cd, hu_tx, hG_cd, hloc_ev⟩ :=
        exists_local_dual_param hfam hstrict hρ hsupp hdual hfam.1 hθ_ne
      obtain ⟨r, _, _, _, hr, _, hφ0, hφd, _, _, _, _, hfr_chart, _, _, _, _, hunit⟩ :=
        exists_hypChart_tubular_frontier hc
      have hθ_unit : unitSphereMk hθ_ne = θ := Subtype.ext (by
        change ‖(θ : EuclideanAmbient n)‖⁻¹ • (θ : EuclideanAmbient n) = _
        simp [norm_eq_of_mem_sphere θ])
      rw [hθ_unit] at hXp₀_eq
      have hp₀_eq_p : p₀ = p := by
        have hp₀_norm : (p₀.toHyperboloid : DeSitterAmbient n) =
            deSitterGraphUnitNormal (ρ t₀) θ := by rw [← hfam.2.2.1 p₀ hp₀_fr, ← hφ0, hXp₀_eq]
        exact injOn_hypUnitNormal_of_strictConvex (hstrict t₀ hfam.1).1 (hstrict t₀ hfam.1).2
          hp₀_fr hp ((hypUnitNormal_eq_deSitterCoordPt_of_dual (hstrict t₀ hfam.1).1
            (hρ t₀ hfam.1) (hsupp t₀ hfam.1) hp₀_fr hp₀_norm).trans hθ)
      subst hp₀_eq_p
      let F : ℝ × EuclideanSpace ℝ (Fin n) → DeSitterAmbient n := fun q ↦ X q.1 (φ q.2)
      let u : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ u_loc (s, (θ : EuclideanAmbient n))
      have hF_diff : DifferentiableAt ℝ F (t₀, 0) :=
        ((show ContDiffAt ℝ ⊤ (Function.uncurry X) (t₀, φ 0) by
          rw [hφ0]; exact hfam.2.2.2.2.1 t₀ hfam.1 p₀ hp₀_fr).comp (t₀, 0)
          (contDiffAt_fst.prodMk ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).comp (t₀, 0)
            contDiffAt_snd))).differentiableAt (by simp)
      have hu_diff : DifferentiableWithinAt ℝ u I t₀ :=
        ((hu_cd.comp t₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          (by simp)).differentiableWithinAt
      have hρ_ev : (fun s ↦ ρ s θ) =ᶠ[𝓝[I] t₀] fun s ↦ G_loc (s, (θ : EuclideanAmbient n)) := by
        rw [eventuallyEq_nhdsWithin_iff]
        exact ((continuousAt_id.prodMk continuousAt_const :
          ContinuousAt (fun s : ℝ ↦ (s, (θ : EuclideanAmbient n))) t₀).eventually hloc_ev).mono
          fun s hs hsI ↦ by have h := (hs hsI hθ_ne).1; rwa [sphereRadialExt_of_mem_sphere] at h
      have hρ_diff : DifferentiableWithinAt ℝ (fun s ↦ ρ s θ) I t₀ :=
        (((hG_cd.comp t₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          (by simp)).differentiableWithinAt).congr_of_eventuallyEq hρ_ev
          (hρ_ev.self_of_nhdsWithin hfam.1)
      have hFt₀_orth : ∀ v : EuclideanSpace ℝ (Fin n),
          TauCeti.lorentzForm (fderiv ℝ (fun y ↦ F (t₀, y)) 0 v)
            (deSitterCoordPt (ρ t₀ θ) θ) = 0 := fun v ↦ by
        have hFeq : (fun y ↦ F (t₀, y)) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] φ :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy ↦ by
            have h := hfam.2.2.1 (hypOfMem (φ y) (hunit y hy).1) (hfr_chart y hy (hunit y hy).1)
            rwa [coe_toHyperboloid_hypOfMem] at h
        rw [hFeq.fderiv_eq, hθ, hypUnitNormal_eq_of_isHypBoundaryChart hc]
        exact (hunit 0 (Metric.mem_ball_self hr)).2.2.2 v
      have horth_ev : ∀ᶠ s in 𝓝[I] t₀,
          TauCeti.lorentzForm (F (s, u s)) (deSitterCoordPt (ρ s θ) θ) = 0 := by
        rw [eventually_nhdsWithin_iff]
        exact ((continuousAt_id.prodMk continuousAt_const :
          ContinuousAt (fun s : ℝ ↦ (s, (θ : EuclideanAmbient n))) t₀).eventually hloc_ev).mono
          fun s hs hsI ↦ by
            obtain ⟨p_s, hps_fr, hps_eq, hνs⟩ := (hs hsI hθ_ne).2
            have hνs' := hνs hθ_ne
            dsimp only [id_eq] at hps_fr hps_eq hνs'; rw [hθ_unit] at hνs'
            obtain ⟨φ_s, ν_s, hcs⟩ := (hstrict s hsI).1.1.2.2 p_s hps_fr
            have hνs0 := hypUnitNormal_eq_of_isHypBoundaryChart hcs
            rcases hcs with ⟨rs, hrs, _, _, _, _, _, hφs0, _, _, hus, _, _, _⟩
            change TauCeti.lorentzForm (X s (φ (u s))) _ = 0
            rw [← hps_eq, ← hνs', hνs0, ← hφs0]; exact (hus 0 (Metric.mem_ball_self hrs)).2.2.1
      have hres := derivWithin_rho_eq_tilt_mul_lorentzForm hfam.1 huniq hF_diff hu_tx hu_diff
        (hρ t₀ hfam.1) hρ_diff hXp₀_eq hFt₀_orth horth_ev
      simpa only [F, hφ0, hθ] using hres
    · rw [derivWithin_zero_of_not_uniqueDiffWithinAt huniq,
        derivWithin_zero_of_not_uniqueDiffWithinAt huniq, map_zero, zero_apply, mul_zero]

end PaperLib.SpaceForm

