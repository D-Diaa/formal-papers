module

public import PaperLib.LinearAlgebra.SesquilinearForm.IndefiniteHermitian
public import PaperLib.LinearAlgebra.SesquilinearForm.WittExtension
public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace

import Mathlib.Tactic.FinCases

/-!
# Hermitian Witt Decomposition, Witt Index, and Tuple Orbit Transitivity

Paper-independent characteristic-free linear-algebraic foundations for Hermitian dual pairs.

## Main definitions

* `PaperLib.UnitarySiegelWeil.IsAnisotropicHermitian`,
  `PaperLib.UnitarySiegelWeil.sesqFormOfHermitianSpace`:
  anisotropy predicate and sesquilinear-form bridge from `UnitaryShimura.HermitianSpace`.
* `PaperLib.UnitarySiegelWeil.hyperbolicPlaneForm`,
  `PaperLib.UnitarySiegelWeil.wittHyperbolicForm`,
  `PaperLib.UnitarySiegelWeil.hermitianWittIndex`:
  hyperbolic Hermitian planes and the Hermitian Witt index $r_V$.
* `PaperLib.UnitarySiegelWeil.gramMatrixTuple`, `PaperLib.UnitarySiegelWeil.tupleOrthoCompl`,
  `PaperLib.UnitarySiegelWeil.tupleStabilizer`:
  Gram matrices on $V^n$, tuple orthogonal complements, and tuple stabilizers.

## Main results

* `PaperLib.UnitarySiegelWeil.exists_hyperbolicPlane_splitting`,
  `PaperLib.UnitarySiegelWeil.exists_wittDecomposition`,
  `PaperLib.UnitarySiegelWeil.two_mul_hermitianWittIndex_le_finrank`,
  `PaperLib.UnitarySiegelWeil.hermitianWittIndex_eq_zero_iff`,
  `PaperLib.UnitarySiegelWeil.exists_wittDecomposition_with_wittIndex`:
  inductive Witt decomposition $V \simeq \mathcal{H}^r \perp V_{\mathrm{an}}$ and uniqueness
  of the Witt index $2 r_V \le \dim V$.
* `PaperLib.UnitarySiegelWeil.exists_sesqIsometryGroup_tuple_eq_of_linearIndependent`,
  `PaperLib.UnitarySiegelWeil.exists_sesqIsometryGroup_tuple_eq_of_det_ne_zero`,
  `PaperLib.UnitarySiegelWeil.isCompl_span_tupleOrthoCompl`,
  `PaperLib.UnitarySiegelWeil.tupleStabilizerEquivOrthoIsometry`:
  Witt's orbit transitivity theorem on $V^n$, orthogonal splitting
  $V = \mathrm{span}(x) \oplus V_x^\perp$, and stabilizer isomorphism
  $\mathrm{Stab}_{U(V)}(x) \simeq^* U(V_x^\perp)$ when $\det \beta(x) \neq 0$.

## References

* W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren Math. Wiss. 270, Springer, 1985.
* S. S. Kudla and S. Rallis, *A regularized Siegel–Weil formula: the first term identity*, Ann. of
  Math. (2) 140 (1994), 1–80.
* A. Ichino, *A regularized Siegel–Weil formula for unitary groups*, Math. Z. 247 (2004), 241–277.
-/

public section

noncomputable section

open LinearMap Matrix Module

namespace PaperLib.UnitarySiegelWeil

/-! ### 1. Hermitian Witt Index, Hyperbolic Splitting, and Witt Decomposition -/

section HermitianWittDecomposition

universe uV
variable {E : Type*} [Field E] {σ : E →+* E}
variable {V : Type uV} [AddCommGroup V] [Module E V]

/-- Predicate that a sesquilinear form $B$ is anisotropic ($B(v, v) = 0 \implies v = 0$). -/
@[expose]
def IsAnisotropicHermitian (B : V →ₛₗ[σ] V →ₗ[E] E) : Prop :=
  ∀ v : V, B v v = 0 → v = 0

/-- Definitional unfolding for `IsAnisotropicHermitian`. -/
theorem isAnisotropicHermitian_def (B : V →ₛₗ[σ] V →ₗ[E] E) :
    IsAnisotropicHermitian B = ∀ v : V, B v v = 0 → v = 0 := rfl

/-- Pointwise characterization of `IsAnisotropicHermitian`. -/
@[grind =]
theorem isAnisotropicHermitian_iff {B : V →ₛₗ[σ] V →ₗ[E] E} :
    IsAnisotropicHermitian B ↔ ∀ v : V, B v v = 0 → v = 0 := Iff.rfl

/-- Bridge turning a `UnitaryShimura.HermitianSpace` (linear in the first slot) into the
canonical `LinearAlgebra.SesquilinearForm.WittExtension` sesquilinear convention (semilinear in
the first slot). -/
@[expose]
def sesqFormOfHermitianSpace {K : Type*} [Field K] [Algebra ℚ K] {σ₀ : K ≃ₐ[ℚ] K}
    {W : Type*} [AddCommGroup W] [Module K W] (H : UnitaryShimura.HermitianSpace K σ₀ W) :
    W →ₛₗ[(σ₀ : K →+* K)] W →ₗ[K] K :=
  H.form.flip

@[simp, grind =]
theorem sesqFormOfHermitianSpace_apply {K : Type*} [Field K] [Algebra ℚ K] {σ₀ : K ≃ₐ[ℚ] K}
    {W : Type*} [AddCommGroup W] [Module K W] (H : UnitaryShimura.HermitianSpace K σ₀ W)
    (x y : W) :
    sesqFormOfHermitianSpace H x y = H.form y x := rfl

theorem isSymm_sesqFormOfHermitianSpace {K : Type*} [Field K] [Algebra ℚ K]
    {σ₀ : K ≃ₐ[ℚ] K} {W : Type*} [AddCommGroup W] [Module K W]
    (H : UnitaryShimura.HermitianSpace K σ₀ W) :
    (sesqFormOfHermitianSpace H).IsSymm :=
  ⟨fun x y ↦ (H.symm y x).symm⟩

theorem nondegenerate_sesqFormOfHermitianSpace {K : Type*} [Field K] [Algebra ℚ K]
    {σ₀ : K ≃ₐ[ℚ] K} {W : Type*} [AddCommGroup W] [Module K W]
    (H : UnitaryShimura.HermitianSpace K σ₀ W) :
    (sesqFormOfHermitianSpace H).Nondegenerate :=
  ⟨fun _ hx ↦ H.nondegenerate_right fun y ↦ hx y,
    fun _ hy ↦ H.nondegenerate _ fun x ↦ hy x⟩

/-- The canonical hyperbolic Hermitian plane $\mathcal{H} = (E \times E, \sigma(x_1) y_2 +
\sigma(x_2) y_1)$. -/
@[expose]
def hyperbolicPlaneForm (E : Type*) [CommSemiring E] (σ : E →+* E) :
    (E × E) →ₛₗ[σ] (E × E) →ₗ[E] E where
  toFun x :=
    { toFun := fun y ↦ σ x.1 * y.2 + σ x.2 * y.1
      map_add' := fun y₁ y₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun c y ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply]
    ring
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply]
    ring

@[simp, grind =]
theorem hyperbolicPlaneForm_apply (E : Type*) [CommSemiring E] (σ : E →+* E) (x y : E × E) :
    hyperbolicPlaneForm E σ x y = σ x.1 * y.2 + σ x.2 * y.1 := rfl

theorem isSymm_hyperbolicPlaneForm (hσ : Function.Involutive σ) :
    (hyperbolicPlaneForm E σ).IsSymm := ⟨fun x y ↦ by
  simp only [hyperbolicPlaneForm_apply, map_add, map_mul, hσ _]
  ring⟩

theorem nondegenerate_hyperbolicPlaneForm (hσ : Function.Involutive σ) :
    (hyperbolicPlaneForm E σ).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 := hx (0, 1)
    have h2 := hx (1, 0)
    simp only [hyperbolicPlaneForm_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    have hx1 : x.1 = 0 := by simpa [hσ x.1] using congrArg σ h1
    have hx2 : x.2 = 0 := by simpa [hσ x.2] using congrArg σ h2
    exact Prod.ext hx1 hx2
  · have h1 := hy (0, 1)
    have h2 := hy (1, 0)
    simp only [hyperbolicPlaneForm_apply, map_zero, map_one, one_mul, zero_mul, add_zero,
      zero_add] at h1 h2
    exact Prod.ext h1 h2

theorem not_isAnisotropicHermitian_hyperbolicPlaneForm :
    ¬ IsAnisotropicHermitian (hyperbolicPlaneForm E σ) := by
  intro h
  have hz : ((1 : E), (0 : E)) = ((0 : E), (0 : E)) :=
    h ((1 : E), (0 : E)) (by simp only [hyperbolicPlaneForm_apply, map_one, map_zero, mul_zero,
      zero_mul, add_zero])
  exact one_ne_zero (congrArg Prod.fst hz)

/-- The $r$-fold orthogonal direct sum of hyperbolic Hermitian planes $\mathcal{H}^r$. -/
@[expose]
def wittHyperbolicForm (E : Type*) [CommSemiring E] (σ : E →+* E) (r : ℕ) :
    (Fin r → E × E) →ₛₗ[σ] (Fin r → E × E) →ₗ[E] E where
  toFun x :=
    { toFun := fun y ↦ ∑ i : Fin r, hyperbolicPlaneForm E σ (x i) (y i)
      map_add' := fun y₁ y₂ ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        dsimp
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change ∑ i : Fin r, hyperbolicPlaneForm E σ ((x₁ + x₂) i) (y i) =
      (∑ i : Fin r, hyperbolicPlaneForm E σ (x₁ i) (y i)) +
        ∑ i : Fin r, hyperbolicPlaneForm E σ (x₂ i) (y i)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, map_add, LinearMap.add_apply]
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]

@[simp, grind =]
theorem wittHyperbolicForm_apply (E : Type*) [CommSemiring E] (σ : E →+* E) (r : ℕ)
    (x y : Fin r → E × E) :
    wittHyperbolicForm E σ r x y = ∑ i : Fin r, hyperbolicPlaneForm E σ (x i) (y i) := rfl

theorem isSymm_wittHyperbolicForm (hσ : Function.Involutive σ) (r : ℕ) :
    (wittHyperbolicForm E σ r).IsSymm := ⟨fun x y ↦ by
  simp only [wittHyperbolicForm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (isSymm_hyperbolicPlaneForm hσ).eq (x i) (y i)⟩

theorem nondegenerate_wittHyperbolicForm (hσ : Function.Involutive σ) (r : ℕ) :
    (wittHyperbolicForm E σ r).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · funext i
    have hi := hx (Pi.single i ((1, 0) : E × E))
    have hi2 := hx (Pi.single i ((0, 1) : E × E))
    simp only [wittHyperbolicForm_apply] at hi hi2
    rw [Finset.sum_eq_single i] at hi hi2
    · simp only [Pi.single_eq_same, hyperbolicPlaneForm_apply, mul_zero, mul_one, add_zero,
        zero_add] at hi hi2
      have h1 : (x i).1 = 0 := by simpa [hσ _] using congrArg σ hi2
      have h2 : (x i).2 = 0 := by simpa [hσ _] using congrArg σ hi
      exact Prod.ext h1 h2
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ i)).elim
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · funext i
    have hi := hy (Pi.single i ((1, 0) : E × E))
    have hi2 := hy (Pi.single i ((0, 1) : E × E))
    simp only [wittHyperbolicForm_apply] at hi hi2
    rw [Finset.sum_eq_single i] at hi hi2
    · simp only [Pi.single_eq_same, hyperbolicPlaneForm_apply, map_one, map_zero, one_mul,
        zero_mul, add_zero, zero_add] at hi hi2
      exact Prod.ext hi2 hi
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ i)).elim
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ i)).elim

/-- Hyperbolic plane extraction: every nonzero isotropic vector $v \in V$ embeds into a
hyperbolic plane $S = \mathrm{span}_E\{v, w\} \simeq \mathcal{H}$ splitting orthogonally as
$V = S \oplus S^\perp$. -/
theorem exists_hyperbolicPlane_splitting
    (hσ : Function.Involutive σ) (hσ_ne : σ ≠ RingHom.id E)
    {B : V →ₛₗ[σ] V →ₗ[E] E} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {v : V} (hv0 : v ≠ 0) (hviso : B v v = 0) :
    ∃ w : V, B v w = 1 ∧ B w w = 0 ∧
      let S := Submodule.span E ({v, w} : Set V)
      IsCompl S (S.orthogonalBilin B) ∧
      Nonempty (SesqIsometryEquiv (B.domRestrict₁₂ S S) (hyperbolicPlaneForm E σ)) := by
  have hnot : ¬ ∀ u : V, B v u = 0 := fun h ↦ hv0 (hnd.1 v h)
  push Not at hnot
  obtain ⟨u, hvu⟩ := hnot
  let u' : V := (B v u)⁻¹ • u
  have hvu' : B v u' = 1 := by
    simp only [u', map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hvu
  have hu'sym : σ (B u' u') = B u' u' := hB.eq u' u'
  obtain ⟨c, hc⟩ := RingHom.exists_add_map_eq_of_map_eq hσ hσ_ne hu'sym
  let w : V := u' - c • v
  have hvw : B v w = 1 := by
    simp only [w, map_sub, map_smul, smul_eq_mul, hvu', hviso, mul_zero, sub_zero]
  have hwv : B w v = 1 := by
    rw [← hB.eq v w, hvw, map_one]
  have hww : B w w = 0 := by
    calc B w w = B (u' - c • v) (u' - c • v) := rfl
      _ = B u' u' - c * B u' v - σ c * B v u' + σ c * c * B v v := by
        simp only [map_sub, map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring
      _ = B u' u' - (c + σ c) := by
        have huv1 : B u' v = 1 := by rw [← hB.eq v u', hvu', map_one]
        rw [huv1, hvu', hviso, mul_one, mul_one, mul_zero, add_zero]
        ring
      _ = 0 := by rw [hc, sub_self]
  refine ⟨w, hvw, hww, ?_⟩
  let S := Submodule.span E ({v, w} : Set V)
  have hli : LinearIndependent E ![v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hsum : a 0 • v + a 1 • w = 0 := by simpa [Fin.sum_univ_two] using ha
    have hv_test : B w (a 0 • v + a 1 • w) = 0 := by rw [hsum, map_zero]
    have hw_test : B v (a 0 • v + a 1 • w) = 0 := by rw [hsum, map_zero]
    simp only [map_add, map_smul, smul_eq_mul, hww, hwv, hviso, hvw, mul_one, mul_zero,
      add_zero, zero_add] at hv_test hw_test
    fin_cases i <;> assumption
  have hS_set : Set.range ![v, w] = {v, w} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hS_span : Submodule.span E (Set.range ![v, w]) = S := by
    rw [hS_set]
  let bS : Basis (Fin 2) E S :=
    (Basis.span hli).map (LinearEquiv.ofEq _ _ hS_span)
  have hbS0 : (bS 0 : V) = v := by
    change ((Basis.span hli 0 : Submodule.span E (Set.range ![v, w])) : V) = v
    exact congrArg Subtype.val (Basis.span_apply hli 0)
  have hbS1 : (bS 1 : V) = w := by
    change ((Basis.span hli 1 : Submodule.span E (Set.range ![v, w])) : V) = w
    exact congrArg Subtype.val (Basis.span_apply hli 1)
  have hS_nd : (B.domRestrict₁₂ S S).Nondegenerate := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have h0 : B (x : V) v = 0 := by
        simpa only [LinearMap.domRestrict₁₂_apply, hbS0] using hx (bS 0)
      have h1 : B (x : V) w = 0 := by
        simpa only [LinearMap.domRestrict₁₂_apply, hbS1] using hx (bS 1)
      have hrepr := bS.sum_repr x
      rw [Fin.sum_univ_two] at hrepr
      have hcoe : (x : V) = bS.repr x 0 • v + bS.repr x 1 • w := by
        simpa only [Submodule.coe_add, SetLike.val_smul, hbS0, hbS1] using
          congrArg Subtype.val hrepr.symm
      rw [hcoe] at h0 h1
      simp only [map_add, map_smulₛₗ, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hviso, hwv, hvw, hww, mul_zero, zero_add,
        add_zero, mul_one] at h0 h1
      have hc0 : bS.repr x 0 = 0 := by simpa [hσ _] using congrArg σ h1
      have hc1 : bS.repr x 1 = 0 := by simpa [hσ _] using congrArg σ h0
      apply Subtype.ext
      rw [hcoe, hc0, hc1, zero_smul, zero_smul, add_zero]
      rfl
    · have h0 : B v (y : V) = 0 := by
        simpa only [LinearMap.domRestrict₁₂_apply, hbS0] using hy (bS 0)
      have h1 : B w (y : V) = 0 := by
        simpa only [LinearMap.domRestrict₁₂_apply, hbS1] using hy (bS 1)
      have hrepr := bS.sum_repr y
      rw [Fin.sum_univ_two] at hrepr
      have hcoe : (y : V) = bS.repr y 0 • v + bS.repr y 1 • w := by
        simpa only [Submodule.coe_add, SetLike.val_smul, hbS0, hbS1] using
          congrArg Subtype.val hrepr.symm
      rw [hcoe] at h0 h1
      simp only [map_add, map_smul, smul_eq_mul, hviso, hvw, hwv, hww, mul_zero, zero_add,
        add_zero, mul_one] at h0 h1
      apply Subtype.ext
      rw [hcoe, h1, h0, zero_smul, zero_smul, add_zero]
      rfl
  have hcompl : IsCompl S (S.orthogonalBilin B) := by
    refine isCompl_iff.mpr ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro z ⟨hzS, hzO⟩
      have hz_nd : (⟨z, hzS⟩ : S) = 0 := by
        apply hS_nd.2
        intro y
        exact hzO (y : V) y.2
      exact congrArg Subtype.val hz_nd
    · rw [codisjoint_iff, eq_top_iff]
      intro z _
      let s : V := B w z • v + B v z • w
      have hsS : s ∈ S :=
        Submodule.add_mem S (Submodule.smul_mem S _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem S _ (Submodule.subset_span (by simp)))
      have hz_sub : z - s ∈ S.orthogonalBilin B := by
        rw [Submodule.mem_orthogonalBilin]
        intro u hu
        have hrepr := bS.sum_repr ⟨u, hu⟩
        rw [Fin.sum_univ_two] at hrepr
        have hu_eq : u = bS.repr ⟨u, hu⟩ 0 • v + bS.repr ⟨u, hu⟩ 1 • w := by
          simpa only [Submodule.coe_add, SetLike.val_smul, hbS0, hbS1] using
            congrArg Subtype.val hrepr.symm
        rw [hu_eq]
        have hvs : B v s = B v z := by simp [s, map_add, map_smul, hviso, hvw]
        have hws : B w s = B w z := by simp [s, map_add, map_smul, hwv, hww]
        simp only [map_add, map_sub, map_smulₛₗ, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, hvs, hws, sub_self]
      have hz_eq : z = s + (z - s) := by abel
      rw [hz_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hsS) (Submodule.mem_sup_right hz_sub)
  refine ⟨hcompl, ⟨?_⟩⟩
  let e : S ≃ₗ[E] E × E :=
    { toFun := fun x ↦ (bS.repr x 0, bS.repr x 1)
      invFun := fun p ↦ p.1 • bS 0 + p.2 • bS 1
      left_inv := fun x ↦ by
        have h := bS.sum_repr x
        rw [Fin.sum_univ_two] at h
        exact h
      right_inv := fun p ↦ by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by ext <;> simp }
  refine ⟨e, fun x y ↦ ?_⟩
  have hx := bS.sum_repr x
  have hy := bS.sum_repr y
  rw [Fin.sum_univ_two] at hx hy
  have hx_coe : (x : V) = bS.repr x 0 • v + bS.repr x 1 • w := by
    simpa only [Submodule.coe_add, SetLike.val_smul, hbS0, hbS1] using
      congrArg Subtype.val hx.symm
  have hy_coe : (y : V) = bS.repr y 0 • v + bS.repr y 1 • w := by
    simpa only [Submodule.coe_add, SetLike.val_smul, hbS0, hbS1] using
      congrArg Subtype.val hy.symm
  change hyperbolicPlaneForm E σ (bS.repr x 0, bS.repr x 1) (bS.repr y 0, bS.repr y 1) =
    B (x : V) (y : V)
  conv_rhs => rw [hx_coe, hy_coe]
  simp only [hyperbolicPlaneForm_apply, map_add, map_smul, map_smulₛₗ, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hviso, hvw, hwv, hww, mul_zero, zero_add, add_zero]
  ring

private lemma nondegenerate_domRestrict_of_isCompl {B : V →ₛₗ[σ] V →ₗ[E] E}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {S : Submodule E V}
    (hcompl : IsCompl S (S.orthogonalBilin B)) :
    (B.domRestrict₁₂ (S.orthogonalBilin B) (S.orthogonalBilin B)).Nondegenerate := by
  let U := S.orthogonalBilin B
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · apply Subtype.ext
    apply hnd.1 (u : V)
    intro y
    have hy_sup : y ∈ S ⊔ U := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hy_sup with ⟨s, hs, t, ht, rfl⟩
    rw [map_add]
    have hs0 : B (u : V) s = 0 := by rw [← hB.eq s (u : V), u.2 s hs, map_zero]
    have ht0 : B (u : V) t = 0 := hu ⟨t, ht⟩
    rw [hs0, ht0, add_zero]
  · apply Subtype.ext
    apply hnd.2 (u : V)
    intro y
    have hy_sup : y ∈ S ⊔ U := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hy_sup with ⟨s, hs, t, ht, rfl⟩
    rw [map_add, LinearMap.add_apply]
    have hs0 : B s (u : V) = 0 := u.2 s hs
    have ht0 : B t (u : V) = 0 := hu ⟨t, ht⟩
    rw [hs0, ht0, add_zero]

/-- **Inductive Hermitian Witt Decomposition**: every finite-dimensional nondegenerate Hermitian
space $(V, B)$ over $(E, \sigma)$ decomposes isometrically as $\mathcal{H}^r \perp V_{\mathrm{an}}$
with $V_{\mathrm{an}}$ anisotropic and $2r + \dim_E V_{\mathrm{an}} = \dim_E V$. -/
theorem exists_wittDecomposition [FiniteDimensional E V]
    (hσ : Function.Involutive σ) (hσ_ne : σ ≠ RingHom.id E)
    {B : V →ₛₗ[σ] V →ₗ[E] E} (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    ∃ (r : ℕ) (Vₐ : Type uV) (_ : AddCommGroup Vₐ) (_ : Module E Vₐ) (_ : FiniteDimensional E Vₐ)
      (Bₐ : Vₐ →ₛₗ[σ] Vₐ →ₗ[E] E),
      Bₐ.IsSymm ∧ Bₐ.Nondegenerate ∧ IsAnisotropicHermitian Bₐ ∧
      2 * r + Module.finrank E Vₐ = Module.finrank E V ∧
      Nonempty (SesqIsometryEquiv (sesqProd (wittHyperbolicForm E σ r) Bₐ) B) := by
  classical
  suffices h : ∀ d : ℕ, ∀ (W : Type uV) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (BW : W →ₛₗ[σ] W →ₗ[E] E), BW.IsSymm → BW.Nondegenerate →
      Module.finrank E W = d →
      ∃ (r : ℕ) (Vₐ : Type uV) (_ : AddCommGroup Vₐ) (_ : Module E Vₐ)
        (_ : FiniteDimensional E Vₐ) (Bₐ : Vₐ →ₛₗ[σ] Vₐ →ₗ[E] E),
        Bₐ.IsSymm ∧ Bₐ.Nondegenerate ∧ IsAnisotropicHermitian Bₐ ∧
        2 * r + Module.finrank E Vₐ = d ∧
        Nonempty (SesqIsometryEquiv (sesqProd (wittHyperbolicForm E σ r) Bₐ) BW) by
    exact h (Module.finrank E V) V B hB hnd rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W _ _ _ BW hBW hndW hdim
    by_cases haniso : IsAnisotropicHermitian BW
    · refine ⟨0, W, inferInstance, inferInstance, inferInstance, BW, hBW, hndW, haniso,
        by simpa using hdim, ?_⟩
      let e0 : ((Fin 0 → E × E) × W) ≃ₗ[E] W :=
        { toFun := Prod.snd
          invFun := fun w ↦ (0, w)
          left_inv := fun p ↦ Prod.ext (funext fun i ↦ i.elim0) rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      refine ⟨⟨e0, fun x y ↦ ?_⟩⟩
      change BW x.2 y.2 = wittHyperbolicForm E σ 0 x.1 y.1 + BW x.2 y.2
      simp [wittHyperbolicForm_apply]
    · rw [isAnisotropicHermitian_iff] at haniso
      push Not at haniso
      obtain ⟨v, hviso, hv0⟩ := haniso
      obtain ⟨w, _, _, hcompl, ⟨eS⟩⟩ :=
        exists_hyperbolicPlane_splitting hσ hσ_ne hBW hndW hv0 hviso
      let S := Submodule.span E ({v, w} : Set W)
      let U := S.orthogonalBilin BW
      have hSU_dim := Submodule.finrank_sup_add_finrank_inf_eq S U
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hSU_dim
      have hS_dim : Module.finrank E S = 2 := by
        rw [LinearEquiv.finrank_eq eS.toLinearEquiv]
        simp [Module.finrank_prod, Module.finrank_self]
      have hU_dim : Module.finrank E U = d - 2 := by omega
      have hU_lt : d - 2 < d := by omega
      have hU_symm : (BW.domRestrict₁₂ U U).IsSymm := ⟨fun x y ↦ hBW.eq x.1 y.1⟩
      have hU_nd : (BW.domRestrict₁₂ U U).Nondegenerate :=
        nondegenerate_domRestrict_of_isCompl hBW hndW hcompl
      obtain ⟨r, Vₐ, _, _, _, Bₐ, hBₐ_symm, hBₐ_nd, hBₐ_aniso, hdim_r, ⟨eU⟩⟩ :=
        ih (d - 2) hU_lt U (BW.domRestrict₁₂ U U) hU_symm hU_nd hU_dim
      refine ⟨r + 1, Vₐ, inferInstance, inferInstance, inferInstance, Bₐ, hBₐ_symm, hBₐ_nd,
        hBₐ_aniso, by omega, ⟨?_⟩⟩
      let eSplit : ((Fin (r + 1) → E × E) × Vₐ) ≃ₗ[E] S × U :=
        { toFun := fun p ↦ (eS.symm (p.1 0), eU ((fun i : Fin r ↦ p.1 i.succ, p.2)))
          invFun := fun q ↦ (Fin.cons (eS q.1) (eU.symm q.2).1, (eU.symm q.2).2)
          left_inv := fun p ↦ Prod.ext (funext fun i ↦ by
            induction i using Fin.cases with
            | zero => simp [eS.apply_symm_apply]
            | succ j => simp [eU.symm_apply_apply]) (by simp [eU.symm_apply_apply])
          right_inv := fun q ↦ by
            ext1
            · simp [eS.symm_apply_apply]
            · simp [eU.apply_symm_apply]
          map_add' := fun p₁ p₂ ↦ Prod.ext (map_add eS.symm (p₁.1 0) (p₂.1 0))
            (map_add eU (fun i ↦ p₁.1 i.succ, p₁.2) (fun i ↦ p₂.1 i.succ, p₂.2))
          map_smul' := fun c p ↦ Prod.ext (map_smul eS.symm c (p.1 0))
            (map_smul eU c (fun i ↦ p.1 i.succ, p.2)) }
      refine ⟨eSplit.trans (Submodule.prodEquivOfIsCompl S U hcompl), fun x y ↦ ?_⟩
      change BW ((eS.symm (x.1 0) : W) + (eU (fun i : Fin r ↦ x.1 i.succ, x.2) : W))
        ((eS.symm (y.1 0) : W) + (eU (fun i : Fin r ↦ y.1 i.succ, y.2) : W)) =
        wittHyperbolicForm E σ (r + 1) x.1 y.1 + Bₐ x.2 y.2
      have hO1 : BW (eS.symm (x.1 0) : W) (eU (fun i : Fin r ↦ y.1 i.succ, y.2) : W) = 0 :=
        (eU (fun i : Fin r ↦ y.1 i.succ, y.2)).2 _ (eS.symm (x.1 0)).2
      have hO2 : BW (eU (fun i : Fin r ↦ x.1 i.succ, x.2) : W) (eS.symm (y.1 0) : W) = 0 := by
        rw [← hBW.eq, (eU (fun i : Fin r ↦ x.1 i.succ, x.2)).2 _ (eS.symm (y.1 0)).2, map_zero]
      rw [map_add BW, LinearMap.add_apply, map_add, map_add, hO1, hO2, add_zero, zero_add]
      have heS_eq : BW (eS.symm (x.1 0) : W) (eS.symm (y.1 0) : W) =
          hyperbolicPlaneForm E σ (x.1 0) (y.1 0) :=
        eS.symm.map_app (x.1 0) (y.1 0)
      have heU_eq : BW (eU (fun i : Fin r ↦ x.1 i.succ, x.2) : W)
          (eU (fun i : Fin r ↦ y.1 i.succ, y.2) : W) =
          wittHyperbolicForm E σ r (fun i ↦ x.1 i.succ) (fun i ↦ y.1 i.succ) + Bₐ x.2 y.2 :=
        eU.map_app (fun i ↦ x.1 i.succ, x.2) (fun i ↦ y.1 i.succ, y.2)
      rw [heS_eq, heU_eq, wittHyperbolicForm_apply, wittHyperbolicForm_apply, Fin.sum_univ_succ]
      ring


/-- The Witt index $r_V$ of a Hermitian space $(V, B)$, defined as the maximum dimension of a
totally isotropic $E$-subspace of $V$. -/
@[expose]
def hermitianWittIndex (B : V →ₛₗ[σ] V →ₗ[E] E) : ℕ :=
  sSup {d : ℕ | ∃ W : Submodule E V, W.IsTotallyIsotropic B ∧ Module.finrank E W = d}

theorem hermitianWittIndex_def (B : V →ₛₗ[σ] V →ₗ[E] E) :
    hermitianWittIndex B =
      sSup {d : ℕ | ∃ W : Submodule E V, W.IsTotallyIsotropic B ∧ Module.finrank E W = d} := rfl

private lemma bddAbove_totallyIsotropic_finrank [FiniteDimensional E V]
    (B : V →ₛₗ[σ] V →ₗ[E] E) :
    BddAbove {d : ℕ | ∃ W : Submodule E V, W.IsTotallyIsotropic B ∧ Module.finrank E W = d} := by
  refine ⟨Module.finrank E V, fun d ⟨W, _, hd⟩ ↦ ?_⟩
  rw [← hd]
  exact Submodule.finrank_le W

theorem finrank_le_hermitianWittIndex [FiniteDimensional E V] {B : V →ₛₗ[σ] V →ₗ[E] E}
    {W : Submodule E V} (hW : W.IsTotallyIsotropic B) :
    Module.finrank E W ≤ hermitianWittIndex B :=
  le_csSup (bddAbove_totallyIsotropic_finrank B) ⟨W, hW, rfl⟩

theorem exists_totallyIsotropic_finrank_eq_hermitianWittIndex [FiniteDimensional E V]
    (B : V →ₛₗ[σ] V →ₗ[E] E) :
    ∃ W : Submodule E V, W.IsTotallyIsotropic B ∧ Module.finrank E W = hermitianWittIndex B := by
  have hne :
      {d : ℕ | ∃ W : Submodule E V, W.IsTotallyIsotropic B ∧ Module.finrank E W = d}.Nonempty :=
    ⟨0, ⊥, Submodule.isTotallyIsotropic_bot B, finrank_bot E V⟩
  exact Nat.sSup_mem hne (bddAbove_totallyIsotropic_finrank B)

/-- Bound $2 r_V \le \dim_E V$ on the Witt index of any finite-dimensional nondegenerate Hermitian
space: a totally isotropic subspace $W$ satisfies $W \le W^\perp$ and hence $2 \dim W \le \dim V$.
-/
theorem two_mul_hermitianWittIndex_le_finrank [FiniteDimensional E V]
    (hσ : Function.Involutive σ) {B : V →ₛₗ[σ] V →ₗ[E] E} (hnd : B.Nondegenerate) :
    2 * hermitianWittIndex B ≤ Module.finrank E V := by
  obtain ⟨W, hW, hdim⟩ := exists_totallyIsotropic_finrank_eq_hermitianWittIndex B
  have hle : W ≤ W.orthogonalBilin B := Submodule.isTotallyIsotropic_iff_le_orthogonalBilin.mp hW
  have hdim_le : Module.finrank E W ≤ Module.finrank E (W.orthogonalBilin B) :=
    Submodule.finrank_mono hle
  have hsum := finrank_add_finrank_orthogonalBilin hσ hnd W
  omega

/-- A sesquilinear space $(V, B)$ is anisotropic if and only if its Witt index is $0$. -/
theorem hermitianWittIndex_eq_zero_iff [FiniteDimensional E V]
    {B : V →ₛₗ[σ] V →ₗ[E] E} :
    hermitianWittIndex B = 0 ↔ IsAnisotropicHermitian B := by
  constructor
  · intro h0 v hv
    by_contra hv0
    let S := Submodule.span E ({v} : Set V)
    have hS_iso : S.IsTotallyIsotropic B := by
      rw [Submodule.isTotallyIsotropic_iff]
      intro x hx y hy
      rw [Submodule.mem_span_singleton] at hx hy
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, hv, mul_zero]
    have hS_pos : 0 < Module.finrank E S := by
      rw [finrank_span_singleton hv0]
      exact Nat.zero_lt_one
    have hle := finrank_le_hermitianWittIndex hS_iso
    omega
  · intro haniso
    obtain ⟨W, hW, hdim⟩ := exists_totallyIsotropic_finrank_eq_hermitianWittIndex B
    have hW_bot : W = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      exact haniso v ((Submodule.isTotallyIsotropic_iff.mp hW) v hv v hv)
    rw [← hdim, hW_bot, finrank_bot]

private lemma le_hermitianWittIndex_of_wittDecomposition [FiniteDimensional E V]
    {r : ℕ} {Vₐ : Type*} [AddCommGroup Vₐ] [Module E Vₐ]
    {Bₐ : Vₐ →ₛₗ[σ] Vₐ →ₗ[E] E} {B : V →ₛₗ[σ] V →ₗ[E] E}
    (e : SesqIsometryEquiv (sesqProd (wittHyperbolicForm E σ r) Bₐ) B) :
    r ≤ hermitianWittIndex B := by
  let L0 : Submodule E ((Fin r → E × E) × Vₐ) :=
    Submodule.span E (Set.range fun i : Fin r ↦ (Pi.single i ((1, 0) : E × E), (0 : Vₐ)))
  let L := L0.map (e : ((Fin r → E × E) × Vₐ) →ₗ[E] V)
  have hL_iso : L.IsTotallyIsotropic B := by
    rw [Submodule.isTotallyIsotropic_iff]
    intro x hx y hy
    rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨y', hy', rfl⟩
    change B (e x') (e y') = 0
    rw [e.map_app x' y']
    have hL0 : ∀ z ∈ L0, ∀ w ∈ L0, sesqProd (wittHyperbolicForm E σ r) Bₐ z w = 0 := by
      intro z hz w hw
      refine Submodule.span_induction (p := fun z _ ↦
        ∀ w ∈ L0, sesqProd (wittHyperbolicForm E σ r) Bₐ z w = 0) ?_ ?_ ?_ ?_ hz w hw
      · rintro _ ⟨i, rfl⟩ w hw
        refine Submodule.span_induction (p := fun w _ ↦
          sesqProd (wittHyperbolicForm E σ r) Bₐ (Pi.single i (1, 0), 0) w = 0) ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨j, rfl⟩
          simp only [sesqProd_apply, wittHyperbolicForm_apply, map_zero, add_zero]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hki : k = i <;> by_cases hkj : k = j <;>
            simp [hki, hkj, Pi.single_apply, hyperbolicPlaneForm_apply] <;>
            split_ifs <;> simp
        · simp
        · intro a b _ _ ha hb; simp [map_add, ha, hb]
        · intro c a _ ha; simp [map_smul, ha]
      · intro w _; simp
      · intro a b _ _ ha hb w hw; simp [map_add, ha w hw, hb w hw]
      · intro c a _ ha w hw; simp [map_smulₛₗ, ha w hw]
    exact hL0 x' hx' y' hy'
  have hli : LinearIndependent E (fun i : Fin r ↦ e (Pi.single i ((1, 0) : E × E), (0 : Vₐ))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : e (∑ j : Fin r, c j • (Pi.single j ((1, 0) : E × E), (0 : Vₐ))) = 0 := by
      rw [map_sum]
      simp_rw [map_smul]
      exact hc
    have h0 : (∑ j : Fin r, c j • (Pi.single j ((1, 0) : E × E), (0 : Vₐ))) = 0 := by
      apply e.toLinearEquiv.injective
      rw [SesqIsometryEquiv.coe_toLinearEquiv, map_zero]
      exact hc'
    have hi0 := congrArg (fun p : (Fin r → E × E) × Vₐ ↦ (p.1 i).1) h0
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, Prod.fst_zero, Pi.zero_apply] at hi0
    simpa [apply_ite Prod.fst] using hi0
  have hL_eq : L = Submodule.span E
      (Set.range fun i : Fin r ↦ e (Pi.single i ((1, 0) : E × E), (0 : Vₐ))) := by
    dsimp only [L, L0]
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hL_dim : Module.finrank E L = r := by
    rw [hL_eq, finrank_span_eq_card hli, Fintype.card_fin]
  rw [← hL_dim]
  exact finrank_le_hermitianWittIndex hL_iso

/-- **Uniqueness of Witt Decomposition Index**: any Witt decomposition
$\mathcal{H}^r \perp V_{\mathrm{an}} \simeq V$ satisfies $r = r_V$ (`hermitianWittIndex B`) and
$\dim_E V = 2 r_V + \dim_E V_{\mathrm{an}}$. -/
theorem exists_wittDecomposition_with_wittIndex [FiniteDimensional E V]
    (hσ : Function.Involutive σ) (hσ_ne : σ ≠ RingHom.id E)
    {B : V →ₛₗ[σ] V →ₗ[E] E} (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    ∃ (Vₐ : Type uV) (_ : AddCommGroup Vₐ) (_ : Module E Vₐ) (_ : FiniteDimensional E Vₐ)
      (Bₐ : Vₐ →ₛₗ[σ] Vₐ →ₗ[E] E),
      Bₐ.IsSymm ∧ Bₐ.Nondegenerate ∧ IsAnisotropicHermitian Bₐ ∧
      2 * hermitianWittIndex B + Module.finrank E Vₐ = Module.finrank E V ∧
      Nonempty (SesqIsometryEquiv (sesqProd (wittHyperbolicForm E σ (hermitianWittIndex B)) Bₐ)
        B) := by
  obtain ⟨r, Vₐ, _, _, _, Bₐ, hBₐ_symm, hBₐ_nd, hBₐ_aniso, hdim, ⟨e⟩⟩ :=
    exists_wittDecomposition hσ hσ_ne hB hnd
  have hr_le : r ≤ hermitianWittIndex B := le_hermitianWittIndex_of_wittDecomposition e
  have hr_ge : hermitianWittIndex B ≤ r := by
    obtain ⟨W, hW, hdimW⟩ := exists_totallyIsotropic_finrank_eq_hermitianWittIndex B
    let A : W →ₗ[E] (Fin r → E) :=
      { toFun := fun w i ↦ ((e.symm w.1).1 i).1
        map_add' := fun w₁ w₂ ↦ by ext i; simp
        map_smul' := fun c w ↦ by ext i; simp }
    let C : LinearMap.ker A →ₗ[E] (Fin r → E) :=
      { toFun := fun w i ↦ ((e.symm w.1.1).1 i).2
        map_add' := fun w₁ w₂ ↦ by ext i; simp
        map_smul' := fun c w ↦ by ext i; simp }
    have hK_snd : ∀ w : LinearMap.ker A, (e.symm w.1.1).2 = 0 := by
      intro w
      apply hBₐ_aniso
      have hw_iso : B w.1.1 w.1.1 = 0 :=
        Submodule.isTotallyIsotropic_iff.mp hW w.1.1 w.1.2 w.1.1 w.1.2
      have he_eq := e.symm.map_app w.1.1 w.1.1
      rw [hw_iso] at he_eq
      have hw_fst : ∀ i : Fin r, ((e.symm w.1.1).1 i).1 = 0 := fun i ↦ congrFun w.2 i
      have hhyp0 : wittHyperbolicForm E σ r (e.symm w.1.1).1 (e.symm w.1.1).1 = 0 := by
        rw [wittHyperbolicForm_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [hyperbolicPlaneForm_apply, hw_fst i]
      simp only [sesqProd_apply, hhyp0, zero_add] at he_eq
      exact he_eq
    have hC_inj : Function.Injective C := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      apply Subtype.ext; apply Subtype.ext
      apply e.symm.toLinearEquiv.injective
      change e.symm w.1.1 = e.symm (0 : V)
      rw [map_zero]
      exact Prod.ext (funext fun i ↦ Prod.ext (congrFun w.2 i) (congrFun hw i)) (hK_snd w)
    have hC_dim : Module.finrank E (LinearMap.ker A) ≤ Module.finrank E (LinearMap.range C) := by
      rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective C hC_inj)]
    let P : (Fin r → E) →ₛₗ[σ] (Fin r → E) →ₗ[E] E :=
      { toFun := fun u ↦
          { toFun := fun v ↦ ∑ i : Fin r, σ (u i) * v i
            map_add' := fun v₁ v₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun a v ↦ by
              dsimp
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
          dsimp
          simp only [map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a u ↦ LinearMap.ext fun v ↦ by
          dsimp
          simp only [map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring }
    have hP_nd : P.Nondegenerate := by
      refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
      · ext i
        have hi := hu (Pi.single i 1)
        simp only [P, LinearMap.coe_mk, AddHom.coe_mk] at hi
        rw [Finset.sum_eq_single i] at hi
        · simp only [Pi.single_eq_same, mul_one] at hi
          simpa [hσ (u i)] using congrArg σ hi
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · ext i
        have hi := hv (Pi.single i 1)
        simp only [P, LinearMap.coe_mk, AddHom.coe_mk] at hi
        rw [Finset.sum_eq_single i] at hi
        · simpa using hi
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ i)).elim
    have horth : LinearMap.range C ≤ (LinearMap.range A).orthogonalBilin P := by
      rintro y ⟨w, rfl⟩
      rw [Submodule.mem_orthogonalBilin]
      rintro x ⟨z, rfl⟩
      have hzw : B z.1 w.1.1 = 0 := Submodule.isTotallyIsotropic_iff.mp hW z.1 z.2 w.1.1 w.1.2
      have he_eq := e.symm.map_app z.1 w.1.1
      rw [hzw] at he_eq
      have hw_fst : ∀ i : Fin r, ((e.symm w.1.1).1 i).1 = 0 := fun i ↦ congrFun w.2 i
      have hw_snd : (e.symm w.1.1).2 = 0 := hK_snd w
      simp only [sesqProd_apply, hw_snd, map_zero, add_zero, wittHyperbolicForm_apply,
        hyperbolicPlaneForm_apply] at he_eq
      change ∑ i : Fin r, σ (A z i) * C w i = 0
      simpa [A, C, hw_fst] using he_eq
    have hdim_sum := finrank_add_finrank_orthogonalBilin hσ hP_nd (LinearMap.range A)
    have hC_le : Module.finrank E (LinearMap.range C) ≤
        Module.finrank E ((LinearMap.range A).orthogonalBilin P) := Submodule.finrank_mono horth
    have hA_rk := LinearMap.finrank_range_add_finrank_ker A
    have hfin_r : Module.finrank E (Fin r → E) = r := Module.finrank_fin_fun E
    omega
  have hr_eq : r = hermitianWittIndex B := le_antisymm hr_le hr_ge
  subst hr_eq
  exact ⟨Vₐ, inferInstance, inferInstance, inferInstance, Bₐ, hBₐ_symm, hBₐ_nd, hBₐ_aniso, hdim,
    ⟨e⟩⟩

end HermitianWittDecomposition

/-! ### 2. Witt's Transitive Orbit Decomposition on $V^n$ and Stabilizers -/

section WittOrbits

variable {E : Type*} [Field E] {σ : E →+* E}
variable {V : Type*} [AddCommGroup V] [Module E V]

/-- The Hermitian Gram matrix $\beta(x) = (B(x_i, x_j))_{i, j} \in M_n(E)$ attached to an
$n$-tuple $x \in V^n$. -/
@[expose]
def gramMatrixTuple {n : ℕ} (B : V →ₛₗ[σ] V →ₗ[E] E) (x : Fin n → V) :
    Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j ↦ B (x i) (x j)

@[simp, grind =]
theorem gramMatrixTuple_apply {n : ℕ} (B : V →ₛₗ[σ] V →ₗ[E] E) (x : Fin n → V) (i j : Fin n) :
    gramMatrixTuple B x i j = B (x i) (x j) := rfl

/-- Hermitian symmetry of the Gram matrix: $(\beta(x)^\sigma)^T = \beta(x)$ when $B$ is
$\sigma$-symmetric. -/
theorem gramMatrixTuple_isHermitian {n : ℕ} {B : V →ₛₗ[σ] V →ₗ[E] E} (hB : B.IsSymm)
    (x : Fin n → V) :
    ((gramMatrixTuple B x).map σ)ᵀ = gramMatrixTuple B x := by
  ext i j
  simp only [transpose_apply, Matrix.map_apply, gramMatrixTuple_apply]
  exact hB.eq (x j) (x i)

/-- Isometry invariance of the Gram matrix under $U(V)$: $\beta(g \cdot x) = \beta(x)$. -/
theorem gramMatrixTuple_smul {n : ℕ} {B : V →ₛₗ[σ] V →ₗ[E] E}
    (g : sesqIsometryGroup B) (x : Fin n → V) :
    gramMatrixTuple B (fun i ↦ (g : V ≃ₗ[E] V) (x i)) = gramMatrixTuple B x := by
  ext i j
  simp only [gramMatrixTuple_apply]
  exact isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp g.2) (x i) (x j)

/-- Every $n$-tuple $x \in V^n$ whose Hermitian Gram matrix has nonzero determinant is
$E$-linearly independent (full rank $n$). -/
theorem linearIndependent_of_det_gramMatrixTuple_ne_zero {n : ℕ} (B : V →ₛₗ[σ] V →ₗ[E] E)
    {x : Fin n → V} (hdet : (gramMatrixTuple B x).det ≠ 0) :
    LinearIndependent E x := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : (gramMatrixTuple B x)ᵀ *ᵥ (σ ∘ c) = 0 := by
    ext j
    simp only [mulVec, dotProduct, transpose_apply, gramMatrixTuple_apply, Function.comp_apply,
      Pi.zero_apply]
    have h0 : B (∑ i : Fin n, c i • x i) (x j) = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
    rw [map_sum, LinearMap.sum_apply] at h0
    refine h0.symm ▸ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  have hdetT : ((gramMatrixTuple B x)ᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
  have hsc : σ ∘ c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
  intro i
  exact σ.injective (by simpa using congrFun hsc i)

/-- **Witt's Transitive Orbit Decomposition on Linearly Independent Tuples**: if two
$n$-tuples $x, y \in V^n$ are both $E$-linearly independent and have identical Hermitian Gram
matrices $\beta(x) = \beta(y)$, then there exists an isometry $g \in U(V, B)$ with
$g(x_i) = y_i$ for all $i$. -/
theorem exists_sesqIsometryGroup_tuple_eq_of_linearIndependent [FiniteDimensional E V]
    (hσ : Function.Involutive σ) (hσ_ne : σ ≠ RingHom.id E)
    {B : V →ₛₗ[σ] V →ₗ[E] E} (hB : B.IsSymm) (hnd : B.Nondegenerate) {n : ℕ}
    {x y : Fin n → V} (hx : LinearIndependent E x) (hy : LinearIndependent E y)
    (hgram : gramMatrixTuple B x = gramMatrixTuple B y) :
    ∃ g ∈ sesqIsometryGroup B, ∀ i : Fin n, g (x i) = y i := by
  let Sx := Submodule.span E (Set.range x)
  let bx : Basis (Fin n) E Sx := Basis.span hx
  let Sy := Submodule.span E (Set.range y)
  let by_ : Basis (Fin n) E Sy := Basis.span hy
  let f : Sx →ₗ[E] V := Submodule.subtype Sy ∘ₗ (bx.equiv by_ (Equiv.refl (Fin n))).toLinearMap
  have hfx : ∀ i : Fin n, f (bx i) = y i := fun i ↦ by
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap, Basis.equiv_apply, Equiv.refl_apply]
    exact congrArg Subtype.val (Basis.span_apply hy i)
  have hbx : ∀ i : Fin n, (bx i : V) = x i := fun i ↦
    congrArg Subtype.val (Basis.span_apply hx i)
  have hf_inj : Function.Injective f := by
    change Function.Injective (Subtype.val ∘ ⇑(bx.equiv by_ (Equiv.refl (Fin n))))
    exact Subtype.val_injective.comp (bx.equiv by_ (Equiv.refl (Fin n))).injective
  have hf_iso : ∀ u v : Sx, B (f u) (f v) = B (u : V) (v : V) := by
    intro u v
    have hu := bx.sum_repr u
    have hv := bx.sum_repr v
    have hu_coe : (u : V) = ∑ i : Fin n, bx.repr u i • x i := by
      simpa only [Submodule.coe_sum, SetLike.val_smul, hbx] using
        congrArg Subtype.val hu.symm
    have hv_coe : (v : V) = ∑ j : Fin n, bx.repr v j • x j := by
      simpa only [Submodule.coe_sum, SetLike.val_smul, hbx] using
        congrArg Subtype.val hv.symm
    have hfu : f u = ∑ i : Fin n, bx.repr u i • y i := by
      conv_lhs => rw [← hu, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hfx i]
    have hfv : f v = ∑ j : Fin n, bx.repr v j • y j := by
      conv_lhs => rw [← hv, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hfx j]
    rw [hu_coe, hv_coe, hfu, hfv]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    refine Finset.sum_congr rfl fun j _ ↦
      congrArg (bx.repr v j * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) E ↦ M i j) hgram
    simp only [gramMatrixTuple_apply] at hij
    rw [hij]
  obtain ⟨g, hg, hgx⟩ := hB.exists_sesqIsometryGroup_extend hσ hσ_ne hnd f hf_inj hf_iso
  refine ⟨g, hg, fun i ↦ ?_⟩
  calc g (x i) = g (bx i : V) := by rw [hbx i]
    _ = f (bx i) := hgx (bx i)
    _ = y i := hfx i

/-- Full-rank Witt orbit transitivity: if $\det \beta(x) \neq 0$ and $\beta(x) = \beta(y)$,
then $x$ and $y$ lie in the same $U(V, B)$-orbit. -/
theorem exists_sesqIsometryGroup_tuple_eq_of_det_ne_zero [FiniteDimensional E V]
    (hσ : Function.Involutive σ) (hσ_ne : σ ≠ RingHom.id E)
    {B : V →ₛₗ[σ] V →ₗ[E] E} (hB : B.IsSymm) (hnd : B.Nondegenerate) {n : ℕ}
    {x y : Fin n → V} (hdet : (gramMatrixTuple B x).det ≠ 0)
    (hgram : gramMatrixTuple B x = gramMatrixTuple B y) :
    ∃ g ∈ sesqIsometryGroup B, ∀ i : Fin n, g (x i) = y i := by
  have hx := linearIndependent_of_det_gramMatrixTuple_ne_zero B hdet
  have hy := linearIndependent_of_det_gramMatrixTuple_ne_zero B (by rwa [← hgram])
  exact exists_sesqIsometryGroup_tuple_eq_of_linearIndependent hσ hσ_ne hB hnd hx hy hgram

/-- Orthogonal complement $V_x^\perp$ of the span of an $n$-tuple $x \in V^n$. -/
@[expose]
def tupleOrthoCompl {n : ℕ} (B : V →ₛₗ[σ] V →ₗ[E] E) (x : Fin n → V) : Submodule E V :=
  (Submodule.span E (Set.range x)).orthogonalBilin B

theorem mem_tupleOrthoCompl_iff {n : ℕ} {B : V →ₛₗ[σ] V →ₗ[E] E} {x : Fin n → V} {v : V} :
    v ∈ tupleOrthoCompl B x ↔ ∀ i : Fin n, B (x i) v = 0 := by
  simp only [tupleOrthoCompl, Submodule.mem_orthogonalBilin]
  constructor
  · intro hv i; exact hv (x i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hi u hu
    refine Submodule.span_induction (p := fun u _ ↦ B u v = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simp [map_add, ha, hb])
      (fun c a _ ha ↦ by simp [map_smulₛₗ, ha]) hu
    rintro _ ⟨i, rfl⟩; exact hi i

/-- When $\det \beta(x) \neq 0$, $V$ splits orthogonally as $\mathrm{span}(x) \oplus V_x^\perp$
and $\dim_E V_x^\perp + n = \dim_E V$. -/
theorem isCompl_span_tupleOrthoCompl [FiniteDimensional E V]
    (hσ : Function.Involutive σ) {B : V →ₛₗ[σ] V →ₗ[E] E} (hnd : B.Nondegenerate) {n : ℕ}
    {x : Fin n → V} (hdet : (gramMatrixTuple B x).det ≠ 0) :
    IsCompl (Submodule.span E (Set.range x)) (tupleOrthoCompl B x) ∧
      Module.finrank E (tupleOrthoCompl B x) + n = Module.finrank E V := by
  have hli := linearIndependent_of_det_gramMatrixTuple_ne_zero B hdet
  let S := Submodule.span E (Set.range x)
  let bx : Basis (Fin n) E S := Basis.span hli
  have hbx : ∀ i : Fin n, (bx i : V) = x i := fun i ↦ by rw [Basis.span_apply hli i]
  have hS_dim : Module.finrank E S = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hsum_dim := finrank_add_finrank_orthogonalBilin hσ hnd S
  change Module.finrank E S + Module.finrank E (tupleOrthoCompl B x) = Module.finrank E V
    at hsum_dim
  rw [hS_dim, add_comm] at hsum_dim
  have hdisj : Disjoint S (tupleOrthoCompl B x) := by
    rw [disjoint_iff, eq_bot_iff]
    intro v ⟨hvS, hvO⟩
    have hv_sum := bx.sum_repr ⟨v, hvS⟩
    have hv_coe : v = ∑ i : Fin n, bx.repr ⟨v, hvS⟩ i • x i := by
      simpa only [Submodule.coe_sum, SetLike.val_smul, hbx] using
        congrArg Subtype.val hv_sum.symm
    have hmul : gramMatrixTuple B x *ᵥ (fun i ↦ bx.repr ⟨v, hvS⟩ i) = 0 := by
      ext i
      simp only [mulVec, dotProduct, gramMatrixTuple_apply, Pi.zero_apply]
      have hi := (mem_tupleOrthoCompl_iff.mp hvO) i
      rw [hv_coe, map_sum] at hi
      refine hi.symm ▸ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_smul, smul_eq_mul, mul_comm]
    have hc0 : (fun i ↦ bx.repr ⟨v, hvS⟩ i) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    rw [hv_coe]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [congrFun hc0 i, Pi.zero_apply, zero_smul]
  refine ⟨?_, hsum_dim⟩
  exact (Submodule.isCompl_iff_disjoint S (tupleOrthoCompl B x) (by omega)).mpr hdisj

/-- Stabilizer subgroup $\mathrm{Stab}_{U(V)}(x) = \{g \in U(V, B) \mid \forall i,\, g x_i = x_i\}$
of an $n$-tuple $x \in V^n$. -/
@[expose]
def tupleStabilizer {n : ℕ} (B : V →ₛₗ[σ] V →ₗ[E] E) (x : Fin n → V) :
    Subgroup (sesqIsometryGroup B) where
  carrier := {g | ∀ i : Fin n, (g : V ≃ₗ[E] V) (x i) = x i}
  mul_mem' {g₁ g₂} hg₁ hg₂ i := by
    change (g₁ : V ≃ₗ[E] V) ((g₂ : V ≃ₗ[E] V) (x i)) = x i
    rw [hg₂ i, hg₁ i]
  one_mem' i := rfl
  inv_mem' {g} hg i := by
    change (g⁻¹ : V ≃ₗ[E] V) (x i) = x i
    apply (g : V ≃ₗ[E] V).injective
    calc (g : V ≃ₗ[E] V) ((g⁻¹ : V ≃ₗ[E] V) (x i)) = x i :=
          (g : V ≃ₗ[E] V).apply_symm_apply (x i)
      _ = (g : V ≃ₗ[E] V) (x i) := (hg i).symm

@[grind =]
theorem mem_tupleStabilizer_iff {n : ℕ} {B : V →ₛₗ[σ] V →ₗ[E] E} {x : Fin n → V}
    {g : sesqIsometryGroup B} :
    g ∈ tupleStabilizer B x ↔ ∀ i : Fin n, (g : V ≃ₗ[E] V) (x i) = x i := Iff.rfl

/-- Stabilizer preservation of the orthogonal complement $V_x^\perp$. -/
theorem tupleStabilizer_mapsTo_orthoCompl {n : ℕ} {B : V →ₛₗ[σ] V →ₗ[E] E} {x : Fin n → V}
    {g : sesqIsometryGroup B} (hg : g ∈ tupleStabilizer B x) {v : V}
    (hv : v ∈ tupleOrthoCompl B x) :
    (g : V ≃ₗ[E] V) v ∈ tupleOrthoCompl B x := by
  rw [mem_tupleOrthoCompl_iff] at hv ⊢
  intro i
  calc B (x i) ((g : V ≃ₗ[E] V) v) = B ((g : V ≃ₗ[E] V) (x i)) ((g : V ≃ₗ[E] V) v) := by
        rw [hg i]
    _ = B (x i) v := isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp g.2) (x i) v
    _ = 0 := hv i

/-- **Stabilizer-Complement Isomorphism**: when $\det \beta(x) \neq 0$, restricting
$g \in \mathrm{Stab}_{U(V)}(x)$ to $V_x^\perp$ yields a group isomorphism
$\mathrm{Stab}_{U(V)}(x) \simeq^* U(V_x^\perp, B|_{V_x^\perp})$. -/
def tupleStabilizerEquivOrthoIsometry [FiniteDimensional E V]
    (hσ : Function.Involutive σ) {B : V →ₛₗ[σ] V →ₗ[E] E} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {n : ℕ} {x : Fin n → V} (hdet : (gramMatrixTuple B x).det ≠ 0) :
    tupleStabilizer B x ≃*
      sesqIsometryGroup (B.domRestrict₁₂ (tupleOrthoCompl B x) (tupleOrthoCompl B x)) :=
  let hcompl := (isCompl_span_tupleOrthoCompl hσ hnd hdet).1
  let S := Submodule.span E (Set.range x)
  { toFun := fun g ↦
      ⟨{ toFun := fun v ↦ ⟨(g.1 : V ≃ₗ[E] V) v.1, tupleStabilizer_mapsTo_orthoCompl g.2 v.2⟩
         invFun := fun v ↦
           ⟨(g.1⁻¹ : V ≃ₗ[E] V) v.1,
             tupleStabilizer_mapsTo_orthoCompl ((tupleStabilizer B x).inv_mem g.2) v.2⟩
         left_inv := fun v ↦ Subtype.ext ((g.1 : V ≃ₗ[E] V).symm_apply_apply v.1)
         right_inv := fun v ↦ Subtype.ext ((g.1 : V ≃ₗ[E] V).apply_symm_apply v.1)
         map_add' := fun u v ↦ Subtype.ext (map_add (g.1 : V ≃ₗ[E] V) u.1 v.1)
         map_smul' := fun c u ↦ Subtype.ext (map_smul (g.1 : V ≃ₗ[E] V) c u.1) },
       by
         intro u v
         exact isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp g.1.2) u.1 v.1⟩
    invFun := fun h ↦
      let eqv := Submodule.prodEquivOfIsCompl S (tupleOrthoCompl B x) hcompl
      let f : V ≃ₗ[E] V :=
        { toFun := fun v ↦
            (eqv.symm v).1.1 + ((h.1 : _ ≃ₗ[E] _) (eqv.symm v).2).1
          invFun := fun v ↦
            (eqv.symm v).1.1 + ((h.1⁻¹ : _ ≃ₗ[E] _) (eqv.symm v).2).1
          left_inv := fun v ↦ by
            set p := eqv.symm v
            have hp : p.1.1 + p.2.1 = v := eqv.apply_symm_apply v
            have hdecomp : eqv.symm (p.1.1 + ((h.1 : _ ≃ₗ[E] _) p.2).1) =
                (p.1, (h.1 : _ ≃ₗ[E] _) p.2) := by
              apply eqv.injective
              rw [eqv.apply_symm_apply]
              rfl
            dsimp only
            rw [hdecomp]
            have hinv := (h.1 : tupleOrthoCompl B x ≃ₗ[E] tupleOrthoCompl B x).symm_apply_apply p.2
            exact congrArg Subtype.val hinv ▸ hp
          right_inv := fun v ↦ by
            set p := eqv.symm v
            have hp : p.1.1 + p.2.1 = v := eqv.apply_symm_apply v
            have hdecomp : eqv.symm (p.1.1 + ((h.1⁻¹ : _ ≃ₗ[E] _) p.2).1) =
                (p.1, (h.1⁻¹ : _ ≃ₗ[E] _) p.2) := by
              apply eqv.injective
              rw [eqv.apply_symm_apply]
              rfl
            dsimp only
            rw [hdecomp]
            have hinv := (h.1 : tupleOrthoCompl B x ≃ₗ[E] tupleOrthoCompl B x).apply_symm_apply p.2
            exact congrArg Subtype.val hinv ▸ hp
          map_add' := fun u v ↦ by
            simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
          map_smul' := fun c u ↦ by
            simp only [map_smul, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add]; rfl }
      ⟨⟨f, by
        intro u v
        set pu := eqv.symm u
        set pv := eqv.symm v
        have hu : u = pu.1.1 + pu.2.1 := (eqv.apply_symm_apply u).symm
        have hv : v = pv.1.1 + pv.2.1 := (eqv.apply_symm_apply v).symm
        calc B (f u) (f v) = B (pu.1.1 + ((h.1 : _ ≃ₗ[E] _) pu.2).1)
                (pv.1.1 + ((h.1 : _ ≃ₗ[E] _) pv.2).1) := rfl
          _ = B pu.1.1 pv.1.1 + B ((h.1 : _ ≃ₗ[E] _) pu.2).1 ((h.1 : _ ≃ₗ[E] _) pv.2).1 := by
            simp only [map_add, LinearMap.add_apply]
            have h12 : B pu.1.1 ((h.1 : _ ≃ₗ[E] _) pv.2).1 = 0 :=
              ((h.1 : _ ≃ₗ[E] _) pv.2).2 pu.1.1 pu.1.2
            have h21 : B ((h.1 : _ ≃ₗ[E] _) pu.2).1 pv.1.1 = 0 := by
              rw [← hB.eq, ((h.1 : _ ≃ₗ[E] _) pu.2).2 pv.1.1 pv.1.2, map_zero]
            rw [h12, h21, add_zero, zero_add]
          _ = B pu.1.1 pv.1.1 + B pu.2.1 pv.2.1 := by
            congr 1; exact isSesqIsometry_iff.mp (mem_sesqIsometryGroup_iff.mp h.2) pu.2 pv.2
          _ = B (pu.1.1 + pu.2.1) (pv.1.1 + pv.2.1) := by
            simp only [map_add, LinearMap.add_apply]
            have h12 : B pu.1.1 pv.2.1 = 0 := pv.2.2 pu.1.1 pu.1.2
            have h21 : B pu.2.1 pv.1.1 = 0 := by rw [← hB.eq, pu.2.2 pv.1.1 pv.1.2, map_zero]
            rw [h12, h21, add_zero, zero_add]
          _ = B u v := by rw [← hu, ← hv]⟩,
       by
         intro i
         have hxi : eqv.symm (x i) = (⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩, 0) := by
           apply eqv.injective
           rw [eqv.apply_symm_apply]
           exact (add_zero (x i)).symm
         change (eqv.symm (x i)).1.1 + ((h.1 : _ ≃ₗ[E] _) (eqv.symm (x i)).2).1 = x i
         rw [hxi]; simp⟩
    left_inv := fun g ↦ by
      ext v
      let eqv := Submodule.prodEquivOfIsCompl S (tupleOrthoCompl B x) hcompl
      set p := eqv.symm v
      have hp : p.1.1 + p.2.1 = v := eqv.apply_symm_apply v
      have hgS : (g.1 : V ≃ₗ[E] V) p.1.1 = p.1.1 := by
        refine Submodule.span_induction (p := fun z _ ↦ (g.1 : V ≃ₗ[E] V) z = z) ?_
          (map_zero _) (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb])
          (fun c a _ ha ↦ by rw [map_smul, ha]) p.1.2
        rintro _ ⟨i, rfl⟩; exact g.2 i
      conv_rhs => rw [← hp, map_add, hgS]
      rfl
    right_inv := fun h ↦ by
      ext v
      let eqv := Submodule.prodEquivOfIsCompl S (tupleOrthoCompl B x) hcompl
      have hv : eqv.symm v.1 = (0, v) := by
        apply eqv.injective
        rw [eqv.apply_symm_apply]
        exact (zero_add v.1).symm
      change (eqv.symm v.1).1.1 + ((h.1 : _ ≃ₗ[E] _) (eqv.symm v.1).2).1 = (h.1 v).1
      rw [hv]; simp
    map_mul' := fun g₁ g₂ ↦ by ext v; rfl }

end WittOrbits

end PaperLib.UnitarySiegelWeil

end
