module

public import PaperLib.NumberTheory.DrinfeldModular.DrinfeldModule
public import PaperLib.NumberTheory.DrinfeldModular.GossPolynomials
public import PaperLib.NumberTheory.DrinfeldModular.PeriodDomain
public import PaperLib.NumberTheory.DrinfeldModular.ShimuraHecke

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Analytic Drinfeld Modules and Triangular Coefficient Relations

This module constructs the analytic Drinfeld $A$-module $\phi^\Lambda$ associated to any discrete
rank-$r$ $A$-lattice $\Lambda \subseteq C_\infty$ ($A = F[T]$) via the finite-quotient exponential
factorization `latticeExp_comp_image`:
$$\phi_a^\Lambda(X) = a \cdot e^{e^\Lambda(a^{-1}\Lambda)}(X), \qquad
  \phi_a^\Lambda\bigl(e^\Lambda(z)\bigr) = e^\Lambda(a z).$$

## Main results

* `DrinfeldModular.latticeDivisionSubspace`, `DrinfeldModular.finrank_latticeDivisionSubspace`:
  $e^\Lambda(a^{-1}\Lambda)$ is finite-dimensional over $F$ of dimension $r \cdot \deg a$.
* `DrinfeldModular.analyticDrinfeldPoly`, `DrinfeldModular.eval_analyticDrinfeldPoly_latticeExp`,
  `DrinfeldModular.analyticDrinfeldPoly_add`, `DrinfeldModular.analyticDrinfeldPoly_mul`,
  `DrinfeldModular.analyticDrinfeldPoly_scale`: ring homomorphism and scaling covariance of
  $\phi_a^\Lambda$.
* `DrinfeldModular.basicCoeffLattice`, `DrinfeldModular.discriminantLattice`,
  `DrinfeldModular.discriminantLattice_ne_zero`,
  `DrinfeldModular.analyticDrinfeldPoly_eq_drinfeldPoly`: identification of $\phi_a^\Lambda$ with
  the algebraic Drinfeld module `drinfeldPoly`.
* `DrinfeldModular.isExpEisensteinRel_lattice`, `DrinfeldModular.isDrinfeldCoeffRel_lattice`:
  analytic proofs of the triangular coefficient relations between $g_i$, $\alpha_i$, and $E_k$.
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped NNReal Pointwise PowerSeries Topology

namespace DrinfeldModular

/-! ### 1. Discreteness of Rank-$r$ $A$-Lattices and Division Subspaces -/

section LatticeDivision

variable {F : Type*} [Field F] [Finite F]

/-- Every $A$-lattice $\Lambda \subseteq C_\infty$ is discrete as an $F$-subspace. -/
theorem IsALattice.isDiscreteSubspace {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛ : IsALattice (F := F) Λ) :
    IsDiscreteSubspace (Λ.restrictScalars F) := fun R ↦ hΛ.2 R

/-- Every period lattice $\Lambda_{\boldsymbol{\omega}}$ of $\boldsymbol{\omega} \in \Psi^r$ is
discrete as an $F$-subspace of $C_\infty$. -/
theorem isDiscreteSubspace_periodLattice {r : ℕ} (ω : DrinfeldPsi F r) :
    IsDiscreteSubspace ((periodLattice ω.1).restrictScalars F) :=
  (isALattice_periodLattice ω).isDiscreteSubspace

/-- Every period lattice $\Lambda_{\boldsymbol{\omega}}$ of $\boldsymbol{\omega} \in \Omega^r$ is
discrete as an $F$-subspace of $C_\infty$. -/
theorem isDiscreteSubspace_periodLattice_omega {r : ℕ} (ω : DrinfeldOmega F r) :
    IsDiscreteSubspace ((periodLattice ω.1).restrictScalars F) :=
  isDiscreteSubspace_periodLattice ω.toPsi

/-- `algebraMap F[X] (InftyField F)` is injective. -/
theorem algebraMap_polynomial_inftyField_injective :
    Function.Injective (algebraMap F[X] (RatFunc.InftyField F)) := by
  intro a b hab
  by_contra hne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  have h0 : algebraMap F[X] (RatFunc.InftyField F) (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have hnorm : ‖algebraMap F[X] (RatFunc.InftyField F) (a - b)‖ =
      (Nat.card F : ℝ) ^ (a - b).natDegree :=
    RatFunc.InftyField.norm_polynomial F hsub
  rw [h0, norm_zero] at hnorm
  have hpos : (0 : ℝ) < (Nat.card F : ℝ) ^ (a - b).natDegree :=
    pow_pos (by exact_mod_cast Nat.card_pos (α := F)) _
  linarith

/-- `algebraMap F[X] (InftyComplex F)` is injective. -/
theorem algebraMap_polynomial_inftyComplex_injective :
    Function.Injective (algebraMap F[X] (RatFunc.InftyComplex F)) := by
  intro a b hab
  apply algebraMap_polynomial_inftyField_injective
  have h1 := IsScalarTower.algebraMap_apply F[X] (RatFunc.InftyField F)
    (RatFunc.InftyComplex F) a
  have h2 := IsScalarTower.algebraMap_apply F[X] (RatFunc.InftyField F)
    (RatFunc.InftyComplex F) b
  rw [h1, h2] at hab
  exact (algebraMap (RatFunc.InftyField F) (RatFunc.InftyComplex F)).injective hab

/-- For nonzero $a \in F[X]$, `algebraMap F[X] (InftyComplex F) a ≠ 0`. -/
theorem algebraMap_polynomial_inftyComplex_ne_zero {a : F[X]} (ha : a ≠ 0) :
    algebraMap F[X] (RatFunc.InftyComplex F) a ≠ 0 :=
  fun h ↦ ha (algebraMap_polynomial_inftyComplex_injective (h.trans (map_zero _).symm))

/-- For nonzero $a \in F[X]$, `algebraMap F[X] (InftyField F) a ≠ 0`. -/
theorem algebraMap_polynomial_inftyField_ne_zero {a : F[X]} (ha : a ≠ 0) :
    algebraMap F[X] (RatFunc.InftyField F) a ≠ 0 :=
  fun h ↦ ha (algebraMap_polynomial_inftyField_injective (h.trans (map_zero _).symm))

/-- Every period lattice $\Lambda_{\boldsymbol{\omega}}$ of $\boldsymbol{\omega} \in \Psi^r$ is
a free rank-$r$ $A$-lattice (`IsRankLattice F[X] r`). -/
theorem isRankLattice_periodLattice {r : ℕ} (ω : DrinfeldPsi F r) :
    IsRankLattice F[X] r (periodLattice ω.1) := by
  have hli_K : LinearIndependent (RatFunc.InftyField F) ω.1 := ω.2
  have hli_A : LinearIndependent F[X] ω.1 := by
    rw [Fintype.linearIndependent_iff] at hli_K ⊢
    intro g hg i
    have hK : ∑ j, (algebraMap F[X] (RatFunc.InftyField F) (g j)) • ω.1 j = 0 := by
      simpa only [algebraMap_smul] using hg
    have h0 := hli_K (fun j ↦ algebraMap F[X] (RatFunc.InftyField F) (g j)) hK i
    exact algebraMap_polynomial_inftyField_injective (by simpa using h0)
  have hspan : Submodule.span F[X] (Set.range ω.1) = periodLattice ω.1 := rfl
  let b : Module.Basis (Fin r) F[X] (periodLattice ω.1) :=
    (Module.Basis.span hli_A).map (LinearEquiv.ofEq _ _ hspan)
  refine ⟨Module.Free.of_basis b, Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Scaling an $A$-submodule $\Lambda$ by $c \in C_\infty$ commutes with `restrictScalars F`. -/
theorem restrictScalars_smul_eq (c : RatFunc.InftyComplex F)
    (Λ : Submodule F[X] (RatFunc.InftyComplex F)) :
    (c • Λ).restrictScalars F = c • (Λ.restrictScalars F) := by
  ext x; simp [Submodule.mem_smul_pointwise_iff_exists]

/-- For nonzero $a \in F[X]$, `x ∈ a⁻¹ • Λ ↔ a • x ∈ Λ`. -/
theorem mem_inv_algebraMap_smul_iff {a : F[X]} (ha : a ≠ 0)
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)} {x : RatFunc.InftyComplex F} :
    x ∈ ((algebraMap F[X] (RatFunc.InftyComplex F) a)⁻¹ • Λ :
      Submodule F[X] (RatFunc.InftyComplex F)) ↔ a • x ∈ Λ := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  have haC := algebraMap_polynomial_inftyComplex_ne_zero ha
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Algebra.smul_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ haC, one_mul]; exact hy
  · intro hx
    refine ⟨a • x, hx, ?_⟩
    rw [smul_eq_mul, Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ haC, one_mul]

/-- For nonzero $a \in F[X]$, `a⁻¹ • Λ` in $C_\infty$ equals `invSmulLattice (InftyField F) a Λ`. -/
theorem inv_algebraMap_smul_eq_invSmulLattice {a : F[X]} (ha : a ≠ 0)
    (Λ : Submodule F[X] (RatFunc.InftyComplex F)) :
    ((algebraMap F[X] (RatFunc.InftyComplex F) a)⁻¹ • Λ :
      Submodule F[X] (RatFunc.InftyComplex F)) =
      invSmulLattice (RatFunc.InftyField F) a Λ := by
  ext x
  rw [mem_inv_algebraMap_smul_iff ha, invSmulLattice_def, Submodule.mem_smul_pointwise_iff_exists]
  have haK := algebraMap_polynomial_inftyField_ne_zero ha
  constructor
  · intro hx
    refine ⟨a • x, hx, ?_⟩
    rw [← algebraMap_smul (RatFunc.InftyField F) a, smul_smul, inv_mul_cancel₀ haK, one_smul]
  · rintro ⟨y, hy, rfl⟩
    rw [← algebraMap_smul (RatFunc.InftyField F) a, smul_smul, mul_inv_cancel₀ haK, one_smul]
    exact hy

/-- The $a$-division subspace $e^\Lambda(a^{-1}\Lambda) \subseteq C_\infty$ of a discrete
$A$-lattice $\Lambda$ for $a \in F[X]$. -/
def latticeDivisionSubspace {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F)) (a : F[X]) :
    Submodule F (RatFunc.InftyComplex F) :=
  Submodule.map (latticeExpLinearMap hΛd)
    (((algebraMap F[X] (RatFunc.InftyComplex F) a)⁻¹ • Λ).restrictScalars F)

theorem mem_latticeDivisionSubspace_iff {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F)) {a : F[X]} {y : RatFunc.InftyComplex F} :
    y ∈ latticeDivisionSubspace hΛd a ↔
      ∃ x ∈ (algebraMap F[X] (RatFunc.InftyComplex F) a)⁻¹ • Λ,
        latticeExp (Λ.restrictScalars F) x = y := by
  simp [latticeDivisionSubspace, Submodule.mem_map, latticeExpLinearMap_apply]

omit [Finite F] in
/-- Helper: $F$-dimension and finiteness of `F[X] ⧸ Ideal.span {a}` for nonzero $a \in F[X]$. -/
private lemma finite_and_finrank_poly_quot {a : F[X]} (ha : a ≠ 0) :
    Module.Finite F (F[X] ⧸ Ideal.span ({a} : Set F[X])) ∧
    Module.finrank F (F[X] ⧸ Ideal.span ({a} : Set F[X])) = a.natDegree := by
  let I : Ideal F[X] := Ideal.span {a}
  let ψ : (Fin a.natDegree → F) →ₗ[F] (F[X] ⧸ I) :=
    { toFun := fun v ↦ Ideal.Quotient.mk I (∑ j : Fin a.natDegree, C (v j) * X ^ (j : ℕ))
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum]
        rw [Algebra.smul_def]
        rfl }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    set p : F[X] := ∑ j : Fin a.natDegree, C (v j) * X ^ (j : ℕ)
    have hdvd : a ∣ p := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]; exact hv
    have hp0 : p = 0 := by
      by_contra hne
      have hle : a.natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
      have hlt : p.natDegree < a.natDegree := by
        by_cases ha0 : a.natDegree = 0
        · exfalso; apply hne; simp [p, ha0]
        · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨Nat.pos_of_ne_zero ha0, fun j _ ↦ ?_⟩
          dsimp only [Function.comp_apply]
          by_cases hvj : v j = 0
          · rw [hvj, map_zero, zero_mul, Polynomial.natDegree_zero]
            exact Nat.pos_of_ne_zero ha0
          · rw [Polynomial.natDegree_C_mul_X_pow j _ hvj]; exact j.isLt
      omega
    ext j
    have hcoeff := congrArg (fun q : F[X] ↦ q.coeff j) hp0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, coeff_zero] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · simpa using hcoeff
    · intro k _ hkj; simp [Fin.val_ne_of_ne (Ne.symm hkj)]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    let rem := f % a
    have hr_lt : rem.natDegree < a.natDegree ∨ rem = 0 := by
      by_cases hr0 : rem = 0
      · exact Or.inr hr0
      · left
        have hdeg : rem.degree < a.degree := Polynomial.degree_mod_lt f ha
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree ha] at hdeg
        exact_mod_cast hdeg
    refine ⟨fun j ↦ rem.coeff j, ?_⟩
    have hr_eq : ∑ j : Fin a.natDegree, C (rem.coeff j) * X ^ (j : ℕ) = rem := by
      ext n
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hn : n < a.natDegree
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp
        · intro k _ hkn
          have hne : n ≠ (k : ℕ) := fun h ↦ hkn (Fin.ext h.symm)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_eq_zero]
        · rcases hr_lt with hlt | hr0
          · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          · simp [hr0]
        · intro k _; simp [show n ≠ (k : ℕ) by omega]
    change Ideal.Quotient.mk I (∑ j : Fin a.natDegree, C (rem.coeff j) * X ^ (j : ℕ)) =
      Ideal.Quotient.mk I f
    rw [hr_eq, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-(f / a), ?_⟩
    have hdiv : a * (f / a) + rem = f := EuclideanDomain.div_add_mod f a
    linear_combination hdiv
  let e : (Fin a.natDegree → F) ≃ₗ[F] (F[X] ⧸ I) :=
    LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, Module.finrank_fin_fun]⟩

/-- The $a$-division subspace $e^\Lambda(a^{-1}\Lambda)$ of a discrete rank-$r$ $A$-lattice
$\Lambda$ is finite-dimensional over $F$ of dimension $r \cdot \deg a$. -/
theorem finite_and_finrank_latticeDivisionSubspace {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) {a : F[X]} (ha : a ≠ 0) :
    Module.Finite F (latticeDivisionSubspace hΛd a) ∧
    Module.finrank F (latticeDivisionSubspace hΛd a) = r * a.natDegree := by
  let aC : RatFunc.InftyComplex F := algebraMap F[X] (RatFunc.InftyComplex F) a
  have haC := algebraMap_polynomial_inftyComplex_ne_zero ha
  let W := latticeDivisionSubspace hΛd a
  let f : ((aC⁻¹ • Λ).restrictScalars F) →ₗ[F] RatFunc.InftyComplex F :=
    (latticeExpLinearMap hΛd).comp ((aC⁻¹ • Λ).restrictScalars F).subtype
  have hker : LinearMap.ker f =
      (Λ.restrictScalars F).comap ((aC⁻¹ • Λ).restrictScalars F).subtype := by
    ext ⟨x, hx⟩
    simp [f, LinearMap.mem_ker, latticeExpLinearMap_apply, hΛd.latticeExp_eq_zero_iff]
  have hrange : LinearMap.range f = W := by
    ext y
    simp only [LinearMap.mem_range, W, latticeDivisionSubspace, Submodule.mem_map, f,
      LinearMap.comp_apply, Submodule.coe_subtype, Subtype.exists, Submodule.restrictScalars_mem,
      exists_prop]
    rfl
  have : Module.Free F[X] Λ := hΛr.1
  have : Module.Finite F[X] Λ := hΛr.2.1
  have hrankΛ : Module.finrank F[X] Λ = r := hΛr.2.2
  let b0 := Module.Free.chooseBasis F[X] Λ
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex F[X] Λ) = r := by
    rw [← Module.finrank_eq_card_basis b0, hrankΛ]
  let b : Module.Basis (Fin r) F[X] Λ := b0.reindex (Fintype.equivFinOfCardEq hcard_idx)
  let M : Submodule F[X] (RatFunc.InftyComplex F) := aC⁻¹ • Λ
  let e_mod : M ≃ₗ[F[X]] (Fin r → F[X]) :=
    { toFun := fun x ↦ b.equivFun ⟨a • x.1, (mem_inv_algebraMap_smul_iff ha).mp x.2⟩
      map_add' := fun x y ↦ by
        have hsub : (⟨a • (x.1 + y.1), (mem_inv_algebraMap_smul_iff ha).mp (x + y).2⟩ : Λ) =
            ⟨a • x.1, (mem_inv_algebraMap_smul_iff ha).mp x.2⟩ +
            ⟨a • y.1, (mem_inv_algebraMap_smul_iff ha).mp y.2⟩ := Subtype.ext (smul_add a x.1 y.1)
        exact (congrArg b.equivFun hsub).trans (map_add b.equivFun _ _)
      map_smul' := fun c x ↦ by
        have hsub : (⟨a • (c • x.1), (mem_inv_algebraMap_smul_iff ha).mp (c • x).2⟩ : Λ) =
            c • ⟨a • x.1, (mem_inv_algebraMap_smul_iff ha).mp x.2⟩ :=
          Subtype.ext (smul_comm a c x.1)
        exact (congrArg b.equivFun hsub).trans (map_smul b.equivFun c _)
      invFun := fun v ↦ ⟨aC⁻¹ * (b.equivFun.symm v).1, by
        rw [Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨(b.equivFun.symm v).1, (b.equivFun.symm v).2, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext
        change aC⁻¹ * (b.equivFun.symm (b.equivFun ⟨a • x, _⟩)).1 = x
        rw [LinearEquiv.symm_apply_apply]
        change aC⁻¹ * (a • x) = x
        rw [Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ haC, one_mul]
      right_inv := fun v ↦ by
        funext i
        have h1 : a • (aC⁻¹ * (b.equivFun.symm v).1) = (b.equivFun.symm v).1 := by
          rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ haC, one_mul]
        have hsub : (⟨a • (aC⁻¹ * (b.equivFun.symm v).1), by
            rw [h1]; exact (b.equivFun.symm v).2⟩ : Λ) = b.equivFun.symm v := Subtype.ext h1
        change b.equivFun ⟨a • (aC⁻¹ * (b.equivFun.symm v).1), _⟩ i = v i
        rw [hsub, LinearEquiv.apply_symm_apply] }
  let I : Ideal F[X] := Ideal.span {a}
  let Q := Fin r → (F[X] ⧸ I)
  let φ : (M.restrictScalars F) →ₗ[F] Q :=
    { toFun := fun x i ↦ Ideal.Quotient.mk I (e_mod ⟨x.1, x.2⟩ i)
      map_add' := fun x y ↦ by
        ext i
        change Ideal.Quotient.mk I (e_mod (⟨x.1, x.2⟩ + ⟨y.1, y.2⟩) i) =
          Ideal.Quotient.mk I (e_mod ⟨x.1, x.2⟩ i) + Ideal.Quotient.mk I (e_mod ⟨y.1, y.2⟩ i)
        rw [e_mod.map_add, Pi.add_apply, map_add]
      map_smul' := fun c x ↦ by
        ext i
        have hsm : e_mod ⟨(c • x).1, (c • x).2⟩ = (Polynomial.C c) • e_mod ⟨x.1, x.2⟩ := by
          have hx_eq : (⟨(c • x).1, (c • x).2⟩ : M) = (Polynomial.C c) • ⟨x.1, x.2⟩ := by
            ext; change c • x.1 = (Polynomial.C c) • x.1
            rw [Algebra.smul_def, Algebra.smul_def,
              IsScalarTower.algebraMap_apply F F[X] (RatFunc.InftyComplex F)]
            rfl
          rw [hx_eq, e_mod.map_smul]
        change Ideal.Quotient.mk I (e_mod ⟨(c • x).1, (c • x).2⟩ i) =
          c • Ideal.Quotient.mk I (e_mod ⟨x.1, x.2⟩ i)
        rw [hsm, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
        rfl }
  have hφ_surj : Function.Surjective φ := by
    intro q
    choose g hg using fun i ↦ Ideal.Quotient.mk_surjective (q i)
    refine ⟨⟨(e_mod.symm g).1, (e_mod.symm g).2⟩, funext fun i ↦ ?_⟩
    change Ideal.Quotient.mk I (e_mod (e_mod.symm g) i) = q i
    rw [e_mod.apply_symm_apply, hg i]
  have hφ_ker : LinearMap.ker φ =
      (Λ.restrictScalars F).comap ((aC⁻¹ • Λ).restrictScalars F).subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.restrictScalars_mem]
    have hiff : φ ⟨x, hx⟩ = 0 ↔ ∀ i : Fin r, a ∣ e_mod ⟨x, hx⟩ i := by
      rw [funext_iff]
      refine forall_congr' fun i ↦ ?_
      change Ideal.Quotient.mk I (e_mod ⟨x, hx⟩ i) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rw [hiff]
    constructor
    · intro hdvd
      choose c hc using hdvd
      have hax : a • x = ∑ i, (a * c i) • (b i).1 := by
        have hrepr := b.sum_repr ⟨a • x, (mem_inv_algebraMap_smul_iff ha).mp hx⟩
        have hval := congrArg Subtype.val hrepr
        simp only [Submodule.coe_sum, SetLike.val_smul] at hval
        rw [← hval]
        exact Finset.sum_congr rfl fun i _ ↦ by congr 1; exact hc i
      have hx_eq : x = ∑ i, c i • (b i).1 := by
        have h1 : aC * x = aC * ∑ i, c i • (b i).1 := by
          rw [← Algebra.smul_def, hax, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Algebra.smul_def, map_mul, Algebra.smul_def, mul_assoc]
        exact mul_left_cancel₀ haC h1
      change x ∈ Λ
      rw [hx_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b i).2
    · intro hxΛ i
      have h2 : e_mod ⟨x, hx⟩ i = a * b.repr ⟨x, hxΛ⟩ i := by
        change b.repr (a • ⟨x, hxΛ⟩) i = _
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ⟨b.repr ⟨x, hxΛ⟩ i, h2⟩
  let eW : W ≃ₗ[F] Q :=
    (LinearEquiv.ofEq W (LinearMap.range f) hrange.symm).trans
      ((LinearMap.quotKerEquivRange f).symm.trans
        ((Submodule.quotEquivOfEq _ _ (hker.trans hφ_ker.symm)).trans
          (LinearMap.quotKerEquivOfSurjective φ hφ_surj)))
  obtain ⟨hfinI, hrankI⟩ := finite_and_finrank_poly_quot ha
  have hfinQ : Module.Finite F Q := Module.Finite.pi
  have hrankQ : Module.finrank F Q = r * a.natDegree := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hrankI]
  exact ⟨Module.Finite.equiv eW.symm, by rw [eW.finrank_eq, hrankQ]⟩

/-- The `Module.Finite` instance for `latticeDivisionSubspace`. -/
theorem finite_latticeDivisionSubspace {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) {a : F[X]} (ha : a ≠ 0) :
    Module.Finite F (latticeDivisionSubspace hΛd a) :=
  (finite_and_finrank_latticeDivisionSubspace hΛd hΛr ha).1

/-- The $F$-dimension of `latticeDivisionSubspace hΛd a` is `r * a.natDegree`. -/
theorem finrank_latticeDivisionSubspace {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) {a : F[X]} (ha : a ≠ 0) :
    Module.finrank F (latticeDivisionSubspace hΛd a) = r * a.natDegree :=
  (finite_and_finrank_latticeDivisionSubspace hΛd hΛr ha).2

end LatticeDivision

/-! ### 2. Analytic Drinfeld Module $\phi^\Lambda$ and Basic Coefficients -/

section AnalyticDrinfeld

variable {F : Type*} [Field F] [Finite F]

/-- The analytic Drinfeld operator polynomial $\phi_a^\Lambda(X) \in C_\infty[X]$ associated to
a discrete rank-$r$ $A$-lattice $\Lambda \subseteq C_\infty$ and $a \in F[X]$. -/
def analyticDrinfeldPoly {r : ℕ} {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) (a : F[X]) : (RatFunc.InftyComplex F)[X] := by
  classical
  exact if ha : a = 0 then 0 else
    let _ := finite_latticeDivisionSubspace hΛd hΛr ha
    C (algebraMap F[X] (RatFunc.InftyComplex F) a) *
      finiteExpPoly (latticeDivisionSubspace hΛd a)

@[simp] theorem analyticDrinfeldPoly_zero {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) :
    analyticDrinfeldPoly hΛd hΛr 0 = 0 := by
  simp [analyticDrinfeldPoly]

theorem analyticDrinfeldPoly_of_ne_zero {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) {a : F[X]} (ha : a ≠ 0)
    [Module.Finite F (latticeDivisionSubspace hΛd a)] :
    analyticDrinfeldPoly hΛd hΛr a =
      C (algebraMap F[X] (RatFunc.InftyComplex F) a) *
        finiteExpPoly (latticeDivisionSubspace hΛd a) := by
  classical
  simp only [analyticDrinfeldPoly, ha, ↓reduceDIte]

/-- Functional equation of the analytic Drinfeld module:
$$\phi_a^\Lambda\bigl(e^\Lambda(z)\bigr) = e^\Lambda(a z).$$ -/
theorem eval_analyticDrinfeldPoly_latticeExp {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) (a : F[X]) (z : RatFunc.InftyComplex F) :
    (analyticDrinfeldPoly hΛd hΛr a).eval (latticeExp (Λ.restrictScalars F) z) =
      latticeExp (Λ.restrictScalars F) (a • z) := by
  by_cases ha : a = 0
  · subst ha; simp [latticeExp_zero]
  · let _ := finite_latticeDivisionSubspace hΛd hΛr ha
    rw [analyticDrinfeldPoly_of_ne_zero hΛd hΛr ha, eval_mul, eval_C, eval_finiteExpPoly]
    let aC : RatFunc.InftyComplex F := algebraMap F[X] (RatFunc.InftyComplex F) a
    have haC := algebraMap_polynomial_inftyComplex_ne_zero ha
    have hle : Λ.restrictScalars F ≤ (aC⁻¹ • Λ).restrictScalars F := by
      intro x hx
      rw [Submodule.restrictScalars_mem, mem_inv_algebraMap_smul_iff ha]
      exact Submodule.smul_mem Λ a hx
    have hdisc2 : IsDiscreteSubspace ((aC⁻¹ • Λ).restrictScalars F) := by
      rw [restrictScalars_smul_eq]; exact hΛd.smul (inv_ne_zero haC)
    let _ : Module.Finite F
        (Submodule.map (latticeExpLinearMap hΛd) ((aC⁻¹ • Λ).restrictScalars F)) :=
      finite_latticeDivisionSubspace hΛd hΛr ha
    have hcomp := latticeExp_comp_image hΛd hdisc2 hle z
    have hscale := latticeExp_scale (Λ.restrictScalars F) (inv_ne_zero haC) (aC * z)
    rw [← mul_assoc, inv_mul_cancel₀ haC, one_mul] at hscale
    rw [latticeDivisionSubspace, hcomp, restrictScalars_smul_eq]
    change aC * latticeExp (aC⁻¹ • Λ.restrictScalars F) z = latticeExp (Λ.restrictScalars F) (a • z)
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ haC, one_mul, Algebra.smul_def]

/-- `analyticDrinfeldPoly` is $q$-linearized for every $a \in F[X]$. -/
theorem isQLinearized_analyticDrinfeldPoly {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) (a : F[X]) :
    IsQLinearized (Nat.card F) (analyticDrinfeldPoly hΛd hΛr a) := by
  by_cases ha : a = 0
  · subst ha; rw [analyticDrinfeldPoly_zero]; intro n hn; simp at hn
  · let _ := finite_latticeDivisionSubspace hΛd hΛr ha
    rw [analyticDrinfeldPoly_of_ne_zero hΛd hΛr ha]
    intro n hn
    rw [Polynomial.coeff_C_mul] at hn
    exact isQLinearized_finiteExpPoly _ n (right_ne_zero_of_mul hn)

/-- Degree of `analyticDrinfeldPoly hΛd hΛr a` is `q ^ (r * a.natDegree)` for `a ≠ 0`. -/
theorem natDegree_analyticDrinfeldPoly {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) {a : F[X]} (ha : a ≠ 0) :
    (analyticDrinfeldPoly hΛd hΛr a).natDegree = Nat.card F ^ (r * a.natDegree) := by
  let _ := finite_latticeDivisionSubspace hΛd hΛr ha
  rw [analyticDrinfeldPoly_of_ne_zero hΛd hΛr ha,
    Polynomial.natDegree_C_mul (algebraMap_polynomial_inftyComplex_ne_zero ha),
    natDegree_finiteExpPoly, finrank_latticeDivisionSubspace hΛd hΛr ha]

/-- The linear coefficient (`coeff 1`) of `analyticDrinfeldPoly hΛd hΛr a` is `a`. -/
theorem coeff_one_analyticDrinfeldPoly {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) (a : F[X]) :
    (analyticDrinfeldPoly hΛd hΛr a).coeff 1 = algebraMap F[X] (RatFunc.InftyComplex F) a := by
  by_cases ha : a = 0
  · subst ha; simp
  · let _ := finite_latticeDivisionSubspace hΛd hΛr ha
    rw [analyticDrinfeldPoly_of_ne_zero hΛd hΛr ha, Polynomial.coeff_C_mul,
      coeff_one_finiteExpPoly, mul_one]

/-- The leading coefficient of `analyticDrinfeldPoly hΛd hΛr a` is nonzero for `a ≠ 0`. -/
theorem leadingCoeff_analyticDrinfeldPoly_ne_zero {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) {a : F[X]} (ha : a ≠ 0) :
    (analyticDrinfeldPoly hΛd hΛr a).leadingCoeff ≠ 0 := by
  let _ := finite_latticeDivisionSubspace hΛd hΛr ha
  rw [analyticDrinfeldPoly_of_ne_zero hΛd hΛr ha, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C]
  have hlc : (finiteExpPoly (latticeDivisionSubspace hΛd a)).leadingCoeff ≠ 0 := by
    rw [finiteExpPoly_def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (Submodule.monic_subspacePolynomial _).leadingCoeff, mul_one]
    exact leadingCoeff_finiteExpPoly_ne_zero _
  exact mul_ne_zero (algebraMap_polynomial_inftyComplex_ne_zero ha) hlc

/-- Helper: the range of `latticeExp Λ` is infinite for any discrete $F$-subspace $\Lambda$. -/
theorem infinite_range_latticeExp {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) :
    (Set.range (latticeExp Λ)).Infinite := by
  obtain ⟨r₀, hr₀_pos, hr₀_min⟩ := hΛ.exists_min_norm_pos
  let T : RatFunc.InftyComplex F := algebraMap F[X] (RatFunc.InftyComplex F) Polynomial.X
  have hT_norm : ‖T‖ = (Nat.card F : ℝ) := by
    change ‖algebraMap F[X] (RatFunc.InftyComplex F) Polynomial.X‖ = _
    rw [IsScalarTower.algebraMap_apply F[X] (RatFunc.InftyField F) (RatFunc.InftyComplex F),
      RatFunc.InftyComplex.norm_algebraMap_inftyField,
      RatFunc.InftyField.norm_polynomial F Polynomial.X_ne_zero, Polynomial.natDegree_X, pow_one]
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((Nat.card F : ℝ)⁻¹) ^ N < r₀ := by
    have htend : Tendsto (fun n : ℕ ↦ ((Nat.card F : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq1)
    exact ((tendsto_order.mp htend).2 r₀ hr₀_pos).exists
  let seq : ℕ → RatFunc.InftyComplex F := fun n ↦ latticeExp Λ ((T⁻¹) ^ (N + n))
  refine Set.infinite_of_injective_forall_mem (f := seq) ?_ (fun n ↦ ⟨(T⁻¹) ^ (N + n), rfl⟩)
  intro m n hmn
  by_contra hne
  have hsub_zero : latticeExp Λ ((T⁻¹) ^ (N + m) - (T⁻¹) ^ (N + n)) = 0 := by
    rw [hΛ.latticeExp_sub, sub_eq_zero]; exact hmn
  have hmem : (T⁻¹) ^ (N + m) - (T⁻¹) ^ (N + n) ∈ Λ :=
    (hΛ.latticeExp_eq_zero_iff _).mp hsub_zero
  have hnorm_pow : ∀ k : ℕ, ‖(T⁻¹) ^ k‖ = ((Nat.card F : ℝ)⁻¹) ^ k := fun k ↦ by
    rw [norm_pow, norm_inv, hT_norm]
  have hdiff_ne : (T⁻¹) ^ (N + m) - (T⁻¹) ^ (N + n) ≠ 0 := by
    intro h0
    have heq := congrArg norm (sub_eq_zero.mp h0)
    rw [hnorm_pow, hnorm_pow] at heq
    have hlt : ∀ a b : ℕ, a < b → ((Nat.card F : ℝ)⁻¹) ^ b < ((Nat.card F : ℝ)⁻¹) ^ a :=
      fun a b hab ↦ pow_lt_pow_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq1) hab
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hlt (N + m) (N + n) (by omega)).ne' heq
    · exact (hlt (N + n) (N + m) (by omega)).ne heq
  have hle_norm : ‖(T⁻¹) ^ (N + m) - (T⁻¹) ^ (N + n)‖ < r₀ := by
    have hle1 : ‖(T⁻¹) ^ (N + m)‖ < r₀ := by
      rw [hnorm_pow]
      exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq1.le)
        (Nat.le_add_right N m)).trans_lt hN
    have hle2 : ‖(T⁻¹) ^ (N + n)‖ < r₀ := by
      rw [hnorm_pow]
      exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq1.le)
        (Nat.le_add_right N n)).trans_lt hN
    calc ‖(T⁻¹) ^ (N + m) - (T⁻¹) ^ (N + n)‖
        = ‖(T⁻¹) ^ (N + m) + -((T⁻¹) ^ (N + n))‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖(T⁻¹) ^ (N + m)‖ ‖-((T⁻¹) ^ (N + n))‖ :=
          RatFunc.InftyComplex.isNonarchimedean F _ _
      _ = max ‖(T⁻¹) ^ (N + m)‖ ‖(T⁻¹) ^ (N + n)‖ := by rw [norm_neg]
      _ < r₀ := max_lt hle1 hle2
  exact not_lt_of_ge (hr₀_min _ hmem hdiff_ne) hle_norm

/-- Uniqueness of polynomials agreeing on the image of `latticeExp Λ`. -/
theorem poly_eq_of_eval_latticeExp_eq {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) {P Q : (RatFunc.InftyComplex F)[X]}
    (h : ∀ z : RatFunc.InftyComplex F, P.eval (latticeExp Λ z) = Q.eval (latticeExp Λ z)) :
    P = Q := by
  classical
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : Set.range (latticeExp Λ) ⊆
      ((P - Q).roots.toFinset : Set (RatFunc.InftyComplex F)) := by
    rintro y ⟨z, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne,
      Polynomial.IsRoot, eval_sub, sub_eq_zero]
    exact h z
  exact (infinite_range_latticeExp hΛ) ((Finset.finite_toSet _).subset hsub)

/-- Additivity of the analytic Drinfeld module:
$\phi_{a+b}^\Lambda = \phi_a^\Lambda + \phi_b^\Lambda$. -/
theorem analyticDrinfeldPoly_add {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) (a b : F[X]) :
    analyticDrinfeldPoly hΛd hΛr (a + b) =
      analyticDrinfeldPoly hΛd hΛr a + analyticDrinfeldPoly hΛd hΛr b := by
  refine poly_eq_of_eval_latticeExp_eq hΛd fun z ↦ ?_
  rw [eval_add, eval_analyticDrinfeldPoly_latticeExp, eval_analyticDrinfeldPoly_latticeExp,
    eval_analyticDrinfeldPoly_latticeExp, add_smul, hΛd.latticeExp_add]

/-- Composition law of the analytic Drinfeld module:
$\phi_{a b}^\Lambda = \phi_a^\Lambda \circ \phi_b^\Lambda$. -/
theorem analyticDrinfeldPoly_mul {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) (a b : F[X]) :
    analyticDrinfeldPoly hΛd hΛr (a * b) =
      (analyticDrinfeldPoly hΛd hΛr a).comp (analyticDrinfeldPoly hΛd hΛr b) := by
  refine poly_eq_of_eval_latticeExp_eq hΛd fun z ↦ ?_
  rw [eval_comp, eval_analyticDrinfeldPoly_latticeExp, eval_analyticDrinfeldPoly_latticeExp,
    eval_analyticDrinfeldPoly_latticeExp, mul_smul]

/-- Constant-polynomial action: $\phi_c^\Lambda(X) = c X$ for $c \in F$. -/
theorem analyticDrinfeldPoly_C {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) (c : F) :
    analyticDrinfeldPoly hΛd hΛr (Polynomial.C c) =
      Polynomial.C (algebraMap F (RatFunc.InftyComplex F) c) * X := by
  refine poly_eq_of_eval_latticeExp_eq hΛd fun z ↦ ?_
  rw [eval_analyticDrinfeldPoly_latticeExp, eval_mul, eval_C, eval_X]
  have hsmul : (Polynomial.C c : F[X]) • z = c • z := by
    rw [Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply F F[X] (RatFunc.InftyComplex F)]
    rfl
  rw [hsmul, hΛd.latticeExp_smul, Algebra.smul_def]

/-- Scaling covariance of the analytic Drinfeld module:
$\phi_a^{c \Lambda}(c X) = c \cdot \phi_a^\Lambda(X)$ for $c \ne 0$. -/
theorem analyticDrinfeldPoly_scale {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) {c : RatFunc.InftyComplex F} (hc : c ≠ 0)
    (hcd : IsDiscreteSubspace ((c • Λ).restrictScalars F))
    (hcr : IsRankLattice F[X] r (c • Λ)) (a : F[X]) :
    (analyticDrinfeldPoly hcd hcr a).comp (C c * X) =
      C c * analyticDrinfeldPoly hΛd hΛr a := by
  refine poly_eq_of_eval_latticeExp_eq hΛd fun z ↦ ?_
  rw [eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C,
    eval_analyticDrinfeldPoly_latticeExp, ← latticeExp_scale (Λ.restrictScalars F) hc z,
    ← restrictScalars_smul_eq, eval_analyticDrinfeldPoly_latticeExp, restrictScalars_smul_eq,
    show a • (c * z) = c * (a • z) by rw [Algebra.smul_def, Algebra.smul_def]; ring,
    latticeExp_scale (Λ.restrictScalars F) hc]

/-- The basic coefficients $g_1(\Lambda), \dots, g_r(\Lambda)$ of the analytic Drinfeld module
$\phi^\Lambda$, extracted as the coefficients of $X^{q^{i+1}}$ in $\phi_T^\Lambda(X)$. -/
def basicCoeffLattice {r : ℕ} {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) (i : Fin r) : RatFunc.InftyComplex F :=
  (analyticDrinfeldPoly hΛd hΛr Polynomial.X).coeff (Nat.card F ^ ((i : ℕ) + 1))

theorem basicCoeffLattice_def {r : ℕ} {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) (i : Fin r) :
    basicCoeffLattice hΛd hΛr i =
      (analyticDrinfeldPoly hΛd hΛr Polynomial.X).coeff (Nat.card F ^ ((i : ℕ) + 1)) := rfl

/-- The discriminant $\Delta(\Lambda) = g_r(\Lambda)$ of a rank-$r$ lattice ($r \ge 1$). -/
def discriminantLattice {r : ℕ} (hr : 1 ≤ r)
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) : RatFunc.InftyComplex F :=
  basicCoeffLattice hΛd hΛr ⟨r - 1, by omega⟩

/-- The discriminant $\Delta(\Lambda)$ is nonzero for every rank-$r$ lattice ($r \ge 1$). -/
theorem discriminantLattice_ne_zero {r : ℕ} (hr : 1 ≤ r)
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) :
    discriminantLattice hr hΛd hΛr ≠ 0 := by
  have hdeg : (analyticDrinfeldPoly hΛd hΛr Polynomial.X).natDegree = Nat.card F ^ r := by
    rw [natDegree_analyticDrinfeldPoly hΛd hΛr Polynomial.X_ne_zero, Polynomial.natDegree_X,
      mul_one]
  have hlc := leadingCoeff_analyticDrinfeldPoly_ne_zero hΛd hΛr Polynomial.X_ne_zero
  rw [Polynomial.leadingCoeff, hdeg] at hlc
  simpa [discriminantLattice, basicCoeffLattice, Nat.sub_add_cancel hr] using hlc

/-- The analytic $\phi_T^\Lambda(X)$ equals `drinfeldGenPoly F (basicCoeffLattice hΛd hΛr)`. -/
theorem analyticDrinfeldPoly_X_eq_drinfeldGenPoly {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) :
    analyticDrinfeldPoly hΛd hΛr Polynomial.X =
      drinfeldGenPoly F (basicCoeffLattice hΛd hΛr) := by
  ext n
  rw [drinfeldGenPoly_def, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn1 : n = 1
  · subst hn1
    have hcoeff1 := coeff_one_analyticDrinfeldPoly hΛd hΛr Polynomial.X
    simp only [hcoeff1, ↓reduceIte]
    have hsum0 : ∑ i : Fin r,
        (if 1 = Nat.card F ^ ((i : ℕ) + 1) then basicCoeffLattice hΛd hΛr i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hgt : 1 < Nat.card F ^ ((i : ℕ) + 1) :=
        one_lt_pow₀ (Finite.one_lt_card (α := F)) (Nat.succ_ne_zero i)
      simp only [hgt.ne, ↓reduceIte]
    rw [hsum0, add_zero]
  · have h1n : 1 ≠ n := Ne.symm hn1
    simp only [h1n, ↓reduceIte, zero_add]
    have hql := isQLinearized_analyticDrinfeldPoly hΛd hΛr Polynomial.X
    have hdeg := natDegree_analyticDrinfeldPoly hΛd hΛr Polynomial.X_ne_zero
    rw [Polynomial.natDegree_X, mul_one] at hdeg
    by_cases hex : ∃ j : ℕ, n = Nat.card F ^ j
    · obtain ⟨j, rfl⟩ := hex
      have hj0 : j ≠ 0 := fun h ↦ by subst h; exact hn1 (pow_zero _)
      by_cases hle : j ≤ r
      · let idx : Fin r := ⟨j - 1, by omega⟩
        have hidx : (idx : ℕ) + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
        rw [Finset.sum_eq_single idx]
        · simp [idx, hidx, basicCoeffLattice_def]
        · intro k _ hki
          have hne : Nat.card F ^ j ≠ Nat.card F ^ ((k : ℕ) + 1) := fun h ↦
            hki (Fin.ext (by
              have := Nat.pow_right_injective (Finite.one_lt_card (α := F)) h
              dsimp [idx]; omega))
          simp only [hne, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_univ idx) hnot
      · have hgt : (analyticDrinfeldPoly hΛd hΛr Polynomial.X).natDegree < Nat.card F ^ j := by
          rw [hdeg]; exact Nat.pow_lt_pow_right (Finite.one_lt_card (α := F)) (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : Nat.card F ^ j ≠ Nat.card F ^ ((k : ℕ) + 1) := fun h ↦ by
          have := Nat.pow_right_injective (Finite.one_lt_card (α := F)) h
          omega
        simp only [hne, ↓reduceIte]
    · push Not at hex
      have hcoeff0 : (analyticDrinfeldPoly hΛd hΛr Polynomial.X).coeff n = 0 := by
        by_contra hne
        obtain ⟨j, hj⟩ := hql n hne
        exact hex j hj
      rw [hcoeff0]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [hex ((k : ℕ) + 1), ↓reduceIte]

/-- Every analytic Drinfeld operator polynomial coincides with the algebraic Drinfeld polynomial
`drinfeldPoly F (basicCoeffLattice hΛd hΛr) a`. -/
theorem analyticDrinfeldPoly_eq_drinfeldPoly {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) (a : F[X]) :
    analyticDrinfeldPoly hΛd hΛr a = drinfeldPoly F (basicCoeffLattice hΛd hΛr) a := by
  induction a using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [analyticDrinfeldPoly_add, drinfeldPoly_add, ihp, ihq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, analyticDrinfeldPoly_mul, ← drinfeldPoly_comp,
      analyticDrinfeldPoly_C]
    have hC : drinfeldPoly F (basicCoeffLattice hΛd hΛr) (Polynomial.C c) =
        Polynomial.C (algebraMap F (RatFunc.InftyComplex F) c) * X := by
      have h1 : Polynomial.C c = c • (1 : F[X]) := by simp [Algebra.smul_def]
      rw [h1, drinfeldPoly_smul, drinfeldPoly_one]
      ext k; simp [Algebra.smul_def]
    rw [hC]
    congr 1
    induction n with
    | zero =>
      simp only [pow_zero]
      have h1a : analyticDrinfeldPoly hΛd hΛr 1 = X := by
        simpa using analyticDrinfeldPoly_C hΛd hΛr (1 : F)
      rw [h1a, drinfeldPoly_one]
    | succ m ihm =>
      rw [pow_succ, analyticDrinfeldPoly_mul, ← drinfeldPoly_comp, ihm,
        analyticDrinfeldPoly_X_eq_drinfeldGenPoly, drinfeldPoly_X]

/-- Scaling law for basic coefficients: $c^{q^{i+1} - 1} g_i(c \Lambda) = g_i(\Lambda)$. -/
theorem basicCoeffLattice_scale {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) {c : RatFunc.InftyComplex F} (hc : c ≠ 0)
    (hcd : IsDiscreteSubspace ((c • Λ).restrictScalars F))
    (hcr : IsRankLattice F[X] r (c • Λ)) (i : Fin r) :
    c ^ (Nat.card F ^ ((i : ℕ) + 1) - 1) * basicCoeffLattice hcd hcr i =
      basicCoeffLattice hΛd hΛr i := by
  have h := congrArg (fun P : (RatFunc.InftyComplex F)[X] ↦
      P.coeff (Nat.card F ^ ((i : ℕ) + 1)))
    (analyticDrinfeldPoly_scale hΛd hΛr hc hcd hcr Polynomial.X)
  rw [Polynomial.coeff_C_mul] at h
  have hcomp : ((analyticDrinfeldPoly hcd hcr Polynomial.X).comp (C c * X)).coeff
      (Nat.card F ^ ((i : ℕ) + 1)) =
      c ^ (Nat.card F ^ ((i : ℕ) + 1)) * basicCoeffLattice hcd hcr i := by
    rw [analyticDrinfeldPoly_X_eq_drinfeldGenPoly, drinfeldGenPoly_def, Polynomial.add_comp,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.sum_comp,
      Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have hq1 : 1 < Nat.card F ^ ((i : ℕ) + 1) :=
      one_lt_pow₀ (Finite.one_lt_card (α := F)) (Nat.succ_ne_zero i)
    have hlin : (C (algebraMap F[X] (RatFunc.InftyComplex F) Polynomial.X) * (C c * X)).coeff
        (Nat.card F ^ ((i : ℕ) + 1)) = 0 := by
      rw [← mul_assoc, ← C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      simp only [hq1.ne, ↓reduceIte, mul_zero]
    rw [hlin, zero_add]
    have hterm : ∀ k : Fin r,
        ((C (basicCoeffLattice hcd hcr k) * X ^ (Nat.card F ^ ((k : ℕ) + 1))).comp (C c * X)).coeff
          (Nat.card F ^ ((i : ℕ) + 1)) =
        if k = i then c ^ (Nat.card F ^ ((i : ℕ) + 1)) * basicCoeffLattice hcd hcr i else 0 := by
      intro k
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
        ← map_pow, ← mul_assoc, ← C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hki : k = i
      · subst hki; simp [mul_comm]
      · have hne : Nat.card F ^ ((i : ℕ) + 1) ≠ Nat.card F ^ ((k : ℕ) + 1) := fun heq ↦
          hki (Fin.ext (by
            have := Nat.pow_right_injective (Finite.one_lt_card (α := F)) heq; omega)).symm
        simp only [hki, hne, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp
  rw [hcomp] at h
  have hpos : 1 ≤ Nat.card F ^ ((i : ℕ) + 1) :=
    Nat.one_le_pow _ _ (zero_lt_one.trans Finite.one_lt_card)
  have hpow : c ^ (Nat.card F ^ ((i : ℕ) + 1)) =
      c * c ^ (Nat.card F ^ ((i : ℕ) + 1) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  rw [hpow, mul_assoc] at h
  exact mul_left_cancel₀ hc h

/-! ### 3. Analytic Proof of Triangular Coefficient Relations -/

/-- Helper: $q^m$-th power distributes over addition in $C_\infty$. -/
theorem inftyComplex_add_pow_q_pow (m : ℕ) (a b : RatFunc.InftyComplex F) :
    (a + b) ^ (Nat.card F ^ m) = a ^ (Nat.card F ^ m) + b ^ (Nat.card F ^ m) := by
  let p := ringChar F
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : CharP (RatFunc.InftyComplex F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc.InftyComplex F)).injective p
  have : Fact p.Prime := ⟨hp_prime⟩
  let _ := Fintype.ofFinite F
  obtain ⟨s, _, hcard⟩ := FiniteField.card F p
  have hq_eq : Nat.card F = p ^ (s : ℕ) := by
    rw [Nat.card_eq_fintype_card, hcard]
  rw [hq_eq, ← pow_mul]
  exact add_pow_char_pow (p := p) a b (s * m)

/-- Helper: $q^m$-th power distributes over finite sums in $C_\infty$. -/
theorem inftyComplex_sum_pow_q_pow {ι : Type*} (m : ℕ) (S : Finset ι)
    (f : ι → RatFunc.InftyComplex F) :
    (∑ x ∈ S, f x) ^ (Nat.card F ^ m) = ∑ x ∈ S, (f x) ^ (Nat.card F ^ m) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zero_pow (Nat.pow_pos (zero_lt_one.trans Finite.one_lt_card)).ne']
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, inftyComplex_add_pow_q_pow, ih]

/-- Coefficient identity from $\phi_T^\Lambda(e^\Lambda(z)) = e^\Lambda(T z)$ at $z^{q^k}$. -/
theorem drinfeldGenPoly_subst_expSeries {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) (k : ℕ) :
    let T : RatFunc.InftyComplex F := algebraMap F[X] (RatFunc.InftyComplex F) Polynomial.X
    T * expCoeff (Λ.restrictScalars F) k +
      (∑ i : Fin r, if (i : ℕ) + 1 ≤ k then
        basicCoeffLattice hΛd hΛr i *
          expCoeff (Λ.restrictScalars F) (k - ((i : ℕ) + 1)) ^ (Nat.card F ^ ((i : ℕ) + 1))
      else 0) =
      T ^ (Nat.card F ^ k) * expCoeff (Λ.restrictScalars F) k := by
  intro T
  let ΛF := Λ.restrictScalars F
  let q := Nat.card F
  have hq1 : 1 < q := Finite.one_lt_card
  let d : ℕ → RatFunc.InftyComplex F := fun j ↦
    T * expCoeff ΛF j +
      (∑ i : Fin r, if (i : ℕ) + 1 ≤ j then
        basicCoeffLattice hΛd hΛr i * expCoeff ΛF (j - ((i : ℕ) + 1)) ^ (q ^ ((i : ℕ) + 1))
      else 0) -
      T ^ (q ^ j) * expCoeff ΛF j
  have hsum_d : ∀ z : RatFunc.InftyComplex F,
      Summable (fun j : ℕ ↦ d j * z ^ (q ^ j)) ∧ ∑' j : ℕ, d j * z ^ (q ^ j) = 0 := by
    intro z
    have hsum_e : ∀ w : RatFunc.InftyComplex F,
        Summable (fun j : ℕ ↦ expCoeff ΛF j * w ^ (q ^ j)) := fun w ↦ by
      have h1 := hΛd.summable_coeff_expSeries_mul_pow w
      exact h1.comp_injective (Nat.pow_right_injective hq1)
    have htsum_e : ∀ w : RatFunc.InftyComplex F,
        ∑' j : ℕ, expCoeff ΛF j * w ^ (q ^ j) = latticeExp ΛF w := fun w ↦
      hΛd.expSeries_eval_eq_latticeExp w
    have hpow_tsum : ∀ (m : ℕ),
        Summable (fun j : ℕ ↦ expCoeff ΛF j ^ (q ^ m) * z ^ (q ^ (j + m))) ∧
        ∑' j : ℕ, expCoeff ΛF j ^ (q ^ m) * z ^ (q ^ (j + m)) = (latticeExp ΛF z) ^ (q ^ m) := by
      intro m
      have hhas : HasSum (fun j : ℕ ↦ expCoeff ΛF j * z ^ (q ^ j)) (latticeExp ΛF z) :=
        htsum_e z ▸ (hsum_e z).hasSum
      have hhas_pow : HasSum (fun j : ℕ ↦ (expCoeff ΛF j * z ^ (q ^ j)) ^ (q ^ m))
          ((latticeExp ΛF z) ^ (q ^ m)) := by
        rw [HasSum] at hhas ⊢
        have h1 := ((continuous_pow (q ^ m)).continuousAt.tendsto).comp hhas
        exact h1.congr fun S ↦ inftyComplex_sum_pow_q_pow m S _
      have heq_fn : (fun j : ℕ ↦ (expCoeff ΛF j * z ^ (q ^ j)) ^ (q ^ m)) =
          (fun j : ℕ ↦ expCoeff ΛF j ^ (q ^ m) * z ^ (q ^ (j + m))) := by
        ext j; rw [mul_pow, ← pow_mul, ← pow_add]
      rw [heq_fn] at hhas_pow
      exact ⟨hhas_pow.summable, hhas_pow.tsum_eq⟩
    have hterm_sum : ∀ i : Fin r,
        HasSum (fun j : ℕ ↦ (if (i : ℕ) + 1 ≤ j then
            basicCoeffLattice hΛd hΛr i *
              expCoeff ΛF (j - ((i : ℕ) + 1)) ^ (q ^ ((i : ℕ) + 1))
          else 0) * z ^ (q ^ j))
          (basicCoeffLattice hΛd hΛr i * (latticeExp ΛF z) ^ (q ^ ((i : ℕ) + 1))) := by
      intro i
      obtain ⟨hs, hts⟩ := hpow_tsum ((i : ℕ) + 1)
      have hsm : HasSum (fun j : ℕ ↦ basicCoeffLattice hΛd hΛr i *
            (expCoeff ΛF j ^ (q ^ ((i : ℕ) + 1)) * z ^ (q ^ (j + ((i : ℕ) + 1)))))
          (basicCoeffLattice hΛd hΛr i * (latticeExp ΛF z) ^ (q ^ ((i : ℕ) + 1))) :=
        (hts ▸ hs.hasSum).mul_left _
      rw [← hasSum_nat_add_iff' ((i : ℕ) + 1)]
      have hinit0 : ∑ j ∈ Finset.range ((i : ℕ) + 1),
          (if (i : ℕ) + 1 ≤ j then
            basicCoeffLattice hΛd hΛr i *
              expCoeff ΛF (j - ((i : ℕ) + 1)) ^ (q ^ ((i : ℕ) + 1))
          else 0) * z ^ (q ^ j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have : ¬ ((i : ℕ) + 1 ≤ j) := not_le.mpr (Finset.mem_range.mp hj)
          simp only [this, ↓reduceIte, zero_mul]
      rw [hinit0, sub_zero]
      refine hsm.congr_fun fun j ↦ ?_
      simp [mul_assoc]
    have h1 : HasSum (fun j : ℕ ↦ T * (expCoeff ΛF j * z ^ (q ^ j))) (T * latticeExp ΛF z) :=
      (htsum_e z ▸ (hsum_e z).hasSum).mul_left T
    have h2 : HasSum (fun j : ℕ ↦ (∑ i : Fin r, if (i : ℕ) + 1 ≤ j then
            basicCoeffLattice hΛd hΛr i *
              expCoeff ΛF (j - ((i : ℕ) + 1)) ^ (q ^ ((i : ℕ) + 1))
          else 0) * z ^ (q ^ j))
        (∑ i : Fin r, basicCoeffLattice hΛd hΛr i * (latticeExp ΛF z) ^ (q ^ ((i : ℕ) + 1))) := by
      have hfin := hasSum_sum (s := Finset.univ) (fun i _ ↦ hterm_sum i)
      simpa only [Finset.sum_mul] using hfin
    have h3 : HasSum (fun j : ℕ ↦ T ^ (q ^ j) * expCoeff ΛF j * z ^ (q ^ j))
        (latticeExp ΛF (T * z)) := by
      have hTz := htsum_e (T * z) ▸ (hsum_e (T * z)).hasSum
      refine hTz.congr_fun fun j ↦ ?_; rw [mul_pow]; ring
    have hcomb := (h1.add h2).sub h3
    have hzero_rhs : T * latticeExp ΛF z +
        (∑ i : Fin r, basicCoeffLattice hΛd hΛr i * (latticeExp ΛF z) ^ (q ^ ((i : ℕ) + 1))) -
        latticeExp ΛF (T * z) = 0 := by
      have heval := eval_analyticDrinfeldPoly_latticeExp hΛd hΛr Polynomial.X z
      have heval_sum : ∀ (S : Finset (Fin r)) (f : Fin r → (RatFunc.InftyComplex F)[X])
          (x : RatFunc.InftyComplex F), (∑ i ∈ S, f i).eval x = ∑ i ∈ S, (f i).eval x := by
        intro S f x
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]
      rw [analyticDrinfeldPoly_X_eq_drinfeldGenPoly, drinfeldGenPoly_def, eval_add, eval_mul,
        eval_C, eval_X, heval_sum] at heval
      simp only [eval_mul, eval_C, eval_pow, eval_X] at heval
      rw [Algebra.smul_def] at heval
      exact sub_eq_zero.mpr heval
    rw [hzero_rhs] at hcomb
    have heq_d : (fun j : ℕ ↦ T * (expCoeff ΛF j * z ^ (q ^ j)) +
        (∑ i : Fin r, if (i : ℕ) + 1 ≤ j then
          basicCoeffLattice hΛd hΛr i * expCoeff ΛF (j - ((i : ℕ) + 1)) ^ (q ^ ((i : ℕ) + 1))
        else 0) * z ^ (q ^ j) - T ^ (q ^ j) * expCoeff ΛF j * z ^ (q ^ j)) =
        (fun j : ℕ ↦ d j * z ^ (q ^ j)) := by
      ext j; simp only [d]; ring
    rw [heq_d] at hcomb
    exact ⟨hcomb.summable, hcomb.tsum_eq⟩
  suffices hall : ∀ m : ℕ, d m = 0 from sub_eq_zero.mp (hall k)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have htail : ∀ z : RatFunc.InftyComplex F, z ≠ 0 →
        d m + ∑' j : ℕ, d (m + 1 + j) * z ^ (q ^ (m + 1 + j) - q ^ m) = 0 := by
      intro z hz
      obtain ⟨hs, hts⟩ := hsum_d z
      have hzm : z ^ (q ^ m) ≠ 0 := pow_ne_zero _ hz
      have hsplit : ∑' j : ℕ, d j * z ^ (q ^ j) =
          (∑ j ∈ Finset.range (m + 1), d j * z ^ (q ^ j)) +
          ∑' j : ℕ, d (m + 1 + j) * z ^ (q ^ (m + 1 + j)) := by
        rw [← hs.sum_add_tsum_nat_add (m + 1)]
        congr 1; exact tsum_congr fun j ↦ by rw [add_comm]
      have hinit : ∑ j ∈ Finset.range (m + 1), d j * z ^ (q ^ j) = d m * z ^ (q ^ m) := by
        rw [Finset.sum_range_succ]
        have h0 : ∑ j ∈ Finset.range m, d j * z ^ (q ^ j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj), zero_mul]
        rw [h0, zero_add]
      rw [hsplit, hinit] at hts
      have hdiv := congrArg (fun x ↦ x * (z ^ (q ^ m))⁻¹) hts
      rw [zero_mul, add_mul, mul_assoc, mul_inv_cancel₀ hzm, mul_one, ← tsum_mul_right] at hdiv
      rw [← hdiv]
      congr 1
      refine tsum_congr fun j ↦ ?_
      have hle : q ^ m ≤ q ^ (m + 1 + j) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [mul_assoc, ← pow_sub₀ z hz hle]
    obtain ⟨hs1, _⟩ := hsum_d 1
    have htend0 : Tendsto (fun j : ℕ ↦ ‖d j‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ ↦ d j) atTop (𝓝 0) := by
        have h := hs1.tendsto_cofinite_zero
        rw [Nat.cofinite_eq_atTop] at h
        simpa using h
      simpa using h1.norm
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ≥ N, ‖d j‖ ≤ 1 := by
      have h1 := (tendsto_order.mp htend0).2 1 zero_lt_one
      rw [Filter.eventually_atTop] at h1
      obtain ⟨N, hN⟩ := h1
      exact ⟨N, fun j hj ↦ (hN j hj).le⟩
    let M : ℝ := 1 + ∑ j ∈ Finset.range N, ‖d j‖
    have hM_pos : 0 < M := by
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range N, ‖d j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
      linarith
    have hM_bound : ∀ j : ℕ, ‖d j‖ ≤ M := fun j ↦ by
      by_cases hj : j < N
      · have hle : ‖d j‖ ≤ ∑ i ∈ Finset.range N, ‖d i‖ :=
          Finset.single_le_sum (fun i _ ↦ norm_nonneg _) (Finset.mem_range.mpr hj)
        linarith
      · have h1 := hN j (not_lt.mp hj)
        have hnonneg : 0 ≤ ∑ i ∈ Finset.range N, ‖d i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
        linarith
    have hdm_le : ∀ z : RatFunc.InftyComplex F, z ≠ 0 → ‖z‖ ≤ 1 → ‖d m‖ ≤ M * ‖z‖ := by
      intro z hz hz1
      have h0 := htail z hz
      have hneg : d m = -(∑' j : ℕ, d (m + 1 + j) * z ^ (q ^ (m + 1 + j) - q ^ m)) :=
        eq_neg_of_add_eq_zero_left h0
      rw [hneg, norm_neg]
      have hterm_le : ∀ j : ℕ, ‖d (m + 1 + j) * z ^ (q ^ (m + 1 + j) - q ^ m)‖ ≤ M * ‖z‖ := by
        intro j
        rw [norm_mul, norm_pow]
        have hexp : 1 ≤ q ^ (m + 1 + j) - q ^ m := by
          have hlt : q ^ m < q ^ (m + 1 + j) := Nat.pow_lt_pow_right hq1 (by omega)
          omega
        have hz_pow : ‖z‖ ^ (q ^ (m + 1 + j) - q ^ m) ≤ ‖z‖ := by
          calc ‖z‖ ^ (q ^ (m + 1 + j) - q ^ m) ≤ ‖z‖ ^ 1 :=
                pow_le_pow_of_le_one (norm_nonneg z) hz1 hexp
            _ = ‖z‖ := pow_one _
        exact mul_le_mul (hM_bound _) hz_pow (pow_nonneg (norm_nonneg z) _) hM_pos.le
      have hsum_tail : Summable (fun j : ℕ ↦ d (m + 1 + j) * z ^ (q ^ (m + 1 + j) - q ^ m)) := by
        have h1 := ((hsum_d z).1.comp_injective
          (fun a b (hab : m + 1 + a = m + 1 + b) ↦ by omega))
        have h2 := h1.mul_right ((z ^ (q ^ m))⁻¹)
        refine h2.congr fun j ↦ ?_
        have hle : q ^ m ≤ q ^ (m + 1 + j) := Nat.pow_le_pow_right (by omega) (by omega)
        dsimp only [Function.comp_apply]
        rw [mul_assoc, ← pow_sub₀ z hz hle]
      have hfin : ∀ S : Finset ℕ,
          ‖∑ j ∈ S, d (m + 1 + j) * z ^ (q ^ (m + 1 + j) - q ^ m)‖ ≤ M * ‖z‖ := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp only [sum_empty, norm_zero]; positivity
        | insert a S ha ihS =>
          rw [Finset.sum_insert ha]
          exact (RatFunc.InftyComplex.isNonarchimedean F _ _).trans (max_le (hterm_le a) ihS)
      exact le_of_tendsto (hsum_tail.hasSum.norm) (Filter.Eventually.of_forall hfin)
    have hT_norm : ‖T‖ = (q : ℝ) := by
      change ‖algebraMap F[X] (RatFunc.InftyComplex F) Polynomial.X‖ = _
      rw [IsScalarTower.algebraMap_apply F[X] (RatFunc.InftyField F) (RatFunc.InftyComplex F),
        RatFunc.InftyComplex.norm_algebraMap_inftyField,
        RatFunc.InftyField.norm_polynomial F Polynomial.X_ne_zero, Polynomial.natDegree_X, pow_one]
    have hT_ne : T ≠ 0 := algebraMap_polynomial_inftyComplex_ne_zero Polynomial.X_ne_zero
    have hq1R : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hdm_zero : ‖d m‖ ≤ 0 := by
      have htend : Tendsto (fun n : ℕ ↦ M * ((q : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((q : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq1R)).comp
            (tendsto_add_atTop_nat 1)
        simpa using h0.const_mul M
      refine ge_of_tendsto' htend fun n ↦ ?_
      have hzn : (T⁻¹) ^ (n + 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hT_ne)
      have hzn_norm : ‖(T⁻¹) ^ (n + 1)‖ = ((q : ℝ)⁻¹) ^ (n + 1) := by
        rw [norm_pow, norm_inv, hT_norm]
      have hzn_le : ‖(T⁻¹) ^ (n + 1)‖ ≤ 1 := by
        rw [hzn_norm]; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1R.le)
      have hle := hdm_le _ hzn hzn_le
      rwa [hzn_norm] at hle
    exact norm_le_zero_iff.mp hdm_zero

/-- Analytic exponential–Eisenstein triangular relation: the exponential coefficients
$\alpha_i(\Lambda)$ and normalized special Eisenstein series $E_j(\Lambda) = -\beta_j(\Lambda)$
satisfy `IsExpEisensteinRel F r`. -/
theorem isExpEisensteinRel_lattice {Λ : Submodule F (RatFunc.InftyComplex F)}
    (hΛ : IsDiscreteSubspace Λ) (r : ℕ) :
    IsExpEisensteinRel F r (fun i ↦ expCoeff Λ i) (fun j ↦ -logCoeff Λ j) := by
  refine ⟨expCoeff_zero Λ, by simp [logCoeff_zero], fun k hk _ ↦ ?_⟩
  have h := hΛ.sum_expCoeff_mul_logCoeff_pow hk
  have hneg : ∑ i ∈ Finset.range (k + 1),
      expCoeff Λ i * (-logCoeff Λ (k - i)) ^ (Nat.card F ^ i) =
    -(∑ i ∈ Finset.range (k + 1), expCoeff Λ i * logCoeff Λ (k - i) ^ (Nat.card F ^ i)) := by
    have hneg_pow : ∀ (x : RatFunc.InftyComplex F) (i : ℕ),
        (-x) ^ (Nat.card F ^ i) = -(x ^ (Nat.card F ^ i)) := fun x i ↦ by
      let p := ringChar F
      have hp_prime : Nat.Prime p := CharP.char_is_prime F p
      have : CharP (RatFunc.InftyComplex F) p :=
        charP_of_injective_algebraMap (algebraMap F (RatFunc.InftyComplex F)).injective p
      rcases hp_prime.eq_two_or_odd with hp2 | hpodd
      · have hchar2 : CharP (RatFunc.InftyComplex F) 2 := hp2 ▸ this
        have hneg_eq : ∀ y : RatFunc.InftyComplex F, -y = y := fun y ↦ by
          have h2 : y + y = 0 := by
            have : (2 : RatFunc.InftyComplex F) = 0 := CharP.cast_eq_zero _ 2
            calc y + y = (2 : RatFunc.InftyComplex F) * y := by ring
              _ = 0 := by rw [this, zero_mul]
          exact (eq_neg_of_add_eq_zero_left h2).symm
        rw [hneg_eq x, hneg_eq (x ^ _)]
      · let _ := Fintype.ofFinite F
        obtain ⟨s, _, hcard⟩ := FiniteField.card F p
        have hq_odd : Odd (Nat.card F) := by
          rw [Nat.card_eq_fintype_card, hcard]
          exact (Nat.odd_iff.mpr hpodd).pow
        exact (hq_odd.pow).neg_pow x
    simp_rw [hneg_pow, mul_neg, Finset.sum_neg_distrib]
  rw [hneg, h, neg_zero]

/-- Analytic Drinfeld–Eisenstein triangular relation: for every discrete rank-$r$ $A$-lattice
$\Lambda$, the basic coefficients $g_1(\Lambda), \dots, g_r(\Lambda)$ and normalized Eisenstein
sums $E_k(\Lambda) = -\beta_k(\Lambda)$ satisfy `IsDrinfeldCoeffRel F r`. -/
theorem isDrinfeldCoeffRel_lattice {r : ℕ}
    {Λ : Submodule F[X] (RatFunc.InftyComplex F)}
    (hΛd : IsDiscreteSubspace (Λ.restrictScalars F))
    (hΛr : IsRankLattice F[X] r Λ) :
    IsDrinfeldCoeffRel F r
      (fun k ↦ if h : 1 ≤ k ∧ k ≤ r then basicCoeffLattice hΛd hΛr ⟨k - 1, by omega⟩ else 0)
      (fun k ↦ -logCoeff (Λ.restrictScalars F) k) := by
  let ΛF := Λ.restrictScalars F
  let q := Nat.card F
  let T : RatFunc.InftyComplex F := algebraMap F[X] (RatFunc.InftyComplex F) Polynomial.X
  let c : ℕ → RatFunc.InftyComplex F := fun j ↦
    if j = 0 then T else if h : j - 1 < r then basicCoeffLattice hΛd hΛr ⟨j - 1, h⟩ else 0
  have hrel : ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), c j * expCoeff ΛF (m - j) ^ (q ^ j) =
        T ^ (q ^ m) * expCoeff ΛF m := by
    intro m
    have h0 := drinfeldGenPoly_subst_expSeries hΛd hΛr m
    dsimp only at h0
    rw [← h0, Finset.sum_range_succ', add_comm]
    have hc0 : c 0 * expCoeff ΛF (m - 0) ^ (q ^ 0) = T * expCoeff ΛF m := by simp [c]
    rw [hc0]
    congr 1
    have h1 : ∑ j ∈ Finset.range m, c (j + 1) * expCoeff ΛF (m - (j + 1)) ^ (q ^ (j + 1)) =
        ∑ j ∈ Finset.range m,
          if h : j < r then
            basicCoeffLattice hΛd hΛr ⟨j, h⟩ * expCoeff ΛF (m - (j + 1)) ^ (q ^ (j + 1))
          else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs <;> simp
    rw [h1]
    symm
    change (∑ i : Fin r, if (i : ℕ) + 1 ≤ m then
        basicCoeffLattice hΛd hΛr i * expCoeff ΛF (m - ((i : ℕ) + 1)) ^ (q ^ ((i : ℕ) + 1))
      else 0) = _
    have hfin_eq :
        (∑ i : Fin r, if (i : ℕ) + 1 ≤ m then
          basicCoeffLattice hΛd hΛr i * expCoeff ΛF (m - ((i : ℕ) + 1)) ^ (q ^ ((i : ℕ) + 1))
        else 0) =
        ∑ j ∈ Finset.range r,
          if h : j < r then
            if j + 1 ≤ m then
              basicCoeffLattice hΛd hΛr ⟨j, h⟩ * expCoeff ΛF (m - (j + 1)) ^ (q ^ (j + 1))
            else 0
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    rw [hfin_eq]
    have hL : ∑ j ∈ Finset.range r,
        (if h : j < r then
          if j + 1 ≤ m then
            basicCoeffLattice hΛd hΛr ⟨j, h⟩ * expCoeff ΛF (m - (j + 1)) ^ (q ^ (j + 1))
          else 0
        else 0) =
        ∑ j ∈ Finset.range (min r m),
          if h : j < r then
            basicCoeffLattice hΛd hΛr ⟨j, h⟩ * expCoeff ΛF (m - (j + 1)) ^ (q ^ (j + 1))
          else 0 := by
      have hsub : ∑ j ∈ Finset.range (min r m),
          (if h : j < r then
            if j + 1 ≤ m then
              basicCoeffLattice hΛd hΛr ⟨j, h⟩ * expCoeff ΛF (m - (j + 1)) ^ (q ^ (j + 1))
            else 0
          else 0) =
          ∑ j ∈ Finset.range r,
            if h : j < r then
              if j + 1 ≤ m then
                basicCoeffLattice hΛd hΛr ⟨j, h⟩ * expCoeff ΛF (m - (j + 1)) ^ (q ^ (j + 1))
              else 0
            else 0 := by
        refine Finset.sum_subset (Finset.range_mono (min_le_left r m)) fun j hj hnot ↦ ?_
        have hjr : j < r := Finset.mem_range.mp hj
        have hjm : ¬ (j + 1 ≤ m) := by
          have : min r m ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot); omega
        simp [hjr, hjm]
      rw [← hsub]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < min r m := Finset.mem_range.mp hj
      have hjr : j < r := lt_of_lt_of_le hj' (min_le_left r m)
      have hjm : j + 1 ≤ m := Nat.succ_le_of_lt (lt_of_lt_of_le hj' (min_le_right r m))
      simp [hjr, hjm]
    have hR : ∑ j ∈ Finset.range m,
        (if h : j < r then
          basicCoeffLattice hΛd hΛr ⟨j, h⟩ * expCoeff ΛF (m - (j + 1)) ^ (q ^ (j + 1))
        else 0) =
        ∑ j ∈ Finset.range (min r m),
          if h : j < r then
            basicCoeffLattice hΛd hΛr ⟨j, h⟩ * expCoeff ΛF (m - (j + 1)) ^ (q ^ (j + 1))
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_right r m)) fun j hj hnot ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hjr : ¬ (j < r) := by
        have : min r m ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot); omega
      simp [hjr]
    rw [hL, hR]
  let sconv : (ℕ → RatFunc.InftyComplex F) → (ℕ → RatFunc.InftyComplex F) →
      (ℕ → RatFunc.InftyComplex F) :=
    fun A B n ↦ ∑ i ∈ Finset.range (n + 1), A i * B (n - i) ^ (q ^ i)
  have hsconv_assoc : ∀ A B C n, sconv (sconv A B) C n = sconv A (sconv B C) n := by
    intro A B C n
    simp only [sconv]
    have hL : ∑ i ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (i + 1), A j * B (i - j) ^ (q ^ j)) * C (n - i) ^ (q ^ i) =
      ∑ j ∈ Finset.range (n + 1),
        ∑ m ∈ Finset.range (n - j + 1),
          A j * (B m ^ (q ^ j) * C (n - j - m) ^ (q ^ (j + m))) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
      · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
        have hj : j₁ = j₂ := congrArg Sigma.fst heq
        subst hj
        have hm : i₁ - j₁ = i₂ - j₁ := eq_of_heq (Sigma.mk.inj heq).2
        have hle1 : j₁ ≤ i₁ := Nat.lt_succ_iff.mp h₁.2
        have hle2 : j₁ ≤ i₂ := Nat.lt_succ_iff.mp h₂.2
        have hi : i₁ = i₂ := by omega
        subst hi; rfl
      · intro ⟨j, m⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        exact ⟨⟨j + m, j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp⟩
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        rw [show j + (i - j) = i by omega, show n - j - (i - j) = n - i by omega, mul_assoc]
    rw [hL]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inftyComplex_sum_pow_q_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_pow, ← pow_mul, ← pow_add, add_comm m j]
  let L : ℕ → RatFunc.InftyComplex F := fun i ↦ logCoeff ΛF i
  let E : ℕ → RatFunc.InftyComplex F := fun i ↦ expCoeff ΛF i
  have hLE : ∀ n, sconv L E n = if n = 0 then 1 else 0 := fun n ↦ by
    cases n with
    | zero => simp [sconv, L, E, logCoeff_zero, expCoeff_zero]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact hΛd.sum_logCoeff_mul_expCoeff_pow (Nat.succ_pos m)
  have hEL : ∀ n, sconv E L n = if n = 0 then 1 else 0 := fun n ↦ by
    cases n with
    | zero => simp [sconv, L, E, logCoeff_zero, expCoeff_zero]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact hΛd.sum_expCoeff_mul_logCoeff_pow (Nat.succ_pos m)
  have hLΦE : ∀ n, sconv (sconv L c) E n = if n = 0 then T else 0 := fun n ↦ by
    rw [hsconv_assoc]
    simp only [sconv]
    have hinner : ∀ i ∈ Finset.range (n + 1),
        L i * (∑ j ∈ Finset.range (n - i + 1), c j * E (n - i - j) ^ (q ^ j)) ^ (q ^ i) =
          L i * E (n - i) ^ (q ^ i) * T ^ (q ^ n) := fun i hi ↦ by
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hrel (n - i), mul_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hi_le]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    change sconv L E n * T ^ (q ^ n) = _
    rw [hLE n]
    cases n <;> simp
  have hLΦ_eq : ∀ k, sconv L c k = T * L k := fun k ↦ by
    have h1 : sconv (sconv (sconv L c) E) L k = sconv L c k := by
      rw [hsconv_assoc]
      change ∑ i ∈ Finset.range (k + 1), sconv L c i * (sconv E L (k - i)) ^ (q ^ i) = sconv L c k
      rw [Finset.sum_eq_single k]
      · have : sconv E L 0 = 1 := by simpa using hEL 0
        rw [Nat.sub_self, this, one_pow, mul_one]
      · intro i hi hne
        have hilt : i < k := by have := Finset.mem_range.mp hi; omega
        have hsub : k - i ≠ 0 := by omega
        have hqp : q ^ i ≠ 0 := (Nat.pow_pos (zero_lt_one.trans Finite.one_lt_card)).ne'
        rw [hEL (k - i)]
        simp only [hsub, ↓reduceIte, zero_pow hqp, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
    rw [← h1]
    change ∑ i ∈ Finset.range (k + 1), sconv (sconv L c) E i * L (k - i) ^ (q ^ i) = T * L k
    rw [Finset.sum_eq_single 0]
    · rw [hLΦE 0]; simp
    · intro i _ hne; rw [hLΦE i]; simp only [hne, ↓reduceIte, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot
  refine ⟨by simp [logCoeff_zero], fun k hk1 hkr ↦ ?_⟩
  have hmain := hLΦ_eq k
  simp only [sconv] at hmain
  have hrange : ∑ m ∈ Finset.range (k + 1), L m * c (k - m) ^ (q ^ m) =
      c k + (∑ j ∈ Finset.Ico 1 k, L (k - j) * c j ^ (q ^ (k - j))) + L k * T ^ (q ^ k) := by
    rw [Finset.sum_range_succ]
    have hlast : L k * c (k - k) ^ (q ^ k) = L k * T ^ (q ^ k) := by rw [Nat.sub_self]; simp [c]
    rw [hlast]
    congr 1
    have hsplit_k : ∑ m ∈ Finset.range k, L m * c (k - m) ^ (q ^ m) =
        c k + ∑ m ∈ Finset.range (k - 1), L (m + 1) * c (k - (m + 1)) ^ (q ^ (m + 1)) := by
      have hk_eq : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
      rw [hk_eq, Finset.sum_range_succ', add_comm]
      have h0 : L 0 * c (k - 0) ^ (q ^ 0) = c k := by simp [L, logCoeff_zero]
      rw [h0]
    rw [hsplit_k]
    congr 1
    refine Finset.sum_bij (fun m _ ↦ k - (m + 1)) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Ico]; omega
    · intro m₁ h₁ m₂ h₂ heq; simp only [Finset.mem_range] at h₁ h₂; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj
      exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm; simp only [Finset.mem_range] at hm
      rw [show k - (k - (m + 1)) = m + 1 by omega]
  rw [hrange] at hmain
  have hck : c k = basicCoeffLattice hΛd hΛr ⟨k - 1, by omega⟩ := by
    have hk0 : k ≠ 0 := by omega
    have hlt : k - 1 < r := by omega
    simp only [c, hk0, hlt, ↓reduceIte, ↓reduceDIte]
  have hmid_eq : ∑ j ∈ Finset.Ico 1 k, L (k - j) * c j ^ (q ^ (k - j)) =
      -(∑ j ∈ Finset.Ico 1 k, (-L (k - j)) *
        (if h : 1 ≤ j ∧ j ≤ r then basicCoeffLattice hΛd hΛr ⟨j - 1, by omega⟩ else 0) ^
          (q ^ (k - j))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjk : j < k := (Finset.mem_Ico.mp hj).2
    have hj0 : j ≠ 0 := by omega
    have hjr : j ≤ r := by omega
    have hjlt : j - 1 < r := by omega
    simp only [c, hj0, hjlt, hj1, hjr, and_self, ↓reduceIte, ↓reduceDIte, neg_mul, neg_neg]
  rw [hck, hmid_eq] at hmain
  have hgoal : basicCoeffLattice hΛd hΛr ⟨k - 1, by omega⟩ =
      (T ^ (q ^ k) - T) * (-L k) +
        ∑ j ∈ Finset.Ico 1 k, (-L (k - j)) *
          (if h : 1 ≤ j ∧ j ≤ r then basicCoeffLattice hΛd hΛr ⟨j - 1, by omega⟩ else 0) ^
            (q ^ (k - j)) := by
    linear_combination hmain
  simp only [hk1, hkr, and_self, ↓reduceDIte]
  exact hgoal

end AnalyticDrinfeld

end DrinfeldModular
