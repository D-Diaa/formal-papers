module

public import PaperLib.RepresentationTheory.SiltingMutation.Defs
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Algebra.Frobenius.Basic

import TauCeti.Algebra.Algebra.Frobenius.Matrix

/-!
# Symmetric Frobenius Hom-Duality and Homotopy-Category Serre Duality

Over a finite-dimensional $K$-algebra $A$ equipped with a Frobenius functional $\varphi : A \to K$
(`LinearMap.IsFrobeniusFunctional`) or a symmetric Frobenius functional
(`LinearMap.IsSymmetricFrobeniusFunctional`), this module develops the module-level Frobenius trace
and Hom-duality on right $A$-modules (`ModuleCat Aᵐᵒᵖ`) and lifts this pairing via the alternating
cochain supertrace to homotopy-category Serre duality and silting-tilting coincidence.

## Main declarations

* `LinearMap.exists_dual_coord`, `LinearMap.finite_module_of_finite_op`,
  `LinearMap.finite_modHom_of_finite`, `LinearMap.IsFrobeniusFunctional.toRegularLinearEquiv`,
  `LinearMap.IsFrobeniusFunctional.apply_unop_toRegularLinearEquiv_symm_mul`: dual coordinates,
  $K$-finiteness, and regular dual `(Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) ≃ₗ[K] Module.Dual K Q`.
* `LinearMap.frobeniusModuleTrace`, `LinearMap.frobeniusModuleTrace_eq_of_dual_coord`,
  `LinearMap.frobeniusModuleTrace_comp_comm`, `LinearMap.frobeniusModuleTrace_smulRight`,
  `LinearMap.frobeniusHomToDual`, `LinearMap.IsSymmetricFrobeniusFunctional.modHomDualEquiv`,
  `LinearMap.IsSymmetricFrobeniusFunctional.finrank_modHom_symm`: module-level Frobenius trace,
  cyclicity, rank-one identity, Hom-duality, and Hom-dimension symmetry.
* `LinearMap.cochainSupertrace`, `LinearMap.cochainSupertrace_congr_bounds`,
  `LinearMap.cochainSupertrace_symm`, `LinearMap.cochainSupertrace_congr_homotopy`,
  `LinearMap.finite_homotopyHom`, `LinearMap.finite_subcatHom`,
  `LinearMap.IsSymmetricFrobeniusFunctional.homotopySupertraceToDual`,
  `LinearMap.IsSymmetricFrobeniusFunctional.serreDualLinearEquiv`,
  `LinearMap.IsSymmetricFrobeniusFunctional.finrank_homotopyHom_symm`,
  `LinearMap.IsSymmetricFrobeniusFunctional.isPretilting_quotient_obj_iff_isPresilting`,
  `LinearMap.IsSymmetricFrobeniusFunctional.serreDualSubcatLinearEquiv`,
  `LinearMap.IsSymmetricFrobeniusFunctional.finrank_subcatHom_symm`,
  `LinearMap.IsSymmetricFrobeniusFunctional.isPretilting_iff_isPresilting_of_subcategory`,
  `LinearMap.IsSymmetricFrobeniusFunctional.isTilting_iff_isSilting_of_subcategory`,
  `LinearMap.exists_nontrivial_matrix_modHomDualEquiv`,
  `LinearMap.exists_nontrivial_not_isSymmetricFrobeniusFunctional`: cochain supertrace, Serre
  duality, subcategory transfer, silting-tilting coincidence, and non-vacuity witnesses.
-/

public section

namespace LinearMap

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ModuleCat

/-! ### Module-Level Dual Coordinates, Regular Dual Equivalence, and Frobenius Trace -/

section DualCoord
variable {A : Type*} [Ring A]

/-- Every finitely generated projective right $A$-module `P` admits finite dual projective
coordinates `(x_j, ξ_j)_{j=1}^m` satisfying `∑ j, ξ_j p • x_j = p` for every `p : P`. -/
theorem exists_dual_coord (P : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ P]
    [Module.Projective Aᵐᵒᵖ P] :
    ∃ (m : ℕ) (x : Fin m → P) (ξ : Fin m → (P →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ)),
      ∀ p : P, ∑ j : Fin m, ξ j p • x j = p := by
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := Aᵐᵒᵖ) (M := P)
  have hsurj : Function.Surjective (Fintype.linearCombination Aᵐᵒᵖ s) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]; exact hs
  obtain ⟨σ, hσ⟩ :=
    Module.projective_lifting_property (Fintype.linearCombination Aᵐᵒᵖ s) LinearMap.id hsurj
  exact ⟨m, s, fun j ↦ (LinearMap.proj j).comp σ,
    fun p ↦ by simpa [Fintype.linearCombination_apply] using LinearMap.congr_fun hσ p⟩

end DualCoord

section ModuleFrobeniusDuality
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Over a finite-dimensional $K$-algebra $A$, every finitely generated right $A$-module `P` is
finite-dimensional over $K$. -/
theorem finite_module_of_finite_op [FiniteDimensional K A] (P : ModuleCat.{u} Aᵐᵒᵖ)
    [Module.Finite Aᵐᵒᵖ P] : Module.Finite K P := by
  have : Module.Finite K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  exact Module.Finite.trans Aᵐᵒᵖ P

/-- For $K$-finite right $A$-modules `P` and `Q` over a $K$-algebra $A$, the morphism space `P ⟶ Q`
in `ModuleCat Aᵐᵒᵖ` is finite-dimensional over $K$. -/
theorem finite_modHom_of_finite (P Q : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite K P]
    [Module.Finite K Q] : Module.Finite K (P ⟶ Q) :=
  Module.Finite.of_injective
    (LinearMap.mk ⟨fun f ↦ LinearMap.mk ⟨f.hom, f.hom.map_add⟩
        (fun r x ↦ f.hom.map_smul (algebraMap K Aᵐᵒᵖ r) x), fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl :
      (P ⟶ Q) →ₗ[K] (P →ₗ[K] Q))
    fun _ _ h ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.congr_fun h x)

private def rightOrbitDual {Q : ModuleCat.{u} Aᵐᵒᵖ} (μ : Module.Dual K Q) (q : Q) :
    Module.Dual K A where
  toFun c := μ (MulOpposite.op c • q)
  map_add' c₁ c₂ := by simp [MulOpposite.op_add, add_smul]
  map_smul' r c := by
    change μ (MulOpposite.op (r • c) • q) = r • μ (MulOpposite.op c • q)
    rw [Algebra.smul_def, Algebra.commutes, MulOpposite.op_mul, mul_smul]
    exact μ.map_smul r (MulOpposite.op c • q)

section RegularEquiv
variable [FiniteDimensional K A] {φ : A →ₗ[K] K} (hφ : φ.IsFrobeniusFunctional)
  (Q : ModuleCat.{u} Aᵐᵒᵖ)

/-- Given a Frobenius functional `φ : A →ₗ[K] K` on a finite-dimensional $K$-algebra $A$ and any
right $A$-module `Q`, post-composition defines `(Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) ≃ₗ[K] Module.Dual K Q`. -/
noncomputable def IsFrobeniusFunctional.toRegularLinearEquiv :
    (Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) ≃ₗ[K] Module.Dual K Q where
  toFun g :=
    { toFun := fun q ↦ φ (g q).unop, map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by
        have hm : g (r • x) = (algebraMap K Aᵐᵒᵖ r) • g x := g.map_smul (algebraMap K Aᵐᵒᵖ r) x
        rw [hm]; change φ ((MulOpposite.op (algebraMap K A r) * g x).unop) = r • _
        rw [MulOpposite.unop_mul, MulOpposite.unop_op, ← Algebra.commutes, ← Algebra.smul_def,
          LinearMap.map_smul] }
  invFun μ :=
    { toFun := fun q ↦ MulOpposite.op (hφ.toDualEquiv.symm (rightOrbitDual μ q))
      map_add' := fun x y ↦ by
        rw [← MulOpposite.op_add]; congr 1; rw [← map_add]; congr 1
        ext c; simp [rightOrbitDual, smul_add]
      map_smul' := fun a x ↦ by
        dsimp; rw [← MulOpposite.op_unop a, ← MulOpposite.op_mul]; congr 1
        apply hφ.toDualEquiv.injective; ext c
        rw [LinearEquiv.apply_symm_apply, hφ.toDualEquiv_apply_apply, mul_assoc,
          ← hφ.toDualEquiv_apply_apply, LinearEquiv.apply_symm_apply]
        simp [rightOrbitDual, MulOpposite.op_mul, mul_smul] }
  left_inv g := by
    ext q; apply MulOpposite.unop_injective; dsimp; apply hφ.toDualEquiv.injective; ext c
    rw [LinearEquiv.apply_symm_apply, hφ.toDualEquiv_apply_apply]
    simp only [rightOrbitDual, LinearMap.coe_mk, AddHom.coe_mk, g.map_smul]; rfl
  right_inv μ := by
    ext q; simp only [LinearMap.coe_mk, AddHom.coe_mk, MulOpposite.unop_op]
    have h1 := LinearMap.congr_fun (hφ.toDualEquiv.apply_symm_apply (rightOrbitDual μ q)) 1
    rw [hφ.toDualEquiv_apply_apply, mul_one] at h1; simpa [rightOrbitDual] using h1
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional characterization of `LinearMap.IsFrobeniusFunctional.toRegularLinearEquiv`. -/
theorem IsFrobeniusFunctional.toRegularLinearEquiv_def (g : Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) :
    ⇑(hφ.toRegularLinearEquiv Q g) = fun q ↦ φ (g q).unop := by ext; rfl

/-- Evaluation of `LinearMap.IsFrobeniusFunctional.toRegularLinearEquiv` at `g` and `q`. -/
@[simp, grind =] theorem IsFrobeniusFunctional.toRegularLinearEquiv_apply
    (g : Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) (q : Q) : hφ.toRegularLinearEquiv Q g q = φ (g q).unop := by rfl

/-- Characterization of `(hφ.toRegularLinearEquiv Q).symm` via `IsFrobeniusFunctional.toDualEquiv`
and right-module orbit evaluation. -/
theorem IsFrobeniusFunctional.toDualEquiv_unop_toRegularLinearEquiv_symm_apply
    (μ : Module.Dual K Q) (q : Q) (c : A) :
    hφ.toDualEquiv ((hφ.toRegularLinearEquiv Q).symm μ q).unop c = μ (MulOpposite.op c • q) := by
  change hφ.toDualEquiv (hφ.toDualEquiv.symm (rightOrbitDual μ q)) c = _
  rw [hφ.toDualEquiv.apply_symm_apply]; rfl

/-- `simp`-normal pairing characterization of `(hφ.toRegularLinearEquiv Q).symm` against `φ`. -/
@[simp, grind =]
theorem IsFrobeniusFunctional.apply_unop_toRegularLinearEquiv_symm_mul
    (μ : Module.Dual K Q) (q : Q) (c : A) :
    φ (((hφ.toRegularLinearEquiv Q).symm μ q).unop * c) = μ (MulOpposite.op c • q) := by
  rw [← hφ.toDualEquiv_apply_apply, hφ.toDualEquiv_unop_toRegularLinearEquiv_symm_apply]

end RegularEquiv
private lemma unop_sum_finset {R ι : Type*} [AddCommMonoid R] (s : Finset ι) (f : ι → Rᵐᵒᵖ) :
    (∑ i ∈ s, f i).unop = ∑ i ∈ s, (f i).unop := by
  classical
  exact Finset.induction_on s rfl fun a t hat ih ↦ by
    rw [Finset.sum_insert hat, Finset.sum_insert hat, MulOpposite.unop_add, ih]

private lemma trace_sum_comm_of_dual_coord {φ : A →ₗ[K] K}
    (hsym : ∀ a b : A, φ (a * b) = φ (b * a)) {P₁ P₂ : ModuleCat.{u} Aᵐᵒᵖ} {m r : ℕ}
    {x : Fin m → P₁} {ξ : Fin m → (P₁ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ)} (hx : ∀ p : P₁, ∑ j, ξ j p • x j = p)
    {y : Fin r → P₂} {η : Fin r → (P₂ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ)} (hy : ∀ q : P₂, ∑ l, η l q • y l = q)
    (u : P₁ ⟶ P₂) (v : P₂ ⟶ P₁) :
    (∑ j : Fin m, φ (ξ j (v.hom (u.hom (x j)))).unop) =
      ∑ l : Fin r, φ (η l (u.hom (v.hom (y l)))).unop := by
  have hL : ∀ j : Fin m, φ (ξ j (v.hom (u.hom (x j)))).unop =
      ∑ l : Fin r, φ ((ξ j (v.hom (y l))).unop * (η l (u.hom (x j))).unop) := fun j ↦ by
    conv_lhs => rw [← hy (u.hom (x j))]
    simp only [map_sum, LinearMap.map_smul, smul_eq_mul]; rw [unop_sum_finset, map_sum]; rfl
  have hR : ∀ l : Fin r, φ (η l (u.hom (v.hom (y l)))).unop =
      ∑ j : Fin m, φ ((η l (u.hom (x j))).unop * (ξ j (v.hom (y l))).unop) := fun l ↦ by
    conv_lhs => rw [← hx (v.hom (y l))]
    simp only [map_sum, LinearMap.map_smul, smul_eq_mul]; rw [unop_sum_finset, map_sum]; rfl
  simp_rw [hL, hR]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ hsym _ _

section ModuleTraceDefs
variable (φ : A →ₗ[K] K) (P : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ P] [Module.Projective Aᵐᵒᵖ P]

/-- Canonical $K$-linear Frobenius trace `(P ⟶ P) →ₗ[K] K` on a finitely generated projective
right $A$-module `P` associated to `φ : A →ₗ[K] K`. -/
noncomputable def frobeniusModuleTrace : (P ⟶ P) →ₗ[K] K where
  toFun w := ∑ j : Fin (exists_dual_coord P).choose,
    φ (((exists_dual_coord P).choose_spec.choose_spec.choose j)
      (w.hom ((exists_dual_coord P).choose_spec.choose j))).unop
  map_add' w₁ w₂ := by simp [Finset.sum_add_distrib]
  map_smul' r w := by
    dsimp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    set ξj := (exists_dual_coord P).choose_spec.choose_spec.choose j
    set xj := (exists_dual_coord P).choose_spec.choose j
    have hm : r • w.hom xj = (algebraMap K Aᵐᵒᵖ r) • w.hom xj := rfl
    rw [hm, ξj.map_smul]; change φ ((MulOpposite.op (algebraMap K A r) * ξj (w.hom xj)).unop) = _
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, ← Algebra.commutes, ← Algebra.smul_def,
      LinearMap.map_smul, smul_eq_mul]

/-- Definitional unfolding of `LinearMap.frobeniusModuleTrace`. -/
theorem frobeniusModuleTrace_def (w : P ⟶ P) :
    frobeniusModuleTrace φ P w = ∑ j : Fin (exists_dual_coord P).choose,
      φ (((exists_dual_coord P).choose_spec.choose_spec.choose j)
        (w.hom ((exists_dual_coord P).choose_spec.choose j))).unop := by rfl

/-- Evaluation of `LinearMap.frobeniusModuleTrace` on the identity morphism `𝟙 P`. -/
@[simp, grind =]
theorem frobeniusModuleTrace_id :
    frobeniusModuleTrace φ P (𝟙 P) = ∑ j : Fin (exists_dual_coord P).choose,
      φ (((exists_dual_coord P).choose_spec.choose_spec.choose j)
        ((exists_dual_coord P).choose_spec.choose j)).unop := by rfl

end ModuleTraceDefs

/-- When `φ` is symmetric, `LinearMap.frobeniusModuleTrace` is independent of the chosen dual
projective coordinate system on `P`. -/
theorem frobeniusModuleTrace_eq_of_dual_coord {φ : A →ₗ[K] K}
    (hsym : φ.IsSymmetricFrobeniusFunctional) (P : ModuleCat.{u} Aᵐᵒᵖ)
    [Module.Finite Aᵐᵒᵖ P] [Module.Projective Aᵐᵒᵖ P] {m : ℕ} {x : Fin m → P}
    {ξ : Fin m → (P →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ)} (hx : ∀ p : P, ∑ j, ξ j p • x j = p) (w : P ⟶ P) :
    frobeniusModuleTrace φ P w = ∑ j : Fin m, φ (ξ j (w.hom (x j))).unop := by
  simpa [frobeniusModuleTrace] using trace_sum_comm_of_dual_coord hsym.apply_mul_comm
    (exists_dual_coord P).choose_spec.choose_spec.choose_spec hx (𝟙 P) w

/-- Cyclicity of `LinearMap.frobeniusModuleTrace` across morphisms between finitely generated
projective right $A$-modules when `φ` is symmetric. -/
theorem frobeniusModuleTrace_comp_comm {φ : A →ₗ[K] K} (hsym : φ.IsSymmetricFrobeniusFunctional)
    {P₁ P₂ : ModuleCat.{u} Aᵐᵒᵖ} [Module.Finite Aᵐᵒᵖ P₁] [Module.Projective Aᵐᵒᵖ P₁]
    [Module.Finite Aᵐᵒᵖ P₂] [Module.Projective Aᵐᵒᵖ P₂] (u : P₁ ⟶ P₂) (v : P₂ ⟶ P₁) :
    frobeniusModuleTrace φ P₁ (u ≫ v) = frobeniusModuleTrace φ P₂ (v ≫ u) :=
  trace_sum_comm_of_dual_coord hsym.apply_mul_comm
    (exists_dual_coord P₁).choose_spec.choose_spec.choose_spec
    (exists_dual_coord P₂).choose_spec.choose_spec.choose_spec u v

/-- Rank-one evaluation identity: `LinearMap.smulRight ξ p` has Frobenius trace `φ (ξ p).unop`. -/
theorem frobeniusModuleTrace_smulRight {φ : A →ₗ[K] K} (hsym : φ.IsSymmetricFrobeniusFunctional)
    {P : ModuleCat.{u} Aᵐᵒᵖ} [Module.Finite Aᵐᵒᵖ P] [Module.Projective Aᵐᵒᵖ P]
    (p : P) (ξ : P →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) :
    frobeniusModuleTrace φ P (ModuleCat.ofHom (LinearMap.smulRight ξ p)) = φ (ξ p).unop := by
  obtain ⟨m, x, ψ, hx⟩ := exists_dual_coord P; rw [frobeniusModuleTrace_eq_of_dual_coord hsym P hx]
  have hsum : (∑ j : Fin m, ψ j p * ξ (x j)) = ξ p := by
    conv_rhs => rw [← hx p, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ξ.map_smul, smul_eq_mul]
  have hterm : ∀ j : Fin m, φ (ψ j (ξ (x j) • p)).unop = φ (ψ j p * ξ (x j)).unop := fun j ↦ by
    rw [(ψ j).map_smul, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_mul,
      hsym.apply_mul_comm]
  simp only [LinearMap.smulRight_apply, ModuleCat.hom_ofHom]; simp_rw [hterm]
  rw [← map_sum, ← unop_sum_finset, hsum]

section HomToDualDefs
variable (φ : A →ₗ[K] K) (P Q : ModuleCat.{u} Aᵐᵒᵖ)
  [Module.Finite Aᵐᵒᵖ P] [Module.Projective Aᵐᵒᵖ P]

/-- Canonical $K$-linear map `(P ⟶ Q) →ₗ[K] Module.Dual K (Q ⟶ P)` sending `f` to
`g ↦ frobeniusModuleTrace φ P (f ≫ g)`. -/
noncomputable def frobeniusHomToDual : (P ⟶ Q) →ₗ[K] Module.Dual K (Q ⟶ P) :=
  LinearMap.mk₂ K (fun f g ↦ frobeniusModuleTrace φ P (f ≫ g))
    (fun _ _ _ ↦ by rw [Preadditive.add_comp, map_add])
    (fun _ _ _ ↦ by rw [CategoryTheory.Linear.smul_comp, LinearMap.map_smul])
    (fun _ _ _ ↦ by rw [Preadditive.comp_add, map_add])
    (fun _ _ _ ↦ by rw [CategoryTheory.Linear.comp_smul, LinearMap.map_smul])

/-- Definitional unfolding of `LinearMap.frobeniusHomToDual`. -/
theorem frobeniusHomToDual_def (f : P ⟶ Q) :
    ⇑(frobeniusHomToDual φ P Q f) = fun g ↦ frobeniusModuleTrace φ P (f ≫ g) := by rfl

/-- Evaluation of `LinearMap.frobeniusHomToDual` on `f : P ⟶ Q` and `g : Q ⟶ P`. -/
@[simp, grind =] theorem frobeniusHomToDual_apply (f : P ⟶ Q) (g : Q ⟶ P) :
    frobeniusHomToDual φ P Q f g = frobeniusModuleTrace φ P (f ≫ g) := by rfl

end HomToDualDefs
private def rankOneHomBilin {P Q : ModuleCat.{u} Aᵐᵒᵖ} :
    (Q →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) →ₗ[K] P →ₗ[K] (Q ⟶ P) :=
  LinearMap.mk₂ K (fun ξ p ↦ ModuleCat.ofHom (LinearMap.smulRight ξ p))
    (fun _ _ _ ↦ by ext; simp [add_smul]) (fun r ξ p ↦ by ext q; exact smul_assoc r (ξ q) p)
    (fun _ _ _ ↦ by ext; simp [smul_add])
    (fun r ξ p ↦ by
      ext q; dsimp; change ξ q • (algebraMap K Aᵐᵒᵖ r • p) = algebraMap K Aᵐᵒᵖ r • (ξ q • p)
      rw [← mul_smul, ← mul_smul, Algebra.commutes])

section ModHomEquiv
variable [FiniteDimensional K A] {φ : A →ₗ[K] K} (hsym : φ.IsSymmetricFrobeniusFunctional)
  (P Q : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ P] [Module.Projective Aᵐᵒᵖ P]

include hsym in
/-- Over a finite-dimensional $K$-algebra $A$ with symmetric Frobenius functional `φ`,
`LinearMap.frobeniusHomToDual` is injective for finitely generated projective `P` and any `Q`. -/
theorem IsSymmetricFrobeniusFunctional.injective_frobeniusHomToDual :
    Function.Injective (frobeniusHomToDual φ P Q) := by
  intro f₁ f₂ h12; rw [← sub_eq_zero] at h12 ⊢; set f := f₁ - f₂; rw [← map_sub] at h12
  ext p; by_contra hfp
  obtain ⟨μ, hμ_ne, -⟩ :=
    Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K Q)) (by simpa using hfp)
  let hφ := hsym.isFrobeniusFunctional; let ψ := (hφ.toRegularLinearEquiv Q).symm μ
  have h0 : frobeniusHomToDual φ P Q f (ModuleCat.ofHom (LinearMap.smulRight ψ p)) = 0 := by
    rw [h12]; rfl
  rw [frobeniusHomToDual_apply, show f ≫ ModuleCat.ofHom (LinearMap.smulRight ψ p) =
      ModuleCat.ofHom (LinearMap.smulRight (ψ.comp f.hom) p) by ext; simp,
    frobeniusModuleTrace_smulRight hsym p (ψ.comp f.hom), LinearMap.comp_apply,
    ← IsFrobeniusFunctional.toRegularLinearEquiv_apply hφ Q ψ (f.hom p),
    LinearEquiv.apply_symm_apply] at h0
  exact hμ_ne h0

variable [Module.Finite K Q]

include hsym in
/-- Over a finite-dimensional $K$-algebra $A$ with symmetric Frobenius functional `φ`,
`LinearMap.frobeniusHomToDual` is bijective for finitely generated projective `P` and $K$-finite
`Q`. -/
theorem IsSymmetricFrobeniusFunctional.bijective_frobeniusHomToDual :
    Function.Bijective (frobeniusHomToDual φ P Q) := by
  refine ⟨hsym.injective_frobeniusHomToDual P Q, fun Λ ↦ ?_⟩
  obtain ⟨m, x, ξ, hx⟩ := exists_dual_coord P; let hφ := hsym.isFrobeniusFunctional
  let L : P →ₗ[K] Module.Dual K (Module.Dual K Q) :=
    (((rankOneHomBilin (K := K)).comp (hφ.toRegularLinearEquiv Q).symm.toLinearMap).flip).compr₂ Λ
  let fFun : P →ₗ[K] Q := (Module.evalEquiv K Q).symm.toLinearMap.comp L
  have hf_smul : ∀ (a : Aᵐᵒᵖ) (p : P), fFun (a • p) = a • fFun p := fun a p ↦ by
    apply (Module.evalEquiv K Q).injective; ext μ
    have hL1 : Module.evalEquiv K Q (fFun (a • p)) μ = L (a • p) μ := by simp [fFun]
    let μ' : Module.Dual K Q :=
      { toFun := fun q ↦ μ (a • q), map_add' := fun q₁ q₂ ↦ by simp [smul_add]
        map_smul' := fun r q ↦ by
          change μ (a • (algebraMap K Aᵐᵒᵖ r • q)) = r • μ (a • q)
          rw [← mul_smul, ← Algebra.commutes, mul_smul]; exact μ.map_smul r (a • q) }
    have hL2 : Module.evalEquiv K Q (a • fFun p) μ = L p μ' :=
      LinearMap.congr_fun ((Module.evalEquiv K Q).apply_symm_apply (L p)) μ'
    rw [hL1, hL2]; dsimp [L, rankOneHomBilin]; congr 1; ext q; dsimp; rw [← mul_smul]; congr 1
    apply MulOpposite.unop_injective; rw [MulOpposite.unop_mul]
    apply hφ.toDualEquiv.injective; ext c; simp only [hφ.toDualEquiv_apply_apply]
    rw [mul_assoc, hsym.apply_mul_comm a.unop, mul_assoc,
      hφ.apply_unop_toRegularLinearEquiv_symm_mul, hφ.apply_unop_toRegularLinearEquiv_symm_mul]
    simp [μ', ← mul_smul, MulOpposite.op_mul, MulOpposite.op_unop]
  let f : P ⟶ Q := ModuleCat.ofHom { toFun := fFun, map_add' := fFun.map_add, map_smul' := hf_smul }
  refine ⟨f, LinearMap.ext fun g ↦ ?_⟩
  have hg : g = ∑ j : Fin m, ModuleCat.ofHom (LinearMap.smulRight ((ξ j).comp g.hom) (x j)) := by
    ext q; simp [hx (g.hom q)]
  conv_lhs => rw [hg]
  conv_rhs => rw [hg]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let μj := hφ.toRegularLinearEquiv Q ((ξ j).comp g.hom)
  rw [frobeniusHomToDual_apply, show f ≫ _ = ModuleCat.ofHom
      (LinearMap.smulRight (((ξ j).comp g.hom).comp f.hom) (x j)) by ext; simp,
    frobeniusModuleTrace_smulRight hsym (x j), LinearMap.comp_apply,
    show (ξ j).comp g.hom = (hφ.toRegularLinearEquiv Q).symm μj by simp [μj]]
  change φ (((hφ.toRegularLinearEquiv Q).symm μj) (fFun (x j))).unop = _
  rw [← IsFrobeniusFunctional.toRegularLinearEquiv_apply hφ Q _ (fFun (x j)),
    LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun ((Module.evalEquiv K Q).apply_symm_apply (L (x j))) μj

/-- **Module-Level Symmetric Frobenius Hom-Duality**: for finitely generated projective `P` and
$K$-finite `Q`, the Frobenius trace pairing induces `(P ⟶ Q) ≃ₗ[K] Module.Dual K (Q ⟶ P)`. -/
noncomputable def IsSymmetricFrobeniusFunctional.modHomDualEquiv :
    (P ⟶ Q) ≃ₗ[K] Module.Dual K (Q ⟶ P) :=
  LinearEquiv.ofBijective (frobeniusHomToDual φ P Q) (hsym.bijective_frobeniusHomToDual P Q)

/-- Definitional unfolding of `LinearMap.IsSymmetricFrobeniusFunctional.modHomDualEquiv`. -/
theorem IsSymmetricFrobeniusFunctional.modHomDualEquiv_def :
    (hsym.modHomDualEquiv P Q).toLinearMap = frobeniusHomToDual φ P Q := by rfl

/-- Evaluation of `LinearMap.IsSymmetricFrobeniusFunctional.modHomDualEquiv` on `f` and `g`. -/
@[simp, grind =] theorem IsSymmetricFrobeniusFunctional.modHomDualEquiv_apply (f : P ⟶ Q)
    (g : Q ⟶ P) : hsym.modHomDualEquiv P Q f g = frobeniusModuleTrace φ P (f ≫ g) := by rfl

include hsym in
/-- Over a finite-dimensional $K$-algebra $A$ equipped with a symmetric Frobenius functional `φ`,
`Module.finrank K (P ⟶ Q) = Module.finrank K (Q ⟶ P)` whenever `P` is finitely generated
projective over `Aᵐᵒᵖ` and `Q` is finite-dimensional over $K$. -/
theorem IsSymmetricFrobeniusFunctional.finrank_modHom_symm :
    Module.finrank K (P ⟶ Q) = Module.finrank K (Q ⟶ P) := by
  have := finite_module_of_finite_op (K := K) P; have := finite_modHom_of_finite (K := K) Q P
  exact (hsym.modHomDualEquiv P Q).finrank_eq.trans Subspace.dual_finrank_eq

end ModHomEquiv
end ModuleFrobeniusDuality

/-! ### Cochain Supertrace, Homotopy-Category Serre Duality, and Subcategory Transfer -/

section CochainSupertrace
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
private lemma isZero_of_notMem_Icc {C : Type*} [Category* C] [Preadditive C]
    (P : CochainComplex C ℤ) (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    {i : ℤ} (hi : i ∉ Finset.Icc a b) : IsZero (P.X i) := by
  rw [Finset.mem_Icc, not_and_or] at hi; rcases hi with hlt | hgt
  · exact (CochainComplex.isStrictlyGE_iff P a).mp inferInstance i (by omega)
  · exact (CochainComplex.isStrictlyLE_iff P b).mp inferInstance i (by omega)

section SupertraceDefs
variable (φ : A →ₗ[K] K) (a b : ℤ) (P X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
  [∀ i, Module.Finite Aᵐᵒᵖ (P.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (P.X i)]

/-- Cochain-level $K$-bilinear Frobenius supertrace pairing `(P ⟶ X) →ₗ[K] (X ⟶ P) →ₗ[K] K`. -/
noncomputable def cochainSupertrace : (P ⟶ X) →ₗ[K] (X ⟶ P) →ₗ[K] K :=
  LinearMap.mk₂ K (fun α β ↦ ∑ i ∈ Finset.Icc a b,
      (i.negOnePow : ℤ) • frobeniusModuleTrace φ (P.X i) (α.f i ≫ β.f i))
    (fun _ _ _ ↦ by simp [HomologicalComplex.add_f_apply, Preadditive.add_comp, smul_add,
      Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [HomologicalComplex.smul_f_apply, CategoryTheory.Linear.smul_comp,
      LinearMap.map_smul, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _)
    (fun _ _ _ ↦ by simp [HomologicalComplex.add_f_apply, Preadditive.comp_add, smul_add,
      Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [HomologicalComplex.smul_f_apply, CategoryTheory.Linear.comp_smul,
      LinearMap.map_smul, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _)

/-- Definitional unfolding of `LinearMap.cochainSupertrace`. -/
theorem cochainSupertrace_def (α : P ⟶ X) (β : X ⟶ P) : cochainSupertrace φ a b P X α β =
    ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) • frobeniusModuleTrace φ (P.X i) (α.f i ≫ β.f i) :=
  by rfl

end SupertraceDefs
private lemma cochainSupertrace_eq_sum_of_subset (φ : A →ₗ[K] K)
    (a b : ℤ) (P X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ i, Module.Finite Aᵐᵒᵖ (P.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (P.X i)]
    {I : Finset ℤ} (hsub : Finset.Icc a b ⊆ I) (α : P ⟶ X) (β : X ⟶ P) :
    cochainSupertrace φ a b P X α β =
      ∑ i ∈ I, (i.negOnePow : ℤ) • frobeniusModuleTrace φ (P.X i) (α.f i ≫ β.f i) :=
  Finset.sum_subset hsub fun i _ hi ↦ by
    rw [(isZero_of_notMem_Icc P a b hi).eq_of_src (α.f i ≫ β.f i) 0, map_zero, smul_zero]

/-- `LinearMap.cochainSupertrace` is independent of the support-bounding interval `[a, b]`. -/
theorem cochainSupertrace_congr_bounds (φ : A →ₗ[K] K) (a b a' b' : ℤ)
    (P X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] [P.IsStrictlyGE a'] [P.IsStrictlyLE b']
    [∀ i, Module.Finite Aᵐᵒᵖ (P.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (P.X i)]
    (α : P ⟶ X) (β : X ⟶ P) :
    cochainSupertrace φ a b P X α β = cochainSupertrace φ a' b' P X α β := by
  let I := Finset.Icc (min a a') (max b b')
  rw [cochainSupertrace_eq_sum_of_subset φ a b P X (I := I)
      (fun _ hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega),
    cochainSupertrace_eq_sum_of_subset φ a' b' P X (I := I)
      (fun _ hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)]

/-- `LinearMap.cochainSupertrace` vanishes whenever its left argument `α` is null-homotopic. -/
theorem cochainSupertrace_eq_zero_of_homotopy_left {φ : A →ₗ[K] K}
    (hsym : φ.IsSymmetricFrobeniusFunctional) (a b : ℤ)
    (P X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ i, Module.Finite Aᵐᵒᵖ (P.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (P.X i)]
    {α : P ⟶ X} (H : Homotopy α 0) (β : X ⟶ P) :
    cochainSupertrace φ a b P X α β = 0 := by
  let N : ℤ := a - 1; let k : ℕ := (max b a + 1 - N).toNat
  let emb : ℕ ↪ ℤ := ⟨fun r ↦ N + (r : ℤ), fun x y h ↦ by dsimp at h; omega⟩
  have hsub : Finset.Icc a b ⊆ (Finset.range k).map emb := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; rw [Finset.mem_map]
    exact ⟨(i - N).toNat, Finset.mem_range.mpr (by omega), by change N + _ = i; omega⟩
  rw [cochainSupertrace_eq_sum_of_subset φ a b P X hsub, Finset.sum_map]
  let g : ℕ → K := fun r ↦ ((N + (r : ℤ)).negOnePow : ℤ) • frobeniusModuleTrace φ
    (P.X (N + (r : ℤ))) ((H.hom (N + (r : ℤ)) (N + (r : ℤ) - 1) ≫ β.f (N + (r : ℤ) - 1)) ≫
      P.d (N + (r : ℤ) - 1) (N + (r : ℤ)))
  have hstep : ∀ r ∈ Finset.range k, ((emb r).negOnePow : ℤ) • frobeniusModuleTrace φ
      (P.X (emb r)) (α.f (emb r) ≫ β.f (emb r)) = g r - g (r + 1) := fun r _ ↦ by
    let i : ℤ := N + (r : ℤ); have hc := H.comm i =≫ β.f i
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
      prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (i - 1) i by simp),
      HomologicalComplex.zero_f_apply, add_zero, Preadditive.add_comp, Category.assoc,
      Category.assoc, ← β.comm (i - 1) i, ← Category.assoc (H.hom i (i - 1))] at hc
    change (i.negOnePow : ℤ) • frobeniusModuleTrace φ (P.X i) (α.f i ≫ β.f i) = g r - g (r + 1)
    rw [hc, map_add, smul_add, frobeniusModuleTrace_comp_comm hsym (P.d i (i + 1)),
      show g (r + 1) = ((i + 1).negOnePow : ℤ) • frobeniusModuleTrace φ (P.X (i + 1))
        ((H.hom (i + 1) i ≫ β.f i) ≫ P.d i (i + 1)) by
        dsimp only [g]; rw [show N + ((r + 1 : ℕ) : ℤ) = i + 1 by dsimp [i]; omega,
          show i + 1 - 1 = i by omega],
      show g r = (i.negOnePow : ℤ) • _ from rfl, Int.negOnePow_succ, Units.val_neg,
      neg_smul, sub_neg_eq_add, add_comm]
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub']
  have hg0 : ∀ r : ℕ, N + (r : ℤ) ∉ Finset.Icc a b → g r = 0 := fun r hr ↦ by
    dsimp only [g]
    have he0 : (H.hom (N + (r : ℤ)) (N + (r : ℤ) - 1) ≫ β.f (N + (r : ℤ) - 1)) ≫
        P.d (N + (r : ℤ) - 1) (N + (r : ℤ)) = 0 := (isZero_of_notMem_Icc P a b hr).eq_of_src _ 0
    rw [he0, map_zero, smul_zero]
  rw [hg0 0 (by rw [Finset.mem_Icc]; omega), hg0 k (by rw [Finset.mem_Icc]; omega), sub_self]

private noncomputable def liftBilinAlongSurjective {M₁ N₁ M₂ N₂ : Type*}
    [AddCommMonoid M₁] [AddCommMonoid N₁] [AddCommMonoid M₂] [AddCommMonoid N₂]
    [Module K M₁] [Module K N₁] [Module K M₂] [Module K N₂] {π₁ : M₁ →ₗ[K] N₁} {π₂ : M₂ →ₗ[K] N₂}
    (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂) (B : M₁ →ₗ[K] M₂ →ₗ[K] K)
    (hB : ∀ {a₁ a₂ b₁ b₂}, π₁ a₁ = π₁ a₂ → π₂ b₁ = π₂ b₂ → B a₁ b₁ = B a₂ b₂) :
    N₁ →ₗ[K] Module.Dual K N₂ where
  toFun x :=
    { toFun := fun y ↦ B (hπ₁ x).choose (hπ₂ y).choose
      map_add' := fun y₁ y₂ ↦ by rw [hB rfl (show π₂ (hπ₂ (y₁ + y₂)).choose =
        π₂ ((hπ₂ y₁).choose + (hπ₂ y₂).choose) by rw [(hπ₂ _).choose_spec, map_add,
        (hπ₂ y₁).choose_spec, (hπ₂ y₂).choose_spec]), map_add]
      map_smul' := fun r y ↦ by dsimp; rw [hB rfl (show π₂ (hπ₂ (r • y)).choose =
        π₂ (r • (hπ₂ y).choose) by rw [(hπ₂ _).choose_spec, map_smul, (hπ₂ y).choose_spec]),
        map_smul, smul_eq_mul] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by dsimp; rw [hB (show π₁ (hπ₁ (x₁ + x₂)).choose =
    π₁ ((hπ₁ x₁).choose + (hπ₁ x₂).choose) by rw [(hπ₁ _).choose_spec, map_add,
    (hπ₁ x₁).choose_spec, (hπ₁ x₂).choose_spec]) rfl, map_add, LinearMap.add_apply]
  map_smul' r x := LinearMap.ext fun y ↦ by dsimp; rw [hB (show π₁ (hπ₁ (r • x)).choose =
    π₁ (r • (hπ₁ x).choose) by rw [(hπ₁ _).choose_spec, map_smul, (hπ₁ x).choose_spec]) rfl,
    map_smul, LinearMap.smul_apply, smul_eq_mul]

section HomotopySupertrace
variable {φ : A →ₗ[K] K} (hsym : φ.IsSymmetricFrobeniusFunctional)
  (a b c d : ℤ) (P X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
  [P.IsStrictlyGE a] [P.IsStrictlyLE b] [X.IsStrictlyGE c] [X.IsStrictlyLE d]
  [∀ i, Module.Finite Aᵐᵒᵖ (P.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (P.X i)]
  [∀ i, Module.Finite Aᵐᵒᵖ (X.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (X.X i)]

include hsym in
/-- Symmetry of `LinearMap.cochainSupertrace` on strictly bounded complexes of finitely generated
projective right $A$-modules when `φ` is symmetric. -/
theorem cochainSupertrace_symm (α : P ⟶ X) (β : X ⟶ P) :
    cochainSupertrace φ a b P X α β = cochainSupertrace φ c d X P β α := by
  let I := Finset.Icc (min a c) (max b d)
  have h1 : Finset.Icc a b ⊆ I := fun _ hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega
  have h2 : Finset.Icc c d ⊆ I := fun _ hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega
  rw [cochainSupertrace_eq_sum_of_subset φ a b P X h1,
    cochainSupertrace_eq_sum_of_subset φ c d X P h2]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg ((i.negOnePow : ℤ) • ·)
    (frobeniusModuleTrace_comp_comm hsym (α.f i) (β.f i))

include hsym c d in
/-- `LinearMap.cochainSupertrace` vanishes whenever its right argument `β` is null-homotopic. -/
theorem cochainSupertrace_eq_zero_of_homotopy_right (α : P ⟶ X) {β : X ⟶ P} (H : Homotopy β 0) :
    cochainSupertrace φ a b P X α β = 0 :=
  (cochainSupertrace_symm hsym a b c d P X α β).trans
    (cochainSupertrace_eq_zero_of_homotopy_left hsym c d X P H α)

include hsym c d in
/-- `LinearMap.cochainSupertrace` respects homotopy equivalence in both cochain arguments. -/
theorem cochainSupertrace_congr_homotopy {α₁ α₂ : P ⟶ X} {β₁ β₂ : X ⟶ P}
    (hα : (HomotopyCategory.quotient _ (.up ℤ)).map α₁ =
      (HomotopyCategory.quotient _ (.up ℤ)).map α₂)
    (hβ : (HomotopyCategory.quotient _ (.up ℤ)).map β₁ =
      (HomotopyCategory.quotient _ (.up ℤ)).map β₂) :
    cochainSupertrace φ a b P X α₁ β₁ = cochainSupertrace φ a b P X α₂ β₂ := by
  have Hα : Nonempty (Homotopy (α₁ - α₂) 0) := (HomotopyCategory.quotient_map_eq_zero_iff _).mp
    (by rw [Functor.map_sub, hα, sub_self])
  have Hβ : Nonempty (Homotopy (β₁ - β₂) 0) := (HomotopyCategory.quotient_map_eq_zero_iff _).mp
    (by rw [Functor.map_sub, hβ, sub_self])
  have h1 := cochainSupertrace_eq_zero_of_homotopy_left hsym a b P X Hα.some β₁
  have h2 := cochainSupertrace_eq_zero_of_homotopy_right hsym a b c d P X α₂ Hβ.some
  rw [map_sub, LinearMap.sub_apply] at h1; rw [map_sub] at h2
  exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2)

/-- Homotopy-category Frobenius supertrace $K$-linear map into the $K$-linear dual. -/
noncomputable def IsSymmetricFrobeniusFunctional.homotopySupertraceToDual :
    ((HomotopyCategory.quotient _ (.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient _ (.up ℤ)).obj X) →ₗ[K]
      Module.Dual K ((HomotopyCategory.quotient _ (.up ℤ)).obj X ⟶
        (HomotopyCategory.quotient _ (.up ℤ)).obj P) :=
  liftBilinAlongSurjective (π₁ := (HomotopyCategory.quotient _ (.up ℤ)).mapLinearMap K)
    (π₂ := (HomotopyCategory.quotient _ (.up ℤ)).mapLinearMap K)
    (HomotopyCategory.quotient _ (.up ℤ)).map_surjective
    (HomotopyCategory.quotient _ (.up ℤ)).map_surjective (cochainSupertrace φ a b P X)
    (fun hα hβ ↦ cochainSupertrace_congr_homotopy hsym a b c d P X hα hβ)

/-- Definitional unfolding of
`LinearMap.IsSymmetricFrobeniusFunctional.homotopySupertraceToDual`. -/
theorem IsSymmetricFrobeniusFunctional.homotopySupertraceToDual_def
    (f : (HomotopyCategory.quotient _ (.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient _ (.up ℤ)).obj X)
    (g : (HomotopyCategory.quotient _ (.up ℤ)).obj X ⟶
      (HomotopyCategory.quotient _ (.up ℤ)).obj P) :
    hsym.homotopySupertraceToDual a b c d P X f g = cochainSupertrace φ a b P X
      ((HomotopyCategory.quotient _ (.up ℤ)).map_surjective f).choose
      ((HomotopyCategory.quotient _ (.up ℤ)).map_surjective g).choose := by rfl

/-- Evaluation of `LinearMap.IsSymmetricFrobeniusFunctional.homotopySupertraceToDual` on
quotient-functor images of cochain morphisms `α` and `β`. -/
@[simp, grind =]
theorem IsSymmetricFrobeniusFunctional.homotopySupertraceToDual_map (α : P ⟶ X) (β : X ⟶ P) :
    hsym.homotopySupertraceToDual a b c d P X
      ((HomotopyCategory.quotient _ (.up ℤ)).map α)
      ((HomotopyCategory.quotient _ (.up ℤ)).map β) = cochainSupertrace φ a b P X α β :=
  cochainSupertrace_congr_homotopy hsym a b c d P X
    ((HomotopyCategory.quotient _ (.up ℤ)).map_surjective _).choose_spec
    ((HomotopyCategory.quotient _ (.up ℤ)).map_surjective _).choose_spec

end HomotopySupertrace
private lemma negOnePow_mul_self_int (m : ℤ) : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma eqToHom_comp_d {C : Type*} [Category* C] [Preadditive C] (X : CochainComplex C ℤ)
    {i i' j : ℤ} (h : i = i') : eqToHom (congrArg X.X h) ≫ X.d i' j = X.d i j := by subst h; simp

private noncomputable def boundedCoboundaryLinearMap
    (I : Finset ℤ) (P X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) :
    (∀ i : I, (P.X i.1 ⟶ X.X (i.1 - 1))) →ₗ[K] (∀ i : I, (P.X i.1 ⟶ X.X i.1)) where
  toFun s i :=
    (if hi1 : i.1 + 1 ∈ I then P.d i.1 (i.1 + 1) ≫ s ⟨i.1 + 1, hi1⟩ ≫
      eqToHom (congrArg X.X (by omega : i.1 + 1 - 1 = i.1)) else 0) + s i ≫ X.d (i.1 - 1) i.1
  map_add' s₁ s₂ := funext fun i ↦ by
    dsimp; split_ifs
    · simp only [Preadditive.comp_add, Preadditive.add_comp]; abel
    · simp only [zero_add, Preadditive.add_comp]
  map_smul' r s := funext fun i ↦ by
    dsimp; split_ifs <;>
      simp [CategoryTheory.Linear.comp_smul, CategoryTheory.Linear.smul_comp, smul_add]

private lemma boundedCoboundaryLinearMap_single
    (I : Finset ℤ) (P X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
    {i : ℤ} (hi : i ∈ I) (hj : i + 1 ∈ I) (s₀ : P.X (i + 1) ⟶ X.X i) :
    boundedCoboundaryLinearMap (K := K) I P X
        (LinearMap.single K (fun k : I ↦ P.X k.1 ⟶ X.X (k.1 - 1)) ⟨i + 1, hj⟩
          (s₀ ≫ eqToHom (congrArg X.X (by omega : i = i + 1 - 1)))) =
      LinearMap.single K (fun k : I ↦ P.X k.1 ⟶ X.X k.1) ⟨i, hi⟩ (P.d i (i + 1) ≫ s₀) +
        LinearMap.single K (fun k : I ↦ P.X k.1 ⟶ X.X k.1) ⟨i + 1, hj⟩
          (s₀ ≫ X.d i (i + 1)) := by
  funext ⟨kv, hkv⟩; simp only [Pi.add_apply, LinearMap.single_apply, boundedCoboundaryLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk]; congr 1
  · by_cases hk : (⟨kv, hkv⟩ : I) = ⟨i, hi⟩
    · injection hk with hval; subst hval; simp [hj]
    · rw [Pi.single_eq_of_ne hk]; split_ifs with hk1
      · have hne : (⟨kv + 1, hk1⟩ : I) ≠ ⟨i + 1, hj⟩ := fun h ↦ hk <| Subtype.ext (by
          change kv = i; have hval : kv + 1 = i + 1 := congrArg Subtype.val h; omega)
        rw [Pi.single_eq_of_ne hne, Limits.zero_comp, Limits.comp_zero]
      · rfl
  · by_cases hk1 : (⟨kv, hkv⟩ : I) = ⟨i + 1, hj⟩
    · injection hk1 with hval; subst hval; rw [Pi.single_eq_same, Pi.single_eq_same,
        Category.assoc, eqToHom_comp_d X (by omega : i = i + 1 - 1)]
    · rw [Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk1, Limits.zero_comp]

private lemma nonempty_homotopy_of_mem_range_boundedCoboundary
    (a b : ℤ) (I : Finset ℤ) (hsubP : Finset.Icc a b ⊆ I)
    (P X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b] {α : P ⟶ X}
    (hmem : (fun i : I ↦ α.f i.1) ∈ LinearMap.range (boundedCoboundaryLinearMap (K := K) I P X)) :
    Nonempty (Homotopy α 0) := by
  rcases hmem with ⟨s, hs⟩
  refine ⟨{
    hom := fun p q ↦ if hp : p ∈ I then
      if hq : q = p - 1 then s ⟨p, hp⟩ ≫ eqToHom (congrArg X.X hq.symm) else 0 else 0
    zero := fun p q hpq ↦ by
      by_cases hp : p ∈ I <;> by_cases hq : q = p - 1 <;>
        [exact (hpq (by change q + 1 = p; omega)).elim; simp [hp, hq]; simp [hp]; simp [hp]]
    comm := fun p ↦ by
      by_cases hp : p ∈ I
      · rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) by simp),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p by simp),
          HomologicalComplex.zero_f_apply, add_zero, ← congrFun hs ⟨p, hp⟩]
        dsimp [boundedCoboundaryLinearMap]; congr 1
        · by_cases hp1 : p + 1 ∈ I
          · simp only [hp1, eq_true (by omega : p = p + 1 - 1), dite_true]
          · simp only [hp1, dite_false, Limits.comp_zero]
        · simp only [hp, dite_true, ite_true, Category.comp_id]
      · exact (isZero_of_notMem_Icc P a b fun hm ↦ hp (hsubP hm)).eq_of_src _ _ }⟩

end CochainSupertrace

section SerreDuality
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

/-- Over a finite-dimensional $K$-algebra $A$, for `P` strictly bounded in `[a, b]` and `X` with
finitely generated right $A$-module terms, `Q(P) ⟶ Q(X)` is finite-dimensional over $K$. -/
theorem finite_homotopyHom (a b : ℤ) (P X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ i, Module.Finite Aᵐᵒᵖ (P.X i)] [∀ i, Module.Finite Aᵐᵒᵖ (X.X i)] :
    Module.Finite K ((HomotopyCategory.quotient _ (.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient _ (.up ℤ)).obj X) := by
  have := fun i ↦ finite_module_of_finite_op (K := K) (P.X i)
  have := fun i ↦ finite_module_of_finite_op (K := K) (X.X i)
  have : ∀ i : Finset.Icc a b, Module.Finite K (P.X i.1 ⟶ X.X i.1) :=
    fun i ↦ finite_modHom_of_finite (P.X i.1) (X.X i.1)
  have : Module.Finite K (P ⟶ X) := Module.Finite.of_injective
    ({ toFun := fun α (i : Finset.Icc a b) ↦ α.f i.1, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : (P ⟶ X) →ₗ[K] ∀ i : Finset.Icc a b, (P.X i.1 ⟶ X.X i.1))
    fun α₁ α₂ h ↦ HomologicalComplex.hom_ext _ _ fun i ↦
      if hi : i ∈ Finset.Icc a b then congrFun h ⟨i, hi⟩
      else (isZero_of_notMem_Icc P a b hi).eq_of_src _ _
  let Q := HomotopyCategory.quotient (ModuleCat.{u} Aᵐᵒᵖ) (.up ℤ)
  exact Module.Finite.of_surjective (Q.mapLinearMap K) Q.map_surjective

section PairSerreDuality
variable {φ : A →ₗ[K] K} (hsym : φ.IsSymmetricFrobeniusFunctional)
  (a b c d : ℤ) (P X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
  [P.IsStrictlyGE a] [P.IsStrictlyLE b] [X.IsStrictlyGE c] [X.IsStrictlyLE d]
  [∀ i, Module.Finite Aᵐᵒᵖ (P.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (P.X i)]
  [∀ i, Module.Finite Aᵐᵒᵖ (X.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (X.X i)]

include hsym in
private lemma exists_cochainHom_of_le_ker_boundedCoboundary
    (I : Finset ℤ) (hsubP : Finset.Icc a b ⊆ I)
    (hleftX : ∀ i : ℤ, i + 1 ∈ I → i ∉ I → i ∉ Finset.Icc c d)
    {ℓ : Module.Dual K (∀ i : I, (P.X i.1 ⟶ X.X i.1))}
    (hℓ_ker : LinearMap.range (boundedCoboundaryLinearMap (K := K) I P X) ≤ LinearMap.ker ℓ) :
    ∃ ψ : X ⟶ P, ∀ α : P ⟶ X,
      cochainSupertrace φ a b P X α ψ = ℓ (fun i : I ↦ α.f i.1) := by
  have : ∀ j : ℤ, Module.Finite K (P.X j) := fun j ↦ finite_module_of_finite_op (P.X j)
  let ψI : ∀ i : I, (X.X i.1 ⟶ P.X i.1) := fun i ↦
    (i.1.negOnePow : ℤ) • (hsym.modHomDualEquiv (X.X i.1) (P.X i.1)).symm
      (ℓ.comp (LinearMap.single K (fun j : I ↦ P.X j.1 ⟶ X.X j.1) i))
  have hℓ_single : ∀ (m : I) (u : P.X m.1 ⟶ X.X m.1),
      ℓ (LinearMap.single K (fun k : I ↦ P.X k.1 ⟶ X.X k.1) m u) =
        (m.1.negOnePow : ℤ) • frobeniusModuleTrace φ (X.X m.1) (ψI m ≫ u) := fun m u ↦ by
    have h := LinearMap.congr_fun ((hsym.modHomDualEquiv (X.X m.1) (P.X m.1)).apply_symm_apply
      (ℓ.comp (LinearMap.single K (fun k : I ↦ P.X k.1 ⟶ X.X k.1) m))) u
    rw [hsym.modHomDualEquiv_apply, LinearMap.comp_apply] at h; rw [← h]; dsimp [ψI]
    rw [CategoryTheory.Linear.smul_comp, map_zsmul, smul_smul, negOnePow_mul_self_int, one_smul]
  let ψf : ∀ j : ℤ, X.X j ⟶ P.X j := fun j ↦ if hj : j ∈ I then ψI ⟨j, hj⟩ else 0
  refine ⟨{ f := ψf, comm' := fun i j hij ↦ ?_ }, fun α ↦ ?_⟩
  · have hj_eq : i + 1 = j := hij; subst hj_eq
    by_cases hj : i + 1 ∈ I
    · by_cases hi : i ∈ I
      · apply hsym.injective_frobeniusHomToDual (X.X i) (P.X (i + 1))
        ext s₀; simp only [frobeniusHomToDual_apply, ψf, hi, hj, dite_true]
        have h0 : ℓ (boundedCoboundaryLinearMap (K := K) I P X
            (LinearMap.single K (fun k : I ↦ P.X k.1 ⟶ X.X (k.1 - 1)) ⟨i + 1, hj⟩
              (s₀ ≫ eqToHom (congrArg X.X (by omega : i = i + 1 - 1))))) = 0 :=
          hℓ_ker (LinearMap.mem_range_self _ _)
        rw [boundedCoboundaryLinearMap_single I P X hi hj s₀, map_add, hℓ_single, hℓ_single,
          ← Category.assoc (ψI ⟨i, hi⟩), ← Category.assoc (ψI ⟨i + 1, hj⟩),
          frobeniusModuleTrace_comp_comm hsym (ψI ⟨i + 1, hj⟩ ≫ s₀) (X.d i (i + 1)),
          ← Category.assoc (X.d i (i + 1)), Int.negOnePow_succ, Units.val_neg, neg_smul,
          ← sub_eq_add_neg, ← smul_sub] at h0
        exact sub_eq_zero.mp (by
          simpa [smul_smul, negOnePow_mul_self_int] using congrArg ((i.negOnePow : ℤ) • ·) h0)
      · exact (isZero_of_notMem_Icc X c d (hleftX i hj hi)).eq_of_src _ _
    · by_cases hi : i ∈ I
      · exact (isZero_of_notMem_Icc P a b fun hm ↦ hj (hsubP hm)).eq_of_tgt _ _
      · simp only [ψf, hi, hj, dite_false, Limits.zero_comp, Limits.comp_zero]
  · rw [cochainSupertrace_eq_sum_of_subset φ a b P X hsubP, ← Finset.sum_coe_sort I]
    conv_rhs => rw [show (fun i : I ↦ α.f i.1) =
      ∑ i : I, LinearMap.single K (fun j : I ↦ P.X j.1 ⟶ X.X j.1) i (α.f i.1) by ext i; simp,
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hℓ_single, frobeniusModuleTrace_comp_comm hsym (α.f i.1)]; simp only [ψf, i.2, dite_true]

/-- Over a finite-dimensional $K$-algebra $A$ with symmetric Frobenius functional `φ`,
`homotopySupertraceToDual` is injective on strictly bounded finite-projective complexes. -/
theorem IsSymmetricFrobeniusFunctional.injective_homotopySupertraceToDual :
    Function.Injective (hsym.homotopySupertraceToDual a b c d P X) := by
  let Q := HomotopyCategory.quotient (ModuleCat.{u} Aᵐᵒᵖ) (.up ℤ)
  intro f₁ f₂ h12; rw [← sub_eq_zero, ← map_sub] at h12; rw [← sub_eq_zero]
  obtain ⟨α, hα⟩ := Q.map_surjective (f₁ - f₂); rw [← hα] at h12 ⊢; by_contra hne
  let I := Finset.Icc (min a c - 1) (max (max b d) a + 1)
  have hsubP : Finset.Icc a b ⊆ I := fun _ hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega
  have hleftX : ∀ i : ℤ, i + 1 ∈ I → i ∉ I → i ∉ Finset.Icc c d := fun i hj hi hcd ↦ hi <| by
    rw [Finset.mem_Icc] at hcd hj ⊢; exact ⟨by omega, by omega⟩
  have hnotMem : (fun i : I ↦ α.f i.1) ∉
      LinearMap.range (boundedCoboundaryLinearMap (K := K) I P X) := fun hmem ↦
    hne ((HomotopyCategory.quotient_map_eq_zero_iff α).mpr
      (nonempty_homotopy_of_mem_range_boundedCoboundary (K := K) a b I hsubP P X hmem))
  obtain ⟨ℓ, hℓ_ne, hℓ_ker⟩ := Submodule.exists_le_ker_of_notMem hnotMem
  obtain ⟨ψ, hψ⟩ := exists_cochainHom_of_le_ker_boundedCoboundary hsym a b c d P X I
    hsubP hleftX hℓ_ker
  have hzero : hsym.homotopySupertraceToDual a b c d P X (Q.map α) (Q.map ψ) = 0 := by
    rw [h12]; rfl
  rw [hsym.homotopySupertraceToDual_map, hψ α] at hzero; exact hℓ_ne hzero

/-- **Homotopy-Category Serre Duality**: for strictly bounded complexes `P` and `X` of finitely
generated projective right $A$-modules, the Frobenius supertrace induces a canonical $K$-linear
equivalence `(Q(P) ⟶ Q(X)) ≃ₗ[K] Module.Dual K (Q(X) ⟶ Q(P))`. -/
noncomputable def IsSymmetricFrobeniusFunctional.serreDualLinearEquiv :
    ((HomotopyCategory.quotient _ (.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient _ (.up ℤ)).obj X) ≃ₗ[K]
      Module.Dual K ((HomotopyCategory.quotient _ (.up ℤ)).obj X ⟶
        (HomotopyCategory.quotient _ (.up ℤ)).obj P) :=
  LinearEquiv.ofBijective (hsym.homotopySupertraceToDual a b c d P X) <| by
    have := finite_homotopyHom (K := K) a b P X; have := finite_homotopyHom (K := K) c d X P
    have hinj := hsym.injective_homotopySupertraceToDual a b c d P X
    have hle1 := LinearMap.finrank_le_finrank_of_injective hinj
    have hle2 := LinearMap.finrank_le_finrank_of_injective
      (hsym.injective_homotopySupertraceToDual c d a b X P)
    rw [Subspace.dual_finrank_eq] at hle1 hle2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq]; omega)).mp hinj⟩

/-- Definitional unfolding of `LinearMap.IsSymmetricFrobeniusFunctional.serreDualLinearEquiv`. -/
theorem IsSymmetricFrobeniusFunctional.serreDualLinearEquiv_def :
    (hsym.serreDualLinearEquiv a b c d P X).toLinearMap =
      hsym.homotopySupertraceToDual a b c d P X := by rfl

/-- Evaluation of `LinearMap.IsSymmetricFrobeniusFunctional.serreDualLinearEquiv` on
quotient-functor images of cochain morphisms `α` and `β`. -/
@[simp, grind =] theorem IsSymmetricFrobeniusFunctional.serreDualLinearEquiv_map
    (α : P ⟶ X) (β : X ⟶ P) :
    hsym.serreDualLinearEquiv a b c d P X
      ((HomotopyCategory.quotient _ (.up ℤ)).map α)
      ((HomotopyCategory.quotient _ (.up ℤ)).map β) = cochainSupertrace φ a b P X α β :=
  hsym.homotopySupertraceToDual_map a b c d P X α β

include hsym a b c d in
/-- Strictly bounded complexes `P` and `X` of finitely generated projective right $A$-modules over
a symmetric Frobenius $K$-algebra $A$ have equal $K$-dimensions of homotopy morphism spaces. -/
theorem IsSymmetricFrobeniusFunctional.finrank_homotopyHom_symm :
    Module.finrank K ((HomotopyCategory.quotient _ (.up ℤ)).obj P ⟶
        (HomotopyCategory.quotient _ (.up ℤ)).obj X) =
      Module.finrank K ((HomotopyCategory.quotient _ (.up ℤ)).obj X ⟶
        (HomotopyCategory.quotient _ (.up ℤ)).obj P) := by
  have := finite_homotopyHom (K := K) c d X P
  exact (hsym.serreDualLinearEquiv a b c d P X).finrank_eq.trans Subspace.dual_finrank_eq

end PairSerreDuality

/-- Over a finite-dimensional $K$-algebra $A$ equipped with a symmetric Frobenius functional `φ`,
the homotopy-category image `Q(P)` of any strictly bounded complex `P` of finitely generated
projective right $A$-modules is pretilting if and only if it is presilting. -/
theorem IsSymmetricFrobeniusFunctional.isPretilting_quotient_obj_iff_isPresilting
    {φ : A →ₗ[K] K} (hsym : φ.IsSymmetricFrobeniusFunctional) (a b : ℤ)
    (P : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ i, Module.Finite Aᵐᵒᵖ (P.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (P.X i)] :
    IsPretilting ((HomotopyCategory.quotient _ (.up ℤ)).obj P) ↔
      IsPresilting ((HomotopyCategory.quotient _ (.up ℤ)).obj P) := by
  let Q := HomotopyCategory.quotient (ModuleCat.{u} Aᵐᵒᵖ) (.up ℤ); let T := Q.obj P
  refine ⟨IsPretilting.isPresilting, fun hPre n hn f ↦ ?_⟩
  by_cases hpos : 0 < n
  · exact hPre n hpos f
  · have hneg : 0 < -n := by omega
    have : (P⟦-n⟧).IsStrictlyGE (a + n) := P.isStrictlyGE_shift a (-n) (a + n) (by omega)
    have : (P⟦-n⟧).IsStrictlyLE (b + n) := P.isStrictlyLE_shift b (-n) (b + n) (by omega)
    have : ∀ i, Module.Finite Aᵐᵒᵖ ((P⟦-n⟧).X i) :=
      fun i ↦ Module.Finite.equiv (P.shiftFunctorObjXIso (-n) i _ rfl).symm.toLinearEquiv
    have : ∀ i, Module.Projective Aᵐᵒᵖ ((P⟦-n⟧).X i) :=
      fun i ↦ Module.Projective.of_equiv (P.shiftFunctorObjXIso (-n) i _ rfl).symm.toLinearEquiv
    let eQ : Q.obj (P⟦-n⟧) ≅ T⟦-n⟧ := (Q.commShiftIso (-n)).app P
    have : Subsingleton (T ⟶ Q.obj (P⟦-n⟧)) := ⟨fun u v ↦ by
      rw [← cancel_mono eQ.hom]
      exact (hPre (-n) hneg (u ≫ eQ.hom)).trans (hPre (-n) hneg (v ≫ eQ.hom)).symm⟩
    have : Subsingleton (Module.Dual K (T ⟶ Q.obj (P⟦-n⟧))) :=
      ⟨fun μ₁ μ₂ ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    have : Subsingleton (Q.obj (P⟦-n⟧) ⟶ T) :=
      (hsym.serreDualLinearEquiv (a + n) (b + n) a b (P⟦-n⟧) P).toEquiv.subsingleton
    let eS : (T⟦-n⟧)⟦n⟧ ≅ T := (shiftFunctorCompIsoId _ (-n) n (by omega)).app T
    obtain ⟨g, hg⟩ := (shiftFunctor _ n).map_surjective (eS.hom ≫ f)
    have hg0 : g = 0 := by
      rw [← cancel_epi eQ.hom, Limits.comp_zero]; exact Subsingleton.elim (eQ.hom ≫ g) 0
    rw [← eS.inv_hom_id_assoc f, ← hg, hg0, Functor.map_zero, Limits.comp_zero]

/-- Over a finite-dimensional $K$-algebra $A$, morphism spaces `U ⟶ V` along any fully faithful
$K$-linear additive functor on strictly bounded finitely generated complexes are $K$-finite. -/
theorem finite_subcatHom {D : Type*} [Category* D] [Preadditive D] [CategoryTheory.Linear K D]
    (ιF : D ⥤ HomotopyCategory (ModuleCat.{u} Aᵐᵒᵖ) (.up ℤ))
    [ιF.Full] [ιF.Faithful] [ιF.Additive] [ιF.Linear K] (U V : D)
    (hU : ∃ (P : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) (a b : ℤ), P.IsStrictlyGE a ∧
      P.IsStrictlyLE b ∧ (∀ i, Module.Finite Aᵐᵒᵖ (P.X i)) ∧
      Nonempty (ιF.obj U ≅ (HomotopyCategory.quotient _ (.up ℤ)).obj P))
    (hV : ∃ (X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ), (∀ i, Module.Finite Aᵐᵒᵖ (X.X i)) ∧
      Nonempty (ιF.obj V ≅ (HomotopyCategory.quotient _ (.up ℤ)).obj X)) :
    Module.Finite K (U ⟶ V) := by
  rcases hU with ⟨P, a, b, _, _, _, ⟨eU⟩⟩; rcases hV with ⟨X, _, ⟨eV⟩⟩
  have := finite_homotopyHom (K := K) a b P X
  exact Module.Finite.equiv
    ((ιF.homLinearEquiv K U V).trans (CategoryTheory.Linear.homCongr K eU eV)).symm

section SubcatPair
variable {φ : A →ₗ[K] K} (hsym : φ.IsSymmetricFrobeniusFunctional)
  {D : Type*} [Category* D] [Preadditive D] [CategoryTheory.Linear K D]
  (ιF : D ⥤ HomotopyCategory (ModuleCat.{u} Aᵐᵒᵖ) (.up ℤ))
  [ιF.Full] [ιF.Faithful] [ιF.Additive] [ιF.Linear K] (U V : D)
  (hU : ∃ (P : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) (a b : ℤ), P.IsStrictlyGE a ∧
    P.IsStrictlyLE b ∧ (∀ i, Module.Finite Aᵐᵒᵖ (P.X i)) ∧ (∀ i, Module.Projective Aᵐᵒᵖ (P.X i)) ∧
    Nonempty (ιF.obj U ≅ (HomotopyCategory.quotient _ (.up ℤ)).obj P))
  (hV : ∃ (X : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) (c d : ℤ), X.IsStrictlyGE c ∧
    X.IsStrictlyLE d ∧ (∀ i, Module.Finite Aᵐᵒᵖ (X.X i)) ∧ (∀ i, Module.Projective Aᵐᵒᵖ (X.X i)) ∧
    Nonempty (ιF.obj V ≅ (HomotopyCategory.quotient _ (.up ℤ)).obj X))

/-- Transfer of homotopy-category Serre duality along a fully faithful $K$-linear additive functor
into `HomotopyCategory (ModuleCat Aᵐᵒᵖ) (.up ℤ)` on strictly bounded finite-projective objects. -/
noncomputable def IsSymmetricFrobeniusFunctional.serreDualSubcatLinearEquiv :
    (U ⟶ V) ≃ₗ[K] Module.Dual K (V ⟶ U) :=
  have ⟨_, _, _, _, hPe⟩ := hU.choose_spec.choose_spec.choose_spec
  have ⟨_, _, _, _, hXe⟩ := hV.choose_spec.choose_spec.choose_spec
  ((ιF.homLinearEquiv K U V).trans (CategoryTheory.Linear.homCongr K hPe.some hXe.some)).trans
    ((hsym.serreDualLinearEquiv hU.choose_spec.choose hU.choose_spec.choose_spec.choose
        hV.choose_spec.choose hV.choose_spec.choose_spec.choose hU.choose hV.choose).trans
      ((ιF.homLinearEquiv K V U).trans
        (CategoryTheory.Linear.homCongr K hXe.some hPe.some)).dualMap)

/-- Definitional unfolding of
`LinearMap.IsSymmetricFrobeniusFunctional.serreDualSubcatLinearEquiv`. -/
theorem IsSymmetricFrobeniusFunctional.serreDualSubcatLinearEquiv_def :
    hsym.serreDualSubcatLinearEquiv ιF U V hU hV =
      (have ⟨_, _, _, _, hPe⟩ := hU.choose_spec.choose_spec.choose_spec
      have ⟨_, _, _, _, hXe⟩ := hV.choose_spec.choose_spec.choose_spec
      ((ιF.homLinearEquiv K U V).trans (CategoryTheory.Linear.homCongr K hPe.some hXe.some)).trans
        ((hsym.serreDualLinearEquiv hU.choose_spec.choose hU.choose_spec.choose_spec.choose
            hV.choose_spec.choose hV.choose_spec.choose_spec.choose hU.choose hV.choose).trans
          ((ιF.homLinearEquiv K V U).trans
            (CategoryTheory.Linear.homCongr K hXe.some hPe.some)).dualMap)) := by rfl

include hsym hU hV in
/-- Symmetric Hom-dimension equality `Module.finrank K (U ⟶ V) = Module.finrank K (V ⟶ U)` along
any fully faithful $K$-linear additive functor on strictly bounded finite-projective objects. -/
theorem IsSymmetricFrobeniusFunctional.finrank_subcatHom_symm :
    Module.finrank K (U ⟶ V) = Module.finrank K (V ⟶ U) := by
  rcases hU with ⟨P, a, b, hPa, hPb, hPf, hPp, hPe⟩
  rcases hV with ⟨X, c, d, hXc, hXd, hXf, hXp, hXe⟩
  have : Module.Finite K (V ⟶ U) :=
    finite_subcatHom ιF V U ⟨X, c, d, hXc, hXd, hXf, hXe⟩ ⟨P, hPf, hPe⟩
  exact (hsym.serreDualSubcatLinearEquiv ιF U V ⟨P, a, b, hPa, hPb, hPf, hPp, hPe⟩
    ⟨X, c, d, hXc, hXd, hXf, hXp, hXe⟩).finrank_eq.trans Subspace.dual_finrank_eq

end SubcatPair

/-- Pretilting and presilting coincide on any $K$-linear subcategory with `ℤ`-shifts embedded fully
faithfully into strictly bounded finite-projective complexes over a symmetric Frobenius algebra. -/
theorem IsSymmetricFrobeniusFunctional.isPretilting_iff_isPresilting_of_subcategory
    {φ : A →ₗ[K] K} (hsym : φ.IsSymmetricFrobeniusFunctional)
    {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D] [CategoryTheory.Linear K D]
    (ιF : D ⥤ HomotopyCategory (ModuleCat.{u} Aᵐᵒᵖ) (.up ℤ)) [ιF.Full] [ιF.Faithful]
    [ιF.Additive] [ιF.Linear K]
    (hObj : ∀ Y : D, ∃ (P : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧ (∀ i, Module.Finite Aᵐᵒᵖ (P.X i)) ∧
      (∀ i, Module.Projective Aᵐᵒᵖ (P.X i)) ∧
      Nonempty (ιF.obj Y ≅ (HomotopyCategory.quotient _ (.up ℤ)).obj P)) (T : D) :
    IsPretilting T ↔ IsPresilting T :=
  isPretilting_iff_isPresilting_of_linearEquiv_dual K
    (fun U V ↦ ⟨hsym.serreDualSubcatLinearEquiv ιF U V (hObj U) (hObj V)⟩) T

/-- Tilting and silting coincide on any $K$-linear pretriangulated subcategory embedded fully
faithfully into strictly bounded finite-projective complexes over a symmetric Frobenius algebra. -/
theorem IsSymmetricFrobeniusFunctional.isTilting_iff_isSilting_of_subcategory
    {φ : A →ₗ[K] K} (hsym : φ.IsSymmetricFrobeniusFunctional)
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [CategoryTheory.Linear K D] [Pretriangulated D]
    (ιF : D ⥤ HomotopyCategory (ModuleCat.{u} Aᵐᵒᵖ) (.up ℤ)) [ιF.Full] [ιF.Faithful]
    [ιF.Additive] [ιF.Linear K]
    (hObj : ∀ Y : D, ∃ (P : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧ (∀ i, Module.Finite Aᵐᵒᵖ (P.X i)) ∧
      (∀ i, Module.Projective Aᵐᵒᵖ (P.X i)) ∧
      Nonempty (ιF.obj Y ≅ (HomotopyCategory.quotient _ (.up ℤ)).obj P)) (T : D) :
    IsTilting T ↔ IsSilting T :=
  isTilting_iff_isSilting_of_linearEquiv_dual K
    (fun U V ↦ ⟨hsym.serreDualSubcatLinearEquiv ιF U V (hObj U) (hObj V)⟩) T

end SerreDuality

/-! ### Non-Vacuity Witnesses on `Matrix (Fin 2) (Fin 2) ℚ` -/

section NonVacuityWitnesses

/-- Nontrivial positive witness on `Matrix (Fin 2) (Fin 2) ℚ`: `Matrix.traceLinearMap (Fin 2) ℚ ℚ`
is a symmetric Frobenius functional inducing a nonzero `modHomDualEquiv` on the regular module. -/
theorem exists_nontrivial_matrix_modHomDualEquiv :
    ∃ (K A : Type) (_ : Field K) (_ : Ring A) (_ : Algebra K A) (_ : FiniteDimensional K A)
      (_ : Nontrivial A) (φ : A →ₗ[K] K) (hsym : φ.IsSymmetricFrobeniusFunctional)
      (P : ModuleCat.{0} Aᵐᵒᵖ) (_ : Module.Finite Aᵐᵒᵖ P) (_ : Module.Projective Aᵐᵒᵖ P)
      (_ : Module.Finite K P),
      hsym.modHomDualEquiv P P (𝟙 P) (𝟙 P) ≠ 0 ∧ Module.finrank K (P ⟶ P) = 4 := by
  let φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ := Matrix.traceLinearMap (Fin 2) ℚ ℚ
  have hsym : φ.IsSymmetricFrobeniusFunctional :=
    Matrix.isSymmetricFrobeniusFunctional_traceLinearMap (Fin 2)
  let P := ModuleCat.of (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ
  refine ⟨ℚ, Matrix (Fin 2) (Fin 2) ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, φ, hsym, P, inferInstance, inferInstance,
    finite_module_of_finite_op (K := ℚ) P, ?_, ?_⟩
  · have hcoord : ∀ p : P, ∑ j : Fin 1,
        (fun _ : Fin 1 ↦ (LinearMap.id : P →ₗ[(Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ]
          (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ)) j p • (fun _ : Fin 1 ↦ (1 : P)) j = p := fun p ↦ by simp
    rw [hsym.modHomDualEquiv_apply, Category.comp_id,
      frobeniusModuleTrace_eq_of_dual_coord hsym P hcoord]; simp [φ, P]
  · let eEnd : @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _
        (P ⟶ P) (Matrix (Fin 2) (Fin 2) ℚ) _ _
        ((ModuleCat.linearOverField (k := ℚ)).homModule P P) _ :=
      @LinearEquiv.mk ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _
        (P ⟶ P) (Matrix (Fin 2) (Fin 2) ℚ) _ _
        ((ModuleCat.linearOverField (k := ℚ)).homModule P P) _
        (@LinearMap.mk ℚ ℚ _ _ (RingHom.id ℚ) (P ⟶ P) (Matrix (Fin 2) (Fin 2) ℚ) _ _
          ((ModuleCat.linearOverField (k := ℚ)).homModule P P) _
          ⟨fun f ↦ (f.hom 1).unop, fun _ _ ↦ rfl⟩ fun r f ↦ by
            change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ r * f.hom 1).unop =
              r • (f.hom 1).unop
            rw [MulOpposite.unop_mul, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
              ← Algebra.commutes, ← Algebra.smul_def])
        (fun M ↦ ModuleCat.ofHom (LinearMap.smulRight LinearMap.id (MulOpposite.op M)))
        (fun f ↦ by ext; simp) (fun M ↦ by simp)
    exact (@LinearEquiv.finrank_eq ℚ (P ⟶ P) (Matrix (Fin 2) (Fin 2) ℚ) _ _
      ((ModuleCat.linearOverField (k := ℚ)).homModule P P) _ _ eEnd).trans
      (by rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self])

/-- Nontrivial negative witness on `Matrix (Fin 2) (Fin 2) ℚ`: the `(0, 0)`-entry functional is
non-symmetric and fails `IsSymmetricFrobeniusFunctional`. -/
theorem exists_nontrivial_not_isSymmetricFrobeniusFunctional :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A) (_ : FiniteDimensional ℚ A) (_ : Nontrivial A)
      (φ : A →ₗ[ℚ] ℚ), φ ≠ 0 ∧ ¬ φ.IsSymmetricFrobeniusFunctional := by
  let φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨Matrix (Fin 2) (Fin 2) ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    φ, fun h0 ↦ one_ne_zero (by change φ 1 = 0; rw [h0]; rfl), fun hsym ↦ ?_⟩
  let e01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let e10 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  exact one_ne_zero ((by simp [e01, e10] : (e01 * e10) 0 0 = 1).symm.trans
    ((hsym.apply_mul_comm e01 e10).trans (by simp [e01, e10] : (e10 * e01) 0 0 = 0)))

end NonVacuityWitnesses
end LinearMap
