module

public import Mathlib.LinearAlgebra.Contraction

/-!
# Riesz–Schwartz Vector-Valued Duality and Pettis–Schwartz Integration

Following Laurent Schwartz's theory of vector-valued distributions and Rory Lucyshyn-Wright's
theory of Riesz–Schwartz extensive quantities, this module
(`PaperLib.Algebra.VectorLattice.SchwartzDuality`) provides the purely linear-algebraic
vector-valued extensive-quantity and Schwartz `ε`-duality layer (requiring no order or lattice
structure on the scalar ring or target module) supporting
`PaperLib.Algebra.VectorLattice.ExtensiveQuantity` and
`PaperLib.Algebra.VectorLattice.ExtensiveConvolution`. Specifically, it develops vector-valued
extensive quantities compatible with a scalar extensive submodule `M ⊆ Module.Dual R A`, relates
them to Schwartz's `ε`-transpose `Module.Dual R V →ₗ[R] M` and tensor products `M ⊗[R] V`, and
establishes tensor-product vector integration with Hille operator commutation together with
Pettis–Schwartz weak and reflexive integration.

## Main definitions

- `PaperLib.LinearMap.IsRieszSchwartzAdmissible`, `PaperLib.Submodule.rieszSchwartz`,
  `PaperLib.Submodule.schwartzTranspose`, `PaperLib.Submodule.schwartzTransposeEquiv`:
  Riesz–Schwartz admissible vector-valued extensive quantities and Schwartz `ε`-transpose.
- `PaperLib.Submodule.tensorToRieszSchwartz`, `PaperLib.Submodule.tensorToDualHomEquiv`,
  `PaperLib.Submodule.tensorToRieszSchwartzEquiv`: tensor-product comparison and isomorphism.
- `PaperLib.LinearMap.prodRankOne`: nontrivial rank-one map `(x, y) ↦ (x, 2 * x)` on `R × R`.
- `PaperLib.LinearMap.vectorIntegral`: canonical tensor-product vector integration.
- `PaperLib.Submodule.IsScalarlyIn`, `PaperLib.Submodule.pettisWeakIntegral`,
  `PaperLib.Submodule.pettisIntegral`, `PaperLib.Submodule.tensorToFun`:
  Pettis–Schwartz weak and reflexive integration.

## Main results

- `PaperLib.LinearMap.isRieszSchwartzAdmissible_prodRankOne`,
  `PaperLib.LinearMap.not_isRieszSchwartzAdmissible_id_prod`: positive and negative witnesses on
  `R × R` over an arbitrary nontrivial commutative semiring `R`.
- `PaperLib.Submodule.schwartzTranspose_injective`,
  `PaperLib.Submodule.tensorToRieszSchwartzEquiv_symm_apply`:
  injectivity and finitely generated projective representation.
- `PaperLib.Submodule.id_notMem_range_tensorToRieszSchwartz_nat_finsupp_rat`,
  `PaperLib.Submodule.not_surjective_tensorToRieszSchwartz_nat_finsupp_rat`:
  infinite-rank sharpness on `ℕ →₀ ℚ`.
- `PaperLib.LinearMap.vectorIntegral_unique`, `PaperLib.LinearMap.map_vectorIntegral`,
  `PaperLib.LinearMap.dual_apply_vectorIntegral`, `PaperLib.LinearMap.vectorIntegral_comp`:
  uniqueness, Hille operator commutation, and change of variables.
- `PaperLib.Submodule.existsUnique_pettisIntegral`,
  `PaperLib.Submodule.isScalarlyIn_tensorToFun`,
  `PaperLib.Submodule.pettisWeakIntegral_tensorToFun`,
  `PaperLib.Submodule.pettisIntegral_tensorToFun`:
  reflexive Pettis integration and compatibility with tensor vector integration.

## References

- Laurent Schwartz, *Théorie des distributions à valeurs vectorielles. I*,
  Annales de l'Institut Fourier 7 (1957), 1–141, DOI: 10.5802/aif.68.
- Laurent Schwartz, *Théorie des distributions à valeurs vectorielles. II*,
  Annales de l'Institut Fourier 8 (1958), 1–209, DOI: 10.5802/aif.77.
- F. William Lawvere, *Categories of Space and of Quantity*, in *The Space of Mathematics*,
  De Gruyter, 1992, pp. 14–30, DOI: 10.1515/9783110870299.14.
- John B. Conway, *A Course in Functional Analysis*, 2nd ed., Graduate Texts in Mathematics,
  vol. 96, Springer-Verlag, New York, 1990, ISBN: 0-387-97245-5.
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### Riesz–Schwartz Admissibility and the Algebraic Riesz–Schwartz Theorem -/

namespace LinearMap

section Admissible
variable {R A V W : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- An `R`-linear map `Φ : A →ₗ[R] V` is *`M`-Riesz–Schwartz admissible* for `M ⊆ Module.Dual R A`
if `ξ ∘ₗ Φ ∈ M` for every scalar functional `ξ : Module.Dual R V`. -/
@[expose] def IsRieszSchwartzAdmissible (M : Submodule R (Module.Dual R A)) (Φ : A →ₗ[R] V) :
    Prop :=
  ∀ ξ : Module.Dual R V, ξ.comp Φ ∈ M

/-- Characterization unfolding `PaperLib.LinearMap.IsRieszSchwartzAdmissible`. -/
@[grind =]
lemma isRieszSchwartzAdmissible_iff {M : Submodule R (Module.Dual R A)} {Φ : A →ₗ[R] V} :
    IsRieszSchwartzAdmissible M Φ ↔ ∀ ξ : Module.Dual R V, ξ.comp Φ ∈ M := Iff.rfl

/-- Postcomposition with `L : V →ₗ[R] W` preserves `M`-Riesz–Schwartz admissibility. -/
theorem IsRieszSchwartzAdmissible.comp_left {M : Submodule R (Module.Dual R A)} {Φ : A →ₗ[R] V}
    (hΦ : IsRieszSchwartzAdmissible M Φ) (L : V →ₗ[R] W) :
    IsRieszSchwartzAdmissible M (L.comp Φ) := fun ξ ↦ by
  rw [← LinearMap.comp_assoc]; exact hΦ (ξ.comp L)

/-- Monotonicity of `PaperLib.LinearMap.IsRieszSchwartzAdmissible` inside `Module.Dual R A`. -/
theorem IsRieszSchwartzAdmissible.mono {M₁ M₂ : Submodule R (Module.Dual R A)}
    (hM : M₁ ≤ M₂) {Φ : A →ₗ[R] V} (hΦ : IsRieszSchwartzAdmissible M₁ Φ) :
    IsRieszSchwartzAdmissible M₂ Φ := fun ξ ↦ hM (hΦ ξ)
end Admissible

/-- The rank-one map `(x, y) ↦ (x, 2 * x)` on `R × R`. -/
@[expose] def prodRankOne (R : Type*) [CommSemiring R] : (R × R) →ₗ[R] (R × R) :=
  (LinearMap.fst R R R).prod ((2 : R) • LinearMap.fst R R R)

/-- Definitional unfolding of `PaperLib.LinearMap.prodRankOne`. -/
lemma prodRankOne_def (R : Type*) [CommSemiring R] :
    prodRankOne R = (LinearMap.fst R R R).prod ((2 : R) • LinearMap.fst R R R) := rfl

/-- Evaluating `PaperLib.LinearMap.prodRankOne` at `p` returns `(p.1, 2 * p.1)`. -/
@[simp, grind =] lemma prodRankOne_apply {R : Type*} [CommSemiring R] (p : R × R) :
    prodRankOne R p = (p.1, 2 * p.1) := rfl

/-- Over `R` on `R × R` with `M = R ∙ π₁`, `prodRankOne R` is `M`-Riesz–Schwartz admissible. -/
theorem isRieszSchwartzAdmissible_prodRankOne (R : Type*) [CommSemiring R] :
    IsRieszSchwartzAdmissible (Submodule.span R {LinearMap.fst R R R}) (prodRankOne R) := by
  intro ξ; rw [Submodule.mem_span_singleton]
  refine ⟨ξ (1, 2), LinearMap.ext fun p ↦ ?_⟩
  have hp : prodRankOne R p = p.1 • ((1 : R), (2 : R)) := by
    ext <;> simp [prodRankOne_apply, mul_comm]
  rw [LinearMap.comp_apply, hp, map_smul, smul_eq_mul]; simp [mul_comm]

/-- Over a nontrivial commutative semiring `R` on `R × R` with `M = R ∙ π₁`, `LinearMap.id` is
not `M`-Riesz–Schwartz admissible. -/
theorem not_isRieszSchwartzAdmissible_id_prod (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ IsRieszSchwartzAdmissible (Submodule.span R {LinearMap.fst R R R})
      (LinearMap.id : (R × R) →ₗ[R] (R × R)) := by
  intro h; have hsnd := h (LinearMap.snd R R R)
  rw [LinearMap.comp_id, Submodule.mem_span_singleton] at hsnd; obtain ⟨c, hc⟩ := hsnd
  have h01 := DFunLike.congr_fun hc (0, 1); simp at h01

/-- Nonzero positive witness on `R × R` for `PaperLib.LinearMap.IsRieszSchwartzAdmissible`. -/
theorem exists_nontrivial_isRieszSchwartzAdmissible (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ Φ : (R × R) →ₗ[R] (R × R), Φ ≠ 0 ∧
      IsRieszSchwartzAdmissible (Submodule.span R {LinearMap.fst R R R}) Φ := by
  refine ⟨prodRankOne R, fun h0 ↦ ?_, isRieszSchwartzAdmissible_prodRankOne R⟩
  have h10 := congrArg Prod.fst (DFunLike.congr_fun h0 (1, 0)); simp at h10

/-- Negative witness on `R × R` for `PaperLib.LinearMap.IsRieszSchwartzAdmissible`. -/
theorem exists_nontrivial_not_isRieszSchwartzAdmissible
    (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ Φ : (R × R) →ₗ[R] (R × R),
      ¬ IsRieszSchwartzAdmissible (Submodule.span R {LinearMap.fst R R R}) Φ :=
  ⟨LinearMap.id, not_isRieszSchwartzAdmissible_id_prod R⟩

end LinearMap

namespace Submodule

section RieszSchwartzDefs
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- The `R`-submodule of `M`-Riesz–Schwartz admissible `V`-valued extensive quantities on `A`. -/
@[expose] def rieszSchwartz (M : Submodule R (Module.Dual R A)) (V : Type*)
    [AddCommMonoid V] [Module R V] : Submodule R (A →ₗ[R] V) where
  carrier := {Φ | LinearMap.IsRieszSchwartzAdmissible M Φ}
  zero_mem' _ := by simp
  add_mem' {_ _} h₁ h₂ ξ := by simpa only [LinearMap.comp_add] using M.add_mem (h₁ ξ) (h₂ ξ)
  smul_mem' r {_} h ξ := by simpa only [LinearMap.comp_smul] using M.smul_mem r (h ξ)

/-- The Schwartz `ε`-transpose `rieszSchwartz M V →ₗ[R] (Module.Dual R V →ₗ[R] M)` sending `Φ`
to `ξ ↦ ξ ∘ₗ Φ`. -/
@[expose] def schwartzTranspose (M : Submodule R (Module.Dual R A)) (V : Type*)
    [AddCommMonoid V] [Module R V] : rieszSchwartz M V →ₗ[R] (Module.Dual R V →ₗ[R] M) where
  toFun Φ := { toFun := fun ξ ↦ ⟨ξ.comp Φ.1, Φ.2 ξ⟩
               map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl
               map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp

/-- Canonical `R`-linear tensor representation `M ⊗[R] V →ₗ[R] rieszSchwartz M V` sending
`μ ⊗ₜ v` to `a ↦ μ a • v`. -/
@[expose] def tensorToRieszSchwartz (M : Submodule R (Module.Dual R A)) (V : Type*)
    [AddCommMonoid V] [Module R V] : M ⊗[R] V →ₗ[R] rieszSchwartz M V :=
  TensorProduct.lift
    { toFun := fun μ ↦
        { toFun := fun v ↦ ⟨(μ : Module.Dual R A).smulRight v, fun ξ ↦ by
            have hEq : ξ.comp ((μ : Module.Dual R A).smulRight v) =
                ξ v • (μ : Module.Dual R A) := by ext a; simp [mul_comm]
            rw [hEq]; exact M.smul_mem (ξ v) μ.2⟩
          map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ smul_add _ _ _
          map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ smul_comm _ _ _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦
        add_smul _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦
        mul_smul _ _ _ }
end RieszSchwartzDefs

section RieszSchwartzSemiringAPI
variable {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid V] [Module R V]

/-- Membership in `rieszSchwartz M V` is equivalent to
`PaperLib.LinearMap.IsRieszSchwartzAdmissible M`. -/
@[simp, grind =] lemma mem_rieszSchwartz_iff {M : Submodule R (Module.Dual R A)} {Φ : A →ₗ[R] V} :
    Φ ∈ rieszSchwartz M V ↔ LinearMap.IsRieszSchwartzAdmissible M Φ := Iff.rfl

/-- On `⊤ : Submodule R (Module.Dual R V)`, `LinearMap.id` belongs to `rieszSchwartz`. -/
theorem id_mem_rieszSchwartz_top :
    (LinearMap.id : V →ₗ[R] V) ∈ rieszSchwartz (⊤ : Submodule R (Module.Dual R V)) V :=
  fun _ ↦ Submodule.mem_top

/-- Definitional unfolding of `PaperLib.Submodule.schwartzTranspose`. -/
lemma schwartzTranspose_def (M : Submodule R (Module.Dual R A)) (Φ : rieszSchwartz M V)
    (ξ : Module.Dual R V) : schwartzTranspose M V Φ ξ = ⟨ξ.comp Φ.1, Φ.2 ξ⟩ := rfl

/-- Underlying dual functional of `schwartzTranspose M V Φ ξ` is `ξ.comp Φ.1`. -/
@[simp, grind =] lemma coe_schwartzTranspose_apply (M : Submodule R (Module.Dual R A))
    (Φ : rieszSchwartz M V) (ξ : Module.Dual R V) :
    ((schwartzTranspose M V Φ ξ : M) : Module.Dual R A) = ξ.comp Φ.1 := rfl

/-- Evaluating `schwartzTranspose M V Φ ξ` at `a` gives `ξ (Φ.1 a)`. -/
@[simp, grind =] lemma schwartzTranspose_apply_apply (M : Submodule R (Module.Dual R A))
    (Φ : rieszSchwartz M V) (ξ : Module.Dual R V) (a : A) :
    ((schwartzTranspose M V Φ ξ : M) : Module.Dual R A) a = ξ (Φ.1 a) := rfl

/-- If `Module.Dual.eval R V` is injective, then `schwartzTranspose M V` is injective. -/
theorem schwartzTranspose_injective (M : Submodule R (Module.Dual R A))
    (hev : Function.Injective (Module.Dual.eval R V)) :
    Function.Injective (schwartzTranspose M V) := by
  intro Φ₁ Φ₂ h; apply Subtype.ext; ext a; apply hev; ext ξ
  simpa using DFunLike.congr_fun (congrArg Subtype.val (DFunLike.congr_fun h ξ)) a

/-- Underlying map of `tensorToRieszSchwartz M V (μ ⊗ₜ v)` is `(μ : Dual R A).smulRight v`. -/
@[simp, grind =] lemma coe_tensorToRieszSchwartz_tmul (M : Submodule R (Module.Dual R A))
    (μ : M) (v : V) :
    (tensorToRieszSchwartz M V (μ ⊗ₜ[R] v) : A →ₗ[R] V) = (μ : Module.Dual R A).smulRight v := rfl

/-- Evaluating `tensorToRieszSchwartz M V (μ ⊗ₜ v)` at `a` gives `(μ : Dual R A) a • v`. -/
@[simp, grind =] lemma tensorToRieszSchwartz_tmul_apply (M : Submodule R (Module.Dual R A))
    (μ : M) (v : V) (a : A) :
    (tensorToRieszSchwartz M V (μ ⊗ₜ[R] v) : A →ₗ[R] V) a = (μ : Module.Dual R A) a • v := rfl
end RieszSchwartzSemiringAPI

section RieszSchwartzReflexive
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- **Reflexive Schwartz `ε`-duality**: when `V` is reflexive, `schwartzTranspose M V` upgrades
to `rieszSchwartz M V ≃ₗ[R] (Module.Dual R V →ₗ[R] M)`. -/
@[expose] noncomputable def schwartzTransposeEquiv (M : Submodule R (Module.Dual R A)) (V : Type*)
    [AddCommMonoid V] [Module R V] [Module.IsReflexive R V] :
    rieszSchwartz M V ≃ₗ[R] (Module.Dual R V →ₗ[R] M) where
  __ := schwartzTranspose M V
  invFun Λ :=
    let ψ : A →ₗ[R] Module.Dual R (Module.Dual R V) :=
      { toFun := fun a ↦ { toFun := fun ξ ↦ (Λ ξ : Module.Dual R A) a
                           map_add' := fun _ _ ↦ by simp
                           map_smul' := fun _ _ ↦ by simp }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
    let φ : A →ₗ[R] V := (Module.evalEquiv R V).symm.toLinearMap.comp ψ
    ⟨φ, fun ξ ↦ by
      have hEq : ξ.comp φ = (Λ ξ : Module.Dual R A) := LinearMap.ext fun a ↦ by simp [φ, ψ]
      rw [hEq]; exact (Λ ξ).2⟩
  left_inv Φ := Subtype.ext <| LinearMap.ext fun a ↦
    (Module.evalEquiv R V).injective <| LinearMap.ext fun ξ ↦ by simp
  right_inv Λ := LinearMap.ext fun ξ ↦ Subtype.ext <| LinearMap.ext fun a ↦ by simp

variable {V : Type*} [AddCommMonoid V] [Module R V] [Module.IsReflexive R V]

/-- The underlying linear map of `schwartzTransposeEquiv M V` is `schwartzTranspose M V`. -/
@[simp] lemma toLinearMap_schwartzTransposeEquiv (M : Submodule R (Module.Dual R A)) :
    (schwartzTransposeEquiv M V).toLinearMap = schwartzTranspose M V := rfl

/-- Forward evaluation of `PaperLib.Submodule.schwartzTransposeEquiv` agrees with
`PaperLib.Submodule.schwartzTranspose`. -/
@[simp] lemma schwartzTransposeEquiv_apply (M : Submodule R (Module.Dual R A))
    (Φ : rieszSchwartz M V) : schwartzTransposeEquiv M V Φ = schwartzTranspose M V Φ := rfl

/-- Explicit inverse formula for `PaperLib.Submodule.schwartzTransposeEquiv` via
`(Module.evalEquiv R V).symm`. -/
theorem schwartzTransposeEquiv_symm_apply (M : Submodule R (Module.Dual R A))
    (Λ : Module.Dual R V →ₗ[R] M) (a : A) :
    ((schwartzTransposeEquiv M V).symm Λ : rieszSchwartz M V).1 a =
      (Module.evalEquiv R V).symm
        { toFun := fun ξ ↦ (Λ ξ : Module.Dual R A) a
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp } := rfl

/-- Pairing `ξ` with `((schwartzTransposeEquiv M V).symm Λ).1 a` recovers `(Λ ξ) a`. -/
@[simp] lemma apply_coe_schwartzTransposeEquiv_symm_apply (M : Submodule R (Module.Dual R A))
    (Λ : Module.Dual R V →ₗ[R] M) (a : A) (ξ : Module.Dual R V) :
    ξ (((schwartzTransposeEquiv M V).symm Λ : rieszSchwartz M V).1 a) =
      (Λ ξ : Module.Dual R A) a := by
  rw [schwartzTransposeEquiv_symm_apply M Λ a, Module.apply_evalEquiv_symm_apply]; rfl
end RieszSchwartzReflexive

section RieszSchwartzProjective
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- For finitely generated projective `V` over a commutative ring `R`, `M ⊗[R] V` is canonically
isomorphic to `Module.Dual R V →ₗ[R] M`. -/
@[expose] noncomputable def tensorToDualHomEquiv (M : Submodule R (Module.Dual R A)) (V : Type*)
    [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Projective R V] :
    M ⊗[R] V ≃ₗ[R] (Module.Dual R V →ₗ[R] M) :=
  ((TensorProduct.comm R M V).trans
    (TensorProduct.congr (Module.evalEquiv R V) (LinearEquiv.refl R M))).trans
    (dualTensorHomEquiv R (Module.Dual R V) M)

/-- Evaluating `tensorToDualHomEquiv M V (μ ⊗ₜ v)` at `ξ` returns `ξ v • μ`. -/
@[simp] lemma tensorToDualHomEquiv_tmul_apply {V : Type*} [AddCommGroup V] [Module R V]
    [Module.Finite R V] [Module.Projective R V] (M : Submodule R (Module.Dual R A))
    (μ : M) (v : V) (ξ : Module.Dual R V) :
    tensorToDualHomEquiv M V (μ ⊗ₜ[R] v) ξ = ξ v • μ := rfl

/-- Composing `tensorToRieszSchwartz M V` with `schwartzTransposeEquiv M V` yields
`tensorToDualHomEquiv M V`. -/
theorem schwartzTransposeEquiv_comp_tensorToRieszSchwartz {V : Type*} [AddCommGroup V] [Module R V]
    [Module.Finite R V] [Module.Projective R V] (M : Submodule R (Module.Dual R A)) :
    (schwartzTransposeEquiv M V).toLinearMap.comp (tensorToRieszSchwartz M V) =
      (tensorToDualHomEquiv M V).toLinearMap := by ext μ v ξ a; simp [mul_comm]

/-- **Tensor-product Riesz–Schwartz representation**: over a commutative ring `R`, when `V` is
finitely generated and projective, `tensorToRieszSchwartz M V` upgrades to an explicit `R`-linear
isomorphism `M ⊗[R] V ≃ₗ[R] rieszSchwartz M V` with inverse
`Φ ↦ (tensorToDualHomEquiv M V).symm (schwartzTranspose M V Φ)`. -/
@[expose] noncomputable def tensorToRieszSchwartzEquiv (M : Submodule R (Module.Dual R A))
    (V : Type*) [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Projective R V] :
    M ⊗[R] V ≃ₗ[R] rieszSchwartz M V :=
  LinearEquiv.ofLinearMap (tensorToRieszSchwartz M V)
    ((tensorToDualHomEquiv M V).symm.toLinearMap.comp (schwartzTranspose M V))
    (LinearMap.ext fun Φ ↦ (schwartzTransposeEquiv M V).injective <| by
      have h := DFunLike.congr_fun
        (schwartzTransposeEquiv_comp_tensorToRieszSchwartz (V := V) M)
        ((tensorToDualHomEquiv M V).symm (schwartzTranspose M V Φ))
      simpa using h)
    (LinearMap.ext fun z ↦ by
      have h := DFunLike.congr_fun
        (schwartzTransposeEquiv_comp_tensorToRieszSchwartz (V := V) M) z
      simpa using congrArg (tensorToDualHomEquiv M V).symm h)

variable {V : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Projective R V]

/-- The underlying linear map of `tensorToRieszSchwartzEquiv M V` is
`tensorToRieszSchwartz M V`. -/
@[simp] lemma toLinearMap_tensorToRieszSchwartzEquiv (M : Submodule R (Module.Dual R A)) :
    (tensorToRieszSchwartzEquiv M V).toLinearMap = tensorToRieszSchwartz M V := rfl

/-- Evaluation of `tensorToRieszSchwartzEquiv M V` agrees with `tensorToRieszSchwartz M V`. -/
@[simp] lemma tensorToRieszSchwartzEquiv_apply (M : Submodule R (Module.Dual R A))
    (z : M ⊗[R] V) : tensorToRieszSchwartzEquiv M V z = tensorToRieszSchwartz M V z := rfl

/-- Explicit inverse formula for `PaperLib.Submodule.tensorToRieszSchwartzEquiv` via
`tensorToDualHomEquiv` and `schwartzTranspose`. -/
@[simp] theorem tensorToRieszSchwartzEquiv_symm_apply (M : Submodule R (Module.Dual R A))
    (Φ : rieszSchwartz M V) :
    (tensorToRieszSchwartzEquiv M V).symm Φ =
      (tensorToDualHomEquiv M V).symm (schwartzTranspose M V Φ) := rfl
end RieszSchwartzProjective

section InfiniteRankSharpness
private lemma exists_finset_vanish_tensorToRieszSchwartz_finsupp
    (z : (⊤ : Submodule ℚ (Module.Dual ℚ (ℕ →₀ ℚ))) ⊗[ℚ] (ℕ →₀ ℚ)) :
    ∃ S : Finset ℕ, ∀ a : ℕ →₀ ℚ, ∀ n ∉ S,
      ((tensorToRieszSchwartz (⊤ : Submodule ℚ (Module.Dual ℚ (ℕ →₀ ℚ)))
        (ℕ →₀ ℚ) z : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ)) a) n = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul μ v =>
    refine ⟨v.support, fun a n hn ↦ ?_⟩
    rw [tensorToRieszSchwartz_tmul_apply, Finsupp.smul_apply,
      Finsupp.notMem_support_iff.mp hn, smul_zero]
  | add z₁ z₂ ih₁ ih₂ =>
    classical obtain ⟨S₁, h₁⟩ := ih₁; obtain ⟨S₂, h₂⟩ := ih₂
    refine ⟨S₁ ∪ S₂, fun a n hn ↦ ?_⟩
    rw [Finset.mem_union, not_or] at hn; simp [map_add, h₁ a n hn.1, h₂ a n hn.2]

/-- **Infinite-rank sharpness**: for `R = ℚ`, `A = V = (ℕ →₀ ℚ)`, and `M = ⊤`, `LinearMap.id`
lies in `rieszSchwartz M (ℕ →₀ ℚ)` yet does not belong to the range of
`tensorToRieszSchwartz M (ℕ →₀ ℚ)`. -/
theorem id_notMem_range_tensorToRieszSchwartz_nat_finsupp_rat :
    (⟨LinearMap.id, id_mem_rieszSchwartz_top⟩ :
      rieszSchwartz (⊤ : Submodule ℚ (Module.Dual ℚ (ℕ →₀ ℚ))) (ℕ →₀ ℚ)) ∉
      LinearMap.range
        (tensorToRieszSchwartz (⊤ : Submodule ℚ (Module.Dual ℚ (ℕ →₀ ℚ))) (ℕ →₀ ℚ)) := by
  rintro ⟨z, hz⟩; obtain ⟨S, hS⟩ := exists_finset_vanish_tensorToRieszSchwartz_finsupp z
  obtain ⟨n₀, hn₀⟩ := Infinite.exists_notMem_finset S
  have h0 := hS (Finsupp.single n₀ 1) n₀ hn₀; rw [hz] at h0; simp at h0

/-- For `R = ℚ`, `A = V = (ℕ →₀ ℚ)`, and `M = ⊤`, `tensorToRieszSchwartz M (ℕ →₀ ℚ)` is not
surjective. -/
theorem not_surjective_tensorToRieszSchwartz_nat_finsupp_rat :
    ¬ Function.Surjective
      (tensorToRieszSchwartz (⊤ : Submodule ℚ (Module.Dual ℚ (ℕ →₀ ℚ))) (ℕ →₀ ℚ)) := fun h ↦
  id_notMem_range_tensorToRieszSchwartz_nat_finsupp_rat (h ⟨LinearMap.id, id_mem_rieszSchwartz_top⟩)
end InfiniteRankSharpness

end Submodule

/-! ### Vector-Valued Integration, Hille Operator Commutation, and Pettis–Schwartz Integrals -/

namespace LinearMap

section VectorIntegration
/-- Canonical `R`-linear tensor-product vector integration
`Module.Dual R A →ₗ[R] (A ⊗[R] V →ₗ[R] V)` sending `μ` to `a ⊗ₜ v ↦ μ a • v`. -/
@[expose] def vectorIntegral (R A V : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid V] [Module R V] : Module.Dual R A →ₗ[R] (A ⊗[R] V →ₗ[R] V) where
  toFun μ := (TensorProduct.lid R V).toLinearMap.comp (μ.rTensor V)
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ add_smul _ _ _
  map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ mul_smul _ _ _

variable {R A B V W : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Definitional unfolding of `PaperLib.LinearMap.vectorIntegral`. -/
lemma vectorIntegral_def (μ : Module.Dual R A) :
    vectorIntegral R A V μ = (TensorProduct.lid R V).toLinearMap.comp (μ.rTensor V) := rfl

/-- Evaluating `PaperLib.LinearMap.vectorIntegral` on a pure tensor `a ⊗ₜ v` yields `μ a • v`. -/
@[simp, grind =] lemma vectorIntegral_tmul (μ : Module.Dual R A) (a : A) (v : V) :
    vectorIntegral R A V μ (a ⊗ₜ[R] v) = μ a • v := rfl

/-- Uniqueness of `PaperLib.LinearMap.vectorIntegral`: any `R`-linear map agreeing with `μ a • v`
on pure tensors `a ⊗ₜ v` equals `PaperLib.LinearMap.vectorIntegral R A V`. -/
theorem vectorIntegral_unique {I : Module.Dual R A →ₗ[R] (A ⊗[R] V →ₗ[R] V)}
    (hI : ∀ (μ : Module.Dual R A) (a : A) (v : V), I μ (a ⊗ₜ[R] v) = μ a • v) :
    I = vectorIntegral R A V := LinearMap.ext fun μ ↦ TensorProduct.ext' fun a v ↦ hI μ a v

/-- **Hille operator commutation**: any `R`-linear map `L : V →ₗ[R] W` commutes with
`PaperLib.LinearMap.vectorIntegral`. -/
theorem map_vectorIntegral (L : V →ₗ[R] W) (μ : Module.Dual R A) (z : A ⊗[R] V) :
    L (vectorIntegral R A V μ z) =
      vectorIntegral R A W μ (TensorProduct.map LinearMap.id L z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a v => simp
  | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]

/-- Scalar functional commutation for `PaperLib.LinearMap.vectorIntegral` via
`TensorProduct.rid R A`. -/
theorem dual_apply_vectorIntegral (ξ : Module.Dual R V) (μ : Module.Dual R A) (z : A ⊗[R] V) :
    ξ (vectorIntegral R A V μ z) =
      μ (TensorProduct.rid R A (TensorProduct.map LinearMap.id ξ z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a v => simp [mul_comm]
  | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]

/-- Domain change-of-variables for `PaperLib.LinearMap.vectorIntegral` along `α : B →ₗ[R] A`. -/
theorem vectorIntegral_comp (μ : Module.Dual R A) (α : B →ₗ[R] A) (u : B ⊗[R] V) :
    vectorIntegral R B V (μ.comp α) u =
      vectorIntegral R A V μ (TensorProduct.map α LinearMap.id u) := by
  induction u using TensorProduct.inductionOn with
  | tmul b v => rfl
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
end VectorIntegration

end LinearMap

namespace Submodule

section PettisWeakIntegral
variable {R X V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- A vector-valued function `f : X → V` is *scalarly in `A`* for `A : Submodule R (X → R)` if
`(fun x ↦ ξ (f x)) ∈ A` for every `ξ : Module.Dual R V`. -/
@[expose] def IsScalarlyIn (A : Submodule R (X → R)) (f : X → V) : Prop :=
  ∀ ξ : Module.Dual R V, (fun x ↦ ξ (f x)) ∈ A

/-- Characterization unfolding `PaperLib.Submodule.IsScalarlyIn`. -/
@[grind =] lemma isScalarlyIn_iff {A : Submodule R (X → R)} {f : X → V} :
    IsScalarlyIn A f ↔ ∀ ξ : Module.Dual R V, (fun x ↦ ξ (f x)) ∈ A := Iff.rfl

/-- The zero function `0 : X → V` is scalarly in every `A : Submodule R (X → R)`. -/
theorem isScalarlyIn_zero (A : Submodule R (X → R)) : IsScalarlyIn A (0 : X → V) :=
  fun ξ ↦ (funext fun _ ↦ map_zero ξ : (fun x : X ↦ ξ ((0 : X → V) x)) = 0) ▸ A.zero_mem

/-- Every function `f : X → V` is scalarly in `(⊤ : Submodule R (X → R))`. -/
theorem isScalarlyIn_top (f : X → V) : IsScalarlyIn (⊤ : Submodule R (X → R)) f :=
  fun _ ↦ Submodule.mem_top

/-- Scalar membership in `A` is closed under pointwise addition. -/
theorem IsScalarlyIn.add {A : Submodule R (X → R)} {f g : X → V}
    (hf : IsScalarlyIn A f) (hg : IsScalarlyIn A g) : IsScalarlyIn A (f + g) := fun ξ ↦
  (funext fun x ↦ map_add ξ (f x) (g x) :
    (fun x ↦ ξ ((f + g) x)) = (fun x ↦ ξ (f x)) + fun x ↦ ξ (g x)) ▸ A.add_mem (hf ξ) (hg ξ)

/-- Scalar membership in `A` is closed under scalar multiplication. -/
theorem IsScalarlyIn.smul {A : Submodule R (X → R)} (r : R) {f : X → V}
    (hf : IsScalarlyIn A f) : IsScalarlyIn A (r • f) := fun ξ ↦
  (funext fun x ↦ map_smul ξ r (f x) :
    (fun x ↦ ξ ((r • f) x)) = r • fun x ↦ ξ (f x)) ▸ A.smul_mem r (hf ξ)

/-- Postcomposing a scalarly-`A` function `f : X → V` with `L : V →ₗ[R] W` preserves scalar
membership in `A`. -/
theorem IsScalarlyIn.comp_linearMap {A : Submodule R (X → R)} {f : X → V}
    (hf : IsScalarlyIn A f) (L : V →ₗ[R] W) :
    IsScalarlyIn A (fun x ↦ L (f x)) := fun ξ ↦ hf (ξ.comp L)

/-- The **Pettis–Schwartz weak integral** of a scalarly-`A` function `f : X → V` against
`μ : Module.Dual R A`. -/
@[expose] def pettisWeakIntegral (A : Submodule R (X → R)) (μ : Module.Dual R A) (f : X → V)
    (hf : IsScalarlyIn A f) : Module.Dual R (Module.Dual R V) where
  toFun ξ := μ ⟨fun x ↦ ξ (f x), hf ξ⟩
  map_add' ξ₁ ξ₂ := map_add μ ⟨fun x ↦ ξ₁ (f x), hf ξ₁⟩ ⟨fun x ↦ ξ₂ (f x), hf ξ₂⟩
  map_smul' r ξ := map_smul μ r ⟨fun x ↦ ξ (f x), hf ξ⟩

/-- Evaluating `pettisWeakIntegral A μ f hf` at `ξ` gives `μ ⟨fun x ↦ ξ (f x), hf ξ⟩`. -/
@[simp, grind =] lemma pettisWeakIntegral_apply (A : Submodule R (X → R)) (μ : Module.Dual R A)
    (f : X → V) (hf : IsScalarlyIn A f) (ξ : Module.Dual R V) :
    pettisWeakIntegral A μ f hf ξ = μ ⟨fun x ↦ ξ (f x), hf ξ⟩ := rfl

/-- When `V` is reflexive, the **Pettis integral** `PaperLib.Submodule.pettisIntegral` is
`(Module.evalEquiv R V).symm (pettisWeakIntegral A μ f hf) : V`. -/
@[expose] noncomputable def pettisIntegral (A : Submodule R (X → R)) [Module.IsReflexive R V]
    (μ : Module.Dual R A) (f : X → V) (hf : IsScalarlyIn A f) : V :=
  (Module.evalEquiv R V).symm (pettisWeakIntegral A μ f hf)

/-- Definitional unfolding of `PaperLib.Submodule.pettisIntegral`. -/
lemma pettisIntegral_def (A : Submodule R (X → R)) [Module.IsReflexive R V]
    (μ : Module.Dual R A) (f : X → V) (hf : IsScalarlyIn A f) :
    pettisIntegral A μ f hf = (Module.evalEquiv R V).symm (pettisWeakIntegral A μ f hf) := rfl

/-- Applying any scalar functional `ξ : Module.Dual R V` to `pettisIntegral A μ f hf` yields
`μ ⟨fun x ↦ ξ (f x), hf ξ⟩`. -/
@[simp, grind =] theorem apply_pettisIntegral (A : Submodule R (X → R)) [Module.IsReflexive R V]
    (μ : Module.Dual R A) (f : X → V) (hf : IsScalarlyIn A f) (ξ : Module.Dual R V) :
    ξ (pettisIntegral A μ f hf) = μ ⟨fun x ↦ ξ (f x), hf ξ⟩ := by simp [pettisIntegral]

/-- Uniqueness characterization of `PaperLib.Submodule.pettisIntegral` when `V` is reflexive. -/
theorem pettisIntegral_eq_of_forall_dual_eq (A : Submodule R (X → R)) [Module.IsReflexive R V]
    (μ : Module.Dual R A) (f : X → V) (hf : IsScalarlyIn A f) {v : V}
    (hv : ∀ ξ : Module.Dual R V, ξ v = μ ⟨fun x ↦ ξ (f x), hf ξ⟩) :
    v = pettisIntegral A μ f hf := by
  apply (Module.evalEquiv R V).injective; ext ξ
  simpa using (hv ξ).trans (apply_pettisIntegral A μ f hf ξ).symm

/-- When `V` is reflexive, there exists a unique `v₀ : V` satisfying
`ξ v₀ = μ ⟨fun x ↦ ξ (f x), hf ξ⟩` for all `ξ : Module.Dual R V`. -/
theorem existsUnique_pettisIntegral (A : Submodule R (X → R)) [Module.IsReflexive R V]
    (μ : Module.Dual R A) (f : X → V) (hf : IsScalarlyIn A f) :
    ∃! v₀ : V, ∀ ξ : Module.Dual R V, ξ v₀ = μ ⟨fun x ↦ ξ (f x), hf ξ⟩ :=
  ⟨pettisIntegral A μ f hf, apply_pettisIntegral A μ f hf,
    fun _ hv ↦ pettisIntegral_eq_of_forall_dual_eq A μ f hf hv⟩
end PettisWeakIntegral

section TensorToFun
variable {R X : Type*} [CommSemiring R]

/-- Canonical `R`-linear evaluation `A ⊗[R] V →ₗ[R] (X → V)` sending `a ⊗ₜ v` to
`fun x ↦ (a : X → R) x • v`. -/
@[expose] def tensorToFun (A : Submodule R (X → R)) (V : Type*) [AddCommMonoid V] [Module R V] :
    A ⊗[R] V →ₗ[R] (X → V) :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun v x ↦ (a : X → R) x • v
          map_add' := fun _ _ ↦ funext fun _ ↦ smul_add _ _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ smul_comm _ _ _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ mul_smul _ _ _ }

variable {V : Type*} [AddCommMonoid V] [Module R V]

/-- Definitional unfolding of `PaperLib.Submodule.tensorToFun` on a pure tensor `a ⊗ₜ v`. -/
lemma tensorToFun_def (A : Submodule R (X → R)) (a : A) (v : V) :
    tensorToFun A V (a ⊗ₜ[R] v) = fun x ↦ (a : X → R) x • v := rfl

/-- Pointwise evaluation of `tensorToFun A V (a ⊗ₜ v)` at `x` gives `(a : X → R) x • v`. -/
@[simp, grind =] lemma tensorToFun_tmul_apply (A : Submodule R (X → R)) (a : A) (v : V) (x : X) :
    tensorToFun A V (a ⊗ₜ[R] v) x = (a : X → R) x • v := rfl

/-- For every `z : A ⊗[R] V`, `tensorToFun A V z : X → V` is scalarly in `A`. -/
theorem isScalarlyIn_tensorToFun (A : Submodule R (X → R)) (z : A ⊗[R] V) :
    IsScalarlyIn A (tensorToFun A V z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    intro ξ; refine (?_ : (fun x ↦ ξ (tensorToFun A V (a ⊗ₜ[R] v) x)) = _) ▸ (ξ v • a).2
    funext x; simp [mul_comm]
  | add z₁ z₂ h₁ h₂ => rw [map_add]; exact h₁.add h₂

/-- Compatibility of `PaperLib.Submodule.pettisWeakIntegral` with
`PaperLib.LinearMap.vectorIntegral` on `A ⊗[R] V`. -/
theorem pettisWeakIntegral_tensorToFun (A : Submodule R (X → R)) (μ : Module.Dual R A)
    (z : A ⊗[R] V) :
    pettisWeakIntegral A μ (tensorToFun A V z) (isScalarlyIn_tensorToFun A z) =
      Module.Dual.eval R V (LinearMap.vectorIntegral R A V μ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    ext ξ; rw [pettisWeakIntegral_apply]
    have hEq : (⟨fun x ↦ ξ (tensorToFun A V (a ⊗ₜ[R] v) x),
        isScalarlyIn_tensorToFun A (a ⊗ₜ[R] v) ξ⟩ : A) = ξ v • a :=
      Subtype.ext <| funext fun x ↦ by simp [mul_comm]
    rw [hEq]; simp [mul_comm]
  | add z₁ z₂ h₁ h₂ =>
    ext ξ
    have hadd : (⟨fun x ↦ ξ (tensorToFun A V (z₁ + z₂) x),
        isScalarlyIn_tensorToFun A (z₁ + z₂) ξ⟩ : A) =
        ⟨fun x ↦ ξ (tensorToFun A V z₁ x), isScalarlyIn_tensorToFun A z₁ ξ⟩ +
          ⟨fun x ↦ ξ (tensorToFun A V z₂ x), isScalarlyIn_tensorToFun A z₂ ξ⟩ :=
      Subtype.ext <| funext fun x ↦ by simp [map_add]
    rw [pettisWeakIntegral_apply, hadd, map_add, map_add, map_add, LinearMap.add_apply,
      ← pettisWeakIntegral_apply, ← pettisWeakIntegral_apply, h₁, h₂]

/-- When `V` is reflexive, `PaperLib.Submodule.pettisIntegral` on `tensorToFun A V z` agrees with
`PaperLib.LinearMap.vectorIntegral R A V μ z`. -/
theorem pettisIntegral_tensorToFun (A : Submodule R (X → R)) [Module.IsReflexive R V]
    (μ : Module.Dual R A) (z : A ⊗[R] V) :
    pettisIntegral A μ (tensorToFun A V z) (isScalarlyIn_tensorToFun A z) =
      LinearMap.vectorIntegral R A V μ z := by
  rw [pettisIntegral, pettisWeakIntegral_tensorToFun, ← Module.evalEquiv_apply,
    LinearEquiv.symm_apply_apply]
end TensorToFun

/-- Nonzero positive witness on `Fin 2 → R × R` for `PaperLib.Submodule.IsScalarlyIn`. -/
theorem exists_nontrivial_isScalarlyIn (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ f : Fin 2 → R × R, f ≠ 0 ∧
      IsScalarlyIn (LinearMap.ker (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 1)) f := by
  refine ⟨fun i ↦ ⇑(Finsupp.single (0 : Fin 2) (1 : R)) i • ((1 : R), (2 : R)),
    fun h0 ↦ ?_, fun ξ ↦ ?_⟩
  · have h := congrArg Prod.fst (congr_fun h0 0); simp at h
  · change ξ (⇑(Finsupp.single (0 : Fin 2) (1 : R)) 1 • ((1 : R), (2 : R))) = 0; simp

/-- Negative witness on `Fin 2 → R × R` for `PaperLib.Submodule.IsScalarlyIn`. -/
theorem exists_nontrivial_not_isScalarlyIn (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ f : Fin 2 → R × R,
      ¬ IsScalarlyIn (LinearMap.ker (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 1)) f := by
  refine ⟨fun _ ↦ ((1 : R), (0 : R)), fun h ↦ ?_⟩; have h1 := h (LinearMap.fst R R R); simp at h1

end Submodule

end PaperLib

end
