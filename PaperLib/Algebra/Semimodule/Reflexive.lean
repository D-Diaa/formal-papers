module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi

/-!
# Reflexive Semimodules and the Reflexive Completion

This module develops the Dixmier projection, double-dual identities, the universal property of the
reflexive completion $M \to M^{\vee\vee}$, finite-product and cancellation/zero-sum-free transfer
results over an arbitrary commutative semiring $R$, extending Mathlib's `Module.Dual` and
`Module.IsReflexive` API.

## Main declarations

- `Module.Dual.eval_dualMap_comp_eval`, `Module.Dual.eval_dualMap_apply_eval`,
  `Module.Dual.eval_dual_dualMap_comp_eval_dualMap_dualMap`,
  `Module.Dual.eval_dual_dualMap_apply_eval_dualMap_dualMap`,
  `Module.Dual.dixmierProj_comp_self`, `Module.Dual.surjective_eval_dualMap`,
  `Module.Dual.injective_eval_dual`, `Module.Dual.bijective_eval_dual_dualMap_of_isReflexive`,
  `Module.Dual.eval_dualMap_dualMap_eq_eval_of_isReflexive`,
  `Module.Dual.bijective_eval_dualMap_of_isReflexive`,
  `Module.Dual.eval_dual_comp_eval_dualMap_of_isReflexive`,
  `Module.Dual.eval_dualMap_eq_evalEquiv_symm_of_isReflexive`: Dixmier retraction, idempotence of
  the Dixmier projection on triple duals, and double-dual identities.
- `Module.IsReflexive.reflexiveCompletionLift`,
  `Module.IsReflexive.reflexiveCompletionLift_comp_eval`,
  `Module.IsReflexive.reflexiveCompletionLift_comp`,
  `Module.IsReflexive.reflexiveCompletionLift_comp_left`,
  `Module.IsReflexive.reflexiveCompletionLift_eval`,
  `Module.IsReflexive.exists_comp_eval_eq`,
  `Module.IsReflexive.eq_reflexiveCompletionLift_of_comp_eval_eq`,
  `Module.IsReflexive.existsUnique_comp_eval_eq`,
  `Module.IsReflexive.reflexiveCompletionHomEquiv`,
  `Module.IsReflexive.isReflexive_iff_exists_retraction`: universal property and naturality of the
  reflexive completion, and retraction characterization when $M^{\vee\vee}$ is reflexive.
- `Module.IsReflexive.isReflexive_iff`, `Module.IsReflexive.equiv_iff`,
  `Module.IsReflexive.injective_comp_eval_of_injective`,
  `Module.IsReflexive.isCancelAdd_of_isReflexive`,
  `Module.IsReflexive.eq_zero_of_add_eq_zero_of_isReflexive`,
  `Module.dualPiEquiv`, `Pi.instModuleIsReflexive`, `Module.IsReflexive.self`:
  characterizations, equivalence invariance, embeddings into `Dual R M →ₗ[R] S`, inheritance of
  additive cancellation and zero-sum-freeness, finite indexed product reflexivity, and
  self-reflexivity of commutative semirings.
- `Module.IsReflexive.isReflexive_int`, `Module.IsReflexive.isReflexive_nat`,
  `Module.IsReflexive.isReflexive_fin_nat`,
  `Module.IsReflexive.reflexiveCompletionLift_nat_witness`,
  `Module.IsReflexive.not_isReflexive_zmod_two`,
  `Module.IsReflexive.isReflexive_dual_zmod_two`: nontrivial positive, active, and negative
  witnesses.
-/

@[expose] public section

noncomputable section

namespace Module

namespace Dual

section Dixmier

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The **Dixmier projection** `(Module.Dual.eval R M).dualMap` is a left inverse (retraction)
of `Module.Dual.eval R (Module.Dual R M)`. -/
@[simp]
theorem eval_dualMap_comp_eval :
    (eval R M).dualMap ∘ₗ eval R (Dual R M) = LinearMap.id := by
  ext φ m
  rfl

/-- Pointwise form of the Dixmier retraction identity: `(Module.Dual.eval R M).dualMap` sends
`Module.Dual.eval R (Module.Dual R M) φ` back to `φ`. -/
@[simp, grind =]
theorem eval_dualMap_apply_eval (φ : Dual R M) :
    (eval R M).dualMap (eval R (Dual R M) φ) = φ :=
  LinearMap.congr_fun eval_dualMap_comp_eval φ

/-- Dualizing the Dixmier retraction identity gives a left inverse
`(Module.Dual.eval R (Module.Dual R M)).dualMap` to `(Module.Dual.eval R M).dualMap.dualMap`. -/
@[simp]
theorem eval_dual_dualMap_comp_eval_dualMap_dualMap :
    (eval R (Dual R M)).dualMap ∘ₗ (eval R M).dualMap.dualMap = LinearMap.id := by
  rw [LinearMap.dualMap_comp_dualMap, eval_dualMap_comp_eval, LinearMap.dualMap_id]

/-- Pointwise form of `eval_dual_dualMap_comp_eval_dualMap_dualMap`. -/
@[simp, grind =]
theorem eval_dual_dualMap_apply_eval_dualMap_dualMap (Φ : Dual R (Dual R M)) :
    (eval R (Dual R M)).dualMap ((eval R M).dualMap.dualMap Φ) = Φ :=
  LinearMap.congr_fun eval_dual_dualMap_comp_eval_dualMap_dualMap Φ

/-- The Dixmier projection `(Module.Dual.eval R M).dualMap` is surjective, with right inverse
`Module.Dual.eval R (Module.Dual R M)`. -/
theorem surjective_eval_dualMap : Function.Surjective (eval R M).dualMap :=
  Function.HasRightInverse.surjective ⟨eval R (Dual R M), eval_dualMap_apply_eval⟩

/-- The evaluation map `Module.Dual.eval R (Module.Dual R M)` on any dual semimodule is
injective, with left inverse `(Module.Dual.eval R M).dualMap`. -/
theorem injective_eval_dual : Function.Injective (eval R (Dual R M)) :=
  Function.HasLeftInverse.injective ⟨(eval R M).dualMap, eval_dualMap_apply_eval⟩

/-- If `Module.Dual R (Module.Dual R M)` is reflexive, then the Dixmier projection
`(Module.Dual.eval R (Module.Dual R M)).dualMap` is bijective. -/
theorem bijective_eval_dual_dualMap_of_isReflexive [IsReflexive R (Dual R (Dual R M))] :
    Function.Bijective (eval R (Dual R M)).dualMap := by
  have h : (eval R (Dual R M)).dualMap = (evalEquiv R (Dual R (Dual R M))).symm.toLinearMap :=
    LinearMap.ext fun Ψ ↦ by
      obtain ⟨Φ, rfl⟩ := (bijective_dual_eval R (Dual R (Dual R M))).surjective Ψ
      rw [eval_dualMap_apply_eval, LinearEquiv.coe_toLinearMap, ← evalEquiv_apply,
        LinearEquiv.symm_apply_apply]
  rw [h]
  exact (evalEquiv R (Dual R (Dual R M))).symm.bijective

/-- If `Module.Dual R (Module.Dual R M)` is reflexive, then the double dual of
`Module.Dual.eval R M` equals the evaluation map `Module.Dual.eval R (Module.Dual R (Dual R M))`. -/
theorem eval_dualMap_dualMap_eq_eval_of_isReflexive [IsReflexive R (Dual R (Dual R M))] :
    (eval R M).dualMap.dualMap = eval R (Dual R (Dual R M)) := by
  have hbij := bijective_eval_dual_dualMap_of_isReflexive (R := R) (M := M)
  ext Φ : 1
  exact hbij.injective (by simp)

/-- The Dixmier projection `Module.Dual.eval R (Module.Dual R M) ∘ₗ (Module.Dual.eval R M).dualMap`
on the triple dual `Module.Dual R (Module.Dual R (Module.Dual R M))` is idempotent. -/
theorem dixmierProj_comp_self :
    (eval R (Dual R M) ∘ₗ (eval R M).dualMap) ∘ₗ
        (eval R (Dual R M) ∘ₗ (eval R M).dualMap) =
      eval R (Dual R M) ∘ₗ (eval R M).dualMap := by
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (eval R M).dualMap,
    eval_dualMap_comp_eval, LinearMap.id_comp]

/-- If `M` is reflexive, then the Dixmier projection `(Module.Dual.eval R M).dualMap` is
bijective. -/
theorem bijective_eval_dualMap_of_isReflexive [IsReflexive R M] :
    Function.Bijective (eval R M).dualMap := by
  have h : (eval R M).dualMap = (evalEquiv R M).dualMap.toLinearMap := rfl
  rw [h]
  exact (evalEquiv R M).dualMap.bijective

/-- If `M` is reflexive, then `Module.Dual.eval R (Module.Dual R M)` is also a right inverse to
`(Module.Dual.eval R M).dualMap`. -/
@[simp]
theorem eval_dual_comp_eval_dualMap_of_isReflexive [IsReflexive R M] :
    eval R (Dual R M) ∘ₗ (eval R M).dualMap = LinearMap.id := by
  ext Ψ Φ
  obtain ⟨m, rfl⟩ := (bijective_dual_eval R M).surjective Φ
  simp

/-- If `M` is reflexive, then `(Module.Dual.eval R M).dualMap` agrees with the inverse of
`Module.evalEquiv R (Module.Dual R M)`. -/
theorem eval_dualMap_eq_evalEquiv_symm_of_isReflexive [IsReflexive R M] :
    (eval R M).dualMap = (evalEquiv R (Dual R M)).symm.toLinearMap := by
  ext Ψ : 1
  apply (bijective_dual_eval R (Dual R M)).injective
  rw [← LinearMap.comp_apply, eval_dual_comp_eval_dualMap_of_isReflexive, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, ← evalEquiv_apply, LinearEquiv.apply_symm_apply]

end Dixmier

end Dual

section Pi

variable (R : Type*) [CommSemiring R] {ι : Type*} (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Taking duals distributes over finite indexed products: `(i : ι) → Dual R (M i)` is
`R`-linearly equivalent to `Dual R ((i : ι) → M i)`. -/
def dualPiEquiv [Fintype ι] :
    ((i : ι) → Dual R (M i)) ≃ₗ[R] Dual R ((i : ι) → M i) where
  toFun φ := ∑ i, (φ i) ∘ₗ LinearMap.proj i
  map_add' φ ψ := by
    ext x
    simp [Finset.sum_add_distrib]
  map_smul' r φ := by
    ext x
    simp [Finset.smul_sum]
  invFun ψ i := by
    classical
    exact ψ ∘ₗ LinearMap.single R M i
  left_inv φ := by
    classical
    ext i m
    simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.sum_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  right_inv ψ := by
    classical
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply]
    rw [← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply]

theorem dualPiEquiv_def [Fintype ι] (φ : (i : ι) → Dual R (M i)) :
    dualPiEquiv R M φ = ∑ i, (φ i) ∘ₗ LinearMap.proj i :=
  rfl

@[simp, grind =]
theorem dualPiEquiv_apply [Fintype ι] (φ : (i : ι) → Dual R (M i)) (x : (i : ι) → M i) :
    dualPiEquiv R M φ x = ∑ i, φ i (x i) := by
  simp [dualPiEquiv_def]

@[simp, grind =]
theorem dualPiEquiv_symm_apply [Fintype ι] [DecidableEq ι]
    (ψ : Dual R ((i : ι) → M i)) (i : ι) (m : M i) :
    (dualPiEquiv R M).symm ψ i m = ψ (Pi.single i m) := by
  dsimp [dualPiEquiv]
  congr!

end Pi

namespace IsReflexive

section UniversalProperty

variable {R M P Q : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]

/-- Given a linear map `f : M →ₗ[R] P` into a reflexive semimodule `P`,
`reflexiveCompletionLift f : Module.Dual R (Module.Dual R M) →ₗ[R] P` is the canonical lift
`(Module.evalEquiv R P).symm.toLinearMap ∘ₗ f.dualMap.dualMap`. -/
def reflexiveCompletionLift [IsReflexive R P] (f : M →ₗ[R] P) :
    Dual R (Dual R M) →ₗ[R] P :=
  (evalEquiv R P).symm.toLinearMap ∘ₗ f.dualMap.dualMap

theorem reflexiveCompletionLift_def [IsReflexive R P] (f : M →ₗ[R] P) :
    reflexiveCompletionLift f = (evalEquiv R P).symm.toLinearMap ∘ₗ f.dualMap.dualMap :=
  rfl

@[simp, grind =]
theorem reflexiveCompletionLift_comp_eval [IsReflexive R P] (f : M →ₗ[R] P) :
    reflexiveCompletionLift f ∘ₗ Dual.eval R M = f := by
  rw [reflexiveCompletionLift_def, LinearMap.comp_assoc, Dual.eval_naturality]
  ext m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← evalEquiv_apply, LinearEquiv.symm_apply_apply]

@[simp, grind =]
theorem reflexiveCompletionLift_eval_apply [IsReflexive R P] (f : M →ₗ[R] P) (m : M) :
    reflexiveCompletionLift f (Dual.eval R M m) = f m :=
  LinearMap.congr_fun (reflexiveCompletionLift_comp_eval f) m

@[simp]
theorem eval_comp_reflexiveCompletionLift [IsReflexive R P] (f : M →ₗ[R] P) :
    Dual.eval R P ∘ₗ reflexiveCompletionLift f = f.dualMap.dualMap := by
  ext Φ φ
  simp [reflexiveCompletionLift_def]

@[simp]
theorem reflexiveCompletionLift_id [IsReflexive R P] :
    reflexiveCompletionLift (LinearMap.id : P →ₗ[R] P) = (evalEquiv R P).symm.toLinearMap := by
  simp [reflexiveCompletionLift_def]

/-- Functoriality of `reflexiveCompletionLift` under postcomposition with a linear map between
reflexive semimodules. -/
theorem reflexiveCompletionLift_comp [IsReflexive R P] [IsReflexive R Q]
    (h : P →ₗ[R] Q) (f : M →ₗ[R] P) :
    reflexiveCompletionLift (h ∘ₗ f) = h ∘ₗ reflexiveCompletionLift f := by
  have h1 : (h ∘ₗ f).dualMap.dualMap = h.dualMap.dualMap ∘ₗ f.dualMap.dualMap := by
    rw [← LinearMap.dualMap_comp_dualMap, ← LinearMap.dualMap_comp_dualMap]
  ext Φ
  apply (bijective_dual_eval R Q).injective
  calc
    Dual.eval R Q (reflexiveCompletionLift (h ∘ₗ f) Φ)
      = (h ∘ₗ f).dualMap.dualMap Φ :=
          LinearMap.congr_fun (eval_comp_reflexiveCompletionLift (h ∘ₗ f)) Φ
    _ = h.dualMap.dualMap (Dual.eval R P (reflexiveCompletionLift f Φ)) := by
          rw [h1, LinearMap.comp_apply,
            ← LinearMap.congr_fun (eval_comp_reflexiveCompletionLift f) Φ]
          rfl
    _ = Dual.eval R Q (h (reflexiveCompletionLift f Φ)) :=
          LinearMap.congr_fun (Dual.eval_naturality h) (reflexiveCompletionLift f Φ)

/-- Naturality of `reflexiveCompletionLift` under precomposition in the source semimodule. -/
theorem reflexiveCompletionLift_comp_left {N : Type*} [AddCommMonoid N] [Module R N]
    [IsReflexive R P] (f : N →ₗ[R] P) (h : M →ₗ[R] N) :
    reflexiveCompletionLift (f ∘ₗ h) = reflexiveCompletionLift f ∘ₗ h.dualMap.dualMap := by
  ext Φ
  apply (bijective_dual_eval R P).injective
  calc
    Dual.eval R P (reflexiveCompletionLift (f ∘ₗ h) Φ)
      = (f ∘ₗ h).dualMap.dualMap Φ :=
          LinearMap.congr_fun (eval_comp_reflexiveCompletionLift (f ∘ₗ h)) Φ
    _ = f.dualMap.dualMap (h.dualMap.dualMap Φ) := by
          rw [← LinearMap.dualMap_comp_dualMap]
          rfl
    _ = Dual.eval R P (reflexiveCompletionLift f (h.dualMap.dualMap Φ)) :=
          (LinearMap.congr_fun (eval_comp_reflexiveCompletionLift f) (h.dualMap.dualMap Φ)).symm

/-- When the domain `M` is also reflexive, `reflexiveCompletionLift f` agrees with
`f ∘ₗ (Module.evalEquiv R M).symm.toLinearMap`. -/
theorem reflexiveCompletionLift_eq_comp_evalEquiv_symm
    [IsReflexive R M] [IsReflexive R P] (f : M →ₗ[R] P) :
    reflexiveCompletionLift f = f ∘ₗ (evalEquiv R M).symm.toLinearMap := by
  ext Φ
  apply (bijective_dual_eval R P).injective
  calc
    Dual.eval R P (reflexiveCompletionLift f Φ)
      = f.dualMap.dualMap Φ :=
          LinearMap.congr_fun (eval_comp_reflexiveCompletionLift f) Φ
    _ = (Dual.eval R P ∘ₗ f ∘ₗ (evalEquiv R M).symm.toLinearMap) Φ := by
          rw [Dual.eval_comp_comp_evalEquiv_eq]
    _ = Dual.eval R P ((f ∘ₗ (evalEquiv R M).symm.toLinearMap) Φ) := rfl

/-- Any linear map `f : M →ₗ[R] P` into a reflexive semimodule `P` factors through
`Module.Dual.eval R M`. -/
theorem exists_comp_eval_eq [IsReflexive R P] (f : M →ₗ[R] P) :
    ∃ g : Dual R (Dual R M) →ₗ[R] P, g ∘ₗ Dual.eval R M = f :=
  ⟨reflexiveCompletionLift f, reflexiveCompletionLift_comp_eval f⟩

/-- If `P` and `Module.Dual R (Module.Dual R M)` are reflexive, then any linear map
`g : Module.Dual R (Module.Dual R M) →ₗ[R] P` satisfying `g ∘ₗ Module.Dual.eval R M = f` equals
`reflexiveCompletionLift f`. -/
theorem eq_reflexiveCompletionLift_of_comp_eval_eq
    [IsReflexive R P] [IsReflexive R (Dual R (Dual R M))]
    {f : M →ₗ[R] P} {g : Dual R (Dual R M) →ₗ[R] P}
    (hg : g ∘ₗ Dual.eval R M = f) :
    g = reflexiveCompletionLift f := by
  have h1 : g.dualMap.dualMap ∘ₗ (Dual.eval R M).dualMap.dualMap = f.dualMap.dualMap := by
    rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap, hg]
  rw [Dual.eval_dualMap_dualMap_eq_eval_of_isReflexive, Dual.eval_naturality] at h1
  ext Φ
  apply (bijective_dual_eval R P).injective
  calc
    Dual.eval R P (g Φ) = f.dualMap.dualMap Φ := LinearMap.congr_fun h1 Φ
    _ = Dual.eval R P (reflexiveCompletionLift f Φ) :=
          (LinearMap.congr_fun (eval_comp_reflexiveCompletionLift f) Φ).symm

/-- When `Module.Dual R (Module.Dual R M)` is reflexive, the canonical lift of
`Module.Dual.eval R M` is the identity on `Module.Dual R (Module.Dual R M)`. -/
theorem reflexiveCompletionLift_eval [IsReflexive R (Dual R (Dual R M))] :
    reflexiveCompletionLift (Dual.eval R M) = LinearMap.id :=
  (eq_reflexiveCompletionLift_of_comp_eval_eq (LinearMap.id_comp _)).symm

/-- Universal property of the reflexive completion: if `P` and `Module.Dual R (Module.Dual R M)`
are reflexive, then every linear map `f : M →ₗ[R] P` extends uniquely along
`Module.Dual.eval R M`. -/
theorem existsUnique_comp_eval_eq
    [IsReflexive R P] [IsReflexive R (Dual R (Dual R M))] (f : M →ₗ[R] P) :
    ∃! g : Dual R (Dual R M) →ₗ[R] P, g ∘ₗ Dual.eval R M = f :=
  ⟨reflexiveCompletionLift f, reflexiveCompletionLift_comp_eval f,
    fun _ hg ↦ eq_reflexiveCompletionLift_of_comp_eval_eq hg⟩

/-- When `Module.Dual R (Module.Dual R M)` is reflexive, `M` is reflexive if and only if
`Module.Dual.eval R M` admits a linear retraction. -/
theorem isReflexive_iff_exists_retraction [IsReflexive R (Dual R (Dual R M))] :
    IsReflexive R M ↔ ∃ r : Dual R (Dual R M) →ₗ[R] M, r ∘ₗ Dual.eval R M = LinearMap.id := by
  refine ⟨fun _ ↦ ⟨(evalEquiv R M).symm.toLinearMap, ?_⟩, fun ⟨r, hr⟩ ↦ of_split _ r hr⟩
  ext m
  simp [← evalEquiv_apply]

variable (R M P) in
/-- When `Module.Dual R (Module.Dual R M)` and `P` are reflexive, precomposition with
`Module.Dual.eval R M` gives an `R`-linear equivalence
`(Module.Dual R (Module.Dual R M) →ₗ[R] P) ≃ₗ[R] (M →ₗ[R] P)`. -/
def reflexiveCompletionHomEquiv [IsReflexive R P] [IsReflexive R (Dual R (Dual R M))] :
    (Dual R (Dual R M) →ₗ[R] P) ≃ₗ[R] (M →ₗ[R] P) where
  toFun g := g ∘ₗ Dual.eval R M
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun := reflexiveCompletionLift
  left_inv _ := (eq_reflexiveCompletionLift_of_comp_eval_eq rfl).symm
  right_inv := reflexiveCompletionLift_comp_eval

theorem reflexiveCompletionHomEquiv_def [IsReflexive R P] [IsReflexive R (Dual R (Dual R M))]
    (g : Dual R (Dual R M) →ₗ[R] P) :
    reflexiveCompletionHomEquiv R M P g = g ∘ₗ Dual.eval R M :=
  rfl

@[simp, grind =]
theorem reflexiveCompletionHomEquiv_apply [IsReflexive R P] [IsReflexive R (Dual R (Dual R M))]
    (g : Dual R (Dual R M) →ₗ[R] P) :
    reflexiveCompletionHomEquiv R M P g = g ∘ₗ Dual.eval R M :=
  rfl

@[simp, grind =]
theorem reflexiveCompletionHomEquiv_symm_apply [IsReflexive R P]
    [IsReflexive R (Dual R (Dual R M))] (f : M →ₗ[R] P) :
    (reflexiveCompletionHomEquiv R M P).symm f = reflexiveCompletionLift f :=
  rfl

end UniversalProperty

section Transfer

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Characterization of `Module.IsReflexive R M` as bijectivity of `Module.Dual.eval R M`. -/
theorem isReflexive_iff : IsReflexive R M ↔ Function.Bijective (Dual.eval R M) :=
  ⟨fun h ↦ h.bijective_dual_eval', fun h ↦ ⟨h⟩⟩

/-- Reflexivity of semimodules is invariant under `R`-linear equivalence. -/
theorem equiv_iff (e : M ≃ₗ[R] N) : IsReflexive R M ↔ IsReflexive R N :=
  ⟨fun _ ↦ equiv e, fun _ ↦ equiv e.symm⟩

/-- If `M` is a reflexive `R`-semimodule and `ι : R →ₗ[R] S` is an injective `R`-linear map,
then `M` embeds injectively into `Module.Dual R M →ₗ[R] S` via
`m ↦ ι ∘ₗ Module.Dual.eval R M m`. -/
theorem injective_comp_eval_of_injective [IsReflexive R M]
    {S : Type*} [AddCommMonoid S] [Module R S]
    {ι : R →ₗ[R] S} (hι : Function.Injective ι) :
    Function.Injective (fun m : M ↦ ι ∘ₗ Dual.eval R M m) := by
  intro m₁ m₂ hm
  apply (bijective_dual_eval R M).injective
  ext φ
  exact hι (LinearMap.congr_fun hm φ)

/-- If `R` is additively cancellative and `Module.Dual.eval R M` is injective, then `M` is
additively cancellative. -/
theorem isCancelAdd_of_injective_eval [IsCancelAdd R] (hinj : Function.Injective (Dual.eval R M)) :
    IsCancelAdd M where
  add_left_cancel a b c h := hinj <| by
    ext φ
    exact add_left_cancel (a := φ a) (by simpa only [Dual.eval_apply, ← map_add] using congrArg φ h)
  add_right_cancel a b c h := hinj <| by
    ext φ
    exact add_right_cancel (b := φ a)
      (by simpa only [Dual.eval_apply, ← map_add] using congrArg φ h)

/-- Every reflexive semimodule over an additively cancellative commutative semiring is additively
cancellative. -/
theorem isCancelAdd_of_isReflexive [IsCancelAdd R] [IsReflexive R M] : IsCancelAdd M :=
  isCancelAdd_of_injective_eval (bijective_dual_eval R M).injective

/-- If `R` is zero-sum-free and `Module.Dual.eval R M` is injective, then `M` is zero-sum-free. -/
theorem eq_zero_of_add_eq_zero_of_injective_eval
    (hzsf : ∀ a b : R, a + b = 0 → a = 0)
    (hinj : Function.Injective (Dual.eval R M))
    {x y : M} (hxy : x + y = 0) : x = 0 ∧ y = 0 := by
  have hx : x = 0 := hinj <| by
    ext φ
    have hφ : φ x + φ y = 0 := by rw [← map_add, hxy, map_zero]
    simp [hzsf _ _ hφ]
  have hy : y = 0 := by simpa [hx] using hxy
  exact ⟨hx, hy⟩

/-- Every reflexive semimodule over a zero-sum-free commutative semiring is zero-sum-free. -/
theorem eq_zero_of_add_eq_zero_of_isReflexive [IsReflexive R M]
    (hzsf : ∀ a b : R, a + b = 0 → a = 0)
    {x y : M} (hxy : x + y = 0) : x = 0 ∧ y = 0 :=
  eq_zero_of_add_eq_zero_of_injective_eval hzsf (bijective_dual_eval R M).injective hxy

end Transfer

section PiReflexive

variable {R : Type*} [CommSemiring R]

/-- A finite indexed product of reflexive `R`-semimodules is reflexive. -/
instance _root_.Pi.instModuleIsReflexive {ι : Type*} [Finite ι] (M : ι → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, IsReflexive R (M i)] :
    IsReflexive R ((i : ι) → M i) where
  bijective_dual_eval' := by
    cases nonempty_fintype ι
    classical
    let e : Dual R (Dual R ((i : ι) → M i)) ≃ₗ[R] ((i : ι) → Dual R (Dual R (M i))) :=
      (dualPiEquiv R M).dualMap.trans (dualPiEquiv R (fun i ↦ Dual R (M i))).symm
    let f : ((i : ι) → M i) →ₗ[R] ((i : ι) → Dual R (Dual R (M i))) :=
      { toFun x i := Dual.eval R (M i) (x i)
        map_add' x y := by ext i φ; simp
        map_smul' r x := by ext i φ; simp }
    have hf : Function.Bijective f := by
      refine ⟨fun x y hxy ↦ funext fun i ↦ (bijective_dual_eval R (M i)).injective ?_,
        fun g ↦ ?_⟩
      · exact congrFun hxy i
      · choose x hx using fun i ↦ (bijective_dual_eval R (M i)).surjective (g i)
        exact ⟨x, funext hx⟩
    have heval : Dual.eval R ((i : ι) → M i) = e.symm.toLinearMap ∘ₗ f := by
      refine LinearMap.ext fun x ↦ ?_
      apply e.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      funext i
      refine LinearMap.ext fun φ ↦ ?_
      simp only [e, f, LinearEquiv.trans_apply, dualPiEquiv_symm_apply, LinearEquiv.dualMap_apply,
        Dual.eval_apply, dualPiEquiv_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same]
    rw [heval]
    exact e.symm.bijective.comp hf

end PiReflexive

section Self

/-- Every commutative semiring `R` is reflexive as an `R`-semimodule over itself. -/
theorem self (R : Type*) [CommSemiring R] : IsReflexive R R where
  bijective_dual_eval' := by
    refine ⟨fun x y hxy ↦ ?_, fun Φ ↦ ⟨Φ LinearMap.id, ?_⟩⟩
    · simpa using LinearMap.congr_fun hxy LinearMap.id
    · ext φ
      have hφ : φ = φ 1 • LinearMap.id := LinearMap.ext fun r ↦ by simp [smul_eq_mul]
      rw [Dual.eval_apply]
      conv_rhs => rw [hφ, map_smul, smul_eq_mul]
      exact (Dual.apply_one_mul_eq φ (Φ LinearMap.id)).symm

end Self

section Witnesses

/-- Nontrivial positive witness over a ring: `ℤ` is reflexive over `ℤ`. -/
theorem isReflexive_int : IsReflexive ℤ ℤ := self ℤ

/-- Nontrivial positive witness over a non-ring semiring: `ℕ` is reflexive over `ℕ`. -/
theorem isReflexive_nat : IsReflexive ℕ ℕ := self ℕ

/-- Nontrivial finite-product witness over a non-ring semiring: `Fin n → ℕ` is reflexive over
`ℕ`. -/
theorem isReflexive_fin_nat (n : ℕ) : IsReflexive ℕ (Fin n → ℕ) :=
  let _ : IsReflexive ℕ ℕ := isReflexive_nat
  inferInstance

/-- Active witness of the universal property of reflexive completion on `ℕ` over `ℕ`. -/
theorem reflexiveCompletionLift_nat_witness (f : ℕ →ₗ[ℕ] ℕ) :
    ∃! g : Dual ℕ (Dual ℕ ℕ) →ₗ[ℕ] ℕ, g ∘ₗ Dual.eval ℕ ℕ = f := by
  have : IsReflexive ℕ ℕ := isReflexive_nat
  exact existsUnique_comp_eval_eq f

/-- Nontrivial negative witness: `ZMod 2` is a nontrivial `ℤ`-module that is not reflexive. -/
theorem not_isReflexive_zmod_two : Nontrivial (ZMod 2) ∧ ¬ IsReflexive ℤ (ZMod 2) := by
  refine ⟨⟨1, 0, by decide⟩, fun h ↦ ?_⟩
  have hzero : Dual.eval ℤ (ZMod 2) (1 : ZMod 2) = Dual.eval ℤ (ZMod 2) (0 : ZMod 2) := by
    ext φ
    have hadd : (1 : ZMod 2) + (1 : ZMod 2) = 0 := by decide
    have h2 : φ (1 : ZMod 2) + φ (1 : ZMod 2) = 0 := by rw [← map_add, hadd, map_zero]
    have hφ1 : φ (1 : ZMod 2) = 0 := by omega
    simp [hφ1]
  exact absurd (h.bijective_dual_eval'.injective hzero) (by decide)

/-- Witness that the converse of `Module.instIsReflexiveDual` fails: `Module.Dual ℤ (ZMod 2)` is
reflexive even though `ZMod 2` is not reflexive. -/
theorem isReflexive_dual_zmod_two : IsReflexive ℤ (Dual ℤ (ZMod 2)) where
  bijective_dual_eval' := by
    have hsub : Subsingleton (Dual ℤ (ZMod 2)) := ⟨fun φ ψ ↦ by
      ext x
      have hx : x = 0 ∨ x = 1 := by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
      have h0 : ∀ η : Dual ℤ (ZMod 2), η 1 = 0 := fun η ↦ by
        have hadd : (1 : ZMod 2) + (1 : ZMod 2) = 0 := by decide
        have h2 : η (1 : ZMod 2) + η (1 : ZMod 2) = 0 := by rw [← map_add, hadd, map_zero]
        omega
      rcases hx with rfl | rfl <;> simp [h0 φ, h0 ψ]⟩
    refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun Φ ↦ ⟨0, ?_⟩⟩
    ext φ
    rw [Subsingleton.elim φ 0, map_zero, map_zero]

end Witnesses

end IsReflexive

end Module

end
