module

public import PaperLib.AlgebraicGeometry.Grassmannian.Functoriality
public import PaperLib.AlgebraicGeometry.Grassmannian.Duality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra

import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.RankOne
import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.LinearAlgebra.Dual.Annihilator
import TauCeti.LinearAlgebra.Dual.Rank

-- Proof-only: expose `scheme` and `chartι` multicoequalizer bodies for glued descent.
import all TauCeti.AlgebraicGeometry.Grassmannian.Basic

/-!
# Grassmannian Annihilator Duality and Hyperplane Projective Identification

Let `R` be a commutative ring and let `M` be a finitely generated projective `R`-module of
constant stalk rank `n` at every prime ideal of `R`. For `k ≤ n`, this module establishes
Grassmannian annihilator duality `scheme R M k ≅ scheme R (Module.Dual R M) (n - k)` over
`Spec (.of R)`:

1. **Pointwise annihilator duality**: for any commutative `R`-algebra `A` and
   `N : G(k, A ⊗[R] M; A)`, `N.toSubmodule` has constant stalk rank `n - k`
   (`rankAtStalk_toSubmodule`), restriction `dualRestriction N` is surjective, and its kernel
   defines `dualPoint hn hk N` and the natural equivalence `dualPointEquiv hn hk`.
2. **Glued scheme duality and hyperplane specialization**: gluing `dualPoint` across affine charts
   yields `dualityHom`, `dualityIso`, and the slice isomorphism `dualityOverIso` over
   `Spec (.of R)`. At `k = n - 1` (`1 ≤ n`), composing with `rankOneIsoProj` gives
   `hyperplaneIsoProjDual` and `hyperplaneOverIsoProjDual` identifying `scheme R M (n - 1)` with
   `Proj (Sym_R (Module.Dual R M))`.
3. **Concrete `[Nontrivial]` witness over `ℤ`**: `dualPoint_fin_three_int_witness` exhibits a
   rank-`1` point on `Fin 3 → ℤ` whose dual point in `G(2, ℤ ⊗[ℤ] Module.Dual ℤ (Fin 3 → ℤ); ℤ)`
   contains `1 ⊗ₜ LinearMap.proj 0` and excludes `1 ⊗ₜ LinearMap.proj 1`.

## Main declarations

* `Module.Grassmannian.rankAtStalk_toSubmodule`, `Module.Grassmannian.dualRestriction`,
  `Module.Grassmannian.dualPoint`, `Module.Grassmannian.dualPointEquiv`,
  `Module.Grassmannian.dualityHom`, `Module.Grassmannian.dualityIso`,
  `Module.Grassmannian.dualityOverIso`, `Module.Grassmannian.hyperplaneIsoProjDual`,
  `Module.Grassmannian.hyperplaneOverIsoProjDual`,
  `Module.Grassmannian.dualPoint_fin_three_int_witness`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open scoped PaperLib.Module.Grassmannian

namespace Module.Grassmannian

/-! ### 1. Auxiliary lemmas for annihilator duality -/

section DualityAux

universe u v w
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {k : ℕ} {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

private theorem exists_isCompl_toSubmodule (N : G(k, A ⊗[R] M; A)) :
    ∃ C : Submodule A (A ⊗[R] M), IsCompl N.toSubmodule C := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.toSubmodule.mkQ LinearMap.id
    N.toSubmodule.mkQ_surjective
  let C : Submodule A (A ⊗[R] M) := LinearMap.range s
  let p : A ⊗[R] M →ₗ[A] C := s.rangeRestrict ∘ₗ N.toSubmodule.mkQ
  have hp : ∀ x : C, p x = x := by
    rintro ⟨_, q, rfl⟩; ext; change s ((N.toSubmodule.mkQ ∘ₗ s) q) = s q
    rw [hs, LinearMap.id_apply]
  have hinj : Function.Injective s :=
    Function.RightInverse.injective fun q ↦ by change (N.toSubmodule.mkQ ∘ₗ s) q = q; rw [hs]; rfl
  have hker : LinearMap.ker p = N.toSubmodule := by
    ext z; change (⟨s (N.toSubmodule.mkQ z), _⟩ : C) = 0 ↔ z ∈ N.toSubmodule
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero, ← map_zero s, hinj.eq_iff, ← LinearMap.mem_ker,
      N.toSubmodule.ker_mkQ]
  have hc : IsCompl p.ker C := (LinearMap.isCompl_of_proj hp).symm
  rw [hker] at hc; exact ⟨C, hc⟩

private theorem baseChangeEvaluation_rTensor [Algebra A B] [IsScalarTower R A B]
    (z : A ⊗[R] Module.Dual R M) (x : A ⊗[R] M) :
    TauCeti.Module.Dual.baseChangeEvaluation
        ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor (Module.Dual R M) z)
        ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x) =
      algebraMap A B (TauCeti.Module.Dual.baseChangeEvaluation z x) := by
  induction z using TensorProduct.inductionOn with
  | tmul a₁ φ =>
    induction x using TensorProduct.inductionOn with
    | tmul a₂ m =>
      simp [TauCeti.Module.Dual.baseChangeEvaluation_tmul, ← IsScalarTower.algebraMap_apply]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, LinearMap.add_apply, hz₁, hz₂]

private def rankCongr {P : Type*} [AddCommGroup P] [Module A P] {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    G(k₁, P; A) ≃ G(k₂, P; A) where
  toFun N := ⟨N.toSubmodule, N.finite_quotient, N.projective_quotient,
    fun p ↦ h ▸ N.rankAtStalk_eq p⟩
  invFun N := ⟨N.toSubmodule, N.finite_quotient, N.projective_quotient,
    fun p ↦ h.symm ▸ N.rankAtStalk_eq p⟩
  left_inv N := by ext1; rfl
  right_inv N := by ext1; rfl

end DualityAux

/-! ### 2. Pointwise Grassmannian annihilator duality -/

section DualityPoints

universe u v w
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M] {n k : ℕ}
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- When `M` is finitely generated projective over `R` of constant stalk rank `n` and `k ≤ n`,
`N.toSubmodule` has constant stalk rank `n - k` at every `q : PrimeSpectrum A`. -/
theorem rankAtStalk_toSubmodule
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n)
    (N : G(k, A ⊗[R] M; A)) (q : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) N.toSubmodule q = n - k := by
  obtain ⟨C, hC⟩ := exists_isCompl_toSubmodule N
  let e := Submodule.prodEquivOfIsCompl _ _ hC
  have hC_equiv : C ≃ₗ[A] (A ⊗[R] M) ⧸ N.toSubmodule :=
    (N.toSubmodule.quotientEquivOfIsCompl C hC).symm
  have : Module.Finite A C := .equiv hC_equiv.symm
  have : Module.Projective A C := .of_equiv hC_equiv.symm
  have hsum : Module.rankAtStalk (R := A) N.toSubmodule q + Module.rankAtStalk (R := A) C q =
      Module.rankAtStalk (R := A) (A ⊗[R] M) q := by
    have hp := congrFun (Module.rankAtStalk_prod (R := A) N.toSubmodule C) q
    rw [Module.rankAtStalk_eq_of_equiv e] at hp; exact hp.symm
  have hCq : Module.rankAtStalk (R := A) C q = k := by
    rw [congrFun (Module.rankAtStalk_eq_of_equiv hC_equiv) q, N.rankAtStalk_eq q]
  rw [hCq, Module.rankAtStalk_baseChange, hn] at hsum; omega

/-- Restriction of scalar-extended `R`-linear functionals `A ⊗[R] Module.Dual R M` to
`N.toSubmodule` for `N : G(k, A ⊗[R] M; A)`. -/
noncomputable def dualRestriction (N : G(k, A ⊗[R] M; A)) :
    A ⊗[R] Module.Dual R M →ₗ[A] Module.Dual A N.toSubmodule :=
  N.toSubmodule.dualRestrict ∘ₗ
    (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (M := M) (A := A)).toLinearMap

/-- Defining formula for `dualRestriction`. -/
theorem dualRestriction_def (N : G(k, A ⊗[R] M; A)) :
    dualRestriction N = N.toSubmodule.dualRestrict ∘ₗ
      (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (M := M) (A := A)).toLinearMap :=
  (rfl)

/-- `dualRestriction N` evaluates via `TauCeti.Module.Dual.baseChangeEvaluation`. -/
@[simp]
theorem dualRestriction_apply (N : G(k, A ⊗[R] M; A)) (z : A ⊗[R] Module.Dual R M)
    (x : N.toSubmodule) :
    dualRestriction N z x = TauCeti.Module.Dual.baseChangeEvaluation z x.1 := by
  simp [dualRestriction_def]

/-- Restriction `dualRestriction N : A ⊗[R] Module.Dual R M →ₗ[A] Module.Dual A N.toSubmodule` is
surjective because `N.toSubmodule` is a direct summand of `A ⊗[R] M`. -/
theorem dualRestriction_surjective (N : G(k, A ⊗[R] M; A)) :
    Function.Surjective (dualRestriction N) := by
  obtain ⟨C, hC⟩ := exists_isCompl_toSubmodule N
  intro ψ
  let φ : Module.Dual A (A ⊗[R] M) :=
    ((Submodule.dualAnnihilatorEquivOfIsCompl N.toSubmodule C hC).symm ψ : Module.Dual A _)
  refine ⟨(TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (M := M) (A := A)).symm φ, ?_⟩
  ext x
  rw [dualRestriction_apply, ← TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
    LinearEquiv.apply_symm_apply]
  exact (Submodule.dualAnnihilatorEquivOfIsCompl_apply N.toSubmodule C hC _ x).symm.trans
    (DFunLike.congr_fun
      ((Submodule.dualAnnihilatorEquivOfIsCompl N.toSubmodule C hC).apply_symm_apply ψ) x)

/-- Grassmannian annihilator dual point: for `M` finitely generated projective of constant stalk
rank `n` and `k ≤ n`, `dualPoint hn hk N` is the kernel of `dualRestriction N` in
`G(n - k, A ⊗[R] Module.Dual R M; A)`. -/
noncomputable def dualPoint (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n)
    (N : G(k, A ⊗[R] M; A)) : G(n - k, A ⊗[R] Module.Dual R M; A) :=
  ofSurjective (dualRestriction N) (dualRestriction_surjective N) fun q ↦ by
    rw [congrFun (TauCeti.Module.rankAtStalk_dual A N.toSubmodule) q]
    exact rankAtStalk_toSubmodule hn hk N q

/-- `z ∈ (dualPoint hn hk N).toSubmodule` iff `z` annihilates every `x ∈ N.toSubmodule`. -/
@[grind =]
theorem mem_toSubmodule_dualPoint_iff (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    (hk : k ≤ n) (N : G(k, A ⊗[R] M; A)) (z : A ⊗[R] Module.Dual R M) :
    z ∈ (dualPoint hn hk N).toSubmodule ↔
      ∀ x ∈ N.toSubmodule, TauCeti.Module.Dual.baseChangeEvaluation z x = 0 := by
  rw [dualPoint, toSubmodule_ofSurjective, LinearMap.mem_ker, LinearMap.ext_iff]
  simp only [dualRestriction_apply, LinearMap.zero_apply]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h ⟨x, hx⟩ ↦ h x hx⟩

private theorem eq_of_toSubmodule_le {C : Type*} [CommRing C] {P : Type*} [AddCommGroup P]
    [Module C P] {m : ℕ} {N₁ N₂ : G(m, P; C)} (hle : N₁.toSubmodule ≤ N₂.toSubmodule) :
    N₁ = N₂ := by
  ext1
  have hbij := Module.bijective_of_surjective_of_rankAtStalk_eq (Submodule.factor_surjective hle)
    fun q _ ↦ by rw [N₁.rankAtStalk_eq, N₂.rankAtStalk_eq]
  refine le_antisymm hle fun z hz ↦ (Submodule.Quotient.mk_eq_zero _).mp <| hbij.injective ?_
  exact ((Submodule.Quotient.mk_eq_zero _).mpr hz).trans (map_zero _).symm

/-- Annihilator duality `dualPoint hn hk` commutes with scalar extension along `f : A →ₐ[R] B`. -/
theorem map_dualPoint (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n)
    (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A)) :
    map f (dualPoint hn hk N) = dualPoint hn hk (map f N) := by
  refine eq_of_toSubmodule_le ?_
  algebraize [f.toRingHom]
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  rw [← hf, map_toAlgHom_toSubmodule, ker_baseChangeMkQ, Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, mem_toSubmodule_dualPoint_iff]
  intro w hw; rw [map_toAlgHom_toSubmodule, ker_baseChangeMkQ] at hw
  refine Submodule.span_induction (p := fun w _ ↦ TauCeti.Module.Dual.baseChangeEvaluation
      ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor (Module.Dual R M) z) w = 0)
    (fun _ hmem ↦ by
      rcases hmem with ⟨x, hx, hxw⟩
      rw [← hxw, baseChangeEvaluation_rTensor,
        (mem_toSubmodule_dualPoint_iff hn hk N z).mp hz x hx, map_zero])
    (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ hw' ↦ by simp [hw']) hw

private theorem baseChangeEvaluation_evalEquiv_symm
    (z : A ⊗[R] Module.Dual R (Module.Dual R M)) (y : A ⊗[R] Module.Dual R M) :
    TauCeti.Module.Dual.baseChangeEvaluation z y = TauCeti.Module.Dual.baseChangeEvaluation y
      (((Module.evalEquiv R M).symm.baseChange R A _ _) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ =>
    induction y using TensorProduct.inductionOn with
    | tmul b ψ =>
      simp only [TauCeti.Module.Dual.baseChangeEvaluation_tmul, LinearEquiv.baseChange_tmul,
        Module.apply_evalEquiv_symm_apply]; ring
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, LinearMap.add_apply, hz₁, hz₂]

private theorem baseChange_evalEquiv_symm_apply (x : A ⊗[R] M) :
    ((Module.evalEquiv R M).symm.baseChange R A _ _)
      (((Module.evalEquiv R M).baseChange R A M _) x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

/-- Double-duality involutivity on Grassmannian points: applying `dualPoint` twice and transporting
back along `(Module.evalEquiv R M).symm` recovers `N.toSubmodule`. -/
theorem toSubmodule_mapLinearEquiv_dualPoint_dualPoint
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n)
    (N : G(k, A ⊗[R] M; A)) :
    (mapLinearEquiv (Module.evalEquiv R M).symm
      (dualPoint (fun p ↦ by rw [congrFun (TauCeti.Module.rankAtStalk_dual R M) p, hn p])
        (Nat.sub_le n k) (dualPoint hn hk N))).toSubmodule = N.toSubmodule := by
  rw [toSubmodule_mapLinearEquiv]
  refine le_antisymm ?_ ?_
  · rintro v ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, mem_toSubmodule_dualPoint_iff] at hz
    by_contra hvN
    obtain ⟨φ, hφv, hφN⟩ := N.toSubmodule.exists_dual_map_eq_bot_of_notMem hvN
      (inferInstance : Module.Projective A ((A ⊗[R] M) ⧸ N.toSubmodule))
    let y := (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (M := M) (A := A)).symm φ
    have hyN : y ∈ (dualPoint hn hk N).toSubmodule := by
      rw [mem_toSubmodule_dualPoint_iff]; intro w hw
      rw [← TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply, LinearEquiv.apply_symm_apply]
      exact (Submodule.mem_bot A).mp (hφN ▸ ⟨w, hw, rfl⟩)
    have hzy := hz y hyN
    rw [baseChangeEvaluation_evalEquiv_symm, ← TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
      LinearEquiv.apply_symm_apply] at hzy
    exact hφv hzy
  · intro x hx; rw [Submodule.mem_map]
    refine ⟨((Module.evalEquiv R M).baseChange R A M _) x, ?_, baseChange_evalEquiv_symm_apply x⟩
    rw [mem_toSubmodule_dualPoint_iff]; intro y hy
    rw [baseChangeEvaluation_evalEquiv_symm, baseChange_evalEquiv_symm_apply]
    exact (mem_toSubmodule_dualPoint_iff hn hk N y).mp hy x hx

/-- The Grassmannian annihilator duality equivalence
`G(k, A ⊗[R] M; A) ≃ G(n - k, A ⊗[R] Module.Dual R M; A)` for `M` finitely generated projective of
constant stalk rank `n` and `k ≤ n`. -/
noncomputable def dualPointEquiv
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n) :
    G(k, A ⊗[R] M; A) ≃ G(n - k, A ⊗[R] Module.Dual R M; A) where
  toFun := dualPoint hn hk
  invFun P := rankCongr (Nat.sub_sub_self hk)
    (mapLinearEquiv (Module.evalEquiv R M).symm
      (dualPoint (fun p ↦ by rw [congrFun (TauCeti.Module.rankAtStalk_dual R M) p, hn p])
        (Nat.sub_le n k) P))
  left_inv N := ext (toSubmodule_mapLinearEquiv_dualPoint_dualPoint hn hk N)
  right_inv P := by
    have hn' : ∀ p : PrimeSpectrum R, Module.rankAtStalk (Module.Dual R M) p = n :=
      fun p ↦ by rw [congrFun (TauCeti.Module.rankAtStalk_dual R M) p, hn p]
    refine (eq_of_toSubmodule_le ?_).symm
    intro y hy; rw [mem_toSubmodule_dualPoint_iff]; intro x hx
    change x ∈ (mapLinearEquiv (Module.evalEquiv R M).symm
      (dualPoint hn' (Nat.sub_le n k) P)).toSubmodule at hx
    rw [toSubmodule_mapLinearEquiv] at hx; obtain ⟨z, hz, rfl⟩ := hx
    exact (baseChangeEvaluation_evalEquiv_symm z y).symm.trans
      ((mem_toSubmodule_dualPoint_iff hn' (Nat.sub_le n k) P z).mp hz y hy)

/-- `dualPointEquiv hn hk` evaluates on `N` as `dualPoint hn hk N`. -/
@[simp]
theorem dualPointEquiv_apply (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n)
    (N : G(k, A ⊗[R] M; A)) : dualPointEquiv hn hk N = dualPoint hn hk N := (rfl)

/-- Underlying submodule of `(dualPointEquiv hn hk).symm P`. -/
@[grind =]
theorem toSubmodule_dualPointEquiv_symm_apply
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n)
    (P : G(n - k, A ⊗[R] Module.Dual R M; A)) :
    ((dualPointEquiv hn hk).symm P).toSubmodule =
      (mapLinearEquiv (Module.evalEquiv R M).symm
        (dualPoint (fun p ↦ by rw [congrFun (TauCeti.Module.rankAtStalk_dual R M) p, hn p])
          (Nat.sub_le n k) P)).toSubmodule := (rfl)

end DualityPoints

/-! ### 3. Glued scheme duality and hyperplane specialization -/

section DualityScheme

universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M] {n k : ℕ}

private noncomputable def schemeRankCongr {P : Type u} [AddCommGroup P] [Module R P]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) : scheme R P k₁ ≅ scheme R P k₂ :=
  eqToIso (by subst h; rfl)

private theorem schemeRankCongr_hom_toSpec {P : Type u} [AddCommGroup P] [Module R P]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    (schemeRankCongr (R := R) (P := P) h).hom ≫ toSpec R P k₂ = toSpec R P k₁ := by
  subst h; simp [schemeRankCongr]

private theorem toSchemeHom_schemeRankCongr_hom {P A : Type u} [AddCommGroup P] [Module R P]
    [CommRing A] [Algebra R A] {k₁ k₂ : ℕ} (h : k₁ = k₂) (N : G(k₁, A ⊗[R] P; A)) :
    toSchemeHom N ≫ (schemeRankCongr (R := R) (P := P) h).hom = toSchemeHom (rankCongr h N) := by
  subst h; simp [schemeRankCongr, rankCongr]

private theorem overlap_duality_eq (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    (hk : k ≤ n) (x y : Fin k → M) :
    Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))) ≫
        toSchemeHom (dualPoint hn hk (chartHomEquiv R x _ (AlgHom.id R _)).1) =
      (Spec.map (CommRingCat.ofHom (transitionAlgEquiv R x y : _ →+* OverlapAlgebra R x y)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x)))) ≫
        toSchemeHom (dualPoint hn hk (chartHomEquiv R y _ (AlgHom.id R _)).1) := by
  let f₁ : ChartAlgebra R x →ₐ[R] OverlapAlgebra R x y := IsScalarTower.toAlgHom R _ _
  let f₂ : ChartAlgebra R y →ₐ[R] OverlapAlgebra R x y :=
    (transitionAlgEquiv R x y : OverlapAlgebra R y x →ₐ[R] _).comp (IsScalarTower.toAlgHom R _ _)
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))) ≫
      toSchemeHom (dualPoint hn hk (chartHomEquiv R x _ (AlgHom.id R _)).1) =
      toSchemeHom (map f₁ (dualPoint hn hk (chartHomEquiv R x _ (AlgHom.id R _)).1)) := by
    rw [toSchemeHom_map]; rfl
  have h2 : (Spec.map (CommRingCat.ofHom (transitionAlgEquiv R x y : _ →+* _)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x)))) ≫
      toSchemeHom (dualPoint hn hk (chartHomEquiv R y _ (AlgHom.id R _)).1) =
      toSchemeHom (map f₂ (dualPoint hn hk (chartHomEquiv R y _ (AlgHom.id R _)).1)) := by
    rw [toSchemeHom_map, ← Spec.map_comp]; rfl
  rw [h1, h2]; congr 1; rw [map_dualPoint, map_dualPoint]; congr 1
  rw [← chartHomEquiv_comp, ← chartHomEquiv_comp, AlgHom.comp_id, AlgHom.comp_id]
  have hf1 : (chartHomEquiv R x (OverlapAlgebra R x y) f₁).1 =
      (overlapHomEquiv R x y (OverlapAlgebra R x y) (AlgHom.id R _)).1 := by
    rw [coe_overlapHomEquiv_apply, AlgHom.id_comp]
  have hf2 : (chartHomEquiv R y (OverlapAlgebra R x y) f₂).1 =
      (overlapHomEquiv R y x (OverlapAlgebra R x y)
        ((AlgHom.id R _).comp (transitionAlgEquiv R x y : OverlapAlgebra R y x →ₐ[R] _))).1 := by
    rw [coe_overlapHomEquiv_apply, AlgHom.id_comp]
  rw [hf1, hf2, overlapHomEquiv_comp_transitionAlgEquiv]

/-- The Grassmannian annihilator duality morphism
`scheme R M k ⟶ scheme R (Module.Dual R M) (n - k)` over `Spec (.of R)` for a finitely generated
projective `R`-module `M` of constant stalk rank `n` and `k ≤ n`. -/
noncomputable def dualityHom (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    (hk : k ≤ n) : scheme R M k ⟶ scheme R (Module.Dual R M) (n - k) :=
  Multicoequalizer.desc _ _
    (fun x ↦ toSchemeHom (dualPoint hn hk (chartHomEquiv R x _ (AlgHom.id R _)).1)) fun p ↦ by
      obtain ⟨x, y⟩ := p; rw [GlueData.diagram_fst, GlueData.diagram_snd]
      exact overlap_duality_eq hn hk x y

/-- `dualityHom hn hk` commutes with the structure morphisms `toSpec` to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem dualityHom_toSpec (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n) :
    dualityHom hn hk ≫ toSpec R (Module.Dual R M) (n - k) = toSpec R M k := by
  refine scheme_hom_ext fun x ↦ ?_
  have hx : chartι R x ≫ dualityHom hn hk =
      toSchemeHom (dualPoint hn hk (chartHomEquiv R x _ (AlgHom.id R _)).1) :=
    Multicoequalizer.π_desc _ _ _ _ _
  rw [reassoc_of% hx, toSchemeHom_toSpec, chartι_toSpec]

/-- `dualityHom hn hk` intertwines classifying morphisms `toSchemeHom` with `dualPoint hn hk`. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_dualityHom {A : Type u} [CommRing A] [Algebra R A]
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n)
    (N : G(k, A ⊗[R] M; A)) :
    toSchemeHom N ≫ dualityHom hn hk = toSchemeHom (dualPoint hn hk N) := by
  let s : Set A := {a | ∃ x : Fin k → M, a ∈ chartLocus N (fun i ↦ (1 : A) ⊗ₜ[R] x i)}
  have hs : Ideal.span s = ⊤ := eq_top_iff.mpr <| (iSup_chartLocus_tmul_eq_top N).ge.trans <|
    iSup_le fun x _ ha ↦ Ideal.subset_span ⟨x, ha⟩
  refine TauCeti.AlgebraicGeometry.Spec.hom_ext_of_span_eq_top s hs fun a ↦ ?_
  obtain ⟨x, hx⟩ := a.2
  have hmem : map (IsScalarTower.toAlgHom R A (Localization.Away a.1)) N ∈
      chart (Localization.Away a.1) (fun i ↦ (1 : Localization.Away a.1) ⊗ₜ[R] x i) :=
    (map_mem_chart_iff _ N _).2 <| Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem _ hx) (IsLocalization.Away.algebraMap_isUnit a.1)
  let g := (chartHomEquiv R x (Localization.Away a.1)).symm ⟨_, hmem⟩
  have hg : Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a.1))) ≫ toSchemeHom N =
      Spec.map (CommRingCat.ofHom (g : _ →+* _)) ≫ chartι R x :=
    (specMap_comp_toSchemeHom_eq_iff N (IsScalarTower.toAlgHom R A _) x g).2 (by simp [g])
  have hchart : chartι R x ≫ dualityHom hn hk =
      toSchemeHom (dualPoint hn hk (chartHomEquiv R x _ (AlgHom.id R _)).1) :=
    Multicoequalizer.π_desc _ _ _ _ _
  rw [reassoc_of% hg, hchart, ← toSchemeHom_map, map_dualPoint, ← chartHomEquiv_comp,
    AlgHom.comp_id]
  have hga : (chartHomEquiv R x (Localization.Away a.1) g).1 =
      map (IsScalarTower.toAlgHom R A (Localization.Away a.1)) N := by simp [g]
  rw [hga, ← map_dualPoint, toSchemeHom_map]; rfl

private noncomputable def dualityInvHom
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n) :
    scheme R (Module.Dual R M) (n - k) ⟶ scheme R M k :=
  dualityHom (fun p ↦ by rw [congrFun (TauCeti.Module.rankAtStalk_dual R M) p, hn p])
      (Nat.sub_le n k) ≫
    schemeCongrHom (n - (n - k)) (Module.evalEquiv R M).symm ≫
    (schemeRankCongr (Nat.sub_sub_self hk)).hom

private theorem dualityHom_dualityInvHom
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n) :
    dualityHom hn hk ≫ dualityInvHom hn hk = 𝟙 (scheme R M k) :=
  scheme_hom_ext fun x ↦ by
    rw [Category.comp_id, ← toSchemeHom_chartHomEquiv_id x, dualityInvHom,
      toSchemeHom_dualityHom_assoc, toSchemeHom_dualityHom_assoc,
      toSchemeHom_schemeCongrHom_assoc, toSchemeHom_schemeRankCongr_hom]
    exact congrArg toSchemeHom ((dualPointEquiv hn hk).left_inv _)

private theorem dualityInvHom_dualityHom
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n) :
    dualityInvHom hn hk ≫ dualityHom hn hk = 𝟙 (scheme R (Module.Dual R M) (n - k)) :=
  scheme_hom_ext fun x ↦ by
    rw [Category.comp_id, ← toSchemeHom_chartHomEquiv_id x, dualityInvHom, Category.assoc,
      Category.assoc, toSchemeHom_dualityHom_assoc, toSchemeHom_schemeCongrHom_assoc,
      reassoc_of% toSchemeHom_schemeRankCongr_hom, toSchemeHom_dualityHom]
    exact congrArg toSchemeHom ((dualPointEquiv hn hk).right_inv _)

/-- Canonical Grassmannian annihilator duality isomorphism
`scheme R M k ≅ scheme R (Module.Dual R M) (n - k)` for a finitely generated projective `R`-module
`M` of constant stalk rank `n` and `k ≤ n`. -/
noncomputable def dualityIso (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    (hk : k ≤ n) : scheme R M k ≅ scheme R (Module.Dual R M) (n - k) where
  hom := dualityHom hn hk
  inv := dualityInvHom hn hk
  hom_inv_id := dualityHom_dualityInvHom hn hk
  inv_hom_id := dualityInvHom_dualityHom hn hk

/-- Forward morphism of `dualityIso hn hk` is `dualityHom hn hk`. -/
@[simp]
theorem dualityIso_hom (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hk : k ≤ n) :
    (dualityIso hn hk).hom = dualityHom hn hk := (rfl)

/-- `(dualityIso hn hk).inv` commutes with the structure morphisms `toSpec` to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem dualityIso_inv_toSpec (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    (hk : k ≤ n) :
    (dualityIso hn hk).inv ≫ toSpec R M k = toSpec R (Module.Dual R M) (n - k) := by
  rw [Iso.inv_comp_eq, dualityIso_hom, dualityHom_toSpec]

/-- Canonical Grassmannian annihilator duality slice isomorphism in `Over (Spec (.of R))` between
`Over.mk (toSpec R M k)` and `Over.mk (toSpec R (Module.Dual R M) (n - k))`. -/
noncomputable def dualityOverIso (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    (hk : k ≤ n) : Over.mk (toSpec R M k) ≅ Over.mk (toSpec R (Module.Dual R M) (n - k)) :=
  Over.isoMk (dualityIso hn hk) (dualityHom_toSpec hn hk)

/-- Hyperplane Grassmannian identification: when `M` is finitely generated projective over `R` of
constant stalk rank `n ≥ 1`, `scheme R M (n - 1)` is canonically isomorphic to
`Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Module.Dual R M))`. -/
noncomputable def hyperplaneIsoProjDual
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hn1 : 1 ≤ n) :
    scheme R M (n - 1) ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Module.Dual R M)) :=
  dualityIso hn (Nat.sub_le n 1) ≪≫ schemeRankCongr (by omega : n - (n - 1) = 1) ≪≫
    rankOneIsoProj R (Module.Dual R M)

/-- `(hyperplaneIsoProjDual hn hn1).hom` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem hyperplaneIsoProjDual_hom_projToSpec
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hn1 : 1 ≤ n) :
    (hyperplaneIsoProjDual hn hn1).hom ≫
      TauCeti.SymmetricAlgebra.projToSpec R (Module.Dual R M) = toSpec R M (n - 1) := by
  simp only [hyperplaneIsoProjDual, Iso.trans_hom, Category.assoc, rankOneIsoProj_hom_projToSpec]
  rw [schemeRankCongr_hom_toSpec, dualityIso_hom, dualityHom_toSpec]

/-- `(hyperplaneIsoProjDual hn hn1).inv` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem hyperplaneIsoProjDual_inv_toSpec
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hn1 : 1 ≤ n) :
    (hyperplaneIsoProjDual hn hn1).inv ≫ toSpec R M (n - 1) =
      TauCeti.SymmetricAlgebra.projToSpec R (Module.Dual R M) := by
  rw [Iso.inv_comp_eq, hyperplaneIsoProjDual_hom_projToSpec]

/-- Canonical slice isomorphism in `Over (Spec (.of R))` identifying `scheme R M (n - 1)` with
`Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Module.Dual R M))` when `1 ≤ n`. -/
noncomputable def hyperplaneOverIsoProjDual
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (hn1 : 1 ≤ n) :
    Over.mk (toSpec R M (n - 1)) ≅
      Over.mk (TauCeti.SymmetricAlgebra.projToSpec R (Module.Dual R M)) :=
  Over.isoMk (hyperplaneIsoProjDual hn hn1) (hyperplaneIsoProjDual_hom_projToSpec hn hn1)

end DualityScheme

/-! ### 4. Concrete `[Nontrivial]` witness over `ℤ` -/

section Witness

/-- Concrete nontrivial witness over `ℤ` for Grassmannian annihilator duality on `Fin 3 → ℤ`:
for the rank-`1` quotient point `N : G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ)` cut out by `v ↦ v 0`, its dual
point in `G(2, ℤ ⊗[ℤ] Module.Dual ℤ (Fin 3 → ℤ); ℤ)` contains `1 ⊗ₜ LinearMap.proj 0` (positive
witness) and excludes `1 ⊗ₜ LinearMap.proj 1` (negative witness). -/
theorem dualPoint_fin_three_int_witness :
    ∃ N : G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ),
      (1 : ℤ) ⊗ₜ[ℤ] (LinearMap.proj (0 : Fin 3) : Module.Dual ℤ (Fin 3 → ℤ)) ∈
        (dualPoint (Module.rankAtStalk_fin_fun 3) (by decide : 1 ≤ 3) N).toSubmodule ∧
      (1 : ℤ) ⊗ₜ[ℤ] (LinearMap.proj (1 : Fin 3) : Module.Dual ℤ (Fin 3 → ℤ)) ∉
        (dualPoint (Module.rankAtStalk_fin_fun 3) (by decide : 1 ≤ 3) N).toSubmodule := by
  let x : Fin 1 → (Fin 3 → ℤ) := fun _ ↦ Pi.single 0 1
  let ψ : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) := LinearMap.pi fun _ ↦ LinearMap.proj 0
  have hψ : ∀ i : Fin 1, ψ (x i) = Pi.single i 1 := fun i ↦ by
    fin_cases i; ext j; fin_cases j; simp [ψ, x]
  let N : G(1, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ) := ((chartBaseChangeEquiv ℤ ℤ x).symm ⟨ψ, hψ⟩).1
  have hker : N.toSubmodule = LinearMap.ker (ψ.liftBaseChange ℤ) :=
    toSubmodule_chartBaseChangeEquiv_symm_apply x ⟨ψ, hψ⟩
  have heval (w : ℤ ⊗[ℤ] (Fin 3 → ℤ)) :
      TauCeti.Module.Dual.baseChangeEvaluation
          ((1 : ℤ) ⊗ₜ[ℤ] (LinearMap.proj (0 : Fin 3) : Module.Dual ℤ (Fin 3 → ℤ))) w =
        ψ.liftBaseChange ℤ w 0 := by
    induction w using TensorProduct.inductionOn with
    | tmul a m => simp [ψ]
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, Pi.add_apply] at hw₁ hw₂ ⊢; rw [hw₁, hw₂]
  refine ⟨N, ?_, ?_⟩
  · rw [mem_toSubmodule_dualPoint_iff]; intro v hv; rw [hker] at hv
    exact (heval v).trans (congrFun (LinearMap.mem_ker.mp hv) 0)
  · rw [mem_toSubmodule_dualPoint_iff]; intro hall
    have he1 : (1 : ℤ) ⊗ₜ[ℤ] (Pi.single 1 1 : Fin 3 → ℤ) ∈ N.toSubmodule := by
      rw [hker]; refine LinearMap.mem_ker.mpr ?_; ext j; fin_cases j; simp [ψ]
    have hval := hall _ he1; simp at hval

end Witness

end Module.Grassmannian
