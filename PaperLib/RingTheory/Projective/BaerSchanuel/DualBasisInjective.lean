module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Injective
public import Mathlib.GroupTheory.Divisible
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finsupp.Fintype
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.Submodule.Essential
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Small.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Module.Submodule.Map

/-!
# Dual Bases, Schanuel's Lemma, Hereditary Rings, and Baer's Criterion

This module provides a unified, self-contained homological foundation for projective and
injective modules over associative rings, packaged in `namespace RingTheory.KrullPrueferHomol`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

1. **Dual Basis Family & Projective Characterization**:
   * `DualBasisFamily`, `dualBasisFamily_iff`, `dualBasisFamily_iff_exists_indexed`:
     coordinate dual-basis families for modules over a semiring.
   * `projective_iff_dualBasisFamily`, `projective_tfae`: equivalence of `Module.Projective R P`,
     lifting along arbitrary surjections, splitting of every surjection onto `P`, direct summand of
     a free module, and admitting a dual-basis family.
   * `finite_projective_iff_fin_dualBasis`: finite dual-basis characterization of finitely
     generated projective modules.

2. **Schanuel's Lemma & Inductive Syzygy Invariance**:
   * `schanuel_projectiveKernel_directSumIso`, `schanuel_exactSequence_directSumIso`:
     isomorphism `K₁ × P₂ ≃ₗ[R] K₂ × P₁` for two projective presentations of `M`.
   * `schanuel_projective_iff_of_surjective`, `schanuel_step_projective_iff`: invariance of
     projectivity across one-step and multi-step syzygy extensions.

3. **Hereditary Ring Equivalence**:
   * `hereditary_iff_forall_ideal_projective`, `hereditary_iff_submodule_free_projective`,
     `hereditary_projective_of_submodule_univ`: Kaplansky's theorem and lifting to arbitrary
     universes.
   * `hereditary_iff_quotient_injective`: Cartan–Eilenberg characterization of left hereditary
     rings via injectivity of quotients of injective modules.

4. **Baer's Criterion & Divisibility Equivalence over PIDs**:
   * `baer_injective_iff_idealExtension`, `baer_injective_iff_exists_smul_eq`:
     Baer's criterion via extensions from ideals and Baer multipliers.
   * `injective_iff_divisible_over_pid`, `injective_iff_divisibleBy_over_pid`,
     `quotient_injective_over_pid`: equivalence of injectivity and divisibility over a PID, and
     closedness of injective modules under quotients over PIDs.

5. **Injective Cogenerator & Injective Hull Embedding via `Hom_ℤ(R, ℚ/ℤ)`**:
   * `CharacterCogenerator`, `characterCogenerator_injective`, `characterCogenerator_separates`:
     the character module `Hom_ℤ(R, ℚ/ℤ)` as an injective cogenerator.
   * `exists_injective_embedding_via_characterCogenerator`,
     `exists_injective_hull_via_characterCogenerator`: canonical embedding into an injective
     product of character modules and restriction to an essential injective envelope.

6. **Concrete Non-Degenerate & Negative Examples**:
   * `rat_injective_over_int`, `rat_quotient_int_injective`, `not_injective_int_over_int`,
     `not_projective_zmod_two_over_int`, `idempotent_ideal_projective_not_free_example`.
-/

public section

namespace RingTheory.KrullPrueferHomol

universe u v w w₁ w₂ w₃ w₄

/-! ### 1. Dual Basis Family & Projective Characterization -/

/-- A left `R`-module `P` has a **dual basis family** if there exist generating elements
`x : P → P` and coordinate functionals `f : P → (P →ₗ[R] R)` with pointwise finite support
satisfying `∑ᶠ q, f q p • x q = p` for every `p : P`. -/
def DualBasisFamily (R : Type u) (P : Type v) [Semiring R] [AddCommMonoid P] [Module R P] :
    Prop :=
  ∃ (x : P → P) (f : P → (P →ₗ[R] R)),
    (∀ p : P, {q : P | f q p ≠ 0}.Finite) ∧ ∀ p : P, ∑ᶠ q, f q p • x q = p

/-- Characterization of `DualBasisFamily` via existential coordinate functionals. -/
theorem dualBasisFamily_iff (R : Type u) (P : Type v) [Semiring R] [AddCommMonoid P]
    [Module R P] :
    DualBasisFamily R P ↔
      ∃ (x : P → P) (f : P → (P →ₗ[R] R)),
        (∀ p : P, {q : P | f q p ≠ 0}.Finite) ∧ ∀ p : P, ∑ᶠ q, f q p • x q = p := by
  rfl

private theorem projective_of_dualBasis_indexed {R : Type u} {P : Type v} {ι : Type w}
    [Semiring R] [AddCommMonoid P] [Module R P]
    (x : ι → P) (f : ι → (P →ₗ[R] R))
    (hfin : ∀ p : P, {i : ι | f i p ≠ 0}.Finite)
    (hsum : ∀ p : P, ∑ᶠ i, f i p • x i = p) :
    Module.Projective R P := by
  have hcoe : ∀ (p : P) (i : ι),
      Finsupp.ofSupportFinite (fun i ↦ f i p) (hfin p) i = f i p :=
    fun p i ↦ congrFun (Finsupp.ofSupportFinite_coe (hf := hfin p)) i
  let repr : P →ₗ[R] (ι →₀ R) :=
    { toFun := fun p ↦ Finsupp.ofSupportFinite (fun i ↦ f i p) (hfin p)
      map_add' := fun p q ↦ Finsupp.ext fun i ↦ by
        rw [Finsupp.add_apply, hcoe, hcoe, hcoe, map_add]
      map_smul' := fun r p ↦ Finsupp.ext fun i ↦ by
        rw [RingHom.id_apply, Finsupp.smul_apply, hcoe, hcoe, map_smul] }
  refine Module.Projective.of_split repr (Finsupp.linearCombination R x)
    (LinearMap.ext fun p ↦ ?_)
  change (Finsupp.ofSupportFinite (fun i ↦ f i p) (hfin p)).sum (fun i r ↦ r • x i) = p
  rw [Finsupp.sum]
  have hsub : (Function.support fun i ↦ f i p • x i) ⊆
      (Finsupp.ofSupportFinite (fun i ↦ f i p) (hfin p)).support := fun i hi ↦ by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hcoe]
    exact fun h0 ↦ hi (by simp [h0])
  have hfin_eq := finsum_eq_sum_of_support_subset (fun i ↦ f i p • x i) hsub
  have hsum_eq :
      ∑ i ∈ (Finsupp.ofSupportFinite (fun i ↦ f i p) (hfin p)).support,
          (Finsupp.ofSupportFinite (fun i ↦ f i p) (hfin p)) i • x i =
        ∑ i ∈ (Finsupp.ofSupportFinite (fun i ↦ f i p) (hfin p)).support,
          f i p • x i := Finset.sum_congr rfl fun i _ ↦ by rw [hcoe]
  rw [hsum_eq, ← hfin_eq, hsum p]

private theorem dualBasisFamily_of_projective {R : Type u} {P : Type v}
    [Semiring R] [AddCommMonoid P] [Module R P] [Module.Projective R P] :
    DualBasisFamily R P := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R P›
  refine ⟨fun q ↦ q, fun q ↦ Finsupp.lapply q ∘ₗ s, fun p ↦ ?_, fun p ↦ ?_⟩
  · have hsub : {q : P | (Finsupp.lapply q ∘ₗ s) p ≠ 0} ⊆ (s p).support := fun q hq ↦ by
      simpa using hq
    exact (s p).support.finite_toSet.subset hsub
  · have hsupp : (Function.support fun q ↦ (Finsupp.lapply q ∘ₗ s) p • q) ⊆ (s p).support :=
      fun q hq ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ hq (by simp [h0])
    dsimp only
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hcomb : ∑ q ∈ (s p).support, (Finsupp.lapply q ∘ₗ s) p • q =
        Finsupp.linearCombination R id (s p) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      rfl
    rw [hcomb, hs p]

/-- A left `R`-module `P : Type v` admits a self-indexed dual basis family if and only if it
admits a dual basis family over some index type `ι : Type v`. -/
theorem dualBasisFamily_iff_exists_indexed (R : Type u) (P : Type v) [Semiring R]
    [AddCommMonoid P] [Module R P] :
    DualBasisFamily R P ↔
      ∃ (ι : Type v) (x : ι → P) (f : ι → (P →ₗ[R] R)),
        (∀ p : P, {i : ι | f i p ≠ 0}.Finite) ∧ ∀ p : P, ∑ᶠ i, f i p • x i = p := by
  constructor
  · rintro ⟨x, f, hfin, hsum⟩
    exact ⟨P, x, f, hfin, hsum⟩
  · rintro ⟨ι, x, f, hfin, hsum⟩
    have hp : Module.Projective R P := projective_of_dualBasis_indexed x f hfin hsum
    exact dualBasisFamily_of_projective

/-- A left `R`-module `P` is projective if and only if it admits a dual basis family. -/
theorem projective_iff_dualBasisFamily (R : Type u) (P : Type v) [Semiring R] [AddCommMonoid P]
    [Module R P] : Module.Projective R P ↔ DualBasisFamily R P :=
  ⟨fun _ ↦ dualBasisFamily_of_projective,
    fun ⟨x, f, hfin, hsum⟩ ↦ projective_of_dualBasis_indexed x f hfin hsum⟩

/-- Five-way equivalence for projective left `R`-modules over a ring `R`:
`Module.Projective`, lifting along surjections, splitting every surjection onto `P`, being a
direct summand of a free module, and possessing a dual basis family. -/
theorem projective_tfae (R : Type u) (P : Type v) [Ring R] [AddCommGroup P] [Module R P] :
    List.TFAE
      [Module.Projective R P,
       ∀ ⦃M N : Type max u v⦄ [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
         (f : M →ₗ[R] N) (g : P →ₗ[R] N),
         Function.Surjective f → ∃ h : P →ₗ[R] M, f ∘ₗ h = g,
       ∀ ⦃M : Type max u v⦄ [AddCommGroup M] [Module R M] (f : M →ₗ[R] P),
         Function.Surjective f → ∃ s : P →ₗ[R] M, f ∘ₗ s = LinearMap.id,
       ∃ (F : Type max u v) (_ : AddCommGroup F) (_ : Module R F) (_ : Module.Free R F)
         (i : P →ₗ[R] F) (s : F →ₗ[R] P), s ∘ₗ i = LinearMap.id,
       DualBasisFamily R P] := by
  tfae_have 1 → 2 := fun _ M N _ _ _ _ f g hf ↦
    Module.projective_lifting_property f g hf
  tfae_have 2 → 3 := fun h M _ _ f hf ↦ by
    let eP : ULift.{max u v} P ≃ₗ[R] P := ULift.moduleEquiv
    have hf' : Function.Surjective (eP.symm.toLinearMap ∘ₗ f) := eP.symm.surjective.comp hf
    obtain ⟨s', hs'⟩ := h (eP.symm.toLinearMap ∘ₗ f) eP.symm.toLinearMap hf'
    refine ⟨s', LinearMap.ext fun p ↦ eP.symm.injective ?_⟩
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hs' p
  tfae_have 3 → 4 := fun h ↦ by
    let F := ULift.{max u v} (P →₀ R)
    let eF : F ≃ₗ[R] (P →₀ R) := ULift.moduleEquiv
    let surj : F →ₗ[R] P := (Finsupp.linearCombination R id).comp eF.toLinearMap
    have hsurj : Function.Surjective surj :=
      (Finsupp.linearCombination_id_surjective R P).comp eF.surjective
    obtain ⟨i, hi⟩ := h surj hsurj
    exact ⟨F, inferInstance, inferInstance, Module.Free.of_equiv' inferInstance eF.symm,
      i, surj, hi⟩
  tfae_have 4 → 1 := fun ⟨F, _, _, _, i, s, hsi⟩ ↦
    Module.Projective.of_split i s hsi
  tfae_have 1 ↔ 5 := projective_iff_dualBasisFamily R P
  tfae_finish

/-- A left `R`-module `P` is finitely generated and projective if and only if it admits a finite
dual basis family indexed by `Fin n`. -/
theorem finite_projective_iff_fin_dualBasis (R : Type u) (P : Type v) [Ring R]
    [AddCommGroup P] [Module R P] :
    Module.Finite R P ∧ Module.Projective R P ↔
      ∃ (n : ℕ) (x : Fin n → P) (f : Fin n → (P →ₗ[R] R)),
        ∀ p : P, ∑ k : Fin n, f k p • x k = p := by
  constructor
  · rintro ⟨_, _⟩
    obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
    refine ⟨n, fun k ↦ f (Pi.single k 1), fun k ↦ (LinearMap.proj k).comp g, fun p ↦ ?_⟩
    have hsum : ∑ k : Fin n, g p k • Pi.single k (1 : R) = g p := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    calc ∑ k : Fin n, ((LinearMap.proj k).comp g) p • f (Pi.single k 1)
        = f (∑ k : Fin n, g p k • Pi.single k (1 : R)) := by
          simp [map_sum, map_smul]
      _ = f (g p) := by rw [hsum]
      _ = p := DFunLike.congr_fun hfg p
  · rintro ⟨n, x, f, hsum⟩
    let ret : (Fin n → R) →ₗ[R] P :=
      { toFun := fun c ↦ ∑ k : Fin n, c k • x k
        map_add' := fun c d ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
    have hsplit : ret.comp (LinearMap.pi f) = LinearMap.id := LinearMap.ext fun p ↦ hsum p
    have hsurj : Function.Surjective ret := fun p ↦ ⟨LinearMap.pi f p, hsum p⟩
    exact ⟨Module.Finite.of_surjective ret hsurj,
      Module.Projective.of_split (LinearMap.pi f) ret hsplit⟩

/-! ### 2. Schanuel's Lemma & Hereditary Projective-Dimension Invariance -/

/-- Pullback of `f₁ : P₁ →ₗ[R] M` and `f₂ : P₂ →ₗ[R] M` as a submodule of `P₁ × P₂`. -/
private def schanuelPullback
    {R : Type u} {M : Type v} {P₁ : Type w₁} {P₂ : Type w₂}
    [Ring R] [AddCommGroup M] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module R M] [Module R P₁] [Module R P₂]
    (f₁ : P₁ →ₗ[R] M) (f₂ : P₂ →ₗ[R] M) : Submodule R (P₁ × P₂) :=
  LinearMap.ker (f₁.comp (LinearMap.fst R P₁ P₂) - f₂.comp (LinearMap.snd R P₁ P₂))

private theorem mem_schanuelPullback
    {R : Type u} {M : Type v} {P₁ : Type w₁} {P₂ : Type w₂}
    [Ring R] [AddCommGroup M] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module R M] [Module R P₁] [Module R P₂]
    (f₁ : P₁ →ₗ[R] M) (f₂ : P₂ →ₗ[R] M) (p : P₁ × P₂) :
    p ∈ schanuelPullback f₁ f₂ ↔ f₁ p.1 = f₂ p.2 := by
  simp [schanuelPullback, sub_eq_zero]

/-- Splitting equivalence from `LinearMap.ker f₁ × P₂` onto the pullback of `f₁` and `f₂`
using a lift `s₂ : P₂ →ₗ[R] P₁` satisfying `f₁ ∘ₗ s₂ = f₂`. -/
private def schanuelLeftPullbackEquiv
    {R : Type u} {M : Type v} {P₁ : Type w₁} {P₂ : Type w₂}
    [Ring R] [AddCommGroup M] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module R M] [Module R P₁] [Module R P₂]
    (f₁ : P₁ →ₗ[R] M) (f₂ : P₂ →ₗ[R] M)
    (s₂ : P₂ →ₗ[R] P₁) (hs₂ : f₁ ∘ₗ s₂ = f₂) :
    (LinearMap.ker f₁ × P₂) ≃ₗ[R] schanuelPullback f₁ f₂ where
  toFun kp :=
    ⟨(kp.1.1 + s₂ kp.2, kp.2), by
      rw [mem_schanuelPullback, map_add, LinearMap.mem_ker.mp kp.1.2, zero_add]
      exact DFunLike.congr_fun hs₂ kp.2⟩
  invFun p :=
    ⟨⟨p.1.1 - s₂ p.1.2, by
      rw [LinearMap.mem_ker, map_sub, (mem_schanuelPullback f₁ f₂ p.1).mp p.2,
        show f₁ (s₂ p.1.2) = f₂ p.1.2 from DFunLike.congr_fun hs₂ p.1.2, sub_self]⟩,
     p.1.2⟩
  map_add' x y := by
    ext <;> simp [map_add]
    abel
  map_smul' r x := by
    ext <;> simp [map_smul, smul_add]
  left_inv x := by
    rcases x with ⟨⟨k, hk⟩, p₂⟩
    ext <;> simp
  right_inv p := by
    rcases p with ⟨⟨p₁, p₂⟩, hp⟩
    ext <;> simp

/-- **Schanuel's Lemma (Constructive Equivalence)**: explicit `R`-linear isomorphism
`LinearMap.ker f₁ × P₂ ≃ₗ[R] LinearMap.ker f₂ × P₁` for two projective modules `P₁, P₂`
surjecting onto `M`. -/
noncomputable def schanuelProjectiveKernelDirectSumIso
    {R : Type u} {M : Type v} {P₁ : Type w₁} {P₂ : Type w₂}
    [Ring R] [AddCommGroup M] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module R M] [Module R P₁] [Module R P₂]
    [Module.Projective R P₁] [Module.Projective R P₂]
    (f₁ : P₁ →ₗ[R] M) (hf₁ : Function.Surjective f₁)
    (f₂ : P₂ →ₗ[R] M) (hf₂ : Function.Surjective f₂) :
    (LinearMap.ker f₁ × P₂) ≃ₗ[R] (LinearMap.ker f₂ × P₁) := by
  classical
  let s₁ : P₁ →ₗ[R] P₂ := (Module.projective_lifting_property f₂ f₁ hf₂).choose
  have hs₁ : f₂ ∘ₗ s₁ = f₁ := (Module.projective_lifting_property f₂ f₁ hf₂).choose_spec
  let s₂ : P₂ →ₗ[R] P₁ := (Module.projective_lifting_property f₁ f₂ hf₁).choose
  have hs₂ : f₁ ∘ₗ s₂ = f₂ := (Module.projective_lifting_property f₁ f₂ hf₁).choose_spec
  let swapPull : schanuelPullback f₁ f₂ ≃ₗ[R] schanuelPullback f₂ f₁ :=
    LinearEquiv.ofSubmodules (LinearEquiv.prodComm R P₁ P₂) (schanuelPullback f₁ f₂)
      (schanuelPullback f₂ f₁) <| by
        ext ⟨p₂, p₁⟩
        simp [mem_schanuelPullback, eq_comm]
  exact (schanuelLeftPullbackEquiv f₁ f₂ s₂ hs₂).trans
    (swapPull.trans (schanuelLeftPullbackEquiv f₂ f₁ s₁ hs₁).symm)

/-- **Schanuel's Lemma (Kernel Form)**: given two projective modules `P₁, P₂` surjecting onto the
same `R`-module `M` via `f₁ : P₁ →ₗ[R] M` and `f₂ : P₂ →ₗ[R] M`, there exists an `R`-linear
isomorphism `LinearMap.ker f₁ × P₂ ≃ₗ[R] LinearMap.ker f₂ × P₁`. -/
theorem schanuel_projectiveKernel_directSumIso
    {R : Type u} {M : Type v} {P₁ : Type w₁} {P₂ : Type w₂}
    [Ring R] [AddCommGroup M] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module R M] [Module R P₁] [Module R P₂]
    [Module.Projective R P₁] [Module.Projective R P₂]
    (f₁ : P₁ →ₗ[R] M) (hf₁ : Function.Surjective f₁)
    (f₂ : P₂ →ₗ[R] M) (hf₂ : Function.Surjective f₂) :
    Nonempty ((LinearMap.ker f₁ × P₂) ≃ₗ[R] (LinearMap.ker f₂ × P₁)) :=
  ⟨schanuelProjectiveKernelDirectSumIso f₁ hf₁ f₂ hf₂⟩

/-- **Schanuel's Lemma (Exact-Sequence Form)**: given two short exact sequences
`0 → K₁ → P₁ → M → 0` and `0 → K₂ → P₂ → M → 0` with `P₁, P₂` projective, there exists an
`R`-linear isomorphism `K₁ × P₂ ≃ₗ[R] K₂ × P₁`. -/
theorem schanuel_exactSequence_directSumIso
    {R : Type u} {M : Type v} {K₁ : Type w₁} {K₂ : Type w₂} {P₁ : Type w₃} {P₂ : Type w₄}
    [Ring R] [AddCommGroup M] [AddCommGroup K₁] [AddCommGroup K₂]
    [AddCommGroup P₁] [AddCommGroup P₂]
    [Module R M] [Module R K₁] [Module R K₂] [Module R P₁] [Module R P₂]
    [Module.Projective R P₁] [Module.Projective R P₂]
    (i₁ : K₁ →ₗ[R] P₁) (hi₁ : Function.Injective i₁)
    (f₁ : P₁ →ₗ[R] M) (hf₁ : Function.Surjective f₁) (hex₁ : Function.Exact i₁ f₁)
    (i₂ : K₂ →ₗ[R] P₂) (hi₂ : Function.Injective i₂)
    (f₂ : P₂ →ₗ[R] M) (hf₂ : Function.Surjective f₂) (hex₂ : Function.Exact i₂ f₂) :
    Nonempty ((K₁ × P₂) ≃ₗ[R] (K₂ × P₁)) := by
  let e₁ : K₁ ≃ₗ[R] LinearMap.ker f₁ :=
    (LinearEquiv.ofInjective i₁ hi₁).trans (LinearEquiv.ofEq _ _ hex₁.linearMap_ker_eq.symm)
  let e₂ : K₂ ≃ₗ[R] LinearMap.ker f₂ :=
    (LinearEquiv.ofInjective i₂ hi₂).trans (LinearEquiv.ofEq _ _ hex₂.linearMap_ker_eq.symm)
  let eS := schanuelProjectiveKernelDirectSumIso f₁ hf₁ f₂ hf₂
  exact ⟨(e₁.prodCongr (LinearEquiv.refl R P₂)).trans
    (eS.trans (e₂.symm.prodCongr (LinearEquiv.refl R P₁)))⟩

/-- **Invariance of Kernel Projectivity**: if `P₁` and `P₂` are projective `R`-modules surjecting
onto `M`, then `LinearMap.ker f₁` is projective if and only if `LinearMap.ker f₂` is projective. -/
theorem schanuel_projective_iff_of_surjective
    {R : Type u} {M : Type v} {P₁ : Type w₁} {P₂ : Type w₂}
    [Ring R] [AddCommGroup M] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module R M] [Module R P₁] [Module R P₂]
    [Module.Projective R P₁] [Module.Projective R P₂]
    (f₁ : P₁ →ₗ[R] M) (hf₁ : Function.Surjective f₁)
    (f₂ : P₂ →ₗ[R] M) (hf₂ : Function.Surjective f₂) :
    Module.Projective R (LinearMap.ker f₁) ↔ Module.Projective R (LinearMap.ker f₂) := by
  let e := schanuelProjectiveKernelDirectSumIso f₁ hf₁ f₂ hf₂
  constructor
  · intro _
    have hprod : Module.Projective R (LinearMap.ker f₁ × P₂) := inferInstance
    have hprod' : Module.Projective R (LinearMap.ker f₂ × P₁) :=
      Module.Projective.of_equiv' e
    exact Module.Projective.of_split (LinearMap.inl R (LinearMap.ker f₂) P₁)
      (LinearMap.fst R (LinearMap.ker f₂) P₁) (LinearMap.ext fun _ ↦ rfl)
  · intro _
    have hprod : Module.Projective R (LinearMap.ker f₂ × P₁) := inferInstance
    have hprod' : Module.Projective R (LinearMap.ker f₁ × P₂) :=
      Module.Projective.of_equiv' e.symm
    exact Module.Projective.of_split (LinearMap.inl R (LinearMap.ker f₁) P₂)
      (LinearMap.fst R (LinearMap.ker f₁) P₂) (LinearMap.ext fun _ ↦ rfl)

/-- **Two-Step Syzygy Projective-Dimension Invariance**: given two projective presentations
`Q₁ → P₁ → M` and `Q₂ → P₂ → M` with `P₁, P₂, Q₁, Q₂` projective, the second syzygies
`LinearMap.ker g₁` and `LinearMap.ker g₂` are simultaneously projective or non-projective. -/
theorem schanuel_step_projective_iff
    {R : Type u} {M : Type v}
    {P₁ : Type w₁} {P₂ : Type w₂} {Q₁ : Type w₃} {Q₂ : Type w₄}
    [Ring R] [AddCommGroup M] [AddCommGroup P₁] [AddCommGroup P₂]
    [AddCommGroup Q₁] [AddCommGroup Q₂]
    [Module R M] [Module R P₁] [Module R P₂] [Module R Q₁] [Module R Q₂]
    [Module.Projective R P₁] [Module.Projective R P₂]
    [Module.Projective R Q₁] [Module.Projective R Q₂]
    (f₁ : P₁ →ₗ[R] M) (hf₁ : Function.Surjective f₁)
    (f₂ : P₂ →ₗ[R] M) (hf₂ : Function.Surjective f₂)
    (g₁ : Q₁ →ₗ[R] LinearMap.ker f₁) (hg₁ : Function.Surjective g₁)
    (g₂ : Q₂ →ₗ[R] LinearMap.ker f₂) (hg₂ : Function.Surjective g₂) :
    Module.Projective R (LinearMap.ker g₁) ↔ Module.Projective R (LinearMap.ker g₂) := by
  let e₁ : (LinearMap.ker f₁ × P₂) ≃ₗ[R] (LinearMap.ker f₂ × P₁) :=
    schanuelProjectiveKernelDirectSumIso f₁ hf₁ f₂ hf₂
  let g₁' : (Q₁ × P₂) →ₗ[R] (LinearMap.ker f₁ × P₂) :=
    g₁.prodMap (LinearMap.id : P₂ →ₗ[R] P₂)
  have hg₁' : Function.Surjective g₁' := fun ⟨k, p₂⟩ ↦ by
    obtain ⟨q₁, hq₁⟩ := hg₁ k
    exact ⟨(q₁, p₂), Prod.ext hq₁ rfl⟩
  let g₂' : (Q₂ × P₁) →ₗ[R] (LinearMap.ker f₁ × P₂) :=
    e₁.symm.toLinearMap ∘ₗ g₂.prodMap (LinearMap.id : P₁ →ₗ[R] P₁)
  have hg₂' : Function.Surjective g₂' := by
    refine e₁.symm.surjective.comp fun ⟨k, p₁⟩ ↦ ?_
    obtain ⟨q₂, hq₂⟩ := hg₂ k
    exact ⟨(q₂, p₁), Prod.ext hq₂ rfl⟩
  have hker₁ : LinearMap.ker g₁' ≃ₗ[R] LinearMap.ker g₁ :=
    { toFun := fun ⟨⟨q₁, _⟩, hq⟩ ↦ ⟨q₁, by
        rw [LinearMap.mem_ker] at hq ⊢
        exact congrArg Prod.fst hq⟩
      invFun := fun ⟨q₁, hq⟩ ↦ ⟨(q₁, 0), by
        rw [LinearMap.mem_ker] at hq ⊢
        exact Prod.ext hq rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨q₁, p₂⟩, hq⟩ ↦ by
        have hp₂ : p₂ = 0 := by
          rw [LinearMap.mem_ker] at hq
          exact congrArg Prod.snd hq
        subst hp₂
        rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hker₂ : LinearMap.ker g₂' ≃ₗ[R] LinearMap.ker g₂ :=
    { toFun := fun ⟨⟨q₂, p₁⟩, hq⟩ ↦ ⟨q₂, by
        rw [LinearMap.mem_ker] at hq ⊢
        have hq' : e₁.symm (g₂ q₂, p₁) = 0 := hq
        have h0 : (g₂ q₂, p₁) = (0 : LinearMap.ker f₂ × P₁) :=
          e₁.symm.injective (hq'.trans (map_zero e₁.symm).symm)
        exact congrArg Prod.fst h0⟩
      invFun := fun ⟨q₂, hq⟩ ↦ ⟨(q₂, 0), by
        rw [LinearMap.mem_ker] at hq ⊢
        change e₁.symm (g₂ q₂, 0) = 0
        rw [hq]
        exact map_zero e₁.symm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨q₂, p₁⟩, hq⟩ ↦ by
        have hp₁ : p₁ = 0 := by
          rw [LinearMap.mem_ker] at hq
          have hq' : e₁.symm (g₂ q₂, p₁) = 0 := hq
          have h0 : (g₂ q₂, p₁) = (0 : LinearMap.ker f₂ × P₁) :=
            e₁.symm.injective (hq'.trans (map_zero e₁.symm).symm)
          exact congrArg Prod.snd h0
        subst hp₁
        rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hschan := schanuel_projective_iff_of_surjective g₁' hg₁' g₂' hg₂'
  constructor
  · intro _
    have h₁ : Module.Projective R (LinearMap.ker g₁') := Module.Projective.of_equiv' hker₁.symm
    have h₂ : Module.Projective R (LinearMap.ker g₂') := hschan.mp h₁
    exact Module.Projective.of_equiv' hker₂
  · intro _
    have h₂ : Module.Projective R (LinearMap.ker g₂') := Module.Projective.of_equiv' hker₂.symm
    have h₁ : Module.Projective R (LinearMap.ker g₁') := hschan.mpr h₂
    exact Module.Projective.of_equiv' hker₁

/-! ### 3. Hereditary Ring Equivalence -/

/-- Kaplansky's transfinite well-ordering decomposition for submodules of free modules `ι →₀ R`:
when every left ideal of `R` is projective, every submodule `K ≤ (ι →₀ R)` decomposes as a direct
sum of projective left ideals and is therefore projective. -/
private theorem projective_of_submodule_finsupp {R : Type u} [Ring R]
    (hI : ∀ I : Ideal R, Module.Projective R I)
    {ι : Type v} (K : Submodule R (ι →₀ R)) : Module.Projective R K := by
  classical
  obtain ⟨instLin, instWFLT⟩ := exists_wellFoundedLT ι
  let Kle : ι → Submodule R (ι →₀ R) := fun i ↦ K ⊓ Finsupp.supported R R (Set.Iic i)
  let ev : ∀ i, Kle i →ₗ[R] R := fun i ↦ (Finsupp.lapply i).comp (Kle i).subtype
  let I : ι → Ideal R := fun i ↦ LinearMap.range (ev i)
  have hI_proj : ∀ i, Module.Projective R (I i) := fun i ↦ hI (I i)
  choose σ hσ using fun i ↦
    Module.projective_lifting_property (ev i).rangeRestrict LinearMap.id
      (LinearMap.surjective_rangeRestrict (ev i))
  let θ : ∀ i, I i →ₗ[R] K := fun i ↦ Submodule.inclusion inf_le_left ∘ₗ σ i
  have hθ_supp : ∀ (i : ι) (r : I i),
      ((θ i r : K) : ι →₀ R) ∈ Finsupp.supported R R (Set.Iic i) := fun i r ↦ (σ i r).2.2
  have hθ_eval : ∀ (i : ι) (r : I i), ((θ i r : K) : ι →₀ R) i = (r : R) := fun i r ↦
    congrArg Subtype.val (DFunLike.congr_fun (hσ i) r)
  have hθ_gt : ∀ {i j : ι} (hij : i < j) (r : I i), ((θ i r : K) : ι →₀ R) j = 0 :=
    fun hij r ↦ Finsupp.notMem_support_iff.mp fun hj ↦ (hθ_supp _ r hj).not_gt hij
  let Φ : (Π₀ i, I i) →ₗ[R] K := DFinsupp.lsum ℕ θ
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ h12
    let f : Π₀ i, I i := DFinsupp.zipWith (fun _ a b ↦ a - b) (fun _ ↦ sub_zero 0) f₁ f₂
    have hf_add : f + f₂ = f₁ := by
      ext i
      simp [f, sub_add_cancel]
    have hf : Φ f = 0 := by
      have : Φ f + Φ f₂ = 0 + Φ f₂ := by rw [← Φ.map_add, hf_add, zero_add, h12]
      exact add_right_cancel this
    have hf_eq_zero : f = 0 := by
      by_contra hf0
      obtain ⟨j₀, hj₀⟩ : ∃ j, f j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf0 (DFinsupp.ext hall)
      have hne : f.support.Nonempty := ⟨j₀, DFinsupp.mem_support_iff.mpr hj₀⟩
      let m := f.support.max' hne
      have hm_mem : m ∈ f.support := Finset.max'_mem f.support hne
      have hfm0 : f m ≠ 0 := DFinsupp.mem_support_iff.mp hm_mem
      have hsum : ∑ i ∈ f.support, θ i (f i) = 0 := by
        rwa [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum] at hf
      let lap : (ι →₀ R) →ₗ[R] R := Finsupp.lapply m
      have heval_zero : lap ((∑ i ∈ f.support, θ i (f i) : K) : ι →₀ R) = 0 := by
        rw [hsum]; rfl
      rw [Submodule.coe_sum, map_sum, ← Finset.add_sum_erase _ _ hm_mem] at heval_zero
      have herase : ∑ i ∈ f.support.erase m, lap ((θ i (f i) : K) : ι →₀ R) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have him : i < m := lt_of_le_of_ne
          (Finset.le_max' _ _ (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
        exact hθ_gt him (f i)
      rw [herase, add_zero] at heval_zero
      change ((θ m (f m) : K) : ι →₀ R) m = 0 at heval_zero
      rw [hθ_eval m (f m)] at heval_zero
      exact hfm0 (Subtype.ext heval_zero)
    rw [← hf_add, hf_eq_zero, zero_add]
  have hΦ_surj : Function.Surjective Φ := by
    have mem_range_of_le (i : ι) :
        ∀ x : K, ↑(x : ι →₀ R).support ⊆ Set.Iic i → x ∈ LinearMap.range Φ := by
      induction i using WellFoundedLT.induction with | _ i ih =>
      have lower (z : K) (hz : ↑(z : ι →₀ R).support ⊆ Set.Iic i)
          (hzi : (z : ι →₀ R) i = 0) : z ∈ LinearMap.range Φ := by
        obtain rfl | hz0 := eq_or_ne z 0
        · exact zero_mem _
        have hne : (z : ι →₀ R).support.Nonempty :=
          Finsupp.support_nonempty_iff.mpr (Submodule.coe_eq_zero.not.mpr hz0)
        refine ih _ (lt_of_le_of_ne (hz (Finset.max'_mem _ hne)) fun h ↦ ?_) z
          fun j hj ↦ Finset.le_max' _ _ hj
        exact Finsupp.mem_support_iff.mp (h ▸ Finset.max'_mem _ hne) hzi
      intro x hx
      have hx_supp : (x : ι →₀ R) ∈ Finsupp.supported R R (Set.Iic i) :=
        (Finsupp.mem_supported R (x : ι →₀ R)).mpr hx
      have hx_le : (x : ι →₀ R) ∈ Kle i := ⟨x.2, hx_supp⟩
      let r : I i := ⟨(x : ι →₀ R) i, ⟨⟨(x : ι →₀ R), hx_le⟩, rfl⟩⟩
      let d : K := θ i r
      have hd_range : d ∈ LinearMap.range Φ := ⟨DFinsupp.single i r, by simp [Φ, d]⟩
      rw [← sub_add_cancel x d]
      refine add_mem (lower (x - d) ?_ ?_) hd_range
      · exact (Finsupp.mem_supported R _).mp (sub_mem hx_supp (hθ_supp i r))
      · simp only [Submodule.coe_sub, Finsupp.coe_sub, Pi.sub_apply, d]
        rw [hθ_eval i r, sub_self]
    intro x
    obtain rfl | hx0 := eq_or_ne x 0
    · exact ⟨0, map_zero Φ⟩
    have hne : (x : ι →₀ R).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (Submodule.coe_eq_zero.not.mpr hx0)
    exact mem_range_of_le ((x : ι →₀ R).support.max' hne) x fun j hj ↦ Finset.le_max' _ _ hj
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)

private theorem projective_of_submodule_of_forall_ideal {R : Type u} [Ring R]
    (hI : ∀ I : Ideal R, Module.Projective R I)
    {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P]
    (K : Submodule R P) : Module.Projective R K := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R P›
  have : Module.Projective R (K.map s) := projective_of_submodule_finsupp hI (K.map s)
  exact Module.Projective.of_equiv (K.equivMapOfInjective s hs.injective).symm

/-- **Hereditary Ring Equivalence (Ideals)**: every submodule of every projective left
`R`-module in `Type u` is projective if and only if every left ideal `I : Ideal R` is
projective. -/
theorem hereditary_iff_forall_ideal_projective (R : Type u) [Ring R] :
    (∀ {P : Type u} [AddCommGroup P] [Module R P] [Module.Projective R P]
        (K : Submodule R P), Module.Projective R K) ↔
      ∀ I : Ideal R, Module.Projective R I :=
  ⟨fun h I ↦ h I, fun hI {_} _ _ _ K ↦ projective_of_submodule_of_forall_ideal hI K⟩

/-- **Hereditary Ring Equivalence (Free Modules)**: every submodule of every projective left
`R`-module in `Type u` is projective if and only if every submodule of every free module
`ι →₀ R` (`ι : Type u`) is projective. -/
theorem hereditary_iff_submodule_free_projective (R : Type u) [Ring R] :
    (∀ {P : Type u} [AddCommGroup P] [Module R P] [Module.Projective R P]
        (K : Submodule R P), Module.Projective R K) ↔
      ∀ {ι : Type u} (K : Submodule R (ι →₀ R)), Module.Projective R K := by
  constructor
  · intro h ι K
    exact h K
  · intro h
    rw [hereditary_iff_forall_ideal_projective]
    intro I
    let e : (PUnit.{u + 1} →₀ R) ≃ₗ[R] R :=
      { toFun := fun f ↦ f PUnit.unit
        invFun := Finsupp.single PUnit.unit
        left_inv := fun f ↦ Finsupp.ext fun x ↦ by cases x; simp
        right_inv := fun r ↦ by simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let K : Submodule R (PUnit.{u + 1} →₀ R) := Submodule.comap e.toLinearMap (I : Submodule R R)
    have : Module.Projective R K := h K
    exact Module.Projective.of_equiv' (LinearEquiv.ofSubmodule' e (I : Submodule R R))

/-- **Universe-Polymorphic Kaplansky Lifting**: if every left ideal of `R` is projective, then
every submodule `K` of any projective left `R`-module `P` in any universe `Type v` is
projective. -/
theorem hereditary_projective_of_submodule_univ (R : Type u) [Ring R]
    (hR : ∀ I : Ideal R, Module.Projective R I) {P : Type v} [AddCommGroup P] [Module R P]
    [Module.Projective R P] (K : Submodule R P) : Module.Projective R K :=
  projective_of_submodule_of_forall_ideal hR K

/-- **Cartan–Eilenberg Hereditary / Injective-Quotient Equivalence**: every left ideal of `R` is
projective if and only if every quotient `E ⧸ N` of an injective left `R`-module `E : Type u`
is injective. -/
theorem hereditary_iff_quotient_injective (R : Type u) [Ring R] :
    (∀ I : Ideal R, Module.Projective R I) ↔
      ∀ (E : Type u) [AddCommGroup E] [Module R E] [Module.Injective R E]
        (N : Submodule R E), Module.Injective R (E ⧸ N) := by
  constructor
  · intro hI E _ _ _ N
    refine Module.Baer.injective ?_
    intro I g
    have : Module.Projective R I := hI I
    obtain ⟨lift, hlift⟩ := Module.projective_lifting_property N.mkQ g N.mkQ_surjective
    have hEbaer : Module.Baer R E := Module.Baer.of_injective inferInstance
    obtain ⟨ext, hext⟩ := Module.Baer.extension_property hEbaer I.subtype I.injective_subtype lift
    refine ⟨N.mkQ ∘ₗ ext, fun x hx ↦ ?_⟩
    have h1 : ext x = lift ⟨x, hx⟩ := DFunLike.congr_fun hext ⟨x, hx⟩
    calc N.mkQ (ext x) = N.mkQ (lift ⟨x, hx⟩) := congrArg N.mkQ h1
      _ = (N.mkQ ∘ₗ lift) ⟨x, hx⟩ := rfl
      _ = g ⟨x, hx⟩ := DFunLike.congr_fun hlift ⟨x, hx⟩
  · intro hquot I
    refine Module.Projective.of_lifting_property'' fun f hf ↦ ?_
    let K : Submodule R (I →₀ R) := LinearMap.ker f
    obtain ⟨E, _, _, ιK, hιK_env⟩ := TauCeti.exists_isInjectiveEnvelope (R := R) (M := K)
    have hE_inj : Module.Injective R E := hιK_env.moduleInjective
    have hιK_inj : Function.Injective ιK := hιK_env.injective
    let hEbaer : Module.Baer R E := Module.Baer.of_injective hE_inj
    obtain ⟨α, hα⟩ := hEbaer.extension_property (M := ↥K) (N := (I →₀ R))
      K.subtype K.injective_subtype ιK
    let N : Submodule R E := LinearMap.range ιK
    have hN_inj : Module.Injective R (E ⧸ N) := hquot E N
    have hK_le_ker : K ≤ LinearMap.ker (N.mkQ ∘ₗ α) := by
      intro k hk
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨k, hk⟩, (DFunLike.congr_fun hα ⟨k, hk⟩).symm⟩
    let eqv : ((I →₀ R) ⧸ K) ≃ₗ[R] I := f.quotKerEquivOfSurjective hf
    let β : I →ₗ[R] (E ⧸ N) := (K.liftQ (N.mkQ ∘ₗ α) hK_le_ker).comp eqv.symm.toLinearMap
    have hβ_apply : ∀ x : I →₀ R, β (f x) = N.mkQ (α x) := fun x ↦ by
      change (K.liftQ (N.mkQ ∘ₗ α) hK_le_ker) (eqv.symm (f x)) = N.mkQ (α x)
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply f hf x, Submodule.liftQ_apply]
      rfl
    have hN_baer : Module.Baer R (E ⧸ N) := Module.Baer.of_injective hN_inj
    obtain ⟨γ, hγ⟩ := Module.Baer.extension_property hN_baer I.subtype I.injective_subtype β
    obtain ⟨e₀, he₀⟩ := N.mkQ_surjective (γ 1)
    let γ' : R →ₗ[R] E := LinearMap.toSpanSingleton R E e₀
    have hγ'_mkQ : N.mkQ ∘ₗ γ' = γ := LinearMap.ext_ring <| by
      change N.mkQ (γ' 1) = γ 1
      rw [LinearMap.toSpanSingleton_apply_one, he₀]
    let diff : (I →₀ R) →ₗ[R] E := α - γ' ∘ₗ I.subtype ∘ₗ f
    have hdiff_mem : ∀ x : I →₀ R, diff x ∈ N := fun x ↦ by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      have hmk : N.mkQ (diff x) = N.mkQ (α x) - (N.mkQ ∘ₗ γ') (I.subtype (f x)) := by
        simp [diff, map_sub]
      have hγx : (N.mkQ ∘ₗ γ') (I.subtype (f x)) = β (f x) := by
        rw [hγ'_mkQ]
        exact DFunLike.congr_fun hγ (f x)
      rw [hmk, hγx, hβ_apply, sub_self]
    let ret : (I →₀ R) →ₗ[R] K :=
      (LinearEquiv.ofInjective ιK hιK_inj).symm.toLinearMap ∘ₗ diff.codRestrict N hdiff_mem
    have hret_K : ∀ k : K, ret k.1 = k := fun k ↦ by
      apply hιK_inj
      have hsub :
          ιK ((LinearEquiv.ofInjective ιK hιK_inj).symm ⟨diff k.1, hdiff_mem k.1⟩) = diff k.1 :=
        LinearEquiv.ofInjective_symm_apply ιK ⟨diff k.1, hdiff_mem k.1⟩
      have hfk : f k.1 = 0 := LinearMap.mem_ker.mp k.2
      have hdiff_k : diff k.1 = ιK k := by
        simp only [diff, LinearMap.sub_apply, LinearMap.comp_apply, hfk, map_zero, sub_zero]
        exact DFunLike.congr_fun hα k
      exact hsub.trans hdiff_k
    let secFun : (I →₀ R) →ₗ[R] (I →₀ R) := LinearMap.id - K.subtype ∘ₗ ret
    have hsec_ker : K ≤ LinearMap.ker secFun := fun k hk ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        hret_K ⟨k, hk⟩, Submodule.subtype_apply, sub_self]
    let sec : I →ₗ[R] (I →₀ R) := (K.liftQ secFun hsec_ker).comp eqv.symm.toLinearMap
    refine ⟨sec, LinearMap.ext fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hf y
    change f ((K.liftQ secFun hsec_ker) (eqv.symm (f x))) = f x
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply f hf x, Submodule.liftQ_apply]
    simp only [secFun, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    have hfk : f (K.subtype (ret x)) = 0 := LinearMap.mem_ker.mp (ret x).2
    rw [hfk, sub_zero]

/-! ### 4. Baer's Criterion & Divisibility Equivalence over PIDs -/

/-- **Baer's Criterion (Ideal Extension Form)**: under `[Small.{v} R]`, a left `R`-module
`Q : Type v` is injective if and only if every `R`-linear map `g : I →ₗ[R] Q` from a left ideal
`I : Ideal R` extends to a linear map `h : R →ₗ[R] Q` satisfying `h ∘ₗ I.subtype = g`. -/
theorem baer_injective_iff_idealExtension (R : Type u) (Q : Type v) [Ring R] [AddCommGroup Q]
    [Module R Q] [Small.{v} R] :
    Module.Injective R Q ↔
      ∀ (I : Ideal R) (g : I →ₗ[R] Q), ∃ h : R →ₗ[R] Q, h ∘ₗ I.subtype = g := by
  rw [← Module.Baer.iff_injective (R := R) (Q := Q)]
  exact forall₂_congr fun I g ↦
    ⟨fun ⟨h, hh⟩ ↦ ⟨h, LinearMap.ext fun x ↦ hh x.1 x.2⟩,
      fun ⟨h, hh⟩ ↦ ⟨h, fun x hx ↦ DFunLike.congr_fun hh ⟨x, hx⟩⟩⟩

/-- **Baer's Criterion (Multiplier Form)**: under `[Small.{v} R]`, a left `R`-module
`Q : Type v` is injective if and only if every `R`-linear map `g : I →ₗ[R] Q` from a left ideal
`I : Ideal R` is represented as `g x = (x : R) • q` for some `q : Q`. -/
theorem baer_injective_iff_exists_smul_eq (R : Type u) (Q : Type v) [Ring R] [AddCommGroup Q]
    [Module R Q] [Small.{v} R] :
    Module.Injective R Q ↔
      ∀ (I : Ideal R) (g : I →ₗ[R] Q), ∃ q : Q, ∀ x : I, g x = (x : R) • q := by
  rw [baer_injective_iff_idealExtension]
  refine forall₂_congr fun I g ↦
    ⟨fun ⟨h, hh⟩ ↦ ⟨h 1, fun x ↦ ?_⟩,
      fun ⟨q, hq⟩ ↦ ⟨LinearMap.toSpanSingleton R Q q, LinearMap.ext fun x ↦ ?_⟩⟩
  · calc g x = (h ∘ₗ I.subtype) x := (DFunLike.congr_fun hh x).symm
      _ = h ((x : R) • (1 : R)) := by simp
      _ = (x : R) • h 1 := h.map_smul (x : R) 1
  · simp [LinearMap.toSpanSingleton_apply, hq x]

/-- **Injectivity vs. Divisibility over a PID**: over a commutative principal ideal domain `R`,
an `R`-module `Q : Type v` (with `[Small.{v} R]`) is injective if and only if it is divisible
by every nonzero `r : R`. -/
theorem injective_iff_divisible_over_pid (R : Type u) (Q : Type v)
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup Q] [Module R Q]
    [Small.{v} R] :
    Module.Injective R Q ↔ ∀ (r : R), r ≠ 0 → ∀ q : Q, ∃ y : Q, r • y = q := by
  rw [baer_injective_iff_exists_smul_eq]
  constructor
  · intro hbaer r hr q
    let I : Ideal R := Ideal.span {r}
    have hmul : ∀ a b : R, a * r = b * r → a = b := fun a b hab ↦
      mul_right_cancel₀ hr hab
    let g : I →ₗ[R] Q :=
      { toFun := fun x ↦ (Classical.choose (Ideal.mem_span_singleton'.mp x.2)) • q
        map_add' := fun x y ↦ by
          set cx := Classical.choose (Ideal.mem_span_singleton'.mp x.2)
          set cy := Classical.choose (Ideal.mem_span_singleton'.mp y.2)
          set cxy := Classical.choose (Ideal.mem_span_singleton'.mp (x + y).2)
          have hx : cx * r = (x : R) := Classical.choose_spec (Ideal.mem_span_singleton'.mp x.2)
          have hy : cy * r = (y : R) := Classical.choose_spec (Ideal.mem_span_singleton'.mp y.2)
          have hxy : cxy * r = (x : R) + (y : R) :=
            Classical.choose_spec (Ideal.mem_span_singleton'.mp (x + y).2)
          have hc : cxy = cx + cy := hmul _ _ (by rw [add_mul, hx, hy, hxy])
          rw [hc, add_smul]
        map_smul' := fun s x ↦ by
          set cx := Classical.choose (Ideal.mem_span_singleton'.mp x.2)
          set csx := Classical.choose (Ideal.mem_span_singleton'.mp (s • x).2)
          have hx : cx * r = (x : R) := Classical.choose_spec (Ideal.mem_span_singleton'.mp x.2)
          have hsx : csx * r = s * (x : R) :=
            Classical.choose_spec (Ideal.mem_span_singleton'.mp (s • x).2)
          have hc : csx = s * cx := hmul _ _ (by rw [mul_assoc, hx, hsx])
          rw [RingHom.id_apply, hc, mul_smul] }
    obtain ⟨y, hy⟩ := hbaer I g
    refine ⟨y, ?_⟩
    have hr_mem : r ∈ I := Ideal.mem_span_singleton_self r
    have hgr : g ⟨r, hr_mem⟩ = r • y := hy ⟨r, hr_mem⟩
    have hc1 : Classical.choose (Ideal.mem_span_singleton'.mp hr_mem) = 1 :=
      hmul _ _ <| by
        rw [one_mul]
        exact Classical.choose_spec (Ideal.mem_span_singleton'.mp hr_mem)
    have hg1 : g ⟨r, hr_mem⟩ = q := by
      change Classical.choose (Ideal.mem_span_singleton'.mp hr_mem) • q = q
      rw [hc1, one_smul]
    exact hgr.symm.trans hg1
  · intro hdiv I g
    obtain ⟨d, rfl⟩ := IsPrincipalIdealRing.principal (Ideal.span (I : Set R) |> fun _ ↦ I)
    by_cases hd : d = 0
    · subst hd
      refine ⟨0, fun x ↦ ?_⟩
      have hx0 : (x : R) = 0 := by
        simpa [Submodule.span_zero_singleton] using x.2
      rw [hx0, zero_smul]
      have hx' : x = 0 := Subtype.ext hx0
      rw [hx', map_zero]
    · have hd_mem : d ∈ Ideal.span ({d} : Set R) := Ideal.mem_span_singleton_self d
      obtain ⟨q, hq⟩ := hdiv d hd (g ⟨d, hd_mem⟩)
      refine ⟨q, fun x ↦ ?_⟩
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp x.2
      have hx_eq : x = s • ⟨d, hd_mem⟩ := Subtype.ext hs.symm
      calc g x = g (s • ⟨d, hd_mem⟩) := congrArg g hx_eq
        _ = s • g ⟨d, hd_mem⟩ := g.map_smul s _
        _ = s • (d • q) := by rw [hq]
        _ = (s * d) • q := (mul_smul s d q).symm
        _ = (x : R) • q := by rw [hs]

/-- **Injectivity vs. `DivisibleBy` over a PID**: over a commutative principal ideal domain `R`,
an `R`-module `Q : Type v` (with `[Small.{v} R]`) is injective if and only if `Q` admits a
`DivisibleBy Q R` structure. -/
theorem injective_iff_divisibleBy_over_pid (R : Type u) (Q : Type v)
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup Q] [Module R Q]
    [Small.{v} R] :
    Module.Injective R Q ↔ Nonempty (DivisibleBy Q R) := by
  rw [injective_iff_divisible_over_pid]
  constructor
  · intro hdiv
    classical
    refine ⟨{
      div := fun q r ↦ if hr : r = 0 then 0 else (hdiv r hr q).choose
      div_zero := fun q ↦ dite_eq_left rfl
      div_cancel := fun {r} q hr ↦ by
        rw [dite_eq_right hr]
        exact (hdiv r hr q).choose_spec }⟩
  · rintro ⟨hD⟩ r hr q
    exact ⟨hD.div q r, hD.div_cancel q hr⟩

/-- **Quotients of Injective Modules over a PID are Injective**: over a commutative PID `R`,
every quotient `Q ⧸ N` of an injective `R`-module `Q` is injective. -/
theorem quotient_injective_over_pid (R : Type u) (Q : Type v)
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup Q] [Module R Q]
    [Small.{v} R] [Module.Injective R Q] (N : Submodule R Q) :
    Module.Injective R (Q ⧸ N) := by
  rw [injective_iff_divisible_over_pid]
  have hQ : ∀ (r : R), r ≠ 0 → ∀ q : Q, ∃ y : Q, r • y = q :=
    (injective_iff_divisible_over_pid R Q).mp inferInstance
  intro r hr x
  obtain ⟨q, rfl⟩ := N.mkQ_surjective x
  obtain ⟨y, hy⟩ := hQ r hr q
  refine ⟨N.mkQ y, ?_⟩
  rw [← map_smul, hy]

/-! ### 5. Injective Cogenerator & Injective Hull Embedding via `Hom_ℤ(R, ℚ/ℤ)` -/

/-- **Character Module `Hom_ℤ(R, ℚ/ℤ)`**: the abelian group of additive homomorphisms from a
ring `R` into the divisible circle group `ℚ ⧸ ℤ`, equipped via `scoped` instances with its
canonical left `R`-module structure `(r • φ)(x) = φ(x * r)`. -/
def CharacterCogenerator (R : Type u) [Ring R] : Type u :=
  R →+ (ℚ ⧸ (1 : Submodule ℤ ℚ))

section CharacterCogeneratorAPI

/-- Extract the underlying additive homomorphism `R →+ (ℚ ⧸ (1 : Submodule ℤ ℚ))` from an
element of `CharacterCogenerator R`. -/
noncomputable def CharacterCogenerator.toAddMonoidHom {R : Type u} [Ring R]
    (φ : CharacterCogenerator R) : R →+ (ℚ ⧸ (1 : Submodule ℤ ℚ)) :=
  φ

/-- Wrap an additive homomorphism `R →+ (ℚ ⧸ (1 : Submodule ℤ ℚ))` as an element of
`CharacterCogenerator R`. -/
noncomputable def CharacterCogenerator.ofAddMonoidHom {R : Type u} [Ring R]
    (φ : R →+ (ℚ ⧸ (1 : Submodule ℤ ℚ))) : CharacterCogenerator R :=
  φ

/-- Converting a wrapped additive homomorphism back via `toAddMonoidHom` yields the original
homomorphism. -/
@[simp, grind =]
theorem CharacterCogenerator.toAddMonoidHom_ofAddMonoidHom {R : Type u} [Ring R]
    (φ : R →+ (ℚ ⧸ (1 : Submodule ℤ ℚ))) :
    (CharacterCogenerator.ofAddMonoidHom φ).toAddMonoidHom = φ := by
  rfl

/-- Re-wrapping `φ.toAddMonoidHom` recovers `φ`. -/
@[simp, grind =]
theorem CharacterCogenerator.ofAddMonoidHom_toAddMonoidHom {R : Type u} [Ring R]
    (φ : CharacterCogenerator R) :
    CharacterCogenerator.ofAddMonoidHom φ.toAddMonoidHom = φ := by
  rfl

/-- Extensionality for `CharacterCogenerator R` via evaluation on `R`. -/
@[ext]
theorem CharacterCogenerator.ext {R : Type u} [Ring R] {φ ψ : CharacterCogenerator R}
    (h : ∀ x : R, φ.toAddMonoidHom x = ψ.toAddMonoidHom x) : φ = ψ :=
  AddMonoidHom.ext h

/-- Scoped left `R`-scalar action `(r • φ)(x) = φ(x * r)` on `CharacterCogenerator R`. -/
noncomputable scoped instance instSMulCharacterCogenerator
    (R : Type u) [Ring R] : SMul R (CharacterCogenerator R) where
  smul r φ := CharacterCogenerator.ofAddMonoidHom
    { toFun := fun x ↦ φ.toAddMonoidHom (x * r)
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [add_mul, map_add] }

/-- Scoped `AddCommGroup` structure on `CharacterCogenerator R` inherited from
`R →+ (ℚ ⧸ (1 : Submodule ℤ ℚ))`, with `nsmul` and `zsmul` aligned definitionally with the left
`R`-action so `R = ℤ` has no `SMul ℤ` / `Module ℤ` diamond. -/
noncomputable scoped instance instAddCommGroupCharacterCogenerator
    (R : Type u) [Ring R] : AddCommGroup (CharacterCogenerator R) :=
  let base : AddCommGroup (CharacterCogenerator R) :=
    inferInstanceAs (AddCommGroup (R →+ (ℚ ⧸ (1 : Submodule ℤ ℚ))))
  { base with
    nsmul := fun n φ ↦ (n : R) • φ
    nsmul_zero := fun φ ↦ CharacterCogenerator.ext fun x ↦ by
      change φ.toAddMonoidHom (x * ((0 : ℕ) : R)) = 0
      rw [Nat.cast_zero, mul_zero, map_zero]
    nsmul_succ := fun n φ ↦ CharacterCogenerator.ext fun x ↦ by
      change φ.toAddMonoidHom (x * ((n + 1 : ℕ) : R)) =
        φ.toAddMonoidHom (x * (n : R)) + φ.toAddMonoidHom x
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, map_add]
    zsmul := fun n φ ↦ (n : R) • φ
    zsmul_zero' := fun φ ↦ CharacterCogenerator.ext fun x ↦ by
      change φ.toAddMonoidHom (x * ((0 : ℤ) : R)) = 0
      rw [Int.cast_zero, mul_zero, map_zero]
    zsmul_succ' := fun n φ ↦ CharacterCogenerator.ext fun x ↦ by
      change φ.toAddMonoidHom (x * ((Int.ofNat n.succ : ℤ) : R)) =
        φ.toAddMonoidHom (x * ((Int.ofNat n : ℤ) : R)) + φ.toAddMonoidHom x
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_natCast,
        Nat.cast_succ, mul_add, mul_one, map_add]
    zsmul_neg' := fun n φ ↦ CharacterCogenerator.ext fun x ↦ by
      change φ.toAddMonoidHom (x * ((Int.negSucc n : ℤ) : R)) =
        -φ.toAddMonoidHom (x * ((Int.ofNat n.succ : ℤ) : R))
      rw [Int.cast_negSucc, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_succ,
        mul_neg, map_neg] }

private theorem characterCogenerator_smul_def {R : Type u} [Ring R]
    (r : R) (φ : CharacterCogenerator R) (x : R) :
    (r • φ).toAddMonoidHom x = φ.toAddMonoidHom (x * r) := by
  rfl

private theorem characterCogenerator_add_def {R : Type u} [Ring R]
    (φ ψ : CharacterCogenerator R) (x : R) :
    (φ + ψ).toAddMonoidHom x = φ.toAddMonoidHom x + ψ.toAddMonoidHom x := by
  rfl

private theorem characterCogenerator_zero_def {R : Type u} [Ring R] (x : R) :
    (0 : CharacterCogenerator R).toAddMonoidHom x = 0 := by
  rfl

/-- Scoped left `R`-module structure on `CharacterCogenerator R`. -/
noncomputable scoped instance instModuleCharacterCogenerator
    (R : Type u) [Ring R] : Module R (CharacterCogenerator R) where
  one_smul φ := CharacterCogenerator.ext fun x ↦ by
    rw [characterCogenerator_smul_def, mul_one]
  mul_smul r s φ := CharacterCogenerator.ext fun x ↦ by
    rw [characterCogenerator_smul_def, characterCogenerator_smul_def,
      characterCogenerator_smul_def, mul_assoc]
  smul_zero r := CharacterCogenerator.ext fun x ↦ by
    rw [characterCogenerator_smul_def, characterCogenerator_zero_def,
      characterCogenerator_zero_def]
  smul_add r φ ψ := CharacterCogenerator.ext fun x ↦ by
    rw [characterCogenerator_smul_def, characterCogenerator_add_def,
      characterCogenerator_add_def, characterCogenerator_smul_def,
      characterCogenerator_smul_def]
  add_smul r s φ := CharacterCogenerator.ext fun x ↦ by
    rw [characterCogenerator_smul_def, characterCogenerator_add_def,
      characterCogenerator_smul_def, characterCogenerator_smul_def, mul_add, map_add]
  zero_smul φ := CharacterCogenerator.ext fun x ↦ by
    rw [characterCogenerator_smul_def, characterCogenerator_zero_def, mul_zero, map_zero]

/-- Definitional evaluation of `r • φ` on `CharacterCogenerator R`. -/
@[simp, grind =]
theorem characterCogenerator_smul_apply {R : Type u} [Ring R]
    (r : R) (φ : CharacterCogenerator R) (x : R) :
    (r • φ).toAddMonoidHom x = φ.toAddMonoidHom (x * r) := by
  rfl

/-- Definitional evaluation of `φ + ψ` on `CharacterCogenerator R`. -/
@[simp, grind =]
theorem characterCogenerator_add_apply {R : Type u} [Ring R]
    (φ ψ : CharacterCogenerator R) (x : R) :
    (φ + ψ).toAddMonoidHom x = φ.toAddMonoidHom x + ψ.toAddMonoidHom x := by
  rfl

/-- Definitional evaluation of `0 : CharacterCogenerator R`. -/
@[simp, grind =]
theorem characterCogenerator_zero_apply {R : Type u} [Ring R] (x : R) :
    (0 : CharacterCogenerator R).toAddMonoidHom x = 0 := by
  rfl

/-- Definitional evaluation of `-φ` on `CharacterCogenerator R`. -/
@[simp, grind =]
theorem characterCogenerator_neg_apply {R : Type u} [Ring R]
    (φ : CharacterCogenerator R) (x : R) :
    (-φ).toAddMonoidHom x = -φ.toAddMonoidHom x := by
  rfl

private noncomputable def characterCogeneratorEvalFun {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] (α : M →+ (ℚ ⧸ (1 : Submodule ℤ ℚ))) (m : M) :
    CharacterCogenerator R :=
  CharacterCogenerator.ofAddMonoidHom
    { toFun := fun r ↦ α (r • m)
      map_zero' := by simp
      map_add' := fun r s ↦ by rw [add_smul, map_add] }

private theorem characterCogeneratorEvalFun_apply {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] (α : M →+ (ℚ ⧸ (1 : Submodule ℤ ℚ))) (m : M) (r : R) :
    (characterCogeneratorEvalFun α m).toAddMonoidHom r = α (r • m) := by
  rfl

private noncomputable def characterCogeneratorEvalHom {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] (α : M →+ (ℚ ⧸ (1 : Submodule ℤ ℚ))) :
    M →ₗ[R] ULift.{v} (CharacterCogenerator R) where
  toFun m := ⟨characterCogeneratorEvalFun α m⟩
  map_add' m n := by
    refine congrArg ULift.up (CharacterCogenerator.ext fun r ↦ ?_)
    change (characterCogeneratorEvalFun α (m + n)).toAddMonoidHom r =
      (characterCogeneratorEvalFun α m + characterCogeneratorEvalFun α n).toAddMonoidHom r
    rw [characterCogenerator_add_apply, characterCogeneratorEvalFun_apply,
      characterCogeneratorEvalFun_apply, characterCogeneratorEvalFun_apply, smul_add, map_add]
  map_smul' r m := by
    refine congrArg ULift.up (CharacterCogenerator.ext fun x ↦ ?_)
    change (characterCogeneratorEvalFun α (r • m)).toAddMonoidHom x =
      (r • characterCogeneratorEvalFun α m).toAddMonoidHom x
    rw [characterCogenerator_smul_apply, characterCogeneratorEvalFun_apply,
      characterCogeneratorEvalFun_apply, mul_smul]

private theorem rat_quotient_int_injective_aux :
    Module.Injective ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) := by
  classical
  let _ : DivisibleBy (ℚ ⧸ (1 : Submodule ℤ ℚ)) ℤ :=
    { div := fun x n ↦ (1 : Submodule ℤ ℚ).mkQ ((n : ℚ)⁻¹ * Quotient.out x)
      div_zero := fun _ ↦ by simp
      div_cancel := fun {n} x hn ↦ by
        change n • (1 : Submodule ℤ ℚ).mkQ ((n : ℚ)⁻¹ * Quotient.out x) = x
        rw [← map_smul, zsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_mul]
        exact Submodule.Quotient.mk_out x }
  exact Module.Baer.injective (Module.Baer.of_divisible (A := ℚ ⧸ (1 : Submodule ℤ ℚ)))

/-- **Injectivity of `CharacterCogenerator R`**: for every ring `R`, `Hom_ℤ(R, ℚ/ℤ)` is an
injective left `R`-module. -/
theorem characterCogenerator_injective (R : Type u) [Ring R] :
    Module.Injective R (CharacterCogenerator R) := by
  refine Module.Baer.injective fun I g ↦ ?_
  let α : I →+ (ℚ ⧸ (1 : Submodule ℤ ℚ)) :=
    { toFun := fun x ↦ (g x).toAddMonoidHom 1
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [map_add, characterCogenerator_add_apply] }
  have hbaerZ : Module.Baer ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) :=
    Module.Baer.of_injective rat_quotient_int_injective_aux
  let inc : (I : Type u) →+ R := I.subtype.toAddMonoidHom
  obtain ⟨β, hβ⟩ := Module.Baer.extension_property_addMonoidHom hbaerZ inc I.injective_subtype α
  refine ⟨LinearMap.toSpanSingleton R (CharacterCogenerator R)
      (CharacterCogenerator.ofAddMonoidHom β),
    fun x hx ↦ CharacterCogenerator.ext fun r ↦ ?_⟩
  change (x • CharacterCogenerator.ofAddMonoidHom β).toAddMonoidHom r =
    (g ⟨x, hx⟩).toAddMonoidHom r
  rw [characterCogenerator_smul_apply, CharacterCogenerator.toAddMonoidHom_ofAddMonoidHom]
  have hgx : (g ⟨x, hx⟩).toAddMonoidHom r = α (r • ⟨x, hx⟩) := by
    have hsm : (g (r • ⟨x, hx⟩)).toAddMonoidHom 1 = (g ⟨x, hx⟩).toAddMonoidHom r := by
      rw [g.map_smul r ⟨x, hx⟩, characterCogenerator_smul_apply, one_mul]
    exact hsm.symm
  have hβx : β (r * x) = α (r • ⟨x, hx⟩) := by
    have hinc : inc (r • ⟨x, hx⟩) = r * x := rfl
    rw [← hinc]
    exact DFunLike.congr_fun hβ (r • ⟨x, hx⟩)
  exact hβx.trans hgx.symm

/-- **Separation Property of `CharacterCogenerator R`**: for any left `R`-module `M : Type v`
and any nonzero element `m : M`, there exists an `R`-linear map
`φ : M →ₗ[R] ULift.{v} (CharacterCogenerator R)` satisfying `φ m ≠ 0`. -/
theorem characterCogenerator_separates (R : Type u) [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] {m : M} (hm : m ≠ 0) :
    ∃ φ : M →ₗ[R] ULift.{v} (CharacterCogenerator R), φ m ≠ 0 := by
  classical
  let S : AddSubgroup M := AddSubgroup.zmultiples m
  have hcoeff : ∀ x : S, ∃ k : ℤ, k • m = x.1 := fun x ↦ AddSubgroup.mem_zmultiples_iff.mp x.2
  have hrat : ∃ α₀ : S →+ (ℚ ⧸ (1 : Submodule ℤ ℚ)),
      α₀ ⟨m, AddSubgroup.mem_zmultiples m⟩ ≠ 0 := by
    by_cases htor : ∀ n : ℤ, n ≠ 0 → n • m ≠ 0
    · let α₀ : S →+ (ℚ ⧸ (1 : Submodule ℤ ℚ)) :=
        { toFun := fun x ↦
            (1 : Submodule ℤ ℚ).mkQ (((Classical.choose (hcoeff x) : ℤ) : ℚ) * (1 / 2 : ℚ))
          map_zero' := by
            have hc : Classical.choose (hcoeff 0) = 0 := by
              by_contra h0
              exact htor _ h0 (Classical.choose_spec (hcoeff 0))
            change (1 : Submodule ℤ ℚ).mkQ
              (((Classical.choose (hcoeff 0) : ℤ) : ℚ) * (1 / 2 : ℚ)) = 0
            rw [hc]
            simp
          map_add' := fun x y ↦ by
            set cx := Classical.choose (hcoeff x)
            set cy := Classical.choose (hcoeff y)
            set cxy := Classical.choose (hcoeff (x + y))
            have hx : cx • m = x.1 := Classical.choose_spec (hcoeff x)
            have hy : cy • m = y.1 := Classical.choose_spec (hcoeff y)
            have hxy : cxy • m = x.1 + y.1 := Classical.choose_spec (hcoeff (x + y))
            have hc : cxy = cx + cy := by
              by_contra hne
              have hdiff : (cxy - (cx + cy)) • m = 0 := by
                rw [sub_smul, add_smul, hxy, hx, hy, sub_self]
              exact htor _ (sub_ne_zero.mpr hne) hdiff
            change (1 : Submodule ℤ ℚ).mkQ (((cxy : ℤ) : ℚ) * (1 / 2 : ℚ)) =
              (1 : Submodule ℤ ℚ).mkQ (((cx : ℤ) : ℚ) * (1 / 2 : ℚ)) +
              (1 : Submodule ℤ ℚ).mkQ (((cy : ℤ) : ℚ) * (1 / 2 : ℚ))
            rw [hc, Int.cast_add, add_mul, map_add] }
      refine ⟨α₀, fun h0 ↦ ?_⟩
      change (1 : Submodule ℤ ℚ).mkQ _ = 0 at h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.one_eq_span,
        Submodule.mem_span_singleton] at h0
      obtain ⟨z, hz⟩ := h0
      have hc1 : Classical.choose (hcoeff ⟨m, AddSubgroup.mem_zmultiples m⟩) = 1 := by
        by_contra hne
        have hdiff :
            (Classical.choose (hcoeff ⟨m, AddSubgroup.mem_zmultiples m⟩) - 1) • m = 0 := by
          rw [sub_smul, one_smul, Classical.choose_spec (hcoeff ⟨m, AddSubgroup.mem_zmultiples m⟩),
            sub_self]
        exact htor _ (sub_ne_zero.mpr hne) hdiff
      rw [hc1] at hz
      have hq : (z : ℚ) = 1 / 2 := by simpa using hz
      have hz2 : (2 : ℤ) * z = 1 := by
        have h2q : ((2 : ℤ) : ℚ) * (z : ℚ) = 1 := by rw [hq]; norm_num
        exact_mod_cast h2q
      omega
    · push Not at htor
      obtain ⟨n₀, hn₀, hn₀m⟩ := htor
      let Spos : Set ℕ := {k : ℕ | 0 < k ∧ (k : ℤ) • m = 0}
      have hSpos_ne : Spos.Nonempty := ⟨n₀.natAbs, Int.natAbs_pos.mpr hn₀, by
        rcases Int.natAbs_eq n₀ with h | h
        · rw [← h]; exact hn₀m
        · have hneg : (n₀.natAbs : ℤ) = -n₀ := by omega
          rw [hneg, neg_smul, hn₀m, neg_zero]⟩
      let d : ℕ := Nat.find hSpos_ne
      have hd_spec : 0 < d ∧ (d : ℤ) • m = 0 := Nat.find_spec hSpos_ne
      have hd1 : 1 < d := by
        by_contra hd_le
        have hd_eq : d = 1 := by omega
        have : m = 0 := by simpa [hd_eq] using hd_spec.2
        exact hm this
      have hd_dvd_of_smul : ∀ k : ℤ, k • m = 0 → (d : ℤ) ∣ k := fun k hk ↦ by
        have hrem : ((k % d).natAbs : ℤ) • m = 0 := by
          have hmod_nonneg : 0 ≤ k % d := Int.emod_nonneg k (by positivity)
          rw [Int.natAbs_of_nonneg hmod_nonneg]
          have hdecomp : k % d + (d : ℤ) * (k / d) = k := Int.emod_add_mul_ediv k d
          have hmul : ((d : ℤ) * (k / d)) • m = 0 := by
            rw [mul_comm, mul_smul, hd_spec.2, smul_zero]
          have hsum : (k % d) • m + ((d : ℤ) * (k / d)) • m = 0 := by
            rw [← add_smul, hdecomp]; exact hk
          rwa [hmul, add_zero] at hsum
        by_contra hdvd
        have hlt : (k % d).natAbs < d := by
          have h1 : k % d < d := Int.emod_lt_of_pos k (by positivity)
          have h2 : 0 ≤ k % d := Int.emod_nonneg k (by positivity)
          omega
        have hpos_rem : 0 < (k % d).natAbs := by
          by_contra h0rem
          have hrem0 : (k % d).natAbs = 0 := by omega
          have hmod0 : k % d = 0 := Int.natAbs_eq_zero.mp hrem0
          exact hdvd (Int.dvd_of_emod_eq_zero hmod0)
        exact Nat.find_min hSpos_ne hlt ⟨hpos_rem, hrem⟩
      let α₀ : S →+ (ℚ ⧸ (1 : Submodule ℤ ℚ)) :=
        { toFun := fun x ↦
            (1 : Submodule ℤ ℚ).mkQ (((Classical.choose (hcoeff x) : ℤ) : ℚ) * (d : ℚ)⁻¹)
          map_zero' := by
            have h0 : Classical.choose (hcoeff 0) • m = 0 := Classical.choose_spec (hcoeff 0)
            obtain ⟨t, ht⟩ := hd_dvd_of_smul _ h0
            change (1 : Submodule ℤ ℚ).mkQ
              (((Classical.choose (hcoeff 0) : ℤ) : ℚ) * (d : ℚ)⁻¹) = 0
            rw [ht, Int.cast_mul, Int.cast_natCast, mul_right_comm,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.one_eq_span,
              Submodule.mem_span_singleton]
            exact ⟨t, by simp⟩
          map_add' := fun x y ↦ by
            set cx := Classical.choose (hcoeff x)
            set cy := Classical.choose (hcoeff y)
            set cxy := Classical.choose (hcoeff (x + y))
            have hx : cx • m = x.1 := Classical.choose_spec (hcoeff x)
            have hy : cy • m = y.1 := Classical.choose_spec (hcoeff y)
            have hxy : cxy • m = x.1 + y.1 := Classical.choose_spec (hcoeff (x + y))
            have hdiff : (cxy - (cx + cy)) • m = 0 := by
              rw [sub_smul, add_smul, hxy, hx, hy, sub_self]
            obtain ⟨t, ht⟩ := hd_dvd_of_smul _ hdiff
            have hcxy : (cxy : ℚ) * (d : ℚ)⁻¹ =
                (cx : ℚ) * (d : ℚ)⁻¹ + (cy : ℚ) * (d : ℚ)⁻¹ + (t : ℚ) := by
              have h1 : (cxy : ℚ) = (cx : ℚ) + (cy : ℚ) + (d : ℚ) * (t : ℚ) := by
                exact_mod_cast (show cxy = cx + cy + (d : ℤ) * t by linarith)
              rw [h1]
              have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hd0]
            change (1 : Submodule ℤ ℚ).mkQ ((cxy : ℚ) * (d : ℚ)⁻¹) =
              (1 : Submodule ℤ ℚ).mkQ ((cx : ℚ) * (d : ℚ)⁻¹) +
              (1 : Submodule ℤ ℚ).mkQ ((cy : ℚ) * (d : ℚ)⁻¹)
            rw [hcxy, map_add, map_add]
            have ht0 : (1 : Submodule ℤ ℚ).mkQ (t : ℚ) = 0 := by
              rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.one_eq_span,
                Submodule.mem_span_singleton]
              exact ⟨t, by simp⟩
            rw [ht0, add_zero] }
      refine ⟨α₀, fun h0 ↦ ?_⟩
      change (1 : Submodule ℤ ℚ).mkQ _ = 0 at h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.one_eq_span,
        Submodule.mem_span_singleton] at h0
      obtain ⟨z, hz⟩ := h0
      set c1 := Classical.choose (hcoeff ⟨m, AddSubgroup.mem_zmultiples m⟩)
      have hc1 : (c1 - 1) • m = 0 := by
        rw [sub_smul, one_smul, Classical.choose_spec (hcoeff ⟨m, AddSubgroup.mem_zmultiples m⟩),
          sub_self]
      obtain ⟨t, ht⟩ := hd_dvd_of_smul _ hc1
      have hzd : (z : ℚ) * (d : ℚ) = (c1 : ℚ) := by
        have h1 : (z : ℚ) = (c1 : ℚ) * (d : ℚ)⁻¹ := by simpa using hz
        rw [h1, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), mul_one]
      have hz_int : z * (d : ℤ) = c1 := by exact_mod_cast hzd
      have h1_dvd : (d : ℤ) ∣ 1 := ⟨z - t, by linarith⟩
      have hd_le_1 : (d : ℤ) ≤ 1 := Int.le_of_dvd (by decide) h1_dvd
      omega
  obtain ⟨α₀, hα₀⟩ := hrat
  have hbaerZ : Module.Baer ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) :=
    Module.Baer.of_injective rat_quotient_int_injective_aux
  obtain ⟨α, hα⟩ := Module.Baer.extension_property_addMonoidHom hbaerZ S.subtype
    Subtype.coe_injective α₀
  refine ⟨characterCogeneratorEvalHom α, fun h0 ↦ hα₀ ?_⟩
  have h1 : α m = 0 := by
    have hdown : (characterCogeneratorEvalHom α m).down = 0 := congrArg ULift.down h0
    have heval : (characterCogeneratorEvalHom α m).down.toAddMonoidHom (1 : R) =
        (0 : CharacterCogenerator R).toAddMonoidHom (1 : R) :=
      congrArg (fun f : CharacterCogenerator R ↦ f.toAddMonoidHom (1 : R)) hdown
    rw [characterCogenerator_zero_apply] at heval
    have hlhs : (characterCogeneratorEvalHom α m).down.toAddMonoidHom (1 : R) = α ((1 : R) • m) :=
      characterCogeneratorEvalFun_apply α m (1 : R)
    rw [hlhs, one_smul] at heval
    exact heval
  have hsub : α (S.subtype ⟨m, AddSubgroup.mem_zmultiples m⟩) =
      α₀ ⟨m, AddSubgroup.mem_zmultiples m⟩ := DFunLike.congr_fun hα ⟨m, _⟩
  exact hsub.symm.trans h1

/-- **Injective Embedding via `CharacterCogenerator R`**: every left `R`-module `M : Type v`
embeds `R`-linearly into an injective left `R`-module `E : Type max u v` constructed as a
product of copies of `ULift (CharacterCogenerator R)` that separates points of every
`R`-module in `Type max u v`. -/
theorem exists_injective_embedding_via_characterCogenerator (R : Type u) [Ring R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (E : Type max u v) (_ : AddCommGroup E) (_ : Module R E) (ι : M →ₗ[R] E),
      Module.Injective R E ∧ Function.Injective ι ∧
        ∀ {N : Type max u v} [AddCommGroup N] [Module R N] {x : N},
          x ≠ 0 → ∃ ψ : N →ₗ[R] E, ψ x ≠ 0 := by
  let C := ULift.{max u v} (CharacterCogenerator R)
  have hC_inj : Module.Injective R C :=
    Module.ulift_injective_of_injective R (characterCogenerator_injective R)
  let Φ := M →ₗ[R] C
  let E := Φ → C
  have hE_inj : Module.Injective R E := Module.Injective.pi R (fun _ : Φ ↦ C)
  let ι : M →ₗ[R] E := LinearMap.pi fun φ : Φ ↦ φ
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    by_contra hm0
    obtain ⟨φ₀, hφ₀⟩ := characterCogenerator_separates R hm0
    let φ : M →ₗ[R] C :=
      { toFun := fun x ↦ ULift.up (φ₀ x).down
        map_add' := fun x y ↦ congrArg ULift.up (congrArg ULift.down (map_add φ₀ x y))
        map_smul' := fun r x ↦ congrArg ULift.up (congrArg ULift.down (map_smul φ₀ r x)) }
    have h0 : φ m = 0 := by
      have hpt : ι m φ = (0 : E) φ := congrFun hm φ
      change φ m = 0 at hpt
      exact hpt
    have h0' : (φ m).down = (0 : C).down := congrArg ULift.down h0
    exact hφ₀ (ULift.ext h0')
  refine ⟨E, inferInstance, inferInstance, ι, hE_inj, hι_inj, ?_⟩
  intro N _ _ x hx
  obtain ⟨ψ₀, hψ₀⟩ := characterCogenerator_separates R hx
  let i₀ : Φ := 0
  let ψ : N →ₗ[R] E := LinearMap.pi fun _ : Φ ↦ ψ₀
  refine ⟨ψ, fun h0 ↦ hψ₀ ?_⟩
  exact congrFun h0 i₀

/-- **Injective Hull Embedding via `CharacterCogenerator R`**: restricting the canonical
character-cogenerator embedding to a maximal essential extension yields an injective envelope
`ι : M →ₗ[R] E` of `M`. -/
theorem exists_injective_hull_via_characterCogenerator (R : Type u) [Ring R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (E : Type max u v) (_ : AddCommGroup E) (_ : Module R E) (ι : M →ₗ[R] E),
      Module.Injective R E ∧ Function.Injective ι ∧
        ∀ K : Submodule R E, K ≠ ⊥ → (K ⊓ LinearMap.range ι) ≠ ⊥ := by
  obtain ⟨E₀, _, _, ι₀, hE₀_inj, hι₀_inj, _⟩ :=
    exists_injective_embedding_via_characterCogenerator R M
  have hE₀ : Module.Injective R E₀ := hE₀_inj
  obtain ⟨P, hP, hEnv⟩ := LinearMap.exists_isInjectiveEnvelope_submodule ι₀ hι₀_inj
  refine ⟨P, inferInstance, inferInstance, ι₀.codRestrict P fun x ↦ hP ⟨x, rfl⟩,
    hEnv.moduleInjective, hEnv.injective, fun K hK ↦ ?_⟩
  intro hdisj
  have hess : TauCeti.IsEssential (LinearMap.range (ι₀.codRestrict P fun x ↦ hP ⟨x, rfl⟩)) :=
    hEnv.isEssential_range
  have hbot : K = ⊥ :=
    (TauCeti.isEssential_iff.mp hess) K (by rw [inf_comm]; exact hdisj)
  exact hK hbot

end CharacterCogeneratorAPI

/-! ### 6. Concrete Non-Degenerate & Negative Examples -/

/-- `ℚ` is an injective `ℤ`-module. -/
theorem rat_injective_over_int : Module.Injective ℤ ℚ :=
  Module.Baer.injective (Module.Baer.of_divisible (A := ℚ))

/-- `ℚ ⧸ ℤ` (`ℚ ⧸ (1 : Submodule ℤ ℚ)`) is an injective `ℤ`-module. -/
theorem rat_quotient_int_injective : Module.Injective ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) :=
  rat_quotient_int_injective_aux

/-- `ℤ` is not an injective `ℤ`-module. -/
theorem not_injective_int_over_int : ¬ Module.Injective ℤ ℤ := by
  intro hinj
  rw [baer_injective_iff_exists_smul_eq] at hinj
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let α : I →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ Classical.choose (Ideal.mem_span_singleton'.mp x.2)
      map_add' := fun x y ↦ mul_right_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) <| by
        rw [add_mul, (Ideal.mem_span_singleton'.mp x.2).choose_spec,
          (Ideal.mem_span_singleton'.mp y.2).choose_spec,
          (Ideal.mem_span_singleton'.mp (x + y).2).choose_spec]
        rfl
      map_smul' := fun r x ↦ mul_right_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) <| by
        rw [RingHom.id_apply, smul_eq_mul, mul_assoc,
          (Ideal.mem_span_singleton'.mp x.2).choose_spec,
          (Ideal.mem_span_singleton'.mp (r • x).2).choose_spec]
        rfl }
  obtain ⟨σ, hσ⟩ := hinj I α
  have h2mem : (2 : ℤ) ∈ I := Ideal.mem_span_singleton_self 2
  have hc1 : Classical.choose (Ideal.mem_span_singleton'.mp h2mem) = 1 :=
    mul_right_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) <|
      (Ideal.mem_span_singleton'.mp h2mem).choose_spec.trans (one_mul 2).symm
  have h2 : α ⟨2, h2mem⟩ = (2 : ℤ) • σ := hσ ⟨2, h2mem⟩
  change Classical.choose (Ideal.mem_span_singleton'.mp h2mem) = (2 : ℤ) • σ at h2
  rw [hc1, smul_eq_mul] at h2
  omega

/-- `ZMod 2` is not a projective `ℤ`-module. -/
theorem not_projective_zmod_two_over_int : ¬ Module.Projective ℤ (ZMod 2) := by
  intro hp
  let q : ℤ →ₗ[ℤ] ZMod 2 := LinearMap.toSpanSingleton ℤ (ZMod 2) 1
  have hq : Function.Surjective q := fun x ↦ ⟨(x.val : ℤ), by
    change (x.val : ℤ) • (1 : ZMod 2) = x
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  have h2 : (2 : ℤ) • s 1 = 0 := by
    rw [← map_smul]
    have h2z : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [h2z, map_zero]
  have hs0 : s 1 = 0 := by simpa [zsmul_eq_mul] using h2
  have h1 : q (s 1) = 1 := DFunLike.congr_fun hs 1
  rw [hs0, map_zero] at h1
  exact zero_ne_one h1

/-- Over `ℚ × ℚ`, the principal ideal `Ideal.span {((1 : ℚ), (0 : ℚ))}` is projective but not
free. -/
theorem idempotent_ideal_projective_not_free_example :
    Module.Projective (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) ∧
      ¬ Module.Free (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}) := by
  let e : ℚ × ℚ := (1, 0)
  let I : Ideal (ℚ × ℚ) := Ideal.span {e}
  have he_mem : e ∈ I := Ideal.subset_span rfl
  have hee : e * e = e := by ext <;> simp [e]
  have hmem_mul : ∀ x : I, x.1 * e = x.1 := fun x ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp x.2
    rw [hc, mul_comm e c, mul_assoc, hee]
  constructor
  · let r : (ℚ × ℚ) →ₗ[ℚ × ℚ] I :=
      { toFun := fun a ↦ ⟨a * e, Ideal.mul_mem_left I a he_mem⟩
        map_add' := fun a b ↦ Subtype.ext (add_mul a b e)
        map_smul' := fun c a ↦ Subtype.ext (mul_assoc c a e) }
    refine Module.Projective.of_split I.subtype r (LinearMap.ext fun x ↦ ?_)
    exact Subtype.ext (hmem_mul x)
  · intro hfree
    let b := Module.Free.chooseBasis (ℚ × ℚ) I
    let x₀ : I := ⟨e, he_mem⟩
    have hx₀ : x₀ ≠ 0 := fun h ↦ by
      have h1 : (1 : ℚ) = 0 := congrArg (fun y : I ↦ y.1.1) h
      exact one_ne_zero h1
    have hrep : b.repr x₀ ≠ 0 := fun h ↦ hx₀ (b.repr.injective (h.trans (map_zero b.repr).symm))
    obtain ⟨i₀, _⟩ := Finsupp.support_nonempty_iff.mpr hrep
    let a : ℚ × ℚ := (0, 1)
    have hae : a * e = 0 := by ext <;> simp [a, e]
    have ha_smul : a • b i₀ = 0 := Subtype.ext <| by
      change a * (b i₀).1 = 0
      calc a * (b i₀).1 = a * ((b i₀).1 * e) := by rw [hmem_mul (b i₀)]
        _ = (b i₀).1 * (a * e) := by rw [← mul_assoc, mul_comm a (b i₀).1, mul_assoc]
        _ = 0 := by rw [hae, mul_zero]
    have hcoeff : b.repr (a • b i₀) i₀ = a := by
      rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rw [ha_smul, map_zero, Finsupp.zero_apply] at hcoeff
    have h01 : (0 : ℚ) = 1 := congrArg Prod.snd hcoeff
    exact zero_ne_one h01

end RingTheory.KrullPrueferHomol
