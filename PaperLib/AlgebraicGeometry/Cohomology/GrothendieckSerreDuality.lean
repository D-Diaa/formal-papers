module

public import PaperLib.AlgebraicGeometry.Cohomology.Acyclicity
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano

import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective
import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProof
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Grothendieck–Serre Duality for Smooth Projective Schemes

For a smooth projective scheme `X` of relative dimension `d` over a field `k` with canonical
invertible sheaf `ω_{X/k} := det(Ω^1_{X/k})` (`AlgebraicGeometry.canonicalSheaf k X`) and any
finite locally free sheaf `E : FiniteLocallyFreeSheaf X`, Grothendieck–Serre duality asserts that
`H^q(X, E) ≃ₗ[k] Module.Dual k (H^{d - q}(X, E^∨ ⊗ ω_{X/k}))` for all `0 ≤ q ≤ d`, and
`H^q(X, E) = 0` for all `q > d`.

This module develops:

1. **Under standard Lean axioms, algebraic foundations and finite affine duality**:
   alternating-sum Serre reflection
   identities (`alternatingSum_serre_reflection`, `alternatingSum_eq_zero_of_odd_self_dual`), the
   finite affine duality adjunction `f_* ⊣ f^!` (`ModuleCat.restrictCoextendScalarsAdj`), the
   conductor ideal `c_{B/A} = Ann_A(B/A)` of a ring extension `A → B`, and the birational
   conductor–Hom equivalence `c_{B/A} ≃ₗ[A] (B →ₗ[A] A)` together with its `B`-linear upper-shriek
   identification `f^!(A) ≃ₗ[B] c_{B/A} · B = conductor A (1 : B)`.
2. **Under standard Lean axioms, geometric base cases**: complete proofs of Grothendieck–Serre
   duality for arbitrary
   finite locally free sheaves on `Spec k` (`d = 0`), for all twisting sheaves `𝒪(m)` on `ℙ¹_k`
   (`d = 1`, with `canonicalSheaf k (projectiveLine k)` explicitly), and for all twisting sheaves
   `𝒪(m)` on `ℙ^{n+1}_k` (`d = n + 1`, all `n : ℕ` and `m : ℤ`).
3. **Under standard Lean axioms, hypothesis-sharpness counterexamples**: sharp failures when
   projectivity/properness is
   dropped (`X = 𝔸¹_ℚ`, `d = 1`, `E = 𝒪_{𝔸¹_ℚ}`) and when the canonical sheaf twist `ω_{X/k}` is
   omitted (`X = ℙ¹_ℚ`, `d = 1`, `𝒪_{ℙ¹_ℚ}` without `ω_{ℙ¹_ℚ / ℚ}`).
4. **Canonical `megatheorem` (`serre_duality_smooth_projective`)**: Grothendieck–Serre duality for
   finite locally free sheaves on smooth projective `k`-schemes of relative dimension `d`
   (Serre 1955; Grothendieck; Hartshorne, *Algebraic Geometry*, III.7.6 & III.7.12).
5. **Standard `@[megatheorem_corollary]` consequences**: linear equivalence and amplitude bounds,
   Euler-characteristic stabilization, specializations to invertible sheaves, `𝒪_X`, and `ω_{X/k}`,
   dimension equalities `h^q(X, E) = h^{d-q}(X, E^∨ ⊗ ω)`,
   `h^d(X, ω) = h^0(X, 𝒪)` and `h^0(X, ω) = h^d(X, 𝒪)`, vanishing/nontriviality equivalences,
   Euler-characteristic reflection `χ(E) = (-1)^d χ(E^∨ ⊗ ω)`, Calabi–Yau odd-dimensional vanishing
   `χ(X, 𝒪_X) = 0`, curve (`d = 1`) specializations, and the Serre-duality equivalence between
   positive Kodaira vanishing for `ω ⊗ L` and dual Kodaira vanishing for `L^∨`.

## Main declarations

* `AlgebraicGeometry.alternatingSum_serre_reflection`,
  `AlgebraicGeometry.alternatingSum_eq_zero_of_odd_self_dual`,
  `AlgebraicGeometry.extensionConductorIdeal`,
  `AlgebraicGeometry.extensionConductorIdeal_self`,
  `AlgebraicGeometry.extensionConductorIdeal_int_rat_eq_bot`,
  `AlgebraicGeometry.extensionConductorToHom`,
  `AlgebraicGeometry.extensionConductorEquivHom`,
  `AlgebraicGeometry.finiteAffineDualityAdjunction`,
  `AlgebraicGeometry.coextendScalarsRingEquivConductor`,
  `AlgebraicGeometry.coextendScalarsRingEquivUpperConductor`.
* `AlgebraicGeometry.serre_duality_spec_field`,
  `AlgebraicGeometry.serre_duality_projectiveLine_twistingSheaf`,
  `AlgebraicGeometry.serre_duality_projectiveSpace_twistingSheaf`.
* `AlgebraicGeometry.affineLine_rat_serre_duality_sharpness_witness`,
  `AlgebraicGeometry.projectiveLine_rat_without_canonicalSheaf_sharpness_witness`.
* `AlgebraicGeometry.serre_duality_smooth_projective` (`megatheorem`).
* `AlgebraicGeometry.serre_duality_amplitude_finrank_and_vanishing`,
  `AlgebraicGeometry.serre_duality_invertible_structure_and_canonical`,
  `AlgebraicGeometry.serre_duality_curve_canonicalSheaf`,
  `AlgebraicGeometry.kodaira_vanishing_iff_dual_via_serre_duality`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

universe u

namespace AlgebraicGeometry

/-! ### 1. standard Lean axioms Algebraic Foundations & Finite Affine Duality Base Case -/

section AlgebraicFoundations

/-- **Alternating-sum Serre reflection**: if `f, g : ℕ → ℤ` satisfy `f q = g (d - q)` for all
`q ≤ d`, then `∑_{q = 0}^d (-1)^q f(q) = (-1)^d ∑_{q = 0}^d (-1)^q g(q)`. -/
theorem alternatingSum_serre_reflection (d : ℕ) (f g : ℕ → ℤ)
    (hfg : ∀ q ≤ d, f q = g (d - q)) :
    ∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q * f q =
      (-1 : ℤ) ^ d * ∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q * g q := by
  rw [← Finset.sum_range_reflect (fun q ↦ (-1 : ℤ) ^ q * g q) (d + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqd : q ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [Nat.succ_sub_succ, Nat.sub_zero, hfg q hqd, ← mul_assoc, ← pow_add]
  have hsign : (-1 : ℤ) ^ (d + (d - q)) = (-1 : ℤ) ^ q := by
    have hpar : d + (d - q) = 2 * (d - q) + q := by omega
    rw [hpar, pow_add, pow_mul]
    norm_num
  rw [hsign]

/-- **Odd-dimensional self-dual vanishing**: if `d` is odd and `f : ℕ → ℤ` satisfies
`f q = f (d - q)` for all `q ≤ d`, then `∑_{q = 0}^d (-1)^q f(q) = 0`. -/
theorem alternatingSum_eq_zero_of_odd_self_dual {d : ℕ} (hd : Odd d) (f : ℕ → ℤ)
    (hf : ∀ q ≤ d, f q = f (d - q)) :
    ∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q * f q = 0 := by
  have h := alternatingSum_serre_reflection d f f hf
  rw [hd.neg_one_pow] at h
  omega

section FiniteAffineDuality

/-- The conductor ideal `c_{B/A} = Ann_A(B / A)` of a commutative ring extension `A → B`. -/
@[expose]
def extensionConductorIdeal (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] : Ideal A :=
  Module.annihilator A (B ⧸ LinearMap.range (Algebra.linearMap A B))

/-- Unfolding identity for `extensionConductorIdeal`. -/
theorem extensionConductorIdeal_def (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    extensionConductorIdeal A B =
      Module.annihilator A (B ⧸ LinearMap.range (Algebra.linearMap A B)) :=
  rfl

/-- Membership characterization for `extensionConductorIdeal`: `a ∈ c_{B/A}` if and only if
`a • x ∈ range(A → B)` for every `x : B`. -/
@[grind =]
theorem mem_extensionConductorIdeal_iff (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    (a : A) :
    a ∈ extensionConductorIdeal A B ↔
      ∀ x : B, a • x ∈ LinearMap.range (Algebra.linearMap A B) := by
  rw [extensionConductorIdeal_def, Submodule.annihilator_quotient, Submodule.mem_colon]
  simp

/-- Positive witness: for the identity ring extension `A → A`, the conductor ideal is `⊤`. -/
theorem extensionConductorIdeal_self (A : Type*) [CommRing A] :
    extensionConductorIdeal A A = ⊤ :=
  eq_top_iff.mpr fun a _ ↦ (mem_extensionConductorIdeal_iff A A a).mpr fun x ↦ ⟨a * x, by simp⟩

/-- Negative witness on `[Nontrivial]` rings `ℤ → ℚ`: no nonzero integer lies in the conductor of
`ℤ → ℚ`, so `extensionConductorIdeal ℤ ℚ = ⊥`. -/
theorem extensionConductorIdeal_int_rat_eq_bot :
    extensionConductorIdeal ℤ ℚ = ⊥ := by
  ext a
  rw [mem_extensionConductorIdeal_iff, Ideal.mem_bot]
  constructor
  · intro ha
    by_contra ha0
    obtain ⟨n, hn⟩ := ha ((2 * (a : ℚ))⁻¹)
    have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
      have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
      have hn' : (n : ℚ) = (a : ℚ) * (2 * (a : ℚ))⁻¹ := by
        simpa [Algebra.linearMap_apply, zsmul_eq_mul] using hn
      rw [hn']
      field_simp
    have h2Z : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega
  · rintro rfl x
    exact ⟨0, by simp⟩

/-- If `B` embeds faithfully into a localization `K = M⁻¹ A` of `A`, then every `A`-linear map
`f : B →ₗ[A] A` satisfies `algebraMap A B (f x) = f 1 • x` for all `x : B`. -/
theorem algebraMap_apply_eq_smul_of_isLocalization (A : Type*) [CommRing A] {B : Type*}
    [CommRing B] [Algebra A B] (M : Submonoid A) (K : Type*) [CommRing K] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [IsLocalization M K] [FaithfulSMul B K]
    (f : B →ₗ[A] A) (x : B) :
    algebraMap A B (f x) = f 1 • x := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M (algebraMap B K x)
  have hsB : (s : A) • x = a • (1 : B) := by
    apply FaithfulSMul.algebraMap_injective B K
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, map_mul,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, mul_comm, hs]
  have hfEq : (s : A) * f x = a * f 1 := by
    simpa [smul_eq_mul] using congr_arg f hsB
  apply FaithfulSMul.algebraMap_injective B K
  apply (IsLocalization.map_units K s).mul_left_cancel
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]
  calc algebraMap A K (s : A) * algebraMap A K (f x)
      = algebraMap A K ((s : A) * f x) := (map_mul _ _ _).symm
    _ = algebraMap A K (a * f 1) := by rw [hfEq]
    _ = algebraMap A K a * algebraMap A K (f 1) := map_mul _ _ _
    _ = (algebraMap B K x * algebraMap A K (s : A)) * algebraMap A K (f 1) := by rw [hs]
    _ = algebraMap A K (s : A) * (algebraMap A K (f 1) * algebraMap B K x) := by ring

/-- For a faithful commutative `A`-algebra `B`, the canonical `A`-linear map
`c_{B/A} →ₗ[A] (B →ₗ[A] A)` sending `c ∈ c_{B/A}` to the unique `A`-linear functional
`x ↦ (algebraMap A B)⁻¹(c • x)`. -/
def extensionConductorToHom (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [FaithfulSMul A B] :
    extensionConductorIdeal A B →ₗ[A] (B →ₗ[A] A) :=
  let toRange : extensionConductorIdeal A B →ₗ[A]
      (B →ₗ[A] LinearMap.range (Algebra.linearMap A B)) :=
    { toFun := fun c ↦ LinearMap.codRestrict (LinearMap.range (Algebra.linearMap A B))
        ((LinearMap.lsmul B B (algebraMap A B (c : A))).restrictScalars A)
        fun x ↦ by
          simpa [Algebra.smul_def] using (mem_extensionConductorIdeal_iff A B c.1).mp c.2 x
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp [Algebra.smul_def, mul_assoc] }
  (LinearMap.llcomp A B (LinearMap.range (Algebra.linearMap A B)) A
    (LinearEquiv.ofInjective (Algebra.linearMap A B)
      (FaithfulSMul.algebraMap_injective A B)).symm.toLinearMap).comp toRange

/-- Characteristic equation of `extensionConductorToHom`:
`algebraMap A B (extensionConductorToHom A B c x) = (c : A) • x`. -/
@[simp, grind =]
theorem algebraMap_extensionConductorToHom_apply (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [FaithfulSMul A B] (c : extensionConductorIdeal A B) (x : B) :
    algebraMap A B (extensionConductorToHom A B c x) = (c : A) • x := by
  have h := congr_arg Subtype.val (LinearEquiv.apply_symm_apply
    (LinearEquiv.ofInjective (Algebra.linearMap A B) (FaithfulSMul.algebraMap_injective A B))
    ⟨algebraMap A B (c : A) * x, by
      simpa [Algebra.smul_def] using (mem_extensionConductorIdeal_iff A B c.1).mp c.2 x⟩)
  change (LinearEquiv.ofInjective (Algebra.linearMap A B)
      (FaithfulSMul.algebraMap_injective A B)
        ((LinearEquiv.ofInjective (Algebra.linearMap A B)
          (FaithfulSMul.algebraMap_injective A B)).symm
            ⟨algebraMap A B (c : A) * x, _⟩) : B) = (c : A) • x
  exact h.trans (Algebra.smul_def (c : A) x).symm

/-- Evaluation of `extensionConductorToHom A B c` at `1 : B` recovers `(c : A)`. -/
@[simp, grind =]
theorem extensionConductorToHom_apply_one (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [FaithfulSMul A B] (c : extensionConductorIdeal A B) :
    extensionConductorToHom A B c 1 = (c : A) := by
  apply FaithfulSMul.algebraMap_injective A B
  rw [algebraMap_extensionConductorToHom_apply, Algebra.smul_def, mul_one]

/-- **Birational conductor–Hom duality (under standard Lean axioms)**: if `B` is a faithful
`A`-algebra embedding
faithfully into a localization `K = M⁻¹ A` of `A`, then `c_{B/A} ≃ₗ[A] (B →ₗ[A] A)` via
`c ↦ (x ↦ c x)` with inverse `f ↦ f 1`. -/
def extensionConductorEquivHom (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [FaithfulSMul A B] (M : Submonoid A) (K : Type*) [CommRing K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsLocalization M K] [FaithfulSMul B K] :
    extensionConductorIdeal A B ≃ₗ[A] (B →ₗ[A] A) where
  toLinearMap := extensionConductorToHom A B
  invFun f := ⟨f 1, (mem_extensionConductorIdeal_iff A B (f 1)).mpr fun x ↦
    ⟨f x, (Algebra.linearMap_apply A B (f x)).trans
      (algebraMap_apply_eq_smul_of_isLocalization A M K f x)⟩⟩
  left_inv c := Subtype.ext (extensionConductorToHom_apply_one A B c)
  right_inv f := by
    ext x
    apply FaithfulSMul.algebraMap_injective A B
    change algebraMap A B (extensionConductorToHom A B ⟨f 1, _⟩ x) = algebraMap A B (f x)
    rw [algebraMap_extensionConductorToHom_apply,
      algebraMap_apply_eq_smul_of_isLocalization A M K f x]

/-- The forward map of `extensionConductorEquivHom` coincides with `extensionConductorToHom`. -/
@[simp, grind =]
theorem extensionConductorEquivHom_apply (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [FaithfulSMul A B] (M : Submonoid A) (K : Type*) [CommRing K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsLocalization M K] [FaithfulSMul B K]
    (c : extensionConductorIdeal A B) :
    extensionConductorEquivHom A B M K c = extensionConductorToHom A B c := by
  rfl

/-- The inverse map of `extensionConductorEquivHom` sends an `A`-linear functional `f : B →ₗ[A] A`
to the conductor element `f 1`. -/
@[simp, grind =]
theorem coe_extensionConductorEquivHom_symm_apply (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [FaithfulSMul A B] (M : Submonoid A) (K : Type*) [CommRing K] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [IsLocalization M K] [FaithfulSMul B K] (f : B →ₗ[A] A) :
    ((extensionConductorEquivHom A B M K).symm f : A) = f 1 := by
  rfl

/-- **Finite affine duality adjunction `f_* ⊣ f^!` (under standard Lean axioms)**: for a
commutative ring
homomorphism `A → B`, scalar restriction `f_* = ModuleCat.restrictScalars (algebraMap A B)` is left
adjoint to the algebraic upper-shriek functor `f^! = ModuleCat.coextendScalars (algebraMap A B)`
(`G ↦ Hom_A(B, G)`), with counit given by evaluation at `1 : B`. -/
abbrev finiteAffineDualityAdjunction (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    ModuleCat.restrictScalars.{u, u, u} (algebraMap A B) ⊣
      ModuleCat.coextendScalars.{u, u, u} (algebraMap A B) :=
  ModuleCat.restrictCoextendScalarsAdj.{u, u, u} (algebraMap A B)

private def coextendScalarsToLinearMap {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (φ : (ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A A)) : B →ₗ[A] A where
  toFun b := ModuleCat.CoextendScalars.equiv (algebraMap A B) (ModuleCat.of A A) φ b
  map_add' x y :=
    (ModuleCat.CoextendScalars.equiv (algebraMap A B) (ModuleCat.of A A) φ).map_add x y
  map_smul' a x := by
    let φ' := ModuleCat.CoextendScalars.equiv (algebraMap A B) (ModuleCat.of A A) φ
    let x' : (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B) := x
    have hx : (a • x : B) = a • x' := by
      rw [Algebra.smul_def]
      exact (ModuleCat.restrictScalars.smul_def (algebraMap A B) a x').symm
    exact (congrArg φ' hx).trans (φ'.map_smul a x')

private def linearMapToCoextendScalars {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (f : B →ₗ[A] A) : (ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A A) :=
  (ModuleCat.CoextendScalars.equiv (algebraMap A B) (ModuleCat.of A A)).symm
    { toFun := fun x ↦ f x
      map_add' := fun x y ↦ f.map_add x y
      map_smul' := fun a x ↦ by
        let xB : B := x
        have hx : (a • x : (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)) =
            a • xB := by
          rw [ModuleCat.restrictScalars.smul_def]
          exact (Algebra.smul_def a xB).symm
        exact (congrArg f hx).trans (f.map_smul a xB) }

/-- The `A`-linear equivalence `f_* f^!(A) ≃ₗ[A] c_{B/A}` identifying the affine upper-shriek
module `(ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A A)` with the conductor
ideal `c_{B/A}` when `B` embeds faithfully into a localization `K = M⁻¹ A`. -/
def coextendScalarsRingEquivConductor (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [FaithfulSMul A B] (M : Submonoid A) (K : Type*) [CommRing K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsLocalization M K] [FaithfulSMul B K] :
    ((ModuleCat.restrictScalars (algebraMap A B)).obj
      ((ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A A))) ≃ₗ[A]
        extensionConductorIdeal A B :=
  let eHom : ((ModuleCat.restrictScalars (algebraMap A B)).obj
      ((ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A A))) ≃ₗ[A]
        (B →ₗ[A] A) :=
    { toFun := fun φ ↦ coextendScalarsToLinearMap φ
      invFun := fun f ↦ linearMapToCoextendScalars f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a φ ↦ by
        ext b
        let φ' : (ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A A) := φ
        have hsm : (a • φ : (ModuleCat.restrictScalars (algebraMap A B)).obj
            ((ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A A))) =
            algebraMap A B a • φ' :=
          ModuleCat.restrictScalars.smul_def (algebraMap A B) a φ
        change coextendScalarsToLinearMap (a • φ) b = a • coextendScalarsToLinearMap φ b
        rw [hsm]
        change (algebraMap A B a • φ') b = a • coextendScalarsToLinearMap φ b
        rw [ModuleCat.CoextendScalars.smul_apply]
        change coextendScalarsToLinearMap φ (b * algebraMap A B a) =
          a • coextendScalarsToLinearMap φ b
        rw [mul_comm, ← Algebra.smul_def]
        exact (coextendScalarsToLinearMap φ).map_smul a b
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  eHom.trans (extensionConductorEquivHom A B M K).symm

/-- The underlying element in `A` of `coextendScalarsRingEquivConductor A B M K φ` is the
evaluation of `φ` at `1 : B`. -/
@[simp]
theorem coe_coextendScalarsRingEquivConductor_apply (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [FaithfulSMul A B] (M : Submonoid A) (K : Type*) [CommRing K] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [IsLocalization M K] [FaithfulSMul B K]
    (φ : (ModuleCat.restrictScalars (algebraMap A B)).obj
      ((ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A A))) :
    ((coextendScalarsRingEquivConductor A B M K φ : extensionConductorIdeal A B) : A) =
      ModuleCat.CoextendScalars.equiv (algebraMap A B) (ModuleCat.of A A) φ (1 : B) := by
  rfl

/-- Evaluating the inverse of `coextendScalarsRingEquivConductor` at `c` and `b` yields
`extensionConductorToHom A B c b`. -/
@[simp]
theorem coextendScalarsRingEquivConductor_symm_apply (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [FaithfulSMul A B] (M : Submonoid A) (K : Type*) [CommRing K] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [IsLocalization M K] [FaithfulSMul B K]
    (c : extensionConductorIdeal A B) (b : B) :
    ModuleCat.CoextendScalars.equiv (algebraMap A B) (ModuleCat.of A A)
        ((coextendScalarsRingEquivConductor A B M K).symm c) b =
      extensionConductorToHom A B c b := by
  rfl

private lemma exists_algebraMap_eq_of_mem_conductor {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (y : conductor A (1 : B)) : ∃ c : A, algebraMap A B c = y.1 := by
  have hy := mem_conductor_iff.mp y.2 1
  simpa [Algebra.adjoin_singleton_one, Algebra.mem_bot] using hy

private def upperConductorToExtensionConductor {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (y : conductor A (1 : B)) : extensionConductorIdeal A B :=
  ⟨Classical.choose (exists_algebraMap_eq_of_mem_conductor y), by
    rw [mem_extensionConductorIdeal_iff]
    intro b
    have hy := mem_conductor_iff.mp y.2 b
    obtain ⟨r, hr⟩ := by simpa [Algebra.adjoin_singleton_one, Algebra.mem_bot] using hy
    exact ⟨r, by
      simpa [Algebra.smul_def, Classical.choose_spec (exists_algebraMap_eq_of_mem_conductor y)]
        using hr⟩⟩

private lemma algebraMap_upperConductorToExtensionConductor {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (y : conductor A (1 : B)) :
    algebraMap A B (upperConductorToExtensionConductor y : A) = y.1 :=
  Classical.choose_spec (exists_algebraMap_eq_of_mem_conductor y)

/-- **Birational upper-shriek identification `f^!(A) ≃ₗ[B] conductor A (1 : B)` (in Lean with
standard axioms)**:
when `B` embeds faithfully into a localization `K = M⁻¹ A` of `A`, the `B`-module
`f^!(A) = (ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A A)` is `B`-linearly
isomorphic to Mathlib's conductor ideal `conductor A (1 : B) = c_{B/A} · B`. -/
def coextendScalarsRingEquivUpperConductor (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [FaithfulSMul A B] (M : Submonoid A) (K : Type*) [CommRing K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsLocalization M K] [FaithfulSMul B K] :
    ((ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A A)) ≃ₗ[B]
      conductor A (1 : B) where
  toFun φ := ⟨algebraMap A B (coextendScalarsToLinearMap φ 1), by
    rw [mem_conductor_iff]
    intro b
    rw [Algebra.adjoin_singleton_one, Algebra.mem_bot]
    refine ⟨coextendScalarsToLinearMap φ b, ?_⟩
    rw [algebraMap_apply_eq_smul_of_isLocalization A M K (coextendScalarsToLinearMap φ) b,
      Algebra.smul_def]⟩
  invFun y := linearMapToCoextendScalars
    (extensionConductorToHom A B (upperConductorToExtensionConductor y))
  map_add' φ ψ := Subtype.ext (by
    change algebraMap A B (coextendScalarsToLinearMap φ 1 + coextendScalarsToLinearMap ψ 1) =
      algebraMap A B (coextendScalarsToLinearMap φ 1) +
        algebraMap A B (coextendScalarsToLinearMap ψ 1)
    exact map_add _ _ _)
  map_smul' b φ := Subtype.ext (by
    have h1 : coextendScalarsToLinearMap (b • φ) 1 = coextendScalarsToLinearMap φ b := by
      change (b • φ) (1 : B) = φ b
      rw [ModuleCat.CoextendScalars.smul_apply, one_mul]
    change algebraMap A B (coextendScalarsToLinearMap (b • φ) 1) =
      b * algebraMap A B (coextendScalarsToLinearMap φ 1)
    rw [h1, algebraMap_apply_eq_smul_of_isLocalization A M K (coextendScalarsToLinearMap φ) b,
      Algebra.smul_def, mul_comm])
  left_inv φ := by
    apply ModuleCat.CoextendScalars.ext
    ext b
    let bB : B := b
    let y : conductor A (1 : B) :=
      ⟨algebraMap A B (coextendScalarsToLinearMap φ 1), by
        rw [mem_conductor_iff]
        intro b'
        rw [Algebra.adjoin_singleton_one, Algebra.mem_bot]
        refine ⟨coextendScalarsToLinearMap φ b', ?_⟩
        rw [algebraMap_apply_eq_smul_of_isLocalization A M K (coextendScalarsToLinearMap φ) b',
          Algebra.smul_def]⟩
    apply FaithfulSMul.algebraMap_injective A B
    change algebraMap A B
        (extensionConductorToHom A B (upperConductorToExtensionConductor y) bB) =
      algebraMap A B (coextendScalarsToLinearMap φ bB)
    rw [algebraMap_extensionConductorToHom_apply,
      algebraMap_apply_eq_smul_of_isLocalization A M K (coextendScalarsToLinearMap φ) bB,
      Algebra.smul_def, Algebra.smul_def, algebraMap_upperConductorToExtensionConductor]
  right_inv y := by
    apply Subtype.ext
    change algebraMap A B
      (extensionConductorToHom A B (upperConductorToExtensionConductor y) 1) = y.1
    rw [extensionConductorToHom_apply_one, algebraMap_upperConductorToExtensionConductor]

/-- The underlying element in `B` of `coextendScalarsRingEquivUpperConductor A B M K φ` is the
image under `algebraMap A B` of `φ` evaluated at `1 : B`. -/
@[simp]
theorem coe_coextendScalarsRingEquivUpperConductor_apply (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [FaithfulSMul A B] (M : Submonoid A) (K : Type*) [CommRing K] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [IsLocalization M K] [FaithfulSMul B K]
    (φ : (ModuleCat.coextendScalars (algebraMap A B)).obj (ModuleCat.of A A)) :
    ((coextendScalarsRingEquivUpperConductor A B M K φ : conductor A (1 : B)) : B) =
      algebraMap A B
        (ModuleCat.CoextendScalars.equiv (algebraMap A B) (ModuleCat.of A A) φ (1 : B)) := by
  rfl

/-- Pushing the evaluation of `(coextendScalarsRingEquivUpperConductor A B M K).symm y` at `b`
forward along `algebraMap A B` recovers `(y : B) * b`. -/
@[simp]
theorem algebraMap_coextendScalarsRingEquivUpperConductor_symm_apply (A B : Type u) [CommRing A]
    [CommRing B] [Algebra A B] [FaithfulSMul A B] (M : Submonoid A) (K : Type*) [CommRing K]
    [Algebra A K] [Algebra B K] [IsScalarTower A B K] [IsLocalization M K] [FaithfulSMul B K]
    (y : conductor A (1 : B)) (b : B) :
    algebraMap A B (ModuleCat.CoextendScalars.equiv (algebraMap A B) (ModuleCat.of A A)
        ((coextendScalarsRingEquivUpperConductor A B M K).symm y) b) =
      (y : B) * b := by
  change algebraMap A B
    (extensionConductorToHom A B (upperConductorToExtensionConductor y) b) = (y : B) * b
  rw [algebraMap_extensionConductorToHom_apply, Algebra.smul_def,
    algebraMap_upperConductorToExtensionConductor]

end FiniteAffineDuality

end AlgebraicFoundations

/-! ### 2. standard Lean axioms Geometric Base Cases (`Spec k`, `ℙ¹_k`, and `ℙ^{n+1}_k`) -/

section GeometricBaseCases

private lemma spec_over_spec_self (k : Type u) [CommRing k] :
    (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
  rw [specOverSpec_over]
  exact Spec.map_id (.of k)

private def dualIsoOfIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    (ihom M).obj (𝟙_ X.Modules) ≅ (ihom N).obj (𝟙_ X.Modules) where
  hom := (MonoidalClosed.pre e.inv).app (𝟙_ X.Modules)
  inv := (MonoidalClosed.pre e.hom).app (𝟙_ X.Modules)
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id, MonoidalClosed.pre_id,
      NatTrans.id_app]
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id, MonoidalClosed.pre_id,
      NatTrans.id_app]

private lemma linearEquiv_cohomology_dual_congr {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {M₁ M₂ N₁ N₂ : X.Modules} (eM : M₁ ≅ M₂) (eN : N₁ ≅ N₂) (q r : ℕ) :
    Nonempty (Cohomology M₁ q ≃ₗ[k] Module.Dual k (Cohomology N₁ r)) ↔
      Nonempty (Cohomology M₂ q ≃ₗ[k] Module.Dual k (Cohomology N₂ r)) := by
  let φM := Scheme.Modules.cohomologyBaseLinearEquivOfIso k eM q
  let φN := Scheme.Modules.cohomologyBaseLinearEquivOfIso k eN r
  exact ⟨fun ⟨e⟩ ↦ ⟨(φM.symm.trans e).trans φN.symm.dualMap⟩,
    fun ⟨e⟩ ↦ ⟨(φM.trans e).trans φN.dualMap⟩⟩

private lemma subsingleton_cohomology_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) :
    Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

private lemma finrank_dual_eq_self (k : Type u) [Field k] (V : Type*) [AddCommGroup V]
    [Module k V] :
    Module.finrank k (Module.Dual k V) = Module.finrank k V := by
  by_cases h : Module.Finite k V
  · exact Subspace.dual_finrank_eq
  · have hd : ¬ Module.Finite k (Module.Dual k V) :=
      fun hf ↦ h ((Module.finite_dual_iff k).mp hf)
    rw [Module.finrank_of_not_finite hd, Module.finrank_of_not_finite h]

private lemma eulerCharBelow_eq_sum {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (M : X.Modules) : ∀ n : ℕ,
    Scheme.Modules.eulerCharBelow k X M n =
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * (Module.finrank k (Cohomology M q) : ℤ)
  | 0 => by simp
  | n + 1 => by
      rw [Scheme.Modules.eulerCharBelow_succ, Finset.sum_range_succ, eulerCharBelow_eq_sum M n]

private lemma baseRingToGlobalSections_spec_self (R : Type u) [CommRing R] (r : R) :
    Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r =
      (Scheme.ΓSpecIso (.of R)).inv r := by
  rw [Scheme.Modules.baseRingToGlobalSections_apply, specOverSpec_over]
  have hid : (CommRingCat.ofHom (algebraMap R R) : CommRingCat.of R ⟶ CommRingCat.of R) =
      𝟙 (CommRingCat.of R) := rfl
  rw [hid, Spec.map_id, Scheme.Hom.id_appTop]
  rfl

private def specGlobalSectionsLinearEquivModuleSpecΓ (R : Type u) [CommRing R]
    (N : (Spec (.of R)).Modules) :
    Γ(N, ⊤) ≃ₗ[R] (moduleSpecΓFunctor (R := .of R)).obj N where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
      baseRingToGlobalSections_spec_self]
    rfl

/-! #### Base Case 1: Dimension `0` (`Spec k`, arbitrary finite locally free sheaf `E`) -/

/-- **Base Case 1 (`d = 0`, under standard Lean axioms)**: on `Spec k` over any field `k`, every
finite locally free
sheaf `E : FiniteLocallyFreeSheaf (Spec (.of k))` satisfies Grothendieck–Serre duality in degree
`0` (`H^0(Spec k, E) ≃ₗ[k] Module.Dual k (H^0(Spec k, E^∨ ⊗ ω_{Spec k / k}))`) and vanishes in all
positive degrees `q > 0`. -/
theorem serre_duality_spec_field (k : Type u) [Field k]
    (E : FiniteLocallyFreeSheaf (Spec (.of k))) :
    have _ : SmoothOfRelativeDimension 0 (Spec (.of k) ↘ Spec (.of k)) := by
      rw [spec_over_spec_self]; infer_instance
    let +zeta _ := SmoothOfRelativeDimension.smooth 0 (Spec (.of k) ↘ Spec (.of k))
    Nonempty (Cohomology E.obj 0 ≃ₗ[k]
      Module.Dual k (Cohomology (E.dual.obj ⊗ (canonicalSheaf k (Spec (.of k))).obj) 0)) ∧
    (∀ q : ℕ, 0 < q → Subsingleton (Cohomology E.obj q)) := by
  have _ : SmoothOfRelativeDimension 0 (Spec (.of k) ↘ Spec (.of k)) := by
    rw [spec_over_spec_self]; infer_instance
  let _ := SmoothOfRelativeDimension.smooth 0 (Spec (.of k) ↘ Spec (.of k))
  refine ⟨?_, fun q hq ↦
    (Scheme.Modules.isCohomologicallyAcyclic_of_isAffine E.obj).subsingleton_cohomology_of_pos hq⟩
  -- Every finite locally free sheaf on `Spec k` is free of finite rank, hence self-dual.
  let n : ℕ := E.rank (IsLocalRing.closedPoint (CommRingCat.of k))
  let eFree : E ≅ FiniteLocallyFreeSheaf.free (Spec (.of k)) (ULift.{u} (Fin n)) :=
    FiniteLocallyFreeSheaf.isoFreeOfIsLocalRing E rfl
  let eFreeObj : E.obj ≅ (FiniteLocallyFreeSheaf.free (Spec (.of k)) (ULift.{u} (Fin n))).obj :=
    (Scheme.Modules.isFiniteLocallyFree (Spec (.of k))).ι.mapIso eFree
  let eSelfDual : E.dual.obj ≅ E.obj :=
    dualIsoOfIso eFreeObj ≪≫
      ((Scheme.Modules.isFiniteLocallyFree (Spec (.of k))).ι.mapIso
        (FiniteLocallyFreeSheaf.freeIsoDual (Spec (.of k)) (ULift.{u} (Fin n)))).symm ≪≫
      eFreeObj.symm
  let eCan : (canonicalSheaf k (Spec (.of k))).obj ≅ 𝟙_ (Spec (.of k)).Modules :=
    (SheafOfModules.isInvertible (Spec (.of k))).ι.mapIso
      (canonicalSheafIsoTrivialOfEtale k (Spec (.of k))) ≪≫
      InvertibleSheaf.trivialObjIsoUnit (Spec (.of k))
  let eDualTensor : E.dual.obj ⊗ (canonicalSheaf k (Spec (.of k))).obj ≅ E.obj :=
    tensorIso eSelfDual eCan ≪≫ ρ_ E.obj
  -- `H^0(Spec k, E)` is finite-dimensional over `k` via global sections of finite locally free `E`.
  have _ : Module.Finite k (moduleSpecΓFunctor.obj E.obj) :=
    (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E).1
  let eH0 : Cohomology E.obj 0 ≃ₗ[k] (moduleSpecΓFunctor (R := .of k)).obj E.obj :=
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv k (Spec (.of k)) E.obj).trans
      (specGlobalSectionsLinearEquivModuleSpecΓ k E.obj)
  have _ : FiniteDimensional k (Cohomology E.obj 0) := Module.Finite.equiv eH0.symm
  let eToDual : Cohomology E.obj 0 ≃ₗ[k] Module.Dual k (Cohomology E.obj 0) :=
    LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm
  exact ⟨eToDual.trans (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eDualTensor 0).dualMap⟩

/-! #### Base Case 2: Projective line `ℙ¹_k` (exact canonical sheaf `ω_{ℙ¹_k / k}`) -/

section ProjectiveLineBaseCase

variable (k : Type u) [Field k]

local notation "𝒜₁" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)

private lemma nonempty_twistingSheaf_tensor_iso_p1 (a b : ℤ) :
    Nonempty (Proj.twistingSheaf 𝒜₁ a ⊗ Proj.twistingSheaf 𝒜₁ b ≅
      Proj.twistingSheaf 𝒜₁ (a + b)) := by
  let L₁ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ a, inferInstance⟩
  let L₂ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ b, inferInstance⟩
  let L₃ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ (a + b), inferInstance⟩
  have hmk : LineBundleClass.mk (InvertibleSheaf.tensorProduct L₁ L₂) = LineBundleClass.mk L₃ := by
    apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
    simp only [Function.comp_apply, LineBundleClass.mk_tensorProduct, ofMul_mul, map_add,
      projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk,
      L₁, L₂, L₃, projectiveLine.eulerDegree_twistingSheaf]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨(InvertibleSheaf.tensorProductObjIso L₁ L₂).symm ≪≫ e⟩

private lemma nonempty_twistingSheaf_dual_iso_p1 (m : ℤ) :
    Nonempty ((InvertibleSheaf.dual
      (⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩ : InvertibleSheaf (projectiveLine k))).obj ≅
        Proj.twistingSheaf 𝒜₁ (-m)) := by
  let L : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩
  let L' : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ (-m), inferInstance⟩
  have hmk : LineBundleClass.mk L.dual = LineBundleClass.mk L' := by
    apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
    simp only [Function.comp_apply, ← LineBundleClass.inv_mk, ofMul_inv, map_neg,
      projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk,
      L, L', projectiveLine.eulerDegree_twistingSheaf]
  exact LineBundleClass.mk_eq_mk_iff.mp hmk

/-- **Base Case 2a (`d = 1`, `ℙ¹_k` with canonical sheaf `ω_{ℙ¹_k / k}`, in Lean with standard
axioms)**: over any
field `k` and for every `m : ℤ`, the twisting sheaf `L = 𝒪(m)` on `ℙ¹_k` satisfies
Grothendieck–Serre duality with `L^∨ ⊗ ω_{ℙ¹_k / k}` in degrees `q ≤ 1` and vanishes for
`q > 1`. -/
theorem serre_duality_projectiveLine_twistingSheaf (m : ℤ) :
    let L : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩
    let E : FiniteLocallyFreeSheaf (projectiveLine k) :=
      (InvertibleSheaf.toFiniteLocallyFree (projectiveLine k)).obj L
    (∀ q : ℕ, q ≤ 1 →
      Nonempty (Cohomology E.obj q ≃ₗ[k]
        Module.Dual k (Cohomology (E.dual.obj ⊗ (canonicalSheaf k (projectiveLine k)).obj)
          (1 - q)))) ∧
    (∀ q : ℕ, 1 < q → Subsingleton (Cohomology E.obj q)) := by
  dsimp only
  let L : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩
  let E : FiniteLocallyFreeSheaf (projectiveLine k) :=
    (InvertibleSheaf.toFiniteLocallyFree (projectiveLine k)).obj L
  refine ⟨fun q hq ↦ ?_, fun q hq ↦
    (Pi.basisFun k (Fin 2)).subsingleton_cohomology_proj_of_card_le
      (Proj.twistingSheaf 𝒜₁ m) q (by simp; omega)⟩
  obtain ⟨eCan⟩ := LineBundleClass.mk_eq_mk_iff.mp (canonicalClass_projectiveLine k)
  obtain ⟨eDual⟩ := nonempty_twistingSheaf_dual_iso_p1 k m
  obtain ⟨eMul⟩ := nonempty_twistingSheaf_tensor_iso_p1 k (-m) (-2)
  have hDualObj : E.dual.obj = L.dual.obj := (InvertibleSheaf.dual_obj L).symm
  let eRHS : E.dual.obj ⊗ (canonicalSheaf k (projectiveLine k)).obj ≅
      Proj.twistingSheaf 𝒜₁ (-m - (0 + 2 : ℤ)) :=
    tensorIso (eqToIso hDualObj ≪≫ eDual) eCan ≪≫ eMul ≪≫
      eqToIso (congrArg (Proj.twistingSheaf 𝒜₁) (by ring))
  obtain ⟨φ⟩ := (Pi.basisFun k (Fin 2)).nonempty_cohomology_twistingSheaf_linearEquiv_dual m
    (n := 0) (Fintype.card_fin 2) (by omega : q ≤ 0 + 1)
  have hL : E.obj = Proj.twistingSheaf 𝒜₁ m := rfl
  let ψ : Cohomology E.obj q ≃ₗ[k] Cohomology (Proj.twistingSheaf 𝒜₁ m) q :=
    Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eqToIso hL) q
  let χ : Cohomology (Proj.twistingSheaf 𝒜₁ (-m - (0 + 2 : ℤ))) (0 + 1 - q) ≃ₗ[k]
      Cohomology (E.dual.obj ⊗ (canonicalSheaf k (projectiveLine k)).obj) (1 - q) :=
    Scheme.Modules.cohomologyBaseLinearEquivOfIso k eRHS.symm (1 - q)
  exact ⟨(ψ.trans φ).trans χ.symm.dualMap⟩

end ProjectiveLineBaseCase

/-! #### Base Case 3: Projective space `ℙ^{n+1}_k` (all `n : ℕ` and `m : ℤ`) -/

/-- **Base Case 2b (`d = n + 1`, `ℙ^{n+1}_k`, under standard Lean axioms)**: over any field `k`,
for every `n : ℕ`
and every twist `m : ℤ`, the twisting sheaf `𝒪(m)` on `ℙ^{n+1}_k` satisfies the Serre duality
`k`-linear equivalence `H^q(ℙ^{n+1}_k, 𝒪(m)) ≃ₗ[k] Module.Dual k (H^{n+1-q}(ℙ^{n+1}_k,
𝒪(-m - (n + 2))))` for all `q ≤ n + 1`, and `H^q(ℙ^{n+1}_k, 𝒪(m)) = 0` for all `q > n + 1`. -/
theorem serre_duality_projectiveSpace_twistingSheaf (k : Type u) [Field k] (n : ℕ) (m : ℤ) :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)
    (∀ q : ℕ, q ≤ n + 1 →
      Nonempty (Cohomology (Proj.twistingSheaf 𝒜 m) q ≃ₗ[k]
        Module.Dual k (Cohomology (Proj.twistingSheaf 𝒜 (-m - (n + 2))) (n + 1 - q)))) ∧
    (∀ q : ℕ, n + 1 < q → Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) q)) := by
  dsimp only
  refine ⟨fun q hq ↦
    (Pi.basisFun k (Fin (n + 2))).nonempty_cohomology_twistingSheaf_linearEquiv_dual m
      (Fintype.card_fin (n + 2)) hq,
    fun q hq ↦ ?_⟩
  have hdim := (Pi.basisFun k (Fin (n + 2))).hasQuasicoherentCohomologicalDim_proj
    (d := n + 1) (Fintype.card_fin (n + 2))
  exact (Scheme.hasQuasicoherentCohomologicalDim_iff.mp hdim _ q) hq

end GeometricBaseCases

/-! ### 3. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness Counterexample 1 (dropping projectivity/properness, under standard Lean axioms)**:
on the smooth
affine line `X = 𝔸¹_ℚ = Spec ℚ[X₀]` of relative dimension `1` over `ℚ`, `X` is neither proper nor
projective over `ℚ`, and for `E = 𝒪_{𝔸¹_ℚ}` (`InvertibleSheaf.trivial X`),
`H^0(X, E) ≅ ℚ[X₀] ≠ 0` while `H^1(X, E^∨ ⊗ ω_{X/ℚ}) = 0` (by affine acyclicity), so Serre
duality fails at `q = 0`. -/
theorem affineLine_rat_serre_duality_sharpness_witness :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 1) ℚ))
    let E : FiniteLocallyFreeSheaf X :=
      (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)
    SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℚ)) ∧
      ¬ IsProper (X ↘ Spec (.of ℚ)) ∧
      ¬ X.IsProjectiveOver ℚ ∧
      ¬ Nonempty (Cohomology E.obj 0 ≃ₗ[ℚ]
        Module.Dual ℚ (Cohomology (E.dual.obj ⊗ (canonicalSheaf ℚ X).obj) 1)) := by
  intro X E
  have hNotProper : ¬ IsProper (X ↘ Spec (.of ℚ)) :=
    not_isProper_mvPolynomial_of_one_le ℚ le_rfl
  refine ⟨inferInstance, hNotProper,
    fun hproj ↦ hNotProper (@Scheme.IsProjectiveOver.isProper ℚ _ X _ hproj), ?_⟩
  rintro ⟨e⟩
  -- `E.dual ⊗ ω_{X/ℚ}` is finite locally free, hence quasi-coherent on affine `X`, so `H^1 = 0`.
  let F : FiniteLocallyFreeSheaf X :=
    E.dual ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj (canonicalSheaf ℚ X)
  have _ : (E.dual.obj ⊗ (canonicalSheaf ℚ X).obj).IsQuasicoherent :=
    show F.obj.IsQuasicoherent from inferInstance
  have _ : Subsingleton (Cohomology (E.dual.obj ⊗ (canonicalSheaf ℚ X).obj) 1) :=
    (Scheme.Modules.isCohomologicallyAcyclic_of_isAffine _).subsingleton_cohomology_of_pos
      Nat.one_pos
  have _ : Subsingleton (Module.Dual ℚ (Cohomology (E.dual.obj ⊗ (canonicalSheaf ℚ X).obj) 1)) :=
    (Module.subsingleton_dual_iff ℚ).mpr inferInstance
  have hSub0 : Subsingleton (Cohomology E.obj 0) := e.toEquiv.subsingleton
  have hNontriv0 : Nontrivial (Cohomology E.obj 0) :=
    (cohomologyZeroTrivialSpecLinearEquiv ℚ (.of (MvPolynomial (Fin 1) ℚ))).toEquiv.nontrivial
  exact not_subsingleton_iff_nontrivial.mpr hNontriv0 hSub0

/-- **Sharpness Counterexample 2 (omitting the canonical sheaf twist `ω_{X/k}`, in Lean with
standard axioms)**: on the
smooth projective line `X = ℙ¹_ℚ` of relative dimension `1` over `ℚ`, `H^0(ℙ¹_ℚ, 𝒪) ≅ ℚ ≠ 0`
whereas `H^1(ℙ¹_ℚ, 𝒪) = 0`, so omitting `ω_{ℙ¹_ℚ / ℚ}` makes Serre duality fail at `q = 0`. -/
theorem projectiveLine_rat_without_canonicalSheaf_sharpness_witness :
    let X : Scheme.{0} := projectiveLine ℚ
    SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℚ)) ∧
      X.IsProjectiveOver ℚ ∧
      ¬ Nonempty (Cohomology (𝟙_ X.Modules) 0 ≃ₗ[ℚ]
        Module.Dual ℚ (Cohomology (𝟙_ X.Modules) 1)) := by
  dsimp only
  refine ⟨inferInstance, inferInstance, ?_⟩
  rintro ⟨e⟩
  let 𝒜ℚ := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
  let O0 : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜ℚ 0, inferInstance⟩
  have hmk : LineBundleClass.mk (InvertibleSheaf.trivial (projectiveLine ℚ)) =
      LineBundleClass.mk O0 := by
    apply (projectiveLine.picardDegreeEquiv ℚ).injective.comp Additive.ofMul.injective
    simp only [Function.comp_apply, LineBundleClass.mk_trivial, ofMul_one, map_zero,
      projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk]
    exact (projectiveLine.eulerDegree_twistingSheaf ℚ 0).symm
  obtain ⟨eTriv⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let eUnit : 𝟙_ (projectiveLine ℚ).Modules ≅ Proj.twistingSheaf 𝒜ℚ 0 :=
    (InvertibleSheaf.trivialObjIsoUnit (projectiveLine ℚ)).symm ≪≫ eTriv
  have _ : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜ℚ 0) 1) :=
    (Pi.basisFun ℚ (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by simp) Nat.one_pos
  have _ : Subsingleton (Cohomology (𝟙_ (projectiveLine ℚ).Modules) 1) :=
    (subsingleton_cohomology_congr eUnit 1).mpr inferInstance
  have _ : Subsingleton (Module.Dual ℚ (Cohomology (𝟙_ (projectiveLine ℚ).Modules) 1)) :=
    (Module.subsingleton_dual_iff ℚ).mpr inferInstance
  have hSub0 : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜ℚ 0) 0) :=
    (subsingleton_cohomology_congr eUnit 0).mp e.toEquiv.subsingleton
  have hzero : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜ℚ 0) 0) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [projectiveLine.finrank_cohomology_zero_twistingSheaf ℚ 0] at hzero
  norm_num at hzero

end SharpnessCounterexamples

/-! ### 4. Canonical `megatheorem`: Grothendieck–Serre Duality -/

section SerreDualityMegatheorem

/-- **Grothendieck–Serre Duality for Smooth Projective Schemes** (Serre 1955; Grothendieck;
Hartshorne, *Algebraic Geometry*, Theorem III.7.6 & Corollary III.7.12): let `k` be a field, `X` a
smooth projective `k`-scheme of relative dimension `d`, and `E` a finite locally free sheaf on `X`.
Then:
1. for every `q ≤ d`, there exists a `k`-linear equivalence
   `H^q(X, E) ≃ₗ[k] Module.Dual k (H^{d - q}(X, E^∨ ⊗ ω_{X/k}))`;
2. for every `q > d`, `H^q(X, E)` vanishes (`Subsingleton`). -/
theorem serre_duality_smooth_projective (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (E : FiniteLocallyFreeSheaf X) :
    (∀ q : ℕ, q ≤ d →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Nonempty (Cohomology E.obj q ≃ₗ[k]
        Module.Dual k (Cohomology (E.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q)))) ∧
    (∀ q : ℕ, d < q → Subsingleton (Cohomology E.obj q)) :=
  AlgebraicGeometry.SerreDualityProof.serre_duality_smooth_projective_proof k X d E

end SerreDualityMegatheorem

/-! ### 5. Standard `@[megatheorem_corollary]` Consequences -/

section SerreDualityCorollaries

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
  [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]

/-- **Amplitude, Euler stabilization, Betti symmetry, vanishing/nontriviality equivalences, and
Euler reflection**: for any finite locally free sheaf `E` on a smooth projective `k`-scheme `X` of
relative dimension `d`:
1. `E` has cohomological amplitude at most `d`, and `χ_{≤ m}(X, E) = χ_{≤ d + 1}(X, E)` for all
   `m ≥ d + 1`;
2. for every `q ≤ d`, `dim_k H^q(X, E) = dim_k H^{d - q}(X, E^∨ ⊗ ω_{X/k})`,
   `H^q(X, E) = 0 ↔ H^{d - q}(X, E^∨ ⊗ ω_{X/k}) = 0`, and
   `Nontrivial H^q(X, E) ↔ Nontrivial H^{d - q}(X, E^∨ ⊗ ω_{X/k})`;
3. `χ_{≤ d + 1}(X, E) = (-1)^d χ_{≤ d + 1}(X, E^∨ ⊗ ω_{X/k})`. -/
theorem serre_duality_amplitude_finrank_and_vanishing (E : FiniteLocallyFreeSheaf X) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Scheme.Modules.HasCohomologicalAmplitude E.obj d ∧
    (∀ m : ℕ, d + 1 ≤ m →
      Scheme.Modules.eulerCharBelow k X E.obj m =
        Scheme.Modules.eulerCharBelow k X E.obj (d + 1)) ∧
    (∀ q : ℕ, q ≤ d →
      Module.finrank k (Cohomology E.obj q) =
        Module.finrank k (Cohomology (E.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q)) ∧
      (Subsingleton (Cohomology E.obj q) ↔
        Subsingleton (Cohomology (E.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q))) ∧
      (Nontrivial (Cohomology E.obj q) ↔
        Nontrivial (Cohomology (E.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q)))) ∧
    Scheme.Modules.eulerCharBelow k X E.obj (d + 1) =
      (-1 : ℤ) ^ d *
        Scheme.Modules.eulerCharBelow k X (E.dual.obj ⊗ (canonicalSheaf k X).obj) (d + 1) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  obtain ⟨hDual, hVan⟩ := serre_duality_smooth_projective k X d E
  have hamp : Scheme.Modules.HasCohomologicalAmplitude E.obj d :=
    Scheme.Modules.hasCohomologicalAmplitude_iff.mpr hVan
  have hfin : ∀ q : ℕ, q ≤ d →
      Module.finrank k (Cohomology E.obj q) =
        Module.finrank k (Cohomology (E.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q)) := by
    intro q hq
    obtain ⟨e⟩ := hDual q hq
    rw [e.finrank_eq, finrank_dual_eq_self]
  refine ⟨hamp, fun m hm ↦ hamp.eulerCharBelow_eq k hm, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨e⟩ := hDual q hq
    have hsub : Subsingleton (Cohomology E.obj q) ↔
        Subsingleton (Cohomology (E.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q)) := by
      rw [e.toEquiv.subsingleton_congr, Module.subsingleton_dual_iff]
    refine ⟨hfin q hq, hsub, ?_⟩
    rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial, hsub]
  · rw [eulerCharBelow_eq_sum E.obj (d + 1),
      eulerCharBelow_eq_sum (E.dual.obj ⊗ (canonicalSheaf k X).obj) (d + 1)]
    exact alternatingSum_serre_reflection d
      (fun q ↦ (Module.finrank k (Cohomology E.obj q) : ℤ))
      (fun q ↦ (Module.finrank k (Cohomology (E.dual.obj ⊗ (canonicalSheaf k X).obj) q) : ℤ))
      fun q hq ↦ congrArg (Nat.cast (R := ℤ)) (hfin q hq)

/-- **Serre duality for invertible sheaves, `𝒪_X`, `ω_{X/k}`, and odd-dimensional Calabi–Yau
schemes**: on a smooth projective `k`-scheme `X` of relative dimension `d`:
1. for every invertible sheaf `L` and `q ≤ d`,
   `H^q(X, L) ≃ₗ[k] Module.Dual k (H^{d - q}(X, L^∨ ⊗ ω_{X/k}))` and
   `dim_k H^q(X, L) = dim_k H^{d - q}(X, L^∨ ⊗ ω_{X/k})`;
2. for every `q ≤ d`, `H^q(X, 𝒪_X) ≃ₗ[k] Module.Dual k (H^{d - q}(X, ω_{X/k}))` and
   `H^q(X, ω_{X/k}) ≃ₗ[k] Module.Dual k (H^{d - q}(X, 𝒪_X))`;
3. `h^d(X, ω_{X/k}) = h^0(X, 𝒪_X)` and `h^0(X, ω_{X/k}) = h^d(X, 𝒪_X)`;
4. `χ_{≤ d + 1}(X, ω_{X/k}) = (-1)^d χ_{≤ d + 1}(X, 𝒪_X)`, so if `d` is odd and `κ_{X/k} = 1`, then
   `χ_{≤ d + 1}(X, 𝒪_X) = 0`. -/
theorem serre_duality_invertible_structure_and_canonical :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    (∀ (L : InvertibleSheaf X) (q : ℕ), q ≤ d →
      Nonempty (Cohomology L.obj q ≃ₗ[k]
        Module.Dual k (Cohomology (L.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q))) ∧
      Module.finrank k (Cohomology L.obj q) =
        Module.finrank k (Cohomology (L.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q))) ∧
    (∀ q : ℕ, q ≤ d →
      Nonempty (Cohomology (𝟙_ X.Modules) q ≃ₗ[k]
        Module.Dual k (Cohomology (canonicalSheaf k X).obj (d - q))) ∧
      Nonempty (Cohomology (canonicalSheaf k X).obj q ≃ₗ[k]
        Module.Dual k (Cohomology (𝟙_ X.Modules) (d - q)))) ∧
    (Module.finrank k (Cohomology (canonicalSheaf k X).obj d) =
        Module.finrank k (Cohomology (𝟙_ X.Modules) 0) ∧
      Module.finrank k (Cohomology (canonicalSheaf k X).obj 0) =
        Module.finrank k (Cohomology (𝟙_ X.Modules) d)) ∧
    Scheme.Modules.eulerCharBelow k X (canonicalSheaf k X).obj (d + 1) =
      (-1 : ℤ) ^ d * Scheme.Modules.eulerCharBelow k X (𝟙_ X.Modules) (d + 1) ∧
    (Odd d → canonicalClass k X = 1 →
      Scheme.Modules.eulerCharBelow k X (𝟙_ X.Modules) (d + 1) = 0) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have hInv : ∀ (L : InvertibleSheaf X) (q : ℕ), q ≤ d →
      Nonempty (Cohomology L.obj q ≃ₗ[k]
        Module.Dual k (Cohomology (L.dual.obj ⊗ (canonicalSheaf k X).obj) (d - q))) := by
    intro L q hq
    let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
    have hDual : E.dual.obj = L.dual.obj := (InvertibleSheaf.dual_obj L).symm
    exact (linearEquiv_cohomology_dual_congr (Iso.refl L.obj)
      (whiskerRightIso (eqToIso hDual) _) q (d - q)).mp
      ((serre_duality_smooth_projective k X d E).1 q hq)
  have hCan : ∀ q : ℕ, q ≤ d →
      Nonempty (Cohomology (canonicalSheaf k X).obj q ≃ₗ[k]
        Module.Dual k (Cohomology (𝟙_ X.Modules) (d - q))) := by
    intro q hq
    let eCanUnit : (canonicalSheaf k X).dual.obj ⊗ (canonicalSheaf k X).obj ≅ 𝟙_ X.Modules :=
      β_ _ _ ≪≫
        (InvertibleSheaf.tensorProductObjIso (canonicalSheaf k X) (anticanonicalSheaf k X)).symm ≪≫
        (SheafOfModules.isInvertible X).ι.mapIso (canonicalTensorAnticanonicalIsoTrivial k X) ≪≫
        InvertibleSheaf.trivialObjIsoUnit X
    exact (linearEquiv_cohomology_dual_congr (Iso.refl _) eCanUnit q (d - q)).mp
      (hInv (canonicalSheaf k X) q hq)
  have hEulerCan : Scheme.Modules.eulerCharBelow k X (canonicalSheaf k X).obj (d + 1) =
      (-1 : ℤ) ^ d * Scheme.Modules.eulerCharBelow k X (𝟙_ X.Modules) (d + 1) := by
    let E : FiniteLocallyFreeSheaf X :=
      (InvertibleSheaf.toFiniteLocallyFree X).obj (canonicalSheaf k X)
    have hDual : E.dual.obj = (canonicalSheaf k X).dual.obj :=
      (InvertibleSheaf.dual_obj (canonicalSheaf k X)).symm
    let eCanUnit : E.dual.obj ⊗ (canonicalSheaf k X).obj ≅ 𝟙_ X.Modules :=
      whiskerRightIso (eqToIso hDual) _ ≪≫ β_ _ _ ≪≫
        (InvertibleSheaf.tensorProductObjIso (canonicalSheaf k X) (anticanonicalSheaf k X)).symm ≪≫
        (SheafOfModules.isInvertible X).ι.mapIso (canonicalTensorAnticanonicalIsoTrivial k X) ≪≫
        InvertibleSheaf.trivialObjIsoUnit X
    have href := (serre_duality_amplitude_finrank_and_vanishing k X d E).2.2.2
    rw [show (canonicalSheaf k X).obj = E.obj from rfl, href,
      Scheme.Modules.eulerCharBelow_congr k eCanUnit (d + 1)]
  refine ⟨fun L q hq ↦ ⟨hInv L q hq, ?_⟩, fun q hq ↦ ⟨?_, hCan q hq⟩, ⟨?_, ?_⟩, hEulerCan,
    fun hd hCY ↦ ?_⟩
  · obtain ⟨e⟩ := hInv L q hq
    rw [e.finrank_eq, finrank_dual_eq_self]
  · let L := InvertibleSheaf.trivial X
    have hmk : LineBundleClass.mk L.dual = LineBundleClass.mk L := by
      rw [← LineBundleClass.inv_mk, LineBundleClass.mk_trivial, inv_one]
    obtain ⟨eDual⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    let eL : L.obj ≅ 𝟙_ X.Modules := InvertibleSheaf.trivialObjIsoUnit X
    let eR : L.dual.obj ⊗ (canonicalSheaf k X).obj ≅ (canonicalSheaf k X).obj :=
      whiskerRightIso (eDual ≪≫ eL) _ ≪≫ λ_ _
    exact (linearEquiv_cohomology_dual_congr eL eR q (d - q)).mp (hInv L q hq)
  · obtain ⟨e⟩ := hCan d le_rfl
    rw [Nat.sub_self] at e
    rw [e.finrank_eq, finrank_dual_eq_self]
  · obtain ⟨e⟩ := hCan 0 (Nat.zero_le d)
    rw [Nat.sub_zero] at e
    rw [e.finrank_eq, finrank_dual_eq_self]
  · have hmk : LineBundleClass.mk (canonicalSheaf k X) =
        LineBundleClass.mk (InvertibleSheaf.trivial X) := by
      rw [mk_canonicalSheaf, LineBundleClass.mk_trivial]
      exact hCY
    obtain ⟨eTriv⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    let eUnit : (canonicalSheaf k X).obj ≅ 𝟙_ X.Modules :=
      eTriv ≪≫ InvertibleSheaf.trivialObjIsoUnit X
    rw [Scheme.Modules.eulerCharBelow_congr k eUnit (d + 1), hd.neg_one_pow] at hEulerCan
    omega

/-- **Serre-duality equivalence of positive and dual Kodaira vanishing**: for any invertible sheaf
`L` on a smooth projective `k`-scheme `X` of relative dimension `d`,
`(∀ q > 0, H^q(X, ω_{X/k} ⊗ L) = 0) ↔ (∀ q < d, H^q(X, L^∨) = 0)`. -/
theorem kodaira_vanishing_iff_dual_via_serre_duality (L : InvertibleSheaf X) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    (∀ q : ℕ, 0 < q → Subsingleton (Cohomology ((canonicalSheaf k X).obj ⊗ L.obj) q)) ↔
      (∀ q : ℕ, q < d → Subsingleton (Cohomology L.dual.obj q)) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L.dual
  have hmk : LineBundleClass.mk L.dual.dual = LineBundleClass.mk L := by
    rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv]
  obtain ⟨eDD⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  have hDual : E.dual.obj = L.dual.dual.obj := (InvertibleSheaf.dual_obj L.dual).symm
  let eTwist : E.dual.obj ⊗ (canonicalSheaf k X).obj ≅ (canonicalSheaf k X).obj ⊗ L.obj :=
    whiskerRightIso (eqToIso hDual ≪≫ eDD) _ ≪≫ β_ _ _
  have hstep : ∀ q : ℕ, q ≤ d →
      (Subsingleton (Cohomology L.dual.obj q) ↔
        Subsingleton (Cohomology ((canonicalSheaf k X).obj ⊗ L.obj) (d - q))) := fun q hq ↦ by
    rw [show L.dual.obj = E.obj from rfl,
      ((serre_duality_amplitude_finrank_and_vanishing k X d E).2.2.1 q hq).2.1,
      subsingleton_cohomology_congr eTwist (d - q)]
  constructor
  · intro hPos q hqd
    exact (hstep q hqd.le).mpr (hPos (d - q) (by omega))
  · intro hDualVan q hq0
    by_cases hqd : q ≤ d
    · have hsub := (hstep (d - q) (Nat.sub_le d q)).mp (hDualVan (d - q) (by omega))
      rwa [Nat.sub_sub_self hqd] at hsub
    · let F : FiniteLocallyFreeSheaf X :=
        (InvertibleSheaf.toFiniteLocallyFree X).obj (canonicalSheaf k X) ⊗
          (InvertibleSheaf.toFiniteLocallyFree X).obj L
      exact (serre_duality_smooth_projective k X d F).2 q (by omega)

end SerreDualityCorollaries

section CurveSpecializations

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [X.IsProjectiveOver k]

/-- **Curve specialization (`d = 1`)**: for a smooth projective curve `X` over `k`,
`h^0(X, ω_{X/k}) = h^1(X, 𝒪_X)`, `h^1(X, ω_{X/k}) = h^0(X, 𝒪_X)`, and
`χ_{≤ 2}(X, ω_{X/k}) = -χ_{≤ 2}(X, 𝒪_X)`. -/
theorem serre_duality_curve_canonicalSheaf :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
    Module.finrank k (Cohomology (canonicalSheaf k X).obj 0) =
      Module.finrank k (Cohomology (𝟙_ X.Modules) 1) ∧
    Module.finrank k (Cohomology (canonicalSheaf k X).obj 1) =
      Module.finrank k (Cohomology (𝟙_ X.Modules) 0) ∧
    Scheme.Modules.eulerCharBelow k X (canonicalSheaf k X).obj 2 =
      -Scheme.Modules.eulerCharBelow k X (𝟙_ X.Modules) 2 := by
  let _ := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  obtain ⟨_, _, ⟨h1, h0⟩, hchi, _⟩ := serre_duality_invertible_structure_and_canonical k X 1
  exact ⟨h0, h1, by simpa using hchi⟩

end CurveSpecializations

end AlgebraicGeometry

end
