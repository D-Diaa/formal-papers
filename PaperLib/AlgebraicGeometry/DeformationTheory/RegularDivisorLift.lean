module

public import PaperLib.AlgebraicGeometry.DeformationTheory.EmbeddedHilbert
public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

import PaperLib.RingTheory.Flat.DualNumber
import TauCeti.RingTheory.Flat.QuotientRegular

/-!
# Dual-Number Flat Embedded Deformations and Nilpotent Regular Divisor Lifting

Building on `PaperLib.AlgebraicGeometry.DeformationTheory.EmbeddedHilbert`, this module proves
the equivalence between flatness over `DualNumber k` and `Ideal.IsEmbeddedSqZeroDeformation`,
constructs non-flat thickened-ideal counterexamples for proper ideals, and establishes nilpotent
regularity lifting and unobstructedness of regular effective Cartier divisors:

1. **Dual-number flatness equivalence and non-flat counterexample (`DualNumber`)**:
   Equipping `DualNumber P` with its canonical `DualNumber k`-algebra structure over a field `k`,
   we prove `Module.Flat (DualNumber k) (DualNumber P ⧸ ℐ) ↔ I₀.IsEmbeddedSqZeroDeformation ℐ`
   whenever `ℐ` projects onto `I₀`, deduce `DualNumber.flatEmbeddedDeformationEquiv`, and build
   for every `I₀ ≠ ⊤` the non-flat thickened ideal `DualNumber.badEmbeddedIdeal I₀` (`I₀ × P`)
   projecting onto `I₀` (specializing to `Ideal.span {Polynomial.X} ≤ k[X]`).
2. **Nilpotent regularity lifting and unobstructedness of regular divisors (`Module.Flat`)**:
   For a nilpotent ideal `K : Ideal A'`, a flat commutative `A'`-algebra `P'`, and `g' : P'`
   whose reduction `ḡ` in `P = P' ⧸ K.map (algebraMap A' P')` satisfies `IsSMulRegular P ḡ` with
   `P ⧸ Ideal.span {ḡ}` flat over `A' ⧸ K`, induction on nilpotency proves injectivity of
   `LinearMap.lTensor M (LinearMap.mulLeft A' g')` for every `A'`-module `M`, yielding
   `IsSMulRegular P' g'`, `Module.Flat A' (P' ⧸ Ideal.span {g'})`, the special-fiber reduction
   isomorphism `Ideal.quotientSpanReductionAlgEquiv`, and the `[Nontrivial]` witness deforming
   `X ∈ k[X]` to `X - C m ∈ A[X]` over any `A : TauCeti.Deformation.ArtinLocalAlg W k`.

## Main declarations

- `DualNumber.instAlgebraDualNumber`, `DualNumber.instIsScalarTowerDualNumber`,
  `DualNumber.flat_quotient_iff_isEmbeddedSqZeroDeformation`,
  `DualNumber.map_fstHom_eq_and_flat_iff_isEmbeddedSqZeroDeformation`,
  `DualNumber.flatEmbeddedDeformationEquiv`, `DualNumber.badEmbeddedIdeal`,
  `DualNumber.not_flat_quotient_badEmbeddedIdeal`,
  `DualNumber.not_flat_quotient_badEmbeddedIdeal_polynomial_X`.
- `Module.Flat.lTensor_mulLeft_injective_of_isNilpotent`,
  `Module.Flat.isSMulRegular_of_isNilpotent`,
  `Module.Flat.quotient_span_singleton_of_isNilpotent`,
  `Ideal.quotientSpanReductionAlgEquiv`,
  `Deformation.ArtinLocalAlg.isSMulRegular_and_flat_quotient_X_sub_C`.
-/

@[expose] public section
open DualNumber Polynomial TensorProduct TrivSqZeroExt

/-! ### 3. Equivalence with flatness over dual numbers and non-flat counterexamples -/

namespace DualNumber

section Algebra

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Canonical `R[ε]`-algebra structure on `A[ε]` induced by `(Algebra.ofId R A).dualNumberMap`,
acting as `(a + b ε) • (x, y) = (a • x, a • y + b • x)`. -/
scoped instance (priority := 900) instAlgebraDualNumber : Algebra R[ε] A[ε] :=
  ((Algebra.ofId R A).dualNumberMap).toRingHom.toAlgebra

/-- Definitional formula for `algebraMap R[ε] A[ε]` via `AlgHom.dualNumberMap`. -/
theorem algebraMap_dualNumber_def (r : R[ε]) :
    algebraMap R[ε] A[ε] r = (Algebra.ofId R A).dualNumberMap r := rfl

/-- First coordinate of `algebraMap R[ε] A[ε] r`. -/
@[scoped simp, scoped grind =]
theorem fst_algebraMap_dualNumber (r : R[ε]) :
    (algebraMap R[ε] A[ε] r).fst = algebraMap R A r.fst :=
  AlgHom.dualNumberMap_fst (Algebra.ofId R A) r

/-- Second coordinate of `algebraMap R[ε] A[ε] r`. -/
@[scoped simp, scoped grind =]
theorem snd_algebraMap_dualNumber (r : R[ε]) :
    (algebraMap R[ε] A[ε] r).snd = algebraMap R A r.snd :=
  AlgHom.dualNumberMap_snd (Algebra.ofId R A) r

/-- Compatible scalar tower `IsScalarTower R R[ε] A[ε]`. -/
scoped instance (priority := 900) instIsScalarTowerDualNumber : IsScalarTower R R[ε] A[ε] where
  smul_assoc r s z := by
    change (Algebra.ofId R A).dualNumberMap (r • s) * z =
      r • ((Algebra.ofId R A).dualNumberMap s * z)
    rw [AlgHom.map_smul_of_tower, smul_mul_assoc]

/-- Scalar multiplication by `eps : R[ε]` on `z : A[ε]` equals `inr z.fst`. -/
@[scoped simp, scoped grind =]
theorem eps_smul_dualNumber (z : A[ε]) : (eps : R[ε]) • z = inr z.fst := by
  change (Algebra.ofId R A).dualNumberMap eps * z = inr z.fst
  rw [AlgHom.dualNumberMap_eps]; ext <;> simp

end Algebra

section BadEmbeddedIdeal

variable {P : Type*} [CommRing P]

/-- The non-flat thickened ideal `ℐ_bad = I₀ × P = {z : P[ε] | z.fst ∈ I₀}` inside `P[ε]`, which
projects onto `I₀` on the special fiber while killing the entire `ε`-direction. -/
def badEmbeddedIdeal (I₀ : Ideal P) : Ideal P[ε] := I₀.comap (fstHom P P P).toRingHom

/-- Definitional formula for `DualNumber.badEmbeddedIdeal`. -/
theorem badEmbeddedIdeal_def (I₀ : Ideal P) :
    badEmbeddedIdeal I₀ = I₀.comap (fstHom P P P).toRingHom := rfl

/-- Membership criterion for `DualNumber.badEmbeddedIdeal I₀`. -/
@[simp, grind =]
theorem mem_badEmbeddedIdeal_iff {I₀ : Ideal P} {z : P[ε]} :
    z ∈ badEmbeddedIdeal I₀ ↔ z.fst ∈ I₀ := Iff.rfl

/-- For any proper ideal `I₀ ≠ ⊤`, `DualNumber.badEmbeddedIdeal I₀` is NOT an embedded square-zero
deformation of `I₀`. -/
theorem not_isEmbeddedSqZeroDeformation_badEmbeddedIdeal {I₀ : Ideal P}
    (hI₀ : I₀ ≠ ⊤) : ¬ I₀.IsEmbeddedSqZeroDeformation (badEmbeddedIdeal I₀) := by
  intro h
  have h1 : (1 : P) ∈ (I₀ • ⊤ : Submodule P P) := (h.2 1).mp (by simp)
  have hsmul : (I₀ • ⊤ : Submodule P P) = I₀ := by
    rw [Ideal.smul_top_eq_map]; exact Ideal.map_id I₀
  rw [hsmul] at h1
  exact hI₀ ((Ideal.eq_top_iff_one I₀).mpr h1)

/-- For any proper ideal `I₀ ≠ ⊤`, the quotient `P[ε] ⧸ badEmbeddedIdeal I₀` is nontrivial. -/
instance instNontrivialQuotientBadEmbeddedIdeal {I₀ : Ideal P}
    [Fact (I₀ ≠ ⊤)] : Nontrivial (P[ε] ⧸ badEmbeddedIdeal I₀) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [ne_eq, Ideal.eq_top_iff_one, mem_badEmbeddedIdeal_iff, fst_one, ← Ideal.eq_top_iff_one]
  exact Fact.out

end BadEmbeddedIdeal

section FlatEmbedded

variable {k P : Type*} [Field k] [CommRing P] [Algebra k P]

/-- Over a field `k` and a commutative `k`-algebra `P`, for any ideal `ℐ : Ideal P[ε]` whose first
projection equals `I₀ : Ideal P`, the quotient `P[ε] ⧸ ℐ` is flat over `k[ε]` if and only if `ℐ`
is an embedded square-zero deformation of `I₀` in `P[ε] = TrivSqZeroExt P P`. -/
theorem flat_quotient_iff_isEmbeddedSqZeroDeformation {I₀ : Ideal P} {ℐ : Ideal P[ε]}
    (hfst : ℐ.map (fstHom k P P).toRingHom = I₀) :
    Module.Flat k[ε] (P[ε] ⧸ ℐ) ↔ I₀.IsEmbeddedSqZeroDeformation ℐ := by
  have hfstP : ℐ.map (fstHom P P P).toRingHom = I₀ := hfst
  have hsmul_top : (I₀ • ⊤ : Submodule P P) = I₀ := by
    rw [Ideal.smul_top_eq_map]; exact Ideal.map_id I₀
  rw [Ideal.isEmbeddedSqZeroDeformation_of_map_fstHom_eq hfstP, hsmul_top,
    DualNumber.flat_iff_forall_eps_smul_eq_zero]
  have heps_mk (z : P[ε]) :
      (eps : k[ε]) • Ideal.Quotient.mk ℐ z = Ideal.Quotient.mk ℐ (inr z.fst) := by
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, Ideal.Quotient.mk_eq_mk,
      eps_smul_dualNumber]
  constructor
  · intro hflat y hy
    have hy0 : (eps : k[ε]) • Ideal.Quotient.mk ℐ (inl y) = 0 := by
      rw [heps_mk, fst_inl, Ideal.Quotient.eq_zero_iff_mem]; exact hy
    obtain ⟨w, hw⟩ := hflat (Ideal.Quotient.mk ℐ (inl y)) hy0
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [heps_mk] at hw
    have hsub : inl y - inr z.fst ∈ ℐ := Ideal.Quotient.eq.mp hw
    rw [← hfst]; simpa using Ideal.mem_map_of_mem (fstHom k P P).toRingHom hsub
  · intro hemb q hq
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [heps_mk, Ideal.Quotient.eq_zero_iff_mem] at hq
    have hzfst : z.fst ∈ I₀ := hemb z.fst hq
    rw [← hfst] at hzfst
    obtain ⟨w, hw, hwfst⟩ := (Ideal.mem_map_iff_of_surjective (fstHom k P P).toRingHom
      fun r ↦ ⟨inl r, rfl⟩).mp hzfst
    refine ⟨Ideal.Quotient.mk ℐ (inl (z.snd - w.snd)), ?_⟩
    rw [heps_mk, fst_inl, Ideal.Quotient.eq]
    have heq : z - inr (z.snd - w.snd) = w := by
      ext
      · have hwfst' : w.fst = z.fst := hwfst
        simpa using hwfst'.symm
      · simp
    rwa [heq]

/-- Combined equivalence: an ideal `ℐ : Ideal P[ε]` projects onto `I₀` with `P[ε] ⧸ ℐ` flat over
`k[ε]` if and only if `I₀.IsEmbeddedSqZeroDeformation ℐ`. -/
theorem map_fstHom_eq_and_flat_iff_isEmbeddedSqZeroDeformation (I₀ : Ideal P) (ℐ : Ideal P[ε]) :
    (ℐ.map (fstHom k P P).toRingHom = I₀ ∧ Module.Flat k[ε] (P[ε] ⧸ ℐ)) ↔
      I₀.IsEmbeddedSqZeroDeformation ℐ :=
  ⟨fun ⟨hfst, hflat⟩ ↦ (flat_quotient_iff_isEmbeddedSqZeroDeformation hfst).mp hflat,
    fun h ↦ ⟨h.1, (flat_quotient_iff_isEmbeddedSqZeroDeformation h.1).mpr h⟩⟩

/-- Canonical `(P ⧸ I₀)`-linear isomorphism identifying `(P ⧸ (I₀ • ⊤ : Submodule P P))` with
`P ⧸ I₀`. -/
def quotSMulTopEquivQuotient (I₀ : Ideal P) :
    (P ⧸ (I₀ • ⊤ : Submodule P P)) ≃ₗ[P ⧸ I₀] (P ⧸ I₀) := by
  have hsmul : (I₀ • ⊤ : Submodule P P) = I₀ := by
    rw [Ideal.smul_top_eq_map]; exact Ideal.map_id I₀
  exact
    { (Submodule.quotEquivOfEq (I₀ • ⊤ : Submodule P P) I₀ hsmul) with
      map_smul' := fun b q ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rfl }

/-- Action of `DualNumber.quotSMulTopEquivQuotient I₀` on a quotient class. -/
@[grind =]
theorem quotSMulTopEquivQuotient_mk (I₀ : Ideal P) (x : P) :
    quotSMulTopEquivQuotient I₀ (Submodule.Quotient.mk x) = Ideal.Quotient.mk I₀ x := rfl

/-- Action of `(DualNumber.quotSMulTopEquivQuotient I₀).symm` on a quotient class. -/
@[grind =]
theorem quotSMulTopEquivQuotient_symm_mk (I₀ : Ideal P) (x : P) :
    (quotSMulTopEquivQuotient I₀).symm (Ideal.Quotient.mk I₀ x) = Submodule.Quotient.mk x := rfl

end FlatEmbedded
end DualNumber
end

public section
open DualNumber Polynomial TensorProduct TrivSqZeroExt
namespace DualNumber
section FlatEmbedded
variable {k P : Type*} [Field k] [CommRing P] [Algebra k P]

variable (k) in
/-- Canonical bijection between flat embedded deformations of `I₀ : Ideal P` over `k[ε]`
(`{ℐ : Ideal P[ε] // ℐ.map (fstHom k P P : P[ε] →+* P) = I₀ ∧ Module.Flat k[ε] (P[ε] ⧸ ℐ)}`) and
the intrinsic normal module `I₀.IntrinsicNormalModule`. -/
@[expose] noncomputable def flatEmbeddedDeformationEquiv (I₀ : Ideal P) :
    {ℐ : Ideal P[ε] // ℐ.map (fstHom k P P : P[ε] →+* P) = I₀ ∧ Module.Flat k[ε] (P[ε] ⧸ ℐ)} ≃
      I₀.IntrinsicNormalModule :=
  (Equiv.subtypeEquivRight fun ℐ ↦
    map_fstHom_eq_and_flat_iff_isEmbeddedSqZeroDeformation (k := k) I₀ ℐ).trans
    ((I₀.embeddedSqZeroDeformationEquiv P).symm.trans
      (Ideal.NormalModule.congr (quotSMulTopEquivQuotient I₀)).toEquiv)

variable (k) in
/-- Definitional characterization of `DualNumber.flatEmbeddedDeformationEquiv`. -/
theorem flatEmbeddedDeformationEquiv_def (I₀ : Ideal P)
    (ℐ : {ℐ : Ideal P[ε] //
      ℐ.map (fstHom k P P : P[ε] →+* P) = I₀ ∧ Module.Flat k[ε] (P[ε] ⧸ ℐ)}) :
    flatEmbeddedDeformationEquiv k I₀ ℐ =
      Ideal.NormalModule.congr (quotSMulTopEquivQuotient I₀)
        (Ideal.normalOfEmbeddedSqZeroDeformation
          ((flat_quotient_iff_isEmbeddedSqZeroDeformation ℐ.2.1).mp ℐ.2.2)) := rfl

variable (k) in
/-- Underlying ideal of `(DualNumber.flatEmbeddedDeformationEquiv k I₀).symm φ`. -/
@[simp, grind =]
theorem flatEmbeddedDeformationEquiv_symm_apply_coe (I₀ : Ideal P) (φ : I₀.IntrinsicNormalModule) :
    ((flatEmbeddedDeformationEquiv k I₀).symm φ : Ideal P[ε]) =
      Ideal.embeddedSqZeroDeformationOfNormal
        ((Ideal.NormalModule.congr (quotSMulTopEquivQuotient I₀)).symm φ) := rfl

end FlatEmbedded
end DualNumber
end

@[expose] public section
open DualNumber Polynomial TensorProduct TrivSqZeroExt
namespace DualNumber
section FlatEmbedded
variable {k P : Type*} [Field k] [CommRing P] [Algebra k P]

variable (k) in
/-- `(DualNumber.flatEmbeddedDeformationEquiv k I₀).symm` sends `0` to the trivial deformation. -/
@[grind =]
theorem flatEmbeddedDeformationEquiv_symm_zero_coe (I₀ : Ideal P) :
    ((flatEmbeddedDeformationEquiv k I₀).symm 0 : Ideal P[ε]) =
      I₀.trivialEmbeddedSqZeroDeformation P := by
  rw [flatEmbeddedDeformationEquiv_symm_apply_coe, map_zero,
    Ideal.embeddedSqZeroDeformationOfNormal_zero]

/-- For every ideal `I₀ : Ideal P`, `DualNumber.badEmbeddedIdeal I₀` projects onto `I₀` under
`fstHom`. -/
@[simp, grind =]
theorem map_fstHom_badEmbeddedIdeal (I₀ : Ideal P) :
    (badEmbeddedIdeal I₀).map (fstHom k P P : P[ε] →+* P) = I₀ := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]; intro z hz; exact hz
  · intro x hx
    have hmem : (inl x : P[ε]) ∈ badEmbeddedIdeal I₀ := hx
    simpa using Ideal.mem_map_of_mem (fstHom k P P : P[ε] →+* P) hmem

/-- For any proper ideal `I₀ ≠ ⊤` of a commutative `k`-algebra `P`, `badEmbeddedIdeal I₀` projects
onto `I₀` yet `P[ε] ⧸ badEmbeddedIdeal I₀` is NOT flat over `k[ε]`. -/
theorem not_flat_quotient_badEmbeddedIdeal {I₀ : Ideal P} (hI₀ : I₀ ≠ ⊤) :
    ¬ Module.Flat k[ε] (P[ε] ⧸ badEmbeddedIdeal I₀) := by
  rw [flat_quotient_iff_isEmbeddedSqZeroDeformation (map_fstHom_badEmbeddedIdeal (k := k) I₀)]
  exact not_isEmbeddedSqZeroDeformation_badEmbeddedIdeal hI₀

variable (k) in
/-- Concrete counterexample over `P = k[X]` for any field `k`: the ideal
`badEmbeddedIdeal (Ideal.span {X})` in `(k[X])[ε]` projects onto `Ideal.span {X}` with nontrivial
quotient, while `(k[X])[ε] ⧸ badEmbeddedIdeal (Ideal.span {X})` fails to be flat over `k[ε]`,
contrasting with the flat trivial deformation `Ideal.trivialEmbeddedSqZeroDeformation`. -/
theorem not_flat_quotient_badEmbeddedIdeal_polynomial_X :
    let I₀ : Ideal k[X] := Ideal.span {X}
    (badEmbeddedIdeal I₀).map (fstHom k k[X] k[X] : (k[X])[ε] →+* k[X]) = I₀ ∧
      Nontrivial ((k[X])[ε] ⧸ badEmbeddedIdeal I₀) ∧
      ¬ Module.Flat k[ε] ((k[X])[ε] ⧸ badEmbeddedIdeal I₀) ∧
      Module.Flat k[ε] ((k[X])[ε] ⧸ I₀.trivialEmbeddedSqZeroDeformation k[X]) := by
  intro I₀
  have hne : I₀ ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    exact not_dvd_of_natDegree_lt one_ne_zero (by simp)
  have htriv := I₀.isEmbeddedSqZeroDeformation_trivial k[X]
  refine ⟨map_fstHom_badEmbeddedIdeal I₀, ?_, not_flat_quotient_badEmbeddedIdeal hne,
    (flat_quotient_iff_isEmbeddedSqZeroDeformation htriv.1).mpr htriv⟩
  exact Ideal.Quotient.nontrivial_iff.mpr (by
    rw [ne_eq, Ideal.eq_top_iff_one, mem_badEmbeddedIdeal_iff, fst_one, ← Ideal.eq_top_iff_one]
    exact hne)

end FlatEmbedded

end DualNumber

/-! ### 4. Nilpotent regularity lifting and unobstructedness of regular divisors -/

section NilpotentRegularityLifting

namespace Module.Flat

universe u v w

variable {A' : Type u} {P' : Type v} [CommRing A'] [CommRing P'] [Algebra A' P']

private noncomputable def quotKilledTensorEquiv {K : Ideal A'} (M : Type w) [AddCommGroup M]
    [Module A' M] (hK : ∀ a ∈ K, ∀ m : M, a • m = 0) :
    (M ⊗[A'] P') ≃ₗ[A']
      ((M ⧸ (K • ⊤ : Submodule A' M)) ⊗[A' ⧸ K] (P' ⧸ K.map (algebraMap A' P'))) := by
  have hbot : (K • ⊤ : Submodule A' M) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    refine Submodule.smul_induction_on hx (fun a ha m _ ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [Submodule.mem_bot, hK a ha m]
    · exact Submodule.add_mem _ hu hv
  let Q := M ⧸ (K • ⊤ : Submodule A' M)
  let P := P' ⧸ K.map (algebraMap A' P')
  let eM : M ≃ₗ[A'] Q :=
    (Submodule.quotEquivOfEqBot ⊥ rfl).symm.trans (Submodule.quotEquivOfEq _ _ hbot.symm)
  let eCancel : Q ⊗[A' ⧸ K] ((A' ⧸ K) ⊗[A'] P') ≃ₗ[A' ⧸ K] Q ⊗[A'] P' :=
    AlgebraTensorModule.cancelBaseChange A' (A' ⧸ K) (A' ⧸ K) Q P'
  let eP : (A' ⧸ K) ⊗[A'] P' ≃ₗ[A' ⧸ K] P :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor P' K).symm.toLinearEquiv
  exact (eM.rTensor P').trans ((eCancel.symm.trans (eP.lTensor Q)).restrictScalars A')

private lemma quotKilledTensorEquiv_tmul {K : Ideal A'} (M : Type w) [AddCommGroup M]
    [Module A' M] (hK : ∀ a ∈ K, ∀ m : M, a • m = 0) (m : M) (p : P') :
    quotKilledTensorEquiv (P' := P') M hK (m ⊗ₜ[A'] p) =
      Submodule.Quotient.mk m ⊗ₜ[A' ⧸ K] Ideal.Quotient.mk (K.map (algebraMap A' P')) p := by
  have hp : (Algebra.TensorProduct.quotIdealMapEquivQuotTensor P' K).symm (1 ⊗ₜ[A'] p) =
      Ideal.Quotient.mk (K.map (algebraMap A' P')) p := by
    rw [← Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk P' K p, AlgEquiv.symm_apply_apply]
  simp [quotKilledTensorEquiv, hp]

private lemma lTensor_mulLeft_injective_of_pow_smul_eq_bot [Module.Flat A' P'] {K : Ideal A'}
    {g' : P'}
    (hg : IsSMulRegular (P' ⧸ K.map (algebraMap A' P'))
      (Ideal.Quotient.mk (K.map (algebraMap A' P')) g'))
    [Module.Flat (A' ⧸ K)
      ((P' ⧸ K.map (algebraMap A' P')) ⧸
        Ideal.span {Ideal.Quotient.mk (K.map (algebraMap A' P')) g'})] :
    ∀ (m : ℕ) (M : Type w) [AddCommGroup M] [Module A' M],
      (K ^ m • ⊤ : Submodule A' M) = ⊥ →
      Function.Injective (LinearMap.lTensor M (LinearMap.mulLeft A' g')) := by
  intro m
  induction m with
  | zero =>
    intro M _ _ hbot
    have hsub : Subsingleton M := by
      rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hbot
      refine ⟨fun x y ↦ ?_⟩
      have hx : x = 0 := (Submodule.mem_bot (R := A')).mp (hbot ▸ Submodule.mem_top)
      have hy : y = 0 := (Submodule.mem_bot (R := A')).mp (hbot ▸ Submodule.mem_top)
      rw [hx, hy]
    intro z₁ z₂ _; exact Subsingleton.elim z₁ z₂
  | succ m ih =>
    intro M _ _ hbot
    let N : Submodule A' M := K • ⊤
    have hN_pow : (K ^ m • ⊤ : Submodule A' N) = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      have hmap : Submodule.map N.subtype (K ^ m • ⊤ : Submodule A' N) ≤ K ^ (m + 1) • ⊤ := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype,
          pow_add, pow_one, mul_smul]
      have hx' : (x : M) ∈ (K ^ (m + 1) • ⊤ : Submodule A' M) :=
        hmap (Submodule.mem_map_of_mem hx)
      rw [hbot, Submodule.mem_bot] at hx'
      exact (Submodule.mem_bot (R := A')).mpr (Subtype.ext hx')
    have hinjN : Function.Injective (LinearMap.lTensor N (LinearMap.mulLeft A' g')) :=
      ih N hN_pow
    let Q := M ⧸ N
    have hK_Q : ∀ a ∈ K, ∀ q : Q, a • q = 0 := fun a ha q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    let QQ := Q ⧸ (K • ⊤ : Submodule A' Q)
    let gbar : P' ⧸ K.map (algebraMap A' P') := Ideal.Quotient.mk (K.map (algebraMap A' P')) g'
    let e := quotKilledTensorEquiv (P' := P') Q hK_Q
    have hinjQ : Function.Injective (LinearMap.lTensor Q (LinearMap.mulLeft A' g')) := by
      have hcomm :
          (LinearMap.lTensor QQ (LinearMap.mulLeft (A' ⧸ K) gbar)).restrictScalars A' ∘ₗ
            e.toLinearMap =
          e.toLinearMap ∘ₗ LinearMap.lTensor Q (LinearMap.mulLeft A' g') := by
        ext q p; simp [e, gbar, quotKilledTensorEquiv_tmul, ← map_mul]
      have hinjQQ : Function.Injective
          (LinearMap.lTensor QQ (LinearMap.mulLeft (A' ⧸ K) gbar)) :=
        Module.Flat.lTensor_mulLeft_injective_of_quotient_span_singleton hg QQ
      intro z₁ z₂ hz
      exact e.injective (hinjQQ ((LinearMap.congr_fun hcomm z₁).trans
        ((congrArg e hz).trans (LinearMap.congr_fun hcomm z₂).symm)))
    have hexact_rTensor : Function.Exact (N.subtype.rTensor P') (N.mkQ.rTensor P') :=
      _root_.rTensor_exact P' (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective
    have hinj_sub : Function.Injective (N.subtype.rTensor P') :=
      Module.Flat.rTensor_preserves_injective_linearMap N.subtype N.injective_subtype
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hcommQ :
        LinearMap.lTensor Q (LinearMap.mulLeft A' g') ∘ₗ N.mkQ.rTensor P' =
          N.mkQ.rTensor P' ∘ₗ LinearMap.lTensor M (LinearMap.mulLeft A' g') :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hzQ : LinearMap.lTensor Q (LinearMap.mulLeft A' g') (N.mkQ.rTensor P' z) = 0 := by
      have h := LinearMap.congr_fun hcommQ z
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero] at h; exact h
    obtain ⟨w, rfl⟩ := (hexact_rTensor z).mp (hinjQ (hzQ.trans (map_zero _).symm))
    have hcommN :
        N.subtype.rTensor P' ∘ₗ LinearMap.lTensor N (LinearMap.mulLeft A' g') =
          LinearMap.lTensor M (LinearMap.mulLeft A' g') ∘ₗ N.subtype.rTensor P' :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hw0 : N.subtype.rTensor P' (LinearMap.lTensor N (LinearMap.mulLeft A' g') w) = 0 := by
      have h := LinearMap.congr_fun hcommN w
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hz] at h; exact h
    have hw : w = 0 := hinjN (hinj_sub (hw0.trans (map_zero _).symm) |>.trans (map_zero _).symm)
    rw [hw, map_zero]

/-- **Universal regularity lifting across nilpotent ideals**: if `K : Ideal A'` is nilpotent,
`P'` is a flat commutative `A'`-algebra, and `g' : P'` reduces to a nonzerodivisor `ḡ` on
`P = P' ⧸ K.map (algebraMap A' P')` such that `P ⧸ Ideal.span {ḡ}` is flat over `A' ⧸ K`, then
`LinearMap.lTensor M (LinearMap.mulLeft A' g')` is injective for every `A'`-module `M`. -/
theorem lTensor_mulLeft_injective_of_isNilpotent [Module.Flat A' P'] {K : Ideal A'}
    (hK : IsNilpotent K) {g' : P'}
    (hg : IsSMulRegular (P' ⧸ K.map (algebraMap A' P'))
      (Ideal.Quotient.mk (K.map (algebraMap A' P')) g'))
    [Module.Flat (A' ⧸ K)
      ((P' ⧸ K.map (algebraMap A' P')) ⧸
        Ideal.span {Ideal.Quotient.mk (K.map (algebraMap A' P')) g'})]
    (M : Type w) [AddCommGroup M] [Module A' M] :
    Function.Injective (LinearMap.lTensor M (LinearMap.mulLeft A' g')) := by
  obtain ⟨m, hm⟩ := hK
  refine lTensor_mulLeft_injective_of_pow_smul_eq_bot hg m M ?_
  rw [hm, Ideal.zero_eq_bot, Submodule.bot_smul]

/-- **Nilpotent regularity lifting**: under the hypotheses of
`Module.Flat.lTensor_mulLeft_injective_of_isNilpotent`, `g'` is a nonzerodivisor (`IsSMulRegular`)
on `P'`. -/
theorem isSMulRegular_of_isNilpotent [Module.Flat A' P'] {K : Ideal A'} (hK : IsNilpotent K)
    {g' : P'}
    (hg : IsSMulRegular (P' ⧸ K.map (algebraMap A' P'))
      (Ideal.Quotient.mk (K.map (algebraMap A' P')) g'))
    [Module.Flat (A' ⧸ K)
      ((P' ⧸ K.map (algebraMap A' P')) ⧸
        Ideal.span {Ideal.Quotient.mk (K.map (algebraMap A' P')) g'})] :
    IsSMulRegular P' g' := by
  have hinj := lTensor_mulLeft_injective_of_isNilpotent hK hg A'
  intro p₁ p₂ hp
  apply (TensorProduct.lid A' P').symm.injective
  apply hinj
  change LinearMap.lTensor A' (LinearMap.mulLeft A' g') (1 ⊗ₜ[A'] p₁) =
    LinearMap.lTensor A' (LinearMap.mulLeft A' g') (1 ⊗ₜ[A'] p₂)
  simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
  exact congrArg (1 ⊗ₜ[A'] ·) hp

/-- **Flatness of lifted principal quotients across nilpotent ideals**: under the hypotheses of
`Module.Flat.lTensor_mulLeft_injective_of_isNilpotent`, the lifted principal quotient
`P' ⧸ Ideal.span {g'}` is flat over `A'`. -/
theorem quotient_span_singleton_of_isNilpotent [Module.Flat A' P'] {K : Ideal A'}
    (hK : IsNilpotent K) {g' : P'}
    (hg : IsSMulRegular (P' ⧸ K.map (algebraMap A' P'))
      (Ideal.Quotient.mk (K.map (algebraMap A' P')) g'))
    [Module.Flat (A' ⧸ K)
      ((P' ⧸ K.map (algebraMap A' P')) ⧸
        Ideal.span {Ideal.Quotient.mk (K.map (algebraMap A' P')) g'})] :
    Module.Flat A' (P' ⧸ Ideal.span {g'}) :=
  quotient_span_singleton_of_lTensor_mulLeft_injective g' fun I _ ↦
    lTensor_mulLeft_injective_of_isNilpotent hK hg (A' ⧸ I)

end Module.Flat

namespace Ideal

/-- Canonical `(A' ⧸ K)`-algebra isomorphism identifying the special-fiber reduction
`(P' ⧸ Ideal.span {g'}) ⧸ K.map (algebraMap A' (P' ⧸ Ideal.span {g'}))` of a lifted principal
divisor with `(P' ⧸ K.map (algebraMap A' P')) ⧸ Ideal.span {ḡ}`. -/
noncomputable def quotientSpanReductionAlgEquiv {A' : Type*} [CommRing A'] (K : Ideal A')
    (P' : Type*) [CommRing P'] [Algebra A' P'] (g' : P') :
    ((P' ⧸ Ideal.span {g'}) ⧸ K.map (algebraMap A' (P' ⧸ Ideal.span {g'}))) ≃ₐ[A' ⧸ K]
      (P' ⧸ K.map (algebraMap A' P')) ⧸
        Ideal.span {Ideal.Quotient.mk (K.map (algebraMap A' P')) g'} := by
  have h1 : K.map (algebraMap A' (P' ⧸ Ideal.span {g'})) =
      (K.map (algebraMap A' P')).map (Ideal.Quotient.mkₐ A' (Ideal.span {g'})) := by
    have halg : algebraMap A' (P' ⧸ Ideal.span {g'}) =
        (Ideal.Quotient.mk (Ideal.span {g'})).comp (algebraMap A' P') := rfl
    rw [halg, ← Ideal.map_map]; rfl
  have h2 : (Ideal.span {g'} : Ideal P').map
      (Ideal.Quotient.mkₐ A' (K.map (algebraMap A' P'))) =
      Ideal.span {Ideal.Quotient.mk (K.map (algebraMap A' P')) g'} := by
    change (Ideal.span {g'} : Ideal P').map (Ideal.Quotient.mk (K.map (algebraMap A' P'))) = _
    rw [Ideal.map_span, Set.image_singleton]
  let e : ((P' ⧸ Ideal.span {g'}) ⧸ K.map (algebraMap A' (P' ⧸ Ideal.span {g'}))) ≃ₐ[A']
      (P' ⧸ K.map (algebraMap A' P')) ⧸
        Ideal.span {Ideal.Quotient.mk (K.map (algebraMap A' P')) g'} :=
    (Ideal.quotientEquivAlgOfEq A' h1).trans
      ((DoubleQuot.quotQuotEquivCommₐ A' (Ideal.span {g'}) (K.map (algebraMap A' P'))).trans
        (Ideal.quotientEquivAlgOfEq A' h2))
  exact AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective e

/-- Action of `Ideal.quotientSpanReductionAlgEquiv K P' g'` on a double-quotient class. -/
@[simp, grind =]
theorem quotientSpanReductionAlgEquiv_mk_mk {A' : Type*} [CommRing A'] (K : Ideal A')
    (P' : Type*) [CommRing P'] [Algebra A' P'] (g' : P') (p : P') :
    quotientSpanReductionAlgEquiv K P' g'
        (Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {g'}) p)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk (K.map (algebraMap A' P')) p) := rfl

/-- Action of `(Ideal.quotientSpanReductionAlgEquiv K P' g').symm` on a double-quotient class. -/
@[simp, grind =]
theorem quotientSpanReductionAlgEquiv_symm_mk_mk {A' : Type*} [CommRing A'] (K : Ideal A')
    (P' : Type*) [CommRing P'] [Algebra A' P'] (g' : P') (p : P') :
    (quotientSpanReductionAlgEquiv K P' g').symm
        (Ideal.Quotient.mk _ (Ideal.Quotient.mk (K.map (algebraMap A' P')) p)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {g'}) p) := rfl

end Ideal

namespace Deformation.ArtinLocalAlg

open TauCeti.Deformation (ArtinLocalAlg)

variable {W k : Type*} [CommRing W] [Field k] [Algebra W k]

/-- `[Nontrivial]` unobstructed regular-divisor witness over any object `A : ArtinLocalAlg W k`
and maximal-ideal deformation parameter `m ∈ maximalIdeal A.obj.left`: deforming `X ∈ k[X]` to
`X - C m ∈ A.obj.left[X]` yields a regular element on `A.obj.left[X]` whose quotient
`A.obj.left[X] ⧸ Ideal.span {X - C m}` is nontrivial and flat over `A.obj.left` and reduces modulo
`maximalIdeal A.obj.left` to the special fiber `(A.obj.left ⧸ maximalIdeal A.obj.left)[X] ⧸ (X)` via
`Module.Flat.isSMulRegular_of_isNilpotent` and
`Module.Flat.quotient_span_singleton_of_isNilpotent`. -/
theorem isSMulRegular_and_flat_quotient_X_sub_C (A : ArtinLocalAlg W k) {m : A.obj.left}
    (hm : m ∈ IsLocalRing.maximalIdeal A.obj.left) :
    let K : Ideal A.obj.left := IsLocalRing.maximalIdeal A.obj.left
    let P' := Polynomial A.obj.left
    let g' : P' := X - C m
    IsNilpotent K ∧
      IsSMulRegular P' g' ∧
      Module.Flat A.obj.left (P' ⧸ Ideal.span {g'}) ∧
      Nontrivial (P' ⧸ Ideal.span {g'}) ∧
      Nonempty (((P' ⧸ Ideal.span {g'}) ⧸ K.map (algebraMap A.obj.left (P' ⧸ Ideal.span {g'})))
        ≃ₐ[A.obj.left ⧸ K]
        (P' ⧸ K.map (algebraMap A.obj.left P')) ⧸
          Ideal.span {Ideal.Quotient.mk (K.map (algebraMap A.obj.left P')) g'}) := by
  intro K P' g'
  have hK : IsNilpotent K := by
    change IsNilpotent (IsLocalRing.maximalIdeal A.obj.left)
    rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsArtinianRing.isNilpotent_jacobson A.obj.left
  let P := P' ⧸ K.map (algebraMap A.obj.left P')
  let eRing : Polynomial (A.obj.left ⧸ K) ≃+* P :=
    Ideal.polynomialQuotientEquivQuotientPolynomial K
  have hgbar_eq : Ideal.Quotient.mk (K.map (algebraMap A.obj.left P')) g' = eRing X := by
    have hCm : Ideal.Quotient.mk (K.map (algebraMap A.obj.left P')) (C m) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem (algebraMap A.obj.left P') hm
    have heX : K.polynomialQuotientEquivQuotientPolynomial X = Ideal.Quotient.mk (K.map C) X := by
      have hmap : Polynomial.map (Ideal.Quotient.mk K) X = X := Polynomial.map_X _
      rw [← hmap, Ideal.polynomialQuotientEquivQuotientPolynomial_map_mk]
    change Ideal.Quotient.mk (K.map (algebraMap A.obj.left P')) (X - C m) = eRing X
    rw [map_sub, hCm, sub_zero]
    exact heX.symm
  have hX_reg : IsLeftRegular (X : Polynomial (A.obj.left ⧸ K)) :=
    (monic_X (R := A.obj.left ⧸ K)).isRegular.left
  have hgbar_reg : IsSMulRegular P (Ideal.Quotient.mk (K.map (algebraMap A.obj.left P')) g') := by
    rw [hgbar_eq]
    intro y₁ y₂ hy
    obtain ⟨q₁, rfl⟩ := eRing.surjective y₁
    obtain ⟨q₂, rfl⟩ := eRing.surjective y₂
    change eRing X * eRing q₁ = eRing X * eRing q₂ at hy
    rw [← map_mul, ← map_mul] at hy
    exact congrArg eRing (hX_reg (eRing.injective hy))
  let _ : Field (A.obj.left ⧸ K) := Ideal.Quotient.field K
  exact ⟨hK,
    Module.Flat.isSMulRegular_of_isNilpotent hK hgbar_reg,
    Module.Flat.quotient_span_singleton_of_isNilpotent hK hgbar_reg,
    (Polynomial.quotientSpanXSubCAlgEquiv m).symm.injective.nontrivial,
    ⟨Ideal.quotientSpanReductionAlgEquiv K P' g'⟩⟩

end Deformation.ArtinLocalAlg

end NilpotentRegularityLifting
