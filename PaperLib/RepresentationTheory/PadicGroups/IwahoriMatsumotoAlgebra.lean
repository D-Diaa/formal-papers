module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.ConvBasis
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.BasisUnits
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.HeckePresentation
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.DominantCoweight
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.LatticeTwists
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.BernsteinLattice
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.CoweightInvariants
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.BernsteinCenter
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.PadicWitnesses
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# The Iwahori–Matsumoto Hecke Algebra, Bernstein Presentation, and Center Theorem

This headline module synthesizes the Bruhat–Iwahori double-coset basis
(`PadicGroups.iwahoriConvMatsumotoBasis`), the abstract Iwahori–Matsumoto generators-and-relations
algebra (`PadicGroups.AffineHeckePresentation`), the Bernstein–Lusztig coweight lattice basis and
Demazure commutation theory (`PadicGroups.bernsteinLeftBasis`,
`PadicGroups.bernsteinLusztig_commutation`), and the spherical Hecke corner isomorphism
(`PadicGroups.iwahoriSphericalCornerAlgEquiv`) on the concrete convolution algebra
`PadicGroups.IwahoriConvHecke F n R = 𝕋 (⊤) (iwahoriSubgroup F n) R` of `GL_n(F)` over any
non-archimedean local field `F`:

1. **Iwahori–Matsumoto Presentation Theorem**: for any uniformizer `ϖ` of `F` and commutative ring
   `R`, `PadicGroups.iwahoriConvPresentationAlgEquiv` establishes the canonical `R`-algebra
   isomorphism `AffineHeckePresentation R (Nat.card 𝓀[F]) n ≃ₐ[R] IwahoriConvHecke F n R`, together
   with the index and sign characters (`PadicGroups.iwahoriConvIndexChar`,
   `PadicGroups.iwahoriConvSignChar`) and invertibility of every `heckeConvT F ϖ R w` whenever
   `(Nat.card 𝓀[F] : R)` is a unit.
2. **General Basis-to-Bernstein Bridge**: for any field `K`, unit `qHalf : Kˣ`, and
   `H : IwahoriMatsumotoBasis K ((qHalf : K) ^ 2) n A`, `PadicGroups.bernsteinLusztigFromBasis`
   canonically equips `A` with a `BernsteinLusztigPresentation K ((qHalf : K) ^ 2) n A`.
3. **Bernstein's Center Theorem, Flag-Manifold Index, and Satake Corner Isomorphism**: over `ℂ`,
   using `PadicGroups.localFieldQHalf F`, we instantiate
   `PadicGroups.iwahoriConvBernsteinPresentation`, establish Bernstein's center isomorphism
   `PadicGroups.iwahoriBernsteinCenterIso : Z(ℋ_ℂ(GL_n(F), I)) ≃ₐ[ℂ] ℂ[X_*(T_n)]^{S_n}`, prove the
   flag-manifold index formula `[GL_n(𝒪_F) : I_n(F)] = poincareSum (Nat.card 𝓀[F]) n`, and construct
   `PadicGroups.iwahoriCenterEquivSphericalHecke` and
   `PadicGroups.sphericalHeckeSatakeIso : SphericalConvHecke F n ℂ ≃ₐ[ℂ] ℂ[X_*(T_n)]^{S_n}`.
4. **Concrete `ℚ_p` Specializations and Mod-`p` Non-Invertibility Sharpness**: explicit `ℚ_2`,
   `ℚ_3`, and general `ℚ_p` theorems (`[GL_2(ℤ_p) : I_2(ℚ_p)] = p + 1`) together with
   natural-characteristic non-invertibility of `T_{s_0}` in `IwahoriConvHecke ℚ_[p] 2 (ZMod p)`.

## Main declarations

* `PadicGroups.iwahoriConvPresentationAlgEquiv`, `PadicGroups.iwahoriConvIndexChar`,
  `PadicGroups.iwahoriConvSignChar`, `PadicGroups.isUnit_heckeConvT_of_isUnit_card`,
  `PadicGroups.isUnit_heckeConvT_charZero`
* `PadicGroups.bernsteinLusztigFromBasis`, `PadicGroups.localFieldQHalf`,
  `PadicGroups.iwahoriConvBernsteinPresentation`
* `PadicGroups.iwahoriBernsteinCenterIso`, `PadicGroups.iwahoriSphericalRelIndex_eq_poincareSum`,
  `PadicGroups.iwahoriConvBernsteinPresentation_sphericalIdem_eq`,
  `PadicGroups.iwahoriCenterEquivSphericalHecke`, `PadicGroups.sphericalHeckeSatakeIso`,
  `PadicGroups.sphericalHecke_mul_comm`
* `PadicGroups.poincareSum_rank_two`, `PadicGroups.padicGL2_sphericalRelIndex`,
  `PadicGroups.padicTwo_iwahoriMatsumoto_synthesis`,
  `PadicGroups.padicThree_iwahoriMatsumoto_synthesis`,
  `PadicGroups.sharpness_modP_heckeConvT_not_isUnit`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHES 25, 5–48.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
* D. Bump (1997), *Automorphic Forms and Representations*, Cambridge University Press,
  Sections 4.6–4.7.
-/

@[expose] public section

namespace PadicGroups

open Matrix ValuativeRel IsLocalRing DoubleCoset
open scoped Pointwise HeckeCosetModule AffineHeckePresentation

/-! ### 1. The Iwahori–Matsumoto Generators-and-Relations Theorem and Basis Units -/

section PresentationAndCharacters

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma one_le_residueField_card : 1 ≤ Nat.card 𝓀[F] :=
  Nat.le_of_lt Finite.one_lt_card

/-- **Iwahori–Matsumoto Presentation Theorem**: over any non-archimedean local field `F` with
uniformizer `ϖ` and any commutative ring `R`, the abstract affine Hecke presentation at parameter
`q = (Nat.card 𝓀[F] : R)` is canonically isomorphic as an `R`-algebra to the concrete double-coset
convolution algebra `IwahoriConvHecke F n R`. -/
noncomputable def iwahoriConvPresentationAlgEquiv {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) :
    AffineHeckePresentation R (Nat.card 𝓀[F]) n ≃ₐ[R] IwahoriConvHecke F n R :=
  affineHeckeToBasisAlgEquiv (iwahoriConvMatsumotoBasis F hϖ R n)

@[simp]
theorem iwahoriConvPresentationAlgEquiv_wordT {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) (w : ExtendedAffineWeyl n) :
    iwahoriConvPresentationAlgEquiv F hϖ R n
        (AffineHeckePresentation.wordT R (Nat.card 𝓀[F]) w) =
      heckeConvT F ϖ R w := by
  unfold iwahoriConvPresentationAlgEquiv
  rw [affineHeckeToBasisAlgEquiv_wordT, iwahoriConvMatsumotoBasis_basis_apply]

@[simp]
theorem iwahoriConvPresentationAlgEquiv_symm_heckeConvT {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (R : Type*) [CommRing R] (n : ℕ)
    (w : ExtendedAffineWeyl n) :
    (iwahoriConvPresentationAlgEquiv F hϖ R n).symm (heckeConvT F ϖ R w) =
      AffineHeckePresentation.wordT R (Nat.card 𝓀[F]) w := by
  unfold iwahoriConvPresentationAlgEquiv
  rw [← iwahoriConvMatsumotoBasis_basis_apply F hϖ R n w,
    affineHeckeToBasisAlgEquiv_symm_basis]

/-- The index (trivial-representation) character `IwahoriConvHecke F n R →ₐ[R] R` sending
`T_w` to `|𝓀_F|^{ℓ(w)}`. -/
noncomputable def iwahoriConvIndexChar {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) :
    IwahoriConvHecke F n R →ₐ[R] R :=
  iwahoriIndexChar (iwahoriConvMatsumotoBasis F hϖ R n)

/-- The sign (Steinberg) character `IwahoriConvHecke F n R →ₐ[R] R` sending
`T_w` to `(-1)^{ℓ(w)}`. -/
noncomputable def iwahoriConvSignChar {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) :
    IwahoriConvHecke F n R →ₐ[R] R :=
  iwahoriSignChar (iwahoriConvMatsumotoBasis F hϖ R n)

@[simp]
theorem iwahoriConvIndexChar_heckeConvT {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) (w : ExtendedAffineWeyl n) :
    iwahoriConvIndexChar F hϖ R n (heckeConvT F ϖ R w) =
      (Nat.card 𝓀[F] : R) ^ iwahoriLength w := by
  unfold iwahoriConvIndexChar
  rw [← iwahoriConvMatsumotoBasis_basis_apply F hϖ R n w, iwahoriIndexChar_basis]

/-- On every characteristic double-coset operator `T_w`, the index character evaluates to the
cast of the left-coset degree `(heckeConvCoset F ϖ w).degree`. -/
theorem iwahoriConvIndexChar_eq_degree {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) (w : ExtendedAffineWeyl n) :
    iwahoriConvIndexChar F hϖ R n (heckeConvT F ϖ R w) =
      ((heckeConvCoset F ϖ w).degree : R) := by
  rw [iwahoriConvIndexChar_heckeConvT, heckeConvCoset_degree_eq F hϖ w, Nat.cast_pow]

@[simp]
theorem iwahoriConvSignChar_heckeConvT {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) (w : ExtendedAffineWeyl n) :
    iwahoriConvSignChar F hϖ R n (heckeConvT F ϖ R w) =
      (-1 : R) ^ iwahoriLength w := by
  unfold iwahoriConvSignChar
  rw [← iwahoriConvMatsumotoBasis_basis_apply F hϖ R n w, iwahoriSignChar_basis]

/-- Whenever `(Nat.card 𝓀[F] : R)` is invertible in `R`, every double-coset basis element
`heckeConvT F ϖ R w` (`w ∈ W̃_n`) is a unit in `IwahoriConvHecke F n R`. -/
theorem isUnit_heckeConvT_of_isUnit_card {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {R : Type*} [CommRing R] (hq : IsUnit (Nat.card 𝓀[F] : R)) {n : ℕ}
    (w : ExtendedAffineWeyl n) :
    IsUnit (heckeConvT F ϖ R w) := by
  rw [← iwahoriConvMatsumotoBasis_basis_apply F hϖ R n w]
  exact isUnit_iwahoriBasis_of_isUnit (iwahoriConvMatsumotoBasis F hϖ R n) hq w

/-- Over any field `K` of characteristic zero, every double-coset operator `heckeConvT F ϖ K w` is
a unit in `IwahoriConvHecke F n K`. -/
theorem isUnit_heckeConvT_charZero {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (K : Type*) [Field K] [CharZero K] {n : ℕ} (w : ExtendedAffineWeyl n) :
    IsUnit (heckeConvT F ϖ K w) := by
  have hne : (Nat.card 𝓀[F] : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_residueField_card F))
  exact isUnit_heckeConvT_of_isUnit_card F hϖ (IsUnit.mk0 _ hne) w

end PresentationAndCharacters

/-! ### 2. General Bridge from `IwahoriMatsumotoBasis` to `BernsteinLusztigPresentation` -/

section BasisToBernsteinBridge

private lemma finiteWeylElem_swap_eq_simpleFiniteRefl {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    finiteWeylElem (Equiv.swap i ⟨i.val + 1, hi⟩) = simpleFiniteRefl i hi := by
  apply ExtendedAffineWeyl.ext
  · rw [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
  · rw [finiteWeylElem_perm, simpleFiniteRefl_perm]

private lemma bernsteinPermAlgHom_eq_coweightGroupAlgAct (R : Type*) [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n))
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    bernsteinPermAlgHom R σ f = coweightGroupAlgAct R n σ f := by
  have heq : (bernsteinPermAlgHom R σ).toLinearMap =
      (coweightGroupAlgAct R n σ).toLinearMap := by
    refine (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).ext fun x ↦ ?_
    have hx : (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R) x =
        MonoidAlgebra.single (Multiplicative.ofAdd (Multiplicative.toAdd x)) 1 := by
      rw [MonoidAlgebra.basis_apply, ofAdd_toAdd]
    rw [hx]
    change bernsteinPermAlgHom R σ
        (MonoidAlgebra.single (Multiplicative.ofAdd (Multiplicative.toAdd x)) 1) =
      coweightGroupAlgAct R n σ
        (MonoidAlgebra.single (Multiplicative.ofAdd (Multiplicative.toAdd x)) 1)
    rw [bernsteinPermAlgHom_single, coweightGroupAlgAct_single]
  exact congrArg (fun L : MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R]
      MonoidAlgebra R (Multiplicative (CoweightLattice n)) ↦ L f) heq

private lemma bernsteinCoroot_eq_simpleCoroot {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    bernsteinCoroot i hi = simpleCoroot i hi := by
  funext k
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := Fin.ne_of_lt (Nat.lt_succ_self i.val)
  change bernsteinCoroot i hi k =
    ((Pi.single i (1 : ℤ) : Fin n → ℤ) - (Pi.single j (1 : ℤ) : Fin n → ℤ)) k
  rw [Pi.sub_apply]
  by_cases hki : k = i
  · subst hki
    rw [coroot_apply_self, Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_zero]
  · by_cases hkj : k = j
    · subst hkj
      rw [coroot_apply_succ, Pi.single_eq_of_ne hij.symm, Pi.single_eq_same, zero_sub]
    · rw [coroot_apply_of_ne i hi hki hkj, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj,
        sub_zero]

private lemma bernsteinDemazure_eq_coweightDemazureOp (K : Type*) [Field K] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n)
    (f : MonoidAlgebra K (Multiplicative (CoweightLattice n))) :
    bernsteinDemazure K i hi f = coweightDemazureOp K i hi f := by
  rw [← sub_eq_zero,
    ← one_sub_single_mul_eq_zero_iff (neg_simpleCoroot_ne_zero i hi) one_ne_zero, mul_sub]
  have h1 := bernsteinDemazure_mul_one_sub_coroot K i hi f
  rw [bernsteinCoroot_eq_simpleCoroot i hi,
    bernsteinPermAlgHom_eq_coweightGroupAlgAct K (Equiv.swap i ⟨i.val + 1, hi⟩) f] at h1
  rw [h1, coweightDemazureOp_spec K i hi f, sub_self]

private def lowerBernsteinSpan {K : Type*} [Field K] (qHalf : Kˣ) {n : ℕ}
    {A : Type*} [Ring A] [Algebra K A]
    (H : IwahoriMatsumotoBasis K ((qHalf : K) ^ 2) n A) (m : ℕ) : Submodule K A :=
  Submodule.span K
    {x : A | ∃ p : CoweightLattice n × Equiv.Perm (Fin n),
      permInvCount p.2 < m ∧ x = bernsteinLeftBasis qHalf H p}

private lemma lowerBernsteinSpan_mono {K : Type*} [Field K] (qHalf : Kˣ) {n : ℕ}
    {A : Type*} [Ring A] [Algebra K A]
    (H : IwahoriMatsumotoBasis K ((qHalf : K) ^ 2) n A) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    lowerBernsteinSpan qHalf H m₁ ≤ lowerBernsteinSpan qHalf H m₂ := by
  refine Submodule.span_mono ?_
  rintro x ⟨p, hlt, rfl⟩
  exact ⟨p, lt_of_lt_of_le hlt hle, rfl⟩

private lemma mem_lowerBernsteinSpan_gen {K : Type*} [Field K] (qHalf : Kˣ) {n : ℕ}
    {A : Type*} [Ring A] [Algebra K A]
    (H : IwahoriMatsumotoBasis K ((qHalf : K) ^ 2) n A)
    (lam : CoweightLattice n) (τ : Equiv.Perm (Fin n)) {m : ℕ}
    (hlt : permInvCount τ < m) :
    bernsteinTheta qHalf H lam * H.basis (finiteWeylElem τ) ∈
      lowerBernsteinSpan qHalf H m := by
  refine Submodule.subset_span ⟨(lam, τ), hlt, ?_⟩
  rw [bernsteinLeftBasis_apply]

private lemma basis_finiteWeyl_mul_swap_cases {K : Type*} [Field K] (qHalf : Kˣ) {n : ℕ}
    {A : Type*} [Ring A] [Algebra K A]
    (H : IwahoriMatsumotoBasis K ((qHalf : K) ^ 2) n A)
    (τ : Equiv.Perm (Fin n)) (i : Fin n) (hi : i.val + 1 < n) :
    let s := Equiv.swap i ⟨i.val + 1, hi⟩
    (τ i < τ ⟨i.val + 1, hi⟩ ∧
        iwahoriLength (finiteWeylElem (τ * s)) = iwahoriLength (finiteWeylElem τ) + 1 ∧
        H.basis (finiteWeylElem τ) * H.basis (simpleFiniteRefl i hi) =
          H.basis (finiteWeylElem (τ * s))) ∨
      (τ ⟨i.val + 1, hi⟩ < τ i ∧
        iwahoriLength (finiteWeylElem τ) = iwahoriLength (finiteWeylElem (τ * s)) + 1 ∧
        H.basis (finiteWeylElem τ) * H.basis (simpleFiniteRefl i hi) =
          ((qHalf : K) ^ 2 - 1) • H.basis (finiteWeylElem τ) +
            ((qHalf : K) ^ 2) • H.basis (finiteWeylElem (τ * s))) := by
  intro s
  have hprod1 : finiteWeylElem τ * simpleFiniteRefl i hi = finiteWeylElem (τ * s) := by
    apply ExtendedAffineWeyl.ext
    · simp [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
    · simp [finiteWeylElem_perm, simpleFiniteRefl_perm, s]
  rcases bernsteinFiniteWeyl_mul_swap_cases τ i hi with ⟨hlt, hinc⟩ | ⟨hgt, hdec⟩
  · left
    refine ⟨hlt, hinc, ?_⟩
    have hl : iwahoriLength (finiteWeylElem τ * simpleFiniteRefl i hi) =
        iwahoriLength (finiteWeylElem τ) + iwahoriLength (simpleFiniteRefl i hi) := by
      rw [hprod1, hinc, bernsteinIwahoriLength_simpleFiniteRefl]
    rw [H.mul_of_length_add _ _ hl, hprod1]
  · right
    refine ⟨hgt, hdec, ?_⟩
    have hprod2 : finiteWeylElem (τ * s) * simpleFiniteRefl i hi = finiteWeylElem τ := by
      apply ExtendedAffineWeyl.ext
      · simp [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
      · simp [finiteWeylElem_perm, simpleFiniteRefl_perm, s, mul_assoc]
    have hl2 : iwahoriLength (finiteWeylElem (τ * s) * simpleFiniteRefl i hi) =
        iwahoriLength (finiteWeylElem (τ * s)) + iwahoriLength (simpleFiniteRefl i hi) := by
      rw [hprod2, hdec, bernsteinIwahoriLength_simpleFiniteRefl]
    have hTτ : H.basis (finiteWeylElem τ) =
        H.basis (finiteWeylElem (τ * s)) * H.basis (simpleFiniteRefl i hi) := by
      rw [H.mul_of_length_add _ _ hl2, hprod2]
    have hsq := bernsteinSimpleFiniteRefl_sq_eq qHalf H i hi
    calc
      H.basis (finiteWeylElem τ) * H.basis (simpleFiniteRefl i hi)
        = H.basis (finiteWeylElem (τ * s)) *
            (H.basis (simpleFiniteRefl i hi) * H.basis (simpleFiniteRefl i hi)) := by
          rw [← mul_assoc, ← hTτ]
      _ = H.basis (finiteWeylElem (τ * s)) *
            (algebraMap K A ((qHalf : K) ^ 2 - 1) * H.basis (simpleFiniteRefl i hi) +
              algebraMap K A ((qHalf : K) ^ 2)) := by
          rw [hsq]
      _ = ((qHalf : K) ^ 2 - 1) • H.basis (finiteWeylElem τ) +
            ((qHalf : K) ^ 2) • H.basis (finiteWeylElem (τ * s)) := by
          rw [mul_add, Algebra.smul_def, Algebra.smul_def]
          have hc1 : H.basis (finiteWeylElem (τ * s)) * algebraMap K A ((qHalf : K) ^ 2 - 1) =
              algebraMap K A ((qHalf : K) ^ 2 - 1) * H.basis (finiteWeylElem (τ * s)) :=
            (Algebra.commutes _ _).symm
          have hc2 : H.basis (finiteWeylElem (τ * s)) * algebraMap K A ((qHalf : K) ^ 2) =
              algebraMap K A ((qHalf : K) ^ 2) * H.basis (finiteWeylElem (τ * s)) :=
            (Algebra.commutes _ _).symm
          rw [← mul_assoc, hc1, mul_assoc, ← hTτ, hc2]

private lemma lowerBernsteinSpan_mul_simpleFiniteRefl {K : Type*} [Field K] (qHalf : Kˣ)
    {n : ℕ} {A : Type*} [Ring A] [Algebra K A]
    (H : IwahoriMatsumotoBasis K ((qHalf : K) ^ 2) n A)
    {m : ℕ} {x : A} (hx : x ∈ lowerBernsteinSpan qHalf H m) (i : Fin n) (hi : i.val + 1 < n) :
    x * H.basis (simpleFiniteRefl i hi) ∈ lowerBernsteinSpan qHalf H (m + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨lam, τ⟩, hlt, rfl⟩
    dsimp only at hlt
    rw [bernsteinLeftBasis_apply, mul_assoc]
    have hlt' : iwahoriLength (finiteWeylElem τ) < m := by
      rwa [← permInvCount_eq_iwahoriLength_finiteWeylElem]
    rcases basis_finiteWeyl_mul_swap_cases qHalf H τ i hi with
      ⟨_, hinc, heq⟩ | ⟨_, hdec, heq⟩
    · rw [heq]
      refine mem_lowerBernsteinSpan_gen qHalf H lam _ ?_
      rw [permInvCount_eq_iwahoriLength_finiteWeylElem]
      omega
    · rw [heq, mul_add, mul_smul_comm, mul_smul_comm]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact mem_lowerBernsteinSpan_gen qHalf H lam τ (by omega)
      · refine mem_lowerBernsteinSpan_gen qHalf H lam _ ?_
        rw [permInvCount_eq_iwahoriLength_finiteWeylElem]
        omega
  · rw [zero_mul]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [add_mul]
    exact Submodule.add_mem _ hy hz
  · intro r y _ hy
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r hy

private lemma heckeT_mul_theta_sub_mem_lowerBernsteinSpan {K : Type*} [Field K] (qHalf : Kˣ)
    {n : ℕ} {A : Type*} [Ring A] [Algebra K A]
    (H : IwahoriMatsumotoBasis K ((qHalf : K) ^ 2) n A)
    (σ : Equiv.Perm (Fin n)) (f : MonoidAlgebra K (Multiplicative (CoweightLattice n))) :
    H.basis (finiteWeylElem σ) * bernsteinSubalgHom qHalf H f -
        bernsteinSubalgHom qHalf H (coweightGroupAlgAct K n σ f) *
          H.basis (finiteWeylElem σ) ∈
      lowerBernsteinSpan qHalf H (permInvCount σ) := by
  have hsingle : ∀ m : ℕ, ∀ τ : Equiv.Perm (Fin n), permInvCount τ = m →
      ∀ μ : CoweightLattice n,
        H.basis (finiteWeylElem τ) * bernsteinTheta qHalf H μ -
            bernsteinTheta qHalf H (coweightPermAct τ μ) * H.basis (finiteWeylElem τ) ∈
          lowerBernsteinSpan qHalf H m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        intro τ hτ μ
        have hτ_iw : iwahoriLength (finiteWeylElem τ) = m := by
          rwa [← permInvCount_eq_iwahoriLength_finiteWeylElem]
        by_cases hm0 : m = 0
        · subst hm0
          have hτ1 : τ = 1 := bernsteinFiniteWeyl_eq_one_of_length_zero hτ_iw
          rw [hτ1, coweightPermAct_one, finiteWeylElem_one, H.basis_one, one_mul, mul_one,
            sub_self]
          exact Submodule.zero_mem _
        · have hpos : 0 < iwahoriLength (finiteWeylElem τ) := by omega
          rcases bernsteinFiniteWeyl_right_descent hpos with ⟨i, hi, hdec⟩
          let s := Equiv.swap i ⟨i.val + 1, hi⟩
          let ρ := τ * s
          let k := permInvCount ρ
          have hk_iw : iwahoriLength (finiteWeylElem ρ) = k :=
            (permInvCount_eq_iwahoriLength_finiteWeylElem ρ).symm
          have hmk : m = k + 1 := by
            dsimp [ρ, s] at hk_iw
            omega
          have hk_lt : k < m := by omega
          have hρs : ρ * s = τ := by simp [ρ, s, mul_assoc]
          have hprod : finiteWeylElem ρ * simpleFiniteRefl i hi = finiteWeylElem τ := by
            apply ExtendedAffineWeyl.ext
            · simp [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
            · simp [finiteWeylElem_perm, simpleFiniteRefl_perm, ρ, s, mul_assoc]
          have hl : iwahoriLength (finiteWeylElem ρ * simpleFiniteRefl i hi) =
              iwahoriLength (finiteWeylElem ρ) + iwahoriLength (simpleFiniteRefl i hi) := by
            rw [hprod, bernsteinIwahoriLength_simpleFiniteRefl, hτ_iw, hk_iw, hmk]
          have hTτ : H.basis (finiteWeylElem τ) =
              H.basis (finiteWeylElem ρ) * H.basis (simpleFiniteRefl i hi) := by
            rw [H.mul_of_length_add _ _ hl, hprod]
          have hcomm_i := sub_eq_iff_eq_add.mp (bernsteinTheta_commutation_single qHalf H i hi μ)
          have hright_ρ_mem : ∀ η : CoweightLattice n,
              H.basis (finiteWeylElem ρ) * bernsteinTheta qHalf H η ∈
                lowerBernsteinSpan qHalf H m := by
            intro η
            have hdiff := lowerBernsteinSpan_mono qHalf H (le_of_lt hk_lt) (ih k hk_lt ρ rfl η)
            have hlead := mem_lowerBernsteinSpan_gen qHalf H (coweightPermAct ρ η) ρ hk_lt
            have hsum := Submodule.add_mem _ hdiff hlead
            simpa [sub_add_cancel] using hsum
          have hsubalg_mem : ∀ g : MonoidAlgebra K (Multiplicative (CoweightLattice n)),
              H.basis (finiteWeylElem ρ) * bernsteinSubalgHom qHalf H g ∈
                lowerBernsteinSpan qHalf H m := by
            intro g
            let ψ : MonoidAlgebra K (Multiplicative (CoweightLattice n)) →ₗ[K] A :=
              (LinearMap.mulLeft K (H.basis (finiteWeylElem ρ))).comp
                (bernsteinSubalgHom qHalf H).toLinearMap
            change ψ g ∈ lowerBernsteinSpan qHalf H m
            have hrange : LinearMap.range ψ ≤ lowerBernsteinSpan qHalf H m := by
              rw [← Submodule.map_top, ← (MonoidAlgebra.basis
                (Multiplicative (CoweightLattice n)) K).span_eq, Submodule.map_span_le]
              rintro _ ⟨x, rfl⟩
              dsimp [ψ]
              have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := (ofAdd_toAdd x).symm
              rw [hx, bernsteinSubalgHom_single, map_one, one_mul]
              exact hright_ρ_mem (Multiplicative.toAdd x)
            exact hrange ⟨g, rfl⟩
          have hpiece_B :
              H.basis (finiteWeylElem ρ) *
                  (algebraMap K A ((qHalf : K) ^ 2 - 1) *
                    bernsteinSubalgHom qHalf H (demazureCoweight K i hi μ)) ∈
                lowerBernsteinSpan qHalf H m := by
            have hc : H.basis (finiteWeylElem ρ) * algebraMap K A ((qHalf : K) ^ 2 - 1) =
                algebraMap K A ((qHalf : K) ^ 2 - 1) * H.basis (finiteWeylElem ρ) :=
              (Algebra.commutes _ _).symm
            rw [← mul_assoc, hc, mul_assoc, ← Algebra.smul_def]
            exact Submodule.smul_mem _ _ (hsubalg_mem _)
          have hih_sμ := ih k hk_lt ρ rfl (coweightPermAct s μ)
          have hpiece_A :
              (H.basis (finiteWeylElem ρ) * bernsteinTheta qHalf H (coweightPermAct s μ) -
                  bernsteinTheta qHalf H (coweightPermAct ρ (coweightPermAct s μ)) *
                    H.basis (finiteWeylElem ρ)) *
                H.basis (simpleFiniteRefl i hi) ∈ lowerBernsteinSpan qHalf H m := by
            rw [hmk]
            exact lowerBernsteinSpan_mul_simpleFiniteRefl qHalf H hih_sμ i hi
          have hact_eq : coweightPermAct ρ (coweightPermAct s μ) = coweightPermAct τ μ := by
            rw [← coweightPermAct_mul, hρs]
          have hident :
              H.basis (finiteWeylElem τ) * bernsteinTheta qHalf H μ -
                  bernsteinTheta qHalf H (coweightPermAct τ μ) * H.basis (finiteWeylElem τ) =
                (H.basis (finiteWeylElem ρ) * bernsteinTheta qHalf H (coweightPermAct s μ) -
                    bernsteinTheta qHalf H (coweightPermAct ρ (coweightPermAct s μ)) *
                      H.basis (finiteWeylElem ρ)) *
                  H.basis (simpleFiniteRefl i hi) +
                  H.basis (finiteWeylElem ρ) *
                    (algebraMap K A ((qHalf : K) ^ 2 - 1) *
                      bernsteinSubalgHom qHalf H (demazureCoweight K i hi μ)) := by
            rw [hact_eq, hTτ]
            calc
              (H.basis (finiteWeylElem ρ) * H.basis (simpleFiniteRefl i hi)) *
                  bernsteinTheta qHalf H μ -
                bernsteinTheta qHalf H (coweightPermAct τ μ) *
                  (H.basis (finiteWeylElem ρ) * H.basis (simpleFiniteRefl i hi))
                = H.basis (finiteWeylElem ρ) *
                    (H.basis (simpleFiniteRefl i hi) * bernsteinTheta qHalf H μ) -
                  bernsteinTheta qHalf H (coweightPermAct τ μ) *
                    H.basis (finiteWeylElem ρ) * H.basis (simpleFiniteRefl i hi) := by
                  simp [mul_assoc]
              _ = (H.basis (finiteWeylElem ρ) * bernsteinTheta qHalf H (coweightPermAct s μ) -
                    bernsteinTheta qHalf H (coweightPermAct τ μ) * H.basis (finiteWeylElem ρ)) *
                  H.basis (simpleFiniteRefl i hi) +
                  H.basis (finiteWeylElem ρ) *
                    (algebraMap K A ((qHalf : K) ^ 2 - 1) *
                      bernsteinSubalgHom qHalf H (demazureCoweight K i hi μ)) := by
                  rw [hcomm_i, mul_add, add_comm]
                  noncomm_ring
          rw [hident]
          exact Submodule.add_mem _ hpiece_A hpiece_B
  let Δ : MonoidAlgebra K (Multiplicative (CoweightLattice n)) →ₗ[K] A :=
    (LinearMap.mulLeft K (H.basis (finiteWeylElem σ))).comp
      (bernsteinSubalgHom qHalf H).toLinearMap -
    (LinearMap.mulRight K (H.basis (finiteWeylElem σ))).comp
      ((bernsteinSubalgHom qHalf H).toLinearMap.comp (coweightGroupAlgAct K n σ).toLinearMap)
  change Δ f ∈ lowerBernsteinSpan qHalf H (permInvCount σ)
  have hrange : LinearMap.range Δ ≤ lowerBernsteinSpan qHalf H (permInvCount σ) := by
    rw [← Submodule.map_top, ← (MonoidAlgebra.basis
      (Multiplicative (CoweightLattice n)) K).span_eq, Submodule.map_span_le]
    rintro _ ⟨x, rfl⟩
    dsimp [Δ]
    have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := (ofAdd_toAdd x).symm
    rw [hx, coweightGroupAlgAct_single, bernsteinSubalgHom_single, bernsteinSubalgHom_single,
      map_one, one_mul, one_mul]
    exact hsingle (permInvCount σ) σ rfl (Multiplicative.toAdd x)
  exact hrange ⟨f, rfl⟩

private lemma symSum_mul_simpleFiniteRefl {K : Type*} [Field K] (qHalf : Kˣ) {n : ℕ}
    {A : Type*} [Ring A] [Algebra K A]
    (H : IwahoriMatsumotoBasis K ((qHalf : K) ^ 2) n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    (∑ τ : Equiv.Perm (Fin n), H.basis (finiteWeylElem τ)) *
        H.basis (simpleFiniteRefl i hi) =
      algebraMap K A ((qHalf : K) ^ 2) *
        (∑ τ : Equiv.Perm (Fin n), H.basis (finiteWeylElem τ)) := by
  classical
  let j : Fin n := ⟨i.val + 1, hi⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  have hij : i ≠ j := Fin.ne_of_lt (Nat.lt_succ_self i.val)
  let posSet : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ i < τ j)
  let negSet : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ ¬ τ i < τ j)
  have hsplit : ∀ g : Equiv.Perm (Fin n) → A,
      (∑ τ : Equiv.Perm (Fin n), g τ) =
        (∑ τ ∈ posSet, g τ) + (∑ τ ∈ negSet, g τ) := fun g ↦
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ : Equiv.Perm (Fin n) ↦ τ i < τ j) g).symm
  have hbij : ∀ g : Equiv.Perm (Fin n) → A,
      (∑ τ ∈ negSet, g τ) = ∑ τ ∈ posSet, g (τ * s) := by
    intro g
    symm
    refine Finset.sum_bij (fun τ _ ↦ τ * s) ?_ ?_ ?_ ?_
    · intro τ hτ
      have hlt : τ i < τ j := (Finset.mem_filter.mp hτ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change ¬ τ (s i) < τ (s j)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact not_lt_of_gt hlt
    · intro τ₁ _ τ₂ _ heq
      have h := congrArg (· * s) heq
      simpa [s, mul_assoc] using h
    · intro ρ hρ
      have hnlt : ¬ ρ i < ρ j := (Finset.mem_filter.mp hρ).2
      have hne : ρ i ≠ ρ j := ρ.injective.ne hij
      have hgt : ρ j < ρ i := lt_of_le_of_ne (not_lt.mp hnlt) hne.symm
      refine ⟨ρ * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [s, mul_assoc]⟩
      change ρ (s i) < ρ (s j)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hgt
    · intro _ _
      rfl
  have hsum_pair :
      (∑ τ : Equiv.Perm (Fin n), H.basis (finiteWeylElem τ)) =
        ∑ τ ∈ posSet,
          (H.basis (finiteWeylElem τ) + H.basis (finiteWeylElem (τ * s))) := by
    rw [hsplit, hbij, ← Finset.sum_add_distrib]
  rw [hsum_pair, Finset.sum_mul, ← Algebra.smul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hlt : τ i < τ j := (Finset.mem_filter.mp hτ).2
  have h1 : H.basis (finiteWeylElem τ) * H.basis (simpleFiniteRefl i hi) =
      H.basis (finiteWeylElem (τ * s)) := by
    rcases basis_finiteWeyl_mul_swap_cases qHalf H τ i hi with
      ⟨_, _, heq⟩ | ⟨hgt, _, _⟩
    · exact heq
    · exact absurd hlt (not_lt_of_gt hgt)
  have hgt_s : (τ * s) j < (τ * s) i := by
    change τ (s j) < τ (s i)
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact hlt
  have h2 : H.basis (finiteWeylElem (τ * s)) * H.basis (simpleFiniteRefl i hi) =
      ((qHalf : K) ^ 2 - 1) • H.basis (finiteWeylElem (τ * s)) +
        ((qHalf : K) ^ 2) • H.basis (finiteWeylElem τ) := by
    rcases basis_finiteWeyl_mul_swap_cases qHalf H (τ * s) i hi with
      ⟨hlt', _, _⟩ | ⟨_, _, heq⟩
    · exact absurd hlt' (not_lt_of_gt hgt_s)
    · have hss : τ * s * s = τ := by simp [s, mul_assoc]
      rwa [hss] at heq
  rw [add_mul, h1, h2]
  module

private lemma simpleFiniteRefl_mul_symSum {K : Type*} [Field K] (qHalf : Kˣ) {n : ℕ}
    {A : Type*} [Ring A] [Algebra K A]
    (H : IwahoriMatsumotoBasis K ((qHalf : K) ^ 2) n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    H.basis (simpleFiniteRefl i hi) *
        (∑ τ : Equiv.Perm (Fin n), H.basis (finiteWeylElem τ)) =
      algebraMap K A ((qHalf : K) ^ 2) *
        (∑ τ : Equiv.Perm (Fin n), H.basis (finiteWeylElem τ)) := by
  classical
  let j : Fin n := ⟨i.val + 1, hi⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  have hij : i ≠ j := Fin.ne_of_lt (Nat.lt_succ_self i.val)
  let posSet : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ⁻¹ i < τ⁻¹ j)
  let negSet : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ ¬ τ⁻¹ i < τ⁻¹ j)
  have hsplit : ∀ g : Equiv.Perm (Fin n) → A,
      (∑ τ : Equiv.Perm (Fin n), g τ) =
        (∑ τ ∈ posSet, g τ) + (∑ τ ∈ negSet, g τ) := fun g ↦
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ : Equiv.Perm (Fin n) ↦ τ⁻¹ i < τ⁻¹ j) g).symm
  have hbij : ∀ g : Equiv.Perm (Fin n) → A,
      (∑ τ ∈ negSet, g τ) = ∑ τ ∈ posSet, g (s * τ) := by
    intro g
    symm
    refine Finset.sum_bij (fun τ _ ↦ s * τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      have hlt : τ⁻¹ i < τ⁻¹ j := (Finset.mem_filter.mp hτ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [_root_.mul_inv_rev, Equiv.swap_inv]
      change ¬ τ⁻¹ (s i) < τ⁻¹ (s j)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact not_lt_of_gt hlt
    · intro τ₁ _ τ₂ _ heq
      have h := congrArg (s * ·) heq
      simpa [s, ← mul_assoc] using h
    · intro ρ hρ
      have hnlt : ¬ ρ⁻¹ i < ρ⁻¹ j := (Finset.mem_filter.mp hρ).2
      have hne : ρ⁻¹ i ≠ ρ⁻¹ j := ρ⁻¹.injective.ne hij
      have hgt : ρ⁻¹ j < ρ⁻¹ i := lt_of_le_of_ne (not_lt.mp hnlt) hne.symm
      refine ⟨s * ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by simp [s, ← mul_assoc]⟩
      rw [_root_.mul_inv_rev, Equiv.swap_inv]
      change ρ⁻¹ (s i) < ρ⁻¹ (s j)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hgt
    · intro _ _
      rfl
  have hsum_pair :
      (∑ τ : Equiv.Perm (Fin n), H.basis (finiteWeylElem τ)) =
        ∑ τ ∈ posSet,
          (H.basis (finiteWeylElem τ) + H.basis (finiteWeylElem (s * τ))) := by
    rw [hsplit, hbij, ← Finset.sum_add_distrib]
  rw [hsum_pair, Finset.mul_sum, ← Algebra.smul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hlt : τ⁻¹ i < τ⁻¹ j := (Finset.mem_filter.mp hτ).2
  have hinv_eq : ∀ σ : Equiv.Perm (Fin n),
      iwahoriLength (finiteWeylElem σ) = iwahoriLength (finiteWeylElem σ⁻¹) := fun σ ↦ by
    rw [← finiteWeylElem_inv σ, heckePres_iwahoriLength_inv]
  have hprod_left : simpleFiniteRefl i hi * finiteWeylElem τ = finiteWeylElem (s * τ) := by
    apply ExtendedAffineWeyl.ext
    · rw [ExtendedAffineWeyl.mul_coweight, simpleFiniteRefl_coweight, finiteWeylElem_coweight,
        finiteWeylElem_coweight, coweightPermAct_zero, add_zero]
    · rw [ExtendedAffineWeyl.mul_perm, simpleFiniteRefl_perm, finiteWeylElem_perm,
        finiteWeylElem_perm]
  have hinc_left : iwahoriLength (finiteWeylElem (s * τ)) =
      iwahoriLength (finiteWeylElem τ) + 1 := by
    have hsinv : (s * τ)⁻¹ = τ⁻¹ * s := by
      rw [_root_.mul_inv_rev, Equiv.swap_inv]
    rw [hinv_eq (s * τ), hsinv, hinv_eq τ]
    rcases bernsteinFiniteWeyl_mul_swap_cases τ⁻¹ i hi with ⟨_, hinc⟩ | ⟨hgt, _⟩
    · exact hinc
    · exact absurd hlt (not_lt_of_gt hgt)
  have h1 : H.basis (simpleFiniteRefl i hi) * H.basis (finiteWeylElem τ) =
      H.basis (finiteWeylElem (s * τ)) := by
    have hl : iwahoriLength (simpleFiniteRefl i hi * finiteWeylElem τ) =
        iwahoriLength (simpleFiniteRefl i hi) + iwahoriLength (finiteWeylElem τ) := by
      rw [hprod_left, hinc_left, bernsteinIwahoriLength_simpleFiniteRefl, add_comm]
    rw [H.mul_of_length_add _ _ hl, hprod_left]
  have hsq := bernsteinSimpleFiniteRefl_sq_eq qHalf H i hi
  have h2 : H.basis (simpleFiniteRefl i hi) * H.basis (finiteWeylElem (s * τ)) =
      ((qHalf : K) ^ 2 - 1) • H.basis (finiteWeylElem (s * τ)) +
        ((qHalf : K) ^ 2) • H.basis (finiteWeylElem τ) := by
    calc
      H.basis (simpleFiniteRefl i hi) * H.basis (finiteWeylElem (s * τ))
        = (H.basis (simpleFiniteRefl i hi) * H.basis (simpleFiniteRefl i hi)) *
            H.basis (finiteWeylElem τ) := by
          rw [← h1, mul_assoc]
      _ = (algebraMap K A ((qHalf : K) ^ 2 - 1) * H.basis (simpleFiniteRefl i hi) +
            algebraMap K A ((qHalf : K) ^ 2)) * H.basis (finiteWeylElem τ) := by
          rw [hsq]
      _ = ((qHalf : K) ^ 2 - 1) • H.basis (finiteWeylElem (s * τ)) +
            ((qHalf : K) ^ 2) • H.basis (finiteWeylElem τ) := by
          rw [add_mul, mul_assoc, h1, Algebra.smul_def, Algebra.smul_def]
  rw [mul_add, h1, h2]
  module

/-- **General Basis-to-Bernstein Presentation Theorem**: for any field `K`, unit `qHalf : Kˣ`, and
`H : IwahoriMatsumotoBasis K ((qHalf : K) ^ 2) n A`, `A` canonically carries a
`BernsteinLusztigPresentation` at parameter `q = (qHalf : K) ^ 2`. -/
noncomputable def bernsteinLusztigFromBasis {K : Type*} [Field K] (qHalf : Kˣ) {n : ℕ}
    {A : Type*} [Ring A] [Algebra K A]
    (H : IwahoriMatsumotoBasis K ((qHalf : K) ^ 2) n A) :
    BernsteinLusztigPresentation K ((qHalf : K) ^ 2) n A where
  thetaHom := bernsteinSubalgHom qHalf H
  heckeT σ := H.basis (finiteWeylElem σ)
  heckeT_one := by
    rw [finiteWeylElem_one, H.basis_one]
  leftBasis := bernsteinLeftBasis qHalf H
  leftBasis_apply μ σ := by
    rw [bernsteinLeftBasis_apply, bernsteinSubalgHom_single, map_one, one_mul]
  adjoin_theta_and_swaps := by
    let S_gen : Set A :=
      Set.range (bernsteinSubalgHom qHalf H) ∪
        {a : A | ∃ (i : Fin n) (hi : i.val + 1 < n),
          a = H.basis (finiteWeylElem (Equiv.swap i ⟨i.val + 1, hi⟩))}
    let B : Subalgebra K A := Algebra.adjoin K S_gen
    have hT_mem : ∀ m : ℕ, ∀ σ : Equiv.Perm (Fin n),
        iwahoriLength (finiteWeylElem σ) = m → H.basis (finiteWeylElem σ) ∈ B := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
          intro σ hσ
          by_cases hm0 : m = 0
          · subst hm0
            rw [bernsteinFiniteWeyl_eq_one_of_length_zero hσ, finiteWeylElem_one, H.basis_one]
            exact B.one_mem
          · have hpos : 0 < iwahoriLength (finiteWeylElem σ) := by omega
            rcases bernsteinFiniteWeyl_right_descent hpos with ⟨i, hi, hdec⟩
            let s := Equiv.swap i ⟨i.val + 1, hi⟩
            let ρ := σ * s
            have hρ_lt : iwahoriLength (finiteWeylElem ρ) < m := by
              dsimp [ρ, s]
              omega
            have hprod : finiteWeylElem ρ * simpleFiniteRefl i hi = finiteWeylElem σ := by
              apply ExtendedAffineWeyl.ext
              · simp [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
              · simp [finiteWeylElem_perm, simpleFiniteRefl_perm, ρ, s, mul_assoc]
            have hl : iwahoriLength (finiteWeylElem ρ * simpleFiniteRefl i hi) =
                iwahoriLength (finiteWeylElem ρ) + iwahoriLength (simpleFiniteRefl i hi) := by
              rw [hprod, bernsteinIwahoriLength_simpleFiniteRefl]
              dsimp [ρ, s]
              omega
            rw [← hprod, ← H.mul_of_length_add _ _ hl, ← finiteWeylElem_swap_eq_simpleFiniteRefl]
            exact B.mul_mem (ih _ hρ_lt ρ rfl) (Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩))
    have hspan_le : (⊤ : Submodule K A) ≤ B.toSubmodule := by
      rw [← (bernsteinLeftBasis qHalf H).span_eq, Submodule.span_le]
      rintro _ ⟨⟨μ, σ⟩, rfl⟩
      change bernsteinLeftBasis qHalf H (μ, σ) ∈ B
      rw [bernsteinLeftBasis_apply]
      have hθ : bernsteinTheta qHalf H μ ∈ B := by
        have hsingle :
            bernsteinTheta qHalf H μ =
              bernsteinSubalgHom qHalf H (MonoidAlgebra.single (Multiplicative.ofAdd μ) 1) := by
          rw [bernsteinSubalgHom_single, map_one, one_mul]
        rw [hsingle]
        exact Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)
      exact B.mul_mem hθ (hT_mem _ σ rfl)
    exact Algebra.eq_top_iff.mpr fun x ↦ hspan_le Submodule.mem_top
  quadratic_swap i hi := by
    rw [finiteWeylElem_swap_eq_simpleFiniteRefl]
    exact bernsteinSimpleFiniteRefl_sq_eq qHalf H i hi
  heckeT_mul_theta_sub_mem_lower σ f := by
    exact heckeT_mul_theta_sub_mem_lowerBernsteinSpan qHalf H σ f
  demazureOp i hi := coweightDemazureOp K i hi
  demazureOp_spec i hi := coweightDemazureOp_spec K i hi
  swap_mul_theta_sub i hi f := by
    rw [finiteWeylElem_swap_eq_simpleFiniteRefl,
      ← bernsteinPermAlgHom_eq_coweightGroupAlgAct K (Equiv.swap i ⟨i.val + 1, hi⟩) f,
      ← bernsteinDemazure_eq_coweightDemazureOp K i hi f]
    exact bernsteinLusztig_commutation qHalf H i hi f
  heckeT_mul_symSum σ := by
    suffices h : ∀ m : ℕ, ∀ ρ : Equiv.Perm (Fin n), permInvCount ρ = m →
        H.basis (finiteWeylElem ρ) *
            (∑ τ : Equiv.Perm (Fin n), H.basis (finiteWeylElem τ)) =
          algebraMap K A (((qHalf : K) ^ 2) ^ m) *
            (∑ τ : Equiv.Perm (Fin n), H.basis (finiteWeylElem τ)) from
      h (permInvCount σ) σ rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        intro ρ hρ
        have hρ_iw : iwahoriLength (finiteWeylElem ρ) = m := by
          rwa [← permInvCount_eq_iwahoriLength_finiteWeylElem]
        by_cases hm0 : m = 0
        · subst hm0
          rw [bernsteinFiniteWeyl_eq_one_of_length_zero hρ_iw, finiteWeylElem_one,
            H.basis_one, pow_zero, map_one, one_mul]
        · have hpos : 0 < iwahoriLength (finiteWeylElem ρ) := by omega
          rcases bernsteinFiniteWeyl_right_descent hpos with ⟨i, hi, hdec⟩
          let s := Equiv.swap i ⟨i.val + 1, hi⟩
          let π := ρ * s
          let k := permInvCount π
          have hk_iw : iwahoriLength (finiteWeylElem π) = k :=
            (permInvCount_eq_iwahoriLength_finiteWeylElem π).symm
          have hmk : m = k + 1 := by
            dsimp [π, s] at hk_iw
            omega
          have hk_lt : k < m := by omega
          have hprod : finiteWeylElem π * simpleFiniteRefl i hi = finiteWeylElem ρ := by
            apply ExtendedAffineWeyl.ext
            · simp [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
            · simp [finiteWeylElem_perm, simpleFiniteRefl_perm, π, s, mul_assoc]
          have hl : iwahoriLength (finiteWeylElem π * simpleFiniteRefl i hi) =
              iwahoriLength (finiteWeylElem π) + iwahoriLength (simpleFiniteRefl i hi) := by
            rw [hprod, bernsteinIwahoriLength_simpleFiniteRefl, hρ_iw, hk_iw, hmk]
          have hTρ : H.basis (finiteWeylElem ρ) =
              H.basis (finiteWeylElem π) * H.basis (simpleFiniteRefl i hi) := by
            rw [H.mul_of_length_add _ _ hl, hprod]
          have hc : H.basis (finiteWeylElem π) * algebraMap K A ((qHalf : K) ^ 2) =
              algebraMap K A ((qHalf : K) ^ 2) * H.basis (finiteWeylElem π) :=
            (Algebra.commutes _ _).symm
          have hpow : ((qHalf : K) ^ 2) * ((qHalf : K) ^ 2) ^ k = ((qHalf : K) ^ 2) ^ m := by
            subst hmk
            ring
          rw [hTρ, mul_assoc, simpleFiniteRefl_mul_symSum qHalf H i hi, ← mul_assoc, hc,
            mul_assoc, ih k hk_lt π rfl, ← mul_assoc, ← map_mul, hpow]
  symSum_mul_heckeT σ := by
    suffices h : ∀ m : ℕ, ∀ ρ : Equiv.Perm (Fin n), permInvCount ρ = m →
        (∑ τ : Equiv.Perm (Fin n), H.basis (finiteWeylElem τ)) *
            H.basis (finiteWeylElem ρ) =
          algebraMap K A (((qHalf : K) ^ 2) ^ m) *
            (∑ τ : Equiv.Perm (Fin n), H.basis (finiteWeylElem τ)) from
      h (permInvCount σ) σ rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        intro ρ hρ
        have hρ_iw : iwahoriLength (finiteWeylElem ρ) = m := by
          rwa [← permInvCount_eq_iwahoriLength_finiteWeylElem]
        by_cases hm0 : m = 0
        · subst hm0
          rw [bernsteinFiniteWeyl_eq_one_of_length_zero hρ_iw, finiteWeylElem_one,
            H.basis_one, pow_zero, map_one, mul_one, one_mul]
        · have hpos : 0 < iwahoriLength (finiteWeylElem ρ) := by omega
          rcases bernsteinFiniteWeyl_right_descent hpos with ⟨i, hi, hdec⟩
          let s := Equiv.swap i ⟨i.val + 1, hi⟩
          let π := ρ * s
          let k := permInvCount π
          have hk_iw : iwahoriLength (finiteWeylElem π) = k :=
            (permInvCount_eq_iwahoriLength_finiteWeylElem π).symm
          have hmk : m = k + 1 := by
            dsimp [π, s] at hk_iw
            omega
          have hk_lt : k < m := by omega
          have hprod : finiteWeylElem π * simpleFiniteRefl i hi = finiteWeylElem ρ := by
            apply ExtendedAffineWeyl.ext
            · simp [finiteWeylElem_coweight, simpleFiniteRefl_coweight]
            · simp [finiteWeylElem_perm, simpleFiniteRefl_perm, π, s, mul_assoc]
          have hl : iwahoriLength (finiteWeylElem π * simpleFiniteRefl i hi) =
              iwahoriLength (finiteWeylElem π) + iwahoriLength (simpleFiniteRefl i hi) := by
            rw [hprod, bernsteinIwahoriLength_simpleFiniteRefl, hρ_iw, hk_iw, hmk]
          have hTρ : H.basis (finiteWeylElem ρ) =
              H.basis (finiteWeylElem π) * H.basis (simpleFiniteRefl i hi) := by
            rw [H.mul_of_length_add _ _ hl, hprod]
          have hpow : ((qHalf : K) ^ 2) ^ k * ((qHalf : K) ^ 2) = ((qHalf : K) ^ 2) ^ m := by
            subst hmk
            ring
          rw [hTρ, ← mul_assoc, ih k hk_lt π rfl, mul_assoc,
            symSum_mul_simpleFiniteRefl qHalf H i hi, ← mul_assoc, ← map_mul, hpow]

end BasisToBernsteinBridge

/-! ### 3. Bernstein's Center Theorem, Flag-Manifold Index, and the Satake Isomorphism -/

section PadicBernsteinAndSatake

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Positive square root `q^{1/2} = √|𝓀_F| ∈ ℂˣ` of the residue cardinality of `F`. -/
noncomputable def localFieldQHalf : ℂˣ :=
  Units.mk0 ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℝ) : ℂ) <| by
    norm_cast
    exact ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.lt_trans Nat.zero_lt_one Finite.one_lt_card)))

@[simp]
theorem localFieldQHalf_sq :
    ((localFieldQHalf F : ℂˣ) : ℂ) ^ 2 = (Nat.card 𝓀[F] : ℂ) := by
  unfold localFieldQHalf
  rw [Units.val_mk0]
  norm_cast
  exact Real.sq_sqrt (Nat.cast_nonneg (Nat.card 𝓀[F]))

private noncomputable def iwahoriMatsumotoBasisCongrQ {R : Type*} [CommRing R] {q₁ q₂ : R}
    (hq : q₁ = q₂) {n : ℕ} {A : Type*} [Ring A] [Algebra R A]
    (H : IwahoriMatsumotoBasis R q₁ n A) :
    IwahoriMatsumotoBasis R q₂ n A where
  basis := H.basis
  basis_one := H.basis_one
  mul_of_length_add := H.mul_of_length_add
  quadratic_finite i hi := by
    rw [← hq]
    exact H.quadratic_finite i hi
  quadratic_affine hn := by
    rw [← hq]
    exact H.quadratic_affine hn

/-- Canonical `BernsteinLusztigPresentation` on the complex Iwahori Hecke algebra
`IwahoriConvHecke F n ℂ` at parameter `q = (Nat.card 𝓀[F] : ℂ)`. -/
noncomputable def iwahoriConvBernsteinPresentation {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    BernsteinLusztigPresentation ℂ (Nat.card 𝓀[F] : ℂ) n (IwahoriConvHecke F n ℂ) :=
  let H₀ := iwahoriConvMatsumotoBasis F hϖ ℂ n
  let hq := localFieldQHalf_sq F
  let H₁ : IwahoriMatsumotoBasis ℂ (((localFieldQHalf F : ℂˣ) : ℂ) ^ 2) n
      (IwahoriConvHecke F n ℂ) :=
    { basis := H₀.basis
      basis_one := H₀.basis_one
      mul_of_length_add := H₀.mul_of_length_add
      quadratic_finite := fun i hi ↦ by
        rw [hq]
        exact H₀.quadratic_finite i hi
      quadratic_affine := fun hn ↦ by
        rw [hq]
        exact H₀.quadratic_affine hn }
  let P := bernsteinLusztigFromBasis (localFieldQHalf F) H₁
  { thetaHom := P.thetaHom
    heckeT := P.heckeT
    heckeT_one := P.heckeT_one
    leftBasis := P.leftBasis
    leftBasis_apply := P.leftBasis_apply
    adjoin_theta_and_swaps := P.adjoin_theta_and_swaps
    quadratic_swap := fun i hi ↦ by
      rw [← hq]
      exact P.quadratic_swap i hi
    heckeT_mul_theta_sub_mem_lower := P.heckeT_mul_theta_sub_mem_lower
    demazureOp := P.demazureOp
    demazureOp_spec := P.demazureOp_spec
    swap_mul_theta_sub := fun i hi f ↦ by
      rw [← hq]
      exact P.swap_mul_theta_sub i hi f
    heckeT_mul_symSum := fun σ ↦ by
      rw [← hq]
      exact P.heckeT_mul_symSum σ
    symSum_mul_heckeT := fun σ ↦ by
      rw [← hq]
      exact P.symSum_mul_heckeT σ }

@[simp]
theorem iwahoriConvBernsteinPresentation_heckeT {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (iwahoriConvBernsteinPresentation F hϖ n).heckeT σ =
      heckeConvT F ϖ ℂ (finiteWeylElem σ) := by
  unfold iwahoriConvBernsteinPresentation bernsteinLusztigFromBasis
  exact iwahoriConvMatsumotoBasis_basis_apply F hϖ ℂ n (finiteWeylElem σ)

/-- **Bernstein's Center Theorem for `GL_n(F)`**: over any non-archimedean local field `F`, the
center `Z(ℋ_ℂ(GL_n(F), I_n(F)))` is canonically isomorphic as a `ℂ`-algebra to the `S_n`-invariant
coweight Laurent polynomial algebra `ℂ[X_*(T_n)]^{S_n}`. -/
noncomputable def iwahoriBernsteinCenterIso {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    Subalgebra.center ℂ (IwahoriConvHecke F n ℂ) ≃ₐ[ℂ] wInvariantCoweightSubalgebra ℂ n :=
  (iwahoriConvBernsteinPresentation F hϖ n).bernsteinCenterAlgEquiv

private lemma exists_isUniformizer : ∃ ϖ : Fˣ, TauCeti.IsUniformizer F ϖ := by
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let ϖ : Fˣ := Units.mk0 (ϖ₀ : F) (fun h ↦ hϖ₀.ne_zero (Subtype.ext h))
  exact ⟨ϖ, (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mpr ⟨ϖ₀, hϖ₀, rfl⟩⟩

/-- The `I_n(F)`-double cosets contained in `GL_n(𝒪_F)` are precisely `{C_{(0, σ)} | σ ∈ S_n}`. -/
theorem openSubgroupCornerDoubleCosets_iwahori_eq_image {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    openSubgroupCornerDoubleCosetsInSubgroup (iwahoriOpenSubgroup F n)
        (integralGLOpenSubgroup F n) (isCompact_integralGLSubgroup F n) =
      Finset.univ.map
        ⟨fun σ : Equiv.Perm (Fin n) ↦ heckeConvCoset F ϖ (finiteWeylElem σ),
          fun ⦃x y⦄ heq ↦ (finiteWeylElem_perm x).symm.trans
            ((congrArg ExtendedAffineWeyl.perm ((heckeConvCoset_eq_iff F hϖ).mp heq)).trans
              (finiteWeylElem_perm y))⟩ := by
  ext D
  rw [mem_openSubgroupCornerDoubleCosetsInSubgroup_iff (iwahoriSubgroup_le_integralGLSubgroup F n)
    (isCompact_integralGLSubgroup F n), coe_integralGLOpenSubgroup,
    mem_integralGLSubgroup_iff_iwahoriBruhatIndex_coweight_eq_zero F hϖ,
    Finset.mem_map]
  constructor
  · intro hcow
    set w := iwahoriBruhatIndex F hϖ n (D.rep : Matrix.GeneralLinearGroup (Fin n) F)
    have hw_eq : w = finiteWeylElem w.perm := by
      apply ExtendedAffineWeyl.ext
      · exact hcow
      · rfl
    refine ⟨w.perm, Finset.mem_univ _, ?_⟩
    change heckeConvCoset F ϖ (finiteWeylElem w.perm) = D
    rw [← hw_eq, ← heckeConvCosetEquiv_apply F hϖ n w]
    exact (heckeConvCosetEquiv F hϖ n).apply_symm_apply D
  · rintro ⟨σ, _, hD⟩
    rw [← hD]
    change (iwahoriBruhatIndex F hϖ n
      ((heckeConvCoset F ϖ (finiteWeylElem σ)).rep :
        Matrix.GeneralLinearGroup (Fin n) F)).coweight = 0
    have hD_eq : iwahoriBruhatIndex F hϖ n
        ((heckeConvCoset F ϖ (finiteWeylElem σ)).rep : Matrix.GeneralLinearGroup (Fin n) F) =
        finiteWeylElem σ :=
      (heckeConvCosetEquiv F hϖ n).left_inv (finiteWeylElem σ)
    rw [hD_eq, finiteWeylElem_coweight]

/-- **Bruhat Flag-Manifold Index Formula**: the relative index `[GL_n(𝒪_F) : I_n(F)]` equals the
Poincaré sum `∑_{σ ∈ S_n} |𝓀_F|^{ℓ(σ)}`. -/
theorem iwahoriSphericalRelIndex_eq_poincareSum (n : ℕ) :
    Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) =
      poincareSum (Nat.card 𝓀[F]) n := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  let P := iwahoriConvBernsteinPresentation F hϖ n
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_residueField_card F))
  have hP_ne : poincareSum (Nat.card 𝓀[F] : ℂ) n ≠ 0 :=
    poincareSum_natCast_ne_zero ℂ (one_le_residueField_card F) n
  have hK_ne : (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (iwahoriSphericalRelIndex_ne_zero F n)
  let S : IwahoriConvHecke F n ℂ :=
    ∑ σ : Equiv.Perm (Fin n), heckeConvT F ϖ ℂ (finiteWeylElem σ)
  have hS_one : S 1 = 1 := by
    have hinj : Function.Injective
        (fun σ : Equiv.Perm (Fin n) ↦ heckeConvCoset F ϖ (finiteWeylElem σ)) := by
      intro σ₁ σ₂ heq
      have hw := (heckeConvCoset_eq_iff F hϖ).mp heq
      exact congrArg ExtendedAffineWeyl.perm hw
    have hsum_apply :
        ∀ (s : Finset (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n) → IwahoriConvHecke F n ℂ),
          (∑ σ ∈ s, g σ) (1 : HeckeCoset _ _ _) = ∑ σ ∈ s, g σ 1 := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih => rw [Finset.sum_cons, Finset.sum_cons, HeckeCosetModule.add_apply, ih]
    rw [hsum_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · rw [finiteWeylElem_one, heckeConvT_one, HeckeCosetModule.one_def,
        HeckeCosetModule.single_apply]
      split_ifs with h1
      · rfl
      · exact absurd rfl h1
    · intro σ _ hσ1
      rw [heckeConvT_def, HeckeCosetModule.single_apply]
      split_ifs with hc
      · exfalso
        apply hσ1
        apply hinj
        dsimp only
        rw [hc, finiteWeylElem_one, heckeConvCoset_one]
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hP_idem_eq : P.sphericalIdem = (poincareSum (Nat.card 𝓀[F] : ℂ) n)⁻¹ • S := by
    change (poincareSum (Nat.card 𝓀[F] : ℂ) n)⁻¹ •
      (∑ σ : Equiv.Perm (Fin n), P.heckeT σ) = _
    congr 1
    exact Finset.sum_congr rfl fun σ _ ↦ iwahoriConvBernsteinPresentation_heckeT F hϖ n σ
  have hIw_idem_eq :
      iwahoriSphericalIdem F n =
        (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ)⁻¹ • S := by
    change ∑ D ∈ openSubgroupCornerDoubleCosetsInSubgroup (iwahoriOpenSubgroup F n)
        (integralGLOpenSubgroup F n) (isCompact_integralGLSubgroup F n),
      HeckeCosetModule.single ℂ D
        (↑(iwahoriSphericalRelIndexUnit F n ℂ)⁻¹ : ℂ) = _
    rw [openSubgroupCornerDoubleCosets_iwahori_eq_image F hϖ n,
      Finset.sum_map, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change HeckeCosetModule.single ℂ (heckeConvCoset F ϖ (finiteWeylElem σ))
      (↑(iwahoriSphericalRelIndexUnit F n ℂ)⁻¹ : ℂ) = _
    have hinv_coe :
        (↑(iwahoriSphericalRelIndexUnit F n ℂ)⁻¹ : ℂ) =
          (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, iwahoriSphericalRelIndexUnit_coe]
    rw [hinv_coe, heckeConvT_def, HeckeCosetModule.smul_single_one]
  have hidem₁ : IsIdempotentElem ((poincareSum (Nat.card 𝓀[F] : ℂ) n)⁻¹ • S) := by
    rw [← hP_idem_eq]
    exact P.isIdempotentElem_sphericalIdem hP_ne
  have hidem₂ :
      IsIdempotentElem
        ((Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ)⁻¹ • S) := by
    rw [← hIw_idem_eq]
    exact isIdempotentElem_iwahoriSphericalIdem F n
  have hSS_1 : (S * S) 1 = poincareSum (Nat.card 𝓀[F] : ℂ) n := by
    have h := congrArg (fun f : IwahoriConvHecke F n ℂ ↦ f 1) hidem₁.eq
    rw [smul_mul_smul_comm, HeckeCosetModule.smul_apply, HeckeCosetModule.smul_apply,
      hS_one, mul_one] at h
    have hmul := congrArg (fun z : ℂ ↦ (poincareSum (Nat.card 𝓀[F] : ℂ) n) ^ 2 * z) h
    have hcancel₁ :
        (poincareSum (Nat.card 𝓀[F] : ℂ) n) ^ 2 *
          (((poincareSum (Nat.card 𝓀[F] : ℂ) n)⁻¹ *
            (poincareSum (Nat.card 𝓀[F] : ℂ) n)⁻¹) * (S * S) 1) = (S * S) 1 := by
      field_simp [hP_ne]
    have hcancel₂ :
        (poincareSum (Nat.card 𝓀[F] : ℂ) n) ^ 2 *
          (poincareSum (Nat.card 𝓀[F] : ℂ) n)⁻¹ = poincareSum (Nat.card 𝓀[F] : ℂ) n := by
      field_simp [hP_ne]
    rwa [hcancel₁, hcancel₂] at hmul
  have hSS_2 :
      (S * S) 1 = (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ) := by
    have h := congrArg (fun f : IwahoriConvHecke F n ℂ ↦ f 1) hidem₂.eq
    rw [smul_mul_smul_comm, HeckeCosetModule.smul_apply, HeckeCosetModule.smul_apply,
      hS_one, mul_one] at h
    have hmul := congrArg
      (fun z : ℂ ↦
        (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ) ^ 2 * z) h
    have hcancel₁ :
        (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ) ^ 2 *
          (((Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ)⁻¹ *
            (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ)⁻¹) *
            (S * S) 1) = (S * S) 1 := by
      field_simp [hK_ne]
    have hcancel₂ :
        (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ) ^ 2 *
          (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ)⁻¹ =
          (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ) := by
      field_simp [hK_ne]
    rwa [hcancel₁, hcancel₂] at hmul
  have hcast_poinc :
      ((poincareSum (Nat.card 𝓀[F]) n : ℕ) : ℂ) = poincareSum (Nat.card 𝓀[F] : ℂ) n := by
    change ((∑ σ : Equiv.Perm (Fin n), (Nat.card 𝓀[F]) ^ permInvCount σ : ℕ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), (Nat.card 𝓀[F] : ℂ) ^ permInvCount σ
    push_cast
    rfl
  exact Nat.cast_inj.mp (hSS_2.symm.trans (hSS_1.trans hcast_poinc.symm))

/-- Agreement of the abstract finite-Weyl spherical idempotent
`(iwahoriConvBernsteinPresentation F hϖ n).sphericalIdem` with the concrete open-subgroup spherical
idempotent `iwahoriSphericalIdem F n` inside `IwahoriConvHecke F n ℂ`. -/
theorem iwahoriConvBernsteinPresentation_sphericalIdem_eq {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    (iwahoriConvBernsteinPresentation F hϖ n).sphericalIdem = iwahoriSphericalIdem F n := by
  have hcast_poinc :
      poincareSum (Nat.card 𝓀[F] : ℂ) n =
        (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ) := by
    rw [iwahoriSphericalRelIndex_eq_poincareSum F n]
    change _ = ((∑ σ : Equiv.Perm (Fin n), (Nat.card 𝓀[F]) ^ permInvCount σ : ℕ) : ℂ)
    push_cast
    rfl
  change (poincareSum (Nat.card 𝓀[F] : ℂ) n)⁻¹ •
      (∑ σ : Equiv.Perm (Fin n), (iwahoriConvBernsteinPresentation F hϖ n).heckeT σ) =
    ∑ D ∈ openSubgroupCornerDoubleCosetsInSubgroup (iwahoriOpenSubgroup F n)
      (integralGLOpenSubgroup F n) (isCompact_integralGLSubgroup F n),
      HeckeCosetModule.single ℂ D (↑(iwahoriSphericalRelIndexUnit F n ℂ)⁻¹ : ℂ)
  rw [hcast_poinc, openSubgroupCornerDoubleCosets_iwahori_eq_image F hϖ n,
    Finset.sum_map, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change _ • (iwahoriConvBernsteinPresentation F hϖ n).heckeT σ =
    HeckeCosetModule.single ℂ (heckeConvCoset F ϖ (finiteWeylElem σ))
      (↑(iwahoriSphericalRelIndexUnit F n ℂ)⁻¹ : ℂ)
  rw [iwahoriConvBernsteinPresentation_heckeT F hϖ n σ, heckeConvT_def,
    HeckeCosetModule.smul_single_one, Units.val_inv_eq_inv_val, iwahoriSphericalRelIndexUnit_coe]

/-- **Bernstein–Satake Center-to-Spherical-Hecke Isomorphism**: canonical `ℂ`-algebra isomorphism
identifying the center `Z(ℋ_ℂ(GL_n(F), I_n(F)))` with the concrete `GL_n(𝒪_F)`-spherical Hecke
algebra `SphericalConvHecke F n ℂ`. -/
noncomputable def iwahoriCenterEquivSphericalHecke {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    Subalgebra.center ℂ (IwahoriConvHecke F n ℂ) ≃ₐ[ℂ] SphericalConvHecke F n ℂ :=
  let he₁ := (iwahoriConvBernsteinPresentation F hϖ n).isIdempotentElem_sphericalIdem
    (poincareSum_natCast_ne_zero ℂ (Nat.le_of_lt Finite.one_lt_card) n)
  let he₂ := isIdempotentElem_iwahoriSphericalIdem F n
  let heq := iwahoriConvBernsteinPresentation_sphericalIdem_eq F hϖ n
  let eCorner : he₁.Corner ≃ₐ[ℂ] he₂.Corner :=
    { toFun := fun x ↦ ⟨x.1, heq ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, heq.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun r ↦ Subtype.ext <| by
        change r • (iwahoriConvBernsteinPresentation F hϖ n).sphericalIdem =
          r • iwahoriSphericalIdem F n
        rw [heq] }
  ((iwahoriConvBernsteinPresentation F hϖ n).centerToSphericalCornerAlgEquivOfNat
      (Nat.le_of_lt Finite.one_lt_card)).trans
    (eCorner.trans (iwahoriSphericalCornerAlgEquiv F n))

/-- **Satake Isomorphism for `GL_n(F)` via the Bernstein Center**: canonical `ℂ`-algebra
isomorphism identifying `SphericalConvHecke F n ℂ = ℋ_ℂ(GL_n(F), GL_n(𝒪_F))` with the
`S_n`-invariant coweight algebra `ℂ[X_*(T_n)]^{S_n}`. -/
noncomputable def sphericalHeckeSatakeIso {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    SphericalConvHecke F n ℂ ≃ₐ[ℂ] wInvariantCoweightSubalgebra ℂ n :=
  (iwahoriCenterEquivSphericalHecke F hϖ n).symm.trans (iwahoriBernsteinCenterIso F hϖ n)

/-- Commutativity of the complex spherical Hecke algebra `SphericalConvHecke F n ℂ` of `GL_n(F)`,
deduced directly from `sphericalHeckeSatakeIso`. -/
theorem sphericalHecke_mul_comm (n : ℕ) (x y : SphericalConvHecke F n ℂ) :
    x * y = y * x := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  apply (sphericalHeckeSatakeIso F hϖ n).injective
  rw [map_mul, map_mul, mul_comm]

end PadicBernsteinAndSatake

/-! ### 4. Concrete `ℚ_p` Specializations, Rank-Two Index, and Mod-`p` Non-Invertibility -/

section ConcretePadicSynthesis

/-- Rank-two Poincaré polynomial: `poincareSum q 2 = 1 + q` over every semiring `R`. -/
theorem poincareSum_rank_two {R : Type*} [Semiring R] (q : R) :
    poincareSum q 2 = 1 + q := by
  classical
  let s : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
  have h1s : (1 : Equiv.Perm (Fin 2)) ≠ s := by
    intro heq
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) heq
    change (0 : Fin 2) = Equiv.swap (0 : Fin 2) 1 0 at h0
    rw [Equiv.swap_apply_left] at h0
    exact Fin.zero_ne_one h0
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, s} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    fin_cases σ
    · left
      decide
    · right
      decide
  change (∑ σ ∈ Finset.univ, q ^ permInvCount σ) = 1 + q
  rw [huniv, Finset.sum_pair h1s, permInvCount_one, pow_zero]
  have hs_inv : permInvCount s = 1 := permInvCount_adjacent_swap (0 : Fin 2) Nat.one_lt_two
  rw [hs_inv, pow_one]

/-- Projective-line index formula for `GL_2(ℚ_p)`: `[GL_2(ℤ_p) : I_2(ℚ_p)] = p + 1`. -/
theorem padicGL2_sphericalRelIndex (p : ℕ) [Fact (Nat.Prime p)] :
    Subgroup.relIndex (iwahoriSubgroup ℚ_[p] 2) (integralGLSubgroup ℚ_[p] 2) = p + 1 := by
  rw [iwahoriSphericalRelIndex_eq_poincareSum ℚ_[p] 2, poincareSum_rank_two,
    natCard_residueField_padic_eq p, add_comm]

section PrimeTwoAndThree

local instance instFactPrimeTwoMain : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeThreeMain : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete `ℚ_2` synthesis theorem: `[GL_2(ℤ_2) : I_2(ℚ_2)] = 3`, every characteristic operator
`heckeConvT ℚ_[2] ϖ₂ ℂ w` is invertible, and `SphericalConvHecke ℚ_[2] n ℂ` is commutative. -/
theorem padicTwo_iwahoriMatsumoto_synthesis (n : ℕ) (w : ExtendedAffineWeyl n)
    (x y : SphericalConvHecke ℚ_[2] n ℂ) :
    Subgroup.relIndex (iwahoriSubgroup ℚ_[2] 2) (integralGLSubgroup ℚ_[2] 2) = 3 ∧
      IsUnit (heckeConvT ℚ_[2] (padicUniformizer 2) ℂ w) ∧
      x * y = y * x :=
  ⟨padicGL2_sphericalRelIndex 2,
   isUnit_heckeConvT_charZero ℚ_[2] (isUniformizer_padicUniformizer 2) ℂ w,
   sphericalHecke_mul_comm ℚ_[2] n x y⟩

/-- Concrete `ℚ_3` synthesis theorem: `[GL_2(ℤ_3) : I_2(ℚ_3)] = 4`, the presentation equivalence
maps `wordT` to `heckeConvT`, and `iwahoriBernsteinCenterIso` is surjective onto
`wInvariantCoweightSubalgebra ℂ n`. -/
theorem padicThree_iwahoriMatsumoto_synthesis (n : ℕ) (w : ExtendedAffineWeyl n) :
    Subgroup.relIndex (iwahoriSubgroup ℚ_[3] 2) (integralGLSubgroup ℚ_[3] 2) = 4 ∧
      iwahoriConvPresentationAlgEquiv ℚ_[3] (isUniformizer_padicUniformizer 3) ℤ n
        (AffineHeckePresentation.wordT ℤ (Nat.card 𝓀[ℚ_[3]]) w) =
        heckeConvT ℚ_[3] (padicUniformizer 3) ℤ w ∧
      Function.Surjective
        (iwahoriBernsteinCenterIso ℚ_[3] (isUniformizer_padicUniformizer 3) n) :=
  ⟨padicGL2_sphericalRelIndex 3,
   iwahoriConvPresentationAlgEquiv_wordT ℚ_[3] (isUniformizer_padicUniformizer 3) ℤ n w,
   (iwahoriBernsteinCenterIso ℚ_[3] (isUniformizer_padicUniformizer 3) n).surjective⟩

end PrimeTwoAndThree

/-- **Natural-Characteristic Non-Invertibility Sharpness**: in contrast to
`isUnit_heckeConvT_charZero` over `ℚ` and `ℂ`, over the mod-`p` coefficient field `ZMod p`
(where `q = |𝓀_{ℚ_p}| = p = 0`), the simple finite reflection operator `T_{s_0}` in
`IwahoriConvHecke ℚ_[p] 2 (ZMod p)` is not a unit. -/
theorem sharpness_modP_heckeConvT_not_isUnit (p : ℕ) [Fact (Nat.Prime p)] :
    ¬ IsUnit
      (heckeConvT ℚ_[p] (padicUniformizer p) (ZMod p)
        (simpleFiniteRefl (0 : Fin 2) Nat.one_lt_two)) := by
  have _ : Fact (1 < p) := ⟨Nat.Prime.one_lt Fact.out⟩
  have hq0 : ((Nat.card 𝓀[ℚ_[p]] : ZMod p)) = 0 := by
    rw [natCard_residueField_padic_eq p, ZMod.natCast_self]
  let H₀ : IwahoriMatsumotoBasis (ZMod p) 0 2 (IwahoriConvHecke ℚ_[p] 2 (ZMod p)) :=
    iwahoriMatsumotoBasisCongrQ hq0
      (iwahoriConvMatsumotoBasis ℚ_[p] (isUniformizer_padicUniformizer p) (ZMod p) 2)
  have hnot := sharpness_zeroHecke_basis_not_isUnit H₀
  change ¬ IsUnit
    ((iwahoriConvMatsumotoBasis ℚ_[p] (isUniformizer_padicUniformizer p) (ZMod p) 2).basis
      (simpleFiniteRefl (0 : Fin 2) Nat.one_lt_two)) at hnot
  rwa [iwahoriConvMatsumotoBasis_basis_apply] at hnot

end ConcretePadicSynthesis

end PadicGroups
