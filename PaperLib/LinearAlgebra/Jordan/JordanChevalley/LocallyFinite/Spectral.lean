module

public import PaperLib.LinearAlgebra.Jordan.JordanChevalley.LocallyFinite.Basic
public import PaperLib.RingTheory.Derivation.EDerivation.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Invariants
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Algebraic Compatibility and Spectral Decomposition of Locally Finite Operators

This module extends `PaperLib.LinearAlgebra.Jordan.JordanChevalley.LocallyFinite.Basic` with:

1. **Derivation and algebra-endomorphism compatibility**: over any perfect field $K$ and any
   (not necessarily associative, unital, or finite-dimensional) $K$-algebra $A$, the canonical
   locally finite nilpotent and semisimple parts of a locally finite derivation remain derivations
   (`PaperLib.DerivationLieAlgebra.lfNilpotentPart`,
   `PaperLib.DerivationLieAlgebra.lfSemisimplePart`), while the canonical locally finite semisimple
   part of a locally finite non-unital algebra endomorphism remains multiplicative
   (`PaperLib.NonUnitalAlgHom.lfSemisimplePart`).
2. **Eigenspace grading and spectral range decompositions**: over an algebraically closed field $K$,
   the eigenspaces of $f_{\mathrm{ss}}$ form an internal direct sum equal to the generalized
   eigenspaces of $f$, satisfy the additive/multiplicative grading laws under derivations and
   algebra endomorphisms, and yield exact kernel and image decompositions for $f$ and $1 - \varphi$
   including $\mathrm{im}(f_{\mathrm{nil}}) \le \mathrm{im}(f)$.
3. **Infinite-dimensional witnesses**: on $\mathbb{Q}[X]$ and $\mathbb{Q}[X] \times \mathbb{Q}[X]$,
   the Euler operator $X \frac{\mathrm{d}}{\mathrm{d}X}$ is globally semisimple,
   $\frac{\mathrm{d}}{\mathrm{d}X} \times X \frac{\mathrm{d}}{\mathrm{d}X}$ exhibits a
   nontrivial locally finite Jordan–Chevalley decomposition whose nilpotent part is not globally
   nilpotent, and multiplication by $X$ admits no locally finite Jordan–Chevalley decomposition.

## Main declarations

* `PaperLib.Module.End.lfNilpotentPart_map_mul_of_leibniz`,
  `PaperLib.Module.End.lfSemisimplePart_map_mul_of_leibniz`,
  `PaperLib.DerivationLieAlgebra.lfNilpotentPart`,
  `PaperLib.DerivationLieAlgebra.lfSemisimplePart`,
  `PaperLib.Module.End.lfSemisimplePart_map_mul_of_algHom`,
  `PaperLib.NonUnitalAlgHom.lfSemisimplePart`:
  derivation and non-unital algebra endomorphism compatibility.
* `PaperLib.Module.End.mul_mem_eigenspace_add_of_leibniz`,
  `PaperLib.Module.End.mul_mem_eigenspace_mul_of_algHom`: eigenspace grading under derivations and
  algebra endomorphisms.
* `PaperLib.Module.End.iSup_eigenspace_lfSemisimplePart_eq_top`,
  `PaperLib.Module.End.isInternal_eigenspace_lfSemisimplePart`,
  `PaperLib.Module.End.maxGenEigenspace_eq_eigenspace_lfSemisimplePart`,
  `PaperLib.Module.End.ker_sub_algebraMap_eq_ker_lfNilpotentPart_inf_eigenspace`,
  `PaperLib.Module.End.ker_eq_ker_lfNilpotentPart_inf_eigenspace_zero`,
  `PaperLib.Module.End.ker_le_eigenspace_lfSemisimplePart_zero`,
  `PaperLib.Module.End.eigenspace_lfSemisimplePart_le_range_of_ne_zero`,
  `PaperLib.Module.End.range_lfNilpotentPart_le_range`,
  `PaperLib.Module.End.range_eq_map_eigenspace_zero_sup_iSup`,
  `PaperLib.Module.End.ker_one_sub_eq_ker_lfNilpotentPart_inf_eigenspace_one`,
  `PaperLib.Module.End.ker_one_sub_le_eigenspace_lfSemisimplePart_one`,
  `PaperLib.Module.End.eigenspace_lfSemisimplePart_le_range_one_sub_of_ne_one`,
  `PaperLib.Module.End.range_one_sub_eq_map_eigenspace_one_sup_iSup`: spectral decompositions over
  algebraically closed fields.
* `PaperLib.Polynomial.isSemisimple_euler`,
  `PaperLib.Polynomial.isLocallyFiniteAdditiveJordanDecomposition_derivative'_prodMap_euler`,
  `PaperLib.Polynomial.not_exists_isLocallyFiniteAdditiveJordanDecomposition_mul_X`:
  infinite-dimensional non-vacuity and sharpness witnesses.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer,
  New York (1991), doi:10.1007/978-1-4612-0941-6.
* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics 21, Springer-Verlag,
  New York (1975), doi:10.1007/978-1-4684-9443-3.
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*, Elements of Mathematics,
  Springer-Verlag, Berlin (1998), ISBN 3-540-64242-0.
-/

public section

namespace PaperLib

open _root_.DirectSum _root_.Module _root_.Polynomial
open scoped TensorProduct

/-! ### 1. Compatibility with derivations and non-unital algebra endomorphisms -/

section AlgebraCompatibility

variable {K A : Type*} [Field K] [PerfectField K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

namespace Module.End

open _root_.Module.End

/-- If a locally finite endomorphism `δ : End K A` over a perfect field `K` satisfies the
Leibniz rule on a (not necessarily associative, unital, or finite-dimensional) `K`-algebra `A`,
then so does `lfSemisimplePart δ hδ`. -/
theorem lfSemisimplePart_map_mul_of_leibniz {δ : End K A} (hδ : δ.IsLocallyFinite)
    (hleib : ∀ x y : A, δ (x * y) = δ x * y + x * δ y) (x y : A) :
    lfSemisimplePart δ hδ (x * y) =
      lfSemisimplePart δ hδ x * y + x * lfSemisimplePart δ hδ y := by
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hδ x
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hδ y
  let U := δ.krylovSubmodule x
  let V := δ.krylovSubmodule y
  have hU := δ.krylovSubmodule_mem_invtSubmodule x
  have hV := δ.krylovSubmodule_mem_invtSubmodule y
  let mulA : A ⊗[K] A →ₗ[K] A := TensorProduct.lift (_root_.LinearMap.mul K A)
  let mUV : U ⊗[K] V →ₗ[K] A := mulA ∘ₗ TensorProduct.map U.subtype V.subtype
  let P : Submodule K A := _root_.LinearMap.range mUV
  have : _root_.Module.Finite K P := _root_.Module.Finite.range mUV
  let δU : End K U := δ.restrict hU
  let δV : End K V := δ.restrict hV
  have hm_inter : ∀ z : U ⊗[K] V, δ (mUV z) = mUV (kroneckerSum δU δV z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [mUV, mulA, δU, δV, _root_.LinearMap.coe_comp, Function.comp_apply,
        TensorProduct.map_tmul, Submodule.coe_subtype, TensorProduct.lift.tmul,
        _root_.LinearMap.mul_apply', kroneckerSum_tmul, map_add]
      exact hleib u.1 v.1
    | add a b ha hb => simp [map_add, ha, hb]
  have hP : P ∈ δ.invtSubmodule := by
    rintro _ ⟨z, rfl⟩
    rw [Submodule.mem_comap]
    change δ (mUV z) ∈ P
    rw [hm_inter z]
    exact _root_.LinearMap.mem_range_self mUV _
  let δP : End K P := δ.restrict hP
  let mP : U ⊗[K] V →ₗ[K] P := mUV.codRestrict P (_root_.LinearMap.mem_range_self mUV)
  have hinter : mP ∘ₗ kroneckerSum δU δV = δP ∘ₗ mP := by
    refine TensorProduct.ext' fun u v ↦ Subtype.ext ?_
    exact (hm_inter (u ⊗ₜ[K] v)).symm
  have hss := comp_semisimplePart_eq_of_comp_eq hinter
  rw [semisimplePart_kroneckerSum] at hss
  have hxU : x ∈ U := δ.mem_krylovSubmodule_self x
  have hyV : y ∈ V := δ.mem_krylovSubmodule_self y
  have hxyP : x * y ∈ P := ⟨⟨x, hxU⟩ ⊗ₜ[K] ⟨y, hyV⟩, by simp [mUV, mulA]⟩
  have hval := congrArg Subtype.val
    (_root_.LinearMap.congr_fun hss (⟨x, hxU⟩ ⊗ₜ[K] ⟨y, hyV⟩))
  simp only [_root_.LinearMap.comp_apply, kroneckerSum_tmul, map_add, Submodule.coe_add, mP,
    mUV, mulA] at hval
  rw [lfSemisimplePart_apply_of_mem_invtSubmodule δ hδ hU hxU,
    lfSemisimplePart_apply_of_mem_invtSubmodule δ hδ hV hyV,
    lfSemisimplePart_apply_of_mem_invtSubmodule δ hδ hP hxyP]
  exact hval.symm

/-- If a locally finite endomorphism `δ : End K A` over a perfect field `K` satisfies the
Leibniz rule on `A`, then so does `lfNilpotentPart δ hδ`. -/
theorem lfNilpotentPart_map_mul_of_leibniz {δ : End K A} (hδ : δ.IsLocallyFinite)
    (hleib : ∀ x y : A, δ (x * y) = δ x * y + x * δ y) (x y : A) :
    lfNilpotentPart δ hδ (x * y) =
      lfNilpotentPart δ hδ x * y + x * lfNilpotentPart δ hδ y := by
  have hsub := sub_lfSemisimplePart_eq_lfNilpotentPart δ hδ
  rw [← hsub, _root_.LinearMap.sub_apply, hleib, lfSemisimplePart_map_mul_of_leibniz hδ hleib,
    _root_.LinearMap.sub_apply, _root_.LinearMap.sub_apply, sub_mul, mul_sub]
  abel

/-- If a locally finite endomorphism `φ : A →ₙₐ[K] A` is a non-unital `K`-algebra endomorphism
over a perfect field `K`, then its canonical locally finite semisimple part is multiplicative. -/
theorem lfSemisimplePart_map_mul_of_algHom (φ : A →ₙₐ[K] A)
    (hφ : IsLocallyFinite (NonUnitalAlgHom.toLinearMap φ)) (x y : A) :
    lfSemisimplePart (NonUnitalAlgHom.toLinearMap φ) hφ (x * y) =
      lfSemisimplePart (NonUnitalAlgHom.toLinearMap φ) hφ x *
        lfSemisimplePart (NonUnitalAlgHom.toLinearMap φ) hφ y := by
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hφ x
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hφ y
  let f : End K A := NonUnitalAlgHom.toLinearMap φ
  let U := f.krylovSubmodule x
  let V := f.krylovSubmodule y
  have hU := f.krylovSubmodule_mem_invtSubmodule x
  have hV := f.krylovSubmodule_mem_invtSubmodule y
  let mulA : A ⊗[K] A →ₗ[K] A := TensorProduct.lift (_root_.LinearMap.mul K A)
  let mUV : U ⊗[K] V →ₗ[K] A := mulA ∘ₗ TensorProduct.map U.subtype V.subtype
  let P : Submodule K A := _root_.LinearMap.range mUV
  have : _root_.Module.Finite K P := _root_.Module.Finite.range mUV
  let fU : End K U := f.restrict hU
  let fV : End K V := f.restrict hV
  have hm_inter : ∀ z : U ⊗[K] V, f (mUV z) = mUV (TensorProduct.map fU fV z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [mUV, mulA, fU, fV, _root_.LinearMap.coe_comp, Function.comp_apply,
        TensorProduct.map_tmul, Submodule.coe_subtype, TensorProduct.lift.tmul,
        _root_.LinearMap.mul_apply', f, NonUnitalAlgHom.toLinearMap_apply]
      exact map_mul φ u.1 v.1
    | add a b ha hb => simp [map_add, ha, hb]
  have hP : P ∈ f.invtSubmodule := by
    rintro _ ⟨z, rfl⟩
    rw [Submodule.mem_comap]
    change f (mUV z) ∈ P
    rw [hm_inter z]
    exact _root_.LinearMap.mem_range_self mUV _
  let fP : End K P := f.restrict hP
  let mP : U ⊗[K] V →ₗ[K] P := mUV.codRestrict P (_root_.LinearMap.mem_range_self mUV)
  have hinter : mP ∘ₗ TensorProduct.map fU fV = fP ∘ₗ mP := by
    refine TensorProduct.ext' fun u v ↦ Subtype.ext ?_
    exact (hm_inter (u ⊗ₜ[K] v)).symm
  have hss := comp_semisimplePart_eq_of_comp_eq hinter
  rw [semisimplePart_tensorProduct] at hss
  have hxU : x ∈ U := f.mem_krylovSubmodule_self x
  have hyV : y ∈ V := f.mem_krylovSubmodule_self y
  have hxyP : x * y ∈ P := ⟨⟨x, hxU⟩ ⊗ₜ[K] ⟨y, hyV⟩, by simp [mUV, mulA]⟩
  have hval := congrArg Subtype.val
    (_root_.LinearMap.congr_fun hss (⟨x, hxU⟩ ⊗ₜ[K] ⟨y, hyV⟩))
  simp only [_root_.LinearMap.comp_apply, TensorProduct.map_tmul, mP, mUV, mulA] at hval
  change lfSemisimplePart f hφ (x * y) = lfSemisimplePart f hφ x * lfSemisimplePart f hφ y
  rw [lfSemisimplePart_apply_of_mem_invtSubmodule f hφ hU hxU,
    lfSemisimplePart_apply_of_mem_invtSubmodule f hφ hV hyV,
    lfSemisimplePart_apply_of_mem_invtSubmodule f hφ hP hxyP]
  exact hval.symm

omit [PerfectField K] in
/-- If `s : End K A` satisfies the Leibniz rule, then `s.eigenspace μ * s.eigenspace ν ≤
s.eigenspace (μ + ν)`. -/
theorem mul_mem_eigenspace_add_of_leibniz {s : End K A}
    (hleib : ∀ x y : A, s (x * y) = s x * y + x * s y) {μ ν : K} {x y : A}
    (hx : x ∈ s.eigenspace μ) (hy : y ∈ s.eigenspace ν) :
    x * y ∈ s.eigenspace (μ + ν) := by
  rw [mem_eigenspace_iff] at hx hy ⊢
  rw [hleib, hx, hy, smul_mul_assoc, mul_smul_comm, add_smul]

omit [PerfectField K] in
/-- If `s : A →ₙₐ[K] A`, then `s.eigenspace μ * s.eigenspace ν ≤ s.eigenspace (μ * ν)`. -/
theorem mul_mem_eigenspace_mul_of_algHom (s : A →ₙₐ[K] A) {μ ν : K} {x y : A}
    (hx : x ∈ eigenspace (NonUnitalAlgHom.toLinearMap s) μ)
    (hy : y ∈ eigenspace (NonUnitalAlgHom.toLinearMap s) ν) :
    x * y ∈ eigenspace (NonUnitalAlgHom.toLinearMap s) (μ * ν) := by
  rw [mem_eigenspace_iff] at hx hy ⊢
  change s (x * y) = (μ * ν) • (x * y)
  rw [map_mul]
  change NonUnitalAlgHom.toLinearMap s x * NonUnitalAlgHom.toLinearMap s y = _
  rw [hx, hy, smul_mul_assoc, mul_smul_comm, smul_smul]

end Module.End

namespace DerivationLieAlgebra

open TauCeti (derivationLieAlgebra mem_derivationLieAlgebra)

/-- Canonical locally finite semisimple part of a locally finite derivation
`D : TauCeti.derivationLieAlgebra K A`, bundled as a derivation. -/
@[expose]
noncomputable def lfSemisimplePart (D : derivationLieAlgebra K A)
    (hD : _root_.Module.End.IsLocallyFinite (D : End K A)) : derivationLieAlgebra K A :=
  ⟨Module.End.lfSemisimplePart (D : End K A) hD,
    mem_derivationLieAlgebra.mpr
      (Module.End.lfSemisimplePart_map_mul_of_leibniz hD (mem_derivationLieAlgebra.mp D.2))⟩

/-- Canonical locally finite nilpotent part of a locally finite derivation
`D : TauCeti.derivationLieAlgebra K A`, bundled as a derivation. -/
@[expose]
noncomputable def lfNilpotentPart (D : derivationLieAlgebra K A)
    (hD : _root_.Module.End.IsLocallyFinite (D : End K A)) : derivationLieAlgebra K A :=
  ⟨Module.End.lfNilpotentPart (D : End K A) hD,
    mem_derivationLieAlgebra.mpr
      (Module.End.lfNilpotentPart_map_mul_of_leibniz hD (mem_derivationLieAlgebra.mp D.2))⟩

@[simp, grind =]
theorem coe_lfSemisimplePart (D : derivationLieAlgebra K A)
    (hD : _root_.Module.End.IsLocallyFinite (D : End K A)) :
    ((lfSemisimplePart D hD : derivationLieAlgebra K A) : End K A) =
      Module.End.lfSemisimplePart (D : End K A) hD :=
  rfl

@[simp, grind =]
theorem coe_lfNilpotentPart (D : derivationLieAlgebra K A)
    (hD : _root_.Module.End.IsLocallyFinite (D : End K A)) :
    ((lfNilpotentPart D hD : derivationLieAlgebra K A) : End K A) =
      Module.End.lfNilpotentPart (D : End K A) hD :=
  rfl

/-- `lfNilpotentPart D hD + lfSemisimplePart D hD = D`. -/
@[simp, grind =]
theorem lfNilpotentPart_add_lfSemisimplePart (D : derivationLieAlgebra K A)
    (hD : _root_.Module.End.IsLocallyFinite (D : End K A)) :
    lfNilpotentPart D hD + lfSemisimplePart D hD = D := by
  apply _root_.TauCeti.derivationLieAlgebra.ext
  intro x
  exact _root_.LinearMap.congr_fun
    (Module.End.lfNilpotentPart_add_lfSemisimplePart (D : End K A) hD) x

end DerivationLieAlgebra

namespace NonUnitalAlgHom

/-- Canonical locally finite semisimple part of a locally finite non-unital `K`-algebra
endomorphism `φ : A →ₙₐ[K] A`, bundled as a non-unital `K`-algebra endomorphism. -/
@[expose]
noncomputable def lfSemisimplePart (φ : A →ₙₐ[K] A)
    (hφ : _root_.Module.End.IsLocallyFinite (toLinearMap φ)) : A →ₙₐ[K] A where
  toFun := Module.End.lfSemisimplePart (toLinearMap φ) hφ
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' := Module.End.lfSemisimplePart_map_mul_of_algHom φ hφ

@[simp, grind =]
theorem toLinearMap_lfSemisimplePart (φ : A →ₙₐ[K] A)
    (hφ : _root_.Module.End.IsLocallyFinite (toLinearMap φ)) :
    toLinearMap (lfSemisimplePart φ hφ) =
      Module.End.lfSemisimplePart (toLinearMap φ) hφ :=
  rfl

@[simp, grind =]
theorem lfSemisimplePart_apply (φ : A →ₙₐ[K] A)
    (hφ : _root_.Module.End.IsLocallyFinite (toLinearMap φ)) (x : A) :
    lfSemisimplePart φ hφ x =
      Module.End.lfSemisimplePart (toLinearMap φ) hφ x :=
  rfl

end NonUnitalAlgHom

end AlgebraCompatibility

/-! ### 2. Spectral decomposition and range formula over algebraically closed fields -/

namespace Module.End

open _root_.Module.End

section AlgClosedSpectral

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]

/-- Over an algebraically closed field $K$, the eigenspaces of `lfSemisimplePart f hf` span
$V$. -/
theorem iSup_eigenspace_lfSemisimplePart_eq_top (f : End K V) (hf : f.IsLocallyFinite) :
    ⨆ μ : K, (lfSemisimplePart f hf).eigenspace μ = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf v
  let W := f.krylovSubmodule v
  have hW := f.krylovSubmodule_mem_invtSubmodule v
  have hWs := mem_invtSubmodule_lfSemisimplePart_of_mem_invtSubmodule f hf hW
  let sW : End K W := (lfSemisimplePart f hf).restrict hWs
  have hrest : sW = semisimplePart (f.restrict hW : End K W) := by
    ext ⟨y, hy⟩
    exact lfSemisimplePart_apply_of_mem_invtSubmodule f hf hW hy
  have hss : sW.IsSemisimple :=
    hrest ▸ isSemisimple_semisimplePart (f.restrict hW : End K W)
  have hspan : ⨆ μ : K, sW.eigenspace μ = ⊤ := IsSemisimple.iSup_eigenspace_eq_top hss
  have hvW : (⟨v, f.mem_krylovSubmodule_self v⟩ : W) ∈ ⨆ μ : K, sW.eigenspace μ :=
    hspan ▸ Submodule.mem_top
  have hmap : (⨆ μ : K, sW.eigenspace μ).map W.subtype ≤
      ⨆ μ : K, (lfSemisimplePart f hf).eigenspace μ := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun μ ↦ ?_
    rintro _ ⟨⟨u, hu⟩, hu_mem, rfl⟩
    rw [SetLike.mem_coe, mem_eigenspace_iff] at hu_mem
    rw [Submodule.coe_subtype, mem_eigenspace_iff]
    exact congrArg Subtype.val hu_mem
  exact hmap (Submodule.mem_map_of_mem hvW)

variable [DecidableEq K] in
/-- Over an algebraically closed field $K$, $V$ is the internal direct sum of the eigenspaces of
`lfSemisimplePart f hf`. -/
theorem isInternal_eigenspace_lfSemisimplePart (f : End K V) (hf : f.IsLocallyFinite) :
    _root_.DirectSum.IsInternal (fun μ : K ↦ (lfSemisimplePart f hf).eigenspace μ) :=
  _root_.DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (lfSemisimplePart f hf).eigenspaces_iSupIndep
    (iSup_eigenspace_lfSemisimplePart_eq_top f hf)

/-- Over an algebraically closed field $K$, the maximal generalized $\mu$-eigenspace of a locally
finite endomorphism `f` equals the $\mu$-eigenspace of `lfSemisimplePart f hf`. -/
theorem maxGenEigenspace_eq_eigenspace_lfSemisimplePart (f : End K V)
    (hf : f.IsLocallyFinite) (μ : K) :
    f.maxGenEigenspace μ = (lfSemisimplePart f hf).eigenspace μ := by
  ext x
  rw [mem_maxGenEigenspace, mem_eigenspace_iff]
  have := isLocallyFinite_iff_forall_finite_krylovSubmodule.mp hf x
  let W := f.krylovSubmodule x
  have hW := f.krylovSubmodule_mem_invtSubmodule x
  have hxW : x ∈ W := f.mem_krylovSubmodule_self x
  let fW : End K W := f.restrict hW
  have hgen := maxGenEigenspace_add_eq_eigenspace_of_isNilpotent_of_isFinitelySemisimple
    (isNilpotent_nilpotentPart fW)
    (isSemisimple_semisimplePart fW).isFinitelySemisimple
    (commute_nilpotentPart_semisimplePart fW) μ
  rw [nilpotentPart_add_semisimplePart] at hgen
  have heqv : (⟨x, hxW⟩ : W) ∈ fW.maxGenEigenspace μ ↔
      (⟨x, hxW⟩ : W) ∈ (semisimplePart fW).eigenspace μ := by
    rw [hgen]
  have hlhs : (⟨x, hxW⟩ : W) ∈ fW.maxGenEigenspace μ ↔
      ∃ k : ℕ, ((f - μ • 1) ^ k) x = 0 := by
    rw [mem_maxGenEigenspace]
    refine exists_congr fun k ↦ ?_
    have hsub : fW - μ • 1 =
        (f - μ • 1).restrict (fun y hy ↦ by
          rw [_root_.LinearMap.sub_apply, _root_.LinearMap.smul_apply, _root_.one_apply_eq_self]
          exact W.sub_mem (hW hy) (W.smul_mem μ hy)) := by
      ext ⟨y, hy⟩; rfl
    have hpow : (((fW - μ • 1) ^ k) ⟨x, hxW⟩ : V) = ((f - μ • 1) ^ k) x := by
      rw [hsub, pow_restrict, _root_.LinearMap.coe_restrict_apply]
    constructor
    · intro h; rw [← hpow, h, Submodule.coe_zero]
    · intro h; exact Subtype.ext (by rw [hpow, h, Submodule.coe_zero])
  have hrhs : (⟨x, hxW⟩ : W) ∈ (semisimplePart fW).eigenspace μ ↔
      lfSemisimplePart f hf x = μ • x := by
    rw [mem_eigenspace_iff, lfSemisimplePart_apply_of_mem_invtSubmodule f hf hW hxW]
    constructor
    · intro h; simpa using congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  exact hlhs.symm.trans (heqv.trans hrhs)

/-- For every scalar `μ : K`,
`ker (f - μ • 1) = ker (lfNilpotentPart f hf) ⊓ (lfSemisimplePart f hf).eigenspace μ`. -/
theorem ker_sub_algebraMap_eq_ker_lfNilpotentPart_inf_eigenspace (f : End K V)
    (hf : f.IsLocallyFinite) (μ : K) :
    _root_.LinearMap.ker (f - μ • 1) =
      _root_.LinearMap.ker (lfNilpotentPart f hf) ⊓ (lfSemisimplePart f hf).eigenspace μ := by
  ext x
  simp only [_root_.LinearMap.mem_ker, Submodule.mem_inf, mem_eigenspace_iff,
    _root_.LinearMap.sub_apply, _root_.LinearMap.smul_apply, _root_.one_apply_eq_self, sub_eq_zero]
  have hsum := lfNilpotentPart_add_lfSemisimplePart f hf
  have hsub := sub_lfSemisimplePart_eq_lfNilpotentPart f hf
  constructor
  · intro hx
    have hmax : x ∈ f.maxGenEigenspace μ := by
      rw [mem_maxGenEigenspace]
      exact ⟨1, by simp [_root_.LinearMap.sub_apply, _root_.one_apply_eq_self, hx]⟩
    rw [maxGenEigenspace_eq_eigenspace_lfSemisimplePart f hf μ, mem_eigenspace_iff] at hmax
    refine ⟨?_, hmax⟩
    rw [← hsub, _root_.LinearMap.sub_apply, hx, hmax, sub_self]
  · rintro ⟨hn, hs⟩
    rw [← hsum, _root_.LinearMap.add_apply, hn, hs, zero_add]

/-- Kernel decomposition at zero:
`ker f = ker (lfNilpotentPart f hf) ⊓ (lfSemisimplePart f hf).eigenspace 0`. -/
theorem ker_eq_ker_lfNilpotentPart_inf_eigenspace_zero (f : End K V) (hf : f.IsLocallyFinite) :
    _root_.LinearMap.ker f =
      _root_.LinearMap.ker (lfNilpotentPart f hf) ⊓ (lfSemisimplePart f hf).eigenspace 0 := by
  simpa using ker_sub_algebraMap_eq_ker_lfNilpotentPart_inf_eigenspace f hf 0

/-- `ker f ≤ (lfSemisimplePart f hf).eigenspace 0`. -/
theorem ker_le_eigenspace_lfSemisimplePart_zero (f : End K V) (hf : f.IsLocallyFinite) :
    _root_.LinearMap.ker f ≤ (lfSemisimplePart f hf).eigenspace 0 :=
  (ker_eq_ker_lfNilpotentPart_inf_eigenspace_zero f hf) ▸ inf_le_right

/-- For every nonzero `μ : K`, `(lfSemisimplePart f hf).eigenspace μ` is invariant under `f` and
`lfNilpotentPart f hf`, and is contained in `LinearMap.range f`. -/
theorem eigenspace_lfSemisimplePart_le_range_of_ne_zero (f : End K V) (hf : f.IsLocallyFinite)
    {μ : K} (hμ : μ ≠ 0) :
    (lfSemisimplePart f hf).eigenspace μ ≤ _root_.LinearMap.range f := by
  let s := lfSemisimplePart f hf
  let n := lfNilpotentPart f hf
  have hE_n : s.eigenspace μ ∈ n.invtSubmodule := fun y hy ↦ by
    rw [Submodule.mem_comap]
    exact mapsTo_genEigenspace_of_comm (commute_lfNilpotentPart_lfSemisimplePart f hf).symm μ 1 hy
  let F : s.eigenspace μ ≃ₗ[K] s.eigenspace μ :=
    _root_.LinearEquiv.smulOfNeZero K (s.eigenspace μ) μ hμ
  let nE : End K (s.eigenspace μ) := n.restrict hE_n
  have hnE : nE.IsLocallyNilpotent := (isLocallyNilpotent_lfNilpotentPart f hf).restrict hE_n
  have hFn : Commute (F : End K (s.eigenspace μ)) nE :=
    _root_.LinearMap.ext fun z ↦ (map_smul nE μ z).symm
  let φ : s.eigenspace μ ≃ₗ[K] s.eigenspace μ :=
    F.addOfCommuteIsLocallyNilpotent hFn hnE
  have hsum := lfNilpotentPart_add_lfSemisimplePart f hf
  intro x hx
  obtain ⟨y, hy⟩ := φ.surjective ⟨x, hx⟩
  refine ⟨y.1, ?_⟩
  have hy_eq : ((φ y : s.eigenspace μ) : V) = x := congrArg Subtype.val hy
  have hsy : s y.1 = μ • y.1 := mem_eigenspace_iff.mp y.2
  have hfy : f y.1 = μ • y.1 + n y.1 := by
    rw [← hsum, _root_.LinearMap.add_apply]
    change n y.1 + s y.1 = _
    rw [hsy, add_comm]
  have hφy : ((φ y : s.eigenspace μ) : V) = μ • y.1 + n y.1 := by
    rw [_root_.LinearEquiv.addOfCommuteIsLocallyNilpotent_apply, Submodule.coe_add]
    rfl
  rw [hfy, ← hφy, hy_eq]

/-- `LinearMap.range (lfNilpotentPart f hf) ≤ LinearMap.range f` over an algebraically closed
field. -/
theorem range_lfNilpotentPart_le_range (f : End K V) (hf : f.IsLocallyFinite) :
    _root_.LinearMap.range (lfNilpotentPart f hf) ≤ _root_.LinearMap.range f := by
  let s := lfSemisimplePart f hf
  let n := lfNilpotentPart f hf
  have hsum := lfNilpotentPart_add_lfSemisimplePart f hf
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ ⨆ μ : K, s.eigenspace μ :=
    (iSup_eigenspace_lfSemisimplePart_eq_top f hf) ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem μ y hy =>
    by_cases hμ : μ = 0
    · subst hμ
      have hsy : s y = 0 := by simpa [mem_eigenspace_iff] using hy
      refine ⟨y, ?_⟩
      rw [_root_.LinearMap.congr_fun hsum.symm y, _root_.LinearMap.add_apply]
      change n y + s y = n y
      rw [hsy, add_zero]
    · have hny : n y ∈ s.eigenspace μ :=
        mapsTo_genEigenspace_of_comm (commute_lfNilpotentPart_lfSemisimplePart f hf).symm μ 1 hy
      exact eigenspace_lfSemisimplePart_le_range_of_ne_zero f hf hμ hny
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (_root_.LinearMap.range f).add_mem ha hb

/-- **Spectral range decomposition over an algebraically closed field**:
$\mathrm{im}(f) = f_{\mathrm{nil}}(E_0(f_{\mathrm{ss}})) \sqcup \bigsqcup_{\mu \neq 0}
E_\mu(f_{\mathrm{ss}})$. -/
theorem range_eq_map_eigenspace_zero_sup_iSup (f : End K V) (hf : f.IsLocallyFinite) :
    _root_.LinearMap.range f =
      ((lfSemisimplePart f hf).eigenspace 0).map (lfNilpotentPart f hf) ⊔
        ⨆ (μ : K) (_ : μ ≠ 0), (lfSemisimplePart f hf).eigenspace μ := by
  let s := lfSemisimplePart f hf
  let n := lfNilpotentPart f hf
  have hsum := lfNilpotentPart_add_lfSemisimplePart f hf
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ ⨆ μ : K, s.eigenspace μ :=
      (iSup_eigenspace_lfSemisimplePart_eq_top f hf) ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem μ y hy =>
      by_cases hμ : μ = 0
      · subst hμ
        have hsy : s y = 0 := by simpa [mem_eigenspace_iff] using hy
        have hfy : f y = n y := by
          rw [← hsum, _root_.LinearMap.add_apply]
          change n y + s y = n y
          rw [hsy, add_zero]
        rw [hfy]
        exact Submodule.mem_sup_left ⟨y, hy, rfl⟩
      · have hfy : f y ∈ s.eigenspace μ :=
          mapsTo_genEigenspace_of_comm (commute_self_lfSemisimplePart f hf).symm μ 1 hy
        exact Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hfy))
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  · refine sup_le ?_ (iSup₂_le fun μ hμ ↦ eigenspace_lfSemisimplePart_le_range_of_ne_zero f hf hμ)
    rintro _ ⟨y, hy, rfl⟩
    have hsy : s y = 0 := by simpa [mem_eigenspace_iff] using hy
    refine ⟨y, ?_⟩
    rw [_root_.LinearMap.congr_fun hsum.symm y, _root_.LinearMap.add_apply]
    change n y + s y = n y
    rw [hsy, add_zero]

/-- For `1 - φ`,
`ker (1 - φ) = ker (lfNilpotentPart φ hφ) ⊓ (lfSemisimplePart φ hφ).eigenspace 1`. -/
theorem ker_one_sub_eq_ker_lfNilpotentPart_inf_eigenspace_one (φ : End K V)
    (hφ : φ.IsLocallyFinite) :
    _root_.LinearMap.ker (1 - φ) =
      _root_.LinearMap.ker (lfNilpotentPart φ hφ) ⊓ (lfSemisimplePart φ hφ).eigenspace 1 := by
  have hker :
      _root_.LinearMap.ker (1 - φ) = _root_.LinearMap.ker (φ - (1 : K) • (1 : End K V)) := by
    ext x
    simp only [_root_.LinearMap.mem_ker, _root_.LinearMap.sub_apply, one_smul,
      _root_.one_apply_eq_self, sub_eq_zero]
    exact eq_comm
  rw [hker]
  exact ker_sub_algebraMap_eq_ker_lfNilpotentPart_inf_eigenspace φ hφ 1

/-- `ker (1 - φ) ≤ (lfSemisimplePart φ hφ).eigenspace 1`. -/
theorem ker_one_sub_le_eigenspace_lfSemisimplePart_one (φ : End K V)
    (hφ : φ.IsLocallyFinite) :
    _root_.LinearMap.ker (1 - φ) ≤ (lfSemisimplePart φ hφ).eigenspace 1 :=
  (ker_one_sub_eq_ker_lfNilpotentPart_inf_eigenspace_one φ hφ) ▸ inf_le_right

/-- For `μ ≠ 1`, `(lfSemisimplePart φ hφ).eigenspace μ ≤ LinearMap.range (1 - φ)`. -/
theorem eigenspace_lfSemisimplePart_le_range_one_sub_of_ne_one (φ : End K V)
    (hφ : φ.IsLocallyFinite) {μ : K} (hμ : μ ≠ 1) :
    (lfSemisimplePart φ hφ).eigenspace μ ≤ _root_.LinearMap.range (1 - φ) := by
  have hsub := isLocallyFinite_one.sub hφ (Commute.one_left φ)
  have hss := lfSemisimplePart_one_sub φ hφ hsub
  have heig : (lfSemisimplePart φ hφ).eigenspace μ =
      (lfSemisimplePart (1 - φ) hsub).eigenspace (1 - μ) := by
    ext x
    rw [hss, mem_eigenspace_iff, mem_eigenspace_iff]
    simp only [_root_.LinearMap.sub_apply, _root_.one_apply_eq_self, sub_smul, one_smul]
    exact sub_right_inj.symm
  rw [heig]
  exact eigenspace_lfSemisimplePart_le_range_of_ne_zero (1 - φ) hsub (sub_ne_zero.mpr hμ.symm)

/-- **Spectral range decomposition for `1 - φ` over an algebraically closed field**:
$\mathrm{im}(1 - \varphi) = (-\varphi_{\mathrm{nil}})(E_1(\varphi_{\mathrm{ss}})) \sqcup
\bigsqcup_{\mu \neq 1} E_\mu(\varphi_{\mathrm{ss}})$. -/
theorem range_one_sub_eq_map_eigenspace_one_sup_iSup (φ : End K V)
    (hφ : φ.IsLocallyFinite) :
    _root_.LinearMap.range (1 - φ) =
      ((lfSemisimplePart φ hφ).eigenspace 1).map (-lfNilpotentPart φ hφ) ⊔
        ⨆ (μ : K) (_ : μ ≠ 1), (lfSemisimplePart φ hφ).eigenspace μ := by
  let s := lfSemisimplePart φ hφ
  let n := lfNilpotentPart φ hφ
  have hsum := lfNilpotentPart_add_lfSemisimplePart φ hφ
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ ⨆ μ : K, s.eigenspace μ :=
      (iSup_eigenspace_lfSemisimplePart_eq_top φ hφ) ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem μ y hy =>
      by_cases hμ : μ = 1
      · subst hμ
        have hsy : s y = y := by simpa [mem_eigenspace_iff] using hy
        have hfy : (1 - φ) y = (-n) y := by
          rw [_root_.LinearMap.sub_apply, _root_.one_apply_eq_self, ← hsum,
            _root_.LinearMap.add_apply]
          change y - (n y + s y) = -n y
          rw [hsy]
          abel
        rw [hfy]
        exact Submodule.mem_sup_left ⟨y, hy, rfl⟩
      · have hcomm : Commute s (1 - φ) :=
          (Commute.one_right s).sub_right (commute_self_lfSemisimplePart φ hφ).symm
        have hfy : (1 - φ) y ∈ s.eigenspace μ :=
          mapsTo_genEigenspace_of_comm hcomm μ 1 hy
        exact Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hfy))
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  · refine sup_le ?_
      (iSup₂_le fun μ hμ ↦ eigenspace_lfSemisimplePart_le_range_one_sub_of_ne_one φ hφ hμ)
    rintro _ ⟨y, hy, rfl⟩
    have hsy : s y = y := by simpa [mem_eigenspace_iff] using hy
    refine ⟨y, ?_⟩
    rw [_root_.LinearMap.sub_apply, _root_.one_apply_eq_self,
      _root_.LinearMap.congr_fun hsum.symm y, _root_.LinearMap.add_apply]
    change y - (n y + s y) = -n y
    rw [hsy]
    abel

end AlgClosedSpectral

end Module.End

/-! ### 3. Infinite-dimensional non-vacuity and sharpness witnesses -/

namespace Polynomial

/-- On $\mathbb{Q}[X]$, the Euler operator $E = X \frac{\mathrm{d}}{\mathrm{d}X}$ is globally
semisimple (its monomial eigenbasis $X^n$ spans $\mathbb{Q}[X]$). -/
theorem isSemisimple_euler :
    _root_.Module.End.IsSemisimple
      ((X : ℚ[X]) • (derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X])).toLinearMap := by
  let E : End ℚ ℚ[X] :=
    ((X : ℚ[X]) • (derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X])).toLinearMap
  have hX (n : ℕ) : X ^ n ∈ E.eigenspace (n : ℚ) := by
    rw [_root_.Module.End.mem_eigenspace_iff]
    change X * (X ^ n).derivative = (n : ℚ) • X ^ n
    rw [derivative_X_pow]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, mul_comm (X : ℚ[X]) _, mul_assoc, ← pow_succ, smul_eq_C_mul]
  have hspan : ⨆ μ : ℚ, E.eigenspace μ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro p
    rw [← sum_C_mul_X_pow_eq p]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    dsimp only
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (n : ℚ) (hX n))
  exact TauCeti.isSemisimple_of_iSup_eigenspace_eq_top hspan

/-- **Infinite-dimensional non-vacuity witness**: on $\mathbb{Q}[X] \times \mathbb{Q}[X]$,
$\frac{\mathrm{d}}{\mathrm{d}X} \times X \frac{\mathrm{d}}{\mathrm{d}X}$ admits the nontrivial
locally finite additive Jordan–Chevalley decomposition
$(\frac{\mathrm{d}}{\mathrm{d}X} \times 0) + (0 \times X \frac{\mathrm{d}}{\mathrm{d}X})$,
where the nilpotent part is locally nilpotent without being globally nilpotent and the semisimple
part is nonzero. -/
theorem isLocallyFiniteAdditiveJordanDecomposition_derivative'_prodMap_euler :
    Module.End.IsLocallyFiniteAdditiveJordanDecomposition
      ((derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X]).toLinearMap.prodMap
        ((X : ℚ[X]) • (derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X])).toLinearMap)
      ((derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X]).toLinearMap.prodMap 0)
      ((0 : End ℚ ℚ[X]).prodMap
        ((X : ℚ[X]) • (derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X])).toLinearMap) := by
  have h1 : Module.End.IsLocallyFiniteAdditiveJordanDecomposition
      (derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X]).toLinearMap
      (derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X]).toLinearMap 0 :=
    Module.End.IsLocallyFiniteAdditiveJordanDecomposition.of_isLocallyNilpotent
      (isLocallyNilpotent_derivative' (R := ℚ))
  have h2 : Module.End.IsLocallyFiniteAdditiveJordanDecomposition
      ((X : ℚ[X]) • (derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X])).toLinearMap
      0 ((X : ℚ[X]) • (derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X])).toLinearMap :=
    Module.End.IsLocallyFiniteAdditiveJordanDecomposition.of_isSemisimple isSemisimple_euler
  exact h1.prodMap h2

/-- On $\mathbb{Q}[X] \times \mathbb{Q}[X]$, the locally nilpotent component
$\frac{\mathrm{d}}{\mathrm{d}X} \times 0$ is not globally nilpotent. -/
theorem not_isNilpotent_derivative'_prodMap_zero :
    ¬ IsNilpotent
      ((derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X]).toLinearMap.prodMap (0 : End ℚ ℚ[X])) := by
  rintro ⟨n, hn⟩
  have hcomp : ∀ k,
      ((derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X]).toLinearMap.prodMap (0 : End ℚ ℚ[X])) ^ k =
      (((derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X]).toLinearMap) ^ k).prodMap
        ((0 : End ℚ ℚ[X]) ^ k) := by
    intro k
    induction k with
    | zero => exact _root_.LinearMap.prodMap_one.symm
    | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, _root_.LinearMap.prodMap_mul]
  have h1 :
      (((derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X]).toLinearMap) ^ n) (X ^ n : ℚ[X]) = 0 := by
    have hpow := _root_.LinearMap.congr_fun hn ((X ^ n : ℚ[X]), (0 : ℚ[X]))
    rw [hcomp] at hpow
    exact congrArg Prod.fst hpow
  have hfac_eq : ∀ k : ℕ,
      (((derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X]).toLinearMap) ^ k) (X ^ k : ℚ[X]) =
        ((k.factorial : ℕ) : ℚ[X]) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp]
      change (((derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X]).toLinearMap) ^ k)
        (X ^ (k + 1) : ℚ[X]).derivative = (((k + 1).factorial : ℕ) : ℚ[X])
      rw [derivative_X_pow, Nat.add_sub_cancel, ← smul_eq_C_mul, map_smul, ih, smul_eq_C_mul,
        map_natCast, ← Nat.cast_mul, Nat.factorial_succ]
  rw [hfac_eq n] at h1
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) h1

/-- On $\mathbb{Q}[X] \times \mathbb{Q}[X]$, the semisimple component
$0 \times X \frac{\mathrm{d}}{\mathrm{d}X}$ is nonzero. -/
theorem zero_prodMap_euler_ne_zero :
    ((0 : End ℚ ℚ[X]).prodMap
      ((X : ℚ[X]) • (derivative' : _root_.Derivation ℚ ℚ[X] ℚ[X])).toLinearMap) ≠ 0 := by
  intro hzero
  have hval := _root_.LinearMap.congr_fun hzero ((0 : ℚ[X]), (X : ℚ[X]))
  have hsnd := congrArg Prod.snd hval
  change (X : ℚ[X]) * (X : ℚ[X]).derivative = 0 at hsnd
  rw [derivative_X, mul_one] at hsnd
  exact X_ne_zero hsnd

/-- **Sharpness witness**: multiplication by $X$ on $\mathbb{Q}[X]$ admits no locally finite
additive Jordan–Chevalley decomposition, because any such decomposition would force local
finiteness. -/
theorem not_exists_isLocallyFiniteAdditiveJordanDecomposition_mul_X :
    ¬ ∃ n s : End ℚ ℚ[X],
      Module.End.IsLocallyFiniteAdditiveJordanDecomposition
        (_root_.LinearMap.mul ℚ ℚ[X] X) n s := by
  rintro ⟨n, s, h⟩
  exact not_isLocallyFinite_mul_X h.isLocallyFinite

end Polynomial

end PaperLib
