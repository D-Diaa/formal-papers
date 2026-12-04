/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.PadicGL.ZelevinskySegment

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Determinant Twists, Temperedness of Discrete Series, and Zelevinsky Segment Foundations

This module develops foundational results for smooth representations and Zelevinsky segments of
$\mathrm{GL}_r(F)$ over a non-Archimedean local field $F$, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Determinant character twists, imaginary shifts, and periodicity**:
   modulus formula `norm_nuComplexChar`, triviality on $\mathrm{SL}_r(F)$
   (`nuComplexChar_eq_one_of_det_eq_one`), imaginary periodicity `nuComplexChar_imagPeriod` with
   period $2\pi i / \log q$, invariance of irreducibility, supercuspidality, Whittaker spaces,
   genericity, and essential square-integrability under arbitrary complex $\nu^s$-twists, and
   invariance of unitarizability, $L^p$ matrix-coefficient decay, square-integrability, and
   temperedness under purely imaginary twists ($\mathrm{Re}(s) = 0$).
2. **Temperedness of square-integrable representations**:
   Haar-measure open-coset boundedness of locally constant $L^p$ matrix coefficients
   (`matrixCoeffModCenterLp_of_le`) and the unconditional theorem `isTempered_of_isSquareIntegrable`
   that every square-integrable smooth representation of $\mathrm{GL}_r(F)$ is tempered.
3. **Zelevinsky segment centering, periodicity, and length-$1$ classification**:
   segment twist-shift identity `segmentInducedList_nuTwist`, centering equivalence
   `isZelevinskySegmentRep_centered_iff`, imaginary periodicity
   `isZelevinskySegmentRep_add_imagPeriod_iff`, and complete existence, uniqueness, and
   square-integrability classification for length-$1$ segments ($k = 1$).
4. **General integer-partition splitting combinatorics**:
   lifting permutations along maps (`exists_perm_map_eq`), complement splitting for sublists
   (`exists_perm_split_of_sublist`), and the general rank-$n$ non-singleton partition splitting
   dichotomy (`partition_eq_singleton_or_exists_split`).
5. **$\mathrm{GL}_1(F)$ classification, sharpness, and higher-rank non-genericity**:
   complete $\mathrm{GL}_1(F)$ character classification (`gl1_smooth_char_base_case`,
   `isUnitarySmooth_charRep_iff`, `isSquareIntegrable_charRep_gl1_iff`,
   `isTempered_charRep_gl1_iff`), the exact real-part square-integrability criterion
   `isSquareIntegrable_nuTwist_charRep_gl1_iff` ($\mathrm{Re}(a) = 0$) with sharpness witness
   `exists_squareIntegrable_zelevinskySegmentRep_ne_zero`, and non-genericity of one-dimensional
   determinant characters on $\mathrm{GL}_r(F)$ for all $r \ge 2$ (`not_isGeneric_detChar_gl`,
   `not_isGeneric_trivial_gl`, `subsingleton_whittakerSpace_trivial_gl`,
   `finrank_whittakerSpace_trivial_gl`, and their $\mathrm{GL}_2$ specializations).

## Main declarations

In `PaperLib.PadicGL`:

* Determinant twists and imaginary periodicity: `norm_nuComplexChar`,
  `norm_nuComplexChar_of_re_eq_zero`, `nuComplexChar_eq_one_of_det_eq_one`,
  `nuComplexChar_imagPeriod`, `nuTwist_imagPeriod`, `isIrreducible_nuTwist_iff`,
  `isSupercuspidal_nuTwist_iff`, `whittakerSpaceNuTwistEquiv`, `isGeneric_nuTwist_iff`,
  `isUnitarySmooth_nuTwist_iff_of_re_eq_zero`, `matrixCoeffModCenterLp_nuTwist_iff_of_re_eq_zero`,
  `isSquareIntegrable_nuTwist_iff_of_re_eq_zero`, `isTempered_nuTwist_iff_of_re_eq_zero`,
  `isEssentiallySquareIntegrable_nuTwist_iff`.
* Discrete-series boundedness and temperedness: `matrixCoeffModCenterLp_of_le`,
  `isTempered_of_isSquareIntegrable`.
* Zelevinsky segment shift invariance and length-$1$ classification: `segmentInducedList_nuTwist`,
  `isZelevinskySegmentRep_nuTwist_iff`, `isZelevinskySegmentRep_centered_iff`,
  `isZelevinskySegmentRep_add_imagPeriod_iff`, `isZelevinskySegmentRep_length_one_iff`,
  `exists_zelevinskySegmentRep_length_one`, `zelevinskySegmentRep_unique_length_one`,
  `isSquareIntegrable_of_isZelevinskySegmentRep_length_one_iff`.
* General partition combinatorics: `exists_perm_map_eq`, `exists_perm_split_of_sublist`,
  `partition_eq_singleton_or_exists_split`.
* $\mathrm{GL}_1$ classification and higher-rank non-genericity: `gl1_smooth_char_base_case`,
  `isUnitarySmooth_charRep_iff`, `isSquareIntegrable_charRep_gl1_iff`,
  `isTempered_charRep_gl1_iff`, `isSquareIntegrable_nuTwist_charRep_gl1_iff`,
  `exists_squareIntegrable_zelevinskySegmentRep_ne_zero`, `not_isGeneric_detChar_gl`,
  `not_isGeneric_trivial_gl`, `subsingleton_whittakerSpace_trivial_gl`,
  `finrank_whittakerSpace_trivial_gl`, `not_isGeneric_trivial_gl2`,
  `subsingleton_whittakerSpace_trivial_gl2`, `finrank_whittakerSpace_trivial_gl2`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive $\mathfrak{p}$-adic
  groups. I*, Ann. Sci. ÉNS **10** (1977), 441–472.
* A. V. Zelevinsky, *Induced representations of reductive $\mathfrak{p}$-adic groups. II. On
  irreducible representations of $\mathrm{GL}(n)$*, Ann. Sci. ÉNS **13** (1980), 165–210.
* J. A. Shalika, *The multiplicity one theorem for $\mathrm{GL}_n$*, Ann. of Math. **100** (1974),
  171–193.
-/

public section

open Matrix Finset MeasureTheory Filter ValuativeRel
open scoped NNReal ENNReal Topology

namespace PaperLib.PadicGL

open PaperLib.ZelevinskyLanglands (twoBlockParabolic twoBlockLeviProj nuChar nuChar_apply)

universe u v w

/-! ### Section 1: Determinant Character Twists, Imaginary Shifts, and Periodicity -/

section DeterminantTwists

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The complex modulus of $\nu^s(g) = |\det g|_F^s$ equals $|\det g|_F^{\mathrm{Re}(s)}$. -/
theorem norm_nuComplexChar {r : ℕ} (s : ℂ) (g : GL (Fin r) F) :
    ‖(PadicGL.nuComplexChar F r s g : ℂ)‖ = (nuChar F r g : ℝ) ^ s.re := by
  rw [PadicGL.coe_nuComplexChar, Complex.norm_exp,
    show (s * (Real.log (nuChar F r g : ℝ) : ℂ)).re = s.re * Real.log (nuChar F r g : ℝ) by
      simp [Complex.mul_re]]
  rw [Real.rpow_def_of_pos (PadicGL.nuChar_pos r g), mul_comm]

/-- For purely imaginary exponents ($\mathrm{Re}(s) = 0$), $\nu^s$ takes values on the unit
circle. -/
theorem norm_nuComplexChar_of_re_eq_zero {r : ℕ} {s : ℂ} (hs : s.re = 0) (g : GL (Fin r) F) :
    ‖(PadicGL.nuComplexChar F r s g : ℂ)‖ = 1 := by
  rw [norm_nuComplexChar, hs, Real.rpow_zero]

/-- Any matrix of determinant $1$ lies in the kernel of $\nu^s$. -/
theorem nuComplexChar_eq_one_of_det_eq_one {r : ℕ} (s : ℂ) {g : GL (Fin r) F}
    (hdet : (g.det : F) = 1) : PadicGL.nuComplexChar F r s g = 1 := by
  have hnu : (nuChar F r g : ℝ) = 1 := by
    rw [nuChar_apply, hdet, map_one, NNRat.cast_one, NNReal.coe_one]
  rw [Units.ext_iff, PadicGL.coe_nuComplexChar, Units.val_one, hnu]
  simp

/-- Imaginary periodicity of $\nu^s$: shifting by an integer multiple of $2\pi i / \log q$ yields
the trivial character, where $q = |\mathfrak{k}_F|$ is the residue-field cardinality. -/
theorem nuComplexChar_imagPeriod (r : ℕ) (m : ℤ) :
    PadicGL.nuComplexChar F r
      (Complex.I * (((m : ℝ) * (2 * Real.pi / Real.log (Nat.card 𝓀[F] : ℝ)) : ℝ) : ℂ)) = 1 := by
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  rw [PadicGL.coe_nuComplexChar, MonoidHom.one_apply, Units.val_one]
  have hq : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  have hlog_ne : Real.log (Nat.card 𝓀[F] : ℝ) ≠ 0 := (Real.log_pos hq).ne'
  let k : ℤ := -(TauCeti.normalizedValuation F g.det).toAdd
  have hval : (nuChar F r g : ℝ) = (Nat.card 𝓀[F] : ℝ) ^ k := by
    rw [nuChar_apply, TauCeti.normalizedAbsoluteValue_coe]; push_cast; rfl
  have hlog : Real.log (nuChar F r g : ℝ) = (k : ℝ) * Real.log (Nat.card 𝓀[F] : ℝ) := by
    rw [hval, Real.log_zpow]
  have hexp :
      Complex.I * (((m : ℝ) * (2 * Real.pi / Real.log (Nat.card 𝓀[F] : ℝ)) : ℝ) : ℂ) *
        (Real.log (nuChar F r g : ℝ) : ℂ) =
      (((m * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    rw [hlog]
    have hlogC : (Real.log (Nat.card 𝓀[F] : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_ne
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat]
    field_simp [hlogC]
    push_cast
    ring
  rw [hexp]
  exact Complex.exp_int_mul_two_pi_mul_I (m * k)

/-- Imaginary periodicity of $\nu^s$-twisting on any representation $\pi$ of $\mathrm{GL}_r(F)$. -/
theorem nuTwist_imagPeriod {r : ℕ} {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin r) F) V) (m : ℤ) :
    PadicGL.nuTwist
      (Complex.I * (((m : ℝ) * (2 * Real.pi / Real.log (Nat.card 𝓀[F] : ℝ)) : ℝ) : ℂ)) π =
      π := by
  rw [PadicGL.nuTwist_def, nuComplexChar_imagPeriod, Representation.charTwist_one]

section TwistInvariance

variable {r : ℕ} {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Twisting by $\nu^s$ preserves irreducibility for every $s \in \mathbb{C}$. -/
theorem isIrreducible_nuTwist_iff (s : ℂ) (π : Representation ℂ (GL (Fin r) F) V) :
    (PadicGL.nuTwist s π).IsIrreducible ↔ π.IsIrreducible := by
  let iso : Subrepresentation (PadicGL.nuTwist s π) ≃o Subrepresentation π :=
    { toFun S :=
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule g v hv := by
            have h := S.apply_mem_toSubmodule g hv
            rw [PadicGL.nuTwist_apply, LinearMap.smul_apply] at h
            have hc : ((PadicGL.nuComplexChar F r s g : ℂ)⁻¹) •
                ((PadicGL.nuComplexChar F r s g : ℂ) • π g v) ∈ S.toSubmodule :=
              S.toSubmodule.smul_mem _ h
            rwa [inv_smul_smul₀ (Units.ne_zero _)] at hc }
      invFun S :=
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule g v hv := by
            rw [PadicGL.nuTwist_apply, LinearMap.smul_apply]
            exact S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule g hv) }
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  exact OrderIso.isSimpleOrder_iff iso

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem det_unipotentRad_twoBlock {a b : ℕ}
    (u : Representation.unipotentRad (twoBlockParabolic F a b) (twoBlockLeviProj F a b)) :
    (u.1.det : F) = 1 := by
  obtain ⟨hpar, hlev⟩ := Representation.mem_unipotentRad_iff.mp u.2
  have hblk :=
    (PaperLib.ZelevinskyLanglands.mem_twoBlockParabolic_iff (R := F) (a := a) (b := b)
      (g := u.1)).mp hpar
  have h1 : (twoBlockLeviProj F a b ⟨u.1, hpar⟩).1 = 1 := congrArg Prod.fst hlev
  have h2 : (twoBlockLeviProj F a b ⟨u.1, hpar⟩).2 = 1 := congrArg Prod.snd hlev
  have hsub1 : Matrix.submatrix u.1.val (Fin.castAdd b) (Fin.castAdd b) = 1 :=
    congrArg Units.val h1
  have hsub2 : Matrix.submatrix u.1.val (Fin.natAdd a) (Fin.natAdd a) = 1 :=
    congrArg Units.val h2
  have hre : u.1.val.det =
      (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm u.1.val).det :=
    (Matrix.det_reindex_self finSumFinEquiv.symm u.1.val).symm
  change u.1.val.det = 1
  rw [hre]
  have hfrom : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm u.1.val =
      Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) F)
        (Matrix.submatrix u.1.val (Fin.castAdd b) (Fin.natAdd a))
        (0 : Matrix (Fin b) (Fin a) F)
        (1 : Matrix (Fin b) (Fin b) F) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left] using
          congrFun (congrFun hsub1 i) j
      | inr j =>
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right]
    | inr i =>
      cases j with
      | inl j =>
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right] using
            hblk.1 (Fin.natAdd a i) (Fin.castAdd b j) (Nat.le_add_right a i) j.isLt
      | inr j =>
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_right] using
          congrFun (congrFun hsub2 i) j
  rw [hfrom, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem det_glCastEquiv {m n : ℕ} (h : m = n) (g : GL (Fin m) F) :
    ((PadicGL.glCastEquiv h g).det : F) = (g.det : F) := by
  subst h
  rw [PadicGL.glCastEquiv_rfl]

/-- Twisting by $\nu^s$ preserves supercuspidality for every $s \in \mathbb{C}$. -/
theorem isSupercuspidal_nuTwist_iff (s : ℂ) (π : Representation ℂ (GL (Fin r) F) V) :
    PadicGL.IsSupercuspidal (PadicGL.nuTwist s π) ↔ PadicGL.IsSupercuspidal π := by
  have hres : ∀ (a b : ℕ) (h : a + b = r),
      ((PadicGL.nuTwist s π).comp (PadicGL.glCastEquiv h).toMonoidHom).comp
        (Representation.unipotentRad (twoBlockParabolic F a b)
          (twoBlockLeviProj F a b)).subtype =
      (π.comp (PadicGL.glCastEquiv h).toMonoidHom).comp
        (Representation.unipotentRad (twoBlockParabolic F a b)
          (twoBlockLeviProj F a b)).subtype := by
    intro a b h
    ext u v
    have hdet : ((PadicGL.glCastEquiv h u.1).det : F) = 1 := by
      rw [det_glCastEquiv h u.1]
      exact det_unipotentRad_twoBlock u
    simp [PadicGL.nuTwist_apply, nuComplexChar_eq_one_of_det_eq_one s hdet]
  rw [PadicGL.isSupercuspidal_iff_jacquet_eq_zero, PadicGL.isSupercuspidal_iff_jacquet_eq_zero]
  constructor
  · rintro ⟨hsm, hjac⟩
    refine ⟨by simpa using PadicGL.IsSmooth.nuTwist hsm (-s), fun a b ha hb h ↦ ?_⟩
    rw [← hres a b h]
    exact hjac a b ha hb h
  · rintro ⟨hsm, hjac⟩
    refine ⟨PadicGL.IsSmooth.nuTwist hsm s, fun a b ha hb h ↦ ?_⟩
    rw [hres a b h]
    exact hjac a b ha hb h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem det_maxUnipotent {n : ℕ}
    (u : AutomorphicForm.maxUnipotentSubgroup F n) : (u.1.det : F) = 1 := by
  have hu : u.1 ∈ AutomorphicForm.blockUnipotentSubgroup { numBlocks := n, blockOf := id } F :=
    (AutomorphicForm.maxUnipotentSubgroup_def F n) ▸ u.2
  rw [AutomorphicForm.mem_blockUnipotentSubgroup_iff] at hu
  have htri : Matrix.BlockTriangular u.1.val id := fun i j hij ↦ hu.2.1 i j hij
  change u.1.val.det = 1
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦ by simpa using hu.1 i i rfl

/-- Twisting by $\nu^s$ preserves Whittaker spaces canonically (since $\det u = 1$ on $N_r(F)$). -/
def whittakerSpaceNuTwistEquiv (ψ : AddChar F ℂ) (s : ℂ)
    (π : Representation ℂ (GL (Fin r) F) V) :
    PadicGL.WhittakerSpace ψ (PadicGL.nuTwist s π) ≃ₗ[ℂ] PadicGL.WhittakerSpace ψ π where
  toFun f :=
    { toLinearMap := f.toLinearMap
      isIntertwining' u := by
        have hdet := det_maxUnipotent u
        have h := f.isIntertwining' u
        ext v
        have hv := LinearMap.congr_fun h v
        simpa [PadicGL.nuTwist_apply, nuComplexChar_eq_one_of_det_eq_one s hdet] using hv }
  invFun f :=
    { toLinearMap := f.toLinearMap
      isIntertwining' u := by
        have hdet := det_maxUnipotent u
        have h := f.isIntertwining' u
        ext v
        have hv := LinearMap.congr_fun h v
        simpa [PadicGL.nuTwist_apply, nuComplexChar_eq_one_of_det_eq_one s hdet] using hv }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Twisting by $\nu^s$ preserves $\psi$-genericity for every $s \in \mathbb{C}$. -/
theorem isGeneric_nuTwist_iff (ψ : AddChar F ℂ) (s : ℂ)
    (π : Representation ℂ (GL (Fin r) F) V) :
    PadicGL.IsGeneric ψ (PadicGL.nuTwist s π) ↔ PadicGL.IsGeneric ψ π :=
  (whittakerSpaceNuTwistEquiv ψ s π).toEquiv.nontrivial_congr

/-- Twisting by $\nu^s$ with $\mathrm{Re}(s) = 0$ preserves unitarizability. -/
theorem isUnitarySmooth_nuTwist_iff_of_re_eq_zero {s : ℂ} (hs : s.re = 0)
    (π : Representation ℂ (GL (Fin r) F) V) :
    PadicGL.IsUnitarySmooth (PadicGL.nuTwist s π) ↔ PadicGL.IsUnitarySmooth π := by
  have hunit : ∀ g : GL (Fin r) F,
      starRingEnd ℂ (PadicGL.nuComplexChar F r s g : ℂ) *
        (PadicGL.nuComplexChar F r s g : ℂ) = 1 := fun g ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq,
      norm_nuComplexChar_of_re_eq_zero hs g, one_pow]
  have hlr : ∀ (core : InnerProductSpace.Core ℂ V) (c : ℂ) (x y : V),
      core.inner (c • x) (c • y) = (starRingEnd ℂ c * c) * core.inner x y := by
    intro core c x y
    rw [core.smul_left, ← core.conj_inner_symm x (c • y), core.smul_left, map_mul,
      starRingEnd_self_apply, core.conj_inner_symm]
    ring
  constructor
  · rintro ⟨core, hinv⟩
    refine ⟨core, fun g v w ↦ ?_⟩
    have h := hinv g v w
    rw [PadicGL.nuTwist_apply, LinearMap.smul_apply, LinearMap.smul_apply, hlr core, hunit g,
      one_mul] at h
    exact h
  · rintro ⟨core, hinv⟩
    refine ⟨core, fun g v w ↦ ?_⟩
    rw [PadicGL.nuTwist_apply, LinearMap.smul_apply, LinearMap.smul_apply, hlr core, hunit g,
      one_mul]
    exact hinv g v w

private theorem dual_smoothSubmodule_nuTwist (s : ℂ) (π : Representation ℂ (GL (Fin r) F) V) :
    (PadicGL.nuTwist s π).dual.smoothSubmodule = π.dual.smoothSubmodule := by
  let Ks : OpenSubgroup (GL (Fin r) F) :=
    ⟨(PadicGL.nuComplexChar F r s).ker, PadicGL.isOpen_ker_nuComplexChar F r s⟩
  ext φ
  simp only [Representation.mem_smoothSubmodule_iff]
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨U ⊓ Ks, fun g hg ↦ ?_⟩
    ext v
    have h1 := LinearMap.congr_fun (hU g hg.1) v
    have hker : PadicGL.nuComplexChar F r s g⁻¹ = 1 := by
      rw [map_inv, hg.2, inv_one]
    simpa [Representation.dual_apply, PadicGL.nuTwist_apply, hker] using h1
  · rintro ⟨U, hU⟩
    refine ⟨U ⊓ Ks, fun g hg ↦ ?_⟩
    ext v
    have h1 := LinearMap.congr_fun (hU g hg.1) v
    have hker : PadicGL.nuComplexChar F r s g⁻¹ = 1 := by
      rw [map_inv, hg.2, inv_one]
    simpa [Representation.dual_apply, PadicGL.nuTwist_apply, hker] using h1

/-- Twisting by $\nu^s$ with $\mathrm{Re}(s) = 0$ preserves $L^p$ matrix-coefficient decay
modulo center. -/
theorem matrixCoeffModCenterLp_nuTwist_iff_of_re_eq_zero {s : ℂ} (hs : s.re = 0)
    (π : Representation ℂ (GL (Fin r) F) V) (p : ℝ≥0∞) :
    PadicGL.MatrixCoeffModCenterLp (PadicGL.nuTwist s π) p ↔
      PadicGL.MatrixCoeffModCenterLp π p := by
  have hsub := dual_smoothSubmodule_nuTwist s π
  have hnorm : ∀ (v : V) (φ : Module.Dual ℂ V) (g : GL (Fin r) F),
      ‖φ ((PadicGL.nuTwist s π) g v)‖ = ‖φ (π g v)‖ := fun v φ g ↦ by
    rw [PadicGL.nuTwist_apply, LinearMap.smul_apply, map_smul, norm_smul,
      norm_nuComplexChar_of_re_eq_zero hs g, one_mul]
  constructor
  · rintro ⟨μ, hμ, hmem⟩
    refine ⟨μ, hμ, fun v φ ↦ ?_⟩
    obtain ⟨f, hf, hlp⟩ := hmem v ⟨φ.1, hsub.symm ▸ φ.2⟩
    exact ⟨f, fun g ↦ (hf g).trans (hnorm v φ.1 g), hlp⟩
  · rintro ⟨μ, hμ, hmem⟩
    refine ⟨μ, hμ, fun v φ ↦ ?_⟩
    obtain ⟨f, hf, hlp⟩ := hmem v ⟨φ.1, hsub ▸ φ.2⟩
    exact ⟨f, fun g ↦ (hf g).trans (hnorm v φ.1 g).symm, hlp⟩

/-- Twisting by $\nu^s$ with $\mathrm{Re}(s) = 0$ preserves square-integrability. -/
theorem isSquareIntegrable_nuTwist_iff_of_re_eq_zero {s : ℂ} (hs : s.re = 0)
    (π : Representation ℂ (GL (Fin r) F) V) :
    PadicGL.IsSquareIntegrable (PadicGL.nuTwist s π) ↔ PadicGL.IsSquareIntegrable π := by
  simp only [PadicGL.isSquareIntegrable_iff, isIrreducible_nuTwist_iff,
    isUnitarySmooth_nuTwist_iff_of_re_eq_zero hs,
    matrixCoeffModCenterLp_nuTwist_iff_of_re_eq_zero hs]
  exact and_congr_left'
    ⟨fun h ↦ by simpa using PadicGL.IsSmooth.nuTwist h (-s),
     fun h ↦ PadicGL.IsSmooth.nuTwist h s⟩

/-- Twisting by $\nu^s$ with $\mathrm{Re}(s) = 0$ preserves temperedness. -/
theorem isTempered_nuTwist_iff_of_re_eq_zero {s : ℂ} (hs : s.re = 0)
    (π : Representation ℂ (GL (Fin r) F) V) :
    PadicGL.IsTempered (PadicGL.nuTwist s π) ↔ PadicGL.IsTempered π := by
  simp only [PadicGL.isTempered_iff, isIrreducible_nuTwist_iff,
    isUnitarySmooth_nuTwist_iff_of_re_eq_zero hs,
    matrixCoeffModCenterLp_nuTwist_iff_of_re_eq_zero hs]
  exact and_congr_left'
    ⟨fun h ↦ by simpa using PadicGL.IsSmooth.nuTwist h (-s),
     fun h ↦ PadicGL.IsSmooth.nuTwist h s⟩

/-- Essential square-integrability is invariant under arbitrary complex $\nu^s$-twists. -/
theorem isEssentiallySquareIntegrable_nuTwist_iff (s : ℂ)
    (π : Representation ℂ (GL (Fin r) F) V) :
    PadicGL.IsEssentiallySquareIntegrable (PadicGL.nuTwist s π) ↔
      PadicGL.IsEssentiallySquareIntegrable π := by
  simp only [PadicGL.isEssentiallySquareIntegrable_iff, isIrreducible_nuTwist_iff]
  have hsm : (PadicGL.nuTwist s π).IsSmooth ↔ π.IsSmooth :=
    ⟨fun h ↦ by simpa using PadicGL.IsSmooth.nuTwist h (-s),
     fun h ↦ PadicGL.IsSmooth.nuTwist h s⟩
  have hlp : (∃ t : ℝ, PadicGL.MatrixCoeffModCenterLp (PadicGL.nuTwist (t : ℂ)
      (PadicGL.nuTwist s π)) 2) ↔
      ∃ t : ℝ, PadicGL.MatrixCoeffModCenterLp (PadicGL.nuTwist (t : ℂ) π) 2 := by
    have hsplit : ∀ t : ℝ,
        PadicGL.nuTwist (t : ℂ) (PadicGL.nuTwist s π) =
          PadicGL.nuTwist (Complex.I * (s.im : ℂ)) (PadicGL.nuTwist ((t + s.re : ℝ) : ℂ) π) := by
      intro t
      rw [PadicGL.nuTwist_nuTwist, PadicGL.nuTwist_nuTwist]
      congr 1
      apply Complex.ext <;> simp
    have him : (Complex.I * (s.im : ℂ)).re = 0 := by simp
    constructor
    · rintro ⟨t, ht⟩
      rw [hsplit t, matrixCoeffModCenterLp_nuTwist_iff_of_re_eq_zero him] at ht
      exact ⟨t + s.re, ht⟩
    · rintro ⟨t, ht⟩
      refine ⟨t - s.re, ?_⟩
      rw [hsplit (t - s.re), matrixCoeffModCenterLp_nuTwist_iff_of_re_eq_zero him]
      simpa using ht
  rw [hsm, hlp]

end TwistInvariance
end DeterminantTwists

/-! ### Section 2: Boundedness of Smooth $L^p$ Matrix Coefficients and Temperedness -/

section DiscreteSeriesTempered

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]

/-- Every locally constant $L^p$ smooth matrix coefficient on
$\mathrm{GL}_r(F) / Z(\mathrm{GL}_r(F))$ ($0 < p < \infty$) is uniformly bounded, hence lies in
$L^q$ for every $q \ge p$. -/
theorem matrixCoeffModCenterLp_of_le {r : ℕ} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin r) F) V} (hsm : π.IsSmooth) {p q : ℝ≥0∞}
    (hp0 : 0 < p) (hp_top : p ≠ ⊤) (hpq : p ≤ q)
    (hLp : PadicGL.MatrixCoeffModCenterLp π p) :
    PadicGL.MatrixCoeffModCenterLp π q := by
  let _ : MeasurableSpace (GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F)) := borel _
  have _ : BorelSpace (GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F)) := ⟨rfl⟩
  obtain ⟨μ, hμ, hmem⟩ := hLp
  have _ : Measure.IsHaarMeasure μ := hμ
  refine ⟨μ, hμ, fun v φ ↦ ?_⟩
  obtain ⟨f, hf, hflp⟩ := hmem v φ
  refine ⟨f, hf, ?_⟩
  obtain ⟨K, hKv⟩ := Representation.isSmooth_iff.mp hsm v
  let U : Set (GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F)) :=
    QuotientGroup.mk '' (K : Set (GL (Fin r) F))
  have hU_open : IsOpen U := QuotientGroup.isOpenMap_coe _ K.isOpen
  have hU_nonempty : U.Nonempty := ⟨1, 1, K.one_mem, rfl⟩
  have hU_pos : 0 < μ U := hU_open.measure_pos μ hU_nonempty
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hM_lt : (∫⁻ x, (‖f x‖ₑ) ^ p.toReal ∂μ) < ⊤ := by
    have hlt := hflp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hp_top hflp.aestronglyMeasurable] at hlt
    by_contra hge
    have heq : (∫⁻ x, (‖f x‖ₑ) ^ p.toReal ∂μ) = ⊤ := le_antisymm le_top (not_lt.mp hge)
    rw [heq, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hlt
    exact lt_irrefl ⊤ hlt
  have hconst_on : ∀ (g : GL (Fin r) F) (x : GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F)),
      x ∈ (fun y ↦ QuotientGroup.mk g * y) '' U → f x = f (QuotientGroup.mk g) := by
    rintro g _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    change f (QuotientGroup.mk (g * k)) = f (QuotientGroup.mk g)
    rw [hf (g * k), hf g, Representation.smoothMatrixCoeff_apply,
      Representation.smoothMatrixCoeff_apply, map_mul, mul_apply_eq_comp, hKv k hk]
  have hpointwise : ∀ x : GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F),
      (‖f x‖ₑ) ^ p.toReal * μ U ≤ ∫⁻ y, (‖f y‖ₑ) ^ p.toReal ∂μ := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      let S : Set (GL (Fin r) F ⧸ Subgroup.center (GL (Fin r) F)) :=
        (fun y ↦ QuotientGroup.mk g * y) '' U
      have hS_pre : S = (fun y ↦ (QuotientGroup.mk g)⁻¹ * y) ⁻¹' U := Set.image_mul_left
      have hS_open : IsOpen S := by
        rw [hS_pre]; exact hU_open.preimage (continuous_const.mul continuous_id)
      have hS_meas : MeasurableSet S := hS_open.measurableSet
      have hS_meas_eq : μ S = μ U := by
        rw [hS_pre]; exact MeasureTheory.measure_preimage_mul μ _ U
      calc (‖f (QuotientGroup.mk g)‖ₑ) ^ p.toReal * μ U
          = (‖f (QuotientGroup.mk g)‖ₑ) ^ p.toReal * μ S := by rw [hS_meas_eq]
        _ = ∫⁻ _ in S, (‖f (QuotientGroup.mk g)‖ₑ) ^ p.toReal ∂μ := (setLIntegral_const _ _).symm
        _ = ∫⁻ y in S, (‖f y‖ₑ) ^ p.toReal ∂μ :=
            setLIntegral_congr_fun hS_meas fun y hy ↦ by rw [hconst_on g y hy]
        _ ≤ ∫⁻ y, (‖f y‖ₑ) ^ p.toReal ∂μ := setLIntegral_le_lintegral S _
  let B : ℝ≥0∞ := ((∫⁻ y, (‖f y‖ₑ) ^ p.toReal ∂μ) / μ U) ^ (p.toReal)⁻¹
  have hB_lt : B < ⊤ := by
    refine ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp_pos.le) ?_
    exact (ENNReal.div_lt_top hM_lt.ne hU_pos.ne').ne
  have hbound : ∀ x, ‖f x‖ₑ ≤ B := by
    intro x
    have hpow : (‖f x‖ₑ) ^ p.toReal ≤ (∫⁻ y, (‖f y‖ₑ) ^ p.toReal ∂μ) / μ U := by
      by_cases htop : μ U = ⊤
      · rw [htop, ENNReal.div_top]
        have hzero : (‖f x‖ₑ) ^ p.toReal = 0 := by
          by_contra hne
          have hinf := hpointwise x
          rw [htop, ENNReal.mul_top hne] at hinf
          exact not_lt_of_ge hinf hM_lt
        exact hzero.le
      · exact (ENNReal.le_div_iff_mul_le (Or.inl hU_pos.ne') (Or.inl htop)).mpr (hpointwise x)
    calc ‖f x‖ₑ = ((‖f x‖ₑ) ^ p.toReal) ^ (p.toReal)⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one]
      _ ≤ B := ENNReal.rpow_le_rpow hpow (inv_nonneg.mpr hp_pos.le)
  by_cases hq_top : q = ⊤
  · subst hq_top
    rw [MemLp, eLpNorm_exponent_top hflp.aestronglyMeasurable]
    exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall hbound))
      hB_lt
  · have hq0 : q ≠ 0 := (lt_of_lt_of_le hp0 hpq).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
    have hdiff_nonneg : 0 ≤ q.toReal - p.toReal := sub_nonneg.mpr hpq_real
    have hpt_le : ∀ x, (‖f x‖ₑ) ^ q.toReal ≤ B ^ (q.toReal - p.toReal) * (‖f x‖ₑ) ^ p.toReal := by
      intro x
      have hsplit : (‖f x‖ₑ) ^ q.toReal =
          (‖f x‖ₑ) ^ p.toReal * (‖f x‖ₑ) ^ (q.toReal - p.toReal) := by
        rw [← ENNReal.rpow_add_of_nonneg p.toReal (q.toReal - p.toReal) hp_pos.le hdiff_nonneg,
          add_sub_cancel]
      rw [hsplit, mul_comm]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (hbound x) hdiff_nonneg) _
    have hInt_le : (∫⁻ x, (‖f x‖ₑ) ^ q.toReal ∂μ) ≤
        B ^ (q.toReal - p.toReal) * ∫⁻ x, (‖f x‖ₑ) ^ p.toReal ∂μ := by
      calc (∫⁻ x, (‖f x‖ₑ) ^ q.toReal ∂μ)
          ≤ ∫⁻ x, B ^ (q.toReal - p.toReal) * (‖f x‖ₑ) ^ p.toReal ∂μ := lintegral_mono hpt_le
        _ = B ^ (q.toReal - p.toReal) * ∫⁻ x, (‖f x‖ₑ) ^ p.toReal ∂μ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hdiff_nonneg hB_lt.ne).ne
    have hInt_lt : (∫⁻ x, (‖f x‖ₑ) ^ q.toReal ∂μ) < ⊤ :=
      lt_of_le_of_lt hInt_le (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hdiff_nonneg
        hB_lt.ne) hM_lt)
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hflp.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq_pos.le) hInt_lt.ne

/-- **Unconditional temperedness of discrete series**: every square-integrable smooth
representation of $\mathrm{GL}_r(F)$ is tempered. -/
theorem isTempered_of_isSquareIntegrable {r : ℕ} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin r) F) V} (hπ : PadicGL.IsSquareIntegrable π) :
    PadicGL.IsTempered π :=
  ⟨hπ.1, hπ.2.1, hπ.2.2.1, fun ε _ ↦
    matrixCoeffModCenterLp_of_le hπ.1 (by norm_num) (by norm_num) le_self_add hπ.2.2.2⟩

end DiscreteSeriesTempered

/-! ### Section 3: Zelevinsky Segment Shift Invariance, Centering, and Length-$1$ Classification -/

section ZelevinskySegmentBasics

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Twisting the supercuspidal base $\rho$ by $\nu^b$ shifts the Zelevinsky segment exponent by
$+b$. -/
theorem segmentInducedList_nuTwist {d : ℕ} (ρ : PadicGL.GLRep F d) (a b : ℂ) (k : ℕ) :
    PadicGL.segmentInducedList (ρ.nuTwist b) a k = PadicGL.segmentInducedList ρ (a + b) k := by
  simp only [PadicGL.segmentInducedList_def, List.map_inj_left]
  intro j _
  refine congrArg (fun σ : PadicGL.GLRep F d ↦ (⟨d, σ⟩ : Sigma (PadicGL.GLRep F))) ?_
  cases ρ with
  | mk C _ _ rep =>
    have hrep : PadicGL.nuTwist (a + (j : ℂ)) (PadicGL.nuTwist b rep) =
        PadicGL.nuTwist (a + b + (j : ℂ)) rep := by
      rw [PadicGL.nuTwist_nuTwist]
      congr 1
      ring
    exact congrArg (PadicGL.GLRep.mk C _ _) hrep

/-- Segment representation invariance under shifting the exponent between $\rho$ and $a$. -/
theorem isZelevinskySegmentRep_nuTwist_iff {d k : ℕ} (ρ : PadicGL.GLRep F d) (a b : ℂ)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (δ : Representation ℂ (GL (Fin (d * k)) F) V) :
    PadicGL.IsZelevinskySegmentRep (ρ.nuTwist b) a δ ↔
      PadicGL.IsZelevinskySegmentRep ρ (a + b) δ := by
  have hcongr : ∀ {L₁ L₂ : List (Sigma (PadicGL.GLRep F))} (hL : L₁ = L₂)
      (h₁ : PadicGL.totalDeg L₁ = d * k) (h₂ : PadicGL.totalDeg L₂ = d * k),
      Nonempty (((PadicGL.iterParabolicInd L₁).cast h₁).rep.Equiv
        ((PadicGL.iterParabolicInd L₂).cast h₂).rep) := by
    rintro L₁ L₂ rfl h₁ h₂
    exact ⟨Representation.Equiv.refl _⟩
  obtain ⟨e⟩ := hcongr (segmentInducedList_nuTwist ρ a b k)
    (PadicGL.totalDeg_segmentInducedList (ρ.nuTwist b) a k)
    (PadicGL.totalDeg_segmentInducedList ρ (a + b) k)
  simp only [PadicGL.isZelevinskySegmentRep_iff]
  constructor
  · rintro ⟨hsm, hirr, f, hsurj⟩
    exact ⟨hsm, hirr, f.comp e.symm.toIntertwiningMap, hsurj.comp e.symm.surjective⟩
  · rintro ⟨hsm, hirr, f, hsurj⟩
    exact ⟨hsm, hirr, f.comp e.toIntertwiningMap, hsurj.comp e.surjective⟩

/-- **Segment centering equivalence**: any Zelevinsky segment representation
$\mathrm{St}(\rho, a, k)$ is canonically identified with the centered segment representation
$\mathrm{St}(\nu^{a + (k - 1)/2}\rho, -(k - 1)/2, k)$. In particular, square-integrability depends
only on the shifted representation $\nu^{a + (k - 1)/2}\rho$ rather than $\rho$ and $a$ separately.
-/
theorem isZelevinskySegmentRep_centered_iff {d k : ℕ} (ρ : PadicGL.GLRep F d) (a : ℂ)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (δ : Representation ℂ (GL (Fin (d * k)) F) V) :
    PadicGL.IsZelevinskySegmentRep ρ a δ ↔
      PadicGL.IsZelevinskySegmentRep (ρ.nuTwist (a + ((k : ℂ) - 1) / 2))
        (-(((k : ℂ) - 1) / 2)) δ := by
  rw [isZelevinskySegmentRep_nuTwist_iff]
  have hadd : -(((k : ℂ) - 1) / 2) + (a + ((k : ℂ) - 1) / 2) = a := by ring
  rw [hadd]

/-- Imaginary periodicity of Zelevinsky segment representations with period $2\pi i / \log q$. -/
theorem isZelevinskySegmentRep_add_imagPeriod_iff {d k : ℕ} (ρ : PadicGL.GLRep F d) (a : ℂ)
    (m : ℤ) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (δ : Representation ℂ (GL (Fin (d * k)) F) V) :
    PadicGL.IsZelevinskySegmentRep ρ
      (a + Complex.I * (((m : ℝ) * (2 * Real.pi / Real.log (Nat.card 𝓀[F] : ℝ)) : ℝ) : ℂ)) δ ↔
      PadicGL.IsZelevinskySegmentRep ρ a δ := by
  rw [← isZelevinskySegmentRep_nuTwist_iff]
  have hEq : ρ.nuTwist
      (Complex.I * (((m : ℝ) * (2 * Real.pi / Real.log (Nat.card 𝓀[F] : ℝ)) : ℝ) : ℂ)) = ρ := by
    cases ρ with
    | mk C _ _ rep =>
      exact congrArg (PadicGL.GLRep.mk C _ _) (nuTwist_imagPeriod rep m)
  rw [hEq]

private theorem isIrreducible_congr_equiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π₁ : Representation ℂ G V} {π₂ : Representation ℂ G W} (e : π₁.Equiv π₂) :
    π₁.IsIrreducible ↔ π₂.IsIrreducible := by
  let iso : Subrepresentation π₁ ≃o Subrepresentation π₂ :=
    { toFun S := ⟨S.toSubmodule.map e.toLinearMap, fun g _ ↦ by
        rintro ⟨v, hv, rfl⟩; exact ⟨π₁ g v, S.apply_mem_toSubmodule g hv,
          Representation.IntertwiningMap.isIntertwining π₁ π₂ e.toIntertwiningMap g v⟩⟩
      invFun S := ⟨S.toSubmodule.map e.symm.toLinearMap, fun g _ ↦ by
        rintro ⟨w, hw, rfl⟩; exact ⟨π₂ g w, S.apply_mem_toSubmodule g hw,
          Representation.IntertwiningMap.isIntertwining π₂ π₁ e.symm.toIntertwiningMap g w⟩⟩
      left_inv S := Subrepresentation.toSubmodule_injective <| by ext v; simp [Submodule.mem_map]
      right_inv S := Subrepresentation.toSubmodule_injective <| by ext w; simp [Submodule.mem_map]
      map_rel_iff' := fun {S₁ S₂} ↦
        ⟨fun hle v hv ↦ by obtain ⟨v', hv', heq⟩ := hle ⟨v, hv, rfl⟩
                           exact (e.injective heq) ▸ hv', Submodule.map_mono⟩ }
  exact OrderIso.isSimpleOrder_iff iso

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem isIrreducible_glRep_cast {m n : ℕ} (h : m = n)
    (σ : PadicGL.GLRep F m) (hσ : σ.rep.IsIrreducible) : (σ.cast h).rep.IsIrreducible := by
  subst h
  exact (isIrreducible_congr_equiv (PadicGL.GLRep.castRflEquiv rfl σ)).mpr hσ

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem isSmooth_glRep_cast {m n : ℕ}
    (h : m = n) (σ : PadicGL.GLRep F m) (hσ : σ.rep.IsSmooth) : (σ.cast h).rep.IsSmooth := by
  subst h
  exact (PadicGL.GLRep.castRflEquiv rfl σ).isSmooth_iff.mpr hσ

/-- Complete characterization of length-$1$ Zelevinsky segment representations: for smooth
irreducible $\rho$, $\delta$ is a length-$1$ segment representation for $(\rho, a)$ if and only if
$\delta \simeq \nu^a \rho$. -/
theorem isZelevinskySegmentRep_length_one_iff {d : ℕ} {ρ : PadicGL.GLRep F d}
    (hsm : ρ.rep.IsSmooth) (hirr : ρ.rep.IsIrreducible) (a : ℂ)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (δ : Representation ℂ (GL (Fin (d * 1)) F) V) :
    PadicGL.IsZelevinskySegmentRep ρ a δ ↔
      Nonempty (((ρ.nuTwist a).cast (Nat.mul_one d).symm).rep.Equiv δ) := by
  let eSeg : ((PadicGL.iterParabolicInd (PadicGL.segmentInducedList ρ a 1)).cast
      (PadicGL.totalDeg_segmentInducedList ρ a 1)).rep.Equiv
      ((ρ.nuTwist a).cast (Nat.mul_one d).symm).rep :=
    let aux : ∀ (L : List (Sigma (PadicGL.GLRep F))) (hL' : L = [⟨d, ρ.nuTwist a⟩])
        (hdeg : PadicGL.totalDeg L = d * 1),
        ((PadicGL.iterParabolicInd L).cast hdeg).rep.Equiv
          ((ρ.nuTwist a).cast (Nat.mul_one d).symm).rep := by
      rintro _ rfl hdeg; exact Representation.Equiv.refl _
    aux (PadicGL.segmentInducedList ρ a 1) (by simp [PadicGL.segmentInducedList_def])
      (PadicGL.totalDeg_segmentInducedList ρ a 1)
  have hirr_base : ((ρ.nuTwist a).cast (Nat.mul_one d).symm).rep.IsIrreducible :=
    isIrreducible_glRep_cast (Nat.mul_one d).symm (ρ.nuTwist a)
      ((isIrreducible_nuTwist_iff a ρ.rep).mpr hirr)
  have hsm_base : ((ρ.nuTwist a).cast (Nat.mul_one d).symm).rep.IsSmooth :=
    isSmooth_glRep_cast (Nat.mul_one d).symm (ρ.nuTwist a) (PadicGL.IsSmooth.nuTwist hsm a)
  constructor
  · intro hδ
    obtain ⟨_, hirrδ, f, hsurj⟩ := hδ
    let f' : ((ρ.nuTwist a).cast (Nat.mul_one d).symm).rep.IntertwiningMap δ :=
      f.comp eSeg.symm.toIntertwiningMap
    have hsurj' : Function.Surjective f' := hsurj.comp eSeg.symm.surjective
    have _ : ((ρ.nuTwist a).cast (Nat.mul_one d).symm).rep.IsIrreducible := hirr_base
    have _ : δ.IsIrreducible := hirrδ
    have hinj : Function.Injective f' := by
      have hf_ne : f' ≠ 0 := by
        intro hf0
        have _ : Nontrivial (Subrepresentation δ) := inferInstance
        have hnt : Nontrivial V := by
          by_contra hsub
          rw [not_nontrivial_iff_subsingleton] at hsub
          have : Subsingleton (Subrepresentation δ) :=
            ⟨fun S₁ S₂ ↦ Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)⟩
          exact not_subsingleton (Subrepresentation δ) this
        obtain ⟨w, hw⟩ := exists_ne (0 : V)
        obtain ⟨v, hv⟩ := hsurj' w
        rw [hf0] at hv
        exact hw hv.symm
      exact (Representation.IsIrreducible.injective_or_eq_zero f').resolve_right hf_ne
    let ebij := Equiv.ofBijective f' ⟨hinj, hsurj'⟩
    exact ⟨{
      toLinearEquiv :=
        { f'.toLinearMap with
          invFun := ebij.symm
          left_inv := ebij.left_inv
          right_inv := ebij.right_inv }
      isIntertwining' := f'.isIntertwining' }⟩
  · rintro ⟨e⟩
    refine ⟨e.isSmooth_iff.mp hsm_base, (isIrreducible_congr_equiv e).mp hirr_base, ?_⟩
    exact ⟨e.toIntertwiningMap.comp eSeg.toIntertwiningMap, e.surjective.comp eSeg.surjective⟩

/-- Unconditional existence of length-$1$ Zelevinsky segment representations
$\mathrm{St}(\rho, a, 1)$. -/
theorem exists_zelevinskySegmentRep_length_one {d : ℕ} {ρ : PadicGL.GLRep F d}
    (hsm : ρ.rep.IsSmooth) (hirr : ρ.rep.IsIrreducible) (a : ℂ) :
    ∃ δ : PadicGL.GLRep F (d * 1), PadicGL.IsZelevinskySegmentRep ρ a δ.rep :=
  ⟨(ρ.nuTwist a).cast (Nat.mul_one d).symm,
    (isZelevinskySegmentRep_length_one_iff hsm hirr a _).mpr ⟨Representation.Equiv.refl _⟩⟩

/-- Unconditional uniqueness up to isomorphism of length-$1$ Zelevinsky segment representations
across arbitrary carrier universes. -/
theorem zelevinskySegmentRep_unique_length_one {d : ℕ} {ρ : PadicGL.GLRep F d}
    (hsm : ρ.rep.IsSmooth) (hirr : ρ.rep.IsIrreducible) {a : ℂ}
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {δ₁ : Representation ℂ (GL (Fin (d * 1)) F) V₁}
    {δ₂ : Representation ℂ (GL (Fin (d * 1)) F) V₂}
    (h₁ : PadicGL.IsZelevinskySegmentRep ρ a δ₁)
    (h₂ : PadicGL.IsZelevinskySegmentRep ρ a δ₂) :
    Nonempty (δ₁.Equiv δ₂) := by
  obtain ⟨e₁⟩ := (isZelevinskySegmentRep_length_one_iff hsm hirr a δ₁).mp h₁
  obtain ⟨e₂⟩ := (isZelevinskySegmentRep_length_one_iff hsm hirr a δ₂).mp h₂
  exact ⟨e₁.symm.trans e₂⟩

/-- Unconditional square-integrability criterion for length-$1$ Zelevinsky segment representations:
$\mathrm{St}(\rho, a, 1)$ is square-integrable iff the shifted representation $\nu^a \rho$ is
square-integrable. -/
theorem isSquareIntegrable_of_isZelevinskySegmentRep_length_one_iff {d : ℕ} {ρ : PadicGL.GLRep F d}
    (hsm : ρ.rep.IsSmooth) (hirr : ρ.rep.IsIrreducible) {a : ℂ}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {δ : Representation ℂ (GL (Fin (d * 1)) F) V}
    (hδ : PadicGL.IsZelevinskySegmentRep ρ a δ) :
    PadicGL.IsSquareIntegrable δ ↔ PadicGL.IsSquareIntegrable (PadicGL.nuTwist a ρ.rep) := by
  obtain ⟨e⟩ := (isZelevinskySegmentRep_length_one_iff hsm hirr a δ).mp hδ
  rw [← PadicGL.isSquareIntegrable_congr e]
  have hcast : ∀ {m n : ℕ} (h : m = n) (σ : PadicGL.GLRep F m),
      PadicGL.IsSquareIntegrable (σ.cast h).rep ↔ PadicGL.IsSquareIntegrable σ.rep := by
    intro m n h σ; subst h
    exact PadicGL.isSquareIntegrable_congr (PadicGL.GLRep.castRflEquiv rfl σ)
  exact hcast (Nat.mul_one d).symm (ρ.nuTwist a)

end ZelevinskySegmentBasics

/-! ### Section 4: General Integer-Partition Splitting Combinatorics -/

section PartitionCombinatorics

/-- Lifting a permutation of a mapped list `L.map f` back to a permutation of `L`. -/
theorem exists_perm_map_eq {α β : Type*} (f : α → β) :
    ∀ {L : List α} {m : List β}, (L.map f).Perm m → ∃ L' : List α, L.Perm L' ∧ L'.map f = m := by
  intro L m h; generalize hm : L.map f = m₁ at h
  induction h generalizing L with
  | nil => cases L with | nil => exact ⟨[], .nil, rfl⟩ | cons _ _ => simp at hm
  | @cons _ _ _ _ ih =>
    cases L with
    | nil => simp at hm
    | cons a L₀ =>
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm; obtain ⟨L'₀, hp, hm'⟩ := ih rfl
      exact ⟨a :: L'₀, hp.cons a, by simp [hm']⟩
  | @swap _ _ _ =>
    rcases L with _ | ⟨a, _ | ⟨b, L₀⟩⟩ <;> simp only [List.map_nil, List.map_cons,
      List.cons.injEq] at hm
    · exact absurd hm (by simp)
    · exact absurd hm (by simp)
    · obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨b :: a :: L₀, List.Perm.swap b a L₀, by simp⟩
  | @trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨L₁, hp₁, hm₁⟩ := ih₁ hm; obtain ⟨L₂, hp₂, hm₂⟩ := ih₂ hm₁
    exact ⟨L₂, hp₁.trans hp₂, hm₂⟩

/-- Every sublist `l₁` of a list `ns : List ℕ` admits a complementary list `l₂` such that
`ns.Perm (l₁ ++ l₂)` and `l₁.sum + l₂.sum = ns.sum`. -/
theorem exists_perm_split_of_sublist {l₁ ns : List ℕ} (hsub : List.Sublist l₁ ns) :
    ∃ l₂ : List ℕ, ns.Perm (l₁ ++ l₂) ∧ l₁.sum + l₂.sum = ns.sum := by
  induction hsub with
  | slnil => exact ⟨[], .nil, rfl⟩
  | cons a _ ih =>
    obtain ⟨l₂, hperm, hsum⟩ := ih
    refine ⟨a :: l₂, ?_, by simp only [List.sum_cons]; omega⟩
    exact (hperm.cons a).trans List.perm_middle.symm
  | cons_cons a _ ih =>
    obtain ⟨l₂, hperm, hsum⟩ := ih
    exact ⟨l₂, hperm.cons a, by simp only [List.sum_cons]; omega⟩

/-- **General integer-partition splitting dichotomy**: every composition `ns : List ℕ` of a positive
integer $n \ge 1$ into positive parts is either the singleton `[n]` or admits a permutation
splitting into two nonempty sublists with positive sums $a + b = n$. -/
theorem partition_eq_singleton_or_exists_split {n : ℕ} (hn : 1 ≤ n) (ns : List ℕ)
    (hpos : ∀ m ∈ ns, 1 ≤ m) (hsum : ns.sum = n) :
    ns = [n] ∨
      ∃ (a b : ℕ) (l₁ l₂ : List ℕ), 1 ≤ a ∧ 1 ≤ b ∧ a + b = n ∧
        ns.Perm (l₁ ++ l₂) ∧ l₁.sum = a ∧ l₂.sum = b := by
  rcases ns with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at hsum; omega
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    exact Or.inl (by rw [hsum])
  · have hx : 1 ≤ x := hpos x (by simp)
    have hy : 1 ≤ y := hpos y (by simp)
    refine Or.inr ⟨x, (y :: rest).sum, [x], y :: rest, hx, ?_, ?_, .refl _, by simp, rfl⟩
    · simp only [List.sum_cons]; omega
    · simpa [List.sum_cons] using hsum

end PartitionCombinatorics

/-! ### Section 5: $\mathrm{GL}_1$ Classification, Sharpness, and Higher-Rank Non-Genericity -/

section BaseCasesAndSharpness

/-- Every smooth character representation of $\mathrm{GL}_1(F)$ is irreducible, supercuspidal,
generic, and has one-dimensional Whittaker space. -/
theorem gl1_smooth_char_base_case {F : Type u} [Field F] [TopologicalSpace F]
    (ψ : AddChar F ℂ) (χ : GL (Fin 1) F →* ℂ) (hsm : (PadicGL.charRep χ).IsSmooth) :
    (PadicGL.charRep χ).IsIrreducible ∧ PadicGL.IsSupercuspidal (PadicGL.charRep χ) ∧
      PadicGL.IsGeneric ψ (PadicGL.charRep χ) ∧
      Module.Finite ℂ (PadicGL.WhittakerSpace ψ (PadicGL.charRep χ)) ∧
      Module.finrank ℂ (PadicGL.WhittakerSpace ψ (PadicGL.charRep χ)) = 1 :=
  ⟨PadicGL.isIrreducible_charRep χ, PadicGL.isSupercuspidal_gl1_of_isSmooth hsm,
    (PadicGL.whittakerSpaceCharRepGl1Equiv F ψ χ).toEquiv.nontrivial_congr.mpr inferInstance,
    PadicGL.finite_whittakerSpace_charRep_gl1 F ψ χ,
    PadicGL.finrank_whittakerSpace_charRep_gl1 F ψ χ⟩

/-- A one-dimensional character representation `charRep χ` is unitarizable if and only if $\chi$
takes values on the unit circle. -/
theorem isUnitarySmooth_charRep_iff {G : Type*} [Group G] (χ : G →* ℂ) :
    PadicGL.IsUnitarySmooth (PadicGL.charRep χ) ↔ ∀ g : G, ‖χ g‖ = 1 := by
  constructor
  · rintro ⟨core, hinv⟩ g
    have h1_ne : core.inner (1 : ℂ) 1 ≠ 0 := by
      intro h0
      exact one_ne_zero (core.definite 1 h0)
    have h : core.inner (χ g) (χ g) = core.inner 1 1 := by
      simpa [PadicGL.charRep_apply] using hinv g 1 1
    have hscale : core.inner (χ g) (χ g) =
        (starRingEnd ℂ (χ g) * χ g) * core.inner 1 1 := by
      have h1 : χ g = (χ g) • (1 : ℂ) := by simp
      conv_lhs => rw [h1]
      rw [← core.conj_inner_symm ((χ g) • (1 : ℂ)) ((χ g) • (1 : ℂ)), core.smul_left,
        map_mul, starRingEnd_self_apply, core.conj_inner_symm, core.smul_left]
      ring
    rw [hscale] at h
    have hmul : (starRingEnd ℂ (χ g) * χ g) * core.inner 1 1 = 1 * core.inner 1 1 := by
      simpa using h
    have hstar : starRingEnd ℂ (χ g) * χ g = 1 := mul_right_cancel₀ h1_ne hmul
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq] at hstar
    nlinarith [norm_nonneg (χ g)]
  · intro hunit
    let core : InnerProductSpace.Core ℂ ℂ :=
      { inner x y := starRingEnd ℂ x * y
        conj_inner_symm x y := by simp [mul_comm]
        re_inner_nonneg x := by rw [mul_comm, Complex.mul_conj]; exact Complex.normSq_nonneg x
        add_left x y z := by simp [add_mul]
        smul_left x y r := by simp [mul_assoc]
        definite x hx := by
          rw [mul_comm, Complex.mul_conj] at hx
          exact Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp hx) }
    refine ⟨core, fun g x y ↦ ?_⟩
    change starRingEnd ℂ (χ g * x) * (χ g * y) = starRingEnd ℂ x * y
    have hstar : starRingEnd ℂ (χ g) * χ g = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq,
        hunit g, one_pow]
    calc starRingEnd ℂ (χ g * x) * (χ g * y)
        = (starRingEnd ℂ (χ g) * χ g) * (starRingEnd ℂ x * y) := by rw [map_mul]; ring
      _ = starRingEnd ℂ x * y := by rw [hstar, one_mul]

private theorem gl1_center_eq_top (F : Type u) [Field F] :
    Subgroup.center (GL (Fin 1) F) = ⊤ := by
  ext g
  simp only [Subgroup.mem_center_iff, Subgroup.mem_top, iff_true]
  intro h
  apply (PadicGL.gl1MulEquivUnits F).injective
  simp [map_mul, mul_comm]

private theorem subsingleton_gl1_mod_center (F : Type u) [Field F] :
    Subsingleton (GL (Fin 1) F ⧸ Subgroup.center (GL (Fin 1) F)) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using QuotientGroup.induction_on with
  | H g =>
    induction y using QuotientGroup.induction_on with
    | H h =>
      rw [QuotientGroup.eq, gl1_center_eq_top]
      trivial

/-- A character representation `charRep χ` of $\mathrm{GL}_1(F)$ is square-integrable if and only
if it is smooth and $\chi$ is unitary ($\|\chi(g)\| = 1$ for all $g$). -/
theorem isSquareIntegrable_charRep_gl1_iff {F : Type u} [Field F] [TopologicalSpace F]
    (χ : GL (Fin 1) F →* ℂ) :
    PadicGL.IsSquareIntegrable (PadicGL.charRep χ) ↔
      (PadicGL.charRep χ).IsSmooth ∧ ∀ g : GL (Fin 1) F, ‖χ g‖ = 1 := by
  constructor
  · intro h
    exact ⟨h.1, (isUnitarySmooth_charRep_iff χ).mp h.2.2.1⟩
  · rintro ⟨hsm, hunit⟩
    refine ⟨hsm, PadicGL.isIrreducible_charRep χ, (isUnitarySmooth_charRep_iff χ).mpr hunit, ?_⟩
    let _ : MeasurableSpace (GL (Fin 1) F ⧸ Subgroup.center (GL (Fin 1) F)) := borel _
    have _ : BorelSpace (GL (Fin 1) F ⧸ Subgroup.center (GL (Fin 1) F)) := ⟨rfl⟩
    have _ : Subsingleton (GL (Fin 1) F ⧸ Subgroup.center (GL (Fin 1) F)) :=
      subsingleton_gl1_mod_center F
    let μ : Measure (GL (Fin 1) F ⧸ Subgroup.center (GL (Fin 1) F)) := Measure.dirac 1
    have hμ : μ.IsHaarMeasure :=
      { map_mul_left_eq_self := fun g ↦ by
          have hg : g = 1 := Subsingleton.elim g 1
          subst hg; simp [μ]
        lt_top_of_isCompact := fun K _ ↦
          lt_of_le_of_lt (measure_mono (Set.subset_univ K)) (by simp [μ])
        open_pos := fun U _ hne ↦ by
          obtain ⟨x, hx⟩ := hne
          have h1 : (1 : GL (Fin 1) F ⧸ Subgroup.center (GL (Fin 1) F)) ∈ U := by
            rwa [Subsingleton.elim 1 x]
          simp [μ, Measure.dirac_apply' _ (MeasurableSet.of_discrete), h1] }
    refine ⟨μ, hμ, fun v φ ↦ ?_⟩
    refine ⟨fun _ ↦ ‖(φ : Module.Dual ℂ ℂ) v‖, fun g ↦ ?_, memLp_const _⟩
    dsimp only
    rw [Representation.smoothMatrixCoeff_apply, PadicGL.charRep_apply,
      ← smul_eq_mul (a := χ g) (b := v), map_smul, norm_smul, hunit g, one_mul]

/-- On $\mathrm{GL}_1(F)$, temperedness and square-integrability coincide for every character
representation `charRep χ`. -/
theorem isTempered_charRep_gl1_iff {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (χ : GL (Fin 1) F →* ℂ) :
    PadicGL.IsTempered (PadicGL.charRep χ) ↔ PadicGL.IsSquareIntegrable (PadicGL.charRep χ) := by
  constructor
  · intro h
    exact (isSquareIntegrable_charRep_gl1_iff χ).mpr
      ⟨h.1, (isUnitarySmooth_charRep_iff χ).mp h.2.2.1⟩
  · exact isTempered_of_isSquareIntegrable

/-- **Exact square-integrability criterion on $\mathrm{GL}_1(F)$**: for any smooth unitary character
$\chi$ of $\mathrm{GL}_1(F)$ and any $a \in \mathbb{C}$, the twist $\nu^a \chi$ is
square-integrable if and only if $\mathrm{Re}(a) = 0$ (not $a = 0$). -/
theorem isSquareIntegrable_nuTwist_charRep_gl1_iff {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {χ : GL (Fin 1) F →* ℂ}
    (hsm : (PadicGL.charRep χ).IsSmooth) (hunit : ∀ g : GL (Fin 1) F, ‖χ g‖ = 1) (a : ℂ) :
    PadicGL.IsSquareIntegrable (PadicGL.nuTwist a (PadicGL.charRep χ)) ↔ a.re = 0 := by
  let χa : GL (Fin 1) F →* ℂ :=
    { toFun g := (PadicGL.nuComplexChar F 1 a g : ℂ) * χ g
      map_one' := by simp
      map_mul' g₁ g₂ := by simp only [map_mul, Units.val_mul]; ring }
  have hrep : PadicGL.nuTwist a (PadicGL.charRep χ) = PadicGL.charRep χa :=
    MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ by
      simp [PadicGL.nuTwist_apply, PadicGL.charRep_apply, χa, mul_assoc]
  rw [hrep, isSquareIntegrable_charRep_gl1_iff]
  constructor
  · rintro ⟨_, hnorm⟩
    obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
    let g : GL (Fin 1) F := (PadicGL.gl1MulEquivUnits F).symm ϖ
    have hdet : (g.det : F) = (ϖ : F) := by
      change (Matrix.of fun (_ _ : Fin 1) ↦ (ϖ : F)).det = (ϖ : F)
      simp [Matrix.det_unique]
    have hnu : (nuChar F 1 g : ℝ) = (Nat.card 𝓀[F] : ℝ)⁻¹ := by
      rw [nuChar_apply, hdet, TauCeti.normalizedAbsoluteValue_coe]
      have hval : (TauCeti.normalizedValuation F ϖ).toAdd = 1 := by
        rw [TauCeti.isUniformizer_def] at hϖ; rw [hϖ]; rfl
      rw [hval, _root_.zpow_neg_one]
      simp
    have h1 : ‖χa g‖ = 1 := hnorm g
    have hrpow : (nuChar F 1 g : ℝ) ^ a.re = 1 := by
      have : ‖χa g‖ = (nuChar F 1 g : ℝ) ^ a.re := by
        simp only [χa, MonoidHom.coe_mk, OneHom.coe_mk, norm_mul, norm_nuComplexChar, hunit g,
          mul_one]
      linarith
    rw [hnu] at hrpow
    have hq : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by
      exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
    have hlog_inv : Real.log ((Nat.card 𝓀[F] : ℝ)⁻¹) ≠ 0 := by
      rw [Real.log_inv]
      exact neg_ne_zero.mpr (Real.log_pos hq).ne'
    have hlog := congrArg Real.log hrpow
    rw [Real.log_rpow (inv_pos.mpr (by linarith)), Real.log_one] at hlog
    exact (mul_eq_zero.mp hlog).resolve_right hlog_inv
  · intro hre
    refine ⟨by rw [← hrep]; exact PadicGL.IsSmooth.nuTwist hsm a, fun g ↦ ?_⟩
    simp only [χa, MonoidHom.coe_mk, OneHom.coe_mk, norm_mul,
      norm_nuComplexChar_of_re_eq_zero hre g, hunit g, mul_one]

/-- **Sharpness witness for the real-part square-integrability criterion**: for the unitary trivial
supercuspidal representation $\rho$ of $\mathrm{GL}_1(F)$, the purely imaginary shift $a = i \neq 0$
produces a square-integrable length-$1$ Zelevinsky segment representation $\mathrm{St}(\rho, i, 1)$,
demonstrating that square-integrability requires $\mathrm{Re}(a) = -(k - 1)/2$ rather than
complex equality $a = -(k - 1)/2$. -/
theorem exists_squareIntegrable_zelevinskySegmentRep_ne_zero (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ∃ (ρ : PadicGL.GLRep F 1) (a : ℂ) (δ : PadicGL.GLRep F (1 * 1)),
      ρ.rep.IsIrreducible ∧ PadicGL.IsSupercuspidal ρ.rep ∧ PadicGL.IsUnitarySmooth ρ.rep ∧
        a ≠ 0 ∧ PadicGL.IsZelevinskySegmentRep ρ a δ.rep ∧ PadicGL.IsSquareIntegrable δ.rep := by
  let ρ : PadicGL.GLRep F 1 :=
    ⟨ULift.{u} ℂ, inferInstance, inferInstance,
      Representation.trivial ℂ (GL (Fin 1) F) (ULift.{u} ℂ)⟩
  let e0 : ρ.rep.Equiv (PadicGL.charRep (1 : GL (Fin 1) F →* ℂ)) :=
    { toLinearEquiv := ULift.moduleEquiv
      isIntertwining' g := LinearMap.ext fun v ↦ by
        simp [ρ] }
  have hsm1 : (PadicGL.charRep (1 : GL (Fin 1) F →* ℂ)).IsSmooth := by
    rw [Representation.isSmooth_iff]
    intro v; exact ⟨⊤, fun _ _ ↦ by simp⟩
  have hsmρ : ρ.rep.IsSmooth := e0.isSmooth_iff.mpr hsm1
  have hirrρ : ρ.rep.IsIrreducible :=
    (isIrreducible_congr_equiv e0).mpr (PadicGL.isIrreducible_charRep 1)
  have hscρ : PadicGL.IsSupercuspidal ρ.rep := PadicGL.isSupercuspidal_gl1_of_isSmooth hsmρ
  have huniρ : PadicGL.IsUnitarySmooth ρ.rep :=
    (PadicGL.isUnitarySmooth_congr e0).mpr ((isUnitarySmooth_charRep_iff 1).mpr fun _ ↦ by simp)
  obtain ⟨δ, hδ⟩ := exists_zelevinskySegmentRep_length_one hsmρ hirrρ Complex.I
  have hsq : PadicGL.IsSquareIntegrable δ.rep := by
    rw [isSquareIntegrable_of_isZelevinskySegmentRep_length_one_iff hsmρ hirrρ hδ,
      PadicGL.isSquareIntegrable_congr (PadicGL.nuTwistEquivOfEquiv Complex.I e0),
      isSquareIntegrable_nuTwist_charRep_gl1_iff hsm1 (fun _ ↦ by simp) Complex.I]
    simp
  exact ⟨ρ, Complex.I, δ, hirrρ, hscρ, huniρ, Complex.I_ne_zero, hδ, hsq⟩

private def elemUnipMat {R : Type*} [CommRing R] (r : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0

private lemma elemUnipMat_mul_self {R : Type*} [CommRing R] (r : ℕ) :
    elemUnipMat (R := R) r * elemUnipMat (R := R) r = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.1 = 1
  · have hk0 : k.1 ≠ 0 := by omega
    simp [elemUnipMat, hk0]
  · simp [elemUnipMat, hk]

private def elemUnip {R : Type*} [CommRing R] (r : ℕ) (x : R) : Matrix (Fin r) (Fin r) R :=
  1 + x • elemUnipMat r

private lemma elemUnip_apply {R : Type*} [CommRing R] {r : ℕ} (x : R) (i j : Fin r) :
    elemUnip r x i j = if i = j then 1 else if i.1 = 0 ∧ j.1 = 1 then x else 0 := by
  by_cases hij : i = j
  · subst hij
    have h01 : ¬ (i.1 = 0 ∧ i.1 = 1) := by omega
    simp [elemUnip, elemUnipMat, h01]
  · simp [elemUnip, elemUnipMat, hij]

private lemma elemUnip_mul {R : Type*} [CommRing R] {r : ℕ} (x y : R) :
    elemUnip r x * elemUnip r y = elemUnip r (x + y) := by
  simp only [elemUnip, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, add_assoc]
  rw [elemUnipMat_mul_self, smul_zero, add_zero, ← add_smul]

private lemma elemUnip_zero {R : Type*} [CommRing R] (r : ℕ) :
    elemUnip r (0 : R) = 1 := by
  simp [elemUnip]

/-- **Higher-rank non-genericity of one-dimensional characters**: for any $r \ge 2$, any nontrivial
additive character $\psi \neq 1$ of $F$, and any multiplicative character $\chi : F^\times \to
\mathbb{C}$, the determinant character representation $\chi \circ \det$ of $\mathrm{GL}_r(F)$ is
not $\psi$-generic. -/
theorem not_isGeneric_detChar_gl {F : Type u} [Field F] {r : ℕ} (hr : 2 ≤ r)
    {ψ : AddChar F ℂ} (hψ_ne : ψ ≠ 1) (χ : Fˣ →* ℂ) :
    ¬ PadicGL.IsGeneric (r := r) ψ
      (PadicGL.charRep (χ.comp (Matrix.GeneralLinearGroup.det : GL (Fin r) F →* Fˣ))) := by
  have ⟨x, hx⟩ : ∃ x : F, ψ x ≠ 1 := by
    by_contra hall; push Not at hall; exact hψ_ne (by ext x; exact hall x)
  let u : GL (Fin r) F :=
    { val := elemUnip r x
      inv := elemUnip r (-x)
      val_inv := by rw [elemUnip_mul, add_neg_cancel, elemUnip_zero]
      inv_val := by rw [elemUnip_mul, neg_add_cancel, elemUnip_zero] }
  have hu : u ∈ AutomorphicForm.maxUnipotentSubgroup F r := by
    rw [AutomorphicForm.maxUnipotentSubgroup_def,
      AutomorphicForm.mem_blockUnipotentSubgroup_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · change elemUnip r x i j = (1 : Matrix (Fin r) (Fin r) F) i j
      have : i = j := hij
      subst this; simp [elemUnip_apply]
    · change elemUnip r x i j = 0
      have hij' : j.1 < i.1 := hij
      have hne : i ≠ j := fun h ↦ by subst h; omega
      have hnot : ¬ (i.1 = 0 ∧ j.1 = 1) := by omega
      simp [elemUnip_apply, hne, hnot]
    · change elemUnip r (-x) i j = (1 : Matrix (Fin r) (Fin r) F) i j
      have : i = j := hij
      subst this; simp [elemUnip_apply]
    · change elemUnip r (-x) i j = 0
      have hij' : j.1 < i.1 := hij
      have hne : i ≠ j := fun h ↦ by subst h; omega
      have hnot : ¬ (i.1 = 0 ∧ j.1 = 1) := by omega
      simp [elemUnip_apply, hne, hnot]
  have hdet : Matrix.GeneralLinearGroup.det u = 1 := by
    apply Units.ext
    have htri : Matrix.BlockTriangular u.val id := fun i j hij ↦ by
      have : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
      have hnot : ¬ (i.1 = 0 ∧ j.1 = 1) := by
        have : j.1 < i.1 := hij; omega
      simp [u, elemUnip_apply, this, hnot]
    change u.val.det = 1
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [u, elemUnip_apply]
  have hsd : AutomorphicForm.superdiagSum u.val = x := by
    rw [AutomorphicForm.superdiagSum_def]
    let i0 : Fin r := ⟨0, by omega⟩
    let j1 : Fin r := ⟨1, by omega⟩
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single j1]
      · have hne : i0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [i0, j1] at this
        simp [u, elemUnip_apply, hne, i0, j1]
      · intro j hj hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exfalso; apply hne; apply Fin.ext; simpa [i0, j1] using hj
      · intro hj
        simp [i0, j1] at hj
    · intro i _ hi
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : i ≠ j := fun h ↦ by subst h; omega
      have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [u, elemUnip_apply, hne, hi0]
    · intro h; exact absurd (Finset.mem_univ i0) h
  intro hgen
  rw [PadicGL.isGeneric_iff, nontrivial_iff_exists_ne
    (0 : PadicGL.WhittakerSpace ψ
      (PadicGL.charRep (χ.comp (Matrix.GeneralLinearGroup.det : GL (Fin r) F →* Fˣ))))] at hgen
  obtain ⟨f, hf0⟩ := hgen
  apply hf0; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro z
  have hint := Representation.IntertwiningMap.isIntertwining _ _ f ⟨u, hu⟩ z
  have heq : f z = ψ x * f z := by
    simpa [PadicGL.genericUnipotentChar_apply, hsd, hdet] using hint
  exact (mul_eq_zero.mp (by linear_combination -heq : (ψ x - 1) * f z = 0)).resolve_left
    (sub_ne_zero.mpr hx)

/-- For any $r \ge 2$ and nontrivial additive character $\psi \neq 1$, the trivial representation of
$\mathrm{GL}_r(F)$ is not $\psi$-generic. -/
theorem not_isGeneric_trivial_gl {F : Type u} [Field F] {r : ℕ} (hr : 2 ≤ r)
    {ψ : AddChar F ℂ} (hψ_ne : ψ ≠ 1) :
    ¬ PadicGL.IsGeneric ψ (PadicGL.charRep (1 : GL (Fin r) F →* ℂ)) := by
  have h1 : (1 : GL (Fin r) F →* ℂ) = (1 : Fˣ →* ℂ).comp Matrix.GeneralLinearGroup.det := by
    ext g; simp
  rw [h1]
  exact not_isGeneric_detChar_gl hr hψ_ne 1

/-- For any $r \ge 2$ and nontrivial $\psi \neq 1$, the trivial representation of $\mathrm{GL}_r(F)$
has `Subsingleton` Whittaker space. -/
theorem subsingleton_whittakerSpace_trivial_gl {F : Type u} [Field F] {r : ℕ} (hr : 2 ≤ r)
    {ψ : AddChar F ℂ} (hψ_ne : ψ ≠ 1) :
    Subsingleton (PadicGL.WhittakerSpace ψ (PadicGL.charRep (1 : GL (Fin r) F →* ℂ))) :=
  not_nontrivial_iff_subsingleton.mp (not_isGeneric_trivial_gl hr hψ_ne)

/-- For any $r \ge 2$ and nontrivial $\psi \neq 1$, the trivial representation of $\mathrm{GL}_r(F)$
has finite-dimensional zero-dimensional Whittaker space. -/
theorem finrank_whittakerSpace_trivial_gl {F : Type u} [Field F] {r : ℕ} (hr : 2 ≤ r)
    {ψ : AddChar F ℂ} (hψ_ne : ψ ≠ 1) :
    Module.Finite ℂ (PadicGL.WhittakerSpace ψ (PadicGL.charRep (1 : GL (Fin r) F →* ℂ))) ∧
      Module.finrank ℂ (PadicGL.WhittakerSpace ψ (PadicGL.charRep (1 : GL (Fin r) F →* ℂ))) = 0 :=
  have _ := subsingleton_whittakerSpace_trivial_gl hr hψ_ne
  ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

/-- For any nontrivial additive character $\psi \neq 1$, the trivial representation of
$\mathrm{GL}_2(F)$ is not $\psi$-generic. -/
theorem not_isGeneric_trivial_gl2 {F : Type u} [Field F] {ψ : AddChar F ℂ} (hψ_ne : ψ ≠ 1) :
    ¬ PadicGL.IsGeneric ψ (PadicGL.charRep (1 : GL (Fin 2) F →* ℂ)) :=
  not_isGeneric_trivial_gl (by decide) hψ_ne

/-- The trivial representation of $\mathrm{GL}_2(F)$ has `Subsingleton` Whittaker space. -/
theorem subsingleton_whittakerSpace_trivial_gl2 {F : Type u} [Field F] {ψ : AddChar F ℂ}
    (hψ_ne : ψ ≠ 1) :
    Subsingleton (PadicGL.WhittakerSpace ψ (PadicGL.charRep (1 : GL (Fin 2) F →* ℂ))) :=
  subsingleton_whittakerSpace_trivial_gl (by decide) hψ_ne

/-- The trivial representation of $\mathrm{GL}_2(F)$ has finite-dimensional $0$-dimensional
Whittaker space. -/
theorem finrank_whittakerSpace_trivial_gl2 {F : Type u} [Field F] {ψ : AddChar F ℂ}
    (hψ_ne : ψ ≠ 1) :
    Module.Finite ℂ (PadicGL.WhittakerSpace ψ (PadicGL.charRep (1 : GL (Fin 2) F →* ℂ))) ∧
      Module.finrank ℂ (PadicGL.WhittakerSpace ψ (PadicGL.charRep (1 : GL (Fin 2) F →* ℂ))) = 0 :=
  finrank_whittakerSpace_trivial_gl (by decide) hψ_ne

end BaseCasesAndSharpness
end PaperLib.PadicGL
