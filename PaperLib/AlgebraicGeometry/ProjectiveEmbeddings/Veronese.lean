module

public import PaperLib.LinearAlgebra.Projectivization.SegreVeronese
public import PaperLib.RingTheory.GradedAlgebra.Veronese
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

import Mathlib.RingTheory.GradedAlgebra.Radical
import TauCeti.RingTheory.GradedAlgebra.Degree.One

/-!
# Veronese Embeddings, Veronese Subalgebras, and Projective Spectra

This module develops extrinsic Veronese maps over arbitrary fields (cutting out the Veronese
image via quadratic binomial relations and pulling back hyperplane sections to degree-`d`
hypersurfaces) together with the intrinsic `ℕ`-graded theory of Veronese subalgebras `A^{(d)}`,
degree-zero homogeneous localization isomorphisms `(A^{(d)})_{(f^d)} ≃ₐ[R] A_{(f)}`, the canonical
Zariski homeomorphism `ProjectiveSpectrum 𝒜 ≃ₜ ProjectiveSpectrum (veroneseGrading 𝒜 d)`, and
asymptotic degree-one generation and `Proj` closed immersions over commutative rings.

## Main declarations

- `Projectivization.range_veronese_eq_zeroLocus`,
  `Projectivization.preimage_veronese_zeroLocus_veroneseLinearForm`: arbitrary-field Veronese
  quadratic binomial zero locus and hyperplane-hypersurface pullback.
- `GradedAlgebra.veroneseSubalgebra`, `GradedAlgebra.veroneseGrading`,
  `GradedAlgebra.veroneseGradingZeroAlgEquiv`, `GradedAlgebra.isInternal_veroneseGrading`,
  `GradedAlgebra.gradedAlgebraVeroneseGrading`: `d`-th Veronese subalgebras and internal rescaled
  `ℕ`-gradings.
- `HomogeneousLocalization.Away.veroneseToAlgHom`,
  `HomogeneousLocalization.Away.veroneseAlgEquiv`: canonical `R`-algebra isomorphism of
  degree-zero homogeneous localizations `(A^{(d)})_{(f^d)} ≃ₐ[R] A_{(f)}`.
- `ProjectiveSpectrum.veroneseGradingContract`, `ProjectiveSpectrum.veroneseGradingExpand`,
  `ProjectiveSpectrum.veroneseGradingHomeomorph`,
  `GradedAlgebra.adjoin_veroneseGrading_one_eq_top_of_grade_mul_eq_pow`,
  `GradedAlgebra.isClosedImmersion_proj_veroneseGrading_of_adjoin_eq_top`,
  `GradedAlgebra.exists_veroneseGrading_adjoin_one_and_isClosedImmersion`: Zariski homeomorphism
  of projective spectra and asymptotic degree-one generation / closed immersion into
  `Proj (Sym_R (𝒜^{(d)}_1))`.
-/

public section
open CategoryTheory AlgebraicGeometry DirectSum TopologicalSpace

/-! ### Veronese graded subalgebras, homogeneous localizations, and `ProjectiveSpectrum` -/

namespace GradedAlgebra
section Semiring
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The underlying `R`-submodule of `veroneseSubalgebra 𝒜 d` is `⨆ m : ℕ, 𝒜 (m * d)`. -/
@[simp] theorem toSubmodule_veroneseSubalgebra (d : ℕ) :
    Subalgebra.toSubmodule (veroneseSubalgebra 𝒜 d) = ⨆ m : ℕ, 𝒜 (m * d) := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun m _ hx ↦ mem_veroneseSubalgebra_of_mem_mul 𝒜 hx)
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine sum_mem fun n _ ↦ ?_
  by_cases hdn : d ∣ n
  · obtain ⟨m, rfl⟩ := hdn
    exact Submodule.mem_iSup_of_mem (p := fun m ↦ 𝒜 (m * d)) m
      (mul_comm d m ▸ (decompose 𝒜 x (d * m)).2)
  · rw [(mem_veroneseSubalgebra_iff 𝒜).mp hx n hdn]
    exact zero_mem _

/-- For `x ∈ 𝒜 k`, the `d`-th power `x ^ d` belongs to `veroneseSubalgebra 𝒜 d`. -/
theorem pow_mem_veroneseSubalgebra_of_mem (d : ℕ) {k : ℕ} {x : A} (hx : x ∈ 𝒜 k) :
    x ^ d ∈ veroneseSubalgebra 𝒜 d :=
  mem_veroneseSubalgebra_of_mem_mul 𝒜 (n := k)
    (by simpa [mul_comm] using SetLike.pow_mem_graded d hx)

/-- Canonical `R`-algebra isomorphism between `veroneseGrading 𝒜 d 0` and `𝒜 0`. -/
def veroneseGradingZeroAlgEquiv (d : ℕ) : veroneseGrading 𝒜 d 0 ≃ₐ[R] 𝒜 0 where
  toFun x := ⟨(x : A), by have hx : (x : A) ∈ 𝒜 (0 * d) := x.2; rwa [zero_mul] at hx⟩
  invFun y := ⟨⟨(y : A), mem_veroneseSubalgebra_of_mem_mul 𝒜 (n := 0)
      (by rw [zero_mul]; exact y.2)⟩, by change (y : A) ∈ 𝒜 (0 * d); rw [zero_mul]; exact y.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' _ := by ext; rfl

/-- Coercion of `veroneseGradingZeroAlgEquiv 𝒜 d x` to `A` is the coercion of `x`. -/
@[simp, grind =] theorem coe_veroneseGradingZeroAlgEquiv_apply (d : ℕ) (x : veroneseGrading 𝒜 d 0) :
    (veroneseGradingZeroAlgEquiv 𝒜 d x : A) = (x : A) := by rfl

/-- Coercion of `(veroneseGradingZeroAlgEquiv 𝒜 d).symm y` to `A` is the coercion of `y`. -/
@[simp, grind =] theorem coe_veroneseGradingZeroAlgEquiv_symm_apply (d : ℕ) (y : 𝒜 0) :
    (((veroneseGradingZeroAlgEquiv 𝒜 d).symm y : veroneseSubalgebra 𝒜 d) : A) = (y : A) := by rfl

/-- The `d`-th power `f ^ d` of `f ∈ 𝒜 k` bundled in `veroneseSubalgebra 𝒜 d`. -/
def veronesePow (d : ℕ) {k : ℕ} {f : A} (hf : f ∈ 𝒜 k) : veroneseSubalgebra 𝒜 d :=
  ⟨f ^ d, pow_mem_veroneseSubalgebra_of_mem 𝒜 d hf⟩

/-- Coercion of `veronesePow 𝒜 d hf` to `A` equals `f ^ d`. -/
@[simp, grind =] theorem coe_veronesePow (d : ℕ) {k : ℕ} {f : A} (hf : f ∈ 𝒜 k) :
    (veronesePow 𝒜 d hf : A) = f ^ d := by rfl

/-- For `f ∈ 𝒜 k`, `veronesePow 𝒜 d hf` has rescaled degree `k` in `veroneseGrading 𝒜 d`. -/
theorem veronesePow_mem_veroneseGrading (d : ℕ) {k : ℕ} {f : A} (hf : f ∈ 𝒜 k) :
    veronesePow 𝒜 d hf ∈ veroneseGrading 𝒜 d k := by
  rw [mem_veroneseGrading_iff, coe_veronesePow]
  simpa [mul_comm] using SetLike.pow_mem_graded d hf

/-- Elements of `veroneseSubalgebra 𝒜 d` have zero homogeneous projection outside multiples of `d`.
-/
theorem decompose_eq_zero_of_not_dvd {d n : ℕ} {x : A}
    (hx : x ∈ veroneseSubalgebra 𝒜 d) (hdvd : ¬ d ∣ n) : decompose 𝒜 x n = 0 :=
  Subtype.ext ((mem_veroneseSubalgebra_iff 𝒜).mp hx n hdvd)

end Semiring
end GradedAlgebra

/-! ### Degree-zero homogeneous localization isomorphism `(A^{(d)})_{(f^d)} ≃ₐ[R] A_{(f)}` -/

namespace HomogeneousLocalization.Away
open GradedAlgebra
section VeroneseLocalization
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

private def veroneseNumDenForward (d : ℕ) {k : ℕ} {f : A} (hf : f ∈ 𝒜 k)
    (c : NumDenSameDeg (veroneseGrading 𝒜 d) (Submonoid.powers (veronesePow 𝒜 d hf))) :
    NumDenSameDeg 𝒜 (Submonoid.powers f) where
  deg := c.deg * d
  num := ⟨(c.num.1 : A), mem_veroneseGrading_iff.mp c.num.2⟩
  den := ⟨(c.den.1 : A), mem_veroneseGrading_iff.mp c.den.2⟩
  den_mem := by
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp c.den_mem
    exact (Submonoid.mem_powers_iff _ _).mpr ⟨d * m, by
      have hm' := congrArg (Subtype.val : veroneseSubalgebra 𝒜 d → A) hm
      rwa [Subalgebra.coe_pow, coe_veronesePow, ← pow_mul] at hm'⟩

private lemma powers_veronesePow_le_comap (d : ℕ) {k : ℕ} {f : A} (hf : f ∈ 𝒜 k) :
    Submonoid.powers (veronesePow 𝒜 d hf) ≤
      (Submonoid.powers f).comap (veroneseSubalgebra 𝒜 d).val.toRingHom := fun _ hx ↦ by
  obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hx
  exact (Submonoid.mem_powers_iff _ _).mpr ⟨d * m, by
    change f ^ (d * m) = ((veronesePow 𝒜 d hf ^ m : veroneseSubalgebra 𝒜 d) : A)
    rw [Subalgebra.coe_pow, coe_veronesePow, pow_mul]⟩

private noncomputable def veroneseAwayForwardFun (d : ℕ) {k : ℕ} {f : A}
    (hf : f ∈ 𝒜 k) : Away (veroneseGrading 𝒜 d) (veronesePow 𝒜 d hf) → Away 𝒜 f :=
  Quotient.map' (veroneseNumDenForward 𝒜 d hf) fun x y (h : x.embedding = y.embedding) ↦ by
    simpa [NumDenSameDeg.embedding, veroneseNumDenForward, Localization.mk_eq_mk',
      IsLocalization.map_mk'] using congrArg (IsLocalization.map (Localization.Away f)
      (veroneseSubalgebra 𝒜 d).val.toRingHom (powers_veronesePow_le_comap 𝒜 d hf)) h

private lemma val_veroneseAwayForwardFun (d : ℕ) {k : ℕ} {f : A} (hf : f ∈ 𝒜 k)
    (z : Away (veroneseGrading 𝒜 d) (veronesePow 𝒜 d hf)) :
    (veroneseAwayForwardFun 𝒜 d hf z).val = IsLocalization.map (Localization.Away f)
      (veroneseSubalgebra 𝒜 d).val.toRingHom (powers_veronesePow_le_comap 𝒜 d hf) z.val := by
  induction z using Quotient.inductionOn' with | h c =>
  change (HomogeneousLocalization.mk (veroneseNumDenForward 𝒜 d hf c)).val = _
  simp [HomogeneousLocalization.val_mk, veroneseNumDenForward, Localization.mk_eq_mk',
    IsLocalization.map_mk']

/-- Canonical `R`-algebra homomorphism `(A^{(d)})_{(f^d)} →ₐ[R] A_{(f)}` sending `[a / (f^d)^m]`
to `[a / f^{d m}]`. -/
noncomputable def veroneseToAlgHom (d : ℕ) [NeZero d] {k : ℕ} {f : A} (hf : f ∈ 𝒜 k) :
    Away (veroneseGrading 𝒜 d) (veronesePow 𝒜 d hf) →ₐ[R] Away 𝒜 f where
  toFun := veroneseAwayForwardFun 𝒜 d hf
  map_zero' := val_injective _ (by simp [val_veroneseAwayForwardFun])
  map_one' := val_injective _ (by simp [val_veroneseAwayForwardFun])
  map_add' _ _ := val_injective _ (by simp [val_veroneseAwayForwardFun])
  map_mul' _ _ := val_injective _ (by simp [val_veroneseAwayForwardFun])
  commutes' r := val_injective _ (by
    rw [val_veroneseAwayForwardFun, val_algebraMap, val_algebraMap,
      IsScalarTower.algebraMap_apply R (veroneseSubalgebra 𝒜 d),
      IsLocalization.map_eq (powers_veronesePow_le_comap 𝒜 d hf)]
    change algebraMap A (Localization.Away f) (algebraMap R A r) = _
    rw [← IsScalarTower.algebraMap_apply])

/-- Action of `veroneseToAlgHom 𝒜 d hf` on a homogeneous fraction `[a / (f ^ d) ^ m]`. -/
@[simp] theorem veroneseToAlgHom_mk (d : ℕ) [NeZero d] {k : ℕ} {f : A} (hf : f ∈ 𝒜 k)
    (m : ℕ) (a : veroneseSubalgebra 𝒜 d) (ha : a ∈ veroneseGrading 𝒜 d (m • k)) :
    veroneseToAlgHom 𝒜 d hf
        (Away.mk (veroneseGrading 𝒜 d) (veronesePow_mem_veroneseGrading 𝒜 d hf) m a ha) =
      Away.mk 𝒜 hf (d * m) (a : A) (by
        have ha' : (a : A) ∈ 𝒜 ((m • k) * d) := mem_veroneseGrading_iff.mp ha
        convert ha' using 2; simp only [smul_eq_mul]; ring) := by
  apply val_injective (Submonoid.powers f)
  change (veroneseAwayForwardFun 𝒜 d hf (Away.mk (veroneseGrading 𝒜 d)
    (veronesePow_mem_veroneseGrading 𝒜 d hf) m a ha)).val = _
  rw [val_veroneseAwayForwardFun, Away.val_mk, Away.val_mk, Localization.mk_eq_mk',
    Localization.mk_eq_mk', IsLocalization.map_mk']; simp [pow_mul]

/-- Auxiliary homogeneity witness for `b * f ^ ((d - 1) * m)` in degree `(m • k) * d`. -/
theorem mul_pow_pred_mem_mul_grade {d : ℕ} (hd : 0 < d) {k m : ℕ} {f b : A}
    (hf : f ∈ 𝒜 k) (hb : b ∈ 𝒜 (m • k)) : b * f ^ ((d - 1) * m) ∈ 𝒜 ((m • k) * d) := by
  have h1 := SetLike.mul_mem_graded hb (SetLike.pow_mem_graded ((d - 1) * m) hf)
  convert h1 using 2; simp only [smul_eq_mul]
  calc m * k * d = (d - 1 + 1) * m * k := by rw [Nat.sub_add_cancel hd]; ring
    _ = m * k + (d - 1) * m * k := by ring

private lemma away_mk_mul_pow_pred_eq {d : ℕ} [NeZero d] {k : ℕ} {f : A} (hf : f ∈ 𝒜 k)
    (m : ℕ) (b : A) (hb : b ∈ 𝒜 (m • k)) :
    veroneseToAlgHom 𝒜 d hf (Away.mk (veroneseGrading 𝒜 d)
        (veronesePow_mem_veroneseGrading 𝒜 d hf) m
        ⟨b * f ^ ((d - 1) * m),
          mem_veroneseSubalgebra_of_mem_mul 𝒜 (mul_pow_pred_mem_mul_grade 𝒜 (NeZero.pos d) hf hb)⟩
        (mem_veroneseGrading_iff.mpr (mul_pow_pred_mem_mul_grade 𝒜 (NeZero.pos d) hf hb))) =
      Away.mk 𝒜 hf m b hb := by
  rw [veroneseToAlgHom_mk]; apply val_injective (Submonoid.powers f)
  rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul]
  have hd : 0 < d := NeZero.pos d
  have hdm : m + (d - 1) * m = d * m := by
    calc m + (d - 1) * m = (d - 1 + 1) * m := by ring
      _ = d * m := by rw [Nat.sub_add_cancel hd]
  calc f ^ m * (b * f ^ ((d - 1) * m)) = b * f ^ (m + (d - 1) * m) := by rw [pow_add]; ring
    _ = f ^ (d * m) * b := by rw [hdm, mul_comm]

/-- Canonical `R`-algebra isomorphism of degree-zero homogeneous localizations
`(A^{(d)})_{(f^d)} ≃ₐ[R] A_{(f)}` for `0 < d` and `f ∈ 𝒜 k`. -/
noncomputable def veroneseAlgEquiv (d : ℕ) [NeZero d] {k : ℕ} {f : A} (hf : f ∈ 𝒜 k) :
    Away (veroneseGrading 𝒜 d) (veronesePow 𝒜 d hf) ≃ₐ[R] Away 𝒜 f :=
  AlgEquiv.ofBijective (veroneseToAlgHom 𝒜 d hf) <| by
    have hd : 0 < d := NeZero.pos d
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨m₁, a₁, ha₁, rfl⟩ := Away.mk_surjective (veroneseGrading 𝒜 d)
        (veronesePow_mem_veroneseGrading 𝒜 d hf) z₁
      obtain ⟨m₂, a₂, ha₂, rfl⟩ := Away.mk_surjective (veroneseGrading 𝒜 d)
        (veronesePow_mem_veroneseGrading 𝒜 d hf) z₂
      have hval := congrArg val hz
      rw [veroneseToAlgHom_mk, veroneseToAlgHom_mk, Away.val_mk, Away.val_mk,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
      obtain ⟨⟨_, N, rfl⟩, hN⟩ := hval
      apply val_injective (Submonoid.powers (veronesePow 𝒜 d hf))
      rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨⟨veronesePow 𝒜 d hf ^ N, N, rfl⟩, Subtype.ext ?_⟩
      have hmul := congrArg (fun x : A ↦ f ^ ((d - 1) * N) * x) hN
      have hpow : f ^ ((d - 1) * N) * f ^ N = (f ^ d) ^ N := by
        rw [← pow_add, ← pow_mul]; exact congrArg (f ^ ·) (by
          calc (d - 1) * N + N = (d - 1 + 1) * N := by ring
            _ = d * N := by rw [Nat.sub_add_cancel hd])
      dsimp at hmul; rw [pow_mul f d m₁, pow_mul f d m₂] at hmul
      simpa only [Submonoid.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, coe_veronesePow,
        ← mul_assoc, hpow] using hmul
    · obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective 𝒜 hf w
      exact ⟨_, away_mk_mul_pow_pred_eq 𝒜 hf m b hb⟩

/-- Action of `veroneseAlgEquiv 𝒜 d hf` on a homogeneous fraction `[a / (f ^ d) ^ m]`. -/
@[simp] theorem veroneseAlgEquiv_mk (d : ℕ) [NeZero d] {k : ℕ} {f : A} (hf : f ∈ 𝒜 k)
    (m : ℕ) (a : veroneseSubalgebra 𝒜 d) (ha : a ∈ veroneseGrading 𝒜 d (m • k)) :
    veroneseAlgEquiv 𝒜 d hf
        (Away.mk (veroneseGrading 𝒜 d) (veronesePow_mem_veroneseGrading 𝒜 d hf) m a ha) =
      Away.mk 𝒜 hf (d * m) (a : A) (by
        have ha' : (a : A) ∈ 𝒜 ((m • k) * d) := mem_veroneseGrading_iff.mp ha
        convert ha' using 2; simp only [smul_eq_mul]; ring) :=
  veroneseToAlgHom_mk 𝒜 d hf m a ha

/-- Action of `(veroneseAlgEquiv 𝒜 d hf).symm` on a homogeneous fraction `[b / f ^ m]`. -/
@[simp] theorem veroneseAlgEquiv_symm_mk (d : ℕ) [NeZero d] {k : ℕ} {f : A} (hf : f ∈ 𝒜 k)
    (m : ℕ) (b : A) (hb : b ∈ 𝒜 (m • k)) :
    (veroneseAlgEquiv 𝒜 d hf).symm (Away.mk 𝒜 hf m b hb) =
      Away.mk (veroneseGrading 𝒜 d) (veronesePow_mem_veroneseGrading 𝒜 d hf) m
        ⟨b * f ^ ((d - 1) * m),
          mem_veroneseSubalgebra_of_mem_mul 𝒜 (mul_pow_pred_mem_mul_grade 𝒜 (NeZero.pos d) hf hb)⟩
        (mem_veroneseGrading_iff.mpr (mul_pow_pred_mem_mul_grade 𝒜 (NeZero.pos d) hf hb)) :=
  (veroneseAlgEquiv 𝒜 d hf).injective (by
    rw [AlgEquiv.apply_symm_apply]; exact (away_mk_mul_pow_pred_eq 𝒜 hf m b hb).symm)

end VeroneseLocalization
end HomogeneousLocalization.Away

/-! ### Topological equivalence of projective spectra `Proj(A) ≃ₜ Proj(A^{(d)})` -/

namespace ProjectiveSpectrum
open GradedAlgebra
section VeroneseSpectrum
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- Contraction map `p ↦ p ∩ A^{(d)}` from `ProjectiveSpectrum 𝒜` to
`ProjectiveSpectrum (veroneseGrading 𝒜 d)`. -/
def veroneseGradingContract (d : ℕ) [NeZero d] (p : ProjectiveSpectrum 𝒜) :
    ProjectiveSpectrum (veroneseGrading 𝒜 d) where
  asHomogeneousIdeal :=
    { toSubmodule := p.asHomogeneousIdeal.toIdeal.comap (veroneseSubalgebra 𝒜 d).val.toRingHom
      is_homogeneous' m x hx := by
        change (((decompose (veroneseGrading 𝒜 d) x m : veroneseGrading 𝒜 d m) :
          veroneseSubalgebra 𝒜 d) : A) ∈ p.asHomogeneousIdeal.toIdeal
        rw [coe_decompose_veroneseGrading]; exact p.asHomogeneousIdeal.isHomogeneous (m * d) hx }
  isPrime := Ideal.IsPrime.comap (veroneseSubalgebra 𝒜 d).val.toRingHom
  not_irrelevant_le hle := p.not_irrelevant_le <| by
    rw [HomogeneousIdeal.irrelevant_le]; intro k hk f hf
    exact p.isPrime.mem_of_pow_mem d <| hle <| HomogeneousIdeal.mem_irrelevant_of_mem
      (veroneseGrading 𝒜 d) hk (veronesePow_mem_veroneseGrading 𝒜 d hf)

/-- Membership in `(veroneseGradingContract 𝒜 d p).asHomogeneousIdeal` is membership in `p`. -/
@[simp, grind =] theorem mem_veroneseGradingContract_iff {d : ℕ} [NeZero d]
    {p : ProjectiveSpectrum 𝒜} {x : veroneseSubalgebra 𝒜 d} :
    x ∈ (veroneseGradingContract 𝒜 d p).asHomogeneousIdeal ↔ (x : A) ∈ p.asHomogeneousIdeal := by
  rfl

private lemma veronesePow_eq {d : ℕ} {k₁ k₂ : ℕ} {f₁ f₂ : A} (hf₁ : f₁ ∈ 𝒜 k₁) (hf₂ : f₂ ∈ 𝒜 k₂)
    (h : f₁ ^ d = f₂ ^ d) : veronesePow 𝒜 d hf₁ = veronesePow 𝒜 d hf₂ := Subtype.ext h

private lemma split_binom_mem {d n a b m : ℕ} {x y : A}
    (hx : x ∈ 𝒜 n) (hy : y ∈ 𝒜 n) (hab : a + b = m * d) :
    x ^ a * y ^ b ∈ veroneseSubalgebra 𝒜 d :=
  mem_veroneseSubalgebra_of_mem_mul 𝒜 (n := m * n) <| by
    have h1 := SetLike.mul_mem_graded (SetLike.pow_mem_graded a hx) (SetLike.pow_mem_graded b hy)
    convert h1 using 2; simp only [smul_eq_mul]; rw [← add_mul, hab, mul_right_comm]

private lemma add_pow_mem_veroneseIdeal {d : ℕ} [NeZero d] {n : ℕ} {x y : A}
    (hx : x ∈ 𝒜 n) (hy : y ∈ 𝒜 n) (q : ProjectiveSpectrum (veroneseGrading 𝒜 d))
    (hxq : veronesePow 𝒜 d hx ∈ q.asHomogeneousIdeal)
    (hyq : veronesePow 𝒜 d hy ∈ q.asHomogeneousIdeal) :
    veronesePow 𝒜 d (add_mem hx hy) ∈ q.asHomogeneousIdeal := by
  have hd : 0 < d := NeZero.pos d
  let z : veroneseSubalgebra 𝒜 d := veronesePow 𝒜 d (add_mem hx hy)
  refine q.isPrime.mem_of_pow_mem (2 * d) ?_
  let term (j : Finset.range (2 * d * d + 1)) : veroneseSubalgebra 𝒜 d :=
    ⟨x ^ j.1 * y ^ (2 * d * d - j.1), split_binom_mem 𝒜 hx hy (m := 2 * d)
      (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)))⟩
  have hsum : (z ^ (2 * d) : veroneseSubalgebra 𝒜 d) = ∑ j ∈ (Finset.range (2 * d * d + 1)).attach,
      (Nat.choose (2 * d * d) j.1 : veroneseSubalgebra 𝒜 d) * term j := by
    apply Subtype.ext; push_cast; change ((x + y) ^ d) ^ (2 * d) = _
    rw [← pow_mul, mul_comm d (2 * d), add_pow, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [term]; ring
  change z ^ (2 * d) ∈ q.asHomogeneousIdeal.toIdeal; rw [hsum]
  refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ ?_
  have hj : j.1 ≤ 2 * d * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
  have hd_le_dd : d ≤ d * d := Nat.le_mul_of_pos_left d hd
  by_cases hjd : d * d ≤ j.1
  · rw [show term j = veronesePow 𝒜 d hx * ⟨x ^ (j.1 - d) * y ^ (2 * d * d - j.1),
        split_binom_mem 𝒜 hx hy (m := 2 * d - 1) (by
          have : 2 * d * d = (2 * d - 1) * d + d := by
            calc 2 * d * d = (2 * d - 1 + 1) * d := by rw [Nat.sub_add_cancel (by omega)]
              _ = (2 * d - 1) * d + d := add_one_mul _ _
          omega)⟩ from Subtype.ext (by
      change x ^ j.1 * y ^ (2 * d * d - j.1) = x ^ d * (x ^ (j.1 - d) * y ^ (2 * d * d - j.1))
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hd_le_dd.trans hjd)])]
    exact Ideal.mul_mem_right _ _ hxq
  · have h2dd : 2 * d * d = d * d + d * d := by ring
    have hd_rem : d ≤ 2 * d * d - j.1 := by omega
    rw [show term j = veronesePow 𝒜 d hy * ⟨x ^ j.1 * y ^ (2 * d * d - j.1 - d),
        split_binom_mem 𝒜 hx hy (m := 2 * d - 1) (by
          have : 2 * d * d = (2 * d - 1) * d + d := by
            calc 2 * d * d = (2 * d - 1 + 1) * d := by rw [Nat.sub_add_cancel (by omega)]
              _ = (2 * d - 1) * d + d := add_one_mul _ _
          omega)⟩ from Subtype.ext (by
      change x ^ j.1 * y ^ (2 * d * d - j.1) = y ^ d * (x ^ j.1 * y ^ (2 * d * d - j.1 - d))
      calc x ^ j.1 * y ^ (2 * d * d - j.1)
          = x ^ j.1 * (y ^ d * y ^ (2 * d * d - j.1 - d)) := by
            rw [← pow_add, Nat.add_sub_cancel' hd_rem]
        _ = y ^ d * (x ^ j.1 * y ^ (2 * d * d - j.1 - d)) := by ring)]
    exact Ideal.mul_mem_right _ _ hyq

private noncomputable def veroneseExpandAddSubmonoid (d : ℕ) [NeZero d]
    (q : ProjectiveSpectrum (veroneseGrading 𝒜 d)) : AddSubmonoid A where
  carrier := {a : A | ∀ n, veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 a n)) ∈
    q.asHomogeneousIdeal}
  zero_mem' n := by
    rw [show veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 (0 : A) n)) = 0 from
      Subtype.ext (by simp [NeZero.ne d])]; exact q.asHomogeneousIdeal.toIdeal.zero_mem
  add_mem' {a b} ha hb n := by
    rw [veronesePow_eq 𝒜 _ (add_mem (SetLike.coe_mem (decompose 𝒜 a n))
      (SetLike.coe_mem (decompose 𝒜 b n)))
      (by rw [decompose_add, DirectSum.add_apply, Submodule.coe_add])]
    exact add_pow_mem_veroneseIdeal 𝒜 _ _ q (ha n) (hb n)

private lemma homogeneous_mem_veroneseExpandAddSubmonoid {d : ℕ} [NeZero d]
    (q : ProjectiveSpectrum (veroneseGrading 𝒜 d)) {m : ℕ} {x : A} (hx : x ∈ 𝒜 m)
    (hxq : veronesePow 𝒜 d hx ∈ q.asHomogeneousIdeal) :
    x ∈ veroneseExpandAddSubmonoid 𝒜 d q := fun n ↦ by
  by_cases hmn : m = n
  · subst hmn; rwa [veronesePow_eq 𝒜 _ hx (by rw [decompose_of_mem_same 𝒜 hx])]
  · rw [show veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 x n)) = 0 from Subtype.ext
      (by
        change (decompose 𝒜 x n : A) ^ d = 0
        rw [decompose_of_mem_ne 𝒜 hx hmn, zero_pow (NeZero.ne d)])]
    exact q.asHomogeneousIdeal.toIdeal.zero_mem

/-- Inverse map to `veroneseGradingContract`, sending `q ∈ ProjectiveSpectrum (veroneseGrading 𝒜 d)`
to `{a : A | ∀ n, (decompose 𝒜 a n)^d ∈ q}` in `ProjectiveSpectrum 𝒜`. -/
noncomputable def veroneseGradingExpand (d : ℕ) [NeZero d]
    (q : ProjectiveSpectrum (veroneseGrading 𝒜 d)) : ProjectiveSpectrum 𝒜 :=
  let M := veroneseExpandAddSubmonoid 𝒜 d q
  let I : Ideal A :=
    { carrier := M, zero_mem' := M.zero_mem', add_mem' := M.add_mem'
      smul_mem' c a ha := by
        classical
        change c * a ∈ M; rw [← DirectSum.sum_support_decompose 𝒜 c,
          ← DirectSum.sum_support_decompose 𝒜 a, Finset.sum_mul]
        refine sum_mem fun i _ ↦ ?_; rw [Finset.mul_sum]; refine sum_mem fun j _ ↦ ?_
        have hmul : (decompose 𝒜 c i : A) * (decompose 𝒜 a j : A) ∈ 𝒜 (i + j) :=
          SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _)
        refine homogeneous_mem_veroneseExpandAddSubmonoid 𝒜 q hmul ?_
        change veronesePow 𝒜 d hmul ∈ q.asHomogeneousIdeal.toIdeal
        rw [show veronesePow 𝒜 d hmul = veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 c i)) *
          veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 a j)) from Subtype.ext (mul_pow _ _ d)]
        exact Ideal.mul_mem_left _ _ (ha j) }
  have hI_hom : I.IsHomogeneous 𝒜 := fun m a ha ↦
    homogeneous_mem_veroneseExpandAddSubmonoid 𝒜 q (SetLike.coe_mem _) (ha m)
  { asHomogeneousIdeal := ⟨I, hI_hom⟩
    isPrime := hI_hom.isPrime_of_homogeneous_mem_or_mem
      (fun htop ↦ q.isPrime.ne_top <| top_unique fun x _ ↦ by
        have h10 := (show (1 : A) ∈ I from htop.symm ▸ Submodule.mem_top) 0
        rw [show veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 (1 : A) 0)) = 1 from Subtype.ext (by
          change (decompose 𝒜 (1 : A) 0 : A) ^ d = 1
          rw [decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜), one_pow])] at h10
        simpa using Ideal.mul_mem_left _ x h10)
      (fun {x y} ⟨nx, hnx⟩ ⟨ny, hny⟩ hxy ↦ by
        have hprod := hxy (nx + ny)
        rw [show veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 (x * y) (nx + ny))) =
            veronesePow 𝒜 d hnx * veronesePow 𝒜 d hny from Subtype.ext (by
          change (decompose 𝒜 (x * y) (nx + ny) : A) ^ d = x ^ d * y ^ d
          rw [decompose_of_mem_same 𝒜 (SetLike.mul_mem_graded hnx hny), mul_pow])] at hprod
        exact (q.isPrime.mem_or_mem hprod).imp
          (homogeneous_mem_veroneseExpandAddSubmonoid 𝒜 q hnx)
          (homogeneous_mem_veroneseExpandAddSubmonoid 𝒜 q hny))
    not_irrelevant_le := fun hle ↦ q.not_irrelevant_le <| by
      rw [HomogeneousIdeal.irrelevant_le]; intro m hm g hg
      have hgA : (g : A) ∈ 𝒜 (m * d) := mem_veroneseGrading_iff.mp hg
      have hgd := hle (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (Nat.mul_pos hm (NeZero.pos d)) hgA)
        (m * d)
      rw [show veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 (g : A) (m * d))) = g ^ d from
        Subtype.ext (by
          change (decompose 𝒜 (g : A) (m * d) : A) ^ d = (g : A) ^ d
          rw [decompose_of_mem_same 𝒜 hgA])] at hgd
      exact q.isPrime.mem_of_pow_mem d hgd }

/-- Membership in `(veroneseGradingExpand 𝒜 d q).asHomogeneousIdeal` holds iff the `d`-th power of
every homogeneous component lies in `q`. -/
@[grind =] theorem mem_veroneseGradingExpand_iff {d : ℕ} [NeZero d]
    {q : ProjectiveSpectrum (veroneseGrading 𝒜 d)} {a : A} :
    a ∈ (veroneseGradingExpand 𝒜 d q).asHomogeneousIdeal ↔
      ∀ n : ℕ, veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 a n)) ∈ q.asHomogeneousIdeal := by rfl

/-- Canonical Zariski homeomorphism
`ProjectiveSpectrum 𝒜 ≃ₜ ProjectiveSpectrum (veroneseGrading 𝒜 d)`. -/
noncomputable def veroneseGradingHomeomorph (d : ℕ) [NeZero d] :
    ProjectiveSpectrum 𝒜 ≃ₜ ProjectiveSpectrum (veroneseGrading 𝒜 d) where
  toFun := veroneseGradingContract 𝒜 d
  invFun := veroneseGradingExpand 𝒜 d
  left_inv p := by
    ext x; simp only [HomogeneousIdeal.mem_iff, mem_veroneseGradingExpand_iff,
      mem_veroneseGradingContract_iff, coe_veronesePow]
    rw [← HomogeneousIdeal.mem_iff, p.asHomogeneousIdeal.isHomogeneous.mem_iff]
    exact forall_congr' fun n ↦ p.isPrime.pow_mem_iff_mem d (NeZero.pos d)
  right_inv q := by
    ext x; simp only [HomogeneousIdeal.mem_iff, mem_veroneseGradingContract_iff,
      mem_veroneseGradingExpand_iff]
    have hpow_proj (m : ℕ) :
        veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 (x : A) (m * d))) =
          (decompose (veroneseGrading 𝒜 d) x m : veroneseSubalgebra 𝒜 d) ^ d := Subtype.ext (by
      change (decompose 𝒜 (x : A) (m * d) : A) ^ d =
        (((decompose (veroneseGrading 𝒜 d) x m : veroneseGrading 𝒜 d m) :
          veroneseSubalgebra 𝒜 d) : A) ^ d
      rw [coe_decompose_veroneseGrading])
    refine ⟨fun h ↦ ?_, fun hx n ↦ ?_⟩
    · rw [← HomogeneousIdeal.mem_iff, q.asHomogeneousIdeal.isHomogeneous.mem_iff]
      exact fun m ↦ q.isPrime.mem_of_pow_mem d (hpow_proj m ▸ h (m * d))
    · by_cases hdn : d ∣ n
      · obtain ⟨m, rfl⟩ := hdn; rw [mul_comm, hpow_proj m]
        exact Ideal.pow_mem_of_mem _ (q.asHomogeneousIdeal.isHomogeneous m hx) d (NeZero.pos d)
      · have h0 := decompose_eq_zero_of_not_dvd 𝒜 x.2 hdn
        rw [show veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 (x : A) n)) = 0 from
          Subtype.ext (by simp [h0, NeZero.ne d])]; exact q.asHomogeneousIdeal.toIdeal.zero_mem
  continuous_toFun := by
    refine (isTopologicalBasis_basic_opens (veroneseGrading 𝒜 d)).continuous_iff.mpr ?_
    rintro _ ⟨g, rfl⟩; exact isOpen_basicOpen 𝒜
  continuous_invFun := by
    refine (isTopologicalBasis_basic_opens 𝒜).continuous_iff.mpr ?_
    rintro _ ⟨a, rfl⟩
    have hpre : veroneseGradingExpand 𝒜 d ⁻¹' (basicOpen 𝒜 a : Set _) =
        ((⨆ n : ℕ, basicOpen (veroneseGrading 𝒜 d)
          (veronesePow 𝒜 d (SetLike.coe_mem (decompose 𝒜 a n))) : Opens _) : Set _) := by
      ext q; simp only [Set.mem_preimage, mem_coe_basicOpen, mem_veroneseGradingExpand_iff,
        Opens.coe_iSup, Set.mem_iUnion]; push Not; rfl
    rw [hpre]; exact Opens.isOpen _

/-- Forward evaluation of `veroneseGradingHomeomorph 𝒜 d` equals `veroneseGradingContract 𝒜 d`. -/
@[simp] theorem veroneseGradingHomeomorph_apply (d : ℕ) [NeZero d] (p : ProjectiveSpectrum 𝒜) :
    veroneseGradingHomeomorph 𝒜 d p = veroneseGradingContract 𝒜 d p := by rfl

/-- Inverse evaluation of `veroneseGradingHomeomorph 𝒜 d` equals `veroneseGradingExpand 𝒜 d`. -/
@[simp] theorem veroneseGradingHomeomorph_symm_apply (d : ℕ) [NeZero d]
    (q : ProjectiveSpectrum (veroneseGrading 𝒜 d)) :
    (veroneseGradingHomeomorph 𝒜 d).symm q = veroneseGradingExpand 𝒜 d q := by rfl

/-- Set-level preimage of `basicOpen (veroneseGrading 𝒜 d) g` under
`veroneseGradingHomeomorph 𝒜 d`. -/
theorem veroneseGradingHomeomorph_preimage_basicOpen (d : ℕ) [NeZero d]
    (g : veroneseSubalgebra 𝒜 d) :
    veroneseGradingHomeomorph 𝒜 d ⁻¹' (basicOpen (veroneseGrading 𝒜 d) g : Set _) =
      (basicOpen 𝒜 (g : A) : Set _) := by rfl

/-- Set-level preimage of `basicOpen (veroneseGrading 𝒜 d) (veronesePow 𝒜 d hf)` under
`veroneseGradingHomeomorph 𝒜 d`. -/
theorem veroneseGradingHomeomorph_preimage_basicOpen_veronesePow (d : ℕ) [NeZero d] {k : ℕ}
    {f : A} (hf : f ∈ 𝒜 k) :
    veroneseGradingHomeomorph 𝒜 d ⁻¹'
        (basicOpen (veroneseGrading 𝒜 d) (veronesePow 𝒜 d hf) : Set _) =
      (basicOpen 𝒜 f : Set _) := by
  rw [veroneseGradingHomeomorph_preimage_basicOpen, coe_veronesePow,
    basicOpen_pow 𝒜 f d (NeZero.pos d)]

/-- Set-level preimage of `basicOpen 𝒜 f` (`f ∈ 𝒜 k`) under
`(veroneseGradingHomeomorph 𝒜 d).symm`. -/
theorem veroneseGradingHomeomorph_symm_preimage_basicOpen_of_mem (d : ℕ) [NeZero d] {k : ℕ}
    {f : A} (hf : f ∈ 𝒜 k) :
    (veroneseGradingHomeomorph 𝒜 d).symm ⁻¹' (basicOpen 𝒜 f : Set _) =
      (basicOpen (veroneseGrading 𝒜 d) (veronesePow 𝒜 d hf) : Set _) := by
  rw [← Homeomorph.image_eq_preimage_symm,
    ← veroneseGradingHomeomorph_preimage_basicOpen_veronesePow 𝒜 d hf,
    (veroneseGradingHomeomorph 𝒜 d).surjective.image_preimage]

/-- Pulling back `basicOpen (veroneseGrading 𝒜 d) g` along `veroneseGradingHomeomorph 𝒜 d` yields
`basicOpen 𝒜 (g : A)`. -/
@[simp] theorem comap_veroneseGradingHomeomorph_basicOpen (d : ℕ) [NeZero d]
    (g : veroneseSubalgebra 𝒜 d) :
    Opens.comap (veroneseGradingHomeomorph 𝒜 d : C(_, _)) (basicOpen (veroneseGrading 𝒜 d) g) =
      basicOpen 𝒜 (g : A) := by rfl

/-- Pulling back `basicOpen (veroneseGrading 𝒜 d) (veronesePow 𝒜 d hf)` along
`veroneseGradingHomeomorph 𝒜 d` yields `basicOpen 𝒜 f`. -/
theorem comap_veroneseGradingHomeomorph_basicOpen_veronesePow (d : ℕ) [NeZero d] {k : ℕ}
    {f : A} (hf : f ∈ 𝒜 k) :
    Opens.comap (veroneseGradingHomeomorph 𝒜 d : C(_, _))
        (basicOpen (veroneseGrading 𝒜 d) (veronesePow 𝒜 d hf)) =
      basicOpen 𝒜 f := by
  rw [comap_veroneseGradingHomeomorph_basicOpen, coe_veronesePow,
    basicOpen_pow 𝒜 f d (NeZero.pos d)]

/-- Pulling back `basicOpen 𝒜 f` (`f ∈ 𝒜 k`) along `(veroneseGradingHomeomorph 𝒜 d).symm` yields
`basicOpen (veroneseGrading 𝒜 d) (veronesePow 𝒜 d hf)`. -/
theorem comap_veroneseGradingHomeomorph_symm_basicOpen_of_mem (d : ℕ) [NeZero d] {k : ℕ}
    {f : A} (hf : f ∈ 𝒜 k) :
    Opens.comap ((veroneseGradingHomeomorph 𝒜 d).symm : C(_, _)) (basicOpen 𝒜 f) =
      basicOpen (veroneseGrading 𝒜 d) (veronesePow 𝒜 d hf) :=
  SetLike.coe_injective (veroneseGradingHomeomorph_symm_preimage_basicOpen_of_mem 𝒜 d hf)

end VeroneseSpectrum
end ProjectiveSpectrum

/-! ### Asymptotic degree-one generation and closed immersions of `Proj (A^{(d)})` -/

namespace GradedAlgebra
section AsymptoticDegreeOne
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

private lemma mem_adjoin_veroneseGrading_one_of_mem_pow {d : ℕ} :
    ∀ {m : ℕ}, m ≠ 0 → ∀ {y : A}, y ∈ 𝒜 d ^ m →
      ∃ z ∈ Algebra.adjoin R (veroneseGrading 𝒜 d 1 : Set (veroneseSubalgebra 𝒜 d)), (z : A) = y
  | 0, hm, _, _ => absurd rfl hm
  | k + 1, _, y, hy => by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [pow_one] at hy
      exact ⟨⟨y, mem_veroneseSubalgebra_of_mem_mul 𝒜 (n := 1) (by simpa using hy)⟩,
        Algebra.subset_adjoin (by simpa [mem_veroneseGrading_iff] using hy), rfl⟩
    · rw [pow_succ] at hy
      refine Submodule.mul_induction_on hy (fun a ha b hb ↦ ?_)
        (fun _ _ ⟨zu, hzu, hu⟩ ⟨zv, hzv, hv⟩ ↦ ⟨zu + zv, add_mem hzu hzv, by simp [hu, hv]⟩)
      obtain ⟨za, hza, rfl⟩ := mem_adjoin_veroneseGrading_one_of_mem_pow hk ha
      exact ⟨za * ⟨b, mem_veroneseSubalgebra_of_mem_mul 𝒜 (n := 1) (by simpa using hb)⟩,
        mul_mem hza (Algebra.subset_adjoin (by simpa [mem_veroneseGrading_iff] using hb)), rfl⟩

/-- Whenever `𝒜 (m * d) = 𝒜 d ^ m` for every `m ≠ 0`, `veroneseSubalgebra 𝒜 d` is generated in
rescaled degree `1` over `veroneseGrading 𝒜 d 0`. -/
theorem adjoin_veroneseGrading_one_eq_top_of_grade_mul_eq_pow {d : ℕ} [NeZero d]
    (hpow : ∀ ⦃m : ℕ⦄, m ≠ 0 → 𝒜 (m * d) = 𝒜 d ^ m) :
    Algebra.adjoin (veroneseGrading 𝒜 d 0)
      (veroneseGrading 𝒜 d 1 : Set (veroneseSubalgebra 𝒜 d)) = ⊤ := by
  rw [← TauCeti.GradedAlgebra.adjoin_grade_zero_union_grade_one_eq_top_iff (veroneseGrading 𝒜 d),
    eq_top_iff]; rintro x -
  induction x using DirectSum.Decomposition.inductionOn (veroneseGrading 𝒜 d) with
  | zero => exact zero_mem _
  | add _ _ hu hv => exact add_mem hu hv
  | @homogeneous m x =>
    rcases eq_or_ne m 0 with rfl | hm
    · exact Algebra.subset_adjoin (Or.inl x.2)
    · have hxA : ((x : veroneseSubalgebra 𝒜 d) : A) ∈ 𝒜 d ^ m := by
        rw [← hpow hm]; exact mem_veroneseGrading_iff.mp x.2
      obtain ⟨z, hz, hzx⟩ := mem_adjoin_veroneseGrading_one_of_mem_pow 𝒜 hm hxA
      exact (Subtype.ext hzx : z = (x : veroneseSubalgebra 𝒜 d)) ▸
        Algebra.adjoin_mono Set.subset_union_right hz

private lemma veroneseGrading_subset_adjoin_range_id {d : ℕ} [NeZero d]
    (hadj : Algebra.adjoin (veroneseGrading 𝒜 d 0)
      (veroneseGrading 𝒜 d 1 : Set (veroneseSubalgebra 𝒜 d)) = ⊤) (m : ℕ) (hm : 0 < m) :
    (veroneseGrading 𝒜 d m : Set (veroneseSubalgebra 𝒜 d)) ⊆
      Algebra.adjoin R (Set.range fun y : veroneseGrading 𝒜 d 1 ↦
        ((LinearMap.id (R := R) (M := veroneseGrading 𝒜 d 1)) y : veroneseSubalgebra 𝒜 d)) := by
  intro x hx
  have hsub : Subsemiring.closure (veroneseGrading 𝒜 d 1 : Set (veroneseSubalgebra 𝒜 d)) ≤
      (Algebra.adjoin R (Set.range fun y : veroneseGrading 𝒜 d 1 ↦
        ((LinearMap.id (R := R) (M := veroneseGrading 𝒜 d 1)) y :
          veroneseSubalgebra 𝒜 d))).toSubsemiring :=
    Subsemiring.closure_le.mpr fun y hy ↦ Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩
  exact hsub (TauCeti.GradedAlgebra.mem_closure_grade_one (veroneseGrading 𝒜 d) hm hadj hx)

/-- Generation of `veroneseSubalgebra 𝒜 d` in rescaled degree `1` over `veroneseGrading 𝒜 d 0`
yields a closed immersion of `Proj (veroneseGrading 𝒜 d)` into `Proj (Sym_R (𝒜^{(d)}_1))`. -/
theorem isClosedImmersion_proj_veroneseGrading_of_adjoin_eq_top {d : ℕ} [NeZero d]
    (hadj : Algebra.adjoin (veroneseGrading 𝒜 d 0)
      (veroneseGrading 𝒜 d 1 : Set (veroneseSubalgebra 𝒜 d)) = ⊤) :
    ∃ ι : Proj (veroneseGrading 𝒜 d) ⟶
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (veroneseGrading 𝒜 d 1)),
      IsClosedImmersion ι :=
  ⟨_, Proj.isClosedImmersion_map_gradedLift (veroneseGrading 𝒜 d)
    (veroneseGrading_subset_adjoin_range_id 𝒜 hadj)⟩

/-- **Asymptotic degree-one generation and closed immersion of Veronese projective spectra.** If
`A` is of finite type over `𝒜 0`, there exists `e > 0` such that for every multiple `d` of `e` with
`0 < d`, `veroneseSubalgebra 𝒜 d` is generated in rescaled degree `1` over `veroneseGrading 𝒜 d 0`
and `Proj (veroneseGrading 𝒜 d)` embeds via a closed immersion into
`Proj (Sym_R (veroneseGrading 𝒜 d 1))`. -/
theorem exists_veroneseGrading_adjoin_one_and_isClosedImmersion [Algebra.FiniteType (𝒜 0) A] :
    ∃ e > 0, ∀ (d : ℕ), e ∣ d → ∀ [NeZero d],
      Algebra.adjoin (veroneseGrading 𝒜 d 0)
        (veroneseGrading 𝒜 d 1 : Set (veroneseSubalgebra 𝒜 d)) = ⊤ ∧
      ∃ ι : Proj (veroneseGrading 𝒜 d) ⟶
          Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (veroneseGrading 𝒜 d 1)),
        IsClosedImmersion ι := by
  obtain ⟨e, he, hpow⟩ := TauCeti.GradedAlgebra.exists_grade_mul_eq_pow 𝒜
  refine ⟨e, he, fun d hed _ ↦ ?_⟩
  have hadj := adjoin_veroneseGrading_one_eq_top_of_grade_mul_eq_pow 𝒜 (fun _ hm ↦ hpow hed hm)
  exact ⟨hadj, isClosedImmersion_proj_veroneseGrading_of_adjoin_eq_top 𝒜 hadj⟩

end AsymptoticDegreeOne
end GradedAlgebra
