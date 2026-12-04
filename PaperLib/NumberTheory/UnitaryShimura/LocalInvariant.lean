module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.HilbertSymbol.Basic

import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.LocalField
import TauCeti.NumberTheory.HilbertSymbol.Archimedean
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Local Hilbert-Symbol Invariants, Sign Systems, and Split-Prime Rank Descent

Arithmetic invariants of finite-dimensional Hermitian spaces over imaginary quadratic fields
$K = \mathbb{Q}(\sqrt{-D})$: Gram matrices and rational Gram determinants, triviality of Hilbert
symbols on field norms, basis-independent nonarchimedean and archimedean local invariants
$\mathrm{inv}_\ell(H) = (\det H, -D)_\ell$ and $\mathrm{inv}_\infty(H) = (\det H, -D)_\infty$,
isometry invariance, rational scaling laws, preservation under even-rank strict similarity, the
global Hilbert-symbol product formula on ramified primes, split-prime rank descent to orthogonal
complements, cardinality of admissible sign systems, and Dirichlet-density realization of any
admissible sign family by prime scaling.

## Main declarations

* `UnitaryShimura.gramMatrix`, `UnitaryShimura.gramDet`,
  `UnitaryShimura.hilbertSymbol_norm_eq_one`: Gram matrices, rational Gram determinants, and
  triviality of Hilbert symbols on quadratic norms.
* `UnitaryShimura.localInv`, `UnitaryShimura.archLocalInv`,
  `UnitaryShimura.localInv_eq_of_basis`, `UnitaryShimura.archLocalInv_eq_of_basis`,
  `UnitaryShimura.localInv_eq_of_isometric`, `UnitaryShimura.localInv_scale`,
  `UnitaryShimura.localInv_eq_of_strictlySimilar`,
  `UnitaryShimura.localInv_eq_of_strictlySimilar_of_even`,
  `UnitaryShimura.prod_localInv_eq_neg_one`: basis-independent local invariants, scaling laws,
  even-rank strict-similarity invariance, and the global product formula.
* `UnitaryShimura.localInv_orthoCompl_of_form_self`,
  `UnitaryShimura.hilbertSymbol_split_prime_eq_one_of_not_dvd`,
  `UnitaryShimura.localInv_orthoCompl_split_prime`: split-prime Hilbert-symbol triviality and
  orthogonal-complement rank descent.
* `UnitaryShimura.AdmissibleSigns`, `UnitaryShimura.card_admissibleSigns`,
  `UnitaryShimura.exists_pos_rat_hilbertSymbol_eq`: admissible local-invariant sign systems of
  cardinality $2^{\omega(D) - 1}$ and transitive prime-scaling realization.
-/

@[expose] public section

open scoped Matrix

namespace UnitaryShimura

/-! ### Gram Determinant, Local Invariants, Product Formula, and Rank Descent -/

section GramAndDet
variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}

/-- The Gram matrix $(h(b_i, b_j))_{i, j}$ of a Hermitian space $H$ in a $K$-basis `b`. -/
noncomputable def gramMatrix {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    (H : HermitianSpace K σ V) (b : Module.Basis ι K V) : Matrix ι ι K :=
  Matrix.of fun i j ↦ H.form (b i) (b j)

@[simp, grind =] theorem gramMatrix_apply {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    (H : HermitianSpace K σ V) (b : Module.Basis ι K V) (i j : ι) :
    gramMatrix H b i j = H.form (b i) (b j) := rfl

/-- The determinant of the Gram matrix is fixed by $\sigma$. -/
theorem conj_det_gramMatrix {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (H : HermitianSpace K σ V) (b : Module.Basis ι K V) :
    σ (gramMatrix H b).det = (gramMatrix H b).det := by
  have hmap : σ.toRingHom.mapMatrix (gramMatrix H b) = (gramMatrix H b)ᵀ := by
    ext i j; exact (H.symm (b i) (b j)).symm
  rw [show σ (gramMatrix H b).det = σ.toRingHom (gramMatrix H b).det from rfl,
    RingHom.map_det, hmap, Matrix.det_transpose]

/-- The Gram matrix of a nondegenerate Hermitian space is nonsingular. -/
theorem det_gramMatrix_ne_zero {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (H : HermitianSpace K σ V) (b : Module.Basis ι K V) :
    (gramMatrix H b).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := (gramMatrix H b)ᵀ)).mpr
    (by rw [Matrix.det_transpose]; exact hdet)
  let x : V := ∑ j, v j • b j
  have hx0 : x = 0 := H.nondegenerate x fun y ↦ by
    rw [← b.sum_repr y, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [H.form_smul_right]
    have hxi : H.form x (b i) = 0 := by
      simp only [x, map_sum, LinearMap.sum_apply, H.form_smul_left]
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, gramMatrix_apply, mul_comm] using
        congrFun hMv i
    rw [hxi, mul_zero]
  apply hv0; ext j
  have h0 := congrArg (fun u ↦ b.repr u j) hx0
  rw [map_zero, Finsupp.zero_apply] at h0
  simpa [x, Finsupp.single_apply] using h0

end GramAndDet

section LocalInvariants
variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]
variable {σ : K ≃ₐ[ℚ] K}

/-- The Gram determinant of $H$ in a finite $K$-basis `b`, as a rational unit in
$\mathbb{Q}^\times$. -/
noncomputable def gramDet {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (H : HermitianSpace K σ V) (hσ : σ ≠ 1)
    (b : Module.Basis ι K V) : ℚˣ :=
  Units.mk0 (toRatOfFixed hσ (conj_det_gramMatrix H b)) (by
    intro h0
    exact det_gramMatrix_ne_zero H b <| by
      rw [← algebraMap_toRatOfFixed hσ (conj_det_gramMatrix H b), h0, map_zero])

theorem algebraMap_gramDet {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (H : HermitianSpace K σ V) (hσ : σ ≠ 1)
    (b : Module.Basis ι K V) :
    algebraMap ℚ K (gramDet H hσ b : ℚ) = (gramMatrix H b).det :=
  algebraMap_toRatOfFixed hσ (conj_det_gramMatrix H b)

/-- Under a change of basis, the Gram determinant changes by a nonzero field norm
$N_{K/\mathbb{Q}}(u)$. -/
theorem gramDet_change_basis {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (H : HermitianSpace K σ V) (hσ : σ ≠ 1)
    (b b' : Module.Basis ι K V) :
    ∃ u : K, u ≠ 0 ∧ (gramDet H hσ b' : ℚ) = Algebra.norm ℚ u * (gramDet H hσ b : ℚ) := by
  let P : Matrix ι ι K := (b.toMatrix b')ᵀ
  have hP : gramMatrix H b' = P * gramMatrix H b * (σ.toRingHom.mapMatrix P)ᵀ := by
    ext i j
    simp only [gramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, P, Module.Basis.toMatrix_apply]
    conv_lhs => rw [← b.sum_repr (b' i), ← b.sum_repr (b' j)]
    have hsplit : H.form (∑ k, b.repr (b' i) k • b k) (∑ l, b.repr (b' j) l • b l) =
        ∑ k, H.form (b.repr (b' i) k • b k) (∑ l, b.repr (b' j) l • b l) := by
      rw [map_sum H.form, LinearMap.sum_apply]
    calc H.form (∑ k, b.repr (b' i) k • b k) (∑ l, b.repr (b' j) l • b l)
        = ∑ k, ∑ l, b.repr (b' i) k * (σ (b.repr (b' j) l) * H.form (b k) (b l)) := by
          rw [hsplit]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [H.form_smul_left, map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [H.form_smul_right]
      _ = ∑ l, ∑ k, (b.repr (b' i) k * H.form (b k) (b l)) * σ (b.repr (b' j) l) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ l, (∑ k, b.repr (b' i) k * H.form (b k) (b l)) * σ (b.repr (b' j) l) :=
          Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
  have hdet_map : (σ.toRingHom.mapMatrix P)ᵀ.det = σ P.det := by
    rw [Matrix.det_transpose, ← RingHom.map_det σ.toRingHom P]; rfl
  have hdet_eq : (gramMatrix H b').det = P.det * σ P.det * (gramMatrix H b).det := by
    rw [hP, Matrix.det_mul, Matrix.det_mul, hdet_map]; ring
  have hP0 : P.det ≠ 0 := fun h0 ↦
    det_gramMatrix_ne_zero H b' (by rw [hdet_eq, h0, zero_mul, zero_mul])
  refine ⟨P.det, hP0, (algebraMap ℚ K).injective ?_⟩
  rw [map_mul, algebraMap_gramDet, algebraMap_gramDet, algebraMap_norm_eq_mul_conj hσ, hdet_eq]

/-- Every nonzero field norm $N_{K/\mathbb{Q}}(u)$ from $K = \mathbb{Q}(\delta)$ ($\delta^2 = d$,
$\sigma(\delta) = -\delta$) has Hilbert symbol $(N(u), d)_F = 1$ in every field $F/\mathbb{Q}$. -/
theorem hilbertSymbol_norm_eq_one {F : Type*} [Field F] [Algebra ℚ F]
    {d : ℚ} {δ : K} (hσ : σ ≠ 1) (hδ2 : δ ^ 2 = algebraMap ℚ K d)
    (hδQ : δ ∉ Set.range (algebraMap ℚ K)) (hσδ : σ δ = -δ) (hd0 : d ≠ 0)
    (u : K) (hu : u ≠ 0) :
    TauCeti.hilbertSymbol
      (Units.map (algebraMap ℚ F).toMonoidHom
        (Units.mk0 (Algebra.norm ℚ u) (norm_ne_zero_of_ne_zero hσ hu)))
      (Units.map (algebraMap ℚ F).toMonoidHom (Units.mk0 d hd0)) = 1 := by
  have h2F : (2 : F) ≠ 0 := by
    simpa using (map_ne_zero_iff (algebraMap ℚ F) (algebraMap ℚ F).injective).mpr
      (by norm_num : (2 : ℚ) ≠ 0)
  have : Invertible (2 : F) := invertibleOfNonzero h2F
  rw [TauCeti.hilbertSymbol_comm, TauCeti.hilbertSymbol_eq_one_iff]
  obtain ⟨b, a, rfl⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ K hδQ u
  have hnorm_eq : Algebra.norm ℚ (algebraMap ℚ K a + algebraMap ℚ K b * δ) =
      a ^ 2 - d * b ^ 2 := by
    apply (algebraMap ℚ K).injective
    rw [algebraMap_norm_eq_mul_conj hσ, map_add, map_mul, σ.commutes, σ.commutes, hσδ,
      map_sub, map_pow, map_mul, map_pow]
    linear_combination -(algebraMap ℚ K b) ^ 2 * hδ2
  refine ⟨algebraMap ℚ F a, algebraMap ℚ F b, ?_⟩
  change algebraMap ℚ F (Algebra.norm ℚ (algebraMap ℚ K a + algebraMap ℚ K b * δ)) =
    algebraMap ℚ F a ^ 2 - algebraMap ℚ F d * algebraMap ℚ F b ^ 2
  rw [hnorm_eq, map_sub, map_pow, map_mul, map_pow]

/-- The local Hilbert-symbol invariant $\mathrm{inv}_\ell(H) = (\det H, -D)_\ell \in \{\pm 1\}$ at
a rational prime $\ell$. -/
noncomputable def localInv {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) (D : ℕ) (hD : D ≠ 0)
    (ℓ : ℕ) [Fact ℓ.Prime] : ℤˣ :=
  let dUnit : ℚˣ := Units.mk0 (-(D : ℚ)) (by exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hD))
  TauCeti.hilbertSymbol
    (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (gramDet H hσ (Module.finBasis K V)))
    (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom dUnit)

/-- The archimedean local invariant $\mathrm{inv}_\infty(H) = (\det H, -D)_\infty \in \{\pm 1\}$. -/
noncomputable def archLocalInv {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) (D : ℕ) (hD : D ≠ 0) : ℤˣ :=
  let dUnit : ℚˣ := Units.mk0 (-(D : ℚ)) (by exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hD))
  TauCeti.hilbertSymbol
    (Units.map (algebraMap ℚ ℝ).toMonoidHom (gramDet H hσ (Module.finBasis K V)))
    (Units.map (algebraMap ℚ ℝ).toMonoidHom dUnit)

private lemma gramDet_finBasis_eq_norm_mul {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) (b : Module.Basis ι K V) :
    ∃ (u : K) (hu : u ≠ 0),
      gramDet H hσ (Module.finBasis K V) =
        Units.mk0 (Algebra.norm ℚ u) (norm_ne_zero_of_ne_zero hσ hu) * gramDet H hσ b := by
  have hcard : Fintype.card ι = Module.finrank K V := (Module.finrank_eq_card_basis b).symm
  let e : Fin (Module.finrank K V) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let b' : Module.Basis (Fin (Module.finrank K V)) K V := b.reindex e.symm
  have hdet_reindex : gramDet H hσ b' = gramDet H hσ b :=
    Units.ext <| (algebraMap ℚ K).injective <| by
      rw [algebraMap_gramDet, algebraMap_gramDet,
        show gramMatrix H b' = (gramMatrix H b).submatrix e e by ext i j; simp [b'],
        Matrix.det_submatrix_equiv_self]
  obtain ⟨u, hu, hchg⟩ := gramDet_change_basis H hσ b' (Module.finBasis K V)
  exact ⟨u, hu, by rw [← hdet_reindex]; exact Units.ext hchg⟩

/-- **Basis independence of `localInv`**. -/
theorem localInv_eq_of_basis {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) {D : ℕ} (hD : D ≠ 0)
    {δ : K} (hδ2 : δ ^ 2 = algebraMap ℚ K (-(D : ℚ)))
    (hδQ : δ ∉ Set.range (algebraMap ℚ K)) (hσδ : σ δ = -δ)
    (b : Module.Basis ι K V) (ℓ : ℕ) [Fact ℓ.Prime] :
    let dUnit : ℚˣ := Units.mk0 (-(D : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hD))
    localInv H hσ D hD ℓ =
      TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (gramDet H hσ b))
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom dUnit) := by
  intro dUnit
  obtain ⟨u, hu, hunit⟩ := gramDet_finBasis_eq_norm_mul H hσ b
  rw [localInv, hunit, map_mul, TauCeti.hilbertSymbol_mul_left two_ne_zero,
    hilbertSymbol_norm_eq_one (F := ℚ_[ℓ]) hσ hδ2 hδQ hσδ _ u hu, one_mul]

/-- **Basis independence of `archLocalInv`**. -/
theorem archLocalInv_eq_of_basis {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) {D : ℕ} (hD : D ≠ 0)
    {δ : K} (hδ2 : δ ^ 2 = algebraMap ℚ K (-(D : ℚ)))
    (hδQ : δ ∉ Set.range (algebraMap ℚ K)) (hσδ : σ δ = -δ)
    (b : Module.Basis ι K V) :
    let dUnit : ℚˣ := Units.mk0 (-(D : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hD))
    archLocalInv H hσ D hD =
      TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℝ).toMonoidHom (gramDet H hσ b))
        (Units.map (algebraMap ℚ ℝ).toMonoidHom dUnit) := by
  intro dUnit
  obtain ⟨u, hu, hunit⟩ := gramDet_finBasis_eq_norm_mul H hσ b
  rw [archLocalInv, hunit, map_mul, TauCeti.hilbertSymbol_real_mul_left,
    hilbertSymbol_norm_eq_one (F := ℝ) hσ hδ2 hδQ hσδ _ u hu, one_mul]

/-- **Isometry invariance of `localInv`**. -/
theorem localInv_eq_of_isometric {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {H₁ : HermitianSpace K σ V₁} {H₂ : HermitianSpace K σ V₂}
    (hσ : σ ≠ 1) {D : ℕ} (hD : D ≠ 0)
    {δ : K} (hδ2 : δ ^ 2 = algebraMap ℚ K (-(D : ℚ)))
    (hδQ : δ ∉ Set.range (algebraMap ℚ K)) (hσδ : σ δ = -δ)
    (hiso : AreIsometric H₁ H₂) (ℓ : ℕ) [Fact ℓ.Prime] :
    localInv H₁ hσ D hD ℓ = localInv H₂ hσ D hD ℓ := by
  obtain ⟨f, hf⟩ := hiso
  let b₁ := Module.finBasis K V₁
  let b₂ : Module.Basis (Fin (Module.finrank K V₁)) K V₂ := b₁.map f
  have hG : gramMatrix H₂ b₂ = gramMatrix H₁ b₁ := by
    ext i j; exact hf (b₁ i) (b₁ j)
  have hdet : gramDet H₂ hσ b₂ = gramDet H₁ hσ b₁ :=
    Units.ext <| (algebraMap ℚ K).injective <| by rw [algebraMap_gramDet, algebraMap_gramDet, hG]
  rw [localInv_eq_of_basis H₂ hσ hD hδ2 hδQ hσδ b₂ ℓ, hdet]; rfl

/-- **Scaling law for `localInv`**: $\mathrm{inv}_\ell(c \cdot H) = (c, -D)_\ell^{\dim V}
\mathrm{inv}_\ell(H)$. -/
theorem localInv_scale {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) (D : ℕ) (hD : D ≠ 0)
    {c : ℚ} (hc : c ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] :
    let cUnit : ℚˣ := Units.mk0 c hc
    let dUnit : ℚˣ := Units.mk0 (-(D : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hD))
    localInv (H.scale c hc) hσ D hD ℓ =
      TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom cUnit)
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom dUnit) ^ Module.finrank K V *
        localInv H hσ D hD ℓ := by
  intro cUnit dUnit
  let b := Module.finBasis K V
  have hG : gramMatrix (H.scale c hc) b = algebraMap ℚ K c • gramMatrix H b := by
    ext i j; exact H.scale_form hc (b i) (b j)
  have hdet : gramDet (H.scale c hc) hσ b = cUnit ^ Module.finrank K V * gramDet H hσ b :=
    Units.ext <| (algebraMap ℚ K).injective <| by
      rw [algebraMap_gramDet, hG, Matrix.det_smul, Fintype.card_fin, Units.val_mul,
        Units.val_pow_eq_pow_val, map_mul, map_pow, algebraMap_gramDet]; rfl
  rw [localInv, localInv, hdet, map_mul, map_pow, TauCeti.hilbertSymbol_mul_left two_ne_zero,
    TauCeti.hilbertSymbol_pow_left two_ne_zero]

/-- **Scaling law under strict similarity**. -/
theorem localInv_eq_of_strictlySimilar {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {H₁ : HermitianSpace K σ V₁} {H₂ : HermitianSpace K σ V₂}
    (hσ : σ ≠ 1) {D : ℕ} (hD : D ≠ 0)
    {δ : K} (hδ2 : δ ^ 2 = algebraMap ℚ K (-(D : ℚ)))
    (hδQ : δ ∉ Set.range (algebraMap ℚ K)) (hσδ : σ δ = -δ)
    {c : ℚ} (hc : 0 < c) {f : V₁ ≃ₗ[K] V₂}
    (hf : ∀ x y : V₁, H₂.form (f x) (f y) = algebraMap ℚ K c * H₁.form x y)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    let cUnit : ℚˣ := Units.mk0 c hc.ne'
    let dUnit : ℚˣ := Units.mk0 (-(D : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hD))
    localInv H₂ hσ D hD ℓ =
      TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom cUnit)
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom dUnit) ^ Module.finrank K V₁ *
        localInv H₁ hσ D hD ℓ := by
  have hiso : AreIsometric (H₁.scale c hc.ne') H₂ := ⟨f, hf⟩
  rw [← localInv_eq_of_isometric hσ hD hδ2 hδQ hσδ hiso ℓ]
  exact localInv_scale H₁ hσ D hD hc.ne' ℓ

/-- **Even-rank strict similarity preserves all local invariants**. -/
theorem localInv_eq_of_strictlySimilar_of_even {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {H₁ : HermitianSpace K σ V₁} {H₂ : HermitianSpace K σ V₂}
    (hσ : σ ≠ 1) {D : ℕ} (hD : D ≠ 0)
    {δ : K} (hδ2 : δ ^ 2 = algebraMap ℚ K (-(D : ℚ)))
    (hδQ : δ ∉ Set.range (algebraMap ℚ K)) (hσδ : σ δ = -δ)
    (heven : Even (Module.finrank K V₁)) (hsim : AreStrictlySimilar H₁ H₂)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    localInv H₂ hσ D hD ℓ = localInv H₁ hσ D hD ℓ := by
  obtain ⟨c, hc, f, hf⟩ := hsim
  rw [localInv_eq_of_strictlySimilar hσ hD hδ2 hδQ hσδ hc hf ℓ]
  obtain ⟨k, hk⟩ := heven
  have hsq : ∀ u : ℤˣ, u ^ (k + k) = 1 := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hk, hsq, one_mul]

/-- **Global sign product formula**: if $\mathrm{inv}_\ell(H) = 1$ for every prime $\ell \nmid D$
and $\mathrm{inv}_\infty(H) = -1$, then $\prod_{\ell \mid D} \mathrm{inv}_\ell(H) = -1$. -/
theorem prod_localInv_eq_neg_one {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) {D : ℕ} (hD : D ≠ 0)
    (hunram : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ D → localInv H hσ D hD ℓ = 1)
    (harch : archLocalInv H hσ D hD = -1) :
    (∏ ℓ ∈ D.primeFactors.attach,
      (have : Fact ℓ.1.Prime := ⟨Nat.prime_of_mem_primeFactors ℓ.2⟩
       localInv H hσ D hD ℓ.1)) = -1 := by
  classical
  let a : ℚˣ := gramDet H hσ (Module.finBasis K V)
  let b : ℚˣ := Units.mk0 (-(D : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hD))
  have hpf := TauCeti.finprod_hilbertSymbol_padic_mul_hilbertSymbol_real_eq_one a b
  change (∏ᶠ ℓ : Nat.Primes,
      TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a)
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom b)) *
      archLocalInv H hσ D hD = 1 at hpf
  rw [harch] at hpf
  let f : Nat.Primes → ℤˣ := fun ℓ ↦
    TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a)
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom b)
  let S : Finset Nat.Primes := D.primeFactors.attach.image fun ℓ ↦
    ⟨ℓ.1, Nat.prime_of_mem_primeFactors ℓ.2⟩
  have hsupp : Function.mulSupport f ⊆ (S : Set Nat.Primes) := by
    intro ℓ hℓ; simp only [Function.mem_mulSupport, f] at hℓ
    have hdvd : (ℓ : ℕ) ∣ D := by
      by_contra hndvd; have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩; exact hℓ (hunram ℓ hndvd)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨ℓ.1, Nat.mem_primeFactors.mpr ⟨ℓ.2, hdvd, hD⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
  have hfin : ∏ᶠ ℓ : Nat.Primes, f ℓ = ∏ ℓ ∈ S, f ℓ := finprod_eq_prod_of_mulSupport_subset f hsupp
  have hprodS : ∏ ℓ ∈ S, f ℓ = ∏ ℓ ∈ D.primeFactors.attach,
      (have : Fact ℓ.1.Prime := ⟨Nat.prime_of_mem_primeFactors ℓ.2⟩; localInv H hσ D hD ℓ.1) :=
    Finset.prod_image fun x _ y _ hxy ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) hxy)
  change (∏ᶠ ℓ : Nat.Primes, f ℓ) * (-1) = 1 at hpf
  rw [hfin, hprodS] at hpf
  simpa [mul_assoc] using congrArg (· * (-1 : ℤˣ)) hpf

/-- **Orthogonal-complement rank descent**: if $v \in V$ has $h(v, v) = p$ ($p \neq 0$) and
$V' = (K \cdot v)^\perp$, then $\mathrm{inv}_\ell(V') = (p, -D)_\ell \cdot \mathrm{inv}_\ell(V)$. -/
theorem localInv_orthoCompl_of_form_self {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (H : HermitianSpace K σ V) (hσ : σ ≠ 1) {D : ℕ} (hD : D ≠ 0)
    {δ : K} (hδ2 : δ ^ 2 = algebraMap ℚ K (-(D : ℤ) : ℚ))
    (hδQ : δ ∉ Set.range (algebraMap ℚ K)) (hσδ : σ δ = -δ)
    {p : ℕ} (hp : p ≠ 0) {v : V} (hv : H.form v v = algebraMap ℚ K (p : ℚ))
    (ℓ : ℕ) [Fact ℓ.Prime] :
    let W := Submodule.span K {v}
    let V' := H.orthoCompl W
    have hv0 : H.form v v ≠ 0 := by
      rw [hv, ne_eq, map_eq_zero_iff _ (algebraMap ℚ K).injective]
      exact Nat.cast_ne_zero.mpr hp
    let H' := H.restrict V' (H.nondegenerate_orthoCompl (H.isCompl_span_singleton_orthoCompl hv0))
    let pUnit : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp)
    let dUnit : ℚˣ := Units.mk0 (-(D : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hD))
    localInv H' hσ D hD ℓ =
      TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom pUnit)
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom dUnit) * localInv H hσ D hD ℓ := by
  intro W V' hv0 H' pUnit dUnit
  have hcompl := H.isCompl_span_singleton_orthoCompl hv0
  let b' := Module.finBasis K V'
  let bW : Module.Basis (Fin 1) K W :=
    Module.Basis.mk (v := fun _ : Fin 1 ↦ (⟨v, Submodule.mem_span_singleton_self v⟩ : W))
      (by
        rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
        have hval := congrArg Subtype.val hg
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hval
        by_contra hg0
        exact hv0 (by rw [(smul_eq_zero.mp hval).resolve_left hg0, H.form_zero_left]))
      (by
        rintro ⟨w, hw⟩ _; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self (0 : Fin 1))))
  let eSplit : (↥W × ↥V') ≃ₗ[K] V := Submodule.prodEquivOfIsCompl W V' hcompl
  let bV : Module.Basis (Fin 1 ⊕ Fin (Module.finrank K V')) K V := (bW.prod b').map eSplit
  have hbV_inl (i : Fin 1) : bV (Sum.inl i) = (bW i).1 := by
    simp [bV, Module.Basis.prod_apply, eSplit]
  have hbV_inr (i : Fin (Module.finrank K V')) : bV (Sum.inr i) = (b' i).1 := by
    simp [bV, Module.Basis.prod_apply, eSplit]
  have hG : gramMatrix H bV =
      Matrix.fromBlocks
        (gramMatrix (H.restrict W (H.nondegenerate_of_isCompl_orthoCompl hcompl)) bW)
        0 0 (gramMatrix H' b') := by
    ext i j
    cases i with
    | inl i => cases j with
      | inl j => rw [gramMatrix_apply, hbV_inl, hbV_inl]; rfl
      | inr j =>
        rw [gramMatrix_apply, hbV_inl, hbV_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        exact (b' j).2 (bW i).1 (bW i).2
    | inr i => cases j with
      | inl j =>
        rw [gramMatrix_apply, hbV_inr, hbV_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact (H.mem_orthoCompl_iff_left).mp (b' i).2 (bW j).1 (bW j).2
      | inr j => rw [gramMatrix_apply, hbV_inr, hbV_inr]; rfl
  have hdetW : (gramMatrix (H.restrict W (H.nondegenerate_of_isCompl_orthoCompl hcompl)) bW).det =
      algebraMap ℚ K (p : ℚ) := by
    rw [Matrix.det_unique]; change H.form (bW 0).1 (bW 0).1 = _; simpa [bW] using hv
  have hdetV : gramDet H hσ bV = pUnit * gramDet H' hσ b' :=
    Units.ext <| (algebraMap ℚ K).injective <| by
      rw [algebraMap_gramDet, hG, Matrix.det_fromBlocks_zero₁₂, hdetW, Units.val_mul, map_mul,
        algebraMap_gramDet]; rfl
  rw [localInv_eq_of_basis H hσ hD hδ2 hδQ hσδ bV ℓ, hdetV, map_mul,
    TauCeti.hilbertSymbol_mul_left two_ne_zero, ← mul_assoc]
  have hsq : ∀ u : ℤˣ, u * u = 1 := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  rw [hsq, one_mul]; rfl

/-- If $D \equiv 3 \pmod 4$ and $p \nmid D$ splits in $\mathbb{Q}(\sqrt{-D})$, then
$(p, -D)_\ell = 1$ for every prime $\ell \nmid D$. -/
theorem hilbertSymbol_split_prime_eq_one_of_not_dvd {D p ℓ : ℕ}
    [Fact p.Prime] [Fact ℓ.Prime]
    (hD_odd : D % 4 = 3) (hD_ne : D ≠ 0) (hpD : ¬ p ∣ D)
    (hsplit : (p ≠ 2 → legendreSym p (-(D : ℤ)) = 1) ∧ (p = 2 → D % 8 = 7))
    (hℓD : ¬ ℓ ∣ D) :
    let pUnit : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let dUnit : ℚˣ := Units.mk0 (-(D : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_ne))
    TauCeti.hilbertSymbol
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom pUnit)
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom dUnit) = 1 := by
  intro pUnit dUnit
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    have hD2 : ¬ (2 : ℤ) ∣ -(D : ℤ) := by rw [Int.dvd_neg]; exact_mod_cast (show ¬ 2 ∣ D by omega)
    have huD : IsUnit ((-(D : ℤ) : ℤ) : ℤ_[2]) := PadicInt.isUnit_intCast_iff.mpr hD2
    have hD8_zmod : ∀ r : ℤ, (8 : ℤ) ∣ (-(D : ℤ) - r) →
        PadicInt.toZModPow 3 (huD.unit : ℤ_[2]) = (r : ZMod (2 ^ 3)) := fun r hr ↦ by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-(D : ℤ) - r) 8).mpr hr
      rw [Int.cast_sub] at h0; simpa [huD.unit_spec] using sub_eq_zero.mp h0
    have hepsD : TauCeti.serreEps huD.unit = 0 := by
      rw [TauCeti.serreEps_eq_zero_iff]
      rcases (show D % 8 = 3 ∨ D % 8 = 7 by omega) with h3 | h7
      · exact Or.inr (hD8_zmod 5 (by omega))
      · exact Or.inl (hD8_zmod 1 (by omega))
    by_cases hp2 : p = 2
    · subst hp2
      have hD8 : D % 8 = 7 := hsplit.2 rfl
      have homD : TauCeti.serreOmega huD.unit = 0 :=
        (TauCeti.serreOmega_eq_zero_iff _).mpr (Or.inl (hD8_zmod 1 (by omega)))
      have h := TauCeti.hilbertSymbol_padicTwo
        (a := Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom pUnit)
        (b := Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom dUnit)
        (α := 1) (β := 0) (u := 1) (v := huD.unit) (by simp [pUnit]) (by simp [dUnit])
      rw [h, hepsD, homD]; simp
    · have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
      have hp2z : ¬ (2 : ℤ) ∣ (p : ℤ) := by
        exact_mod_cast (show ¬ 2 ∣ p by obtain ⟨k, hk⟩ := hpodd; omega)
      have hup : IsUnit (((p : ℤ) : ℤ_[2])) := PadicInt.isUnit_intCast_iff.mpr hp2z
      have h := TauCeti.hilbertSymbol_padicTwo
        (a := Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom pUnit)
        (b := Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom dUnit)
        (α := 0) (β := 0) (u := hup.unit) (v := huD.unit) (by simp [pUnit]) (by simp [dUnit])
      rw [h, hepsD]; simp
  · have hℓDz : ¬ (ℓ : ℤ) ∣ -(D : ℤ) := by rw [Int.dvd_neg]; exact_mod_cast hℓD
    by_cases hℓp : ℓ = p
    · subst hℓp
      have hsym := TauCeti.Padic.hilbertSymbol_intCast_self_eq_legendreSym hℓ2 hℓDz
      rw [hsplit.1 hℓ2] at hsym
      have h1 : TauCeti.hilbertSymbol
          (Units.mk0 ((-(D : ℤ) : ℤ) : ℚ_[ℓ]) (Int.cast_ne_zero.2 fun h ↦ hℓDz (h ▸ dvd_zero _)))
          (Units.mk0 (ℓ : ℚ_[ℓ]) (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)) = 1 :=
        Units.ext hsym
      have : Invertible (2 : ℚ_[ℓ]) := invertibleOfNonzero two_ne_zero
      rw [TauCeti.hilbertSymbol_comm]
      convert h1 using 2 <;> ext <;> simp [pUnit, dUnit]
    · have hℓpz : ¬ (ℓ : ℤ) ∣ (p : ℤ) := fun h ↦
        hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp (by exact_mod_cast h))
      have h1 := TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one hℓ2 hℓpz hℓDz
      convert h1 using 2 <;> ext <;> simp [pUnit, dUnit]

/-- **Split-prime lower-rank unramified local invariant**: at every prime $\ell \nmid D$, the
orthogonal complement of a norm-$p$ vector for a prime $p \nmid D$ split in $\mathbb{Q}(\sqrt{-D})$
has trivial local invariant $\mathrm{inv}_\ell = 1$. -/
theorem localInv_orthoCompl_split_prime {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (H : HermitianSpace K σ V) (hσ : σ ≠ 1) {D : ℕ}
    (hD_odd : D % 4 = 3) (hD_ne : D ≠ 0)
    {δ : K} (hδ2 : δ ^ 2 = algebraMap ℚ K (-(D : ℚ)))
    (hδQ : δ ∉ Set.range (algebraMap ℚ K)) (hσδ : σ δ = -δ)
    (hunram : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ D → localInv H hσ D hD_ne ℓ = 1)
    {p : ℕ} [Fact p.Prime] (hpD : ¬ p ∣ D)
    (hsplit : (p ≠ 2 → legendreSym p (-(D : ℤ)) = 1) ∧ (p = 2 → D % 8 = 7))
    {v : V} (hv : H.form v v = algebraMap ℚ K (p : ℚ))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓD : ¬ ℓ ∣ D) :
    have hv0 : H.form v v ≠ 0 := by
      rw [hv, ne_eq, map_eq_zero_iff _ (algebraMap ℚ K).injective]
      exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    let V' := H.orthoCompl (Submodule.span K {v})
    let H' := H.restrict V' (H.nondegenerate_orthoCompl (H.isCompl_span_singleton_orthoCompl hv0))
    localInv H' hσ D hD_ne ℓ = 1 := by
  intro hv0 V' H'
  rw [localInv_orthoCompl_of_form_self H hσ hD_ne hδ2 hδQ hσδ (Fact.out : p.Prime).ne_zero hv ℓ,
    hilbertSymbol_split_prime_eq_one_of_not_dvd hD_odd hD_ne hpD hsplit hℓD, hunram ℓ hℓD, one_mul]

/-! ### Admissible Sign Systems and Transitivity of Rational Scaling -/

/-- Admissible local-invariant sign assignments on the prime divisors of $D$ with product
$(-1)^s$. -/
abbrev AdmissibleSigns (D s : ℕ) : Type :=
  {ε : D.primeFactors → ℤˣ // ∏ ℓ : D.primeFactors, ε ℓ = (-1 : ℤˣ) ^ s}

/-- **Cardinality of admissible local-invariant sign systems**: $2^{\omega(D) - 1}$ for $D$ with
at least one prime divisor. -/
theorem card_admissibleSigns {D : ℕ} (hD : D.primeFactors.Nonempty) (s : ℕ) :
    Fintype.card (AdmissibleSigns D s) = 2 ^ (D.primeFactors.card - 1) := by
  classical
  obtain ⟨ℓ₀, hℓ₀⟩ := hD; let p₀ : D.primeFactors := ⟨ℓ₀, hℓ₀⟩
  let R := {ℓ : D.primeFactors // ℓ ≠ p₀}
  have hsq : ∀ u : ℤˣ, u * u = 1 := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  let e : AdmissibleSigns D s ≃ (R → ℤˣ) :=
    { toFun := fun ε r ↦ ε.1 r.1
      invFun := fun f ↦
        ⟨fun ℓ ↦ if h : ℓ = p₀ then (-1 : ℤˣ) ^ s * (∏ r : R, f r) else f ⟨ℓ, h⟩, by
          have hprod : ∏ ℓ : D.primeFactors,
              (if h : ℓ = p₀ then (-1 : ℤˣ) ^ s * (∏ r : R, f r) else f ⟨ℓ, h⟩) =
              ((-1 : ℤˣ) ^ s * ∏ r : R, f r) * ∏ ℓ ∈ Finset.univ.erase p₀,
                (if h : ℓ = p₀ then (-1 : ℤˣ) ^ s * (∏ r : R, f r) else f ⟨ℓ, h⟩) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]; simp
          have herase : ∏ ℓ ∈ Finset.univ.erase p₀,
              (if h : ℓ = p₀ then (-1 : ℤˣ) ^ s * (∏ r : R, f r) else f ⟨ℓ, h⟩) = ∏ r : R, f r :=
            Finset.prod_bij (fun ℓ hℓ ↦ ⟨ℓ, (Finset.mem_erase.mp hℓ).1⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun r _ ↦ ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
              (fun ℓ hℓ ↦ by simp [(Finset.mem_erase.mp hℓ).1])
          rw [hprod, herase, mul_assoc, hsq, mul_one]⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        apply Subtype.ext; funext ℓ; dsimp; split_ifs with h
        · subst h
          have hmul : g p₀ * ∏ x ∈ Finset.univ.erase p₀, g x = (-1 : ℤˣ) ^ s := by
            rwa [Finset.mul_prod_erase Finset.univ g (Finset.mem_univ p₀)]
          have herase : ∏ r : R, g r.1 = ∏ x ∈ Finset.univ.erase p₀, g x :=
            (Finset.prod_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun r _ ↦ ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ ↦ rfl)).symm
          rw [herase, ← hmul, mul_assoc, hsq, mul_one]
        · rfl
      right_inv := fun f ↦ by funext r; simp [r.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, show Fintype.card ℤˣ = 2 by decide,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_unique]

private lemma jacobiSym_prod_right {a : ℤ} {s : Finset ℕ} (hs : ∀ p ∈ s, p ≠ 0) :
    jacobiSym a (∏ p ∈ s, p) = ∏ p ∈ s, jacobiSym a p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x t hx ih =>
    have : NeZero x := ⟨hs x (Finset.mem_insert_self x t)⟩
    have : NeZero (∏ p ∈ t, p) :=
      ⟨Finset.prod_ne_zero_iff.mpr fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)⟩
    rw [Finset.prod_insert hx, Finset.prod_insert hx, jacobiSym.mul_right,
      ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)]

/-- **Transitivity of positive rational scaling on admissible local-invariant signs**: for
squarefree $D \equiv 3 \pmod 4$ and any sign family $\tau : \mathrm{primeFactors}(D) \to \{\pm 1\}$
with $\prod_{\ell \mid D} \tau(\ell) = 1$, there exists a prime $q$ with
$(q, -D)_\ell = \tau(\ell)$ for all $\ell \mid D$ and $(q, -D)_\ell = 1$ for all primes
$\ell \nmid D$. -/
theorem exists_pos_rat_hilbertSymbol_eq {D : ℕ} (hD_sf : Squarefree D) (hD_mod : D % 4 = 3)
    (τ : D.primeFactors → ℤˣ) (hτ : ∏ ℓ : D.primeFactors, τ ℓ = 1) :
    ∃ (q : ℕ) (hq : q.Prime),
      let qUnit : ℚˣ := Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero)
      let dUnit : ℚˣ := Units.mk0 (-(D : ℚ))
        (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : D ≠ 0)))
      (∀ (ℓ : D.primeFactors),
        have : Fact ℓ.1.Prime := ⟨Nat.prime_of_mem_primeFactors ℓ.2⟩
        TauCeti.hilbertSymbol
          (Units.map (algebraMap ℚ ℚ_[ℓ.1]).toMonoidHom qUnit)
          (Units.map (algebraMap ℚ ℚ_[ℓ.1]).toMonoidHom dUnit) = τ ℓ) ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ D →
        TauCeti.hilbertSymbol
          (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom qUnit)
          (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom dUnit) = 1) := by
  classical
  have hD_ne : D ≠ 0 := by omega
  have hD_odd : Odd D := Nat.odd_iff.mpr (by omega)
  have hchoice : ∀ ℓ : D.primeFactors,
      ∃ r : ℕ, r.Coprime ℓ.1 ∧
        ∀ (_ : Fact ℓ.1.Prime), legendreSym ℓ.1 (r : ℤ) = (τ ℓ : ℤ) := by
    intro ℓ
    have hℓp : ℓ.1.Prime := Nat.prime_of_mem_primeFactors ℓ.2
    have hℓ2 : ℓ.1 ≠ 2 := fun h2 ↦ by
      have : 2 ∣ D := h2 ▸ Nat.dvd_of_mem_primeFactors ℓ.2; omega
    rcases Int.units_eq_one_or (τ ℓ) with h1 | hm1
    · exact ⟨1, Nat.coprime_one_left _, fun _ ↦ by simp [h1]⟩
    · have : Fact ℓ.1.Prime := ⟨hℓp⟩
      have hchar : ringChar (ZMod ℓ.1) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hℓ2
      obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare (F := ZMod ℓ.1) hchar
      have hz0 : z ≠ 0 := fun h0 ↦ hz ⟨0, by simp [h0]⟩
      refine ⟨z.val, ?_, fun _ ↦ ?_⟩
      · rw [Nat.coprime_comm, hℓp.coprime_iff_not_dvd]
        intro hdvd
        exact hz0 (by simpa [ZMod.natCast_zmod_val] using
          (ZMod.natCast_eq_zero_iff z.val ℓ.1).mpr hdvd)
      · rw [hm1, Units.val_neg, Units.val_one, legendreSym.eq_neg_one_iff]
        simpa [ZMod.natCast_zmod_val] using hz
  choose r hr_cop hr_leg using hchoice
  let primesList : List D.primeFactors := D.primeFactors.attach.toList
  let mods : Option D.primeFactors → ℕ := fun o ↦ match o with | none => 4 | some ℓ => ℓ.1
  let rems : Option D.primeFactors → ℕ := fun o ↦ match o with | none => 1 | some ℓ => r ℓ
  let allList : List (Option D.primeFactors) := none :: primesList.map some
  have hpair : allList.Pairwise (Function.onFun Nat.Coprime mods) := by
    rw [List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, List.pairwise_map.mpr <|
      (Finset.nodup_toList _).imp_of_mem fun {a b} _ _ hab ↦
        (Nat.coprime_primes (Nat.prime_of_mem_primeFactors a.2)
          (Nat.prime_of_mem_primeFactors b.2)).mpr (fun h ↦ hab (Subtype.ext h))⟩
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hx
    have hℓp : ℓ.1.Prime := Nat.prime_of_mem_primeFactors ℓ.2
    have hℓ2 : ℓ.1 ≠ 2 := fun h2 ↦ by
      have : 2 ∣ D := h2 ▸ Nat.dvd_of_mem_primeFactors ℓ.2; omega
    exact ((Nat.coprime_primes Nat.prime_two hℓp).mpr hℓ2.symm).pow_left 2
  let crt := Nat.chineseRemainderOfList rems mods allList hpair
  let a : ℕ := crt.1
  have ha4 : a ≡ 1 [MOD 4] := crt.2 none List.mem_cons_self
  have haℓ : ∀ ℓ : D.primeFactors, a ≡ r ℓ [MOD ℓ.1] := fun ℓ ↦
    crt.2 (some ℓ) (List.mem_cons_of_mem none
      (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ _))))
  have ha_cop : a.Coprime (4 * D) := by
    rw [Nat.coprime_mul_iff_right]
    refine ⟨by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show a % 4 = 1 from ha4]; simp, ?_⟩
    rw [← Nat.prod_primeFactors_of_squarefree hD_sf, Nat.coprime_prod_right_iff]
    intro ℓ hℓ; have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
    rw [Nat.coprime_comm, hℓp.coprime_iff_not_dvd]; intro hdvd
    exact (hℓp.coprime_iff_not_dvd.mp (Nat.coprime_comm.mp (hr_cop ⟨ℓ, hℓ⟩)))
      ((Nat.ModEq.dvd_iff (haℓ ⟨ℓ, hℓ⟩) dvd_rfl).mp hdvd)
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq D (by omega : 4 * D ≠ 0) ha_cop
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq4 : q % 4 = 1 := (hq_mod.of_dvd (dvd_mul_right 4 D)).trans ha4
  have hq2 : q ≠ 2 := by omega
  have hqD : ¬ q ∣ D := fun h ↦ by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hD_ne) h; omega
  have hq_mod_ℓ : ∀ ℓ : D.primeFactors, q ≡ r ℓ [MOD ℓ.1] := fun ℓ ↦
    (hq_mod.of_dvd ((Nat.dvd_of_mem_primeFactors ℓ.2).mul_left 4)).trans (haℓ ℓ)
  have hq_leg : ∀ (ℓ : D.primeFactors) (inst : Fact ℓ.1.Prime),
      legendreSym ℓ.1 (q : ℤ) = (τ ℓ : ℤ) := fun ℓ inst ↦ by
    have hmodInt : (q : ℤ) % (ℓ.1 : ℤ) = (r ℓ : ℤ) % (ℓ.1 : ℤ) := by exact_mod_cast (hq_mod_ℓ ℓ)
    rw [legendreSym.mod ℓ.1 q, hmodInt, ← legendreSym.mod ℓ.1 (r ℓ)]
    exact hr_leg ℓ inst
  have hq_split : legendreSym q (-(D : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,
      show -(D : ℤ) = (-1 : ℤ) * (D : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (hq_prime.odd_of_ne_two hq2), ZMod.χ₄_nat_one_mod_four hq4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hD_odd]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hD_sf]
    rw [jacobiSym_prod_right fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero,
      ← Finset.prod_attach D.primeFactors]
    have hterm : ∀ ℓ : D.primeFactors, jacobiSym (q : ℤ) ℓ.1 = (τ ℓ : ℤ) := fun ℓ ↦ by
      have inst : Fact ℓ.1.Prime := ⟨Nat.prime_of_mem_primeFactors ℓ.2⟩
      rw [← jacobiSym.legendreSym.to_jacobiSym, hq_leg ℓ inst]
    simp_rw [hterm]
    have hcoe : (∏ ℓ ∈ D.primeFactors.attach, ((τ ℓ : ℤˣ) : ℤ)) =
        (((∏ ℓ : D.primeFactors, τ ℓ : ℤˣ) : ℤ)) := by rw [Units.coe_prod]; rfl
    rw [hcoe, hτ, Units.val_one]
  refine ⟨q, hq_prime, ?_, fun ℓ _ hℓD ↦
    hilbertSymbol_split_prime_eq_one_of_not_dvd hD_mod hD_ne hqD
      ⟨fun _ ↦ hq_split, fun h2 ↦ absurd h2 hq2⟩ hℓD⟩
  rintro ⟨ℓ, hℓmem⟩
  have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓmem
  have inst : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓ2 : ℓ ≠ 2 := fun h2 ↦ by have : 2 ∣ D := h2 ▸ Nat.dvd_of_mem_primeFactors hℓmem; omega
  have hℓq : ¬ (ℓ : ℤ) ∣ (q : ℤ) := fun h ↦
    hqD (((Nat.prime_dvd_prime_iff_eq hℓp hq_prime).mp (by exact_mod_cast h)) ▸
      Nat.dvd_of_mem_primeFactors hℓmem)
  obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hℓmem
  have hℓm : ¬ ℓ ∣ m := fun ⟨k, hk⟩ ↦
    hℓp.ne_one (Nat.isUnit_iff.mp (hD_sf ℓ ⟨k, by rw [hm, hk]; ring⟩))
  have hℓmz : ¬ (ℓ : ℤ) ∣ -(m : ℤ) := by rw [Int.dvd_neg]; exact_mod_cast hℓm
  have hsym := TauCeti.Padic.coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast
    (p := ℓ) hℓ2 0 1 hℓq hℓmz
  simp only [pow_zero, one_mul, pow_one, zero_mul, mul_one] at hsym
  have hval : ((-(D : ℚ) : ℚ) : ℚ_[ℓ]) = (ℓ : ℚ_[ℓ]) * (-(m : ℤ) : ℚ_[ℓ]) := by
    rw [hm]; push_cast; ring
  have heq : TauCeti.hilbertSymbol
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom
        (Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq_prime.ne_zero)))
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom
        (Units.mk0 (-(D : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_ne)))) =
      TauCeti.hilbertSymbol
        (Units.mk0 ((q : ℤ) : ℚ_[ℓ]) (Int.cast_ne_zero.2 fun h ↦ hℓq (h ▸ dvd_zero _)))
        (Units.mk0 ((ℓ : ℚ_[ℓ]) * ((-(m : ℤ) : ℤ) : ℚ_[ℓ]))
          (mul_ne_zero (Nat.cast_ne_zero.2 hℓp.ne_zero)
            (Int.cast_ne_zero.2 fun h ↦ hℓmz (h ▸ dvd_zero _)))) := by
    congr 1 <;> ext <;> simp [hval]
  exact Units.ext (by rw [heq, hsym]; exact hq_leg ⟨ℓ, hℓmem⟩ inst)

end LocalInvariants

end UnitaryShimura
