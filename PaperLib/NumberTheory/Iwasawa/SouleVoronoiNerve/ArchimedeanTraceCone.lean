module

public import PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Archimedean Hermitian Trace Cones and Hermite Bounds over $\mathcal{O}_F$

Following Ch. Hermite (*J. Reine Angew. Math.* **40** (1850), 261–315), P. Humbert (*Comment. Math.
Helv.* **12** (1940), 263–304), A. Ash (*Math. Ann.* **225** (1977), 69–76), and C. Soulé
(*Invent. Math.* **55** (1979), 251–295; *J. Reine Angew. Math.* **517** (1999), 199–209), this
module constructs the concrete positive-definite archimedean Hermitian trace form cone for free
$\mathcal{O}_F$-lattices of rank $N$ over any number field $F$ and proves the number-field
Hermite–Minkowski minimum bound, the Voronoï mod-$3$ minimal-vector cardinality cap, complex
Hermitian Hadamard determinant bounds, and finiteness of arithmetic metric stabilizers:

1. **Archimedean Hermitian metrics and trace evaluations**: `IsArchMetric`, `archTraceEval`,
   `archCongruence`, `archDetProd`, norm-one determinant invariance under
   $\mathrm{GL}_N(\mathcal{O}_F)$, and ground metrics `stdArchMetric`, `hexArchMetric`, and
   `zeroArchMetric`.
2. **Restriction-of-scalars real Gram matrix and discriminant determinant identity**:
   `vecCoordEquiv`, `traceGramMat`, positivity, congruence compatibility with `intRestrictHom`,
   and exact determinant formula
   $\det(\mathrm{traceGramMat}(F, H)) = |D_F|^N \prod_\sigma \mathrm{Re}(\det H_\sigma)$.
3. **Hermite–Minkowski minimum bound, Voronoï mod-$3$ cap, Hadamard bound, and stabilizers**:
   `archMin`, `archMinVecs`, `archMin_pow_le_discr_mul_det`, `archMin_le_dim_mul_discr_rpow`,
   `archMin_stdArchMetric`, `ncard_archMinVecs_le_three_pow`, `normSq_det_mul_le_prod`, and
   `archStab` finiteness and Minkowski torsion bounds.

## Main declarations

* `IsArchMetric`, `archTraceEval`, `archCongruence`, `archDetProd`, `archDetProd_archCongruence`.
* `vecCoordEquiv`, `traceGramMat`, `intQuadEval_traceGramMat`, `posDef_traceGramMat`,
  `det_traceGramMat`, `traceGramMat_archCongruence`.
* `archMin`, `archMinVecs`, `archMin_pow_le_discr_mul_det`, `archMin_le_dim_mul_discr_rpow`,
  `archMin_stdArchMetric`, `ncard_archMinVecs_le_three_pow`, `normSq_det_mul_le_prod`,
  `archStab`, `finite_archStab`, `natCard_archStab_le_three_pow`.
-/

public section

noncomputable section

open Finset Function Matrix Module NumberField
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
open scoped BigOperators ComplexOrder Matrix NumberField

namespace PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone

universe u

/-! ### 1. Archimedean Hermitian Metrics and $\mathrm{GL}_N(\mathcal{O}_F)$ Congruence -/

/-- An archimedean matrix family $H : (F \hookrightarrow \mathbb{C}) \to M_N(\mathbb{C})$ is a
positive-definite conjugate-invariant **archimedean Hermitian metric** (`IsArchMetric F N H`) when
every fiber $H_\sigma$ is positive definite and $H_{\bar{\sigma}} = \overline{H_\sigma}$ across
complex-conjugate embeddings. -/
@[expose]
def IsArchMetric (F : Type u) [Field F] (N : ℕ)
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ σ : F →+* ℂ, (H σ).PosDef) ∧
    ∀ σ : F →+* ℂ, H (ComplexEmbedding.conjugate σ) = (H σ).map star

/-- Unfolding characterization of `IsArchMetric`. -/
theorem isArchMetric_iff (F : Type u) [Field F] (N : ℕ)
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    IsArchMetric F N H ↔
      (∀ σ : F →+* ℂ, (H σ).PosDef) ∧
        ∀ σ : F →+* ℂ, H (ComplexEmbedding.conjugate σ) = (H σ).map star :=
  Iff.rfl

/-- Standard identity archimedean metric $H_\sigma = I_N$ at every embedding $\sigma$. -/
@[expose]
def stdArchMetric (F : Type u) [Field F] (N : ℕ) :
    (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ :=
  fun _ ↦ 1

/-- Rank-$2$ hexagonal archimedean metric $H_\sigma = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$
at every embedding $\sigma$. -/
@[expose]
def hexArchMetric (F : Type u) [Field F] :
    (F →+* ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ ↦ Matrix.of ![![(2 : ℂ), 1], ![1, 2]]

/-- Zero archimedean family witnessing failure of `IsArchMetric` for $1 \le N$. -/
@[expose]
def zeroArchMetric (F : Type u) [Field F] (N : ℕ) :
    (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ :=
  fun _ ↦ 0

/-- Ground positive witness: `stdArchMetric F N` satisfies `IsArchMetric F N`. -/
theorem isArchMetric_stdArchMetric (F : Type u) [Field F] (N : ℕ) :
    IsArchMetric F N (stdArchMetric F N) := by
  refine ⟨fun _ ↦ Matrix.PosDef.one, fun _ ↦ ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [stdArchMetric]
  · simp [stdArchMetric, Matrix.one_apply_ne hij]

/-- Second ground positive witness: `hexArchMetric F` satisfies `IsArchMetric F 2`. -/
theorem isArchMetric_hexArchMetric (F : Type u) [Field F] :
    IsArchMetric F 2 (hexArchMetric F) := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), 1], ![1, 2]]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.IsHermitian, ← Matrix.ext_iff]
      intro i j
      rw [conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [hexArchMetric]
    · have hval : star x ⬝ᵥ (M₀ *ᵥ x) =
          ((Complex.normSq (x 0) + Complex.normSq (x 1) +
            Complex.normSq (x 0 + x 1) : ℝ) : ℂ) := by
        simp only [M₀, dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
          cons_val_zero, cons_val_one, Pi.star_apply, Complex.star_def, Complex.ext_iff,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
        exact ⟨by ring, by ring⟩
      change (0 : ℂ) < star x ⬝ᵥ (M₀ *ᵥ x)
      rw [hval, Complex.lt_def]
      refine ⟨?_, by simp⟩
      simp only [Complex.zero_re, Complex.ofReal_re]
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun h1 ↦
          hx ((funext_iff.trans Fin.forall_fin_two).mpr ⟨hx0, h1⟩)
        have hp1 : 0 < Complex.normSq (x 1) := Complex.normSq_pos.mpr hx1
        linarith [Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 0 + x 1)]
      · have hp0 : 0 < Complex.normSq (x 0) := Complex.normSq_pos.mpr hx0
        linarith [Complex.normSq_nonneg (x 1), Complex.normSq_nonneg (x 0 + x 1)]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hexArchMetric, map_ofNat]

/-- Ground negative witness: `zeroArchMetric F N` fails `IsArchMetric F N` for every $1 \le N$. -/
theorem not_isArchMetric_zeroArchMetric (F : Type u) [Field F] [NumberField F]
    {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsArchMetric F N (zeroArchMetric F N) := by
  intro h
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  let i₀ : Fin N := ⟨0, hN⟩
  let e : Fin N → ℂ := Pi.single i₀ (1 : ℂ)
  have he_ne : e ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e] using congrFun h0 i₀)
  have hpos := (h.1 σ₀).dotProduct_mulVec_pos he_ne
  simp [zeroArchMetric] at hpos

/-- Real-valued **archimedean Hermitian trace quadratic form**
$\mathrm{Tr}_{F/\mathbb{Q}}(v^* H v) = \sum_{\sigma : F \hookrightarrow \mathbb{C}}
\mathrm{Re}(\overline{\sigma(v)} \cdot H_\sigma \sigma(v))$ on `Fin N → 𝓞 F`. -/
@[expose]
def archTraceEval (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → 𝓞 F) : ℝ :=
  ∑ σ : F →+* ℂ,
    (star (fun i ↦ σ (algebraMap (𝓞 F) F (v i))) ⬝ᵥ
      (H σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F) F (v i)))).re

/-- Right congruence action $(g^\sigma)^* H_\sigma g^\sigma$ of $g \in \mathrm{GL}_N(\mathcal{O}_F)$
on an archimedean Hermitian family $H$. -/
@[expose]
def archCongruence (F : Type u) [Field F] {N : ℕ} (g : GL (Fin N) (𝓞 F))
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ :=
  fun σ ↦
    (g.val.map (σ.comp (algebraMap (𝓞 F) F)))ᴴ * H σ *
      (g.val.map (σ.comp (algebraMap (𝓞 F) F)))

/-- Product of archimedean fiber determinants
$\prod_{\sigma : F \hookrightarrow \mathbb{C}} \mathrm{Re}(\det H_\sigma) \in \mathbb{R}$. -/
@[expose]
def archDetProd (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∏ σ : F →+* ℂ, ((H σ).det).re

/-- Evaluation of `archTraceEval` at zero vanishes. -/
@[scoped simp]
theorem archTraceEval_zero (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    archTraceEval F H 0 = 0 := by
  unfold archTraceEval
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have h0 : (fun i : Fin N ↦ σ (algebraMap (𝓞 F) F ((0 : Fin N → 𝓞 F) i))) = 0 := by
    ext i
    simp
  rw [h0]
  simp

/-- Even symmetry `archTraceEval F H (-v) = archTraceEval F H v`. -/
@[scoped simp]
theorem archTraceEval_neg (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → 𝓞 F) :
    archTraceEval F H (-v) = archTraceEval F H v := by
  unfold archTraceEval
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hneg : (fun i : Fin N ↦ σ (algebraMap (𝓞 F) F ((-v) i))) =
      -fun i : Fin N ↦ σ (algebraMap (𝓞 F) F (v i)) := by
    ext i
    simp
  rw [hneg, star_neg, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

private theorem complex_quad_nonneg_and_im_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosDef) (w : Fin N → ℂ) :
    0 ≤ (star w ⬝ᵥ (A *ᵥ w)).re ∧ (star w ⬝ᵥ (A *ᵥ w)).im = 0 := by
  by_cases hw : w = 0
  · subst hw
    simp
  · have hpos : (0 : ℂ) < star w ⬝ᵥ (A *ᵥ w) := hA.dotProduct_mulVec_pos hw
    rw [Complex.lt_def] at hpos
    exact ⟨hpos.1.le, hpos.2.symm⟩

/-- Every single embedding term of `archTraceEval` is nonnegative and bounded above by the full
sum `archTraceEval F H v`. -/
theorem single_re_le_archTraceEval (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H)
    (σ : F →+* ℂ) (v : Fin N → 𝓞 F) :
    0 ≤ (star (fun i ↦ σ (algebraMap (𝓞 F) F (v i))) ⬝ᵥ
        (H σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F) F (v i)))).re ∧
      (star (fun i ↦ σ (algebraMap (𝓞 F) F (v i))) ⬝ᵥ
        (H σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F) F (v i)))).re ≤ archTraceEval F H v := by
  have hnn : ∀ τ : F →+* ℂ,
      0 ≤ (star (fun i ↦ τ (algebraMap (𝓞 F) F (v i))) ⬝ᵥ
        (H τ *ᵥ fun i ↦ τ (algebraMap (𝓞 F) F (v i)))).re :=
    fun τ ↦ (complex_quad_nonneg_and_im_zero (hH.1 τ) _).1
  exact ⟨hnn σ, Finset.single_le_sum (fun τ _ ↦ hnn τ) (Finset.mem_univ σ)⟩

/-- Strict positivity of `archTraceEval F H v` for every nonzero $v \in \mathcal{O}_F^N$. -/
theorem archTraceEval_pos_of_ne_zero (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H)
    {v : Fin N → 𝓞 F} (hv : v ≠ 0) :
    0 < archTraceEval F H v := by
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hjF : algebraMap (𝓞 F) F (v j) ≠ 0 := by
    simpa using hj
  have hw_ne : (fun i : Fin N ↦ σ₀ (algebraMap (𝓞 F) F (v i))) ≠ 0 := by
    intro h0
    have hzj : σ₀ (algebraMap (𝓞 F) F (v j)) = σ₀ 0 := by
      simpa using congrFun h0 j
    exact hjF (RingHom.injective σ₀ hzj)
  have hpos_c : (0 : ℂ) < star (fun i ↦ σ₀ (algebraMap (𝓞 F) F (v i))) ⬝ᵥ
      (H σ₀ *ᵥ fun i ↦ σ₀ (algebraMap (𝓞 F) F (v i))) :=
    (hH.1 σ₀).dotProduct_mulVec_pos hw_ne
  have hpos_re : 0 < (star (fun i ↦ σ₀ (algebraMap (𝓞 F) F (v i))) ⬝ᵥ
      (H σ₀ *ᵥ fun i ↦ σ₀ (algebraMap (𝓞 F) F (v i)))).re :=
    (Complex.lt_def.mp hpos_c).1
  exact lt_of_lt_of_le hpos_re (single_re_le_archTraceEval F hH σ₀ v).2

/-- Identity action of `1 : GL (Fin N) (𝓞 F)` under `archCongruence`. -/
@[scoped simp]
theorem archCongruence_one (F : Type u) [Field F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    archCongruence F 1 H = H := by
  ext σ i j
  simp [archCongruence]

/-- Right-action composition law `archCongruence F (g₁ * g₂) H =
archCongruence F g₂ (archCongruence F g₁ H)`. -/
theorem archCongruence_mul (F : Type u) [Field F] {N : ℕ}
    (g₁ g₂ : GL (Fin N) (𝓞 F)) (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    archCongruence F (g₁ * g₂) H = archCongruence F g₂ (archCongruence F g₁ H) := by
  funext σ
  let φ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
  have hmap : ((g₁ * g₂).val.map φ) = (g₁.val.map φ) * (g₂.val.map φ) := by
    have hm := (φ.mapMatrix).map_mul g₁.val g₂.val
    rw [← Units.val_mul] at hm
    exact hm
  change ((g₁ * g₂).val.map φ)ᴴ * H σ * ((g₁ * g₂).val.map φ) =
    (g₂.val.map φ)ᴴ * ((g₁.val.map φ)ᴴ * H σ * (g₁.val.map φ)) * (g₂.val.map φ)
  rw [hmap, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Equivariance of `archTraceEval` under `archCongruence`. -/
theorem archTraceEval_archCongruence (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → 𝓞 F) :
    archTraceEval F (archCongruence F g H) v = archTraceEval F H (g.val *ᵥ v) := by
  unfold archTraceEval archCongruence
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let φ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
  have hgv : (fun i : Fin N ↦ σ (algebraMap (𝓞 F) F ((g.val *ᵥ v) i))) =
      (g.val.map φ) *ᵥ (fun j : Fin N ↦ σ (algebraMap (𝓞 F) F (v j))) := by
    ext i
    simp [φ, mulVec, dotProduct]
  rw [hgv, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_conjTranspose, star_star]

/-- Preservation of `IsArchMetric` under right congruence by `GL (Fin N) (𝓞 F)`. -/
theorem isArchMetric_archCongruence (F : Type u) [Field F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (hH : IsArchMetric F N H) :
    IsArchMetric F N (archCongruence F g H) := by
  refine ⟨fun σ ↦ ?_, fun σ ↦ ?_⟩
  · let φ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
    have hinv : (g⁻¹.val.map φ) * (g.val.map φ) = 1 := by
      have hm := (φ.mapMatrix).map_mul g⁻¹.val g.val
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, map_one] at hm
      exact hm.symm
    have hinj : Function.Injective (g.val.map φ).mulVec := fun x y hxy ↦ by
      calc x = ((g⁻¹.val.map φ) * (g.val.map φ)) *ᵥ x := by rw [hinv, one_mulVec]
        _ = (g⁻¹.val.map φ) *ᵥ ((g.val.map φ) *ᵥ y) := by rw [← mulVec_mulVec, hxy]
        _ = y := by rw [mulVec_mulVec, hinv, one_mulVec]
    exact (hH.1 σ).conjTranspose_mul_mul_same hinj
  · let φ₁ : 𝓞 F →+* ℂ := (ComplexEmbedding.conjugate σ).comp (algebraMap (𝓞 F) F)
    let φ₀ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
    have hmap_star : g.val.map φ₁ = (g.val.map φ₀).map star := by
      ext i j
      simp [φ₁, φ₀, ComplexEmbedding.conjugate_coe_eq]
    have hconj_star : ((g.val.map φ₀).map star)ᴴ = ((g.val.map φ₀)ᴴ).map star := by
      ext i j
      simp [conjTranspose_apply]
    change (g.val.map φ₁)ᴴ * H (ComplexEmbedding.conjugate σ) * (g.val.map φ₁) =
      ((g.val.map φ₀)ᴴ * H σ * (g.val.map φ₀)).map star
    rw [hmap_star, hconj_star, hH.2 σ]
    ext i j
    simp [Matrix.mul_apply]

private theorem star_mul_self_eq_normSq (z : ℂ) :
    star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]

private theorem prod_embeddings_eq_norm (F : Type u) [Field F] [NumberField F] (x : F) :
    (∏ σ : F →+* ℂ, σ x) = algebraMap ℚ ℂ (Algebra.norm ℚ x) := by
  have hcomp := Equiv.prod_comp (RingHom.equivRatAlgHom F ℂ) (fun f : F →ₐ[ℚ] ℂ ↦ f x)
  exact hcomp.trans (Algebra.norm_eq_prod_embeddings ℚ ℂ x).symm

private theorem posDef_complex_det_re_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosDef) :
    0 < (A.det).re ∧ ((A.det).re : ℂ) = A.det := by
  have hdet := hA.1.det_eq_prod_eigenvalues
  have hcast : ((∏ i : Fin N, hA.1.eigenvalues i : ℝ) : ℂ) = A.det :=
    (Complex.ofReal_prod Finset.univ hA.1.eigenvalues).trans hdet.symm
  have hre : (A.det).re = ∏ i : Fin N, hA.1.eigenvalues i := by
    rw [← hcast, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i
  · rw [hre]
    exact hcast

/-- Strict positivity of `archDetProd F H` for every `IsArchMetric F N H`. -/
theorem archDetProd_pos (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) :
    0 < archDetProd F H :=
  Finset.prod_pos fun σ _ ↦ (posDef_complex_det_re_pos (hH.1 σ)).1

/-- **Global Unit-Determinant Invariance**: `archDetProd F (archCongruence F g H) = archDetProd F H`
for every $g \in \mathrm{GL}_N(\mathcal{O}_F)$ and archimedean metric $H$. -/
theorem archDetProd_archCongruence (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (hH : IsArchMetric F N H) :
    archDetProd F (archCongruence F g H) = archDetProd F H := by
  unfold archDetProd archCongruence
  have hterm : ∀ σ : F →+* ℂ,
      (((g.val.map (σ.comp (algebraMap (𝓞 F) F)))ᴴ * H σ *
        (g.val.map (σ.comp (algebraMap (𝓞 F) F)))).det).re =
      Complex.normSq (σ (algebraMap (𝓞 F) F g.val.det)) * ((H σ).det).re := by
    intro σ
    let φ : 𝓞 F →+* ℂ := σ.comp (algebraMap (𝓞 F) F)
    have hdet_map : (g.val.map φ).det = σ (algebraMap (𝓞 F) F g.val.det) := by
      have hm : g.val.map φ = φ.mapMatrix g.val := Matrix.ext fun _ _ ↦ rfl
      rw [hm, ← RingHom.map_det]
      rfl
    have hH_real := (posDef_complex_det_re_pos (hH.1 σ)).2
    have hmul_c : ((g.val.map φ)ᴴ * H σ * (g.val.map φ)).det =
        ((Complex.normSq (σ (algebraMap (𝓞 F) F g.val.det)) * ((H σ).det).re : ℝ) : ℂ) := by
      conv_lhs => rw [det_mul, det_mul, det_conjTranspose, hdet_map, ← hH_real]
      have hrearr : star (σ (algebraMap (𝓞 F) F g.val.det)) * (((H σ).det).re : ℂ) *
          σ (algebraMap (𝓞 F) F g.val.det) =
          (star (σ (algebraMap (𝓞 F) F g.val.det)) * σ (algebraMap (𝓞 F) F g.val.det)) *
            (((H σ).det).re : ℂ) := by ring
      rw [hrearr, star_mul_self_eq_normSq, Complex.ofReal_mul]
    rw [hmul_c, Complex.ofReal_re]
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hprod_one : (∏ σ : F →+* ℂ, Complex.normSq (σ (algebraMap (𝓞 F) F g.val.det))) = 1 := by
    rw [← map_prod Complex.normSq, prod_embeddings_eq_norm F (algebraMap (𝓞 F) F g.val.det)]
    have hunit : IsUnit g.val.det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.isUnit g.det
    have hnorm_unit : IsUnit (Algebra.norm ℤ g.val.det) := hunit.map (Algebra.norm ℤ)
    have habs_one : (Algebra.norm ℤ g.val.det) * (Algebra.norm ℤ g.val.det) = 1 := by
      rcases Int.isUnit_iff.mp hnorm_unit with h1 | h1 <;> simp [h1]
    have hcoe_norm : Algebra.norm ℚ (algebraMap (𝓞 F) F g.val.det) =
        ((Algebra.norm ℤ g.val.det : ℤ) : ℚ) :=
      (Algebra.coe_norm_int g.val.det).symm
    rw [hcoe_norm]
    have hcast_c : (algebraMap ℚ ℂ ((Algebra.norm ℤ g.val.det : ℤ) : ℚ)) =
        ((Algebra.norm ℤ g.val.det : ℤ) : ℂ) := by simp
    rw [hcast_c, Complex.normSq_intCast]
    exact_mod_cast habs_one
  rw [hprod_one, one_mul]

/-! ### 2. Restriction-of-Scalars Real Gram Matrix and Discriminant Determinant Formula -/

/-- Coordinate $\mathbb{Z}$-linear equivalence `(Fin N → 𝓞 F) ≃ₗ[ℤ] (Fin ([F : ℚ] * N) → ℤ)`
with respect to `vecBasis F N`. -/
@[expose]
def vecCoordEquiv (F : Type u) [Field F] [NumberField F] (N : ℕ) :
    (Fin N → 𝓞 F) ≃ₗ[ℤ] (Fin (Module.finrank ℚ F * N) → ℤ) :=
  (vecBasis F N).repr.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin (Module.finrank ℚ F * N)))

/-- Evaluation of `vecCoordEquiv F N` agrees with `(vecBasis F N).repr`. -/
@[scoped simp]
theorem vecCoordEquiv_apply (F : Type u) [Field F] [NumberField F] (N : ℕ)
    (v : Fin N → 𝓞 F) (α : Fin (Module.finrank ℚ F * N)) :
    vecCoordEquiv F N v α = (vecBasis F N).repr v α :=
  rfl

/-- Real symmetric restriction-of-scalars Gram matrix
$\mathrm{traceGramMat}(F, H) \in M_{[F:\mathbb{Q}] N}(\mathbb{R})$ representing `archTraceEval F H`
in the coordinate equivalence `vecCoordEquiv F N`. -/
@[expose]
def traceGramMat (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (Module.finrank ℚ F * N)) (Fin (Module.finrank ℚ F * N)) ℝ :=
  Matrix.of fun α β ↦
    let ki := finProdFinEquiv.symm α
    let lj := finProdFinEquiv.symm β
    (∑ σ : F →+* ℂ,
      star (σ (algebraMap (𝓞 F) F (intBasis F ki.1))) * H σ ki.2 lj.2 *
        σ (algebraMap (𝓞 F) F (intBasis F lj.1))).re

private def complexGramMat (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (Module.finrank ℚ F * N)) (Fin (Module.finrank ℚ F * N)) ℂ :=
  Matrix.of fun α β ↦
    let ki := finProdFinEquiv.symm α
    let lj := finProdFinEquiv.symm β
    ∑ σ : F →+* ℂ,
      star (σ (algebraMap (𝓞 F) F (intBasis F ki.1))) * H σ ki.2 lj.2 *
        σ (algebraMap (𝓞 F) F (intBasis F lj.1))

private theorem conjugate_involutive_nf (F : Type u) [Field F] :
    Function.Involutive (ComplexEmbedding.conjugate (K := F)) := fun σ ↦
  RingHom.ext fun x ↦ by
    rw [ComplexEmbedding.conjugate_coe_eq, ComplexEmbedding.conjugate_coe_eq]
    exact Complex.conj_conj (σ x)

private theorem complexGramMat_star_eq (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H)
    (α β : Fin (Module.finrank ℚ F * N)) :
    star (complexGramMat F H α β) = complexGramMat F H α β := by
  let ki := finProdFinEquiv.symm α
  let lj := finProdFinEquiv.symm β
  let e : (F →+* ℂ) ≃ (F →+* ℂ) :=
    Equiv.ofBijective ComplexEmbedding.conjugate
      (Function.Involutive.bijective (conjugate_involutive_nf F))
  change star (∑ σ : F →+* ℂ,
    star (σ (algebraMap (𝓞 F) F (intBasis F ki.1))) * H σ ki.2 lj.2 *
      σ (algebraMap (𝓞 F) F (intBasis F lj.1))) =
    ∑ σ : F →+* ℂ,
      star (σ (algebraMap (𝓞 F) F (intBasis F ki.1))) * H σ ki.2 lj.2 *
        σ (algebraMap (𝓞 F) F (intBasis F lj.1))
  have hterm : ∀ σ : F →+* ℂ,
      star (star (σ (algebraMap (𝓞 F) F (intBasis F ki.1))) * H σ ki.2 lj.2 *
        σ (algebraMap (𝓞 F) F (intBasis F lj.1))) =
      star ((e σ) (algebraMap (𝓞 F) F (intBasis F ki.1))) * H (e σ) ki.2 lj.2 *
        (e σ) (algebraMap (𝓞 F) F (intBasis F lj.1)) := by
    intro σ
    have hHe : H (e σ) ki.2 lj.2 = star (H σ ki.2 lj.2) := by
      simpa [e] using congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M ki.2 lj.2) (hH.2 σ)
    have he_ki : (e σ) (algebraMap (𝓞 F) F (intBasis F ki.1)) =
        star (σ (algebraMap (𝓞 F) F (intBasis F ki.1))) :=
      ComplexEmbedding.conjugate_coe_eq σ _
    have he_lj : (e σ) (algebraMap (𝓞 F) F (intBasis F lj.1)) =
        star (σ (algebraMap (𝓞 F) F (intBasis F lj.1))) :=
      ComplexEmbedding.conjugate_coe_eq σ _
    rw [hHe, he_ki, he_lj, star_star]
    simp only [star_mul', star_star]
  have hsum_star : star (∑ σ : F →+* ℂ,
      star (σ (algebraMap (𝓞 F) F (intBasis F ki.1))) * H σ ki.2 lj.2 *
        σ (algebraMap (𝓞 F) F (intBasis F lj.1))) =
      ∑ σ : F →+* ℂ,
        star (star (σ (algebraMap (𝓞 F) F (intBasis F ki.1))) * H σ ki.2 lj.2 *
          σ (algebraMap (𝓞 F) F (intBasis F lj.1))) := by
    simp only [Complex.star_def, map_sum]
  rw [hsum_star, Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  exact Equiv.sum_comp e fun τ : F →+* ℂ ↦
    star (τ (algebraMap (𝓞 F) F (intBasis F ki.1))) * H τ ki.2 lj.2 *
      τ (algebraMap (𝓞 F) F (intBasis F lj.1))

private theorem complexGramMat_eq_ofReal_traceGramMat (F : Type u) [Field F] [NumberField F]
    {N : ℕ} {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) :
    complexGramMat F H = (traceGramMat F H).map Complex.ofRealHom := by
  ext α β
  have hst := complexGramMat_star_eq F hH α β
  have him : (complexGramMat F H α β).im = 0 := Complex.conj_eq_iff_im.mp hst
  apply Complex.ext
  · simp [complexGramMat, traceGramMat]
  · simpa using him

private theorem vecBasis_apply_eq (F : Type u) [Field F] [NumberField F] (N : ℕ)
    (k : Fin (Module.finrank ℚ F)) (i : Fin N) :
    vecBasis F N (finProdFinEquiv (k, i)) = Pi.single i (intBasis F k) := by
  change ((Pi.basis fun _ : Fin N ↦ intBasis F).reindex
    ((Equiv.sigmaEquivProd (Fin N) (Fin (Module.finrank ℚ F))).trans
      ((Equiv.prodComm (Fin N) (Fin (Module.finrank ℚ F))).trans finProdFinEquiv)))
        (finProdFinEquiv (k, i)) = Pi.single i (intBasis F k)
  simp

private theorem repr_coord_sum (F : Type u) [Field F] [NumberField F] (N : ℕ)
    (v : Fin N → 𝓞 F) (i : Fin N) :
    v i = ∑ k : Fin (Module.finrank ℚ F),
      (vecCoordEquiv F N v (finProdFinEquiv (k, i))) • intBasis F k := by
  have hv := (vecBasis F N).sum_repr v
  have hvi := congrFun hv i
  rw [Finset.sum_apply] at hvi
  refine hvi.symm.trans ?_
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [vecBasis_apply_eq]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  · intro j _ hji
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Pi.single_eq_of_ne hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Exact quadratic compatibility: `intQuadEval (traceGramMat F H) (vecCoordEquiv F N v) =
archTraceEval F H v` for every $v \in \mathcal{O}_F^N$. -/
@[scoped simp]
theorem intQuadEval_traceGramMat (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → 𝓞 F) :
    intQuadEval (traceGramMat F H) (vecCoordEquiv F N v) = archTraceEval F H v := by
  let z : Fin (Module.finrank ℚ F * N) → ℤ := vecCoordEquiv F N v
  have hlhs : intQuadEval (traceGramMat F H) z =
      (∑ α : Fin (Module.finrank ℚ F * N), ∑ β : Fin (Module.finrank ℚ F * N),
        (z α : ℂ) * complexGramMat F H α β * (z β : ℂ)).re := by
    change (fun α ↦ (z α : ℝ)) ⬝ᵥ (traceGramMat F H *ᵥ fun β ↦ (z β : ℝ)) = _
    simp only [dotProduct, mulVec, traceGramMat, complexGramMat, Matrix.of_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    set c : ℂ := ∑ σ : F →+* ℂ,
      star (σ (algebraMap (𝓞 F) F (intBasis F (finProdFinEquiv.symm α).1))) *
        H σ (finProdFinEquiv.symm α).2 (finProdFinEquiv.symm β).2 *
        σ (algebraMap (𝓞 F) F (intBasis F (finProdFinEquiv.symm β).1))
    have hzα : (z α : ℂ) = ((z α : ℝ) : ℂ) := by norm_cast
    have hzβ : (z β : ℂ) = ((z β : ℝ) : ℂ) := by norm_cast
    rw [hzα, hzβ, mul_assoc, Complex.re_ofReal_mul, mul_comm c, Complex.re_ofReal_mul]
    ring
  rw [hlhs]
  unfold archTraceEval
  rw [← Complex.re_sum]
  congr 1
  have hexpand_v : ∀ (σ : F →+* ℂ) (i : Fin N), σ (algebraMap (𝓞 F) F (v i)) =
      ∑ k : Fin (Module.finrank ℚ F),
        (z (finProdFinEquiv (k, i)) : ℂ) * σ (algebraMap (𝓞 F) F (intBasis F k)) := by
    intro σ i
    conv_lhs => rw [repr_coord_sum F N v i]
    simp [z, map_sum, zsmul_eq_mul]
  calc (∑ α : Fin (Module.finrank ℚ F * N), ∑ β : Fin (Module.finrank ℚ F * N),
        (z α : ℂ) * complexGramMat F H α β * (z β : ℂ))
      = ∑ σ : F →+* ℂ, ∑ α : Fin (Module.finrank ℚ F * N), ∑ β : Fin (Module.finrank ℚ F * N),
          (z α : ℂ) * (star (σ (algebraMap (𝓞 F) F (intBasis F (finProdFinEquiv.symm α).1))) *
            H σ (finProdFinEquiv.symm α).2 (finProdFinEquiv.symm β).2 *
            σ (algebraMap (𝓞 F) F (intBasis F (finProdFinEquiv.symm β).1))) * (z β : ℂ) := by
        simp only [complexGramMat, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        conv_lhs =>
          arg 2
          ext α
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ σ : F →+* ℂ,
          star (fun i ↦ σ (algebraMap (𝓞 F) F (v i))) ⬝ᵥ
            (H σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F) F (v i))) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp_rw [Equiv.symm_apply_apply]
        conv_lhs =>
          arg 2
          ext k₁
          arg 2
          ext i
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp_rw [Equiv.symm_apply_apply]
        simp only [dotProduct, mulVec, Pi.star_apply, hexpand_v σ, Complex.star_def, map_sum,
          map_mul, map_intCast, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs =>
          arg 2
          ext k₁
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        ring

/-- Symmetry of `traceGramMat F H` for every `IsArchMetric F N H`. -/
theorem isSymm_traceGramMat (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) :
    (traceGramMat F H).IsSymm := by
  ext α β
  rw [transpose_apply]
  have hherm : (complexGramMat F H)ᴴ = complexGramMat F H := by
    ext a b
    let ki := finProdFinEquiv.symm b
    let lj := finProdFinEquiv.symm a
    change star (∑ σ : F →+* ℂ,
      star (σ (algebraMap (𝓞 F) F (intBasis F ki.1))) * H σ ki.2 lj.2 *
        σ (algebraMap (𝓞 F) F (intBasis F lj.1))) =
      ∑ σ : F →+* ℂ,
        star (σ (algebraMap (𝓞 F) F (intBasis F lj.1))) * H σ lj.2 ki.2 *
          σ (algebraMap (𝓞 F) F (intBasis F ki.1))
    simp only [Complex.star_def, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hHσ : star (H σ ki.2 lj.2) = H σ lj.2 ki.2 := by
      simpa [conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M lj.2 ki.2) (hH.1 σ).1
    rw [← Complex.star_def]
    simp only [star_mul', hHσ, Complex.star_def, Complex.conj_conj]
    ring
  have hab := congrArg (fun M : Matrix _ _ ℂ ↦ (M α β).re) hherm
  have hst := complexGramMat_star_eq F hH β α
  change (complexGramMat F H β α).re = (complexGramMat F H α β).re
  have hconj : ((complexGramMat F H)ᴴ α β).re = (complexGramMat F H β α).re := by
    rw [conjTranspose_apply, hst]
  exact hconj.symm.trans hab

private def embEquiv (F : Type u) [Field F] [NumberField F] :
    Fin (Module.finrank ℚ F) ≃ (F →+* ℂ) :=
  (Fintype.equivFinOfCardEq (NumberField.Embeddings.card F ℂ)).symm

private def embSingleMat (F : Type u) [Field F] [NumberField F] :
    Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℂ :=
  Matrix.of fun s k ↦ (embEquiv F s) (algebraMap (𝓞 F) F (intBasis F k))

private theorem normSq_det_embSingleMat (F : Type u) [Field F] [NumberField F] :
    Complex.normSq (embSingleMat F).det = ((NumberField.discr F).natAbs : ℝ) ∧
      (embSingleMat F).det ≠ 0 := by
  let eAlg : Fin (Module.finrank ℚ F) ≃ (F →ₐ[ℚ] ℂ) :=
    (embEquiv F).trans (RingHom.equivRatAlgHom F ℂ)
  let eIdx : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin (Module.finrank ℚ F) :=
    Fintype.equivFinOfCardEq
      ((Module.finrank_eq_card_basis (RingOfIntegers.basis F)).symm.trans
        (RingOfIntegers.rank F))
  let bRat : Module.Basis (Fin (Module.finrank ℚ F)) ℚ F :=
    (NumberField.integralBasis F).reindex eIdx
  have hbRat_apply : ∀ k : Fin (Module.finrank ℚ F),
      bRat k = algebraMap (𝓞 F) F (intBasis F k) := by
    intro k
    change (NumberField.integralBasis F).reindex eIdx k =
      algebraMap (𝓞 F) F ((RingOfIntegers.basis F).reindex eIdx k)
    simp [NumberField.integralBasis_apply]
  have hmat_eq : embSingleMat F =
      (Algebra.embeddingsMatrixReindex ℚ ℂ bRat eAlg)ᵀ := by
    ext s k
    simp [embSingleMat, eAlg, hbRat_apply, Algebra.embeddingsMatrixReindex]
  have hsq : (embSingleMat F).det ^ 2 = ((NumberField.discr F : ℤ) : ℂ) := by
    rw [hmat_eq, det_transpose,
      ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bRat eAlg]
    have hdiscr_rat : Algebra.discr ℚ bRat = (NumberField.discr F : ℚ) := by
      rw [NumberField.coe_discr]
      simp [bRat, Algebra.discr_reindex]
    rw [hdiscr_rat]
    simp
  have hne : (embSingleMat F).det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq
    have hdiscr_z : NumberField.discr F = 0 := by exact_mod_cast hsq.symm
    exact NumberField.discr_ne_zero F hdiscr_z
  have hns : Complex.normSq (embSingleMat F).det = ((NumberField.discr F).natAbs : ℝ) := by
    rw [Complex.normSq_eq_norm_sq, ← norm_pow, hsq, Complex.norm_intCast,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact ⟨hns, hne⟩

private def embBlockMat (F : Type u) [Field F] [NumberField F] (N : ℕ) :
    Matrix (Fin (Module.finrank ℚ F * N)) (Fin (Module.finrank ℚ F * N)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.blockDiagonal (fun _ : Fin N ↦ embSingleMat F))

private def metricBlockMat (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (Module.finrank ℚ F * N)) (Fin (Module.finrank ℚ F * N)) ℂ :=
  Matrix.reindex ((Equiv.prodComm (Fin N) (Fin (Module.finrank ℚ F))).trans finProdFinEquiv)
    ((Equiv.prodComm (Fin N) (Fin (Module.finrank ℚ F))).trans finProdFinEquiv)
    (Matrix.blockDiagonal (fun s : Fin (Module.finrank ℚ F) ↦ H (embEquiv F s)))

private theorem complexGramMat_eq_block_prod (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    complexGramMat F H =
      (embBlockMat F N)ᴴ * metricBlockMat F H * embBlockMat F N := by
  ext α β
  rcases finProdFinEquiv.surjective α with ⟨⟨k₁, i₁⟩, rfl⟩
  rcases finProdFinEquiv.surjective β with ⟨⟨k₂, i₂⟩, rfl⟩
  rw [Matrix.mul_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  conv_lhs =>
    dsimp [complexGramMat]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Equiv.sum_comp (embEquiv F)]
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).symm
  rw [Finset.sum_eq_single i₂]
  · have heb2 : embBlockMat F N (finProdFinEquiv (s, i₂)) (finProdFinEquiv (k₂, i₂)) =
        embSingleMat F s k₂ := by
      simp [embBlockMat, blockDiagonal_apply]
    rw [heb2, Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single i₁]
      · have heb1 : (embBlockMat F N)ᴴ (finProdFinEquiv (k₁, i₁)) (finProdFinEquiv (s, i₁)) =
            star (embSingleMat F s k₁) := by
          simp [conjTranspose_apply, embBlockMat, blockDiagonal_apply]
        have hmb : metricBlockMat F H (finProdFinEquiv (s, i₁)) (finProdFinEquiv (s, i₂)) =
            H (embEquiv F s) i₁ i₂ := by
          simp [metricBlockMat, blockDiagonal_apply]
        rw [heb1, hmb]
        simp [embSingleMat]
      · intro i' _ hi'
        have heb0 : (embBlockMat F N)ᴴ (finProdFinEquiv (k₁, i₁))
            (finProdFinEquiv (s, i')) = 0 := by
          simp [conjTranspose_apply, embBlockMat, blockDiagonal_apply, hi']
        rw [heb0, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i₁) hi
    · intro s' _ hs'
      have hsum0 : (∑ j : Fin N,
          (embBlockMat F N)ᴴ (finProdFinEquiv (k₁, i₁)) (finProdFinEquiv (s', j)) *
            metricBlockMat F H (finProdFinEquiv (s', j)) (finProdFinEquiv (s, i₂))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hmb0 : metricBlockMat F H (finProdFinEquiv (s', j)) (finProdFinEquiv (s, i₂)) = 0 := by
          simp [metricBlockMat, blockDiagonal_apply, hs']
        rw [hmb0, mul_zero]
      rw [hsum0]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  · intro j' _ hj'
    have heb0 : embBlockMat F N (finProdFinEquiv (s, j')) (finProdFinEquiv (k₂, i₂)) = 0 := by
      simp [embBlockMat, blockDiagonal_apply, hj']
    rw [heb0, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ i₂) hj

/-- Positive definiteness of `traceGramMat F H` for every `IsArchMetric F N H`. -/
theorem posDef_traceGramMat (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) :
    (traceGramMat F H).PosDef := by
  have hsymm : (traceGramMat F H).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_traceGramMat F hH
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  let xc : Fin (Module.finrank ℚ F * N) → ℂ := fun α ↦ (x α : ℂ)
  have hxc_ne : xc ≠ 0 := by
    intro h0
    apply hx
    ext α
    exact Complex.ofReal_eq_zero.mp (congrFun h0 α)
  have hemb_det : (embBlockMat F N).det ≠ 0 := by
    rw [embBlockMat, det_reindex_self, det_blockDiagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact pow_ne_zero N (normSq_det_embSingleMat F).2
  let y : Fin (Module.finrank ℚ F * N) → ℂ := embBlockMat F N *ᵥ xc
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hli := linearIndependent_cols_of_det_ne_zero hemb_det
    have hcomb : ∑ α, xc α • (embBlockMat F N).col α = 0 := by
      ext β
      simpa [y, mulVec, dotProduct, mul_comm] using congrFun hy0 β
    exact hxc_ne (funext fun α ↦ linearIndependent_iff'.mp hli Finset.univ xc hcomb α
      (Finset.mem_univ α))
  have hval_eq : ((star x ⬝ᵥ (traceGramMat F H *ᵥ x) : ℝ) : ℂ) =
      star y ⬝ᵥ (metricBlockMat F H *ᵥ y) := by
    have hmap := complexGramMat_eq_ofReal_traceGramMat F hH
    have hdot : ((star x ⬝ᵥ (traceGramMat F H *ᵥ x) : ℝ) : ℂ) =
        star xc ⬝ᵥ (complexGramMat F H *ᵥ xc) := by
      simp [xc, hmap, dotProduct, mulVec, star_trivial, Finset.mul_sum]
    rw [hdot, complexGramMat_eq_block_prod F H, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  obtain ⟨γ, hγ⟩ := Function.ne_iff.mp hy_ne
  rcases finProdFinEquiv.surjective γ with ⟨⟨s₀, i₀⟩, rfl⟩
  let w : Fin (Module.finrank ℚ F) → Fin N → ℂ :=
    fun s i ↦ y (finProdFinEquiv (s, i))
  have hsum_w : star y ⬝ᵥ (metricBlockMat F H *ᵥ y) =
      ∑ s : Fin (Module.finrank ℚ F),
        star (w s) ⬝ᵥ (H (embEquiv F s) *ᵥ w s) := by
    simp only [dotProduct, mulVec]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · simp only [w, Pi.star_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmb : metricBlockMat F H (finProdFinEquiv (s, i)) (finProdFinEquiv (s, j)) =
          H (embEquiv F s) i j := by
        simp [metricBlockMat, blockDiagonal_apply]
      rw [hmb]
    · intro t _ hts
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hmb0 : metricBlockMat F H (finProdFinEquiv (s, i)) (finProdFinEquiv (t, j)) = 0 := by
        simp [metricBlockMat, blockDiagonal_apply, hts.symm]
      rw [hmb0, zero_mul]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  have hre_eq := congrArg Complex.re hval_eq
  rw [Complex.ofReal_re, hsum_w, Complex.re_sum] at hre_eq
  rw [hre_eq]
  have hws_ne : w s₀ ≠ 0 := by
    intro h0
    exact hγ (congrFun h0 i₀)
  have hpos_s₀ : 0 < (star (w s₀) ⬝ᵥ (H (embEquiv F s₀) *ᵥ w s₀)).re :=
    (Complex.lt_def.mp ((hH.1 (embEquiv F s₀)).dotProduct_mulVec_pos hws_ne)).1
  exact lt_of_lt_of_le hpos_s₀
    (Finset.single_le_sum
      (fun s _ ↦ (complex_quad_nonneg_and_im_zero (hH.1 (embEquiv F s)) (w s)).1)
      (Finset.mem_univ s₀))

/-- **Exact Discriminant-Determinant Formula**: for every archimedean Hermitian metric $H$,
$\det(\mathrm{traceGramMat}(F, H)) = |D_F|^N \prod_{\sigma : F \hookrightarrow \mathbb{C}}
\mathrm{Re}(\det H_\sigma)$. -/
theorem det_traceGramMat (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) :
    (traceGramMat F H).det =
      ((NumberField.discr F).natAbs : ℝ) ^ N * archDetProd F H := by
  have hmap := complexGramMat_eq_ofReal_traceGramMat F hH
  have hdet_cast : (((traceGramMat F H).det : ℝ) : ℂ) = (complexGramMat F H).det := by
    have hm : (traceGramMat F H).map Complex.ofRealHom =
        Complex.ofRealHom.mapMatrix (traceGramMat F H) := Matrix.ext fun _ _ ↦ rfl
    rw [hmap, hm, ← RingHom.map_det]
    rfl
  rw [complexGramMat_eq_block_prod F H, det_mul, det_mul, det_conjTranspose] at hdet_cast
  have hemb_det : (embBlockMat F N).det = (embSingleMat F).det ^ N := by
    rw [embBlockMat, det_reindex_self, det_blockDiagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hmet_det : (metricBlockMat F H).det = ((archDetProd F H : ℝ) : ℂ) := by
    rw [metricBlockMat, det_reindex_self, det_blockDiagonal]
    unfold archDetProd
    rw [← Equiv.prod_comp (embEquiv F), Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    exact (posDef_complex_det_re_pos (hH.1 (embEquiv F s))).2.symm
  rw [hemb_det, hmet_det] at hdet_cast
  have hnorm_pow : star ((embSingleMat F).det ^ N) * ((archDetProd F H : ℝ) : ℂ) *
      (embSingleMat F).det ^ N =
      ((((Complex.normSq (embSingleMat F).det) ^ N * archDetProd F H : ℝ)) : ℂ) := by
    rw [star_pow]
    have hrearr : (star (embSingleMat F).det) ^ N * ((archDetProd F H : ℝ) : ℂ) *
        (embSingleMat F).det ^ N =
        (star (embSingleMat F).det * (embSingleMat F).det) ^ N * ((archDetProd F H : ℝ) : ℂ) := by
      rw [mul_pow]
      ring
    rw [hrearr, star_mul_self_eq_normSq, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hnorm_pow, (normSq_det_embSingleMat F).1] at hdet_cast
  exact Complex.ofReal_injective hdet_cast

private theorem symm_eq_of_intQuadEval_eq {M : ℕ} {Q₁ Q₂ : Matrix (Fin M) (Fin M) ℝ}
    (h₁ : Q₁.IsSymm) (h₂ : Q₂.IsSymm)
    (heq : ∀ z : Fin M → ℤ, intQuadEval Q₁ z = intQuadEval Q₂ z) :
    Q₁ = Q₂ := by
  ext i j
  have hdiag : ∀ k : Fin M, Q₁ k k = Q₂ k k := by
    intro k
    simpa using heq (Pi.single k 1)
  by_cases hij : i = j
  · subst hij
    exact hdiag i
  · have hpol : ∀ Q : Matrix (Fin M) (Fin M) ℝ, Q.IsSymm →
        intQuadEval Q ((Pi.single i (1 : ℤ) : Fin M → ℤ) + (Pi.single j (1 : ℤ) : Fin M → ℤ)) =
          Q i i + Q j j + 2 * Q i j := by
      intro Q hQ
      let z_ij : Fin M → ℤ :=
        (Pi.single i (1 : ℤ) : Fin M → ℤ) + (Pi.single j (1 : ℤ) : Fin M → ℤ)
      have hcast : (fun k : Fin M ↦ (z_ij k : ℝ)) =
          (Pi.single i (1 : ℝ) : Fin M → ℝ) + (Pi.single j (1 : ℝ) : Fin M → ℝ) := by
        ext k
        simp only [z_ij, Pi.add_apply, Int.cast_add]
        by_cases hki : k = i
        · subst hki
          simp [Pi.single_eq_of_ne hij]
        · by_cases hkj : k = j
          · subst hkj
            simp [Pi.single_eq_of_ne (Ne.symm hij)]
          · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
      change (fun k : Fin M ↦ (z_ij k : ℝ)) ⬝ᵥ (Q *ᵥ fun k : Fin M ↦ (z_ij k : ℝ)) = _
      rw [hcast, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply]
      have hsym : Q j i = Q i j := by
        simpa [transpose_apply] using congrArg (fun A : Matrix (Fin M) (Fin M) ℝ ↦ A i j) hQ
      linarith
    have hsum := heq ((Pi.single i (1 : ℤ) : Fin M → ℤ) + (Pi.single j (1 : ℤ) : Fin M → ℤ))
    rw [hpol Q₁ h₁, hpol Q₂ h₂, hdiag i, hdiag j] at hsum
    linarith

/-- Compatibility between `archCongruence F g H` and integer matrix congruence via `intRestrictHom`:
`traceGramMat F (archCongruence F g H) =
intCongruence (traceGramMat F H) (intRestrictHom F N g).val`. -/
theorem traceGramMat_archCongruence (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (hH : IsArchMetric F N H) :
    traceGramMat F (archCongruence F g H) =
      intCongruence (traceGramMat F H) (intRestrictHom F N g).val := by
  have h₁ : (traceGramMat F (archCongruence F g H)).IsSymm :=
    isSymm_traceGramMat F (isArchMetric_archCongruence F g hH)
  have h₂ : (intCongruence (traceGramMat F H) (intRestrictHom F N g).val).IsSymm := by
    let G_R := ((intRestrictHom F N g).val).map (Int.cast : ℤ → ℝ)
    change (G_Rᵀ * traceGramMat F H * G_R)ᵀ = G_Rᵀ * traceGramMat F H * G_R
    rw [transpose_mul, transpose_mul, transpose_transpose, (isSymm_traceGramMat F hH).eq,
      Matrix.mul_assoc]
  refine symm_eq_of_intQuadEval_eq h₁ h₂ fun z ↦ ?_
  let v : Fin N → 𝓞 F := (vecCoordEquiv F N).symm z
  have hz : vecCoordEquiv F N v = z := (vecCoordEquiv F N).apply_symm_apply z
  have hmul_repr : (intRestrictHom F N g).val *ᵥ z = vecCoordEquiv F N (g.val *ᵥ v) := by
    have htoMat := LinearMap.toMatrix_mulVec_repr (vecBasis F N) (vecBasis F N)
      (g.val.mulVecLin.restrictScalars ℤ) v
    rw [← hz]
    exact htoMat
  rw [← hz, intQuadEval_traceGramMat, archTraceEval_archCongruence, hz, intQuadEval_intCongruence,
    hmul_repr, intQuadEval_traceGramMat]

/-! ### 3. Hermite–Minkowski Minimum Bound, Voronoï Mod-$3$ Cap, Hadamard, and Stabilizers -/

/-- Positive nonzero lattice minimum
$\mu_{\mathcal{O}_F}(H) = \min_{0 \ne v \in \mathcal{O}_F^N} \mathrm{archTraceEval}(F, H, v)$. -/
@[expose]
def archMin (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  arithMin (traceGramMat F H)

/-- Set of nonzero minimal $\mathcal{O}_F$-lattice vectors attaining `archMin F H`. -/
@[expose]
def archMinVecs (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) : Set (Fin N → 𝓞 F) :=
  {v : Fin N → 𝓞 F | v ≠ 0 ∧ archTraceEval F H v = archMin F H}

/-- Membership characterization for `archMinVecs F H`. -/
@[scoped simp]
theorem mem_archMinVecs_iff (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → 𝓞 F) :
    v ∈ archMinVecs F H ↔ v ≠ 0 ∧ archTraceEval F H v = archMin F H :=
  Iff.rfl

/-- Bijection between `archMinVecs F H` and `minimalVecs (traceGramMat F H)` via
`vecCoordEquiv F N`. -/
@[expose]
def archMinVecsEquiv (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) :
    archMinVecs F H ≃ minimalVecs (traceGramMat F H) where
  toFun v := ⟨vecCoordEquiv F N v.1, by
    change IsMinimalVec (traceGramMat F H) (vecCoordEquiv F N v.1)
    rw [isMinimalVec_iff, intQuadEval_traceGramMat]
    exact ⟨fun h0 ↦ v.2.1 ((vecCoordEquiv F N).map_eq_zero_iff.mp h0), v.2.2⟩⟩
  invFun z := ⟨(vecCoordEquiv F N).symm z.1, by
    obtain ⟨hz0, hzeq⟩ := (isMinimalVec_iff _ _).mp z.2
    refine ⟨fun hv0 ↦ hz0 (by rw [← (vecCoordEquiv F N).apply_symm_apply z.1, hv0, map_zero]), ?_⟩
    rw [← intQuadEval_traceGramMat, (vecCoordEquiv F N).apply_symm_apply]
    exact hzeq⟩
  left_inv v := Subtype.ext ((vecCoordEquiv F N).symm_apply_apply v.1)
  right_inv z := Subtype.ext ((vecCoordEquiv F N).apply_symm_apply z.1)

/-- Positivity of `archMin F H`, nonemptiness, and finiteness of `archMinVecs F H` for $1 \le N$. -/
theorem archMin_pos_and_finite (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N)
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) :
    0 < archMin F H ∧ (archMinVecs F H).Nonempty ∧ (archMinVecs F H).Finite := by
  have hm : 1 ≤ Module.finrank ℚ F * N := Nat.mul_pos Module.finrank_pos hN
  obtain ⟨hpos, ⟨z₀, hz₀⟩, hfin⟩ := arithMin_pos_and_nonempty hm (posDef_traceGramMat F hH)
  have _ : Finite (minimalVecs (traceGramMat F H)) := hfin.to_subtype
  have _ : Finite (archMinVecs F H) := Finite.of_equiv _ (archMinVecsEquiv F H).symm
  let v₀ := (archMinVecsEquiv F H).symm ⟨z₀, hz₀⟩
  exact ⟨hpos, ⟨v₀.1, v₀.2⟩, Set.toFinite (archMinVecs F H)⟩

/-- Lower-bound property `archMin F H ≤ archTraceEval F H v` for every nonzero
$v \in \mathcal{O}_F^N$. -/
theorem archMin_le_archTraceEval (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H)
    {v : Fin N → 𝓞 F} (hv : v ≠ 0) :
    archMin F H ≤ archTraceEval F H v := by
  rw [archMin, ← intQuadEval_traceGramMat]
  exact arithMin_le_intQuadEval (posDef_traceGramMat F hH).posSemidef
    fun h0 ↦ hv ((vecCoordEquiv F N).map_eq_zero_iff.mp h0)

/-- Invariance of `archMin F H` under `GL (Fin N) (𝓞 F)` congruence. -/
@[scoped simp]
theorem archMin_archCongruence (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (hH : IsArchMetric F N H) :
    archMin F (archCongruence F g H) = archMin F H := by
  rw [archMin, traceGramMat_archCongruence F g hH]
  have hunit : IsUnit (intRestrictHom F N g).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.isUnit (intRestrictHom F N g).det
  exact arithMin_intCongruence_unit (traceGramMat F H) hunit

/-- Equivariance of minimal vectors: `v ∈ archMinVecs F (archCongruence F g H) ↔
g.val *ᵥ v ∈ archMinVecs F H`. -/
theorem mem_archMinVecs_archCongruence_iff (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (hH : IsArchMetric F N H) (v : Fin N → 𝓞 F) :
    v ∈ archMinVecs F (archCongruence F g H) ↔ g.val *ᵥ v ∈ archMinVecs F H := by
  rw [mem_archMinVecs_iff, mem_archMinVecs_iff, archTraceEval_archCongruence,
    archMin_archCongruence F g hH]
  refine and_congr_left' ⟨fun hv h0 ↦ hv ?_, fun hgv h0 ↦ hgv (by simp [h0])⟩
  calc v = (g⁻¹.val * g.val) *ᵥ v := by simp
    _ = g⁻¹.val *ᵥ (g.val *ᵥ v) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h0, mulVec_zero]

/-- **Hermite–Minkowski Number-Field Lattice Minimum Power Inequality**: for every $1 \le N$ and
archimedean Hermitian metric $H$,
$\mu_{\mathcal{O}_F}(H)^{d N} \le (d N)^{d N} |D_F|^N \prod_\sigma \mathrm{Re}(\det H_\sigma)$
where $d = [F : \mathbb{Q}]$. -/
theorem archMin_pow_le_discr_mul_det (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) :
    (archMin F H) ^ (Module.finrank ℚ F * N) ≤
      ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ (Module.finrank ℚ F * N) *
        (((NumberField.discr F).natAbs : ℝ) ^ N * archDetProd F H) := by
  let m : ℕ := Module.finrank ℚ F * N
  have hm : 1 ≤ m := Nat.mul_pos Module.finrank_pos hN
  have hpos_Q := posDef_traceGramMat F hH
  have hle := arithMin_le_dim_mul_det_rpow hm hpos_Q
  have hmin_nn : 0 ≤ archMin F H := (archMin_pos_and_finite F hN hH).1.le
  have hp := pow_le_pow_left₀ hmin_nn hle m
  rw [mul_pow, ← Real.rpow_natCast (_ ^ _) m, ← Real.rpow_mul hpos_Q.det_pos.le] at hp
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hexp1 : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel hm_ne
  rw [hexp1, Real.rpow_one, det_traceGramMat F hH] at hp
  exact hp

/-- **Hermite–Minkowski Number-Field Root-Discriminant Bound**: for every $1 \le N$ and
archimedean Hermitian metric $H$, $\mu_{\mathcal{O}_F}(H) \le
(d N) |D_F|^{1/d} (\prod_\sigma \mathrm{Re}(\det H_\sigma))^{1/(d N)}$. -/
theorem archMin_le_dim_mul_discr_rpow (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) :
    archMin F H ≤
      ((Module.finrank ℚ F * N : ℕ) : ℝ) *
        ((NumberField.discr F).natAbs : ℝ) ^ ((1 : ℝ) / (Module.finrank ℚ F : ℝ)) *
        (archDetProd F H) ^ ((1 : ℝ) / ((Module.finrank ℚ F * N : ℕ) : ℝ)) := by
  let d : ℕ := Module.finrank ℚ F
  let m : ℕ := d * N
  have hm : 1 ≤ m := Nat.mul_pos Module.finrank_pos hN
  have hpos_Q := posDef_traceGramMat F hH
  have hle := arithMin_le_dim_mul_det_rpow hm hpos_Q
  rw [det_traceGramMat F hH] at hle
  have hd_nn : (0 : ℝ) ≤ ((NumberField.discr F).natAbs : ℝ) := Nat.cast_nonneg _
  have hdet_nn : 0 ≤ archDetProd F H := (archDetProd_pos F hH).le
  rw [Real.mul_rpow (pow_nonneg hd_nn N) hdet_nn, ← Real.rpow_natCast _ N,
    ← Real.rpow_mul hd_nn] at hle
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt Module.finrank_pos)
  have hfrac : (N : ℝ) * ((1 : ℝ) / ((d * N : ℕ) : ℝ)) = (1 : ℝ) / (d : ℝ) := by
    push_cast
    field_simp [hN_ne, hd_ne]
  rw [hfrac, ← mul_assoc] at hle
  exact hle

/-- Exact minimum and standard basis minimal vectors for `stdArchMetric F N` ($1 \le N$):
$\mu_{\mathcal{O}_F}(I_N) = [F : \mathbb{Q}]$ and every standard basis vector $e_j$ belongs to
`archMinVecs F (stdArchMetric F N)`. -/
theorem archMin_stdArchMetric (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    archMin F (stdArchMetric F N) = (Module.finrank ℚ F : ℝ) ∧
      ∀ j : Fin N, (Pi.single j (1 : 𝓞 F) : Fin N → 𝓞 F) ∈ archMinVecs F (stdArchMetric F N) := by
  have hstd := isArchMetric_stdArchMetric F N
  let ej : Fin N → (Fin N → 𝓞 F) := fun j ↦ Pi.single j (1 : 𝓞 F)
  have heval_ej : ∀ j : Fin N,
      archTraceEval F (stdArchMetric F N) (ej j) = (Module.finrank ℚ F : ℝ) := by
    intro j
    unfold archTraceEval stdArchMetric
    have hterm : ∀ σ : F →+* ℂ,
        (star (fun i : Fin N ↦ σ (algebraMap (𝓞 F) F (ej j i))) ⬝ᵥ
          ((1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ
            fun i : Fin N ↦ σ (algebraMap (𝓞 F) F (ej j i)))).re = 1 := by
      intro σ
      rw [one_mulVec, dotProduct, Finset.sum_eq_single j]
      · simp [ej]
      · intro i _ hij
        simp [ej, Pi.single_eq_of_ne hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card F ℂ]
    simp
  have hej_ne : ∀ j : Fin N, ej j ≠ 0 := fun j h0 ↦
    (one_ne_zero : (1 : 𝓞 F) ≠ 0) (by simpa [ej] using congrFun h0 j)
  have hmin_eq : archMin F (stdArchMetric F N) = (Module.finrank ℚ F : ℝ) := by
    apply le_antisymm
    · let j₀ : Fin N := ⟨0, hN⟩
      simpa [heval_ej j₀] using archMin_le_archTraceEval F hstd (hej_ne j₀)
    · obtain ⟨_, ⟨v₀, hv₀⟩, _⟩ := archMin_pos_and_finite F hN hstd
      rw [← hv₀.2]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv₀.1
      have hsingle_le : (∑ σ : F →+* ℂ, Complex.normSq (σ (algebraMap (𝓞 F) F (v₀ j)))) ≤
          archTraceEval F (stdArchMetric F N) v₀ := by
        unfold archTraceEval stdArchMetric
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [one_mulVec, dotProduct, Complex.re_sum]
        have hsq : ∀ i : Fin N,
            (star (σ (algebraMap (𝓞 F) F (v₀ i))) * σ (algebraMap (𝓞 F) F (v₀ i))).re =
              Complex.normSq (σ (algebraMap (𝓞 F) F (v₀ i))) := fun i ↦ by
          rw [star_mul_self_eq_normSq, Complex.ofReal_re]
        simp_rw [Pi.star_apply, hsq]
        exact Finset.single_le_sum
          (f := fun i ↦ Complex.normSq (σ (algebraMap (𝓞 F) F (v₀ i))))
          (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j)
      have hamgm : (Module.finrank ℚ F : ℝ) ≤
          ∑ σ : F →+* ℂ, Complex.normSq (σ (algebraMap (𝓞 F) F (v₀ j))) := by
        let d : ℕ := Module.finrank ℚ F
        have hd_pos_nat : 0 < d := Module.finrank_pos
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
        let w : (F →+* ℂ) → ℝ := fun _ ↦ (1 : ℝ) / (d : ℝ)
        let z : (F →+* ℂ) → ℝ := fun σ ↦ Complex.normSq (σ (algebraMap (𝓞 F) F (v₀ j)))
        have hw_nn : ∀ σ ∈ (Finset.univ : Finset (F →+* ℂ)), 0 ≤ w σ := fun _ _ ↦ by positivity
        have hw_sum : ∑ σ ∈ (Finset.univ : Finset (F →+* ℂ)), w σ = 1 := by
          simp [w, NumberField.Embeddings.card F ℂ, d, mul_inv_cancel₀ hd_pos.ne']
        have hz_nn : ∀ σ ∈ (Finset.univ : Finset (F →+* ℂ)), 0 ≤ z σ :=
          fun _ _ ↦ Complex.normSq_nonneg _
        have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum hz_nn
        have hprod_ge : (1 : ℝ) ≤ ∏ σ : F →+* ℂ, z σ ^ ((1 : ℝ) / (d : ℝ)) := by
          have hprod_z : (1 : ℝ) ≤ ∏ σ : F →+* ℂ, z σ := by
            dsimp [z]
            rw [← map_prod Complex.normSq,
              prod_embeddings_eq_norm F (algebraMap (𝓞 F) F (v₀ j))]
            have hcoe_norm : Algebra.norm ℚ (algebraMap (𝓞 F) F (v₀ j)) =
                ((Algebra.norm ℤ (v₀ j) : ℤ) : ℚ) :=
              (Algebra.coe_norm_int (v₀ j)).symm
            rw [hcoe_norm]
            have hcast_c : (algebraMap ℚ ℂ ((Algebra.norm ℤ (v₀ j) : ℤ) : ℚ)) =
                ((Algebra.norm ℤ (v₀ j) : ℤ) : ℂ) := by simp
            rw [hcast_c, Complex.normSq_intCast]
            have hnz : Algebra.norm ℤ (v₀ j) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hj
            have habs : 1 ≤ (Algebra.norm ℤ (v₀ j)) * (Algebra.norm ℤ (v₀ j)) := by
              nlinarith [Int.one_le_abs hnz, sq_abs (Algebra.norm ℤ (v₀ j))]
            exact_mod_cast habs
          have hpow_eq : (∏ σ : F →+* ℂ, z σ ^ ((1 : ℝ) / (d : ℝ))) ^ d =
              ∏ σ : F →+* ℂ, z σ := by
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun σ hσ ↦ ?_
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hz_nn σ hσ),
              one_div_mul_cancel hd_pos.ne', Real.rpow_one]
          by_contra hlt
          have hlt' : (∏ σ : F →+* ℂ, z σ ^ ((1 : ℝ) / (d : ℝ))) < 1 := lt_of_not_ge hlt
          have hpow_lt : (∏ σ : F →+* ℂ, z σ ^ ((1 : ℝ) / (d : ℝ))) ^ d < 1 ^ d :=
            pow_lt_pow_left₀ hlt'
              (Finset.prod_nonneg fun σ hσ ↦ Real.rpow_nonneg (hz_nn σ hσ) _)
              hd_pos_nat.ne'
          rw [hpow_eq, one_pow] at hpow_lt
          linarith
        have hle_avg : (1 : ℝ) ≤ ∑ σ : F →+* ℂ, ((1 : ℝ) / (d : ℝ)) * z σ :=
          hprod_ge.trans hgm
        rw [← Finset.mul_sum] at hle_avg
        have hmul := mul_le_mul_of_nonneg_left hle_avg hd_pos.le
        rwa [mul_one, ← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul] at hmul
      exact hamgm.trans hsingle_le
  exact ⟨hmin_eq, fun j ↦ ⟨hej_ne j, (heval_ej j).trans hmin_eq.symm⟩⟩

/-- **Voronoï Mod-$3$ Minimal-Vector Cardinality Theorem**: for every positive-definite real matrix
$Q \in M_M(\mathbb{R})$ ($1 \le M$), mod-$3$ reduction is injective on `minimalVecs Q`, so
`#(minimalVecs Q) ≤ 3^M`. -/
theorem ncard_minimalVecs_le_three_pow {M : ℕ} (hM : 1 ≤ M)
    {Q : Matrix (Fin M) (Fin M) ℝ} (hQ : Q.PosDef) :
    (minimalVecs Q).ncard ≤ 3 ^ M := by
  obtain ⟨hmin_pos, _, hfin⟩ := arithMin_pos_and_nonempty hM hQ
  have _ : Finite (minimalVecs Q) := hfin.to_subtype
  let modThree : minimalVecs Q → (Fin M → ZMod 3) := fun x i ↦ (x.1 i : ZMod 3)
  have hinj : Function.Injective modThree := by
    intro x y hxy
    by_contra hne
    have hvec_ne : x.1 ≠ y.1 := fun hv ↦ hne (Subtype.ext hv)
    have hdvd : ∀ i : Fin M, (3 : ℤ) ∣ (x.1 i - y.1 i) := by
      intro i
      have hi : ((x.1 i - y.1 i : ℤ) : ZMod 3) = 0 := by
        rw [Int.cast_sub, sub_eq_zero]
        exact congrFun hxy i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hi
    let w : Fin M → ℤ := fun i ↦ (x.1 i - y.1 i) / 3
    have hmul_w : (3 : ℤ) • w = x.1 - y.1 := by
      ext i
      exact Int.mul_ediv_cancel' (hdvd i)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h0 : x.1 - y.1 = 0 := by rw [← hmul_w, hw0, smul_zero]
      exact hvec_ne (sub_eq_zero.mp h0)
    have h9 : 9 * arithMin Q ≤ intQuadEval Q (x.1 - y.1) := by
      have hw_ge := arithMin_le_intQuadEval hQ.posSemidef hw_ne
      have hscale := intQuadEval_zsmul Q 3 w
      rw [hmul_w] at hscale
      norm_num at hscale
      linarith
    have hpar : intQuadEval Q (x.1 - y.1) + intQuadEval Q (x.1 + y.1) =
        2 * intQuadEval Q x.1 + 2 * intQuadEval Q y.1 := by
      let u : Fin M → ℝ := fun i ↦ (x.1 i : ℝ)
      let v : Fin M → ℝ := fun i ↦ (y.1 i : ℝ)
      have hsub : (fun i : Fin M ↦ ((x.1 - y.1) i : ℝ)) = u - v := funext fun _ ↦ by simp [u, v]
      have hadd : (fun i : Fin M ↦ ((x.1 + y.1) i : ℝ)) = u + v := funext fun _ ↦ by simp [u, v]
      change (fun i ↦ ((x.1 - y.1) i : ℝ)) ⬝ᵥ (Q *ᵥ fun i ↦ ((x.1 - y.1) i : ℝ)) +
        (fun i ↦ ((x.1 + y.1) i : ℝ)) ⬝ᵥ (Q *ᵥ fun i ↦ ((x.1 + y.1) i : ℝ)) =
          2 * (u ⬝ᵥ (Q *ᵥ u)) + 2 * (v ⬝ᵥ (Q *ᵥ v))
      rw [hsub, hadd, mulVec_sub, mulVec_add, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        add_dotProduct, dotProduct_add, dotProduct_add]
      linarith
    have hplus_nn : 0 ≤ intQuadEval Q (x.1 + y.1) :=
      hQ.posSemidef.dotProduct_mulVec_nonneg _
    have hx_eq : intQuadEval Q x.1 = arithMin Q := x.2.2
    have hy_eq : intQuadEval Q y.1 = arithMin Q := y.2.2
    linarith
  rw [← Nat.card_coe_set_eq]
  calc Nat.card (minimalVecs Q)
      ≤ Nat.card (Fin M → ZMod 3) := Nat.card_le_card_of_injective modThree hinj
    _ = 3 ^ M := by
        rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every archimedean metric $H$ ($1 \le N$), `(archMinVecs F H).ncard ≤ 3 ^ ([F : ℚ] * N)`. -/
theorem ncard_archMinVecs_le_three_pow (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) :
    (archMinVecs F H).ncard ≤ 3 ^ (Module.finrank ℚ F * N) := by
  have hm : 1 ≤ Module.finrank ℚ F * N := Nat.mul_pos Module.finrank_pos hN
  rw [← Nat.card_coe_set_eq, Nat.card_congr (archMinVecsEquiv F H), Nat.card_coe_set_eq]
  exact ncard_minimalVecs_le_three_pow hm (posDef_traceGramMat F hH)

/-- **Complex Hermitian Hadamard Determinant Inequality**: for every positive-definite complex
Hermitian matrix $M_H \in M_N(\mathbb{C})$ and every $A \in M_N(\mathbb{C})$,
$|\det A|^2 \cdot \mathrm{Re}(\det M_H) \le \prod_{j < N} \mathrm{Re}(\overline{A_{\bullet, j}}
\cdot M_H A_{\bullet, j})$. -/
theorem normSq_det_mul_le_prod {N : ℕ} {M_H : Matrix (Fin N) (Fin N) ℂ} (hM : M_H.PosDef)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    Complex.normSq A.det * (M_H.det).re ≤
      ∏ j : Fin N, (star (A.col j) ⬝ᵥ (M_H *ᵥ A.col j)).re := by
  let S : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal (fun i ↦ ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ)) *
      star (hM.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hS_sq : Sᴴ * S = M_H := by
    dsimp [S]
    rw [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose]
    have hdiag_herm :
        (Matrix.diagonal (fun i ↦ ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ)))ᴴ =
          Matrix.diagonal (fun i ↦ ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · rw [conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm hij),
          Matrix.diagonal_apply_ne _ hij, star_zero]
    rw [hdiag_herm]
    have hdiag_mul :
        Matrix.diagonal (fun i ↦ ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ)) *
          Matrix.diagonal (fun i ↦ ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ)) =
        Matrix.diagonal (Complex.ofReal ∘ hM.1.eigenvalues) := by
      rw [diagonal_mul_diagonal]
      congr 1
      ext i
      dsimp
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_pos i).le]
    calc (hM.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
          Matrix.diagonal (fun i ↦ ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ)) *
          (Matrix.diagonal (fun i ↦ ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ)) *
            star (hM.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ))
        = (hM.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
            (Matrix.diagonal (fun i ↦ ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ)) *
              Matrix.diagonal (fun i ↦ ((Real.sqrt (hM.1.eigenvalues i) : ℝ) : ℂ))) *
            star (hM.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = M_H := by
          rw [hdiag_mul]
          symm
          simpa [Unitary.conjStarAlgAut_apply] using hM.1.spectral_theorem
  let w : Fin N → EuclideanSpace ℂ (Fin N) :=
    fun j ↦ WithLp.toLp 2 (fun i ↦ (S * A) i j)
  have hgram : Matrix.gram ℂ w = Aᴴ * M_H * A := by
    ext i j
    simp only [Matrix.gram_apply, w, EuclideanSpace.inner_eq_star_dotProduct]
    have hcol : ∀ k : Fin N, (fun a : Fin N ↦ (S * A) a k) = S *ᵥ A.col k :=
      fun k ↦ funext fun _ ↦ rfl
    rw [hcol i, hcol j, dotProduct_comm, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hS_sq]
    simp only [Matrix.mul_apply, dotProduct, conjTranspose_apply, col_apply, vecMul,
      Pi.star_apply, Finset.sum_mul]
  have hnorm_j : ∀ j : Fin N, ‖w j‖ ^ 2 = (star (A.col j) ⬝ᵥ (M_H *ᵥ A.col j)).re := by
    intro j
    have hinner : RCLike.re (@inner ℂ _ _ (w j) (w j)) = ‖w j‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← hinner, ← Matrix.gram_apply, hgram]
    have hjj : (Aᴴ * M_H * A) j j = star (A.col j) ⬝ᵥ (M_H *ᵥ A.col j) := by
      simp only [Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, col_apply,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hjj]
    rfl
  have hdet_re : RCLike.re (Matrix.gram ℂ w).det = Complex.normSq A.det * (M_H.det).re := by
    rw [hgram, det_mul, det_mul, det_conjTranspose]
    have hM_real := (posDef_complex_det_re_pos hM).2
    rw [← hM_real]
    have hrearr : star A.det * ((M_H.det).re : ℂ) * A.det =
        (star A.det * A.det) * ((M_H.det).re : ℂ) := by ring
    rw [hrearr, star_mul_self_eq_normSq, ← Complex.ofReal_mul]
    rfl
  have hhad := Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℂ) w
  rwa [hdet_re, Finset.prod_congr rfl fun j _ ↦ hnorm_j j] at hhad

/-- Arithmetic stabilizer subgroup $\{g \in \mathrm{GL}_N(\mathcal{O}_F) \mid
\mathrm{archCongruence}(F, g, H) = H\} \le \mathrm{GL}_N(\mathcal{O}_F)$. -/
@[expose]
def archStab (F : Type u) [Field F] {N : ℕ}
    (H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) : Subgroup (GL (Fin N) (𝓞 F)) where
  carrier := {g | archCongruence F g H = H}
  one_mem' := archCongruence_one F H
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change archCongruence F (g₁ * g₂) H = H
    rw [archCongruence_mul, h₁, h₂]
  inv_mem' {g} hg := by
    change archCongruence F g⁻¹ H = H
    have hmul := archCongruence_mul F g g⁻¹ H
    rw [mul_inv_cancel, archCongruence_one, hg] at hmul
    exact hmul.symm

/-- Unconditional finiteness of `archStab F H` for every `IsArchMetric F N H`. -/
theorem finite_archStab (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) :
    Finite (archStab F H) := by
  have _ : Finite (intStabilizer (traceGramMat F H)) :=
    (finite_intStabilizer (posDef_traceGramMat F hH)).to_subtype
  let f : archStab F H → intStabilizer (traceGramMat F H) := fun g ↦
    ⟨(intRestrictHom F N g.1).val, by
      change intCongruence (traceGramMat F H) (intRestrictHom F N g.1).val = traceGramMat F H
      rw [← traceGramMat_archCongruence F g.1 hH, g.2]⟩
  have hinj : Function.Injective f := fun g₁ g₂ heq ↦
    Subtype.ext (intRestrictHom_injective F N (Units.ext (congrArg Subtype.val heq)))
  exact Finite.of_injective f hinj

/-- Minkowski cardinality and prime-threshold bounds on `archStab F H`:
$|\mathrm{archStab}(F, H)| \le 3^{[F:\mathbb{Q}] N^2}$ and
$\gcd(\ell, |\mathrm{archStab}(F, H)|) = 1$ for all primes $\ell > [F:\mathbb{Q}] N + 1$. -/
theorem natCard_archStab_le_three_pow (F : Type u) [Field F] [NumberField F] {N : ℕ}
    {H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hH : IsArchMetric F N H) :
    Nat.card (archStab F H) ≤ 3 ^ (Module.finrank ℚ F * N ^ 2) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], Module.finrank ℚ F * N + 1 < ℓ →
        Nat.Coprime ℓ (Nat.card (archStab F H)) := by
  have _ : Finite (archStab F H) := finite_archStab F hH
  exact ⟨natCard_finiteSubgroup_le_three_pow F N (archStab F H),
    fun ℓ _ hgt ↦ coprime_natCard_finiteSubgroup_of_gt F hgt (archStab F H)⟩

end PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone

end
