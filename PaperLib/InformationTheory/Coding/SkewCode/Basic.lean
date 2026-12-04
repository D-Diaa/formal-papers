module

public import PaperLib.RingTheory.OreLocalization.SkewFractionField.Basic
public import PaperLib.RingTheory.OreLocalization.SkewFractionField.LaurentSeries
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Skew Convolutional Codes, Skew Trellis Codes, Free Distance, and Generator Matrices

This module develops the algebraic foundations of skew convolutional codes and skew trellis codes
over a division ring (or field) $F$ equipped with a ring automorphism $\theta : F \simeq+* F$.
Writing $\mathcal{R} = F[X; \theta]$ (`SkewPolynomialRing F θ`) and $\mathcal{Q} = F(X; \theta)$
(`SkewFractionField F θ`):

* A **skew convolutional $[n, k]$ code** is a left $\mathcal{Q}$-submodule
  `PaperLib.SkewConvCode F θ n :=`
  `Submodule (SkewFractionField F θ) (Fin n → SkewFractionField F θ)` of dimension $k$.
* A **skew trellis $[n, k]$ code** is a right $\mathcal{Q}$-submodule
  `PaperLib.SkewTrellisCode F θ n :=`
  `Submodule (SkewFractionField F θ)ᵐᵒᵖ (Fin n → SkewFractionField F θ)` of dimension $k$.
* Over $\mathcal{Q}$, every left or right submodule is free, any two bases have the same
  cardinality, and every $[n, k]$ code admits both a $k \times n$ generator matrix over
  $\mathcal{Q}$ and a $k \times n$ polynomial generator matrix over $\mathcal{R}$ obtained by
  clearing common left (respectively right) Ore denominators.
* When $\theta = \mathrm{id}_F$, $\mathcal{R}$ and $\mathcal{Q}$ are canonically isomorphic to
  $F[X]$ and $\mathrm{Frac}(F[X])$, recovering ordinary fixed convolutional codes.
* Over the skew Laurent series ring $\mathcal{L} = F((X; \theta))$, word Hamming weight and
  extended-natural free distance $d_f \in \mathbb{N}_\infty$ are defined, and any generator matrix
  admitting a skew-polynomial right inverse $G(D) R(D) = I_k$ is proved non-catastrophic.

## Main definitions

* `PaperLib.SkewConvCode`, `PaperLib.SkewTrellisCode`: left and right $\mathcal{Q}$-submodule code
  carriers.
* `PaperLib.SkewConvCode.wordWeight`, `PaperLib.SkewConvCode.freeDistance`,
  `PaperLib.SkewTrellisCode.freeDistance`: word Hamming weight and free distance in
  $\mathbb{N}_\infty$.
* `PaperLib.SkewConvCode.ofPolyMatrix`, `PaperLib.SkewConvCode.leftRowSpan`,
  `PaperLib.SkewConvCode.IsGeneratorMatrix`, `PaperLib.SkewTrellisCode.rightRowSpan`,
  `PaperLib.SkewTrellisCode.IsRightGeneratorMatrix`: generator matrix predicates and row spans.
* `PaperLib.SkewPolynomialRing.untwistedEquivPolynomial`,
  `PaperLib.SkewFractionField.untwistedEquivFractionRing`: canonical identification of the
  untwisted ($\theta = \mathrm{id}_F$) case with $F[X]$ and $\mathrm{Frac}(F[X])$.
* `PaperLib.SkewConvCode.IsCatastrophic`: catastrophic generator matrix predicate.

## Main results

* `PaperLib.SkewConvCode.instModuleFree`, `PaperLib.SkewConvCode.exists_fin_basis`,
  `PaperLib.SkewConvCode.basis_card_eq`, `PaperLib.SkewConvCode.finrank_le`,
  `PaperLib.SkewTrellisCode.instModuleFree`, `PaperLib.SkewTrellisCode.exists_fin_basis`,
  `PaperLib.SkewTrellisCode.basis_card_eq`, `PaperLib.SkewTrellisCode.finrank_le`: freeness and
  dimension invariance.
* `PaperLib.SkewConvCode.ofCoeff_smul_mem`,
  `PaperLib.SkewTrellisCode.ofCoeff_smul_mem_of_center_fix`,
  `PaperLib.SkewTrellisCode.ofCoeff_smul_mem_of_fix`: left $F$-linearity of skew convolutional codes
  versus central/fixed-subfield $F^\theta$-linearity of skew trellis codes.
* `PaperLib.SkewConvCode.exists_wordWeight_eq_freeDistance`: attainment of free distance for
  nonzero skew convolutional codes.
* `PaperLib.SkewConvCode.exists_generatorMatrix`,
  `PaperLib.SkewConvCode.exists_polyGeneratorMatrix`,
  `PaperLib.SkewTrellisCode.exists_rightGeneratorMatrix`,
  `PaperLib.SkewTrellisCode.exists_rightPolyGeneratorMatrix`: existence of generator matrices and
  common-denominator polynomial generator matrices.
* `PaperLib.SkewConvCode.not_isCatastrophic_of_mul_ofPolyMatrix_eq_one`: polynomial right-inverse
  non-catastrophicity criterion.

## References

* D. Boucher and F. Ulmer, *Coding with skew polynomial rings* (2008), Journal of Symbolic
  Computation, doi:10.1016/j.jsc.2007.11.008.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes* (2003), Cambridge University
  Press, ISBN 978-0-521-78280-7.
* R. Lidl and H. Niederreiter, *Finite Fields* (2nd ed., 1996), Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, doi:10.1017/cbo9780511525926.
* O. Ore, *Theory of non-commutative polynomials* (1933), Annals of Mathematics **34**, 480–508,
  doi:10.2307/1968173.
* V. Sidorenko, W. Li, O. Günlü, and G. Kramer, *On Skew Convolutional and Trellis Codes* (2021),
  IEEE Information Theory Workshop (ITW), doi:10.1109/itw46852.2021.9457682.
-/

public section

open MulOpposite
open scoped nonZeroDivisors

namespace PaperLib

/-! ### Carriers, freeness, and scalar linearity -/

/-- A skew convolutional code of length $n$ over $(F, \theta)$ is a left
`SkewFractionField F θ`-submodule of `(Fin n → SkewFractionField F θ)`.
When `Module.finrank (SkewFractionField F θ) C = k`, $C$ is an $[n, k]$ skew convolutional
code. -/
abbrev SkewConvCode (F : Type*) [DivisionRing F] (θ : F ≃+* F) (n : ℕ) : Type _ :=
  Submodule (SkewFractionField F θ) (Fin n → SkewFractionField F θ)

/-- A skew trellis code of length $n$ over $(F, \theta)$ is a right
`SkewFractionField F θ`-submodule of `(Fin n → SkewFractionField F θ)`, realized as a left
submodule over `(SkewFractionField F θ)ᵐᵒᵖ`. -/
abbrev SkewTrellisCode (F : Type*) [DivisionRing F] (θ : F ≃+* F) (n : ℕ) : Type _ :=
  Submodule (SkewFractionField F θ)ᵐᵒᵖ (Fin n → SkewFractionField F θ)

end PaperLib

namespace PaperLib.SkewConvCode

section ModuleStructure

variable {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}

/-- Every left module over `SkewFractionField F θ` is free. -/
noncomputable instance instModuleFree (M : Type*) [AddCommGroup M]
    [Module (SkewFractionField F θ) M] :
    Module.Free (SkewFractionField F θ) M :=
  Module.Free.of_divisionRing (SkewFractionField F θ) M

/-- Every skew convolutional code $C \subseteq \mathcal{Q}^n$ is finite-dimensional over
$\mathcal{Q}$. -/
noncomputable instance instModuleFinite (C : SkewConvCode F θ n) :
    Module.Finite (SkewFractionField F θ) C :=
  Module.Finite.of_injective C.subtype Subtype.val_injective

/-- Every skew convolutional code $C \subseteq \mathcal{Q}^n$ is finite-dimensional over
$\mathcal{Q}$ with $\dim_{\mathcal{Q}}(C) \le n$. -/
theorem finrank_le (C : SkewConvCode F θ n) :
    Module.finrank (SkewFractionField F θ) C ≤ n := by
  have hle : Module.finrank (SkewFractionField F θ) C ≤
      Module.finrank (SkewFractionField F θ) (Fin n → SkewFractionField F θ) :=
    Submodule.finrank_le C
  simpa [Module.finrank_pi] using hle

/-- Every skew convolutional code $C$ admits a finite basis indexed by `Fin (finrank Q C)`. -/
theorem exists_fin_basis (C : SkewConvCode F θ n) :
    Nonempty (Module.Basis (Fin (Module.finrank (SkewFractionField F θ) C))
      (SkewFractionField F θ) C) :=
  ⟨Module.finBasis (SkewFractionField F θ) C⟩

/-- Any two bases of a module over `SkewFractionField F θ` have equipotent index sets. -/
theorem basis_card_eq {M : Type*} [AddCommGroup M] [Module (SkewFractionField F θ) M]
    {ι ι' : Type*} (b : Module.Basis ι (SkewFractionField F θ) M)
    (b' : Module.Basis ι' (SkewFractionField F θ) M) :
    Nonempty (ι ≃ ι') :=
  ⟨b.indexEquiv b'⟩

/-- Every skew convolutional code $C$ is closed under left scalar multiplication by constants
`SkewFractionField.ofCoeff a` ($a \in F$), hence is a left $F$-vector space. -/
theorem ofCoeff_smul_mem (C : SkewConvCode F θ n) (a : F)
    {v : Fin n → SkewFractionField F θ} (hv : v ∈ C) :
    (fun j ↦ SkewFractionField.ofCoeff a * v j) ∈ C :=
  C.smul_mem (SkewFractionField.ofCoeff a) hv

end ModuleStructure

end PaperLib.SkewConvCode

namespace PaperLib.SkewTrellisCode

section ModuleStructure

variable {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}

/-- Every right module over `SkewFractionField F θ` is free. -/
noncomputable instance instModuleFree (M : Type*) [AddCommGroup M]
    [Module (SkewFractionField F θ)ᵐᵒᵖ M] :
    Module.Free (SkewFractionField F θ)ᵐᵒᵖ M :=
  Module.Free.of_divisionRing (SkewFractionField F θ)ᵐᵒᵖ M

private noncomputable def rightPiBasis :
    Module.Basis (Fin n) (SkewFractionField F θ)ᵐᵒᵖ (Fin n → SkewFractionField F θ) := by
  refine Module.Basis.mk (v := fun i ↦ Pi.single i (1 : SkewFractionField F θ)) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro u hu i
    have hi := congrArg (fun x : Fin n → SkewFractionField F θ ↦ x i) hu
    simp only [Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply] at hi
    exact unop_injective (hi.trans MulOpposite.unop_zero.symm)
  · intro v _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i ↦ op (v i), ?_⟩
    ext j
    simp [MulOpposite.smul_eq_mul_unop, Pi.single_apply]

/-- The right $\mathcal{Q}$-module `Fin n → SkewFractionField F θ` is finite-dimensional. -/
noncomputable instance instModuleFinitePi :
    Module.Finite (SkewFractionField F θ)ᵐᵒᵖ (Fin n → SkewFractionField F θ) :=
  Module.Finite.of_basis (rightPiBasis (F := F) (θ := θ) (n := n))

/-- Every skew trellis code $C \subseteq \mathcal{Q}^n$ is finite-dimensional over
$\mathcal{Q}^{\mathrm{op}}$. -/
noncomputable instance instModuleFinite (C : SkewTrellisCode F θ n) :
    Module.Finite (SkewFractionField F θ)ᵐᵒᵖ C :=
  Module.Finite.of_injective C.subtype Subtype.val_injective

/-- Every skew trellis code $C \subseteq \mathcal{Q}^n$ has right $\mathcal{Q}$-dimension at most
$n$. -/
theorem finrank_le (C : SkewTrellisCode F θ n) :
    Module.finrank (SkewFractionField F θ)ᵐᵒᵖ C ≤ n := by
  have hpi : Module.finrank (SkewFractionField F θ)ᵐᵒᵖ (Fin n → SkewFractionField F θ) = n :=
    (Module.finrank_eq_card_basis (rightPiBasis (F := F) (θ := θ) (n := n))).trans
      (Fintype.card_fin n)
  exact (Submodule.finrank_le C).trans_eq hpi

/-- Every skew trellis code $C$ admits a finite right basis indexed by
`Fin (finrank Qᵐᵒᵖ C)`. -/
theorem exists_fin_basis (C : SkewTrellisCode F θ n) :
    Nonempty (Module.Basis (Fin (Module.finrank (SkewFractionField F θ)ᵐᵒᵖ C))
      (SkewFractionField F θ)ᵐᵒᵖ C) :=
  ⟨Module.finBasis (SkewFractionField F θ)ᵐᵒᵖ C⟩

/-- Any two bases of a right module over `SkewFractionField F θ` have equipotent index sets. -/
theorem basis_card_eq {M : Type*} [AddCommGroup M] [Module (SkewFractionField F θ)ᵐᵒᵖ M]
    {ι ι' : Type*} (b : Module.Basis ι (SkewFractionField F θ)ᵐᵒᵖ M)
    (b' : Module.Basis ι' (SkewFractionField F θ)ᵐᵒᵖ M) :
    Nonempty (ι ≃ ι') :=
  ⟨b.indexEquiv b'⟩

private lemma pow_apply_eq_self {R : Type*} [Ring R] {θ : R ≃+* R} {a : R}
    (ha : θ a = a) (m : ℕ) : (θ ^ m) a = a := by
  induction m with
  | zero => simp
  | succ m ihm => rw [RingEquiv.pow_succ_apply, ihm, ha]

/-- An element $a \in R$ in the center of $R$ fixed by $\theta$ ($\theta(a) = a$) commutes with
every skew polynomial in `SkewPolynomialRing R θ`. -/
theorem poly_C_mul_comm_of_center_fix {R : Type*} [Ring R] {θ : R ≃+* R} {a : R}
    (ha : θ a = a) (hcomm : ∀ b : R, a * b = b * a) (p : SkewPolynomialRing R θ) :
    SkewPolynomialRing.C a * p = p * SkewPolynomialRing.C a := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m b p _ _ ih =>
    change SkewPolynomialRing.C a * (SkewPolynomialRing.monomial m b + p) =
      (SkewPolynomialRing.monomial m b + p) * SkewPolynomialRing.C a
    rw [mul_add, add_mul, ih]
    congr 1
    nth_rw 2 [← SkewPolynomialRing.C_mul_X_pow]
    nth_rw 1 [← SkewPolynomialRing.C_mul_X_pow]
    rw [← mul_assoc, ← map_mul, hcomm b, map_mul, mul_assoc]
    nth_rw 1 [← pow_apply_eq_self ha m]
    rw [← SkewPolynomialRing.X_pow_mul_C, ← mul_assoc]

/-- Over a commutative ring $F$, any element $a \in F$ fixed by $\theta$ ($\theta(a) = a$) commutes
with every skew polynomial in `SkewPolynomialRing F θ`. -/
theorem poly_C_mul_comm_of_fix {F : Type*} [CommRing F] {θ : F ≃+* F} {a : F}
    (ha : θ a = a) (p : SkewPolynomialRing F θ) :
    SkewPolynomialRing.C a * p = p * SkewPolynomialRing.C a :=
  poly_C_mul_comm_of_center_fix ha (mul_comm a) p

/-- Over a division ring $F$, any element $a$ in the center of $F$ fixed by $\theta$ commutes with
every skew fraction in `SkewFractionField F θ`. -/
theorem ofCoeff_mul_comm_of_center_fix {a : F} (ha : θ a = a) (hcomm : ∀ b : F, a * b = b * a)
    (q : SkewFractionField F θ) :
    SkewFractionField.ofCoeff a * q = q * SkewFractionField.ofCoeff a := by
  obtain ⟨p, s, hqp⟩ :=
    (SkewFractionField.isLeftOreLocalization_ofPoly (R := F) (θ := θ)).exists_mul_eq q
  have hs0 : (SkewFractionField.ofPoly s.1 : SkewFractionField F θ) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.coe_ne_zero s
      (SkewFractionField.ofPoly_injective (h0.trans (map_zero _).symm))
  have hcomm_s : SkewFractionField.ofPoly s.1 * SkewFractionField.ofCoeff a =
      SkewFractionField.ofCoeff a * SkewFractionField.ofPoly s.1 := by
    rw [SkewFractionField.ofCoeff_def, RingHom.comp_apply, ← map_mul, ← map_mul,
      poly_C_mul_comm_of_center_fix ha hcomm]
  have hcomm_p : SkewFractionField.ofCoeff a * SkewFractionField.ofPoly p =
      SkewFractionField.ofPoly p * SkewFractionField.ofCoeff a := by
    rw [SkewFractionField.ofCoeff_def, RingHom.comp_apply, ← map_mul, ← map_mul,
      poly_C_mul_comm_of_center_fix ha hcomm]
  have hq_eq : q = (SkewFractionField.ofPoly s.1)⁻¹ * SkewFractionField.ofPoly p := by
    calc
      q = 1 * q := (one_mul q).symm
      _ = ((SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
            SkewFractionField.ofPoly s.1) * q := by rw [inv_mul_cancel₀ hs0]
      _ = (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
            (SkewFractionField.ofPoly s.1 * q) := mul_assoc _ _ _
      _ = (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
            SkewFractionField.ofPoly p := by rw [hqp]
  rw [hq_eq]
  have hinv : SkewFractionField.ofCoeff a *
      (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ =
      (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
      SkewFractionField.ofCoeff a := by
    calc
      SkewFractionField.ofCoeff a *
          (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹
        = (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
            (SkewFractionField.ofPoly s.1 * SkewFractionField.ofCoeff a) *
            (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
      _ = (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
            (SkewFractionField.ofCoeff a * SkewFractionField.ofPoly s.1) *
            (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ := by rw [hcomm_s]
      _ = (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
            SkewFractionField.ofCoeff a *
            (SkewFractionField.ofPoly s.1 *
              (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹) := by
          simp only [mul_assoc]
      _ = (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
            SkewFractionField.ofCoeff a := by rw [mul_inv_cancel₀ hs0, mul_one]
  calc
    SkewFractionField.ofCoeff a *
        ((SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
          SkewFractionField.ofPoly p)
      = (SkewFractionField.ofCoeff a *
          (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹) *
          SkewFractionField.ofPoly p := (mul_assoc _ _ _).symm
    _ = ((SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
          SkewFractionField.ofCoeff a) * SkewFractionField.ofPoly p := by rw [hinv]
    _ = (SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
          (SkewFractionField.ofCoeff a * SkewFractionField.ofPoly p) := mul_assoc _ _ _
    _ = ((SkewFractionField.ofPoly s.1 : SkewFractionField F θ)⁻¹ *
          SkewFractionField.ofPoly p) * SkewFractionField.ofCoeff a := by
        rw [hcomm_p, mul_assoc]

/-- Over a field $F$, every element $a \in F^\theta$ fixed by $\theta$ commutes with every skew
fraction in `SkewFractionField F θ`. -/
theorem ofCoeff_mul_comm_of_fix {K : Type*} [Field K] {α : K ≃+* K} {a : K}
    (ha : α a = a) (q : SkewFractionField K α) :
    SkewFractionField.ofCoeff a * q = q * SkewFractionField.ofCoeff a :=
  ofCoeff_mul_comm_of_center_fix ha (mul_comm a) q

/-- Over a division ring $F$, every skew trellis code $C$ is closed under left multiplication by
central constants $a \in Z(F)$ fixed by $\theta$. -/
theorem ofCoeff_smul_mem_of_center_fix (C : SkewTrellisCode F θ n) {a : F} (ha : θ a = a)
    (hcomm : ∀ b : F, a * b = b * a) {v : Fin n → SkewFractionField F θ} (hv : v ∈ C) :
    (fun j ↦ SkewFractionField.ofCoeff a * v j) ∈ C := by
  have hsmul : (fun j ↦ SkewFractionField.ofCoeff a * v j) =
      op (SkewFractionField.ofCoeff a : SkewFractionField F θ) • v := by
    ext j
    exact ofCoeff_mul_comm_of_center_fix ha hcomm (v j)
  rw [hsmul]
  exact C.smul_mem _ hv

/-- Over a field $F$, every skew trellis code $C$ is closed under left multiplication by constants
$a \in F^\theta$ fixed by $\theta$, hence is linear over the fixed subfield $F^\theta$. -/
theorem ofCoeff_smul_mem_of_fix {K : Type*} [Field K] {α : K ≃+* K} {m : ℕ}
    (C : SkewTrellisCode K α m) {a : K} (ha : α a = a)
    {v : Fin m → SkewFractionField K α} (hv : v ∈ C) :
    (fun j ↦ SkewFractionField.ofCoeff a * v j) ∈ C :=
  ofCoeff_smul_mem_of_center_fix C ha (mul_comm a) hv

end ModuleStructure

end PaperLib.SkewTrellisCode

/-! ### Word Hamming weight and free distance -/

namespace PaperLib.SkewConvCode

section Distance

variable {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}

/-- Extended-natural Hamming weight of a word $v \in \mathcal{Q}^n$, defined as the sum of
the skew Laurent series Hamming weights of its $n$ coordinates. -/
@[expose] noncomputable def wordWeight (v : Fin n → SkewFractionField F θ) : ℕ∞ :=
  ∑ j : Fin n, (v j).hammingWeight

/-- Definitional unfolding of `PaperLib.SkewConvCode.wordWeight`. -/
theorem wordWeight_def (v : Fin n → SkewFractionField F θ) :
    wordWeight v = ∑ j : Fin n, (v j).hammingWeight :=
  rfl

@[simp, grind =]
theorem wordWeight_zero : wordWeight (0 : Fin n → SkewFractionField F θ) = 0 := by
  simp [wordWeight_def]

@[simp, grind =]
theorem wordWeight_eq_zero_iff {v : Fin n → SkewFractionField F θ} :
    wordWeight v = 0 ↔ v = 0 := by
  rw [wordWeight_def, Finset.sum_eq_zero_iff]
  simp [funext_iff]

/-- A word in $\mathcal{Q}^n$ has positive Hamming weight iff it is nonzero. -/
theorem wordWeight_pos_iff {v : Fin n → SkewFractionField F θ} :
    0 < wordWeight v ↔ v ≠ 0 := by
  rw [pos_iff_ne_zero, Ne, wordWeight_eq_zero_iff]

@[simp, grind =]
theorem wordWeight_neg (v : Fin n → SkewFractionField F θ) :
    wordWeight (-v) = wordWeight v := by
  simp [wordWeight_def]

/-- Subadditivity (triangle inequality) of `wordWeight` on $\mathcal{Q}^n$. -/
theorem wordWeight_add_le (u v : Fin n → SkewFractionField F θ) :
    wordWeight (u + v) ≤ wordWeight u + wordWeight v := by
  rw [wordWeight_def, wordWeight_def, wordWeight_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ SkewFractionField.hammingWeight_add_le (u j) (v j)

private theorem sum_enat_lt_top {ι : Type*} (s : Finset ι) (f : ι → ℕ∞)
    (hf : ∀ i ∈ s, f i < ⊤) :
    (∑ i ∈ s, f i) < ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ENat.add_lt_top]
    exact ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

/-- Every vector of skew polynomials has finite Hamming weight (`wordWeight < ⊤`). -/
theorem wordWeight_ofPoly_lt_top (v : Fin n → SkewPolynomialRing F θ) :
    wordWeight (fun j ↦ SkewFractionField.ofPoly (v j)) < ⊤ := by
  rw [wordWeight_def]
  exact sum_enat_lt_top Finset.univ _ fun j _ ↦ SkewFractionField.hammingWeight_ofPoly_lt_top (v j)

/-- Free distance $d_f(C) \in \mathbb{N}_\infty$ of a skew convolutional code $C$, defined as the
minimum nonzero Hamming weight over all nonzero codewords of $C$. -/
@[expose] noncomputable def freeDistance (C : SkewConvCode F θ n) : ℕ∞ :=
  sInf { w : ℕ∞ | ∃ v ∈ C, v ≠ 0 ∧ wordWeight v = w }

/-- Definitional unfolding of `PaperLib.SkewConvCode.freeDistance`. -/
theorem freeDistance_def (C : SkewConvCode F θ n) :
    C.freeDistance = sInf { w : ℕ∞ | ∃ v ∈ C, v ≠ 0 ∧ wordWeight v = w } :=
  rfl

/-- Lower-bound characterization of `PaperLib.SkewConvCode.freeDistance`. -/
theorem le_freeDistance_iff {C : SkewConvCode F θ n} {d : ℕ∞} :
    d ≤ C.freeDistance ↔ ∀ v ∈ C, v ≠ 0 → d ≤ wordWeight v := by
  rw [freeDistance_def, le_sInf_iff]
  refine ⟨fun h v hv hv0 ↦ h (wordWeight v) ⟨v, hv, hv0, rfl⟩, ?_⟩
  rintro h w ⟨v, hv, hv0, rfl⟩
  exact h v hv hv0

/-- Every nonzero codeword of $C$ has weight at least `C.freeDistance`. -/
theorem freeDistance_le {C : SkewConvCode F θ n} {v : Fin n → SkewFractionField F θ}
    (hv : v ∈ C) (hv0 : v ≠ 0) :
    C.freeDistance ≤ wordWeight v :=
  sInf_le ⟨v, hv, hv0, rfl⟩

/-- Every nonzero skew convolutional code $C \ne \bot$ attains its free distance at some nonzero
codeword $v \in C \setminus \{0\}$. -/
theorem exists_wordWeight_eq_freeDistance {C : SkewConvCode F θ n} (hC : C ≠ ⊥) :
    ∃ v ∈ C, v ≠ 0 ∧ wordWeight v = C.freeDistance := by
  classical
  let S : Set ℕ∞ := { w : ℕ∞ | ∃ v ∈ C, v ≠ 0 ∧ wordWeight v = w }
  by_cases hfin : ∃ m : ℕ, (m : ℕ∞) ∈ S
  · let m₀ : ℕ := Nat.find hfin
    have hm₀ : (m₀ : ℕ∞) ∈ S := Nat.find_spec hfin
    have hle : ∀ w ∈ S, (m₀ : ℕ∞) ≤ w := by
      intro w hw
      cases w with
      | top => exact le_top
      | coe k =>
        rw [ENat.natCast_le_natCast]
        exact Nat.find_min' hfin hw
    have hsInf : sInf S = (m₀ : ℕ∞) := le_antisymm (sInf_le hm₀) (le_sInf hle)
    rcases hm₀ with ⟨v, hv, hv0, hvw⟩
    exact ⟨v, hv, hv0, hvw.trans hsInf.symm⟩
  · have hne : ∃ v : Fin n → SkewFractionField F θ, v ∈ C ∧ v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hC
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨hall v, fun h ↦ h ▸ C.zero_mem⟩
    rcases hne with ⟨v₀, hv₀, hv₀_ne⟩
    have htop : ∀ w ∈ S, w = ⊤ := by
      intro w hw
      cases w with
      | top => rfl
      | coe k => exact (hfin ⟨k, hw⟩).elim
    have hsInf : sInf S = ⊤ := le_antisymm le_top (le_sInf fun w hw ↦ (htop w hw).ge)
    exact ⟨v₀, hv₀, hv₀_ne, (htop (wordWeight v₀) ⟨v₀, hv₀, hv₀_ne, rfl⟩).trans hsInf.symm⟩

end Distance

end PaperLib.SkewConvCode

namespace PaperLib.SkewTrellisCode

section Distance

variable {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}

/-- Free distance $d_f(C) \in \mathbb{N}_\infty$ of a skew trellis code $C$, defined as the
minimum nonzero Hamming weight over all nonzero codewords of $C$. -/
@[expose] noncomputable def freeDistance (C : SkewTrellisCode F θ n) : ℕ∞ :=
  sInf { w : ℕ∞ | ∃ v ∈ C, v ≠ 0 ∧ SkewConvCode.wordWeight v = w }

/-- Definitional unfolding of `PaperLib.SkewTrellisCode.freeDistance`. -/
theorem freeDistance_def (C : SkewTrellisCode F θ n) :
    C.freeDistance = sInf { w : ℕ∞ | ∃ v ∈ C, v ≠ 0 ∧ SkewConvCode.wordWeight v = w } :=
  rfl

end Distance

end PaperLib.SkewTrellisCode

/-! ### Generator matrices and polynomial generator matrices -/

namespace PaperLib.SkewConvCode

section GeneratorMatrix

variable {F : Type*} [DivisionRing F] {θ : F ≃+* F} {k n : ℕ}

/-- Lift a skew polynomial matrix $G \in \mathcal{R}^{k \times n}$ to a matrix over
$\mathcal{Q} = \mathrm{SkewFractionField}\, F\, \theta$. -/
@[expose] noncomputable def ofPolyMatrix (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) :
    Matrix (Fin k) (Fin n) (SkewFractionField F θ) :=
  G.map SkewFractionField.ofPoly

@[simp, grind =]
theorem ofPolyMatrix_apply (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (i : Fin k) (j : Fin n) :
    ofPolyMatrix G i j = SkewFractionField.ofPoly (G i j) :=
  rfl

/-- Left $\mathcal{Q}$-submodule of $\mathcal{Q}^n$ spanned by the rows of
$G \in \mathcal{Q}^{k \times n}$. -/
@[expose] noncomputable def leftRowSpan (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)) :
    SkewConvCode F θ n :=
  Submodule.span (SkewFractionField F θ) (Set.range fun i : Fin k ↦ G i)

/-- Definitional unfolding of `PaperLib.SkewConvCode.leftRowSpan`. -/
theorem leftRowSpan_def (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)) :
    leftRowSpan G = Submodule.span (SkewFractionField F θ) (Set.range fun i : Fin k ↦ G i) :=
  rfl

/-- Membership in `leftRowSpan G` is characterized by left row-vector multiplication
$v = u G$ for $u \in \mathcal{Q}^k$. -/
theorem mem_leftRowSpan_iff (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ))
    (v : Fin n → SkewFractionField F θ) :
    v ∈ leftRowSpan G ↔ ∃ u : Fin k → SkewFractionField F θ, v = Matrix.vecMul u G := by
  rw [leftRowSpan_def, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
  · ext j
    rw [← hu]
    simp [Matrix.vecMul, dotProduct]
  · ext j
    rw [hu]
    simp [Matrix.vecMul, dotProduct]

/-- A $k \times n$ matrix $G$ over $\mathcal{Q}$ is a generator matrix of $C$ if its rows form a
left $\mathcal{Q}$-basis of $C$. -/
@[expose] def IsGeneratorMatrix (C : SkewConvCode F θ n)
    (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)) : Prop :=
  leftRowSpan G = C ∧ LinearIndependent (SkewFractionField F θ) (fun i : Fin k ↦ G i)

/-- Definitional unfolding of `PaperLib.SkewConvCode.IsGeneratorMatrix`. -/
theorem isGeneratorMatrix_def (C : SkewConvCode F θ n)
    (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)) :
    C.IsGeneratorMatrix G =
      (leftRowSpan G = C ∧ LinearIndependent (SkewFractionField F θ) (fun i : Fin k ↦ G i)) :=
  rfl

/-- If $G \in \mathcal{Q}^{k \times n}$ is a generator matrix of $C$, then $C$ has dimension $k$. -/
theorem IsGeneratorMatrix.finrank_eq {C : SkewConvCode F θ n}
    {G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)} (hG : C.IsGeneratorMatrix G) :
    Module.finrank (SkewFractionField F θ) C = k := by
  let G' : Fin k → C := fun i ↦ ⟨G i, hG.1 ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  have hli : LinearIndependent (SkewFractionField F θ) G' := by
    have hG2 := hG.2
    rw [linearIndependent_iff'] at hG2 ⊢
    intro s u hu i hi
    apply hG2 s u _ i hi
    ext j
    have hcoord := congrArg (fun x : C ↦ x.1 j) hu
    simpa [G'] using hcoord
  have hsp : ⊤ ≤ Submodule.span (SkewFractionField F θ) (Set.range G') := by
    rintro ⟨v, hv⟩ _
    rw [← hG.1, mem_leftRowSpan_iff] at hv
    rcases hv with ⟨u, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨u, ?_⟩
    ext j
    simp [G', Matrix.vecMul, dotProduct]
  let b : Module.Basis (Fin k) (SkewFractionField F θ) C :=
    Module.Basis.mk hli hsp
  exact Module.finrank_eq_card_basis b |>.trans (Fintype.card_fin k)

/-- Every skew convolutional $[n, k]$ code admits a $k \times n$ generator matrix over
$\mathcal{Q}$. -/
theorem exists_generatorMatrix (C : SkewConvCode F θ n) :
    ∃ G : Matrix (Fin (Module.finrank (SkewFractionField F θ) C)) (Fin n)
      (SkewFractionField F θ), C.IsGeneratorMatrix G := by
  let b := Module.finBasis (SkewFractionField F θ) C
  let G : Matrix (Fin (Module.finrank (SkewFractionField F θ) C)) (Fin n)
      (SkewFractionField F θ) := Matrix.of fun i j ↦ (b i).1 j
  refine ⟨G, ?_, ?_⟩
  · ext v
    rw [mem_leftRowSpan_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      have hmem : ((∑ i, u i • b i : C) : Fin n → SkewFractionField F θ) ∈ C := Submodule.coe_mem _
      convert hmem using 1
      ext j
      simp [G, Matrix.vecMul, dotProduct]
    · intro hv
      refine ⟨fun i ↦ b.repr ⟨v, hv⟩ i, ?_⟩
      have hrepr : (∑ i, b.repr ⟨v, hv⟩ i • b i) = ⟨v, hv⟩ := b.sum_repr ⟨v, hv⟩
      ext j
      have hcoord := congrArg (fun x : C ↦ x.1 j) hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hcoord
      rw [← hcoord]
      simp [G, Matrix.vecMul, dotProduct]
  · have hli := b.linearIndependent
    rw [linearIndependent_iff'] at hli ⊢
    intro s u hu i hi
    apply hli s u _ i hi
    ext j
    have hcoord := congrArg (fun x : Fin n → SkewFractionField F θ ↦ x j) hu
    simpa [G] using hcoord

/-- Every skew convolutional $[n, k]$ code admits a polynomial generator matrix over
`SkewPolynomialRing F θ`, obtained by clearing common left denominators in each row. -/
theorem exists_polyGeneratorMatrix (C : SkewConvCode F θ n) :
    ∃ G : Matrix (Fin (Module.finrank (SkewFractionField F θ) C)) (Fin n)
      (SkewPolynomialRing F θ), C.IsGeneratorMatrix (ofPolyMatrix G) := by
  obtain ⟨G₀, hG₀⟩ := C.exists_generatorMatrix
  obtain ⟨d, Gp, hd_ne, hEq⟩ := SkewFractionField.exists_common_left_denom_matrix G₀
  have hd0 : ∀ i, (SkewFractionField.ofPoly (d i) : SkewFractionField F θ) ≠ 0 := by
    intro i h0
    exact hd_ne i (SkewFractionField.ofPoly_injective (h0.trans (map_zero _).symm))
  have hrow : ∀ i, ofPolyMatrix Gp i =
      (SkewFractionField.ofPoly (d i) : SkewFractionField F θ) • G₀ i := by
    intro i
    ext j
    exact (hEq i j).symm
  refine ⟨Gp, ?_, ?_⟩
  · have hspan : leftRowSpan (ofPolyMatrix Gp) = leftRowSpan G₀ := by
      ext v
      rw [mem_leftRowSpan_iff, mem_leftRowSpan_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, rfl⟩
        refine ⟨fun i ↦ u i * SkewFractionField.ofPoly (d i), ?_⟩
        ext j
        simp only [Matrix.vecMul, dotProduct, ofPolyMatrix_apply, ← hEq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc]
      · rintro ⟨u, rfl⟩
        refine ⟨fun i ↦ u i * (SkewFractionField.ofPoly (d i) : SkewFractionField F θ)⁻¹, ?_⟩
        ext j
        simp only [Matrix.vecMul, dotProduct, ofPolyMatrix_apply, ← hEq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc, ← mul_assoc _ (SkewFractionField.ofPoly (d i)),
          inv_mul_cancel₀ (hd0 i), one_mul]
    exact hspan.trans hG₀.1
  · have hli := hG₀.2
    rw [linearIndependent_iff'] at hli ⊢
    intro s u hu i hi
    have hsum : (∑ r ∈ s, (u r * SkewFractionField.ofPoly (d r)) • G₀ r) = 0 := by
      convert hu using 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hrow r, smul_smul]
    have hmul0 := hli s (fun r ↦ u r * SkewFractionField.ofPoly (d r)) hsum i hi
    exact (mul_eq_zero.mp hmul0).resolve_right (hd0 i)

end GeneratorMatrix

end PaperLib.SkewConvCode

namespace PaperLib.SkewTrellisCode

section GeneratorMatrix

variable {F : Type*} [DivisionRing F] {θ : F ≃+* F} {k n : ℕ}

/-- Right $\mathcal{Q}$-submodule of $\mathcal{Q}^n$ spanned by the rows of
$G \in \mathcal{Q}^{k \times n}$. -/
@[expose] noncomputable def rightRowSpan (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)) :
    SkewTrellisCode F θ n :=
  Submodule.span (SkewFractionField F θ)ᵐᵒᵖ (Set.range fun i : Fin k ↦ G i)

/-- Definitional unfolding of `PaperLib.SkewTrellisCode.rightRowSpan`. -/
theorem rightRowSpan_def (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)) :
    rightRowSpan G = Submodule.span (SkewFractionField F θ)ᵐᵒᵖ (Set.range fun i : Fin k ↦ G i) :=
  rfl

/-- Membership in `rightRowSpan G` is characterized by $v^T = G^T u^T$
(`Matrix.mulVec G.transpose u`) for $u \in \mathcal{Q}^k$. -/
theorem mem_rightRowSpan_iff (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ))
    (v : Fin n → SkewFractionField F θ) :
    v ∈ rightRowSpan G ↔ ∃ u : Fin k → SkewFractionField F θ, v = Matrix.mulVec G.transpose u := by
  rw [rightRowSpan_def, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨fun i ↦ (u i).unop, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨fun i ↦ op (u i), ?_⟩⟩
  · ext j
    rw [← hu]
    simp [Matrix.mulVec, dotProduct]
  · ext j
    rw [hu]
    simp [Matrix.mulVec, dotProduct]

/-- A $k \times n$ matrix $G$ over $\mathcal{Q}$ is a right generator matrix of a skew trellis code
$C$ if its rows form a right $\mathcal{Q}$-basis of $C$. -/
@[expose] def IsRightGeneratorMatrix (C : SkewTrellisCode F θ n)
    (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)) : Prop :=
  rightRowSpan G = C ∧ LinearIndependent (SkewFractionField F θ)ᵐᵒᵖ (fun i : Fin k ↦ G i)

/-- Definitional unfolding of `PaperLib.SkewTrellisCode.IsRightGeneratorMatrix`. -/
theorem isRightGeneratorMatrix_def (C : SkewTrellisCode F θ n)
    (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)) :
    C.IsRightGeneratorMatrix G =
      (rightRowSpan G = C ∧ LinearIndependent (SkewFractionField F θ)ᵐᵒᵖ (fun i : Fin k ↦ G i)) :=
  rfl

/-- Every skew trellis code $C$ admits a $k \times n$ right generator matrix over $\mathcal{Q}$. -/
theorem exists_rightGeneratorMatrix (C : SkewTrellisCode F θ n) :
    ∃ G : Matrix (Fin (Module.finrank (SkewFractionField F θ)ᵐᵒᵖ C)) (Fin n)
      (SkewFractionField F θ), C.IsRightGeneratorMatrix G := by
  let b := Module.finBasis (SkewFractionField F θ)ᵐᵒᵖ C
  let G : Matrix (Fin (Module.finrank (SkewFractionField F θ)ᵐᵒᵖ C)) (Fin n)
      (SkewFractionField F θ) := Matrix.of fun i j ↦ (b i).1 j
  refine ⟨G, ?_, ?_⟩
  · ext v
    rw [mem_rightRowSpan_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      have hmem : ((∑ i, op (u i) • b i : C) : Fin n → SkewFractionField F θ) ∈ C :=
        Submodule.coe_mem _
      convert hmem using 1
      ext j
      simp [G, Matrix.mulVec, dotProduct]
    · intro hv
      refine ⟨fun i ↦ (b.repr ⟨v, hv⟩ i).unop, ?_⟩
      have hrepr : (∑ i, b.repr ⟨v, hv⟩ i • b i) = ⟨v, hv⟩ := b.sum_repr ⟨v, hv⟩
      ext j
      have hcoord := congrArg (fun x : C ↦ x.1 j) hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, MulOpposite.smul_eq_mul_unop] at hcoord
      rw [← hcoord]
      simp [G, Matrix.mulVec, dotProduct]
  · have hli := b.linearIndependent
    rw [linearIndependent_iff'] at hli ⊢
    intro s u hu i hi
    apply hli s u _ i hi
    ext j
    have hcoord := congrArg (fun x : Fin n → SkewFractionField F θ ↦ x j) hu
    simpa [G] using hcoord

/-- Every skew trellis code $C$ admits a skew polynomial right generator matrix over
`SkewPolynomialRing F θ`, obtained by clearing common right Ore denominators in each row. -/
theorem exists_rightPolyGeneratorMatrix (C : SkewTrellisCode F θ n) :
    ∃ G : Matrix (Fin (Module.finrank (SkewFractionField F θ)ᵐᵒᵖ C)) (Fin n)
      (SkewPolynomialRing F θ), C.IsRightGeneratorMatrix (SkewConvCode.ofPolyMatrix G) := by
  obtain ⟨G₀, hG₀⟩ := C.exists_rightGeneratorMatrix
  obtain ⟨d, Gp, hd_ne, hEq⟩ := SkewFractionField.exists_common_right_denom_matrix G₀
  have hd0 : ∀ i, (SkewFractionField.ofPoly (d i) : SkewFractionField F θ) ≠ 0 := by
    intro i h0
    exact hd_ne i (SkewFractionField.ofPoly_injective (h0.trans (map_zero _).symm))
  have hrow : ∀ i, SkewConvCode.ofPolyMatrix Gp i =
      op (SkewFractionField.ofPoly (d i) : SkewFractionField F θ) • G₀ i := by
    intro i
    ext j
    exact (hEq i j).symm
  refine ⟨Gp, ?_, ?_⟩
  · have hspan : rightRowSpan (SkewConvCode.ofPolyMatrix Gp) = rightRowSpan G₀ := by
      ext v
      rw [mem_rightRowSpan_iff, mem_rightRowSpan_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, rfl⟩
        refine ⟨fun i ↦ SkewFractionField.ofPoly (d i) * u i, ?_⟩
        ext j
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct,
          SkewConvCode.ofPolyMatrix_apply, ← hEq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc]
      · rintro ⟨u, rfl⟩
        refine ⟨fun i ↦ (SkewFractionField.ofPoly (d i) : SkewFractionField F θ)⁻¹ * u i, ?_⟩
        ext j
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct,
          SkewConvCode.ofPolyMatrix_apply, ← hEq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc, ← mul_assoc (SkewFractionField.ofPoly (d i)),
          mul_inv_cancel₀ (hd0 i), one_mul]
    exact hspan.trans hG₀.1
  · have hli := hG₀.2
    rw [linearIndependent_iff'] at hli ⊢
    intro s u hu i hi
    have hsum : (∑ r ∈ s, (u r * op (SkewFractionField.ofPoly (d r))) • G₀ r) = 0 := by
      convert hu using 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hrow r, smul_smul]
    have hmul0 := hli s (fun r ↦ u r * op (SkewFractionField.ofPoly (d r))) hsum i hi
    have hop0 : op (SkewFractionField.ofPoly (d i) : SkewFractionField F θ) ≠ 0 :=
      fun h ↦ hd0 i (op_injective h)
    exact (mul_eq_zero.mp hmul0).resolve_right hop0

end GeneratorMatrix

end PaperLib.SkewTrellisCode

/-! ### Untwisted ($\theta = \mathrm{id}$) identification with ordinary convolutional codes -/

namespace PaperLib.SkewPolynomialRing

section Untwisted

variable {R : Type*} [CommRing R]

private noncomputable def untwistedToPolyHom :
    SkewPolynomialRing R (RingEquiv.refl R) →+* Polynomial R :=
  TauCeti.OreExtension.lift Polynomial.C Polynomial.X fun a ↦ by
    simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
      RingEquiv.toIntAlgHom_apply, RingEquiv.refl_apply]
    exact mul_comm Polynomial.X (Polynomial.C a)

private theorem untwistedToPolyHom_C (a : R) :
    untwistedToPolyHom (C a : SkewPolynomialRing R (RingEquiv.refl R)) = Polynomial.C a := by
  change TauCeti.OreExtension.lift Polynomial.C Polynomial.X _
    (TauCeti.OreExtension.CRingHom a) = _
  rw [TauCeti.OreExtension.CRingHom_eq_C, TauCeti.OreExtension.lift_C]

private theorem untwistedToPolyHom_X :
    untwistedToPolyHom (X : SkewPolynomialRing R (RingEquiv.refl R)) = Polynomial.X := by
  change TauCeti.OreExtension.lift Polynomial.C Polynomial.X _ TauCeti.OreExtension.X = _
  rw [TauCeti.OreExtension.lift_X]

private noncomputable def untwistedFromPolyHom :
    Polynomial R →+* SkewPolynomialRing R (RingEquiv.refl R) :=
  Polynomial.eval₂RingHom' (C : R →+* SkewPolynomialRing R (RingEquiv.refl R))
    (X : SkewPolynomialRing R (RingEquiv.refl R))
    fun a ↦ (X_mul_C (R := R) (θ := RingEquiv.refl R) a).symm

private theorem untwistedFromPolyHom_C (a : R) :
    untwistedFromPolyHom (Polynomial.C a) = (C a : SkewPolynomialRing R (RingEquiv.refl R)) :=
  Polynomial.eval₂_C _ _

private theorem untwistedFromPolyHom_X :
    untwistedFromPolyHom (Polynomial.X : Polynomial R) =
      (X : SkewPolynomialRing R (RingEquiv.refl R)) :=
  Polynomial.eval₂_X _ _

/-- When $\theta = \mathrm{id}_R$, `SkewPolynomialRing R (RingEquiv.refl R)` is canonically
ring-isomorphic to the commutative polynomial ring `Polynomial R`. -/
noncomputable def untwistedEquivPolynomial :
    SkewPolynomialRing R (RingEquiv.refl R) ≃+* Polynomial R where
  toFun := untwistedToPolyHom
  invFun := untwistedFromPolyHom
  left_inv p := by
    induction p using TauCeti.OreExtension.induction_on with
    | zero => simp
    | add n a p _ _ ih =>
      change untwistedFromPolyHom (untwistedToPolyHom (monomial n a + p)) = monomial n a + p
      rw [map_add, map_add, ih]
      congr 1
      rw [← C_mul_X_pow, map_mul, map_pow, untwistedToPolyHom_C, untwistedToPolyHom_X,
        map_mul, map_pow, untwistedFromPolyHom_C, untwistedFromPolyHom_X]
  right_inv p := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) ihp ihq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, untwistedFromPolyHom_C,
        untwistedFromPolyHom_X, map_mul, map_pow, untwistedToPolyHom_C, untwistedToPolyHom_X]
  map_mul' := untwistedToPolyHom.map_mul
  map_add' := untwistedToPolyHom.map_add

@[simp, grind =]
theorem untwistedEquivPolynomial_C (a : R) :
    untwistedEquivPolynomial (C a : SkewPolynomialRing R (RingEquiv.refl R)) = Polynomial.C a :=
  untwistedToPolyHom_C a

@[simp, grind =]
theorem untwistedEquivPolynomial_X :
    untwistedEquivPolynomial (X : SkewPolynomialRing R (RingEquiv.refl R)) = Polynomial.X :=
  untwistedToPolyHom_X

@[simp, grind =]
theorem coeff_untwistedEquivPolynomial (p : SkewPolynomialRing R (RingEquiv.refl R)) (n : ℕ) :
    (untwistedEquivPolynomial p).coeff n = p.coeff n := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    change (untwistedEquivPolynomial (monomial m a + p)).coeff n = (monomial m a + p).coeff n
    rw [map_add, Polynomial.coeff_add, ih, coeff_add, ← C_mul_X_pow, map_mul, map_pow,
      untwistedEquivPolynomial_C, untwistedEquivPolynomial_X, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply, C_mul_X_pow, coeff_monomial]

end Untwisted

end PaperLib.SkewPolynomialRing

namespace PaperLib.SkewFractionField

section Untwisted

variable {F : Type*} [Field F]

private noncomputable def untwistedToFracHom :
    SkewPolynomialRing F (RingEquiv.refl F) →+* FractionRing (Polynomial F) :=
  (algebraMap (Polynomial F) (FractionRing (Polynomial F))).comp
    (SkewPolynomialRing.untwistedEquivPolynomial (R := F)).toRingHom

private theorem isLeftOreLocalization_untwistedToFracHom :
    OreLocalization.IsLeftOreLocalization
      (SkewPolynomialRing F (RingEquiv.refl F))⁰ (untwistedToFracHom (F := F)) := by
  let e := SkewPolynomialRing.untwistedEquivPolynomial (R := F)
  have hinjAlg : Function.Injective
      (algebraMap (Polynomial F) (FractionRing (Polynomial F))) :=
    FaithfulSMul.algebraMap_injective (Polynomial F) (FractionRing (Polynomial F))
  refine ⟨hinjAlg.comp e.injective, fun s ↦ ?_, fun y ↦ ?_⟩
  · have hs0 : e s.1 ≠ 0 := fun h ↦
      nonZeroDivisors.coe_ne_zero s (e.injective (h.trans (map_zero e).symm))
    exact IsFractionRing.isUnit_map_of_injective hinjAlg
      ⟨e s.1, mem_nonZeroDivisors_of_ne_zero hs0⟩
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial F) y
    have hb_ne : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b, hb⟩
    have hb0 : e.symm b ≠ 0 := fun h ↦
      hb_ne (e.symm.injective (h.trans (map_zero _).symm))
    refine ⟨e.symm a, ⟨e.symm b, mem_nonZeroDivisors_of_ne_zero hb0⟩, ?_⟩
    change algebraMap (Polynomial F) (FractionRing (Polynomial F)) (e (e.symm b)) *
        (algebraMap (Polynomial F) (FractionRing (Polynomial F)) a /
         algebraMap (Polynomial F) (FractionRing (Polynomial F)) b) =
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) (e (e.symm a))
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    have hmap_b : algebraMap (Polynomial F) (FractionRing (Polynomial F)) b ≠ 0 :=
      (map_ne_zero_iff (algebraMap (Polynomial F) (FractionRing (Polynomial F))) hinjAlg).mpr hb_ne
    exact mul_div_cancel₀ _ hmap_b

/-- When $\theta = \mathrm{id}_F$, `SkewFractionField F (RingEquiv.refl F)` is canonically
ring-isomorphic to the rational function field `FractionRing (Polynomial F)`. -/
noncomputable def untwistedEquivFractionRing :
    SkewFractionField F (RingEquiv.refl F) ≃+* FractionRing (Polynomial F) :=
  (isLeftOreLocalization_untwistedToFracHom (F := F)).ringEquiv

@[simp, grind =]
theorem untwistedEquivFractionRing_ofPoly (p : SkewPolynomialRing F (RingEquiv.refl F)) :
    untwistedEquivFractionRing (ofPoly p) =
      algebraMap (Polynomial F) (FractionRing (Polynomial F))
        (SkewPolynomialRing.untwistedEquivPolynomial p) :=
  (isLeftOreLocalization_untwistedToFracHom (F := F)).ringEquiv_numeratorRingHom p

end Untwisted

end PaperLib.SkewFractionField

/-! ### Catastrophic generator matrices -/

namespace PaperLib.SkewConvCode

section Catastrophic

variable {F : Type*} [DivisionRing F] {θ : F ≃+* F} {k n : ℕ}

/-- A generator matrix $G \in \mathcal{Q}^{k \times n}$ is *catastrophic* if there exists an
information word $u \in \mathcal{Q}^k$ of infinite Hamming weight (`wordWeight u = ⊤`) whose
encoded codeword $u G$ has finite Hamming weight (`wordWeight (u ᵥ* G) < ⊤`). -/
@[expose] def IsCatastrophic (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)) : Prop :=
  ∃ u : Fin k → SkewFractionField F θ, wordWeight u = ⊤ ∧ wordWeight (Matrix.vecMul u G) < ⊤

/-- Definitional unfolding of `PaperLib.SkewConvCode.IsCatastrophic`. -/
theorem isCatastrophic_def (G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)) :
    IsCatastrophic G =
      ∃ u : Fin k → SkewFractionField F θ,
        wordWeight u = ⊤ ∧ wordWeight (Matrix.vecMul u G) < ⊤ :=
  rfl

private theorem hammingWeight_mul_ofPoly_lt_top {p : SkewFractionField F θ}
    (hp : p.hammingWeight < ⊤) (g : SkewPolynomialRing F θ) :
    (p * SkewFractionField.ofPoly g).hammingWeight < ⊤ := by
  rw [SkewFractionField.hammingWeight_def, SkewLaurentSeries.hammingWeight_def,
    ENat.card_lt_top, Set.finite_coe_iff] at hp ⊢
  have hg :
      (SkewFractionField.ofPoly g : SkewFractionField F θ).toLaurentSeries.support.Finite :=
    by
      rw [← Set.finite_coe_iff, ← ENat.card_lt_top, ← SkewLaurentSeries.hammingWeight_def,
        ← SkewFractionField.hammingWeight_def]
      exact SkewFractionField.hammingWeight_ofPoly_lt_top g
  rw [map_mul]
  exact (hp.mul hg).subset (SkewPowerSeries.support_mul_subset _ _)

/-- Any generator matrix $G \in \mathcal{Q}^{k \times n}$ admitting a skew polynomial right inverse
$R \in \mathcal{R}^{n \times k}$ ($G \cdot \mathrm{ofPolyMatrix}(R) = 1$) is non-catastrophic. -/
theorem not_isCatastrophic_of_mul_ofPolyMatrix_eq_one
    {G : Matrix (Fin k) (Fin n) (SkewFractionField F θ)}
    {R : Matrix (Fin n) (Fin k) (SkewPolynomialRing F θ)}
    (hGR : G * ofPolyMatrix R = 1) :
    ¬ IsCatastrophic G := by
  rintro ⟨u, huTop, hvFin⟩
  have huEq : u = Matrix.vecMul (Matrix.vecMul u G) (ofPolyMatrix R) := by
    rw [Matrix.vecMul_vecMul, hGR, Matrix.vecMul_one]
  have hvCoord : ∀ j : Fin n, (Matrix.vecMul u G j).hammingWeight < ⊤ := by
    intro j
    have hle : (Matrix.vecMul u G j).hammingWeight ≤ wordWeight (Matrix.vecMul u G) :=
      Finset.single_le_sum (f := fun j : Fin n ↦ (Matrix.vecMul u G j).hammingWeight)
        (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    exact lt_of_le_of_lt hle hvFin
  have huFin : wordWeight u < ⊤ := by
    rw [huEq, wordWeight_def]
    refine sum_enat_lt_top Finset.univ _ fun i _ ↦ ?_
    simp only [Matrix.vecMul, dotProduct, ofPolyMatrix_apply]
    have hsum :
        (∑ j : Fin n, Matrix.vecMul u G j * SkewFractionField.ofPoly (R j i)).hammingWeight ≤
          ∑ j : Fin n,
            (Matrix.vecMul u G j * SkewFractionField.ofPoly (R j i)).hammingWeight := by
      clear huEq huTop hvFin hGR
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (SkewFractionField.hammingWeight_add_le _ _).trans (add_le_add_right ih _)
    refine lt_of_le_of_lt hsum ?_
    exact sum_enat_lt_top Finset.univ _ fun j _ ↦
      hammingWeight_mul_ofPoly_lt_top (hvCoord j) (R j i)
  rw [huTop] at huFin
  exact lt_irrefl ⊤ huFin

end Catastrophic

end PaperLib.SkewConvCode
