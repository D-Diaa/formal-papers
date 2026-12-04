module

public import PaperLib.NumberTheory.MultipleZeta.DoubleShuffleDual
public import Mathlib.RingTheory.HopfAlgebra.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Goncharov's Hopf Algebra Construction, $\mathsf{DM}_0$ Group Structure, and Base Cases

Derivations under standard Lean axioms for Racinet's double shuffle affine scheme $\mathsf{DM}_0$,
the linearized double shuffle space $\mathfrak{dm}_0$, nonemptiness of $\mathsf{DM}_\mu(R)$, and
Goncharov's weight-graded Hopf algebra structure on $\mathcal{Z}^f / (\zeta^f(2))$
(Racinet 2002, *Publ. Math. IHÉS* 95; Burgos Gil–Fresán, Proposition 3.418):

- **Group structure on $\mathsf{DM}_0(R)$ from Ihara closure**:
  `groupDoubleShuffleZeroSetOfClosed` equips `DoubleShuffleZeroSet R` with a genuine Mathlib
  `Group` structure under `iharaMul` $\circledast$ and `iharaInv` whenever `IsInDMZero` is closed
  under `iharaMul` and `iharaInv`.
- **Goncharov's weight-graded Hopf algebra on $\mathcal{Z}^f / (\zeta^f(2))$**:
  - `goncharovCounit` (unconditional counit corresponding to $1 \in \mathsf{DM}_0(\mathbb{Q})$).
  - `goncharovComulOfClosed`, `goncharovAntipodeOfClosed`, `goncharovCoalgebraOfClosed`,
    `goncharovBialgebraOfClosed`, `goncharovHopfAlgebraOfClosed`, and
    `goncharovComulOfClosed_mem_tensorWeight`: complete derivation of Goncharov's weight-graded
    commutative `HopfAlgebra ℚ` structure on `FormalMZVZeroAlgebra` from closure of universal
    $\mathsf{DM}_0$ series under `iharaMul` and `iharaInv`.
  - `nonempty_doubleShuffleLambdaSet_of_algEquiv`: nonemptiness of $\mathsf{DM}_\mu(R)$ for every
    commutative $\mathbb{Q}$-algebra $R$ and $\mu \in R$ from an algebra isomorphism
    $\mathcal{Z}^f \simeqₐ[\mathbb{Q}] \mathbb{Q}[X] \otimes_{\mathbb{Q}} \mathcal{U}(L)^\vee$
    sending $\zeta^f(2) \mapsto X \otimes 1$.
- **Unconditional base cases and sharpness counterexamples**:
  - `iharaMul_one_mem_dmZero`: $1 \circledast 1 = 1 \in \mathsf{DM}_0(R)$ and
    $1^{\circledast -1} = 1 \in \mathsf{DM}_0(R)$.
  - `dm0Weight_zero_one_two_eq_bot`: $\mathfrak{dm}_0$ vanishes in weights $0, 1, 2$.
  - `iharaMul_coeff_x_y_of_isInDMLambda` and `not_isInDMLambda_iharaMul_of_ne_zero`: additivity of
    the $(x y)$-coefficient under $\circledast$ and failure of closure on $\mathsf{DM}_\mu(R)$ for
    $\mu \ne 0$.

## Main definitions

- `PaperLib.MultipleZeta.groupDoubleShuffleZeroSetOfClosed`: conditional `Group` structure on
  `DoubleShuffleZeroSet R` under `iharaMul` and `iharaInv`.
- `PaperLib.MultipleZeta.formalMZVZeroTensorWeight`: weight-$n$ tensor-product subspace of
  `FormalMZVZeroAlgebra ⊗[ℚ] FormalMZVZeroAlgebra`.
- `PaperLib.MultipleZeta.univLeftSeries`, `PaperLib.MultipleZeta.univRightSeries`: left and
  right universal generating series.
- `PaperLib.MultipleZeta.goncharovCounit`, `PaperLib.MultipleZeta.goncharovComulOfClosed`,
  `PaperLib.MultipleZeta.goncharovAntipodeOfClosed`: Goncharov's counit, coproduct, and antipode.
- `PaperLib.MultipleZeta.goncharovCoalgebraOfClosed`,
  `PaperLib.MultipleZeta.goncharovBialgebraOfClosed`,
  `PaperLib.MultipleZeta.goncharovHopfAlgebraOfClosed`: `Coalgebra ℚ`, `Bialgebra ℚ`, and
  `HopfAlgebra ℚ` structures on `FormalMZVZeroAlgebra`.

## Main results

- `PaperLib.MultipleZeta.goncharovComulOfClosed_coassoc`,
  `PaperLib.MultipleZeta.goncharovComulOfClosed_rTensor_counit`,
  `PaperLib.MultipleZeta.goncharovComulOfClosed_lTensor_counit`,
  `PaperLib.MultipleZeta.goncharovAntipodeOfClosed_rTensor_comul`,
  `PaperLib.MultipleZeta.goncharovAntipodeOfClosed_lTensor_comul`: Hopf algebra axioms for
  Goncharov's coproduct and antipode.
- `PaperLib.MultipleZeta.goncharovComulOfClosed_mem_tensorWeight`: weight-grading compatibility
  of Goncharov's coproduct.
- `PaperLib.MultipleZeta.nonempty_doubleShuffleLambdaSet_of_algEquiv`: nonemptiness of
  `DoubleShuffleLambdaSet R μ` from a tensor-polynomial decomposition of `FormalMZVAlgebra`.
- `PaperLib.MultipleZeta.iharaMul_one_mem_dmZero`,
  `PaperLib.MultipleZeta.dm0Weight_zero_one_two_eq_bot`,
  `PaperLib.MultipleZeta.iharaMul_coeff_x_y_of_isInDMLambda`,
  `PaperLib.MultipleZeta.not_isInDMLambda_iharaMul_of_ne_zero`: unconditional base cases and
  $\mu = 0$ sharpness counterexamples.

- `\label{prop:mz_racinet_base_and_sharpness}`: `PaperLib.MultipleZeta.iharaMul_one_mem_dmZero`,
  `PaperLib.MultipleZeta.dm0Weight_zero_one_two_eq_bot`,
  `PaperLib.MultipleZeta.iharaMul_coeff_x_y_of_isInDMLambda`,
  `PaperLib.MultipleZeta.not_isInDMLambda_iharaMul_of_ne_zero`.
- `\label{def:mz_racinet_yoneda_maps}`: `PaperLib.MultipleZeta.formalMZVZeroTensorWeight`,
  `PaperLib.MultipleZeta.univLeftSeries`, `PaperLib.MultipleZeta.univRightSeries`,
  `PaperLib.MultipleZeta.goncharovCounit`, `PaperLib.MultipleZeta.goncharovComulOfClosed`,
  `PaperLib.MultipleZeta.goncharovAntipodeOfClosed`.
- `\label{cor:mz_racinet_goncharov_hopf}`:
  `PaperLib.MultipleZeta.groupDoubleShuffleZeroSetOfClosed`,
  `PaperLib.MultipleZeta.goncharovCoalgebraOfClosed`,
  `PaperLib.MultipleZeta.goncharovBialgebraOfClosed`,
  `PaperLib.MultipleZeta.goncharovHopfAlgebraOfClosed`,
  `PaperLib.MultipleZeta.goncharovComulOfClosed_mem_tensorWeight`,
  `PaperLib.MultipleZeta.nonempty_doubleShuffleLambdaSet_of_algEquiv`.

## References

- G. Racinet, *Doubles mélanges des polylogarithmes multiples aux racines de l'unité*, Publ. Math.
  Inst. Hautes Études Sci. **95** (2002), 185–231, `doi:10.1007/s102400200004`.
- K. Ihara, M. Kaneko, and D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compos. Math. **142** (2006), no. 2, 307–338, `doi:10.1112/s0010437x0500182x`.
- J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, Series on
  Number Theory and Its Applications, World Scientific, 2016, `doi:10.1142/9634`.
- M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series,
  vol. 29, American Mathematical Society, 2010, `doi:10.1090/crmm/029`.
- N. Bourbaki, *Lie Groups and Lie Algebras*, Springer Berlin Heidelberg, 2002,
  `doi:10.1007/978-3-540-89394-3`.

## Tags

multiple zeta values, Racinet double shuffle scheme, Goncharov Hopf algebra, Ihara product
-/

public section

open MultipleZeta
open scoped TensorProduct

namespace PaperLib.MultipleZeta

/-! ### Section 1: Group Structure on $\mathsf{DM}_0(R)$ from Ihara Closure -/

section DMZeroGroup

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Genuine Mathlib `Group` structure on `DoubleShuffleZeroSet R` under the Ihara product
$\circledast$ and Ihara inverse whenever `IsInDMZero` is closed under `iharaMul` and `iharaInv`. -/
@[expose, reducible] noncomputable def groupDoubleShuffleZeroSetOfClosed
    (hmul : ∀ {G H : DoubleShuffleSeries R}, IsInDMZero G → IsInDMZero H →
      IsInDMZero (iharaMul G H))
    (hinv : ∀ {G : DoubleShuffleSeries R}, IsInDMZero G → IsInDMZero (iharaInv G)) :
    Group (DoubleShuffleZeroSet R) where
  mul G H := ⟨iharaMul G.1 H.1, hmul G.2 H.2⟩
  one := ⟨1, isInDMZero_one⟩
  inv G := ⟨iharaInv G.1, hinv G.2⟩
  mul_assoc F G H := Subtype.ext (iharaMul_assoc F.2.1.coeff_nil G.2.1.coeff_nil H.1)
  one_mul G := Subtype.ext (one_iharaMul G.1)
  mul_one G := Subtype.ext (iharaMul_one G.1)
  inv_mul_cancel G := Subtype.ext (iharaInv_iharaMul_self G.2.1.coeff_nil)

end DMZeroGroup

/-! ### Section 2: Goncharov's Weight-Graded Hopf Algebra on $\mathcal{Z}^f / (\zeta^f(2))$ -/

section GoncharovHopfAlgebra

@[reducible] private noncomputable local instance instCommRingFormalMZVZero :
    CommRing FormalMZVZeroAlgebra :=
  Ideal.Quotient.commRing _

@[reducible] private noncomputable local instance instCommRingFormalMZVZeroTensor :
    CommRing (TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra) :=
  Algebra.TensorProduct.instCommRing

/-- Weight-$n$ graded subspace of `FormalMZVZeroAlgebra ⊗[ℚ] FormalMZVZeroAlgebra`,
defined as $\bigoplus_{p + q = n} \mathcal{Z}^f_{0, p} \otimes_{\mathbb{Q}} \mathcal{Z}^f_{0, q}$.
-/
noncomputable def formalMZVZeroTensorWeight (n : ℕ) :
    Submodule ℚ (TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra) :=
  ⨆ p ∈ Finset.antidiagonal n,
    Submodule.map₂ (TensorProduct.mk ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra)
      (formalMZVZeroWeight p.1) (formalMZVZeroWeight p.2)

lemma formalMZVZeroTensorWeight_def (n : ℕ) :
    formalMZVZeroTensorWeight n =
      ⨆ p ∈ Finset.antidiagonal n,
        Submodule.map₂ (TensorProduct.mk ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra)
          (formalMZVZeroWeight p.1) (formalMZVZeroWeight p.2) := by rfl

private lemma tmul_mem_formalMZVZeroTensorWeight {p q : ℕ}
    {a b : FormalMZVZeroAlgebra} (ha : a ∈ formalMZVZeroWeight p)
    (hb : b ∈ formalMZVZeroWeight q) :
    a ⊗ₜ[ℚ] b ∈ formalMZVZeroTensorWeight (p + q) :=
  Submodule.mem_iSup_of_mem (p, q)
    (Submodule.mem_iSup_of_mem (Finset.mem_antidiagonal.mpr rfl)
      (Submodule.apply_mem_map₂ _ ha hb))

/-- Left universal generating series in `FormalMZVZeroAlgebra ⊗[ℚ] FormalMZVZeroAlgebra`. -/
@[expose] noncomputable def univLeftSeries :
    DoubleShuffleSeries (TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra) :=
  WordPowerSeries.mapAlgHom
    (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)
      (A := FormalMZVZeroAlgebra) (B := FormalMZVZeroAlgebra))
    univFormalMZVZeroSeries

/-- Right universal generating series in `FormalMZVZeroAlgebra ⊗[ℚ] FormalMZVZeroAlgebra`. -/
@[expose] noncomputable def univRightSeries :
    DoubleShuffleSeries (TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra) :=
  WordPowerSeries.mapAlgHom
    (Algebra.TensorProduct.includeRight (R := ℚ)
      (A := FormalMZVZeroAlgebra) (B := FormalMZVZeroAlgebra))
    univFormalMZVZeroSeries

@[simp]
lemma coeff_univLeftSeries (w : List HoffmanLetter) :
    univLeftSeries.coeff w =
      formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)) ⊗ₜ[ℚ]
        (1 : FormalMZVZeroAlgebra) := by rfl

@[simp]
lemma coeff_univRightSeries (w : List HoffmanLetter) :
    univRightSeries.coeff w =
      (1 : FormalMZVZeroAlgebra) ⊗ₜ[ℚ]
        formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)) := by rfl

private lemma univLeftSeries_coeff_nil : univLeftSeries.coeff [] = 1 :=
  (isInDMZero_univFormalMZVZeroSeries.mapAlgHom
    (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)
      (A := FormalMZVZeroAlgebra) (B := FormalMZVZeroAlgebra))).1.coeff_nil

/-- **Goncharov's counit** $\varepsilon : \mathcal{Z}^f / (\zeta^f(2)) \toₐ[\mathbb{Q}] \mathbb{Q}$
corresponding to the identity point $1 \in \mathsf{DM}_0(\mathbb{Q})$. -/
noncomputable def goncharovCounit : FormalMZVZeroAlgebra →ₐ[ℚ] ℚ :=
  dmZeroEquivAlgHom ℚ ⟨1, isInDMZero_one⟩

lemma dmZeroEquivAlgHom_symm_goncharovCounit :
    ((dmZeroEquivAlgHom ℚ).symm goncharovCounit).1 = 1 := by
  rw [goncharovCounit, Equiv.symm_apply_apply]

@[simp]
lemma goncharovCounit_apply_quot_ofWord (w : List HoffmanLetter) :
    goncharovCounit (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
      if w = [] then 1 else 0 := by
  rw [goncharovCounit, dmZeroEquivAlgHom_apply_quot, dmEquivAlgHom_apply_zetaShuffleFormal,
    shufflePairing_ofWord, WordPowerSeries.coeff_one]

/-- **Goncharov's coproduct** $\Delta : \mathcal{Z}^f / (\zeta^f(2)) \toₐ[\mathbb{Q}]
\mathcal{Z}^f / (\zeta^f(2)) \otimes_{\mathbb{Q}} \mathcal{Z}^f / (\zeta^f(2))$ induced by
`iharaMul univLeftSeries univRightSeries` in $\mathsf{DM}_0$. -/
noncomputable def goncharovComulOfClosed
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) :
    FormalMZVZeroAlgebra →ₐ[ℚ] TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra :=
  dmZeroEquivAlgHom (TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra)
    ⟨iharaMul univLeftSeries univRightSeries, hmul⟩

/-- **Goncharov's antipode** $S : \mathcal{Z}^f / (\zeta^f(2)) \toₐ[\mathbb{Q}]
\mathcal{Z}^f / (\zeta^f(2))$ corresponding to the Ihara inverse of `univFormalMZVZeroSeries`. -/
noncomputable def goncharovAntipodeOfClosed
    (hinv : IsInDMZero (iharaInv univFormalMZVZeroSeries)) :
    FormalMZVZeroAlgebra →ₐ[ℚ] FormalMZVZeroAlgebra :=
  dmZeroEquivAlgHom FormalMZVZeroAlgebra ⟨iharaInv univFormalMZVZeroSeries, hinv⟩

lemma dmZeroEquivAlgHom_symm_goncharovComulOfClosed
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) :
    ((dmZeroEquivAlgHom _).symm (goncharovComulOfClosed hmul)).1 =
      iharaMul univLeftSeries univRightSeries := by
  rw [goncharovComulOfClosed, Equiv.symm_apply_apply]

lemma dmZeroEquivAlgHom_symm_goncharovAntipodeOfClosed
    (hinv : IsInDMZero (iharaInv univFormalMZVZeroSeries)) :
    ((dmZeroEquivAlgHom FormalMZVZeroAlgebra).symm (goncharovAntipodeOfClosed hinv)).1 =
      iharaInv univFormalMZVZeroSeries := by
  rw [goncharovAntipodeOfClosed, Equiv.symm_apply_apply]

private lemma mapAlgHom_comp_eq {R₁ R₂ R₃ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] [CommRing R₃] [Algebra ℚ R₃]
    (f : R₂ →ₐ[ℚ] R₃) (g : R₁ →ₐ[ℚ] R₂) (S : DoubleShuffleSeries R₁) :
    WordPowerSeries.mapAlgHom f (WordPowerSeries.mapAlgHom g S) =
      WordPowerSeries.mapAlgHom (f.comp g) S := by
  ext w; simp

private lemma comp_goncharovComulOfClosed_toLinearMap_eq
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra →ₐ[ℚ] R)
    (rhs : FormalMZVZeroAlgebra →ₐ[ℚ] R)
    (h : iharaMul (WordPowerSeries.mapAlgHom f univLeftSeries)
      (WordPowerSeries.mapAlgHom f univRightSeries) = ((dmZeroEquivAlgHom R).symm rhs).1) :
    (f.comp (goncharovComulOfClosed hmul)).toLinearMap = rhs.toLinearMap := by
  apply congrArg AlgHom.toLinearMap
  apply (dmZeroEquivAlgHom R).symm.injective
  apply Subtype.ext
  rw [dmZeroEquivAlgHom_symm_comp, dmZeroEquivAlgHom_symm_goncharovComulOfClosed,
    mapAlgHom_iharaMul]
  exact h

/-- Coassociativity of Goncharov's coproduct. -/
theorem goncharovComulOfClosed_coassoc
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) :
    TensorProduct.assoc ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra FormalMZVZeroAlgebra ∘ₗ
      (goncharovComulOfClosed hmul).toLinearMap.rTensor FormalMZVZeroAlgebra ∘ₗ
      (goncharovComulOfClosed hmul).toLinearMap =
      (goncharovComulOfClosed hmul).toLinearMap.lTensor FormalMZVZeroAlgebra ∘ₗ
      (goncharovComulOfClosed hmul).toLinearMap := by
  let A := FormalMZVZeroAlgebra
  let _ : CommRing (TensorProduct ℚ A (TensorProduct ℚ A A)) := Algebra.TensorProduct.instCommRing
  let Δ := goncharovComulOfClosed hmul
  let α : TensorProduct ℚ (TensorProduct ℚ A A) A →ₐ[ℚ] TensorProduct ℚ A (TensorProduct ℚ A A) :=
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ A A A).toAlgHom
  let fL : TensorProduct ℚ A A →ₐ[ℚ] TensorProduct ℚ A (TensorProduct ℚ A A) :=
    α.comp (Algebra.TensorProduct.map Δ (AlgHom.id ℚ A))
  let fR : TensorProduct ℚ A A →ₐ[ℚ] TensorProduct ℚ A (TensorProduct ℚ A A) :=
    Algebra.TensorProduct.map (AlgHom.id ℚ A) Δ
  let ι₁ : A →ₐ[ℚ] TensorProduct ℚ A (TensorProduct ℚ A A) := Algebra.TensorProduct.includeLeft
  let ι₂ : A →ₐ[ℚ] TensorProduct ℚ A (TensorProduct ℚ A A) :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
  let ι₃ : A →ₐ[ℚ] TensorProduct ℚ A (TensorProduct ℚ A A) :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
  let S₁ := WordPowerSeries.mapAlgHom ι₁ univFormalMZVZeroSeries
  let S₂ := WordPowerSeries.mapAlgHom ι₂ univFormalMZVZeroSeries
  let S₃ := WordPowerSeries.mapAlgHom ι₃ univFormalMZVZeroSeries
  have hS1 : S₁.coeff [] = 1 := by
    rw [WordPowerSeries.coeff_mapAlgHom, isInDMZero_univFormalMZVZeroSeries.1.coeff_nil,
      map_one]
  have hS2 : S₂.coeff [] = 1 := by
    rw [WordPowerSeries.coeff_mapAlgHom, isInDMZero_univFormalMZVZeroSeries.1.coeff_nil,
      map_one]
  have hL_left : WordPowerSeries.mapAlgHom fL univLeftSeries = iharaMul S₁ S₂ := by
    let jL : TensorProduct ℚ A A →ₐ[ℚ] TensorProduct ℚ A (TensorProduct ℚ A A) :=
      α.comp Algebra.TensorProduct.includeLeft
    have hcomp : fL.comp (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := A) (B := A)) =
        jL.comp Δ := by ext x; simp [fL, jL, α]
    have h1 : WordPowerSeries.mapAlgHom fL univLeftSeries =
        WordPowerSeries.mapAlgHom jL (iharaMul univLeftSeries univRightSeries) := by
      calc WordPowerSeries.mapAlgHom fL univLeftSeries
          = WordPowerSeries.mapAlgHom (jL.comp Δ) univFormalMZVZeroSeries := by
              rw [univLeftSeries, mapAlgHom_comp_eq, hcomp]
        _ = WordPowerSeries.mapAlgHom jL ((dmZeroEquivAlgHom _).symm Δ).1 := by
              rw [← mapAlgHom_comp_eq]; rfl
        _ = WordPowerSeries.mapAlgHom jL (iharaMul univLeftSeries univRightSeries) := by
              rw [dmZeroEquivAlgHom_symm_goncharovComulOfClosed]
    rw [h1, mapAlgHom_iharaMul]
    have hA : WordPowerSeries.mapAlgHom jL univLeftSeries = S₁ := by
      rw [univLeftSeries, mapAlgHom_comp_eq]
      have h : jL.comp (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := A) (B := A)) =
          ι₁ := by ext x; simp [jL, α, ι₁, Algebra.TensorProduct.one_def]
      rw [h]
    have hB : WordPowerSeries.mapAlgHom jL univRightSeries = S₂ := by
      rw [univRightSeries, mapAlgHom_comp_eq]
      have h : jL.comp (Algebra.TensorProduct.includeRight (R := ℚ) (A := A) (B := A)) =
          ι₂ := by ext x; simp [jL, α, ι₂]
      rw [h]
    rw [hA, hB]
  have hL_right : WordPowerSeries.mapAlgHom fL univRightSeries = S₃ := by
    rw [univRightSeries, mapAlgHom_comp_eq]
    have h : fL.comp (Algebra.TensorProduct.includeRight (R := ℚ) (A := A) (B := A)) = ι₃ := by
      ext x; simp [fL, α, ι₃, Algebra.TensorProduct.one_def]
    rw [h]
  have hR_left : WordPowerSeries.mapAlgHom fR univLeftSeries = S₁ := by
    rw [univLeftSeries, mapAlgHom_comp_eq]
    have h : fR.comp (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := A) (B := A)) =
        ι₁ := by ext x; simp [fR, ι₁, Algebra.TensorProduct.one_def]
    rw [h]
  have hR_right : WordPowerSeries.mapAlgHom fR univRightSeries = iharaMul S₂ S₃ := by
    let jR : TensorProduct ℚ A A →ₐ[ℚ] TensorProduct ℚ A (TensorProduct ℚ A A) :=
      Algebra.TensorProduct.includeRight (R := ℚ) (A := A) (B := TensorProduct ℚ A A)
    have hcomp : fR.comp (Algebra.TensorProduct.includeRight (R := ℚ) (A := A) (B := A)) =
        jR.comp Δ := by ext x; simp [fR, jR]
    have h1 : WordPowerSeries.mapAlgHom fR univRightSeries =
        WordPowerSeries.mapAlgHom jR (iharaMul univLeftSeries univRightSeries) := by
      calc WordPowerSeries.mapAlgHom fR univRightSeries
          = WordPowerSeries.mapAlgHom (jR.comp Δ) univFormalMZVZeroSeries := by
              rw [univRightSeries, mapAlgHom_comp_eq, hcomp]
        _ = WordPowerSeries.mapAlgHom jR ((dmZeroEquivAlgHom _).symm Δ).1 := by
              rw [← mapAlgHom_comp_eq]; rfl
        _ = WordPowerSeries.mapAlgHom jR (iharaMul univLeftSeries univRightSeries) := by
              rw [dmZeroEquivAlgHom_symm_goncharovComulOfClosed]
    rw [h1, mapAlgHom_iharaMul]
    have hA : WordPowerSeries.mapAlgHom jR univLeftSeries = S₂ := by
      rw [univLeftSeries, mapAlgHom_comp_eq]
    have hB : WordPowerSeries.mapAlgHom jR univRightSeries = S₃ := by
      rw [univRightSeries, mapAlgHom_comp_eq]
    rw [hA, hB]
  exact comp_goncharovComulOfClosed_toLinearMap_eq hmul fL (fR.comp Δ) (by
    rw [dmZeroEquivAlgHom_symm_comp, dmZeroEquivAlgHom_symm_goncharovComulOfClosed,
      mapAlgHom_iharaMul, hL_left, hL_right, hR_left, hR_right, iharaMul_assoc hS1 hS2 S₃])

/-- Left counitality of Goncharov's coproduct and counit. -/
theorem goncharovComulOfClosed_rTensor_counit
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) :
    goncharovCounit.toLinearMap.rTensor FormalMZVZeroAlgebra ∘ₗ
      (goncharovComulOfClosed hmul).toLinearMap =
      TensorProduct.mk ℚ ℚ FormalMZVZeroAlgebra 1 := by
  let A := FormalMZVZeroAlgebra
  let f : TensorProduct ℚ A A →ₐ[ℚ] TensorProduct ℚ ℚ A :=
    Algebra.TensorProduct.map goncharovCounit (AlgHom.id ℚ A)
  let rhs : A →ₐ[ℚ] TensorProduct ℚ ℚ A := Algebra.TensorProduct.includeRight
  exact comp_goncharovComulOfClosed_toLinearMap_eq hmul f rhs (by
    have hL1 : WordPowerSeries.mapAlgHom f univLeftSeries = 1 := by
      have hcomp : f.comp (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := A) (B := A)) =
          (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := ℚ) (B := A)).comp
            goncharovCounit := by ext x; simp [f]
      rw [univLeftSeries, mapAlgHom_comp_eq, hcomp, ← mapAlgHom_comp_eq]
      change WordPowerSeries.mapAlgHom
        (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := ℚ) (B := A))
        ((dmZeroEquivAlgHom ℚ).symm goncharovCounit).1 = 1
      rw [dmZeroEquivAlgHom_symm_goncharovCounit, map_one]
    have hL2 : WordPowerSeries.mapAlgHom f univRightSeries = ((dmZeroEquivAlgHom _).symm rhs).1 :=
      by
        rw [univRightSeries, mapAlgHom_comp_eq]
        have h : f.comp (Algebra.TensorProduct.includeRight (R := ℚ) (A := A) (B := A)) = rhs := by
          ext x; simp [f, rhs]
        rw [h]; rfl
    rw [hL1, hL2, one_iharaMul])

/-- Right counitality of Goncharov's coproduct and counit. -/
theorem goncharovComulOfClosed_lTensor_counit
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) :
    goncharovCounit.toLinearMap.lTensor FormalMZVZeroAlgebra ∘ₗ
      (goncharovComulOfClosed hmul).toLinearMap =
      (TensorProduct.mk ℚ FormalMZVZeroAlgebra ℚ).flip 1 := by
  let A := FormalMZVZeroAlgebra
  let f : TensorProduct ℚ A A →ₐ[ℚ] TensorProduct ℚ A ℚ :=
    Algebra.TensorProduct.map (AlgHom.id ℚ A) goncharovCounit
  let rhs : A →ₐ[ℚ] TensorProduct ℚ A ℚ := Algebra.TensorProduct.includeLeft
  exact comp_goncharovComulOfClosed_toLinearMap_eq hmul f rhs (by
    have hL1 : WordPowerSeries.mapAlgHom f univLeftSeries = ((dmZeroEquivAlgHom _).symm rhs).1 := by
      rw [univLeftSeries, mapAlgHom_comp_eq]
      have h : f.comp (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := A) (B := A)) =
          rhs := by ext x; simp [f, rhs]
      rw [h]; rfl
    have hL2 : WordPowerSeries.mapAlgHom f univRightSeries = 1 := by
      have hcomp : f.comp (Algebra.TensorProduct.includeRight (R := ℚ) (A := A) (B := A)) =
          (Algebra.TensorProduct.includeRight (R := ℚ) (A := A) (B := ℚ)).comp goncharovCounit := by
        ext x; simp [f]
      rw [univRightSeries, mapAlgHom_comp_eq, hcomp, ← mapAlgHom_comp_eq]
      change WordPowerSeries.mapAlgHom
        (Algebra.TensorProduct.includeRight (R := ℚ) (A := A) (B := ℚ))
        ((dmZeroEquivAlgHom ℚ).symm goncharovCounit).1 = 1
      rw [dmZeroEquivAlgHom_symm_goncharovCounit, map_one]
    rw [hL1, hL2, iharaMul_one])

/-- Genuine Mathlib `Coalgebra ℚ` structure on `FormalMZVZeroAlgebra` via Goncharov's coproduct
and counit. -/
@[expose, reducible] noncomputable def goncharovCoalgebraOfClosed
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) :
    Coalgebra ℚ FormalMZVZeroAlgebra where
  comul := (goncharovComulOfClosed hmul).toLinearMap
  counit := goncharovCounit.toLinearMap
  coassoc := goncharovComulOfClosed_coassoc hmul
  rTensor_counit_comp_comul := goncharovComulOfClosed_rTensor_counit hmul
  lTensor_counit_comp_comul := goncharovComulOfClosed_lTensor_counit hmul

/-- Genuine Mathlib `Bialgebra ℚ` structure on `FormalMZVZeroAlgebra`. -/
@[expose, reducible] noncomputable def goncharovBialgebraOfClosed
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)) :
    Bialgebra ℚ FormalMZVZeroAlgebra :=
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  Bialgebra.mk' ℚ FormalMZVZeroAlgebra
    goncharovCounit.map_one (fun {_ _} ↦ goncharovCounit.map_mul _ _)
    (goncharovComulOfClosed hmul).map_one
    (fun {_ _} ↦ (goncharovComulOfClosed hmul).map_mul _ _)

/-- Left antipode identity for Goncharov's Hopf algebra. -/
theorem goncharovAntipodeOfClosed_rTensor_comul
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (hinv : IsInDMZero (iharaInv univFormalMZVZeroSeries)) :
    LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
      (goncharovAntipodeOfClosed hinv).toLinearMap.rTensor FormalMZVZeroAlgebra ∘ₗ
      (goncharovComulOfClosed hmul).toLinearMap =
      Algebra.linearMap ℚ FormalMZVZeroAlgebra ∘ₗ goncharovCounit.toLinearMap := by
  let A := FormalMZVZeroAlgebra
  let S := goncharovAntipodeOfClosed hinv
  let f : TensorProduct ℚ A A →ₐ[ℚ] A :=
    (Algebra.TensorProduct.lmul' ℚ (S := A)).comp
      (Algebra.TensorProduct.map S (AlgHom.id ℚ A))
  let rhs : A →ₐ[ℚ] A := (Algebra.ofId ℚ A).comp goncharovCounit
  exact comp_goncharovComulOfClosed_toLinearMap_eq hmul f rhs (by
    have hL1 : WordPowerSeries.mapAlgHom f univLeftSeries = iharaInv univFormalMZVZeroSeries := by
      rw [← dmZeroEquivAlgHom_symm_goncharovAntipodeOfClosed hinv, univLeftSeries,
        mapAlgHom_comp_eq]
      have h : f.comp (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := A) (B := A)) =
          S := by ext x; simp [f]
      rw [h]; rfl
    have hL2 : WordPowerSeries.mapAlgHom f univRightSeries = univFormalMZVZeroSeries := by
      rw [univRightSeries, mapAlgHom_comp_eq]
      have hid : f.comp (Algebra.TensorProduct.includeRight (R := ℚ) (A := A) (B := A)) =
          AlgHom.id ℚ A := by ext x; simp [f]
      rw [hid]; ext w; rfl
    rw [dmZeroEquivAlgHom_symm_comp, dmZeroEquivAlgHom_symm_goncharovCounit, map_one, hL1, hL2,
      iharaInv_iharaMul_self isInDMZero_univFormalMZVZeroSeries.1.coeff_nil])

/-- Right antipode identity for Goncharov's Hopf algebra. -/
theorem goncharovAntipodeOfClosed_lTensor_comul
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (hinv : IsInDMZero (iharaInv univFormalMZVZeroSeries)) :
    LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
      (goncharovAntipodeOfClosed hinv).toLinearMap.lTensor FormalMZVZeroAlgebra ∘ₗ
      (goncharovComulOfClosed hmul).toLinearMap =
      Algebra.linearMap ℚ FormalMZVZeroAlgebra ∘ₗ goncharovCounit.toLinearMap := by
  let A := FormalMZVZeroAlgebra
  let S := goncharovAntipodeOfClosed hinv
  let f : TensorProduct ℚ A A →ₐ[ℚ] A :=
    (Algebra.TensorProduct.lmul' ℚ (S := A)).comp
      (Algebra.TensorProduct.map (AlgHom.id ℚ A) S)
  let rhs : A →ₐ[ℚ] A := (Algebra.ofId ℚ A).comp goncharovCounit
  exact comp_goncharovComulOfClosed_toLinearMap_eq hmul f rhs (by
    have hL1 : WordPowerSeries.mapAlgHom f univLeftSeries = univFormalMZVZeroSeries := by
      rw [univLeftSeries, mapAlgHom_comp_eq]
      have hid : f.comp (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := A) (B := A)) =
          AlgHom.id ℚ A := by ext x; simp [f]
      rw [hid]; ext w; rfl
    have hL2 : WordPowerSeries.mapAlgHom f univRightSeries = iharaInv univFormalMZVZeroSeries := by
      rw [← dmZeroEquivAlgHom_symm_goncharovAntipodeOfClosed hinv, univRightSeries,
        mapAlgHom_comp_eq]
      have h : f.comp (Algebra.TensorProduct.includeRight (R := ℚ) (A := A) (B := A)) =
          S := by ext x; simp [f]
      rw [h]; rfl
    rw [dmZeroEquivAlgHom_symm_comp, dmZeroEquivAlgHom_symm_goncharovCounit, map_one, hL1, hL2,
      iharaMul_iharaInv_self isInDMZero_univFormalMZVZeroSeries.1.coeff_nil])

/-- Genuine Mathlib `HopfAlgebra ℚ` structure on `FormalMZVZeroAlgebra` (Goncharov's Hopf algebra,
Racinet 2002 / Burgos Gil–Fresán Prop. 3.418) from closure of universal $\mathsf{DM}_0$ series. -/
@[expose, reducible] noncomputable def goncharovHopfAlgebraOfClosed
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    (hinv : IsInDMZero (iharaInv univFormalMZVZeroSeries)) :
    let _ : Bialgebra ℚ FormalMZVZeroAlgebra := goncharovBialgebraOfClosed hmul
    HopfAlgebra ℚ FormalMZVZeroAlgebra :=
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  let _ : Bialgebra ℚ FormalMZVZeroAlgebra := goncharovBialgebraOfClosed hmul
  { antipode := (goncharovAntipodeOfClosed hinv).toLinearMap
    mul_antipode_rTensor_comul := goncharovAntipodeOfClosed_rTensor_comul hmul hinv
    mul_antipode_lTensor_comul := goncharovAntipodeOfClosed_lTensor_comul hmul hinv }

private noncomputable def tensorCAlgHom :
    TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra →ₐ[ℚ]
      Polynomial (TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra) :=
  Polynomial.CAlgHom

private noncomputable def weightPolyPiece
    (ι : FormalMZVZeroAlgebra →ₐ[ℚ] TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra)
    (n : ℕ) :
    formalMZVZeroWeight n →ₗ[ℚ]
      Polynomial (TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra) where
  toFun x := tensorCAlgHom (ι x.1) * Polynomial.X ^ n
  map_add' x y := by simp [map_add, add_mul]
  map_smul' r x := by
    change tensorCAlgHom (ι (r • x.1)) * Polynomial.X ^ n =
      r • (tensorCAlgHom (ι x.1) * Polynomial.X ^ n)
    rw [map_smul, map_smul, smul_mul_assoc]

private noncomputable def weightPolyAlgHom
    (ι : FormalMZVZeroAlgebra →ₐ[ℚ] TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra) :
    FormalMZVZeroAlgebra →ₐ[ℚ]
      Polynomial (TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra) :=
  (DirectSum.toAlgebra ℚ (fun n ↦ formalMZVZeroWeight n) (weightPolyPiece ι)
    (by
      change tensorCAlgHom (ι 1) * Polynomial.X ^ 0 = 1
      simp)
    (fun {i j} xi xj ↦ by
      change tensorCAlgHom (ι (xi.1 * xj.1)) * Polynomial.X ^ (i + j) =
        (tensorCAlgHom (ι xi.1) * Polynomial.X ^ i) * (tensorCAlgHom (ι xj.1) * Polynomial.X ^ j)
      rw [map_mul, map_mul, pow_add]; ring)).comp
    (DirectSum.decomposeAlgEquiv formalMZVZeroWeight).toAlgHom

private lemma weightPolyAlgHom_apply_of_mem
    (ι : FormalMZVZeroAlgebra →ₐ[ℚ] TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra)
    {n : ℕ} {x : FormalMZVZeroAlgebra} (hx : x ∈ formalMZVZeroWeight n) :
    weightPolyAlgHom ι x = Polynomial.C (ι x) * Polynomial.X ^ n := by
  change (DirectSum.toAddMonoid fun k ↦ (weightPolyPiece ι k).toAddMonoidHom)
      (DirectSum.decompose formalMZVZeroWeight x) = _
  rw [DirectSum.decompose_of_mem formalMZVZeroWeight hx, DirectSum.toAddMonoid_of]; rfl

private noncomputable def tensorWeightPolyHom :
    TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra →ₐ[ℚ]
      Polynomial (TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra) :=
  Algebra.TensorProduct.lift
    (weightPolyAlgHom (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)
      (A := FormalMZVZeroAlgebra) (B := FormalMZVZeroAlgebra)))
    (weightPolyAlgHom (Algebra.TensorProduct.includeRight (R := ℚ)
      (A := FormalMZVZeroAlgebra) (B := FormalMZVZeroAlgebra)))
    fun _ _ ↦ Commute.all _ _

private lemma coeff_tensorWeightPolyHom_mem (n : ℕ)
    (t : TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra) :
    (tensorWeightPolyHom t).coeff n ∈ formalMZVZeroTensorWeight n := by
  classical
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [← DirectSum.sum_support_decompose formalMZVZeroWeight a,
      ← DirectSum.sum_support_decompose formalMZVZeroWeight b,
      TensorProduct.sum_tmul, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    let ap := DirectSum.decompose formalMZVZeroWeight a p
    let bq := DirectSum.decompose formalMZVZeroWeight b q
    have htm : tensorWeightPolyHom (ap.1 ⊗ₜ[ℚ] bq.1) =
        Polynomial.C (ap.1 ⊗ₜ[ℚ] bq.1) * Polynomial.X ^ (p + q) := by
      rw [tensorWeightPolyHom, Algebra.TensorProduct.lift_tmul,
        weightPolyAlgHom_apply_of_mem _ ap.2, weightPolyAlgHom_apply_of_mem _ bq.2]
      calc (Polynomial.C (ap.1 ⊗ₜ[ℚ] (1 : FormalMZVZeroAlgebra)) * Polynomial.X ^ p) *
            (Polynomial.C ((1 : FormalMZVZeroAlgebra) ⊗ₜ[ℚ] bq.1) * Polynomial.X ^ q)
          = Polynomial.C ((ap.1 ⊗ₜ[ℚ] (1 : FormalMZVZeroAlgebra)) *
              ((1 : FormalMZVZeroAlgebra) ⊗ₜ[ℚ] bq.1)) * (Polynomial.X ^ p * Polynomial.X ^ q) :=
            by rw [map_mul]; ring
        _ = Polynomial.C (ap.1 ⊗ₜ[ℚ] bq.1) * Polynomial.X ^ (p + q) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← pow_add]
    change (tensorWeightPolyHom (ap.1 ⊗ₜ[ℚ] bq.1)).coeff n ∈ formalMZVZeroTensorWeight n
    rw [htm, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; exact tmul_mem_formalMZVZeroTensorWeight ap.2 bq.2
    · exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add, Polynomial.coeff_add]; exact Submodule.add_mem _ hx hy

/-- **Weight-grading compatibility of Goncharov's coproduct**: for every weight $n$ and every
$x \in \mathcal{Z}^f_{0, n}$, $\Delta(x) \in \bigoplus_{p + q = n} \mathcal{Z}^f_{0, p}
\otimes_{\mathbb{Q}} \mathcal{Z}^f_{0, q}$. -/
theorem goncharovComulOfClosed_mem_tensorWeight
    (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))
    {n : ℕ} {x : FormalMZVZeroAlgebra} (hx : x ∈ formalMZVZeroWeight n) :
    goncharovComulOfClosed hmul x ∈ formalMZVZeroTensorWeight n := by
  let Δ := goncharovComulOfClosed hmul
  have hpoly : ∀ w : List HoffmanLetter,
      tensorWeightPolyHom (Δ (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))) =
        tensorCAlgHom (Δ (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))) *
          Polynomial.X ^ w.length := by
    let P := Polynomial (TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra)
    have hL : WordPowerSeries.mapAlgHom tensorWeightPolyHom univLeftSeries =
        scaleSeries (Polynomial.X : P) (WordPowerSeries.mapAlgHom tensorCAlgHom univLeftSeries) :=
      WordPowerSeries.ext fun w ↦ by
        have hmem := formalMZVZeroQuot_mem_formalMZVZeroWeight
          (zetaShuffleFormal_ofWord_mem_formalMZVWeight w)
        simp only [WordPowerSeries.coeff_mapAlgHom, coeff_scaleSeries, univLeftSeries]
        change tensorWeightPolyHom (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))
            ⊗ₜ[ℚ] (1 : FormalMZVZeroAlgebra)) =
          Polynomial.X ^ w.length *
            Polynomial.C (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))
              ⊗ₜ[ℚ] (1 : FormalMZVZeroAlgebra))
        rw [tensorWeightPolyHom, Algebra.TensorProduct.lift_tmul,
          weightPolyAlgHom_apply_of_mem _ hmem, map_one, mul_one, mul_comm]
        rfl
    have hR : WordPowerSeries.mapAlgHom tensorWeightPolyHom univRightSeries =
        scaleSeries (Polynomial.X : P) (WordPowerSeries.mapAlgHom tensorCAlgHom univRightSeries) :=
      WordPowerSeries.ext fun w ↦ by
        have hmem := formalMZVZeroQuot_mem_formalMZVZeroWeight
          (zetaShuffleFormal_ofWord_mem_formalMZVWeight w)
        simp only [WordPowerSeries.coeff_mapAlgHom, coeff_scaleSeries, univRightSeries]
        change tensorWeightPolyHom ((1 : FormalMZVZeroAlgebra) ⊗ₜ[ℚ]
            formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
          Polynomial.X ^ w.length *
            Polynomial.C ((1 : FormalMZVZeroAlgebra) ⊗ₜ[ℚ]
              formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))
        rw [tensorWeightPolyHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
          weightPolyAlgHom_apply_of_mem _ hmem, mul_comm]
        rfl
    have hC1 : (WordPowerSeries.mapAlgHom tensorCAlgHom univLeftSeries).coeff [] = 1 := by
      rw [WordPowerSeries.coeff_mapAlgHom, univLeftSeries_coeff_nil, map_one]
    have hser : WordPowerSeries.mapAlgHom tensorWeightPolyHom
        (iharaMul univLeftSeries univRightSeries) =
        scaleSeries (Polynomial.X : P)
          (WordPowerSeries.mapAlgHom tensorCAlgHom (iharaMul univLeftSeries univRightSeries)) := by
      rw [mapAlgHom_iharaMul, hL, hR, ← scaleSeries_iharaMul Polynomial.X hC1,
        ← mapAlgHom_iharaMul]
    intro w
    have hval : Δ (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
        (iharaMul univLeftSeries univRightSeries).coeff w := by
      rw [← dmZeroEquivAlgHom_symm_goncharovComulOfClosed hmul]; rfl
    rw [hval]
    have hw := congrArg (fun S : DoubleShuffleSeries P ↦ S.coeff w) hser
    simp only [WordPowerSeries.coeff_mapAlgHom, coeff_scaleSeries] at hw
    rw [hw, mul_comm]
  rcases mem_formalMZVZeroWeight_iff.mp hx with ⟨y, hy, rfl⟩
  rcases mem_formalMZVWeight_iff.mp hy with ⟨s, hs, rfl⟩
  have heq : tensorWeightPolyHom (Δ (formalMZVZeroQuot (zetaShuffleFormal s))) =
      tensorCAlgHom (Δ (formalMZVZeroQuot (zetaShuffleFormal s))) *
        Polynomial.X ^ n := by
    rw [ShuffleAlgebra.eq_sum_support s, map_sum, map_sum, map_sum, map_sum, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hlen : w.length = n := hs w hw
    rw [map_smul, map_smul, map_smul, map_smul, hpoly w, hlen, map_smul, smul_mul_assoc]
  have hcoeff := coeff_tensorWeightPolyHom_mem n
    (Δ (formalMZVZeroQuot (zetaShuffleFormal s)))
  rw [heq] at hcoeff
  change (Polynomial.C (Δ (formalMZVZeroQuot (zetaShuffleFormal s))) *
    Polynomial.X ^ n).coeff n ∈ formalMZVZeroTensorWeight n at hcoeff
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hcoeff
  exact hcoeff

end GoncharovHopfAlgebra

/-! ### Section 3: Nonemptiness of $\mathsf{DM}_\mu(R)$ from Tensor Decomposition -/

section NonemptinessFromTensor

/-- Given any Lie subalgebra $L \subseteq \mathrm{IharaLie}$ and a $\mathbb{Q}$-algebra isomorphism
$\mathcal{Z}^f \simeqₐ[\mathbb{Q}] \mathbb{Q}[X] \otimes_{\mathbb{Q}} \mathcal{U}(L)^\vee$ sending
$\zeta^f(2)$ to $X \otimes 1$, the set $\mathsf{DM}_\mu(R)$ is nonempty for every commutative
$\mathbb{Q}$-algebra $R$ and every $\mu \in R$. -/
theorem nonempty_doubleShuffleLambdaSet_of_algEquiv {L : LieSubalgebra ℚ IharaLie}
    (e : FormalMZVAlgebra ≃ₐ[ℚ] TensorProduct ℚ (Polynomial ℚ) (GradedDualUEA L))
    (he : e (zetaFormal [2]) = Polynomial.X ⊗ₜ[ℚ] 1)
    (R : Type*) [CommRing R] [Algebra ℚ R] (μ : R) :
    Nonempty (DoubleShuffleLambdaSet R μ) := by
  let evalPoly : Polynomial ℚ →ₐ[ℚ] R := Polynomial.aeval μ
  let evalDual : GradedDualUEA L →ₐ[ℚ] R :=
    (Algebra.ofId ℚ R).comp (GradedDualUEA.counit L)
  let evalTensor : TensorProduct ℚ (Polynomial ℚ) (GradedDualUEA L) →ₐ[ℚ] R :=
    Algebra.TensorProduct.lift evalPoly evalDual fun _ _ ↦ Commute.all _ _
  let g : FormalMZVAlgebra →ₐ[ℚ] R := evalTensor.comp e.toAlgHom
  refine ⟨⟨((dmEquivAlgHom R).symm g).1, ((dmEquivAlgHom R).symm g).2, ?_⟩⟩
  change g (zetaShuffleFormal (ShuffleAlgebra.ofWord [.x, .y])) = μ
  rw [← zetaFormal_two_eq]
  change evalTensor (e (zetaFormal [2])) = μ
  rw [he, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  exact Polynomial.aeval_X μ

end NonemptinessFromTensor

/-! ### Section 4: Base Cases and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- **Base Case 1**: the identity element $1 \in \mathsf{DM}_0(R)$ is closed under the Ihara
product with itself ($1 \circledast 1 = 1 \in \mathsf{DM}_0(R)$) and under Ihara inversion
($1^{\circledast -1} = 1 \in \mathsf{DM}_0(R)$) over every commutative $\mathbb{Q}$-algebra $R$.
-/
theorem iharaMul_one_mem_dmZero (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsInDMZero (iharaMul (1 : DoubleShuffleSeries R) 1) ∧
      IsInDMZero (iharaInv (1 : DoubleShuffleSeries R)) := by
  refine ⟨by rw [one_iharaMul]; exact isInDMZero_one, ?_⟩
  have hinv : iharaInv (1 : DoubleShuffleSeries R) = 1 := by
    have h := iharaMul_iharaInv_self (R := R) (G := 1) (by simp)
    rwa [one_iharaMul] at h
  rw [hinv]; exact isInDMZero_one

/-- **Base Case 2**: the linearized double shuffle space $\mathfrak{dm}_0$ vanishes in weights
$0, 1, 2$. -/
theorem dm0Weight_zero_one_two_eq_bot :
    dm0Weight 0 = ⊥ ∧ dm0Weight 1 = ⊥ ∧ dm0Weight 2 = ⊥ :=
  ⟨dm0Weight_le_two_eq_bot (by omega), dm0Weight_le_two_eq_bot (by omega),
   dm0Weight_le_two_eq_bot (by omega)⟩

/-- **Additivity of the $(x y)$-coefficient under $\circledast$ on $\mathsf{DM}_\mu(R)$**:
if $G \in \mathsf{DM}_{\mu_1}(R)$ and $H \in \mathsf{DM}_{\mu_2}(R)$, then
$(G \circledast H \mid x y) = \mu_1 + \mu_2$. -/
theorem iharaMul_coeff_x_y_of_isInDMLambda {R : Type*} [CommRing R] [Algebra ℚ R]
    {μ₁ μ₂ : R} {G H : DoubleShuffleSeries R}
    (hG : IsInDMLambda μ₁ G) (hH : IsInDMLambda μ₂ H) :
    (iharaMul G H).coeff [.x, .y] = μ₁ + μ₂ := by
  rw [iharaMul_coeff_x_y_of_degOne_zero hG.1.coeff_nil hH.1.coeff_nil hG.1.1 hH.1.1 hH.1.2.1,
    hG.2, hH.2]

/-- **Sharpness counterexample ($\mu = 0$ is necessary for $\circledast$-closure)**:
for every commutative $\mathbb{Q}$-algebra $R$ and every nonzero $\mu \in R$, if
$G, H \in \mathsf{DM}_\mu(R)$, then $G \circledast H \notin \mathsf{DM}_\mu(R)$ because
$(G \circledast H \mid x y) = \mu + \mu \neq \mu$. -/
theorem not_isInDMLambda_iharaMul_of_ne_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {μ : R} (hμ : μ ≠ 0) {G H : DoubleShuffleSeries R}
    (hG : IsInDMLambda μ G) (hH : IsInDMLambda μ H) :
    ¬ IsInDMLambda μ (iharaMul G H) := by
  intro hGH
  have h1 := iharaMul_coeff_x_y_of_isInDMLambda hG hH
  have h2 : μ + μ = μ := h1.symm.trans hGH.2
  exact hμ (by simpa using congrArg (· - μ) h2)

end BaseCasesAndSharpness

end PaperLib.MultipleZeta
