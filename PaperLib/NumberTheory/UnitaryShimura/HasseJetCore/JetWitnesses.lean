module

public import PaperLib.NumberTheory.UnitaryShimura.HasseJetCore.StrataHasseForm
public import PaperLib.NumberTheory.UnitaryShimura.HasseJetCore.TaylorJetDet

/-!
# Unitary Strata Jet Witnesses and Shared-Carrier Sharpness Counterexamples

Unconditional formal Serre--Tate deformation witnesses across unitary signatures $(1, 1)$, $(2, 1)$,
and $(2, 2)$ over $\mathbb{Z}/p\mathbb{Z}$ (including explicit prime specializations at $p = 3$ and
$p = 5$), together with shared-carrier sharpness counterexamples establishing the necessity of each
structural hypothesis in the Katz--Goldring--Koskivirta Hasse jet calculus (J.-P. Serre and
J. Tate 1968, *Ann. of Math.* (2) 88, pp. 492--517, N. M. Katz 1973, Springer Lecture Notes in
Mathematics 350, pp. 69--190, W. Goldring and J.-S. Koskivirta 2019, *Invent. Math.* 217,
pp. 887--984):

1. **Cauchy order-vanishing product lemmas and constant unit $\mathrm{GL}_1$ gauges**
   (`coeff_mul_eq_zero_of_right_vanish_order`, `coeff_mul_of_right_vanish_order`, `unitConstGL`):
   reusable Cauchy-product extraction of leading homogeneous and squarefree multi-index Taylor
   coefficients of $f \cdot g$ when $g$ vanishes to order $\ge |\alpha|$, plus explicit scalar
   $\mathrm{GL}_{\mathrm{Unit}}$ gauges over $R[\![ X_\sigma ]\!]$.
2. **Signature-$(1, 1)$ corank-$1$ non-diagonal torus deformation witnesses**
   (`sig11TorusAnchor`, `sig11TorusBlockMatrix`, `sig11Torus_isAnchoredStrataBlock`,
   `sig11Torus_isTransverseSerreTateJet`, `sig11Torus_cotangent_and_augIdeal`,
   `sig11Torus_zmod3_levi_witness`, `sig11Torus_zmod5_levi_witness`): non-constant torus anchor
   $A = (q_{0,0})$ with off-diagonal coupling $B = (q_{0,0})$, $C = 1$, $D = (q_{0,0})$, inhabiting
   `IsAnchoredStrataBlock`, `IsTransverseSerreTateJet`, `serreTateCotangentMap`,
   `serreTateAugIdeal`, `adjugateTracePairing`, and Frobenius-Levi covariance at $p = 3, 5$.
3. **Picard signature-$(2, 1)$ corank-$1$ and corank-$2$ unitary witnesses**
   (`sig21CoupledBlockMatrix`, `sig21Coupled_isAnchoredStrataBlock`,
   `sig21Coupled_isTransverse_firstRay`, `sig21Coupled_isTransverse_secondRay`,
   `sig21UpperTriJetTuple`, `sig21CorankTwoBlockMatrix`, `sig21CorankTwo_isAnchored_and_transverse`,
   `sig21Picard_zmod3_witness`, `sig21Picard_zmod5_witness`): rank-$2$ corank-$1$ and rank-$1$
   corank-$2$ families over $\mathbb{Z}/p\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z}$, and
   $\mathbb{Z}/5\mathbb{Z}$.
4. **Signature-$(2, 2)$ $4 \times 4$ corank-$2$ generic-Schur unitary witnesses**
   (`sig22BlockAnchor`, `sig22GenericLinearMatrix`, `sig22FullBlockMatrix`,
   `sig22FullBlock_isAnchoredStrataBlock`, `sig22FullBlock_diag_isTransverse`,
   `sig22FullBlock_orderTwo_vanishing`, `sig22FullBlock_mixedJet_eq_one`,
   `sig22FullBlock_zmod3_witness`, `sig22FullBlock_zmod5_witness`): $4 \times 4$ non-block-diagonal
   unitary deformation with Schur complement $\bigl(\begin{smallmatrix} X_{0,0} & X_{0,1} \\
   X_{1,0} & X_{1,1} \end{smallmatrix}\bigr)$, order-$2$ vanishing, and unit mixed order-$2$ jet.
5. **Shared-carrier sharpness counterexamples**
   (`quadraticTangentialMatrix_jet_vanishing_sharpness`,
   `quadraticTangentialMatrix_not_transverse_and_mem_augSq`,
   `frobeniusPowerMatrix_charP_sharpness`, `frobeniusPowerMatrix_charZero_contrast`,
   `degenerateAnchor_schur_factorization_fails`, `degenerateAnchor_differential_formula_fails`):
   proving necessity of first-order jet transversality, necessity of prime characteristic $p$ for
   Frobenius-power jet annihilation, and necessity of `IsUnit (originEvalMatrix A).det` for Schur
   strata determinant factorization.

## Main declarations

* `coeff_mul_eq_zero_of_right_vanish_order`, `coeff_mul_of_right_vanish_order`
* `sig11TorusBlockMatrix`, `sig11Torus_isAnchoredStrataBlock`,
  `sig11Torus_isTransverseSerreTateJet`, `sig11Torus_zmod3_levi_witness`
* `sig21CoupledBlockMatrix`, `sig21CorankTwoBlockMatrix`,
  `sig21CorankTwo_isAnchored_and_transverse`
* `sig22FullBlockMatrix`, `sig22FullBlock_isAnchoredStrataBlock`,
  `sig22FullBlock_mixedJet_eq_one`
* `quadraticTangentialMatrix_jet_vanishing_sharpness`, `frobeniusPowerMatrix_charP_sharpness`,
  `frobeniusPowerMatrix_charZero_contrast`, `degenerateAnchor_schur_factorization_fails`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.HasseJetTransversality

open Finset Finsupp Matrix MvPowerSeries
open NumberTheory.UnitaryShimura.VerschiebungRankLocus

/-! ### Part 1: Cauchy Order-Vanishing Product Extraction & Scalar GL_1 Gauges -/

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instCharPMvPowerSeriesJW {σ R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (MvPowerSeries σ R) p := by
  refine ⟨fun n ↦ ?_⟩
  have hcast : (n : MvPowerSeries σ R) = MvPowerSeries.C (n : R) := by
    rw [MvPowerSeries.c_eq_algebraMap, map_natCast]
  rw [hcast, ← map_zero MvPowerSeries.C, MvPowerSeries.C_inj]
  exact CharP.cast_eq_zero_iff R p n

section CauchyOrderExtractionAndGauge

/-- Multiplying any formal power series $f$ on the right by a series $g$ vanishing to total order
$\ge c$ preserves vanishing of all Taylor coefficients in degree $< c$. -/
theorem coeff_mul_eq_zero_of_right_vanish_order {σ R : Type*} [CommRing R]
    (f : MvPowerSeries σ R) {g : MvPowerSeries σ R} {c : ℕ}
    (hg : ∀ β : σ →₀ ℕ, β.degree < c → MvPowerSeries.coeff β g = 0)
    {α : σ →₀ ℕ} (hα : α.degree < c) :
    MvPowerSeries.coeff α (f * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp_eq : p.1 + p.2 = α := Finset.mem_antidiagonal.mp hp
  have hdeg : p.1.degree + p.2.degree = α.degree := by
    rw [← map_add Finsupp.degree, hp_eq]
  have hp2_lt : p.2.degree < c := by omega
  rw [hg p.2 hp2_lt, mul_zero]

/-- **Leading-Order Cauchy Multiplier Law**: if $g \in R[\![ X_\sigma ]\!]$ vanishes in
all total degrees strictly below $|\alpha|$, then for every $f \in R[\![ X_\sigma ]\!]$,
`MvPowerSeries.coeff α (f * g) = originEval f * MvPowerSeries.coeff α g`. -/
theorem coeff_mul_of_right_vanish_order {σ R : Type*} [CommRing R]
    (f : MvPowerSeries σ R) {g : MvPowerSeries σ R} {α : σ →₀ ℕ}
    (hg : ∀ β : σ →₀ ℕ, β.degree < α.degree → MvPowerSeries.coeff β g = 0) :
    MvPowerSeries.coeff α (f * g) = originEval f * MvPowerSeries.coeff α g := by
  classical
  rw [MvPowerSeries.coeff_mul]
  let p₀ : (σ →₀ ℕ) × (σ →₀ ℕ) := (0, α)
  have hp₀ : p₀ ∈ Finset.antidiagonal α := by
    rw [Finset.mem_antidiagonal, zero_add]
  rw [Finset.sum_eq_single p₀]
  · change MvPowerSeries.coeff 0 f * MvPowerSeries.coeff α g = _
    rw [coeff_zero_eq_constantCoeff_apply, ← originEval_apply]
  · intro p hp hp_ne
    have hp_eq : p.1 + p.2 = α := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 0
    · have hp2 : p.2 = α := by
        rw [hp1, zero_add] at hp_eq
        exact hp_eq
      exact absurd (Prod.ext hp1 hp2) hp_ne
    · have hp1_pos : 0 < p.1.degree :=
        Nat.pos_of_ne_zero fun hz ↦ hp1 ((Finsupp.degree_eq_zero_iff p.1).mp hz)
      have hdeg : p.1.degree + p.2.degree = α.degree := by
        rw [← map_add Finsupp.degree, hp_eq]
      have hp2_lt : p.2.degree < α.degree := by omega
      rw [hg p.2 hp2_lt, mul_zero]
  · intro hnot
    exact absurd hp₀ hnot

/-- Constant scalar gauge in $\mathrm{GL}_{\mathrm{Unit}}(R[\![ X_\sigma ]\!])$
associated to a unit $u \in R^\times$. -/
noncomputable def unitConstGL {σ R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup Unit (MvPowerSeries σ R) where
  val := Matrix.of fun _ _ ↦ MvPowerSeries.C (u : R)
  inv := Matrix.of fun _ _ ↦ MvPowerSeries.C (↑u⁻¹ : R)
  val_inv := by
    ext a b
    cases a
    cases b
    simp [Matrix.mul_apply, ← map_mul]
  inv_val := by
    ext a b
    cases a
    cases b
    simp [Matrix.mul_apply, ← map_mul]

@[scoped simp] theorem unitConstGL_val_apply {σ R : Type*} [CommRing R] (u : Rˣ) (a b : Unit) :
    (unitConstGL (σ := σ) u).val a b = MvPowerSeries.C (u : R) := rfl

@[scoped simp] theorem unitConstGL_inv_apply {σ R : Type*} [CommRing R] (u : Rˣ) (a b : Unit) :
    (unitConstGL (σ := σ) u).inv a b = MvPowerSeries.C (↑u⁻¹ : R) := rfl

theorem det_originEvalMatrix_unitConstGL_val {σ R : Type*} [CommRing R] (u : Rˣ) :
    (originEvalMatrix (unitConstGL (σ := σ) u).val).det = (u : R) := by
  rw [Matrix.det_unique, originEvalMatrix_apply, unitConstGL_val_apply, originEval_C]

theorem det_originEvalMatrix_unitConstGL_inv {σ R : Type*} [CommRing R] (u : Rˣ) :
    (originEvalMatrix (unitConstGL (σ := σ) u).inv).det = (↑u⁻¹ : R) := by
  rw [Matrix.det_unique, originEvalMatrix_apply, unitConstGL_inv_apply, originEval_C]

end CauchyOrderExtractionAndGauge

/-! ### Part 2: Signature-(1, 1) Corank-1 Non-Diagonal Torus Deformation Family -/

section Sig11CorankOneWitness

/-- Unique Serre--Tate coordinate slice $\iota_{1,1} : \mathrm{Unit} \to
\mathrm{UnitarySerreTateIdx}\,1\,1$ selecting $(0, 0)$. -/
def sig11CoordSlice : Unit → UnitarySerreTateIdx 1 1 :=
  fun _ ↦ ((0 : Fin 1), (0 : Fin 1))

theorem sig11CoordSlice_def :
    sig11CoordSlice = fun _ : Unit ↦ ((0 : Fin 1), (0 : Fin 1)) := rfl

theorem sig11CoordSlice_injective : Function.Injective sig11CoordSlice := by
  intro a b _
  exact Subsingleton.elim a b

/-- Non-constant $1 \times 1$ formal torus anchor block $A = (q_{0,0})$ on signature $(1, 1)$ over
$\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def sig11TorusAnchor (p : ℕ) :
    Matrix Unit Unit (MvPowerSeries (UnitarySerreTateIdx 1 1) (ZMod p)) :=
  Matrix.of fun _ _ ↦ unitaryTorusParam 1 1 0 0

theorem sig11TorusAnchor_def (p : ℕ) :
    sig11TorusAnchor p = Matrix.of fun _ _ ↦ unitaryTorusParam 1 1 0 0 := rfl

@[scoped simp] theorem sig11TorusAnchor_apply (p : ℕ) (a b : Unit) :
    sig11TorusAnchor p a b = unitaryTorusParam 1 1 0 0 := rfl

/-- Non-diagonal $2 \times 2$ (`Unit ⊕ Unit`) signature-$(1, 1)$ Verschiebung deformation
$\begin{pmatrix} q_{0,0} & q_{0,0} \\ 1 & q_{0,0} \end{pmatrix}$ over $\mathbb{Z}/p\mathbb{Z}$,
whose special fiber $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ has rank $1$ and corank $1$. -/
noncomputable def sig11TorusBlockMatrix (p : ℕ) :
    Matrix (Unit ⊕ Unit) (Unit ⊕ Unit)
      (MvPowerSeries (UnitarySerreTateIdx 1 1) (ZMod p)) :=
  Matrix.fromBlocks (sig11TorusAnchor p) (sig11TorusAnchor p) 1 (sig11TorusAnchor p)

theorem sig11TorusBlockMatrix_def (p : ℕ) :
    sig11TorusBlockMatrix p =
      Matrix.fromBlocks (sig11TorusAnchor p) (sig11TorusAnchor p) 1 (sig11TorusAnchor p) := rfl

/-- Special-fiber anchor evaluation `originEvalMatrix (sig11TorusAnchor p) = 1`. -/
theorem originEvalMatrix_sig11TorusAnchor (p : ℕ) :
    originEvalMatrix (sig11TorusAnchor p) = 1 := by
  ext a b
  cases a
  cases b
  rw [originEvalMatrix_apply, sig11TorusAnchor_apply, unitaryTorusParam_def,
    originEval_torusParam, Matrix.one_apply_eq]

/-- Unit special-fiber anchor determinant for `sig11TorusAnchor p`. -/
theorem isUnit_originEval_det_sig11TorusAnchor (p : ℕ) [Fact p.Prime] :
    IsUnit (originEvalMatrix (sig11TorusAnchor p)).det := by
  rw [originEvalMatrix_sig11TorusAnchor, Matrix.det_one]
  exact isUnit_one

/-- Exact Schur matrix `strataSchurMatrix (sig11TorusAnchor p) (sig11TorusAnchor p) 1
(sig11TorusAnchor p) = (X_{(0,0)})` via cancellation $1 \cdot A^{-1} \cdot A = 1$. -/
theorem strataSchurMatrix_sig11Torus (p : ℕ) [Fact p.Prime] :
    strataSchurMatrix (sig11TorusAnchor p) (sig11TorusAnchor p) 1 (sig11TorusAnchor p) =
      Matrix.of fun _ _ ↦ MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) := by
  have hA : IsUnit (sig11TorusAnchor p).det :=
    (isUnit_det_iff_isUnit_det_originEvalMatrix (sig11TorusAnchor p)).mpr
      (isUnit_originEval_det_sig11TorusAnchor p)
  rw [strataSchurMatrix_eq_sub, Matrix.one_mul,
    Matrix.nonsing_inv_mul (sig11TorusAnchor p) hA]
  ext a b
  cases a
  cases b
  rw [Matrix.sub_apply, sig11TorusAnchor_apply, Matrix.one_apply_eq, unitaryTorusParam_def,
    serreTateTorusParam_def, add_sub_cancel_left, Matrix.of_apply]

/-- Exact strata Hasse series `X_{(0,0)}` and full determinant `q_{0,0} * X_{(0,0)}` for the
signature-$(1, 1)$ non-diagonal torus family. -/
theorem strataHasseSeries_and_det_sig11Torus (p : ℕ) [Fact p.Prime] :
    strataHasseSeries (sig11TorusAnchor p) (sig11TorusAnchor p) 1 (sig11TorusAnchor p) =
        MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) ∧
      (sig11TorusBlockMatrix p).det =
        unitaryTorusParam 1 1 0 0 * MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) := by
  have hH :
      strataHasseSeries (sig11TorusAnchor p) (sig11TorusAnchor p) 1 (sig11TorusAnchor p) =
        MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) := by
    rw [strataHasseSeries_unique, strataSchurMatrix_sig11Torus, Matrix.of_apply]
  refine ⟨hH, ?_⟩
  rw [sig11TorusBlockMatrix_def,
    det_fromBlocks_eq_mul_strataHasseSeries (isUnit_originEval_det_sig11TorusAnchor p),
    Matrix.det_unique, sig11TorusAnchor_apply, hH]

/-- Unconditional producer for `IsAnchoredStrataBlock` on signature $(1, 1)$ with non-constant
formal torus anchor $A = (q_{0,0})$. -/
theorem sig11Torus_isAnchoredStrataBlock (p : ℕ) [Fact p.Prime] :
    IsAnchoredStrataBlock (sig11TorusAnchor p) (sig11TorusAnchor p) 1 (sig11TorusAnchor p) := by
  rw [isAnchoredStrataBlock_iff]
  refine ⟨isUnit_originEval_det_sig11TorusAnchor p, ?_⟩
  rw [strataSchurMatrix_sig11Torus]
  ext a b
  rw [originEvalMatrix_apply, Matrix.of_apply, originEval_X, Matrix.zero_apply]

/-- Unconditional producer for `IsTransverseSerreTateJet` on signature $(1, 1)$ induced by the
corank-$1$ strata Hasse series of `sig11TorusBlockMatrix p`. -/
theorem sig11Torus_isTransverseSerreTateJet (p : ℕ) [Fact p.Prime] :
    IsTransverseSerreTateJet sig11CoordSlice
        (fun _ : Unit ↦
          strataHasseSeries (sig11TorusAnchor p) (sig11TorusAnchor p) 1 (sig11TorusAnchor p)) ∧
      serreTateJacobianDet sig11CoordSlice
        (fun _ : Unit ↦
          strataHasseSeries (sig11TorusAnchor p) (sig11TorusAnchor p) 1 (sig11TorusAnchor p)) =
        1 := by
  have hH := (strataHasseSeries_and_det_sig11Torus p).1
  have hfn :
      (fun _ : Unit ↦
        strataHasseSeries (sig11TorusAnchor p) (sig11TorusAnchor p) 1 (sig11TorusAnchor p)) =
        fun a : Unit ↦ MvPowerSeries.X (sig11CoordSlice a) := by
    ext a
    rw [hH, sig11CoordSlice_def]
  have hdet :
      serreTateJacobianDet sig11CoordSlice
        (fun _ : Unit ↦
          strataHasseSeries (sig11TorusAnchor p) (sig11TorusAnchor p) 1 (sig11TorusAnchor p)) =
        1 := by
    rw [hfn, serreTateJacobianDet_X sig11CoordSlice_injective]
  refine ⟨?_, hdet⟩
  rw [isTransverseSerreTateJet_iff, hdet]
  refine ⟨fun _ ↦ ?_, isUnit_one⟩
  rw [hH, originEval_X]

/-- Bijectivity of `serreTateCotangentMap`, unit `unitarySerreTateDeriv` jet, unit
`adjugateTracePairing`, and augmentation-square separation for `sig11TorusBlockMatrix p`. -/
theorem sig11Torus_cotangent_and_augIdeal (p : ℕ) [Fact p.Prime] :
    Function.Bijective
        (serreTateCotangentMap sig11CoordSlice
          (fun _ : Unit ↦
            strataHasseSeries (sig11TorusAnchor p) (sig11TorusAnchor p) 1
              (sig11TorusAnchor p))) ∧
      originEval (unitarySerreTateDeriv 1 1 0 0 (sig11TorusBlockMatrix p).det) = 1 ∧
      adjugateTracePairing (originEvalMatrix (sig11TorusBlockMatrix p))
        (serreTateMatrixJet ((0 : Fin 1), (0 : Fin 1)) (sig11TorusBlockMatrix p)) = 1 ∧
      (sig11TorusBlockMatrix p).det ∈
        serreTateAugIdeal (UnitarySerreTateIdx 1 1) (ZMod p) ∧
      (sig11TorusBlockMatrix p).det ∉
        serreTateAugIdeal (UnitarySerreTateIdx 1 1) (ZMod p) ^ 2 := by
  have htr := (sig11Torus_isTransverseSerreTateJet p).1
  have hbij :
      Function.Bijective
        (serreTateCotangentMap sig11CoordSlice
          (fun _ : Unit ↦
            strataHasseSeries (sig11TorusAnchor p) (sig11TorusAnchor p) 1
              (sig11TorusAnchor p))) :=
    ⟨serreTateCotangentMap_injective_of_isUnit htr.2,
      serreTateCotangentMap_surjective_of_isUnit htr.2⟩
  have hjet :
      originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1)) (sig11TorusBlockMatrix p).det) =
        1 := by
    rw [sig11TorusBlockMatrix_def,
      originEval_serreTateDeriv_det_fromBlocks_of_strata ((0 : Fin 1), (0 : Fin 1))
        (sig11Torus_isAnchoredStrataBlock p),
      originEvalMatrix_sig11TorusAnchor, Matrix.det_one, one_mul,
      (strataHasseSeries_and_det_sig11Torus p).1, serreTateDeriv_X_self, originEval_torusParam]
  have hunitaryJet :
      originEval (unitarySerreTateDeriv 1 1 0 0 (sig11TorusBlockMatrix p).det) = 1 := by
    rw [unitarySerreTateDeriv_def]
    exact hjet
  have hadjPair :
      adjugateTracePairing (originEvalMatrix (sig11TorusBlockMatrix p))
        (serreTateMatrixJet ((0 : Fin 1), (0 : Fin 1)) (sig11TorusBlockMatrix p)) = 1 := by
    rw [adjugateTracePairing_apply, ← originEval_serreTateDeriv_det]
    exact hjet
  have hmem :
      (sig11TorusBlockMatrix p).det ∈
        serreTateAugIdeal (UnitarySerreTateIdx 1 1) (ZMod p) := by
    rw [mem_serreTateAugIdeal_iff, sig11TorusBlockMatrix_def]
    exact (sig11Torus_isAnchoredStrataBlock p).originEval_det_fromBlocks_eq_zero
  have hnotSq :
      (sig11TorusBlockMatrix p).det ∉
        serreTateAugIdeal (UnitarySerreTateIdx 1 1) (ZMod p) ^ 2 := by
    intro hsq
    have h0 := coeff_single_one_eq_zero_of_mem_augIdeal_sq hsq ((0 : Fin 1), (0 : Fin 1))
    rw [← originEval_serreTateDeriv, hjet] at h0
    exact one_ne_zero h0
  exact ⟨hbij, hunitaryJet, hadjPair, hmem, hnotSq⟩

/-- Explicit invertible unit $2 \in (\mathbb{Z}/3\mathbb{Z})^\times$. -/
def zmod3UnitTwo : (ZMod 3)ˣ :=
  ⟨2, 2, by decide, by decide⟩

/-- Explicit invertible unit $2 \in (\mathbb{Z}/5\mathbb{Z})^\times$ with inverse $3$. -/
def zmod5UnitTwo : (ZMod 5)ˣ :=
  ⟨2, 3, by decide, by decide⟩

/-- Concrete characteristic-$3$ witness on signature $(1, 1)$ verifying `IsAnchoredStrataBlock`,
`IsTransverseSerreTateJet`, and Frobenius-Levi jet scaling by
$2^3 = 2 \in (\mathbb{Z}/3\mathbb{Z})^\times$ and contragredient weight-$(3 - 1) = 2$ scaling
$2^2 = 1$. -/
theorem sig11Torus_zmod3_levi_witness :
    let P₂ := unitConstGL (σ := UnitarySerreTateIdx 1 1) zmod3UnitTwo
    IsAnchoredStrataBlock (sig11TorusAnchor 3) (sig11TorusAnchor 3) 1 (sig11TorusAnchor 3) ∧
      IsTransverseSerreTateJet sig11CoordSlice
        (fun _ : Unit ↦
          strataHasseSeries (sig11TorusAnchor 3) (sig11TorusAnchor 3) 1 (sig11TorusAnchor 3)) ∧
      originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1))
        (strataHasseSeries
          (frobMatrix 3 (1 : Matrix.GeneralLinearGroup Unit _).val * sig11TorusAnchor 3 *
            (1 : Matrix.GeneralLinearGroup Unit _).inv)
          (frobMatrix 3 (1 : Matrix.GeneralLinearGroup Unit _).val * sig11TorusAnchor 3 *
            (1 : Matrix.GeneralLinearGroup Unit _).inv)
          (frobMatrix 3 P₂.val * 1 * (1 : Matrix.GeneralLinearGroup Unit _).inv)
          (frobMatrix 3 P₂.val * sig11TorusAnchor 3 *
            (1 : Matrix.GeneralLinearGroup Unit _).inv))) = 2 ∧
      originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1))
        (strataHasseSeries
          (verschiebungConj 3 1 (sig11TorusAnchor 3))
          (frobMatrix 3 (1 : Matrix.GeneralLinearGroup Unit _).val * sig11TorusAnchor 3 * P₂.inv)
          (frobMatrix 3 P₂.val * 1 * (1 : Matrix.GeneralLinearGroup Unit _).inv)
          (verschiebungConj 3 P₂ (sig11TorusAnchor 3)))) = 1 := by
  intro P₂
  have hanch := sig11Torus_isAnchoredStrataBlock 3
  have htr := (sig11Torus_isTransverseSerreTateJet 3).1
  have hH := (strataHasseSeries_and_det_sig11Torus 3).1
  have hH0 :
      originEval
        (strataHasseSeries (sig11TorusAnchor 3) (sig11TorusAnchor 3) 1 (sig11TorusAnchor 3)) =
          0 := by
    rw [hH, originEval_X]
  have hHjet :
      originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1))
        (strataHasseSeries (sig11TorusAnchor 3) (sig11TorusAnchor 3) 1 (sig11TorusAnchor 3))) =
          1 := by
    rw [hH, serreTateDeriv_X_self, originEval_torusParam]
  refine ⟨hanch, htr, ?_, ?_⟩
  · rw [originEval_serreTateDeriv_strataHasseSeries_levi 3 1 1 P₂ 1
        ((0 : Fin 1), (0 : Fin 1)) hanch.1 hH0,
      det_originEvalMatrix_unitConstGL_val, hHjet]
    have h1inv :
        (originEvalMatrix
          (1 : Matrix.GeneralLinearGroup Unit
            (MvPowerSeries (UnitarySerreTateIdx 1 1) (ZMod 3))).inv).det = 1 := by
      change (originEvalMatrix 1).det = 1
      rw [originEvalMatrix_one, Matrix.det_one]
    rw [h1inv]
    decide
  · rw [verschiebungConj_def, verschiebungConj_def,
      originEval_serreTateDeriv_strataHasseSeries_levi 3 1 1 P₂ P₂
        ((0 : Fin 1), (0 : Fin 1)) hanch.1 hH0,
      det_originEvalMatrix_unitConstGL_val, det_originEvalMatrix_unitConstGL_inv, hHjet]
    decide

/-- Concrete characteristic-$5$ witness on signature $(1, 1)$ verifying Frobenius-Levi jet scaling
by $2^5 = 2 \in (\mathbb{Z}/5\mathbb{Z})^\times$ and weight-$(5 - 1) = 4$ Fermat scaling $2^4 = 1$.
-/
theorem sig11Torus_zmod5_levi_witness :
    let P₂ := unitConstGL (σ := UnitarySerreTateIdx 1 1) zmod5UnitTwo
    IsAnchoredStrataBlock (sig11TorusAnchor 5) (sig11TorusAnchor 5) 1 (sig11TorusAnchor 5) ∧
      originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1))
        (strataHasseSeries
          (frobMatrix 5 (1 : Matrix.GeneralLinearGroup Unit _).val * sig11TorusAnchor 5 *
            (1 : Matrix.GeneralLinearGroup Unit _).inv)
          (frobMatrix 5 (1 : Matrix.GeneralLinearGroup Unit _).val * sig11TorusAnchor 5 *
            (1 : Matrix.GeneralLinearGroup Unit _).inv)
          (frobMatrix 5 P₂.val * 1 * (1 : Matrix.GeneralLinearGroup Unit _).inv)
          (frobMatrix 5 P₂.val * sig11TorusAnchor 5 *
            (1 : Matrix.GeneralLinearGroup Unit _).inv))) = 2 ∧
      originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1))
        (strataHasseSeries
          (verschiebungConj 5 1 (sig11TorusAnchor 5))
          (frobMatrix 5 (1 : Matrix.GeneralLinearGroup Unit _).val * sig11TorusAnchor 5 * P₂.inv)
          (frobMatrix 5 P₂.val * 1 * (1 : Matrix.GeneralLinearGroup Unit _).inv)
          (verschiebungConj 5 P₂ (sig11TorusAnchor 5)))) = 1 := by
  intro P₂
  have hanch := sig11Torus_isAnchoredStrataBlock 5
  have hH := (strataHasseSeries_and_det_sig11Torus 5).1
  have hH0 :
      originEval
        (strataHasseSeries (sig11TorusAnchor 5) (sig11TorusAnchor 5) 1 (sig11TorusAnchor 5)) =
          0 := by
    rw [hH, originEval_X]
  have hHjet :
      originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1))
        (strataHasseSeries (sig11TorusAnchor 5) (sig11TorusAnchor 5) 1 (sig11TorusAnchor 5))) =
          1 := by
    rw [hH, serreTateDeriv_X_self, originEval_torusParam]
  refine ⟨hanch, ?_, ?_⟩
  · rw [originEval_serreTateDeriv_strataHasseSeries_levi 5 1 1 P₂ 1
        ((0 : Fin 1), (0 : Fin 1)) hanch.1 hH0,
      det_originEvalMatrix_unitConstGL_val, hHjet]
    have h1inv :
        (originEvalMatrix
          (1 : Matrix.GeneralLinearGroup Unit
            (MvPowerSeries (UnitarySerreTateIdx 1 1) (ZMod 5))).inv).det = 1 := by
      change (originEvalMatrix 1).det = 1
      rw [originEvalMatrix_one, Matrix.det_one]
    rw [h1inv]
    decide
  · rw [verschiebungConj_def, verschiebungConj_def,
      originEval_serreTateDeriv_strataHasseSeries_levi 5 1 1 P₂ P₂
        ((0 : Fin 1), (0 : Fin 1)) hanch.1 hH0,
      det_originEvalMatrix_unitConstGL_val, det_originEvalMatrix_unitConstGL_inv, hHjet]
    decide

end Sig11CorankOneWitness

/-! ### Part 3: Picard Signature-(2, 1) Corank-1 and Corank-2 Deformation Families -/

section Sig21PicardWitnesses

/-- All-ones $2 \times 1$ coupling column on Picard signature $(2, 1)$. -/
noncomputable def sig21OnesCol (p : ℕ) :
    Matrix (Fin 2) Unit (MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) :=
  Matrix.of fun _ _ ↦ 1

/-- All-ones $1 \times 2$ coupling row on Picard signature $(2, 1)$. -/
noncomputable def sig21OnesRow (p : ℕ) :
    Matrix Unit (Fin 2) (MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) :=
  Matrix.of fun _ _ ↦ 1

/-- Non-constant torus upper-right column $B = A \cdot \binom{1}{1} = \binom{q_{0,0}}{q_{1,0}}$ on
Picard signature $(2, 1)$. -/
noncomputable def sig21CoupledUpperRight (p : ℕ) :
    Matrix (Fin 2) Unit (MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) :=
  sig21PicardStrataAnchor p * sig21OnesCol p

/-- Lower-right $1 \times 1$ torus sum $D = (q_{0,0} + q_{1,0})$ on Picard signature $(2, 1)$. -/
noncomputable def sig21CoupledLowerRight (p : ℕ) :
    Matrix Unit Unit (MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) :=
  Matrix.of fun _ _ ↦ unitaryTorusParam 2 1 0 0 + unitaryTorusParam 2 1 1 0

/-- Coupled $3 \times 3$ (`Fin 2 ⊕ Unit`) Picard unitary deformation with rank-$2$ torus anchor and
non-zero off-diagonal blocks at the special fiber. -/
noncomputable def sig21CoupledBlockMatrix (p : ℕ) :
    Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit)
      (MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) :=
  Matrix.fromBlocks (sig21PicardStrataAnchor p) (sig21CoupledUpperRight p)
    (sig21OnesRow p) (sig21CoupledLowerRight p)

theorem sig21CoupledBlockMatrix_def (p : ℕ) :
    sig21CoupledBlockMatrix p =
      Matrix.fromBlocks (sig21PicardStrataAnchor p) (sig21CoupledUpperRight p)
        (sig21OnesRow p) (sig21CoupledLowerRight p) := rfl

/-- Exact cancellation $D - C A^{-1} B = (X_{(0,0)} + X_{(1,0)})$ for the coupled $3 \times 3$
Picard signature-$(2, 1)$ family. -/
theorem strataSchurMatrix_sig21Coupled (p : ℕ) [Fact p.Prime] :
    strataSchurMatrix (sig21PicardStrataAnchor p) (sig21CoupledUpperRight p)
        (sig21OnesRow p) (sig21CoupledLowerRight p) =
      Matrix.of fun _ _ ↦
        MvPowerSeries.X ((0 : Fin 2), (0 : Fin 1)) +
          MvPowerSeries.X ((1 : Fin 2), (0 : Fin 1)) := by
  have hA₀ := (sig21PicardStrataWitness_anchored p).1.1
  have hA : IsUnit (sig21PicardStrataAnchor p).det :=
    (isUnit_det_iff_isUnit_det_originEvalMatrix (sig21PicardStrataAnchor p)).mpr hA₀
  have hcancel :
      sig21OnesRow p * (sig21PicardStrataAnchor p)⁻¹ * sig21CoupledUpperRight p =
        sig21OnesRow p * sig21OnesCol p := by
    rw [sig21CoupledUpperRight, Matrix.mul_assoc (sig21OnesRow p),
      Matrix.nonsing_inv_mul_cancel_left (sig21PicardStrataAnchor p) (sig21OnesCol p) hA]
  rw [strataSchurMatrix_eq_sub, hcancel]
  refine Matrix.ext fun a b ↦ ?_
  cases a
  cases b
  simp only [Matrix.sub_apply, sig21CoupledLowerRight, Matrix.mul_apply, Fin.sum_univ_two,
    sig21OnesRow, sig21OnesCol, Matrix.of_apply, unitaryTorusParam_def, serreTateTorusParam_def]
  let _ : CommRing (MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) := inferInstance
  ring

/-- Unconditional producer for `IsAnchoredStrataBlock` on the coupled $3 \times 3$ Picard
signature-$(2, 1)$ family, with `strataHasseSeries = X_{(0,0)} + X_{(1,0)}`. -/
theorem sig21Coupled_isAnchoredStrataBlock (p : ℕ) [Fact p.Prime] :
    IsAnchoredStrataBlock (sig21PicardStrataAnchor p) (sig21CoupledUpperRight p)
        (sig21OnesRow p) (sig21CoupledLowerRight p) ∧
      strataHasseSeries (sig21PicardStrataAnchor p) (sig21CoupledUpperRight p)
        (sig21OnesRow p) (sig21CoupledLowerRight p) =
        MvPowerSeries.X ((0 : Fin 2), (0 : Fin 1)) +
          MvPowerSeries.X ((1 : Fin 2), (0 : Fin 1)) := by
  have hA₀ := (sig21PicardStrataWitness_anchored p).1.1
  have hH :
      strataHasseSeries (sig21PicardStrataAnchor p) (sig21CoupledUpperRight p)
        (sig21OnesRow p) (sig21CoupledLowerRight p) =
        MvPowerSeries.X ((0 : Fin 2), (0 : Fin 1)) +
          MvPowerSeries.X ((1 : Fin 2), (0 : Fin 1)) := by
    rw [strataHasseSeries_unique, strataSchurMatrix_sig21Coupled, Matrix.of_apply]
  refine ⟨?_, hH⟩
  rw [isAnchoredStrataBlock_iff, strataSchurMatrix_sig21Coupled]
  refine ⟨hA₀, ?_⟩
  ext a b
  rw [originEvalMatrix_apply, Matrix.of_apply, map_add, originEval_X, originEval_X, add_zero,
    Matrix.zero_apply]

/-- Unconditional producer for `IsTransverseSerreTateJet` along the first Picard coordinate
$(0, 0)$ for the coupled corank-$1$ family, plus unit global Hasse jet. -/
theorem sig21Coupled_isTransverse_firstRay (p : ℕ) [Fact p.Prime] :
    IsTransverseSerreTateJet (fun _ : Unit ↦ ((0 : Fin 2), (0 : Fin 1)))
        (fun _ : Unit ↦
          strataHasseSeries (sig21PicardStrataAnchor p) (sig21CoupledUpperRight p)
            (sig21OnesRow p) (sig21CoupledLowerRight p)) ∧
      originEval (unitarySerreTateDeriv 2 1 0 0 (sig21CoupledBlockMatrix p).det) = 1 := by
  obtain ⟨hanch, hH⟩ := sig21Coupled_isAnchoredStrataBlock p
  have hne : ((1 : Fin 2), (0 : Fin 1)) ≠ ((0 : Fin 2), (0 : Fin 1)) := by decide
  have hHjet0 :
      originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 1))
        (strataHasseSeries (sig21PicardStrataAnchor p) (sig21CoupledUpperRight p)
          (sig21OnesRow p) (sig21CoupledLowerRight p))) = 1 := by
    rw [hH, serreTateDeriv_add, serreTateDeriv_X_self, serreTateDeriv_X_of_ne hne,
      add_zero, originEval_torusParam]
  have hA0_det : (originEvalMatrix (sig21PicardStrataAnchor p)).det = 1 := by
    change (originEvalMatrix
      (Matrix.diagonal ![unitaryTorusParam 2 1 0 0, unitaryTorusParam 2 1 1 0])).det = 1
    have hA0_eq :
        originEvalMatrix
          (Matrix.diagonal ![unitaryTorusParam (R := ZMod p) 2 1 0 0,
            unitaryTorusParam (R := ZMod p) 2 1 1 0]) = 1 := by
      ext i j
      fin_cases i
      · fin_cases j
        · simp [unitaryTorusParam_def]
        · simp
      · fin_cases j
        · simp
        · simp [unitaryTorusParam_def]
    rw [hA0_eq, Matrix.det_one]
  refine ⟨?_, ?_⟩
  · rw [isTransverseSerreTateJet_iff, serreTateJacobianDet_unique, hHjet0]
    exact ⟨fun _ ↦ hanch.originEval_strataHasseSeries_eq_zero, isUnit_one⟩
  · rw [unitarySerreTateDeriv_def, sig21CoupledBlockMatrix_def,
      originEval_serreTateDeriv_det_fromBlocks_of_strata ((0 : Fin 2), (0 : Fin 1)) hanch,
      hA0_det, one_mul, hHjet0]

/-- Unconditional producer for `IsTransverseSerreTateJet` along the second Picard coordinate
$(1, 0)$ for the coupled corank-$1$ family, plus unit global Hasse jet. -/
theorem sig21Coupled_isTransverse_secondRay (p : ℕ) [Fact p.Prime] :
    IsTransverseSerreTateJet (fun _ : Unit ↦ ((1 : Fin 2), (0 : Fin 1)))
        (fun _ : Unit ↦
          strataHasseSeries (sig21PicardStrataAnchor p) (sig21CoupledUpperRight p)
            (sig21OnesRow p) (sig21CoupledLowerRight p)) ∧
      originEval (unitarySerreTateDeriv 2 1 1 0 (sig21CoupledBlockMatrix p).det) = 1 := by
  obtain ⟨hanch, hH⟩ := sig21Coupled_isAnchoredStrataBlock p
  have hne : ((0 : Fin 2), (0 : Fin 1)) ≠ ((1 : Fin 2), (0 : Fin 1)) := by decide
  have hHjet1 :
      originEval (serreTateDeriv ((1 : Fin 2), (0 : Fin 1))
        (strataHasseSeries (sig21PicardStrataAnchor p) (sig21CoupledUpperRight p)
          (sig21OnesRow p) (sig21CoupledLowerRight p))) = 1 := by
    rw [hH, serreTateDeriv_add, serreTateDeriv_X_of_ne hne, serreTateDeriv_X_self,
      zero_add, originEval_torusParam]
  have hA0_det : (originEvalMatrix (sig21PicardStrataAnchor p)).det = 1 := by
    change (originEvalMatrix
      (Matrix.diagonal ![unitaryTorusParam 2 1 0 0, unitaryTorusParam 2 1 1 0])).det = 1
    have hA0_eq :
        originEvalMatrix
          (Matrix.diagonal ![unitaryTorusParam (R := ZMod p) 2 1 0 0,
            unitaryTorusParam (R := ZMod p) 2 1 1 0]) = 1 := by
      ext i j
      fin_cases i
      · fin_cases j
        · simp [unitaryTorusParam_def]
        · simp
      · fin_cases j
        · simp
        · simp [unitaryTorusParam_def]
    rw [hA0_eq, Matrix.det_one]
  refine ⟨?_, ?_⟩
  · rw [isTransverseSerreTateJet_iff, serreTateJacobianDet_unique, hHjet1]
    exact ⟨fun _ ↦ hanch.originEval_strataHasseSeries_eq_zero, isUnit_one⟩
  · rw [unitarySerreTateDeriv_def, sig21CoupledBlockMatrix_def,
      originEval_serreTateDeriv_det_fromBlocks_of_strata ((1 : Fin 2), (0 : Fin 1)) hanch,
      hA0_det, one_mul, hHjet1]

/-- Upper-triangular non-diagonal $2$-tuple on Picard signature $(2, 1)$ over
$\mathbb{Z}/p\mathbb{Z}$: $h_0 = q_{0,0} q_{1,0} - 1$ and $h_1 = q_{1,0} - 1$, with Jacobian
$\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ along `sig21CoordSlice`. -/
noncomputable def sig21UpperTriJetTuple (p : ℕ) :
    Fin 2 → MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)
  | 0 => unitaryTorusParam 2 1 0 0 * unitaryTorusParam 2 1 1 0 - 1
  | 1 => unitaryTorusParam 2 1 1 0 - 1

/-- Rank-$1$ formal torus anchor $A = (q_{0,0})$ on `Unit` for Picard signature $(2, 1)$. -/
noncomputable def sig21RankOneAnchor (p : ℕ) :
    Matrix Unit Unit (MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) :=
  Matrix.of fun _ _ ↦ unitaryTorusParam 2 1 0 0

/-- Rank-$1$, corank-$2$ (`Unit ⊕ Fin 2`) Picard unitary block deformation whose $2 \times 2$
lower-right block is `Matrix.diagonal (sig21UpperTriJetTuple p)`. -/
noncomputable def sig21CorankTwoBlockMatrix (p : ℕ) :
    Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2)
      (MvPowerSeries (UnitarySerreTateIdx 2 1) (ZMod p)) :=
  Matrix.fromBlocks (sig21RankOneAnchor p) 0 0 (Matrix.diagonal (sig21UpperTriJetTuple p))

theorem sig21CorankTwoBlockMatrix_def (p : ℕ) :
    sig21CorankTwoBlockMatrix p =
      Matrix.fromBlocks (sig21RankOneAnchor p) 0 0
        (Matrix.diagonal (sig21UpperTriJetTuple p)) := rfl

/-- Unconditional corank-$2$ Picard witness: `sig21CorankTwoBlockMatrix p` satisfies
`IsAnchoredStrataBlock`, `sig21UpperTriJetTuple p` satisfies `IsTransverseSerreTateJet`, every
degree-$< 2$ coefficient of the $3 \times 3$ determinant vanishes, and the mixed second-order
Serre--Tate jet along `sliceMultiIndex sig21CoordSlice` equals $1$. -/
theorem sig21CorankTwo_isAnchored_and_transverse (p : ℕ) [Fact p.Prime] :
    IsAnchoredStrataBlock (sig21RankOneAnchor p) 0 0
        (Matrix.diagonal (sig21UpperTriJetTuple p)) ∧
      IsTransverseSerreTateJet sig21CoordSlice (sig21UpperTriJetTuple p) ∧
      (∀ α : UnitarySerreTateIdx 2 1 →₀ ℕ, α.degree < 2 →
        MvPowerSeries.coeff α (sig21CorankTwoBlockMatrix p).det = 0) ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig21CoordSlice)
        (sig21CorankTwoBlockMatrix p).det) = 1 := by
  have hι : Function.Injective sig21CoordSlice := fun a b hab ↦ congrArg Prod.fst hab
  have hne : ((1 : Fin 2), (0 : Fin 1)) ≠ ((0 : Fin 2), (0 : Fin 1)) := by decide
  have hh₀ : ∀ a : Fin 2, originEval (sig21UpperTriJetTuple p a) = 0 := by
    intro a
    fin_cases a
    · simp [sig21UpperTriJetTuple, unitaryTorusParam_def]
    · simp [sig21UpperTriJetTuple, unitaryTorusParam_def]
  have hA₀_det : (originEvalMatrix (sig21RankOneAnchor p)).det = 1 := by
    rw [Matrix.det_unique, originEvalMatrix_apply, sig21RankOneAnchor, Matrix.of_apply,
      unitaryTorusParam_def, originEval_torusParam]
  have hA₀ : IsUnit (originEvalMatrix (sig21RankOneAnchor p)).det := by
    rw [hA₀_det]
    exact isUnit_one
  have hS :
      strataSchurMatrix (sig21RankOneAnchor p) 0 0
          (Matrix.diagonal (sig21UpperTriJetTuple p)) =
        Matrix.diagonal (sig21UpperTriJetTuple p) := by
    rw [strataSchurMatrix_def, schurComplement_zero_right]
  have hS₀ : originEvalMatrix (Matrix.diagonal (sig21UpperTriJetTuple p)) = 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [originEvalMatrix_apply, Matrix.diagonal_apply_eq, hh₀ a, Matrix.zero_apply]
    · rw [originEvalMatrix_apply, Matrix.diagonal_apply_ne _ hab, map_zero, Matrix.zero_apply]
  have hanch :
      IsAnchoredStrataBlock (sig21RankOneAnchor p) 0 0
        (Matrix.diagonal (sig21UpperTriJetTuple p)) := by
    rw [isAnchoredStrataBlock_iff, hS]
    exact ⟨hA₀, hS₀⟩
  have hJ00 : serreTateJacobianMatrix sig21CoordSlice (sig21UpperTriJetTuple p) 0 0 = 1 := by
    rw [serreTateJacobianMatrix_apply]
    change originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 1))
      (serreTateTorusParam ((0 : Fin 2), (0 : Fin 1)) *
        serreTateTorusParam ((1 : Fin 2), (0 : Fin 1)) - 1)) = 1
    rw [serreTateDeriv_sub, serreTateDeriv_one, sub_zero, serreTateDeriv_mul,
      serreTateDeriv_torusParam_self, serreTateDeriv_torusParam_of_ne hne, mul_zero, add_zero,
      map_mul, originEval_torusParam, originEval_torusParam, mul_one]
  have hJ10 : serreTateJacobianMatrix sig21CoordSlice (sig21UpperTriJetTuple p) 1 0 = 0 := by
    rw [serreTateJacobianMatrix_apply]
    change originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 1))
      (serreTateTorusParam ((1 : Fin 2), (0 : Fin 1)) - 1)) = 0
    rw [serreTateDeriv_sub, serreTateDeriv_torusParam_of_ne hne, serreTateDeriv_one,
      sub_zero, map_zero]
  have hJ11 : serreTateJacobianMatrix sig21CoordSlice (sig21UpperTriJetTuple p) 1 1 = 1 := by
    rw [serreTateJacobianMatrix_apply]
    change originEval (serreTateDeriv ((1 : Fin 2), (0 : Fin 1))
      (serreTateTorusParam ((1 : Fin 2), (0 : Fin 1)) - 1)) = 1
    rw [serreTateDeriv_sub, serreTateDeriv_torusParam_self, serreTateDeriv_one, sub_zero,
      originEval_torusParam]
  have htri :
      ∀ a b : Fin 2, b < a →
        serreTateJacobianMatrix sig21CoordSlice (sig21UpperTriJetTuple p) a b = 0 := by
    intro a b hba
    fin_cases a
    · exact absurd hba (Nat.not_lt_zero _)
    · fin_cases b
      · exact hJ10
      · exact absurd hba (lt_irrefl _)
  have hJdet : serreTateJacobianDet sig21CoordSlice (sig21UpperTriJetTuple p) = 1 := by
    rw [serreTateJacobianDet_def, Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_two,
      hJ00, hJ11, mul_one]
  have htr : IsTransverseSerreTateJet sig21CoordSlice (sig21UpperTriJetTuple p) := by
    rw [isTransverseSerreTateJet_iff, hJdet]
    exact ⟨hh₀, isUnit_one⟩
  have hH_van :
      ∀ β : UnitarySerreTateIdx 2 1 →₀ ℕ, β.degree < 2 →
        MvPowerSeries.coeff β (Matrix.diagonal (sig21UpperTriJetTuple p)).det = 0 := by
    intro β hβ
    exact coeff_det_eq_zero_of_originEvalMatrix_eq_zero_of_degree_lt hS₀
      (by simpa [Fintype.card_fin] using hβ)
  have hdet_eq :
      (sig21CorankTwoBlockMatrix p).det =
        (sig21RankOneAnchor p).det * (Matrix.diagonal (sig21UpperTriJetTuple p)).det := by
    rw [sig21CorankTwoBlockMatrix_def, det_fromBlocks_eq_mul_strataHasseSeries hA₀,
      strataHasseSeries_def, hS]
  have hvan :
      ∀ α : UnitarySerreTateIdx 2 1 →₀ ℕ, α.degree < 2 →
        MvPowerSeries.coeff α (sig21CorankTwoBlockMatrix p).det = 0 := by
    intro α hα
    rw [hdet_eq]
    exact coeff_mul_eq_zero_of_right_vanish_order (sig21RankOneAnchor p).det hH_van hα
  have hmix :
      originEval (serreTateMultiDeriv (sliceMultiIndex sig21CoordSlice)
        (sig21CorankTwoBlockMatrix p).det) = 1 := by
    have hdeg_slice : (sliceMultiIndex sig21CoordSlice).degree = 2 := by
      rw [degree_sliceMultiIndex, Fintype.card_fin]
    rw [originEval_serreTateMultiDeriv_sliceMultiIndex hι, hdet_eq,
      coeff_mul_of_right_vanish_order (sig21RankOneAnchor p).det
        (fun β hβ ↦ hH_van β (by rwa [hdeg_slice] at hβ)),
      ← det_originEvalMatrix, hA₀_det, one_mul,
      ← originEval_serreTateMultiDeriv_sliceMultiIndex hι,
      originEval_serreTateMultiDeriv_det_diagonal_upperTriangular hι hh₀ htri, hJdet]
  exact ⟨hanch, htr, hvan, hmix⟩

/-- Concrete prime instantiations of the Picard signature-$(2, 1)$ corank-$1$ and corank-$2$
witnesses at $p = 3$ and $p = 5$. -/
theorem sig21Picard_zmod3_and_zmod5_witnesses :
    originEval (unitarySerreTateDeriv 2 1 0 0 (sig21CoupledBlockMatrix 3).det) = 1 ∧
      originEval (unitarySerreTateDeriv 2 1 0 0 (sig21CoupledBlockMatrix 5).det) = 1 ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig21CoordSlice)
        (sig21CorankTwoBlockMatrix 3).det) = 1 ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig21CoordSlice)
        (sig21CorankTwoBlockMatrix 5).det) = 1 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨(@sig21Coupled_isTransverse_firstRay 3 hp3).2,
    (@sig21Coupled_isTransverse_firstRay 5 hp5).2,
    (@sig21CorankTwo_isAnchored_and_transverse 3 hp3).2.2.2,
    (@sig21CorankTwo_isAnchored_and_transverse 5 hp5).2.2.2⟩

end Sig21PicardWitnesses

/-! ### Part 4: Signature-(2, 2) 4x4 Corank-2 Generic-Schur Unitary Witness -/

section Sig22CorankTwoBlockWitness

/-- Rank-$2$ formal torus anchor $A = \mathrm{diag}(q_{0,0}, q_{1,1})$ on signature $(2, 2)$ over
$\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def sig22BlockAnchor (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (MvPowerSeries (UnitarySerreTateIdx 2 2) (ZMod p)) :=
  Matrix.diagonal ![unitaryTorusParam 2 2 0 0, unitaryTorusParam 2 2 1 1]

/-- Full $2 \times 2$ generic linear Serre--Tate matrix
$\begin{pmatrix} X_{(0,0)} & X_{(0,1)} \\ X_{(1,0)} & X_{(1,1)} \end{pmatrix}$ on signature
$(2, 2)$ over $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def sig22GenericLinearMatrix (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (MvPowerSeries (UnitarySerreTateIdx 2 2) (ZMod p)) :=
  Matrix.of fun a b ↦ MvPowerSeries.X (a, b)

@[scoped simp] theorem sig22GenericLinearMatrix_apply (p : ℕ) (a b : Fin 2) :
    sig22GenericLinearMatrix p a b = MvPowerSeries.X (a, b) := rfl

/-- Non-block-diagonal $4 \times 4$ (`Fin 2 ⊕ Fin 2`) unitary signature-$(2, 2)$ deformation
$\begin{pmatrix} A & A \\ I_2 & I_2 + L \end{pmatrix}$ over $\mathbb{Z}/p\mathbb{Z}$ whose Schur
complement is the full generic $2 \times 2$ Serre--Tate matrix $L$. -/
noncomputable def sig22FullBlockMatrix (p : ℕ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2)
      (MvPowerSeries (UnitarySerreTateIdx 2 2) (ZMod p)) :=
  Matrix.fromBlocks (sig22BlockAnchor p) (sig22BlockAnchor p) 1
    (1 + sig22GenericLinearMatrix p)

theorem sig22FullBlockMatrix_def (p : ℕ) :
    sig22FullBlockMatrix p =
      Matrix.fromBlocks (sig22BlockAnchor p) (sig22BlockAnchor p) 1
        (1 + sig22GenericLinearMatrix p) := rfl

/-- Special-fiber anchor evaluation `originEvalMatrix (sig22BlockAnchor p) = 1`. -/
theorem originEvalMatrix_sig22BlockAnchor (p : ℕ) :
    originEvalMatrix (sig22BlockAnchor p) = 1 := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [sig22BlockAnchor, unitaryTorusParam_def]
    · simp [sig22BlockAnchor]
  · fin_cases j
    · simp [sig22BlockAnchor]
    · simp [sig22BlockAnchor, unitaryTorusParam_def]

/-- Exact Schur matrix `strataSchurMatrix ... = sig22GenericLinearMatrix p` for the $4 \times 4$
signature-$(2, 2)$ block family. -/
theorem strataSchurMatrix_sig22FullBlock (p : ℕ) [Fact p.Prime] :
    strataSchurMatrix (sig22BlockAnchor p) (sig22BlockAnchor p) 1
        (1 + sig22GenericLinearMatrix p) =
      sig22GenericLinearMatrix p := by
  have hA₀ : IsUnit (originEvalMatrix (sig22BlockAnchor p)).det := by
    rw [originEvalMatrix_sig22BlockAnchor, Matrix.det_one]
    exact isUnit_one
  have hA : IsUnit (sig22BlockAnchor p).det :=
    (isUnit_det_iff_isUnit_det_originEvalMatrix (sig22BlockAnchor p)).mpr hA₀
  rw [strataSchurMatrix_eq_sub, Matrix.one_mul, Matrix.nonsing_inv_mul (sig22BlockAnchor p) hA,
    add_sub_cancel_left]

/-- Unconditional producer for `IsAnchoredStrataBlock` on `Fin 2 ⊕ Fin 2` (signature $(2, 2)$),
with `strataHasseSeries = X_{(0,0)} X_{(1,1)} - X_{(0,1)} X_{(1,0)}`. -/
theorem sig22FullBlock_isAnchoredStrataBlock (p : ℕ) [Fact p.Prime] :
    IsAnchoredStrataBlock (sig22BlockAnchor p) (sig22BlockAnchor p) 1
        (1 + sig22GenericLinearMatrix p) ∧
      strataHasseSeries (sig22BlockAnchor p) (sig22BlockAnchor p) 1
        (1 + sig22GenericLinearMatrix p) =
        MvPowerSeries.X ((0 : Fin 2), (0 : Fin 2)) *
            MvPowerSeries.X ((1 : Fin 2), (1 : Fin 2)) -
          MvPowerSeries.X ((0 : Fin 2), (1 : Fin 2)) *
            MvPowerSeries.X ((1 : Fin 2), (0 : Fin 2)) := by
  have hA₀ : IsUnit (originEvalMatrix (sig22BlockAnchor p)).det := by
    rw [originEvalMatrix_sig22BlockAnchor, Matrix.det_one]
    exact isUnit_one
  have hS₀ : originEvalMatrix (sig22GenericLinearMatrix p) = 0 := by
    ext a b
    rw [originEvalMatrix_apply, sig22GenericLinearMatrix_apply, originEval_X, Matrix.zero_apply]
  have hanch :
      IsAnchoredStrataBlock (sig22BlockAnchor p) (sig22BlockAnchor p) 1
        (1 + sig22GenericLinearMatrix p) := by
    rw [isAnchoredStrataBlock_iff, strataSchurMatrix_sig22FullBlock]
    exact ⟨hA₀, hS₀⟩
  have hH :
      strataHasseSeries (sig22BlockAnchor p) (sig22BlockAnchor p) 1
        (1 + sig22GenericLinearMatrix p) =
        MvPowerSeries.X ((0 : Fin 2), (0 : Fin 2)) *
            MvPowerSeries.X ((1 : Fin 2), (1 : Fin 2)) -
          MvPowerSeries.X ((0 : Fin 2), (1 : Fin 2)) *
            MvPowerSeries.X ((1 : Fin 2), (0 : Fin 2)) := by
    rw [strataHasseSeries_def, strataSchurMatrix_sig22FullBlock, Matrix.det_fin_two,
      sig22GenericLinearMatrix_apply, sig22GenericLinearMatrix_apply,
      sig22GenericLinearMatrix_apply, sig22GenericLinearMatrix_apply]
  exact ⟨hanch, hH⟩

/-- Unconditional producer for `IsTransverseSerreTateJet` from the diagonal Schur entries of the
$4 \times 4$ signature-$(2, 2)$ deformation along `sig22DiagSlice`. -/
theorem sig22FullBlock_diag_isTransverse (p : ℕ) [Fact p.Prime] :
    IsTransverseSerreTateJet sig22DiagSlice
      (fun a : Fin 2 ↦
        strataSchurMatrix (sig22BlockAnchor p) (sig22BlockAnchor p) 1
          (1 + sig22GenericLinearMatrix p) a a) := by
  have hι : Function.Injective sig22DiagSlice := fun a b hab ↦ congrArg Prod.fst hab
  have hfn :
      (fun a : Fin 2 ↦
        strataSchurMatrix (sig22BlockAnchor p) (sig22BlockAnchor p) 1
          (1 + sig22GenericLinearMatrix p) a a) =
        fun a : Fin 2 ↦ MvPowerSeries.X (sig22DiagSlice a) := by
    ext a
    rw [strataSchurMatrix_sig22FullBlock, sig22GenericLinearMatrix_apply]
    rfl
  rw [hfn, isTransverseSerreTateJet_iff, serreTateJacobianDet_X hι]
  exact ⟨fun a ↦ originEval_X (sig22DiagSlice a), isUnit_one⟩

/-- Order-$2$ Taylor vanishing and unit mixed order-$2$ Serre--Tate jet for the $4 \times 4$
signature-$(2, 2)$ block family `sig22FullBlockMatrix p`. -/
theorem sig22FullBlock_orderTwo_and_mixedJet (p : ℕ) [Fact p.Prime] :
    (∀ α : UnitarySerreTateIdx 2 2 →₀ ℕ, α.degree < 2 →
        MvPowerSeries.coeff α (sig22FullBlockMatrix p).det = 0) ∧
      (∀ i j : Fin 2,
        originEval (unitarySerreTateDeriv 2 2 i j (sig22FullBlockMatrix p).det) = 0) ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
        (strataHasseSeries (sig22BlockAnchor p) (sig22BlockAnchor p) 1
          (1 + sig22GenericLinearMatrix p))) = 1 ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
        (sig22FullBlockMatrix p).det) = 1 := by
  have hι : Function.Injective sig22DiagSlice := fun a b hab ↦ congrArg Prod.fst hab
  have hanch := (sig22FullBlock_isAnchoredStrataBlock p).1
  have hS₀ : originEvalMatrix (sig22GenericLinearMatrix p) = 0 := by
    ext a b
    rw [originEvalMatrix_apply, sig22GenericLinearMatrix_apply, originEval_X, Matrix.zero_apply]
  have hH_van :
      ∀ β : UnitarySerreTateIdx 2 2 →₀ ℕ, β.degree < 2 →
        MvPowerSeries.coeff β
          (strataHasseSeries (sig22BlockAnchor p) (sig22BlockAnchor p) 1
            (1 + sig22GenericLinearMatrix p)) = 0 := by
    intro β hβ
    rw [strataHasseSeries_def, strataSchurMatrix_sig22FullBlock]
    exact coeff_det_eq_zero_of_originEvalMatrix_eq_zero_of_degree_lt hS₀
      (by simpa [Fintype.card_fin] using hβ)
  have hdet_fac :
      (sig22FullBlockMatrix p).det =
        (sig22BlockAnchor p).det *
          strataHasseSeries (sig22BlockAnchor p) (sig22BlockAnchor p) 1
            (1 + sig22GenericLinearMatrix p) := by
    rw [sig22FullBlockMatrix_def]
    exact det_fromBlocks_eq_mul_strataHasseSeries hanch.1 _ _ _
  have hvan :
      ∀ α : UnitarySerreTateIdx 2 2 →₀ ℕ, α.degree < 2 →
        MvPowerSeries.coeff α (sig22FullBlockMatrix p).det = 0 := by
    intro α hα
    rw [hdet_fac]
    exact coeff_mul_eq_zero_of_right_vanish_order (sig22BlockAnchor p).det hH_van hα
  have hfirst0 :
      ∀ i j : Fin 2,
        originEval (unitarySerreTateDeriv 2 2 i j (sig22FullBlockMatrix p).det) = 0 := by
    intro i j
    rw [unitarySerreTateDeriv_def, originEval_serreTateDeriv]
    apply hvan
    rw [Finsupp.degree_single]
    omega
  have hcol :
      ∀ a b r : Fin 2, r ≠ b →
        originEval (serreTateDeriv (sig22DiagSlice r) (sig22GenericLinearMatrix p a b)) = 0 := by
    intro a b r hrb
    have hne_pair : (a, b) ≠ (r, r) := by
      intro heq
      exact hrb (congrArg Prod.snd heq).symm
    change originEval (serreTateDeriv (r, r) (MvPowerSeries.X (a, b))) = 0
    rw [serreTateDeriv_X_of_ne hne_pair, map_zero]
  have hH_mix :
      originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
        (strataHasseSeries (sig22BlockAnchor p) (sig22BlockAnchor p) 1
          (1 + sig22GenericLinearMatrix p))) = 1 := by
    rw [strataHasseSeries_def, strataSchurMatrix_sig22FullBlock,
      originEval_serreTateMultiDeriv_det_of_col_sliced hι hS₀ hcol, Matrix.det_fin_two]
    have h01 : ((0 : Fin 2), (1 : Fin 2)) ≠ ((1 : Fin 2), (1 : Fin 2)) := by decide
    have h10 : ((1 : Fin 2), (0 : Fin 2)) ≠ ((0 : Fin 2), (0 : Fin 2)) := by decide
    change originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 2))
        (MvPowerSeries.X ((0 : Fin 2), (0 : Fin 2)))) *
      originEval (serreTateDeriv ((1 : Fin 2), (1 : Fin 2))
        (MvPowerSeries.X ((1 : Fin 2), (1 : Fin 2)))) -
      originEval (serreTateDeriv ((1 : Fin 2), (1 : Fin 2))
        (MvPowerSeries.X ((0 : Fin 2), (1 : Fin 2)))) *
      originEval (serreTateDeriv ((0 : Fin 2), (0 : Fin 2))
        (MvPowerSeries.X ((1 : Fin 2), (0 : Fin 2)))) = 1
    rw [serreTateDeriv_X_self, serreTateDeriv_X_self, serreTateDeriv_X_of_ne h01,
      serreTateDeriv_X_of_ne h10, originEval_torusParam, originEval_torusParam, map_zero]
    ring
  have hfull_mix :
      originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
        (sig22FullBlockMatrix p).det) = 1 := by
    have hdeg_slice : (sliceMultiIndex sig22DiagSlice).degree = 2 := by
      rw [degree_sliceMultiIndex, Fintype.card_fin]
    rw [originEval_serreTateMultiDeriv_sliceMultiIndex hι, hdet_fac,
      coeff_mul_of_right_vanish_order (sig22BlockAnchor p).det
        (fun β hβ ↦ hH_van β (by rwa [hdeg_slice] at hβ)),
      ← det_originEvalMatrix, originEvalMatrix_sig22BlockAnchor, Matrix.det_one, one_mul,
      ← originEval_serreTateMultiDeriv_sliceMultiIndex hι, hH_mix]
  exact ⟨hvan, hfirst0, hH_mix, hfull_mix⟩

/-- Concrete characteristic-$3$ and characteristic-$5$ instantiations of the $4 \times 4$
signature-$(2, 2)$ corank-$2$ witness. -/
theorem sig22FullBlock_zmod3_and_zmod5_witnesses :
    IsAnchoredStrataBlock (sig22BlockAnchor 3) (sig22BlockAnchor 3) 1
        (1 + sig22GenericLinearMatrix 3) ∧
      IsAnchoredStrataBlock (sig22BlockAnchor 5) (sig22BlockAnchor 5) 1
        (1 + sig22GenericLinearMatrix 5) ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
        (sig22FullBlockMatrix 3).det) = 1 ∧
      originEval (serreTateMultiDeriv (sliceMultiIndex sig22DiagSlice)
        (sig22FullBlockMatrix 5).det) = 1 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨(@sig22FullBlock_isAnchoredStrataBlock 3 hp3).1,
    (@sig22FullBlock_isAnchoredStrataBlock 5 hp5).1,
    (@sig22FullBlock_orderTwo_and_mixedJet 3 hp3).2.2.2,
    (@sig22FullBlock_orderTwo_and_mixedJet 5 hp5).2.2.2⟩

end Sig22CorankTwoBlockWitness

/-! ### Part 5: Shared-Carrier Sharpness Counterexamples -/

section SharedCarrierSharpness

/-- **Shared-Carrier Sharpness Family 1 (Quadratic Tangential Deformation)**:
$S_{\mathrm{quad}}(X) = X_0^2 \cdot I_c \in M_c(R[\![ X_{\mathrm{Fin}\,1} ]\!])$. -/
noncomputable def quadraticTangentialMatrix (R : Type*) [CommRing R] (c : ℕ) :
    Matrix (Fin c) (Fin c) (MvPowerSeries (Fin 1) R) :=
  Matrix.diagonal fun _ : Fin c ↦ (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) R) ^ 2

theorem quadraticTangentialMatrix_def (R : Type*) [CommRing R] (c : ℕ) :
    quadraticTangentialMatrix R c =
      Matrix.diagonal fun _ : Fin c ↦
        (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) R) ^ 2 := rfl

/-- **Sharpness Theorem 1 (Necessity of First-Order Jet Transversality)**: for every prime $p$ and
corank $c + 1 \ge 1$, $S = \mathrm{quadraticTangentialMatrix}\,(\mathbb{Z}/p\mathbb{Z})\,(c + 1)$
satisfies `originEvalMatrix S = 0` and `S.det = X_0 ^ (2 * (c + 1)) ≠ 0`, yet its first-order
Serre--Tate tangent matrix `serreTateMatrixJet 0 S` vanishes identically and its degree-$(c + 1)$
Taylor jet `MvPowerSeries.coeff (Finsupp.single 0 (c + 1)) S.det` is $0$. -/
theorem quadraticTangentialMatrix_jet_vanishing_sharpness (p : ℕ) [Fact p.Prime] (c : ℕ) :
    originEvalMatrix (quadraticTangentialMatrix (ZMod p) (c + 1)) = 0 ∧
      (quadraticTangentialMatrix (ZMod p) (c + 1)).det =
        (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ (2 * (c + 1)) ∧
      (quadraticTangentialMatrix (ZMod p) (c + 1)).det ≠ 0 ∧
      serreTateMatrixJet 0 (quadraticTangentialMatrix (ZMod p) (c + 1)) = 0 ∧
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (c + 1))
        (quadraticTangentialMatrix (ZMod p) (c + 1)).det = 0 := by
  have hS₀ : originEvalMatrix (quadraticTangentialMatrix (ZMod p) (c + 1)) = 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [originEvalMatrix_apply, quadraticTangentialMatrix_def, Matrix.diagonal_apply_eq,
        map_pow, originEval_X, sq, zero_mul, Matrix.zero_apply]
    · rw [originEvalMatrix_apply, quadraticTangentialMatrix_def, Matrix.diagonal_apply_ne _ hab,
        map_zero, Matrix.zero_apply]
  have hdet :
      (quadraticTangentialMatrix (ZMod p) (c + 1)).det =
        (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ (2 * (c + 1)) := by
    rw [quadraticTangentialMatrix_def, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
  have hdet_ne : (quadraticTangentialMatrix (ZMod p) (c + 1)).det ≠ 0 := by
    rw [hdet]
    intro hz
    have hcf := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (2 * (c + 1)))) hz
    rw [MvPowerSeries.coeff_X_pow, ite_eq_left rfl, coeff_zero] at hcf
    exact one_ne_zero hcf
  have hjet0 : serreTateMatrixJet 0 (quadraticTangentialMatrix (ZMod p) (c + 1)) = 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [serreTateMatrixJet_def, originEvalMatrix_apply, serreTateMatrixDeriv_apply,
        quadraticTangentialMatrix_def, Matrix.diagonal_apply_eq, sq, serreTateDeriv_mul,
        serreTateDeriv_X_self, map_add, map_mul, map_mul, originEval_X, zero_mul, mul_zero,
        add_zero, Matrix.zero_apply]
    · rw [serreTateMatrixJet_def, originEvalMatrix_apply, serreTateMatrixDeriv_apply,
        quadraticTangentialMatrix_def, Matrix.diagonal_apply_ne _ hab, serreTateDeriv_zero,
        map_zero, Matrix.zero_apply]
  have hcf0 :
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (c + 1))
        (quadraticTangentialMatrix (ZMod p) (c + 1)).det = 0 := by
    simpa only [Fintype.card_fin] using
      (coeff_single_card_det_eq_det_serreTateMatrixJet (0 : Fin 1) hS₀).trans
        (by rw [hjet0, Matrix.det_zero])
  exact ⟨hS₀, hdet, hdet_ne, hjet0, hcf0⟩

/-- In corank $1$, `quadraticTangentialMatrix` violates `IsTransverseSerreTateJet` and its diagonal
entry belongs to the square of the augmentation ideal $\mathfrak{m}^2$. -/
theorem quadraticTangentialMatrix_not_transverse_and_mem_augSq (p : ℕ) [Fact p.Prime] :
    ¬ IsTransverseSerreTateJet (fun _ : Fin 1 ↦ (0 : Fin 1))
        (fun a : Fin 1 ↦ quadraticTangentialMatrix (ZMod p) 1 a a) ∧
      quadraticTangentialMatrix (ZMod p) 1 0 0 ∈
        serreTateAugIdeal (Fin 1) (ZMod p) ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro htr
    have hu := htr.2
    rw [serreTateJacobianDet_unique] at hu
    have h0 :
        originEval (serreTateDeriv (0 : Fin 1) (quadraticTangentialMatrix (ZMod p) 1 0 0)) =
          0 := by
      have hj := (quadraticTangentialMatrix_jet_vanishing_sharpness p 0).2.2.2.1
      have h00 := congrFun (congrFun hj 0) 0
      rwa [serreTateMatrixJet_def, originEvalMatrix_apply, serreTateMatrixDeriv_apply,
        Matrix.zero_apply] at h00
    change IsUnit
      (originEval (serreTateDeriv (0 : Fin 1) (quadraticTangentialMatrix (ZMod p) 1 0 0))) at hu
    rw [h0] at hu
    exact not_isUnit_zero hu
  · rw [quadraticTangentialMatrix_def, Matrix.diagonal_apply_eq, sq, sq]
    apply Ideal.mul_mem_mul
    · rw [mem_serreTateAugIdeal_iff, originEval_X]
    · rw [mem_serreTateAugIdeal_iff, originEval_X]

/-- **Shared-Carrier Sharpness Family 2 (Frobenius-Power Torus Deformation)**:
$S_{\mathrm{Frob}, p}(X) = ((1 + X_0)^p - 1) \cdot I_c \in
M_c(R[\![ X_{\mathrm{Fin}\,1} ]\!])$, defined by the identical algebraic formula for
both $R = \mathbb{Z}/p\mathbb{Z}$ and $R = \mathbb{Z}$. -/
noncomputable def frobeniusPowerMatrix (p : ℕ) (R : Type*) [CommRing R] (c : ℕ) :
    Matrix (Fin c) (Fin c) (MvPowerSeries (Fin 1) R) :=
  Matrix.diagonal fun _ : Fin c ↦ serreTateTorusParam (R := R) (0 : Fin 1) ^ p - 1

theorem frobeniusPowerMatrix_def (p : ℕ) (R : Type*) [CommRing R] (c : ℕ) :
    frobeniusPowerMatrix p R c =
      Matrix.diagonal fun _ : Fin c ↦ serreTateTorusParam (R := R) (0 : Fin 1) ^ p - 1 := rfl

/-- **Sharpness Theorem 2A (Characteristic-$p$ Frobenius-Power Jet Annihilation)**: over
$\mathbb{Z}/p\mathbb{Z}$, `frobeniusPowerMatrix p (ZMod p) (c + 1)` vanishes at the origin and has
nonzero determinant $X_0^{p(c + 1)} \ne 0$, yet `serreTateMatrixDeriv 0` and `serreTateDeriv 0` of
its determinant vanish identically across the entire formal torus, violating
`IsTransverseSerreTateJet`. -/
theorem frobeniusPowerMatrix_charP_sharpness (p : ℕ) [Fact p.Prime] (c : ℕ) :
    originEvalMatrix (frobeniusPowerMatrix p (ZMod p) (c + 1)) = 0 ∧
      (frobeniusPowerMatrix p (ZMod p) (c + 1)).det =
        (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ (p * (c + 1)) ∧
      (frobeniusPowerMatrix p (ZMod p) (c + 1)).det ≠ 0 ∧
      serreTateMatrixDeriv 0 (frobeniusPowerMatrix p (ZMod p) (c + 1)) = 0 ∧
      serreTateDeriv 0 (frobeniusPowerMatrix p (ZMod p) (c + 1)).det = 0 ∧
      ¬ IsTransverseSerreTateJet (fun _ : Fin 1 ↦ (0 : Fin 1))
          (fun a : Fin 1 ↦ frobeniusPowerMatrix p (ZMod p) 1 a a) := by
  have hentry :
      serreTateTorusParam (R := ZMod p) (0 : Fin 1) ^ p - 1 =
        (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ p := by
    rw [serreTateTorusParam_pow_charP p (0 : Fin 1), add_sub_cancel_left]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hS₀ : originEvalMatrix (frobeniusPowerMatrix p (ZMod p) (c + 1)) = 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [originEvalMatrix_apply, frobeniusPowerMatrix_def, Matrix.diagonal_apply_eq, hentry,
        map_pow, originEval_X, zero_pow hp_pos.ne', Matrix.zero_apply]
    · rw [originEvalMatrix_apply, frobeniusPowerMatrix_def, Matrix.diagonal_apply_ne _ hab,
        map_zero, Matrix.zero_apply]
  have hdet :
      (frobeniusPowerMatrix p (ZMod p) (c + 1)).det =
        (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) ^ (p * (c + 1)) := by
    rw [frobeniusPowerMatrix_def, Matrix.det_diagonal]
    simp only [hentry, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hdet_ne : (frobeniusPowerMatrix p (ZMod p) (c + 1)).det ≠ 0 := by
    rw [hdet]
    intro hz
    have hcf := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (p * (c + 1)))) hz
    rw [MvPowerSeries.coeff_X_pow, ite_eq_left rfl, coeff_zero] at hcf
    exact one_ne_zero hcf
  have hmderiv : serreTateMatrixDeriv 0 (frobeniusPowerMatrix p (ZMod p) (c + 1)) = 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [serreTateMatrixDeriv_apply, frobeniusPowerMatrix_def, Matrix.diagonal_apply_eq,
        serreTateDeriv_sub, serreTateDeriv_pow_charP p (0 : Fin 1), serreTateDeriv_one,
        sub_zero, Matrix.zero_apply]
    · rw [serreTateMatrixDeriv_apply, frobeniusPowerMatrix_def, Matrix.diagonal_apply_ne _ hab,
        serreTateDeriv_zero, Matrix.zero_apply]
  have hdet_deriv : serreTateDeriv 0 (frobeniusPowerMatrix p (ZMod p) (c + 1)).det = 0 := by
    rw [hdet, mul_comm p (c + 1), pow_mul, serreTateDeriv_pow_charP p (0 : Fin 1)]
  have hnot_tr :
      ¬ IsTransverseSerreTateJet (fun _ : Fin 1 ↦ (0 : Fin 1))
          (fun a : Fin 1 ↦ frobeniusPowerMatrix p (ZMod p) 1 a a) := by
    intro htr
    have hu := htr.2
    rw [serreTateJacobianDet_unique] at hu
    change IsUnit (originEval (serreTateDeriv (0 : Fin 1)
      (frobeniusPowerMatrix p (ZMod p) 1 0 0))) at hu
    rw [frobeniusPowerMatrix_def, Matrix.diagonal_apply_eq, serreTateDeriv_sub,
      serreTateDeriv_pow_charP p (0 : Fin 1), serreTateDeriv_one, sub_zero, map_zero] at hu
    exact not_isUnit_zero hu
  exact ⟨hS₀, hdet, hdet_ne, hmderiv, hdet_deriv, hnot_tr⟩

/-- **Sharpness Theorem 2B (Characteristic-$0$ Contrast on the Identical Carrier)**: over
$\mathbb{Z}$, `frobeniusPowerMatrix p ℤ 1` vanishes at the origin yet has nonvanishing first-order
Katz--Serre--Tate jet equal to `(p : ℤ) ≠ 0`, proving that Frobenius-power jet annihilation holds
exclusively in characteristic $p$. -/
theorem frobeniusPowerMatrix_charZero_contrast (p : ℕ) [Fact p.Prime] :
    originEvalMatrix (frobeniusPowerMatrix p ℤ 1) = 0 ∧
      originEval (serreTateDeriv 0 (frobeniusPowerMatrix p ℤ 1).det) = (p : ℤ) ∧
      originEval (serreTateDeriv 0 (frobeniusPowerMatrix p ℤ 1).det) ≠ 0 := by
  have hS₀ : originEvalMatrix (frobeniusPowerMatrix p ℤ 1) = 0 := by
    ext a b
    fin_cases a
    fin_cases b
    rw [originEvalMatrix_apply, frobeniusPowerMatrix_def, Matrix.diagonal_apply_eq, map_sub,
      map_pow, originEval_torusParam, one_pow, map_one, sub_self, Matrix.zero_apply]
  have hjet : originEval (serreTateDeriv 0 (frobeniusPowerMatrix p ℤ 1).det) = (p : ℤ) := by
    rw [frobeniusPowerMatrix_def, Matrix.det_fin_one, Matrix.diagonal_apply_eq,
      serreTateDeriv_sub, serreTateDeriv_one, sub_zero, serreTateDeriv_torusParam_pow,
      map_mul, map_natCast, map_pow, originEval_torusParam, one_pow, mul_one]
  have hne : originEval (serreTateDeriv 0 (frobeniusPowerMatrix p ℤ 1).det) ≠ 0 := by
    rw [hjet]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨hS₀, hjet, hne⟩

/-- Explicit $p = 3$ and $p = 5$ characteristic-$p$ vs. characteristic-$0$ Frobenius-power
contrast. -/
theorem frobeniusPowerMatrix_three_and_five_contrast :
    serreTateDeriv 0 (frobeniusPowerMatrix 3 (ZMod 3) 1).det = 0 ∧
      originEval (serreTateDeriv 0 (frobeniusPowerMatrix 3 ℤ 1).det) = 3 ∧
      serreTateDeriv 0 (frobeniusPowerMatrix 5 (ZMod 5) 1).det = 0 ∧
      originEval (serreTateDeriv 0 (frobeniusPowerMatrix 5 ℤ 1).det) = 5 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨(@frobeniusPowerMatrix_charP_sharpness 3 hp3 0).2.2.2.2.1,
    (@frobeniusPowerMatrix_charZero_contrast 3 hp3).2.1,
    (@frobeniusPowerMatrix_charP_sharpness 5 hp5 0).2.2.2.2.1,
    (@frobeniusPowerMatrix_charZero_contrast 5 hp5).2.1⟩

/-- Equivalence `Unit ⊕ Unit ≃ Fin 2` used to compute $2 \times 2$ block determinants on
`Unit ⊕ Unit`. -/
private def unitSumEquivFinTwo : Unit ⊕ Unit ≃ Fin 2 where
  toFun
    | Sum.inl () => 0
    | Sum.inr () => 1
  invFun
    | 0 => Sum.inl ()
    | 1 => Sum.inr ()
  left_inv x := by
    cases x with
    | inl u =>
      cases u
      rfl
    | inr u =>
      cases u
      rfl
  right_inv i := by
    fin_cases i
    · rfl
    · rfl

/-- **Shared-Carrier Sharpness Family 3 (Degenerate Anchor Block)**: on the signature-$(1, 1)$
carrier `Unit ⊕ Unit` over $\mathbb{Z}/p\mathbb{Z}$, set $A = 0$, $B = 1$, $C = 1$, and
$D = (X_{(0,0)})$. -/
def degenerateAnchorA (p : ℕ) :
    Matrix Unit Unit (MvPowerSeries (UnitarySerreTateIdx 1 1) (ZMod p)) :=
  0

/-- Linear perturbation block $D = (X_{(0,0)})$ for the degenerate-anchor counterexample on
signature $(1, 1)$. -/
noncomputable def degenerateAnchorD (p : ℕ) :
    Matrix Unit Unit (MvPowerSeries (UnitarySerreTateIdx 1 1) (ZMod p)) :=
  Matrix.of fun _ _ ↦ MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1))

/-- Full $2 \times 2$ (`Unit ⊕ Unit`) block matrix $\bigl(\begin{smallmatrix} 0 & 1 \\
1 & X_{(0,0)} \end{smallmatrix}\bigr)$ with singular special-fiber anchor $A = 0$. -/
noncomputable def degenerateAnchorBlockMatrix (p : ℕ) :
    Matrix (Unit ⊕ Unit) (Unit ⊕ Unit)
      (MvPowerSeries (UnitarySerreTateIdx 1 1) (ZMod p)) :=
  Matrix.fromBlocks (degenerateAnchorA p) 1 1 (degenerateAnchorD p)

theorem degenerateAnchorBlockMatrix_def (p : ℕ) :
    degenerateAnchorBlockMatrix p =
      Matrix.fromBlocks (degenerateAnchorA p) 1 1 (degenerateAnchorD p) := rfl

/-- **Sharpness Theorem 3 (Necessity of `IsUnit (originEvalMatrix A).det` for Schur Strata
Factorization)**: for `degenerateAnchorBlockMatrix p`, `originEvalMatrix (strataSchurMatrix ...)`
still vanishes (`strataHasseSeries = X_{(0,0)}`), yet `(originEvalMatrix A).det = 0` causes both
Schur determinant factorization and the corank-$1$ differential formula to fail:
`(degenerateAnchorBlockMatrix p).det = -1 ≠ 0 = A.det * strataHasseSeries`. -/
theorem degenerateAnchor_schur_factorization_fails (p : ℕ) [Fact p.Prime] :
    (originEvalMatrix (degenerateAnchorA p)).det = 0 ∧
      ¬ IsAnchoredStrataBlock (degenerateAnchorA p) 1 1 (degenerateAnchorD p) ∧
      originEvalMatrix
        (strataSchurMatrix (degenerateAnchorA p) 1 1 (degenerateAnchorD p)) = 0 ∧
      strataHasseSeries (degenerateAnchorA p) 1 1 (degenerateAnchorD p) =
        MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) ∧
      (degenerateAnchorBlockMatrix p).det = -1 ∧
      (degenerateAnchorBlockMatrix p).det ≠
        (degenerateAnchorA p).det *
          strataHasseSeries (degenerateAnchorA p) 1 1 (degenerateAnchorD p) := by
  have hAdet0 : (originEvalMatrix (degenerateAnchorA p)).det = 0 := by
    rw [degenerateAnchorA, originEvalMatrix_zero, Matrix.det_zero]
  have hnot_anch : ¬ IsAnchoredStrataBlock (degenerateAnchorA p) 1 1 (degenerateAnchorD p) := by
    rw [isAnchoredStrataBlock_iff, hAdet0]
    exact fun h ↦ not_isUnit_zero h.1
  have h0inv : (degenerateAnchorA p)⁻¹ = 0 := by
    rw [degenerateAnchorA, Matrix.inv_def, Matrix.det_zero, Ring.inverse_zero, zero_smul]
  have hS :
      strataSchurMatrix (degenerateAnchorA p) 1 1 (degenerateAnchorD p) =
        degenerateAnchorD p := by
    rw [strataSchurMatrix_eq_sub, h0inv, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  have hS₀ :
      originEvalMatrix
        (strataSchurMatrix (degenerateAnchorA p) 1 1 (degenerateAnchorD p)) = 0 := by
    rw [hS]
    ext a b
    rw [originEvalMatrix_apply, degenerateAnchorD, Matrix.of_apply, originEval_X,
      Matrix.zero_apply]
  have hH :
      strataHasseSeries (degenerateAnchorA p) 1 1 (degenerateAnchorD p) =
        MvPowerSeries.X ((0 : Fin 1), (0 : Fin 1)) := by
    rw [strataHasseSeries_unique, hS, degenerateAnchorD, Matrix.of_apply]
  have hfull_det : (degenerateAnchorBlockMatrix p).det = -1 := by
    rw [← Matrix.det_reindex_self unitSumEquivFinTwo (degenerateAnchorBlockMatrix p),
      Matrix.det_fin_two]
    change (degenerateAnchorBlockMatrix p (Sum.inl ()) (Sum.inl ())) *
        (degenerateAnchorBlockMatrix p (Sum.inr ()) (Sum.inr ())) -
      (degenerateAnchorBlockMatrix p (Sum.inl ()) (Sum.inr ())) *
        (degenerateAnchorBlockMatrix p (Sum.inr ()) (Sum.inl ())) = -1
    simp [degenerateAnchorBlockMatrix_def, degenerateAnchorA, degenerateAnchorD]
  have hprod0 :
      (degenerateAnchorA p).det *
          strataHasseSeries (degenerateAnchorA p) 1 1 (degenerateAnchorD p) = 0 := by
    rw [degenerateAnchorA, Matrix.det_zero, zero_mul]
  have hne :
      (degenerateAnchorBlockMatrix p).det ≠
        (degenerateAnchorA p).det *
          strataHasseSeries (degenerateAnchorA p) 1 1 (degenerateAnchorD p) := by
    rw [hfull_det, hprod0, neg_ne_zero]
    exact one_ne_zero
  exact ⟨hAdet0, hnot_anch, hS₀, hH, hfull_det, hne⟩

/-- On the degenerate-anchor family, `originEval (serreTateDeriv (0, 0) M.det) = 0` while the
formal `strataHasseSeries` has unit first-order jet $= 1$ (including explicitly at $p = 3$ and
$p = 5$). -/
theorem degenerateAnchor_differential_formula_fails (p : ℕ) [Fact p.Prime] :
    originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1))
        (degenerateAnchorBlockMatrix p).det) = 0 ∧
      originEval (serreTateDeriv ((0 : Fin 1), (0 : Fin 1))
        (strataHasseSeries (degenerateAnchorA p) 1 1 (degenerateAnchorD p))) = 1 ∧
      (degenerateAnchorBlockMatrix 3).det = -1 ∧
      (degenerateAnchorBlockMatrix 5).det = -1 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdet := (degenerateAnchor_schur_factorization_fails p).2.2.2.2.1
  have hH := (degenerateAnchor_schur_factorization_fails p).2.2.2.1
  refine ⟨?_, ?_, (@degenerateAnchor_schur_factorization_fails 3 hp3).2.2.2.2.1,
    (@degenerateAnchor_schur_factorization_fails 5 hp5).2.2.2.2.1⟩
  · rw [hdet, serreTateDeriv_neg, serreTateDeriv_one, neg_zero, map_zero]
  · rw [hH, serreTateDeriv_X_self, originEval_torusParam]

end SharedCarrierSharpness

end NumberTheory.UnitaryShimura.HasseJetTransversality
