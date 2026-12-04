module

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.ComplexInteraction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Onsite Charge Averaging, Homological Inverse, and ADHH Recursion

This module develops integer-spectrum onsite charge operators on finite quantum spin systems,
their unitary phase conjugations, Fourier charge-sector projections and charge averaging,
the homological inverse operator solving `[S_{N,ν}(V), ν N] = -V` on zero-charge-average
perturbations, and the Abanin–De Roeck–Ho–Huveneers (ADHH) iterative elimination recursion on
`QuantumSpin.LabeledInteraction`. All results are proved under standard Lean axioms.

## Main declarations

- `QuantumSpin.OnsiteCharge`, `QuantumSpin.OnsiteCharge.ofIntSmulProj`,
  `QuantumSpin.embedSite`, `QuantumSpin.OnsiteCharge.regionOp`: integer-spectrum onsite charges,
  projection-based constructor, single-site embedding, and local region charge operators.
- `QuantumSpin.chargeConj`: unitary phase conjugation `e^{i θ N_X} W e^{-i θ N_X}` with
  periodicity, `L²` operator-norm invariance, inclusion compatibility, and derivative formula.
- `QuantumSpin.chargeProjMat`, `QuantumSpin.chargeProj`, `QuantumSpin.chargeAvg`: Fourier
  charge-sector projection and charge averaging on local matrices and labeled interactions, with
  Hermiticity preservation, commutation with `N.regionOp`, and local-norm contractivity
  `QuantumSpin.localNorm_chargeAvg_le` and `QuantumSpin.localNorm_sub_chargeAvg_le`.
- `QuantumSpin.homologicalInvMat`, `QuantumSpin.homologicalInv`: homological inverse operator
  satisfying `QuantumSpin.homologicalInvMat_comm_charge`,
  `QuantumSpin.toOp_homologicalInv_comm_charge`, skew-Hermiticity on Hermitian inputs, and the
  exact local-norm bound `QuantumSpin.localNorm_homologicalInv_le`.
- `QuantumSpin.adhhKappa`, `QuantumSpin.conjExpAvg`, `QuantumSpin.adhhStep`,
  `QuantumSpin.adhhH`, `QuantumSpin.adhhD`, `QuantumSpin.adhhV`, `QuantumSpin.adhhA`,
  `QuantumSpin.adhhUnitary`: the ADHH recursion schedule, Duhamel conjugation average, interaction-
  level step, and unitary conjugation identity `QuantumSpin.adhhUnitary_conj_eq`.
- `QuantumSpin.exists_nontrivial_two_site_charge_averaging`: non-vacuity witness on a two-site
  spin-1/2 system.
-/

public section

namespace QuantumSpin

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Private matrix exponential and integral helpers -/

section PrivateHelpers

@[instance_reducible] private noncomputable def matrixNormedAlgebraRat
    (n : Type*) [Fintype n] [DecidableEq n] : NormedAlgebra ℚ (Matrix n n ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
private lemma exp_add_comm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  let _ := matrixNormedAlgebraRat n; exact NormedSpace.exp_add_of_commute h
private lemma exp_mul_exp_neg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← exp_add_comm (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
private lemma exp_neg_mul_exp {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← exp_add_comm (Commute.refl A).neg_left, neg_add_cancel, NormedSpace.exp_zero]
private lemma exp_continuous_mat {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := by
  let _ := matrixNormedAlgebraRat n; exact NormedSpace.exp_continuous

private lemma exp_smul_of_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (z : ℂ) {Q : Matrix n n ℂ} (hQ : Q * Q = Q) :
    NormedSpace.exp (z • Q) = (1 - Q) + Complex.exp z • Q := by
  have hQpow : ∀ k : ℕ, Q ^ (k + 1) = Q := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hQ]
  have hexp : Summable fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • (z • Q) ^ m :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • Q)
  have hcomplex : Summable fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ * z ^ m := by
    simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℂ) z
  let f : ℂ →L[ℂ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap (LinearMap.smulRight (1 : ℂ →ₗ[ℂ] ℂ) Q)
  have hsumQ : (∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹ * z ^ (k + 1)) • Q) =
      (∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * z ^ (k + 1)) • Q := by
    simpa [f] using (((summable_nat_add_iff 1).mpr hcomplex).hasSum.map f f.continuous).tsum_eq
  have hcexp : Complex.exp z = 1 + ∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ * z ^ (k + 1) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    change (∑' m : ℕ, (m.factorial : ℂ)⁻¹ • z ^ m) = _
    simp_rw [smul_eq_mul]; rw [hcomplex.tsum_eq_zero_add]; simp
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  change (∑' m : ℕ, (m.factorial : ℂ)⁻¹ • (z • Q) ^ m) = _
  rw [hexp.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  simp_rw [smul_pow, hQpow, smul_smul]
  rw [hsumQ, hcexp, add_smul, one_smul]; abel

private lemma exp_skewHermitian_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : Aᴴ = -A) : NormedSpace.exp A ∈ unitary (Matrix n n ℂ) := by
  let _ := matrixNormedAlgebraRat n; exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hA
private lemma exp_I_smul_real_hermitian_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • H) ∈ unitary (Matrix n n ℂ) := by
  refine exp_skewHermitian_mem_unitary ?_
  rw [Matrix.conjTranspose_smul, hH.eq, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  simp [neg_smul, mul_comm]
private lemma norm_exp_I_smul_conj {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (θ : ℝ) (W : Matrix n n ℂ) :
    ‖NormedSpace.exp ((Complex.I * (θ : ℂ)) • H) * W *
      NormedSpace.exp (-((Complex.I * (θ : ℂ)) • H))‖ = ‖W‖ := by
  have hV : NormedSpace.exp (-((Complex.I * (θ : ℂ)) • H)) ∈ unitary (Matrix n n ℂ) := by
    rw [show -((Complex.I * (θ : ℂ)) • H) = (Complex.I * ((-θ : ℝ) : ℂ)) • H by simp [neg_smul]]
    exact exp_I_smul_real_hermitian_mem_unitary hH (-θ)
  rw [CStarRing.norm_mul_mem_unitary _ hV,
    CStarRing.norm_mem_unitary_mul _ (exp_I_smul_real_hermitian_mem_unitary hH θ)]

private noncomputable def conjTransposeCLM (n : Type*) [Fintype n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨Matrix.conjTranspose, Matrix.conjTranspose_add⟩,
      fun r M ↦ by simp [Matrix.conjTranspose_smul]⟩
private noncomputable def commRightCLM {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun M ↦ M * A - A * M, fun M N ↦ by noncomm_ring⟩,
      fun r M ↦ by simp [smul_sub]⟩
private noncomputable def inclusionRealCLM {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {X Λ : Finset L} (h : X ⊆ Λ) :
    Matrix (X → S) (X → S) ℂ →L[ℝ] Matrix (Λ → S) (Λ → S) ℂ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨TauCeti.QuantumSpin.inclusion h, fun A B ↦ map_add _ A B⟩,
      fun r A ↦ map_smul (TauCeti.QuantumSpin.inclusion h) (r : ℂ) A⟩

private lemma hasDerivAt_exp_conj {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • A) * B * NormedSpace.exp (-((u : ℂ) • A)))
      (NormedSpace.exp ((t : ℂ) • A) * (A * B - B * A) * NormedSpace.exp (-((t : ℂ) • A))) t := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hsmul : ∀ u : ℝ, (u : ℂ) • A = u • A := fun u ↦ by ext i j; simp [Complex.real_smul]
  have hfun : (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • A) * B *
      NormedSpace.exp (-((u : ℂ) • A))) =
      (fun u : ℝ ↦ (NormedSpace.exp (u • A) * B) * NormedSpace.exp (u • (-A))) := by
    funext u; rw [hsmul u, smul_neg]
  rw [hfun]
  convert ((hasDerivAt_exp_smul_const A t).mul_const B).mul
    (hasDerivAt_exp_smul_const' (-A) t) using 1
  rw [hsmul t, smul_neg]; noncomm_ring
private lemma exp_conj_sub_eq_integral {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    NormedSpace.exp A * B * NormedSpace.exp (-A) - B =
      ∫ t in (0 : ℝ)..1,
        NormedSpace.exp ((t : ℂ) • A) * (A * B - B * A) * NormedSpace.exp (-((t : ℂ) • A)) := by
  have hcont : Continuous (fun t : ℝ ↦
      NormedSpace.exp ((t : ℂ) • A) * (A * B - B * A) * NormedSpace.exp (-((t : ℂ) • A))) :=
    ((exp_continuous_mat.comp (Complex.continuous_ofReal.smul continuous_const)).mul
      continuous_const).mul
      (exp_continuous_mat.comp (Complex.continuous_ofReal.smul continuous_const).neg)
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_exp_conj A B t) (hcont.intervalIntegrable 0 1)).symm

end PrivateHelpers

/-! ### Integer-spectrum onsite charges and local embeddings -/

/-- An integer-spectrum onsite charge on a quantum spin lattice `L` with local state space `S`:
a family of Hermitian single-site operators `siteOp x` satisfying `exp(2πi · siteOp x) = 1`. -/
structure OnsiteCharge (L S : Type*) [DecidableEq L] [Fintype S] [DecidableEq S] where
  /-- The Hermitian single-site charge matrix at each lattice site `x`. -/
  siteOp : L → Matrix S S ℂ
  /-- Every single-site charge matrix is Hermitian. -/
  isHermitian' : ∀ x, (siteOp x).IsHermitian
  /-- Every single-site charge matrix has integer spectrum (`exp(2πi · siteOp x) = 1`). -/
  exp_two_pi_I' : ∀ x, NormedSpace.exp ((2 * Real.pi * Complex.I : ℂ) • siteOp x) = 1

section OnsiteCharge

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- Construct an `OnsiteCharge` from integer weights `c` and Hermitian projections `Q`,
setting `siteOp x = (c x : ℂ) • Q x`. -/
def OnsiteCharge.ofIntSmulProj (c : L → ℤ) (Q : L → Matrix S S ℂ)
    (hH : ∀ x, (Q x).IsHermitian) (hIdem : ∀ x, Q x * Q x = Q x) :
    OnsiteCharge L S where
  siteOp x := (c x : ℂ) • Q x
  isHermitian' x := by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hH x).eq]; simp
  exp_two_pi_I' x := by
    rw [smul_smul, exp_smul_of_mul_self _ (hIdem x), mul_comm,
      Complex.exp_int_mul_two_pi_mul_I (c x), one_smul, sub_add_cancel]

theorem OnsiteCharge.ofIntSmulProj_def (c : L → ℤ) (Q : L → Matrix S S ℂ)
    (hH : ∀ x, (Q x).IsHermitian) (hIdem : ∀ x, Q x * Q x = Q x) :
    (OnsiteCharge.ofIntSmulProj c Q hH hIdem).siteOp = fun x ↦ (c x : ℂ) • Q x := by rfl
@[simp] theorem OnsiteCharge.ofIntSmulProj_siteOp (c : L → ℤ) (Q : L → Matrix S S ℂ)
    (hH : ∀ x, (Q x).IsHermitian) (hIdem : ∀ x, Q x * Q x = Q x) (x : L) :
    (OnsiteCharge.ofIntSmulProj c Q hH hIdem).siteOp x = (c x : ℂ) • Q x := by rfl

/-- Embed a single-site matrix `A` at site `x ∈ X` into `Matrix (X → S) (X → S) ℂ`. -/
def embedSite {X : Finset L} {x : L} (hx : x ∈ X) (A : Matrix S S ℂ) :
    Matrix (X → S) (X → S) ℂ :=
  TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hx)
    (Matrix.reindex (Equiv.funUnique ({x} : Finset L) S).symm
      (Equiv.funUnique ({x} : Finset L) S).symm A)

theorem embedSite_def {X : Finset L} {x : L} (hx : x ∈ X) (A : Matrix S S ℂ) :
    embedSite hx A =
      TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hx)
        (Matrix.reindex (Equiv.funUnique ({x} : Finset L) S).symm
          (Equiv.funUnique ({x} : Finset L) S).symm A) := by rfl
@[simp] theorem embedSite_zero {X : Finset L} {x : L} (hx : x ∈ X) :
    embedSite hx (0 : Matrix S S ℂ) = 0 := by simp [embedSite_def]
@[simp] theorem embedSite_one {X : Finset L} {x : L} (hx : x ∈ X) :
    embedSite hx (1 : Matrix S S ℂ) = 1 := by
  rw [embedSite_def]
  have h1 : Matrix.reindex (Equiv.funUnique ({x} : Finset L) S).symm
      (Equiv.funUnique ({x} : Finset L) S).symm (1 : Matrix S S ℂ) = 1 := by
    ext σ τ
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, Equiv.symm_symm,
      EmbeddingLike.apply_eq_iff_eq]
  rw [h1, map_one]
@[simp] theorem embedSite_add {X : Finset L} {x : L} (hx : x ∈ X) (A B : Matrix S S ℂ) :
    embedSite hx (A + B) = embedSite hx A + embedSite hx B := by
  rw [embedSite_def, embedSite_def, embedSite_def, ← map_add]; rfl
@[simp] theorem embedSite_smul {X : Finset L} {x : L} (hx : x ∈ X) (c : ℂ) (A : Matrix S S ℂ) :
    embedSite hx (c • A) = c • embedSite hx A := by
  rw [embedSite_def, embedSite_def, ← map_smul]; rfl
@[simp] theorem embedSite_mul {X : Finset L} {x : L} (hx : x ∈ X) (A B : Matrix S S ℂ) :
    embedSite hx (A * B) = embedSite hx A * embedSite hx B := by
  rw [embedSite_def, embedSite_def, embedSite_def, ← map_mul]; congr 1
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv A B _ (Equiv.funUnique ({x} : Finset L) S) _).symm
@[simp] theorem embedSite_conjTranspose {X : Finset L} {x : L} (hx : x ∈ X) (A : Matrix S S ℂ) :
    (embedSite hx A)ᴴ = embedSite hx Aᴴ := by
  rw [embedSite_def, embedSite_def]
  change star (TauCeti.QuantumSpin.inclusion _ _) = TauCeti.QuantumSpin.inclusion _ _
  rw [← map_star]; congr 1
theorem isHermitian_embedSite {X : Finset L} {x : L} (hx : x ∈ X) {A : Matrix S S ℂ}
    (hA : A.IsHermitian) : (embedSite hx A).IsHermitian := by
  rw [Matrix.IsHermitian, embedSite_conjTranspose, hA.eq]
theorem inclusion_embedSite {X Λ : Finset L} (h : X ⊆ Λ) {x : L} (hx : x ∈ X)
    (A : Matrix S S ℂ) :
    TauCeti.QuantumSpin.inclusion h (embedSite hx A) = embedSite (h hx) A := by
  rw [embedSite_def, embedSite_def, TauCeti.QuantumSpin.inclusion_inclusion]
theorem commute_embedSite {X : Finset L} {x y : L} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (A B : Matrix S S ℂ) : Commute (embedSite hx A) (embedSite hy B) :=
  TauCeti.QuantumSpin.commute_inclusion_inclusion
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_subset_iff.mpr hy)
    (Finset.disjoint_singleton.mpr hxy) _ _
theorem commute_embedSite_inclusion {X Λ : Finset L} (h : X ⊆ Λ) {y : L} (hy : y ∈ Λ)
    (hyX : y ∉ X) (A : Matrix S S ℂ) (W : Matrix (X → S) (X → S) ℂ) :
    Commute (embedSite hy A) (TauCeti.QuantumSpin.inclusion h W) :=
  TauCeti.QuantumSpin.commute_inclusion_inclusion
    (Finset.singleton_subset_iff.mpr hy) h (Finset.disjoint_singleton_left.mpr hyX) _ W
theorem exp_embedSite {X : Finset L} {x : L} (hx : x ∈ X) (A : Matrix S S ℂ) :
    NormedSpace.exp (embedSite hx A) = embedSite hx (NormedSpace.exp A) := by
  let _ := matrixNormedAlgebraRat S
  let f : Matrix S S ℂ →+* Matrix (X → S) (X → S) ℂ :=
    ⟨⟨⟨embedSite hx, embedSite_one hx⟩, embedSite_mul hx⟩, embedSite_zero hx, embedSite_add hx⟩
  let l : Matrix S S ℂ →ₗ[ℂ] Matrix (X → S) (X → S) ℂ :=
    ⟨⟨embedSite hx, embedSite_add hx⟩, embedSite_smul hx⟩
  exact (NormedSpace.map_exp f l.continuous_of_finiteDimensional A).symm

/-- The local charge operator `N_X = ∑_{x ∈ X} N_x` on a finite region `X : Finset L`. -/
def OnsiteCharge.regionOp (N : OnsiteCharge L S) (X : Finset L) :
    Matrix (X → S) (X → S) ℂ :=
  ∑ x ∈ X.attach, embedSite x.2 (N.siteOp x.1)
theorem OnsiteCharge.regionOp_def (N : OnsiteCharge L S) (X : Finset L) :
    N.regionOp X = ∑ x ∈ X.attach, embedSite x.2 (N.siteOp x.1) := by rfl
@[simp] theorem OnsiteCharge.regionOp_empty (N : OnsiteCharge L S) : N.regionOp ∅ = 0 := by
  simp [OnsiteCharge.regionOp_def]

/-- Every local region charge operator `N.regionOp X` is Hermitian. -/
theorem OnsiteCharge.isHermitian_regionOp (N : OnsiteCharge L S) (X : Finset L) :
    (N.regionOp X).IsHermitian := by
  rw [OnsiteCharge.regionOp_def]
  exact Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.isHermitian_zero fun x _ ↦ isHermitian_embedSite x.2 (N.isHermitian' x.1)

/-- Decomposition of `N.regionOp Λ` into the inclusion of `N.regionOp X` and the complement sum
over `Λ \ X`. -/
theorem OnsiteCharge.regionOp_split (N : OnsiteCharge L S) {X Λ : Finset L} (h : X ⊆ Λ) :
    N.regionOp Λ =
      TauCeti.QuantumSpin.inclusion h (N.regionOp X) +
        ∑ y ∈ (Λ \ X).attach, embedSite (Finset.sdiff_subset y.2) (N.siteOp y.1) := by
  let f : L → Matrix (Λ → S) (Λ → S) ℂ :=
    fun x ↦ if hx : x ∈ Λ then embedSite hx (N.siteOp x) else 0
  rw [show N.regionOp Λ = ∑ x ∈ Λ, f x by
        rw [OnsiteCharge.regionOp_def, ← Finset.sum_attach Λ f]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [f, x.2],
      show TauCeti.QuantumSpin.inclusion h (N.regionOp X) = ∑ x ∈ X, f x by
        rw [OnsiteCharge.regionOp_def, map_sum, ← Finset.sum_attach X f]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [inclusion_embedSite h x.2]; simp [f, h x.2],
      show ∑ y ∈ (Λ \ X).attach, embedSite (Finset.sdiff_subset y.2) (N.siteOp y.1) =
          ∑ y ∈ Λ \ X, f y by
        rw [← Finset.sum_attach (Λ \ X) f]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [f, Finset.sdiff_subset y.2],
      ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

/-- If every single-site charge operator vanishes on `X`, then `N.regionOp X = 0`. -/
theorem OnsiteCharge.regionOp_eq_zero_of_siteOp_eq_zero (N : OnsiteCharge L S) {X : Finset L}
    (h0 : ∀ x ∈ X, N.siteOp x = 0) : N.regionOp X = 0 := by
  rw [OnsiteCharge.regionOp_def]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [h0 x.1 x.2, embedSite_zero]

/-- Every local region charge operator has integer spectrum: `exp(2πi · N_X) = 1`. -/
theorem OnsiteCharge.exp_two_pi_I_regionOp (N : OnsiteCharge L S) (X : Finset L) :
    NormedSpace.exp ((2 * Real.pi * Complex.I : ℂ) • N.regionOp X) = 1 := by
  let _ := matrixNormedAlgebraRat (X → S)
  let c : ℂ := 2 * Real.pi * Complex.I
  rw [OnsiteCharge.regionOp_def, Finset.smul_sum]
  have hpw : (X.attach : Set X).Pairwise
      (Function.onFun Commute fun x : X ↦ c • embedSite x.2 (N.siteOp x.1)) := fun x _ y _ hxy ↦
    ((commute_embedSite x.2 y.2 (fun h ↦ hxy (Subtype.ext h)) _ _).smul_left c).smul_right c
  rw [NormedSpace.exp_sum_of_commute X.attach _ hpw]
  refine (Finset.noncommProd_eq_pow_card X.attach _ _ (1 : Matrix (X → S) (X → S) ℂ) fun x _ ↦ ?_)
    |>.trans (one_pow _)
  rw [← embedSite_smul, exp_embedSite, N.exp_two_pi_I' x.1, embedSite_one]

/-! ### Unitary phase conjugation -/

/-- Unitary phase conjugation `chargeConj N X θ W = exp(i θ N_X) * W * exp(-i θ N_X)`. -/
noncomputable def chargeConj (N : OnsiteCharge L S) (X : Finset L) (θ : ℝ)
    (W : Matrix (X → S) (X → S) ℂ) : Matrix (X → S) (X → S) ℂ :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • N.regionOp X) * W *
    NormedSpace.exp (-((Complex.I * (θ : ℂ)) • N.regionOp X))

theorem chargeConj_def (N : OnsiteCharge L S) (X : Finset L) (θ : ℝ)
    (W : Matrix (X → S) (X → S) ℂ) :
    chargeConj N X θ W =
      NormedSpace.exp ((Complex.I * (θ : ℂ)) • N.regionOp X) * W *
        NormedSpace.exp (-((Complex.I * (θ : ℂ)) • N.regionOp X)) := by rfl

@[simp] theorem chargeConj_zero (N : OnsiteCharge L S) (X : Finset L)
    (W : Matrix (X → S) (X → S) ℂ) : chargeConj N X 0 W = W := by simp [chargeConj_def]
@[simp] theorem chargeConj_zero_mat (N : OnsiteCharge L S) (X : Finset L) (θ : ℝ) :
    chargeConj N X θ 0 = 0 := by simp [chargeConj_def]
theorem chargeConj_add_mat (N : OnsiteCharge L S) (X : Finset L) (θ : ℝ)
    (W₁ W₂ : Matrix (X → S) (X → S) ℂ) :
    chargeConj N X θ (W₁ + W₂) = chargeConj N X θ W₁ + chargeConj N X θ W₂ := by
  simp [chargeConj_def, mul_add, add_mul]
theorem chargeConj_smul_mat (N : OnsiteCharge L S) (X : Finset L) (θ : ℝ) (c : ℂ)
    (W : Matrix (X → S) (X → S) ℂ) :
    chargeConj N X θ (c • W) = c • chargeConj N X θ W := by simp [chargeConj_def]

theorem chargeConj_add (N : OnsiteCharge L S) (X : Finset L) (θ₁ θ₂ : ℝ)
    (W : Matrix (X → S) (X → S) ℂ) :
    chargeConj N X (θ₁ + θ₂) W = chargeConj N X θ₁ (chargeConj N X θ₂ W) := by
  rw [chargeConj_def, chargeConj_def, chargeConj_def,
    show (Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ)) • N.regionOp X =
      (Complex.I * (θ₁ : ℂ)) • N.regionOp X + (Complex.I * (θ₂ : ℂ)) • N.regionOp X by
      push_cast; rw [mul_add, add_smul],
    neg_add, add_comm (-((Complex.I * (θ₁ : ℂ)) • N.regionOp X)),
    exp_add_comm (((Commute.refl (N.regionOp X)).smul_left _).smul_right _),
    exp_add_comm (((Commute.refl (N.regionOp X)).smul_left _).smul_right _).neg_left.neg_right]
  simp only [Matrix.mul_assoc]

/-- Unitary phase conjugation is `2π`-periodic in the angle `θ`. -/
theorem chargeConj_periodic (N : OnsiteCharge L S) (X : Finset L) (θ : ℝ)
    (W : Matrix (X → S) (X → S) ℂ) :
    chargeConj N X (θ + 2 * Real.pi) W = chargeConj N X θ W := by
  have h1 : NormedSpace.exp ((Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • N.regionOp X) = 1 := by
    convert N.exp_two_pi_I_regionOp X using 2; push_cast; ring_nf
  have h2 : NormedSpace.exp (-((Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • N.regionOp X)) = 1 := by
    have hmul := exp_neg_mul_exp ((Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • N.regionOp X)
    rwa [h1, mul_one] at hmul
  rw [chargeConj_add, chargeConj_def N X (2 * Real.pi), h1, h2, one_mul, mul_one]

/-- Unitary phase conjugation preserves the `L²` operator norm. -/
theorem norm_chargeConj (N : OnsiteCharge L S) (X : Finset L) (θ : ℝ)
    (W : Matrix (X → S) (X → S) ℂ) : ‖chargeConj N X θ W‖ = ‖W‖ :=
  norm_exp_I_smul_conj (N.isHermitian_regionOp X) θ W

/-- Unitary phase conjugation commutes with `Matrix.conjTranspose`. -/
theorem conjTranspose_chargeConj (N : OnsiteCharge L S) (X : Finset L) (θ : ℝ)
    (W : Matrix (X → S) (X → S) ℂ) : (chargeConj N X θ W)ᴴ = chargeConj N X θ Wᴴ := by
  rw [chargeConj_def, chargeConj_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ← Matrix.exp_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_neg,
    show ((Complex.I * (θ : ℂ)) • N.regionOp X)ᴴ = -((Complex.I * (θ : ℂ)) • N.regionOp X) by
      rw [Matrix.conjTranspose_smul, (N.isHermitian_regionOp X).eq, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]; simp [neg_smul, mul_comm],
    neg_neg, Matrix.mul_assoc]

theorem isHermitian_chargeConj (N : OnsiteCharge L S) (X : Finset L) (θ : ℝ)
    {W : Matrix (X → S) (X → S) ℂ} (hW : W.IsHermitian) : (chargeConj N X θ W).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_chargeConj, hW.eq]

/-- Unitary phase conjugation commutes with local algebra inclusions `A_X → A_Λ`. -/
theorem chargeConj_inclusion (N : OnsiteCharge L S) {X Λ : Finset L} (h : X ⊆ Λ) (θ : ℝ)
    (W : Matrix (X → S) (X → S) ℂ) :
    chargeConj N Λ θ (TauCeti.QuantumSpin.inclusion h W) =
      TauCeti.QuantumSpin.inclusion h (chargeConj N X θ W) := by
  let R : Matrix (Λ → S) (Λ → S) ℂ :=
    ∑ y ∈ (Λ \ X).attach, embedSite (Finset.sdiff_subset y.2) (N.siteOp y.1)
  have hR : ∀ M : Matrix (X → S) (X → S) ℂ, Commute R (TauCeti.QuantumSpin.inclusion h M) :=
    fun M ↦ Commute.sum_left _ _ _ fun y _ ↦
      commute_embedSite_inclusion h (Finset.sdiff_subset y.2) (Finset.mem_sdiff.mp y.2).2 _ M
  let z : ℂ := Complex.I * (θ : ℂ)
  rw [chargeConj_def, chargeConj_def, N.regionOp_split h, smul_add, neg_add,
    add_comm (-(z • _)) (-(z • R)),
    exp_add_comm (((hR (N.regionOp X)).symm.smul_left z).smul_right z),
    exp_add_comm (((hR (N.regionOp X)).smul_left z).smul_right z).neg_left.neg_right]
  have hcancel : NormedSpace.exp (z • R) * TauCeti.QuantumSpin.inclusion h W *
      NormedSpace.exp (-(z • R)) = TauCeti.QuantumSpin.inclusion h W := by
    rw [(((hR W).smul_left z).exp_left).eq, Matrix.mul_assoc, exp_mul_exp_neg, mul_one]
  rw [show NormedSpace.exp (z • TauCeti.QuantumSpin.inclusion h (N.regionOp X)) *
        NormedSpace.exp (z • R) * TauCeti.QuantumSpin.inclusion h W *
        (NormedSpace.exp (-(z • R)) *
          NormedSpace.exp (-(z • TauCeti.QuantumSpin.inclusion h (N.regionOp X)))) =
      NormedSpace.exp (z • TauCeti.QuantumSpin.inclusion h (N.regionOp X)) *
        (NormedSpace.exp (z • R) * TauCeti.QuantumSpin.inclusion h W *
          NormedSpace.exp (-(z • R))) *
        NormedSpace.exp (-(z • TauCeti.QuantumSpin.inclusion h (N.regionOp X))) by
      simp only [Matrix.mul_assoc],
    hcancel, map_mul, map_mul, ← TauCeti.QuantumSpin.exp_inclusion,
    ← TauCeti.QuantumSpin.exp_inclusion, map_neg, map_smul]

/-- An operator commuting with `N.regionOp X` is invariant under `chargeConj`. -/
theorem chargeConj_eq_self_of_commute (N : OnsiteCharge L S) (X : Finset L) (θ : ℝ)
    {W : Matrix (X → S) (X → S) ℂ} (hcomm : N.regionOp X * W = W * N.regionOp X) :
    chargeConj N X θ W = W := by
  rw [chargeConj_def]
  have hc := (Commute.smul_left hcomm (Complex.I * (θ : ℂ))).exp_left
  rw [hc.eq, Matrix.mul_assoc, exp_mul_exp_neg, mul_one]

/-- Derivative of unitary phase conjugation with respect to the angle `θ`. -/
theorem hasDerivAt_chargeConj (N : OnsiteCharge L S) (X : Finset L)
    (W : Matrix (X → S) (X → S) ℂ) (θ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ chargeConj N X u W)
      (Complex.I • (N.regionOp X * chargeConj N X θ W - chargeConj N X θ W * N.regionOp X))
      θ := by
  let K : Matrix (X → S) (X → S) ℂ := Complex.I • N.regionOp X
  have hfun : (fun u : ℝ ↦ chargeConj N X u W) =
      (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • K) * W * NormedSpace.exp (-((u : ℂ) • K))) := by
    funext u; simp [chargeConj_def, K, smul_smul, mul_comm]
  rw [hfun]
  have hc1 : Commute K (NormedSpace.exp ((θ : ℂ) • K)) :=
    (Commute.smul_left (Commute.refl K) (θ : ℂ)).exp_left.symm
  have hc2 : Commute (NormedSpace.exp (-((θ : ℂ) • K))) K :=
    ((Commute.smul_left (Commute.refl K) (θ : ℂ)).neg_left).exp_left
  convert hasDerivAt_exp_conj K W θ using 1
  rw [show Complex.I • (N.regionOp X * chargeConj N X θ W - chargeConj N X θ W * N.regionOp X) =
      K * (NormedSpace.exp ((θ : ℂ) • K) * W * NormedSpace.exp (-((θ : ℂ) • K))) -
        (NormedSpace.exp ((θ : ℂ) • K) * W * NormedSpace.exp (-((θ : ℂ) • K))) * K by
    simp only [chargeConj_def, K, smul_smul, mul_comm (θ : ℂ) Complex.I, smul_sub,
      smul_mul_assoc, mul_smul_comm]]
  simp only [← Matrix.mul_assoc]; rw [hc1.eq]
  simp only [Matrix.mul_assoc]; rw [hc2.eq]
  noncomm_ring

/-- Unitary phase conjugation `θ ↦ chargeConj N X θ W` is continuous. -/
theorem continuous_chargeConj (N : OnsiteCharge L S) (X : Finset L)
    (W : Matrix (X → S) (X → S) ℂ) : Continuous (fun θ : ℝ ↦ chargeConj N X θ W) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_chargeConj N X W θ).continuousAt

end OnsiteCharge

/-! ### Charge-sector projection and charge averaging -/

section ChargeProjection

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- Matrix-level Fourier charge-`ω` projection
`P_{N,ω}(W) = (2π)⁻¹ ∫_0^{2π} e^{-i ω θ} chargeConj N X θ W dθ`. -/
noncomputable def chargeProjMat (N : OnsiteCharge L S) (X : Finset L) (ω : ℤ)
    (W : Matrix (X → S) (X → S) ℂ) : Matrix (X → S) (X → S) ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) •
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(Complex.I * (ω : ℂ) * (θ : ℂ))) • chargeConj N X θ W

theorem chargeProjMat_def (N : OnsiteCharge L S) (X : Finset L) (ω : ℤ)
    (W : Matrix (X → S) (X → S) ℂ) :
    chargeProjMat N X ω W =
      ((2 * Real.pi : ℂ)⁻¹) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(Complex.I * (ω : ℂ) * (θ : ℂ))) • chargeConj N X θ W := by rfl

private lemma continuous_chargeProjIntegrand (N : OnsiteCharge L S) (X : Finset L) (ω : ℤ)
    (W : Matrix (X → S) (X → S) ℂ) :
    Continuous (fun θ : ℝ ↦
      Complex.exp (-(Complex.I * (ω : ℂ) * (θ : ℂ))) • chargeConj N X θ W) :=
  (Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).neg)).smul (continuous_chargeConj N X W)

@[simp] theorem chargeProjMat_zero (N : OnsiteCharge L S) (X : Finset L) (ω : ℤ) :
    chargeProjMat N X ω 0 = 0 := by simp [chargeProjMat_def]

theorem chargeProjMat_add (N : OnsiteCharge L S) (X : Finset L) (ω : ℤ)
    (W₁ W₂ : Matrix (X → S) (X → S) ℂ) :
    chargeProjMat N X ω (W₁ + W₂) = chargeProjMat N X ω W₁ + chargeProjMat N X ω W₂ := by
  simp only [chargeProjMat_def, chargeConj_add_mat, smul_add]
  rw [intervalIntegral.integral_add
    ((continuous_chargeProjIntegrand N X ω W₁).intervalIntegrable _ _)
    ((continuous_chargeProjIntegrand N X ω W₂).intervalIntegrable _ _), smul_add]

theorem chargeProjMat_smul (N : OnsiteCharge L S) (X : Finset L) (ω : ℤ) (c : ℂ)
    (W : Matrix (X → S) (X → S) ℂ) :
    chargeProjMat N X ω (c • W) = c • chargeProjMat N X ω W := by
  simp only [chargeProjMat_def, chargeConj_smul_mat, smul_comm _ c]
  rw [intervalIntegral.integral_smul, smul_comm]

theorem chargeProjMat_inclusion (N : OnsiteCharge L S) {X Λ : Finset L} (h : X ⊆ Λ) (ω : ℤ)
    (W : Matrix (X → S) (X → S) ℂ) :
    chargeProjMat N Λ ω (TauCeti.QuantumSpin.inclusion h W) =
      TauCeti.QuantumSpin.inclusion h (chargeProjMat N X ω W) := by
  rw [chargeProjMat_def, chargeProjMat_def, map_smul]
  congr 1
  simpa [inclusionRealCLM, chargeConj_inclusion, map_smul] using
    (inclusionRealCLM h).intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      ((continuous_chargeProjIntegrand N X ω W).intervalIntegrable 0 (2 * Real.pi))

theorem isHermitian_chargeProjMat_zero (N : OnsiteCharge L S) (X : Finset L)
    {W : Matrix (X → S) (X → S) ℂ} (hW : W.IsHermitian) :
    (chargeProjMat N X 0 W).IsHermitian := by
  rw [Matrix.IsHermitian, chargeProjMat_def, Matrix.conjTranspose_smul]
  have hstar : star ((2 * Real.pi : ℂ)⁻¹) = (2 * Real.pi : ℂ)⁻¹ := by
    have : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.star_def, Complex.conj_ofReal]
  rw [hstar]
  congr 1
  change conjTransposeCLM (X → S) _ = _
  rw [← (conjTransposeCLM (X → S)).intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    ((continuous_chargeProjIntegrand N X 0 W).intervalIntegrable 0 (2 * Real.pi))]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    simp [conjTransposeCLM, (isHermitian_chargeConj N X θ hW).eq]

theorem chargeConj_chargeProjMat_zero (N : OnsiteCharge L S) (X : Finset L) (φ : ℝ)
    (W : Matrix (X → S) (X → S) ℂ) :
    chargeConj N X φ (chargeProjMat N X 0 W) = chargeProjMat N X 0 W := by
  let conjCLM : Matrix (X → S) (X → S) ℂ →L[ℝ] Matrix (X → S) (X → S) ℂ :=
    LinearMap.toContinuousLinearMap
      ⟨⟨chargeConj N X φ, chargeConj_add_mat N X φ⟩,
        fun r M ↦ chargeConj_smul_mat N X φ (r : ℂ) M⟩
  rw [chargeProjMat_def, chargeConj_smul_mat]
  congr 1
  change conjCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), _) = _
  rw [← conjCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    ((continuous_chargeProjIntegrand N X 0 W).intervalIntegrable 0 (2 * Real.pi))]
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      conjCLM (Complex.exp (-(Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ))) • chargeConj N X θ W)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), chargeConj N X (φ + θ) W :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp [conjCLM, chargeConj_add]
  have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ))) • chargeConj N X θ W) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), chargeConj N X θ W :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp
  rw [h1, h2, intervalIntegral.integral_comp_add_left (fun u ↦ chargeConj N X u W) φ, add_zero]
  exact (show Function.Periodic (fun u : ℝ ↦ chargeConj N X u W) (2 * Real.pi) from
    fun u ↦ chargeConj_periodic N X u W).intervalIntegral_add_eq φ 0 |> fun h ↦ by simpa using h

/-- The charge average `chargeProjMat N X 0 W` commutes with `N.regionOp X`. -/
theorem commute_chargeProjMat_zero_regionOp (N : OnsiteCharge L S) (X : Finset L)
    (W : Matrix (X → S) (X → S) ℂ) :
    chargeProjMat N X 0 W * N.regionOp X = N.regionOp X * chargeProjMat N X 0 W := by
  have hd1 : HasDerivAt (fun φ : ℝ ↦ chargeConj N X φ (chargeProjMat N X 0 W)) 0 0 := by
    rw [show (fun φ : ℝ ↦ chargeConj N X φ (chargeProjMat N X 0 W)) =
        fun _ ↦ chargeProjMat N X 0 W from funext fun φ ↦ chargeConj_chargeProjMat_zero N X φ W]
    exact hasDerivAt_const 0 _
  have hd2 := hasDerivAt_chargeConj N X (chargeProjMat N X 0 W) 0
  rw [chargeConj_zero] at hd2
  exact (sub_eq_zero.mp ((smul_eq_zero.mp (hd2.unique hd1)).resolve_left Complex.I_ne_zero)).symm

/-- The charge average leaves invariant any operator commuting with `N.regionOp X`. -/
theorem chargeProjMat_zero_eq_self_of_commute (N : OnsiteCharge L S) (X : Finset L)
    {W : Matrix (X → S) (X → S) ℂ} (hcomm : N.regionOp X * W = W * N.regionOp X) :
    chargeProjMat N X 0 W = W := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  rw [chargeProjMat_def, intervalIntegral.integral_congr (g := fun _ ↦ W) fun θ _ ↦ by
      simp [chargeConj_eq_self_of_commute N X θ hcomm],
    intervalIntegral.integral_const, sub_zero, ← algebraMap_smul ℂ (2 * Real.pi) W,
    show algebraMap ℝ ℂ (2 * Real.pi) = (2 * Real.pi : ℂ) by push_cast; rfl,
    smul_smul, inv_mul_cancel₀ hpi, one_smul]

/-- The matrix-level charge average `chargeProjMat N X 0` is idempotent. -/
theorem chargeProjMat_zero_idem (N : OnsiteCharge L S) (X : Finset L)
    (W : Matrix (X → S) (X → S) ℂ) :
    chargeProjMat N X 0 (chargeProjMat N X 0 W) = chargeProjMat N X 0 W :=
  chargeProjMat_zero_eq_self_of_commute N X (commute_chargeProjMat_zero_regionOp N X W).symm

/-- If the onsite charge vanishes on `X`, then the charge average acts as the identity on `X`. -/
theorem chargeAvg_eq_self_of_disjoint (N : OnsiteCharge L S) {X : Finset L}
    (h0 : ∀ x ∈ X, N.siteOp x = 0) (W : Matrix (X → S) (X → S) ℂ) :
    chargeProjMat N X 0 W = W :=
  chargeProjMat_zero_eq_self_of_commute N X <| by
    rw [N.regionOp_eq_zero_of_siteOp_eq_zero h0, zero_mul, mul_zero]

/-- Matrix-level charge-sector projection is contractive in the `L²` operator norm. -/
theorem norm_chargeProjMat_le (N : OnsiteCharge L S) (X : Finset L) (ω : ℤ)
    (W : Matrix (X → S) (X → S) ℂ) : ‖chargeProjMat N X ω W‖ ≤ ‖W‖ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [chargeProjMat_def, norm_smul, norm_inv,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by exact_mod_cast Complex.norm_of_nonneg h2pi.le]
  have hint : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(Complex.I * (ω : ℂ) * (θ : ℂ))) • chargeConj N X θ W‖ ≤ 2 * Real.pi * ‖W‖ :=
    (intervalIntegral.norm_integral_le_integral_norm h2pi.le).trans_eq <| by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ ‖W‖) fun θ _ ↦ by
            rw [norm_smul, norm_chargeConj, Complex.norm_exp]; simp,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2pi.le)).trans_eq
    (by field_simp [h2pi.ne'])

variable {Λ : Finset L} {P : Finset L → Prop}

/-- Interaction-level charge-`ω` projection `P_{N,ω}(Z)`, acting componentwise. -/
noncomputable def chargeProj (N : OnsiteCharge L S) (ω : ℤ)
    (Z : LabeledInteraction L S Λ P) : LabeledInteraction L S Λ P where
  toFun X := chargeProjMat N X ω (Z X)
  support_subset' X hX := by rw [Z.apply_eq_zero_of_not_mem hX, chargeProjMat_zero]

theorem chargeProj_def (N : OnsiteCharge L S) (ω : ℤ) (Z : LabeledInteraction L S Λ P) :
    (chargeProj N ω Z : (X : Finset L) → Matrix (X → S) (X → S) ℂ) =
      fun X ↦ chargeProjMat N X ω (Z X) := by rfl
@[simp] theorem chargeProj_apply (N : OnsiteCharge L S) (ω : ℤ) (Z : LabeledInteraction L S Λ P)
    (X : Finset L) : chargeProj N ω Z X = chargeProjMat N X ω (Z X) := by rfl
@[simp] theorem chargeProj_zero (N : OnsiteCharge L S) (ω : ℤ) :
    chargeProj N ω (0 : LabeledInteraction L S Λ P) = 0 := LabeledInteraction.ext fun _ ↦ by simp
@[simp] theorem chargeProj_add (N : OnsiteCharge L S) (ω : ℤ)
    (Z W : LabeledInteraction L S Λ P) :
    chargeProj N ω (Z + W) = chargeProj N ω Z + chargeProj N ω W :=
  LabeledInteraction.ext fun X ↦ chargeProjMat_add N X ω (Z X) (W X)
@[simp] theorem chargeProj_smul (N : OnsiteCharge L S) (ω : ℤ) (c : ℂ)
    (Z : LabeledInteraction L S Λ P) : chargeProj N ω (c • Z) = c • chargeProj N ω Z :=
  LabeledInteraction.ext fun X ↦ chargeProjMat_smul N X ω c (Z X)
@[simp] theorem chargeProj_neg (N : OnsiteCharge L S) (ω : ℤ)
    (Z : LabeledInteraction L S Λ P) : chargeProj N ω (-Z) = -chargeProj N ω Z := by
  simpa using chargeProj_smul N ω (-1) Z
@[simp] theorem chargeProj_sub (N : OnsiteCharge L S) (ω : ℤ)
    (Z W : LabeledInteraction L S Λ P) :
    chargeProj N ω (Z - W) = chargeProj N ω Z - chargeProj N ω W := by
  rw [sub_eq_add_neg, chargeProj_add, chargeProj_neg, ← sub_eq_add_neg]

/-- Interaction-level charge-`ω` projection as a `ℂ`-linear endomorphism. -/
noncomputable def chargeProjLinearMap (N : OnsiteCharge L S) (ω : ℤ) :
    LabeledInteraction L S Λ P →ₗ[ℂ] LabeledInteraction L S Λ P :=
  ⟨⟨chargeProj N ω, chargeProj_add N ω⟩, chargeProj_smul N ω⟩
theorem chargeProjLinearMap_def (N : OnsiteCharge L S) (ω : ℤ) :
    (chargeProjLinearMap (Λ := Λ) (P := P) N ω :
      LabeledInteraction L S Λ P → LabeledInteraction L S Λ P) = chargeProj N ω := by rfl
@[simp] theorem chargeProjLinearMap_apply (N : OnsiteCharge L S) (ω : ℤ)
    (Z : LabeledInteraction L S Λ P) : chargeProjLinearMap N ω Z = chargeProj N ω Z := by rfl

/-- Charge average `⟨Z⟩_N := P_{N,0}(Z)` of a complex labeled interaction. -/
noncomputable def chargeAvg (N : OnsiteCharge L S) (Z : LabeledInteraction L S Λ P) :
    LabeledInteraction L S Λ P := chargeProj N 0 Z
theorem chargeAvg_def (N : OnsiteCharge L S) (Z : LabeledInteraction L S Λ P) :
    chargeAvg N Z = chargeProj N 0 Z := by rfl
@[simp] theorem chargeAvg_apply (N : OnsiteCharge L S) (Z : LabeledInteraction L S Λ P)
    (X : Finset L) : chargeAvg N Z X = chargeProjMat N X 0 (Z X) := by rfl
@[simp] theorem chargeAvg_idem (N : OnsiteCharge L S) (Z : LabeledInteraction L S Λ P) :
    chargeAvg N (chargeAvg N Z) = chargeAvg N Z :=
  LabeledInteraction.ext fun X ↦ chargeProjMat_zero_idem N X (Z X)
@[simp] theorem chargeAvg_sub_chargeAvg (N : OnsiteCharge L S) (Z : LabeledInteraction L S Λ P) :
    chargeAvg N (Z - chargeAvg N Z) = 0 := by
  rw [chargeAvg_def, chargeProj_sub]
  change chargeAvg N Z - chargeAvg N (chargeAvg N Z) = 0
  rw [chargeAvg_idem, sub_self]

/-- Charge projection intertwines `toOp` with the matrix-level projection on `Λ`. -/
theorem toOp_chargeProj (N : OnsiteCharge L S) (ω : ℤ) (Z : LabeledInteraction L S Λ P) :
    (chargeProj N ω Z).toOp = chargeProjMat N Λ ω Z.toOp := by
  let f : Matrix (Λ → S) (Λ → S) ℂ →ₗ[ℂ] Matrix (Λ → S) (Λ → S) ℂ :=
    ⟨⟨chargeProjMat N Λ ω, chargeProjMat_add N Λ ω⟩, chargeProjMat_smul N Λ ω⟩
  rw [LabeledInteraction.toOp_def, LabeledInteraction.toOp_def]
  change _ = f (∑ X ∈ Λ.powerset.attach, _)
  rw [map_sum]
  exact Finset.sum_congr rfl fun X _ ↦ by simp [f, chargeProj_apply, chargeProjMat_inclusion]

theorem toOp_chargeAvg (N : OnsiteCharge L S) (Z : LabeledInteraction L S Λ P) :
    (chargeAvg N Z).toOp = chargeProjMat N Λ 0 Z.toOp := toOp_chargeProj N 0 Z

/-- Charge averaging preserves Hermiticity of labeled interactions. -/
theorem isHermitian_chargeAvg (N : OnsiteCharge L S) {Z : LabeledInteraction L S Λ P}
    (hZ : Z.IsHermitian) : (chargeAvg N Z).IsHermitian :=
  (LabeledInteraction.isHermitian_iff _).mpr fun X ↦
    isHermitian_chargeProjMat_zero N X ((LabeledInteraction.isHermitian_iff Z).mp hZ X)

/-- The total operator of `chargeAvg N Z` commutes with the total charge `N.regionOp Λ`. -/
theorem commute_chargeAvg_regionOp (N : OnsiteCharge L S) (Z : LabeledInteraction L S Λ P) :
    (chargeAvg N Z).toOp * N.regionOp Λ = N.regionOp Λ * (chargeAvg N Z).toOp := by
  rw [toOp_chargeAvg]; exact commute_chargeProjMat_zero_regionOp N Λ Z.toOp

/-- Charge-`ω` projection is contractive in every local interaction norm. -/
theorem localNorm_chargeProj_le (κ : ℝ) (N : OnsiteCharge L S) (ω : ℤ)
    (Z : LabeledInteraction L S Λ P) : localNorm κ (chargeProj N ω Z) ≤ localNorm κ Z := by
  rw [localNorm_le_iff (localNorm_nonneg κ Z)]
  intro x hx
  exact (Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left
    (norm_chargeProjMat_le N X ω (Z X)) (Real.exp_pos _).le).trans
    (sum_exp_mul_norm_le_localNorm κ Z hx)

/-- Charge averaging is contractive in every local interaction norm. -/
theorem localNorm_chargeAvg_le (κ : ℝ) (N : OnsiteCharge L S) (Z : LabeledInteraction L S Λ P) :
    localNorm κ (chargeAvg N Z) ≤ localNorm κ Z := localNorm_chargeProj_le κ N 0 Z

/-- The off-diagonal part `Z - chargeAvg N Z` has local norm at most `2 * localNorm κ Z`. -/
theorem localNorm_sub_chargeAvg_le (κ : ℝ) (N : OnsiteCharge L S)
    (Z : LabeledInteraction L S Λ P) :
    localNorm κ (Z - chargeAvg N Z) ≤ 2 * localNorm κ Z := by
  linarith [localNorm_sub_le κ Z (chargeAvg N Z), localNorm_chargeAvg_le κ N Z]

end ChargeProjection

/-! ### Homological inverse operator -/

section HomologicalInverse

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- Matrix-level homological inverse
`S_{N,ν}(W) = -(i / (2π ν)) ∫_0^{2π} ∫_0^v chargeConj N X u W du dv`. -/
noncomputable def homologicalInvMat (N : OnsiteCharge L S) (X : Finset L) (ν : ℝ)
    (W : Matrix (X → S) (X → S) ℂ) : Matrix (X → S) (X → S) ℂ :=
  (-(Complex.I / (2 * Real.pi * (ν : ℂ)))) •
    ∫ v in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..v, chargeConj N X u W

theorem homologicalInvMat_def (N : OnsiteCharge L S) (X : Finset L) (ν : ℝ)
    (W : Matrix (X → S) (X → S) ℂ) :
    homologicalInvMat N X ν W =
      (-(Complex.I / (2 * Real.pi * (ν : ℂ)))) •
        ∫ v in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..v, chargeConj N X u W := by rfl

private lemma continuous_inner_chargeConj (N : OnsiteCharge L S) (X : Finset L)
    (W : Matrix (X → S) (X → S) ℂ) :
    Continuous (fun v : ℝ ↦ ∫ u in (0 : ℝ)..v, chargeConj N X u W) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_chargeConj N X W).intervalIntegrable a b) 0

/-- For `0 < ν`, `homologicalInvMat` equals the unrescaled double time integral over
`[0, 2π / ν]`. -/
theorem homologicalInvMat_eq_scaled_integral (N : OnsiteCharge L S) (X : Finset L)
    {ν : ℝ} (hν : 0 < ν) (W : Matrix (X → S) (X → S) ℂ) :
    homologicalInvMat N X ν W =
      (-(Complex.I * ((ν : ℂ) / (2 * Real.pi : ℂ)))) •
        ∫ t in (0 : ℝ)..(2 * Real.pi / ν), ∫ s in (0 : ℝ)..t, chargeConj N X (s * ν) W := by
  have hinner : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, chargeConj N X (s * ν) W) =
      ν⁻¹ • ∫ u in (0 : ℝ)..(t * ν), chargeConj N X u W := fun t ↦ by
    simpa [zero_mul] using intervalIntegral.integral_comp_mul_right
      (fun u ↦ chargeConj N X u W) hν.ne' (a := (0 : ℝ)) (b := t)
  have houter := intervalIntegral.integral_comp_mul_right
    (fun v : ℝ ↦ ∫ u in (0 : ℝ)..v, chargeConj N X u W) hν.ne'
    (a := (0 : ℝ)) (b := 2 * Real.pi / ν)
  simp only [zero_mul, div_mul_cancel₀ _ hν.ne'] at houter
  simp_rw [hinner]
  rw [intervalIntegral.integral_smul, houter, ← algebraMap_smul ℂ ν⁻¹, ← algebraMap_smul ℂ ν⁻¹,
    smul_smul, smul_smul, homologicalInvMat_def]
  congr 1
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hpic : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  rw [show algebraMap ℝ ℂ ν⁻¹ = ((ν⁻¹ : ℝ) : ℂ) from rfl, Complex.ofReal_inv]
  field_simp [hνc, hpic]

@[simp] theorem homologicalInvMat_zero (N : OnsiteCharge L S) (X : Finset L) (ν : ℝ) :
    homologicalInvMat N X ν 0 = 0 := by simp [homologicalInvMat_def]

theorem homologicalInvMat_add (N : OnsiteCharge L S) (X : Finset L) (ν : ℝ)
    (W₁ W₂ : Matrix (X → S) (X → S) ℂ) :
    homologicalInvMat N X ν (W₁ + W₂) =
      homologicalInvMat N X ν W₁ + homologicalInvMat N X ν W₂ := by
  rw [homologicalInvMat_def, homologicalInvMat_def, homologicalInvMat_def]
  simp_rw [chargeConj_add_mat]
  rw [intervalIntegral.integral_congr fun v _ ↦ intervalIntegral.integral_add
        ((continuous_chargeConj N X W₁).intervalIntegrable 0 v)
        ((continuous_chargeConj N X W₂).intervalIntegrable 0 v),
      intervalIntegral.integral_add ((continuous_inner_chargeConj N X W₁).intervalIntegrable _ _)
        ((continuous_inner_chargeConj N X W₂).intervalIntegrable _ _), smul_add]

theorem homologicalInvMat_smul (N : OnsiteCharge L S) (X : Finset L) (ν : ℝ) (c : ℂ)
    (W : Matrix (X → S) (X → S) ℂ) :
    homologicalInvMat N X ν (c • W) = c • homologicalInvMat N X ν W := by
  rw [homologicalInvMat_def, homologicalInvMat_def]
  simp_rw [chargeConj_smul_mat, intervalIntegral.integral_smul]; rw [smul_comm]

theorem homologicalInvMat_inclusion (N : OnsiteCharge L S) {X Λ : Finset L} (h : X ⊆ Λ) (ν : ℝ)
    (W : Matrix (X → S) (X → S) ℂ) :
    homologicalInvMat N Λ ν (TauCeti.QuantumSpin.inclusion h W) =
      TauCeti.QuantumSpin.inclusion h (homologicalInvMat N X ν W) := by
  rw [homologicalInvMat_def, homologicalInvMat_def, map_smul]; congr 1
  simp_rw [fun v : ℝ ↦ show
      (∫ u in (0 : ℝ)..v, chargeConj N Λ u (TauCeti.QuantumSpin.inclusion h W)) =
        inclusionRealCLM h (∫ u in (0 : ℝ)..v, chargeConj N X u W) by
      simpa [inclusionRealCLM, chargeConj_inclusion] using
        (inclusionRealCLM h).intervalIntegral_comp_comm (μ := MeasureTheory.volume)
          ((continuous_chargeConj N X W).intervalIntegrable 0 v)]
  exact (inclusionRealCLM h).intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    ((continuous_inner_chargeConj N X W).intervalIntegrable 0 (2 * Real.pi))

/-- General homological commutator identity: for every `ν ≠ 0` and every matrix `V`,
`[S_{N,ν}(V), ν N_X] = P_{N,0}(V) - V`. -/
theorem homologicalInvMat_comm_charge_general (N : OnsiteCharge L S) (X : Finset L)
    {ν : ℝ} (hν : ν ≠ 0) (V : Matrix (X → S) (X → S) ℂ) :
    homologicalInvMat N X ν V * ((ν : ℂ) • N.regionOp X) -
      ((ν : ℂ) • N.regionOp X) * homologicalInvMat N X ν V =
      chargeProjMat N X 0 V - V := by
  let I₂ := ∫ v in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..v, chargeConj N X u V
  have hI₂ : I₂ * N.regionOp X - N.regionOp X * I₂ =
      Complex.I • ((∫ v in (0 : ℝ)..(2 * Real.pi), chargeConj N X v V) -
        (2 * Real.pi : ℂ) • V) := by
    change commRightCLM (N.regionOp X) I₂ = _
    rw [← (commRightCLM (N.regionOp X)).intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      ((continuous_inner_chargeConj N X V).intervalIntegrable 0 (2 * Real.pi))]
    have hinner : ∀ v : ℝ,
        commRightCLM (N.regionOp X) (∫ u in (0 : ℝ)..v, chargeConj N X u V) =
          Complex.I • (chargeConj N X v V - V) := fun v ↦ by
      have hcont_d : Continuous (fun u : ℝ ↦
          Complex.I • (N.regionOp X * chargeConj N X u V - chargeConj N X u V * N.regionOp X)) :=
        (((continuous_const.mul (continuous_chargeConj N X V)).sub
          ((continuous_chargeConj N X V).mul continuous_const)).const_smul Complex.I)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hasDerivAt_chargeConj N X V u) (hcont_d.intervalIntegrable 0 v)
      rw [chargeConj_zero] at hftc
      rw [← (commRightCLM (N.regionOp X)).intervalIntegral_comp_comm (μ := MeasureTheory.volume)
          ((continuous_chargeConj N X V).intervalIntegrable 0 v),
        ← hftc, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun u _ ↦ by simp [commRightCLM, smul_smul]
    simp_rw [hinner]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub
      ((continuous_chargeConj N X V).intervalIntegrable 0 (2 * Real.pi))
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero,
      ← algebraMap_smul ℂ (2 * Real.pi) V]
    congr 2; push_cast; rfl
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hpic : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have havg : (∫ v in (0 : ℝ)..(2 * Real.pi), chargeConj N X v V) =
      (2 * Real.pi : ℂ) • chargeProjMat N X 0 V := by
    rw [chargeProjMat_def, smul_smul, mul_inv_cancel₀ hpic, one_smul]
    exact intervalIntegral.integral_congr fun v _ ↦ by simp
  rw [homologicalInvMat_def]
  change ((-(Complex.I / (2 * Real.pi * (ν : ℂ)))) • I₂) * ((ν : ℂ) • N.regionOp X) -
      ((ν : ℂ) • N.regionOp X) * ((-(Complex.I / (2 * Real.pi * (ν : ℂ)))) • I₂) = _
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (ν : ℂ) (-(Complex.I / _)), ← smul_sub,
    hI₂, havg, ← smul_sub, smul_smul, smul_smul,
    show -(Complex.I / (2 * Real.pi * (ν : ℂ))) * (ν : ℂ) * Complex.I * (2 * Real.pi : ℂ) = 1 by
      field_simp [hνc, hpic]; simp [Complex.I_sq], one_smul]

/-- Matrix-level homological equation: for `0 < ν` and a zero-charge-average matrix `V`,
`[S_{N,ν}(V), ν N_X] = -V`. -/
theorem homologicalInvMat_comm_charge (N : OnsiteCharge L S) (X : Finset L)
    {ν : ℝ} (hν : 0 < ν) {V : Matrix (X → S) (X → S) ℂ}
    (hV : chargeProjMat N X 0 V = 0) :
    homologicalInvMat N X ν V * ((ν : ℂ) • N.regionOp X) -
      ((ν : ℂ) • N.regionOp X) * homologicalInvMat N X ν V = -V := by
  rw [homologicalInvMat_comm_charge_general N X hν.ne' V, hV, zero_sub]

/-- On any Hermitian matrix `W`, `homologicalInvMat N X ν W` is skew-Hermitian. -/
theorem conjTranspose_homologicalInvMat (N : OnsiteCharge L S) (X : Finset L) (ν : ℝ)
    {W : Matrix (X → S) (X → S) ℂ} (hW : W.IsHermitian) :
    (homologicalInvMat N X ν W)ᴴ = -homologicalInvMat N X ν W := by
  rw [homologicalInvMat_def, Matrix.conjTranspose_smul]
  have hstar : star (-(Complex.I / (2 * Real.pi * (ν : ℂ)))) =
      Complex.I / (2 * Real.pi * (ν : ℂ)) := by
    rw [show (2 * Real.pi * (ν : ℂ)) = ((2 * Real.pi * ν : ℝ) : ℂ) by push_cast; rfl,
      star_neg, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_div, neg_neg]
  have hI₂_herm : (∫ v in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..v, chargeConj N X u W)ᴴ =
      ∫ v in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..v, chargeConj N X u W := by
    change conjTransposeCLM (X → S) _ = _
    rw [← (conjTransposeCLM (X → S)).intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      ((continuous_inner_chargeConj N X W).intervalIntegrable 0 (2 * Real.pi))]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [← (conjTransposeCLM (X → S)).intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      ((continuous_chargeConj N X W).intervalIntegrable 0 v)]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      simp [conjTransposeCLM, (isHermitian_chargeConj N X u hW).eq]
  rw [hstar, hI₂_herm, neg_smul, neg_neg]

/-- Operator-norm bound for the matrix-level homological inverse:
`‖S_{N,ν}(W)‖ ≤ (π / ν) ‖W‖` for `0 < ν`. -/
theorem norm_homologicalInvMat_le (N : OnsiteCharge L S) (X : Finset L)
    {ν : ℝ} (hν : 0 < ν) (W : Matrix (X → S) (X → S) ℂ) :
    ‖homologicalInvMat N X ν W‖ ≤ (Real.pi / ν) * ‖W‖ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hden : (0 : ℝ) < 2 * Real.pi * ν := by positivity
  rw [homologicalInvMat_def, norm_smul, norm_neg, norm_div, Complex.norm_I,
    show ‖(2 * Real.pi * (ν : ℂ))‖ = 2 * Real.pi * ν by
      exact_mod_cast Complex.norm_of_nonneg hden.le]
  have houter : ‖∫ v in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..v, chargeConj N X u W‖ ≤
      2 * Real.pi ^ 2 * ‖W‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi.le).trans ?_
    refine (intervalIntegral.integral_mono_on (g := fun v : ℝ ↦ v * ‖W‖) h2pi.le
      (((continuous_inner_chargeConj N X W).norm).intervalIntegrable 0 (2 * Real.pi))
      ((continuous_id.mul continuous_const).intervalIntegrable 0 (2 * Real.pi))
      fun v hv ↦ (intervalIntegral.norm_integral_le_integral_norm hv.1).trans_eq <| by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ ‖W‖) fun u _ ↦
              norm_chargeConj N X u W, intervalIntegral.integral_const, sub_zero, smul_eq_mul])
      |>.trans_eq <| by rw [intervalIntegral.integral_mul_const, integral_id]; ring
  exact (mul_le_mul_of_nonneg_left houter (by positivity)).trans_eq
    (by field_simp [hν.ne', Real.pi_pos.ne'])

variable {Λ : Finset L} {P : Finset L → Prop}

/-- Interaction-level homological inverse `S_{N,ν}(Z)`, acting componentwise. -/
noncomputable def homologicalInv (N : OnsiteCharge L S) (ν : ℝ)
    (Z : LabeledInteraction L S Λ P) : LabeledInteraction L S Λ P where
  toFun X := homologicalInvMat N X ν (Z X)
  support_subset' X hX := by rw [Z.apply_eq_zero_of_not_mem hX, homologicalInvMat_zero]

theorem homologicalInv_def (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) :
    (homologicalInv N ν Z : (X : Finset L) → Matrix (X → S) (X → S) ℂ) =
      fun X ↦ homologicalInvMat N X ν (Z X) := by rfl
@[simp] theorem homologicalInv_apply (N : OnsiteCharge L S) (ν : ℝ)
    (Z : LabeledInteraction L S Λ P) (X : Finset L) :
    homologicalInv N ν Z X = homologicalInvMat N X ν (Z X) := by rfl
@[simp] theorem homologicalInv_zero (N : OnsiteCharge L S) (ν : ℝ) :
    homologicalInv N ν (0 : LabeledInteraction L S Λ P) = 0 :=
  LabeledInteraction.ext fun _ ↦ by simp
@[simp] theorem homologicalInv_add (N : OnsiteCharge L S) (ν : ℝ)
    (Z W : LabeledInteraction L S Λ P) :
    homologicalInv N ν (Z + W) = homologicalInv N ν Z + homologicalInv N ν W :=
  LabeledInteraction.ext fun X ↦ homologicalInvMat_add N X ν (Z X) (W X)
@[simp] theorem homologicalInv_smul (N : OnsiteCharge L S) (ν : ℝ) (c : ℂ)
    (Z : LabeledInteraction L S Λ P) : homologicalInv N ν (c • Z) = c • homologicalInv N ν Z :=
  LabeledInteraction.ext fun X ↦ homologicalInvMat_smul N X ν c (Z X)
@[simp] theorem homologicalInv_neg (N : OnsiteCharge L S) (ν : ℝ)
    (Z : LabeledInteraction L S Λ P) : homologicalInv N ν (-Z) = -homologicalInv N ν Z := by
  simpa using homologicalInv_smul N ν (-1) Z
@[simp] theorem homologicalInv_sub (N : OnsiteCharge L S) (ν : ℝ)
    (Z W : LabeledInteraction L S Λ P) :
    homologicalInv N ν (Z - W) = homologicalInv N ν Z - homologicalInv N ν W := by
  rw [sub_eq_add_neg, homologicalInv_add, homologicalInv_neg, ← sub_eq_add_neg]

/-- Interaction-level homological inverse as a `ℂ`-linear endomorphism. -/
noncomputable def homologicalInvLinearMap (N : OnsiteCharge L S) (ν : ℝ) :
    LabeledInteraction L S Λ P →ₗ[ℂ] LabeledInteraction L S Λ P :=
  ⟨⟨homologicalInv N ν, homologicalInv_add N ν⟩, homologicalInv_smul N ν⟩
theorem homologicalInvLinearMap_def (N : OnsiteCharge L S) (ν : ℝ) :
    (homologicalInvLinearMap (Λ := Λ) (P := P) N ν :
      LabeledInteraction L S Λ P → LabeledInteraction L S Λ P) = homologicalInv N ν := by rfl
@[simp] theorem homologicalInvLinearMap_apply (N : OnsiteCharge L S) (ν : ℝ)
    (Z : LabeledInteraction L S Λ P) : homologicalInvLinearMap N ν Z = homologicalInv N ν Z := by
  rfl

/-- Any zero component of `Z` remains zero under `homologicalInv`. -/
theorem homologicalInv_eq_zero_of_apply_eq_zero (N : OnsiteCharge L S) (ν : ℝ)
    {Z : LabeledInteraction L S Λ P} {X : Finset L} (hZ : Z X = 0) :
    homologicalInv N ν Z X = 0 := by rw [homologicalInv_apply, hZ, homologicalInvMat_zero]

/-- Homological inverse intertwines `toOp` with `homologicalInvMat` on `Λ`. -/
theorem toOp_homologicalInv (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) :
    (homologicalInv N ν Z).toOp = homologicalInvMat N Λ ν Z.toOp := by
  let f : Matrix (Λ → S) (Λ → S) ℂ →ₗ[ℂ] Matrix (Λ → S) (Λ → S) ℂ :=
    ⟨⟨homologicalInvMat N Λ ν, homologicalInvMat_add N Λ ν⟩, homologicalInvMat_smul N Λ ν⟩
  rw [LabeledInteraction.toOp_def, LabeledInteraction.toOp_def]
  change _ = f (∑ X ∈ Λ.powerset.attach, _)
  rw [map_sum]
  exact Finset.sum_congr rfl fun X _ ↦ by
    simp [f, homologicalInv_apply, homologicalInvMat_inclusion]

/-- Interaction-level homological equation: for `0 < ν` and `chargeAvg N V = 0`,
`[(S_{N,ν}(V)).toOp, ν N_Λ] = -V.toOp`. -/
theorem toOp_homologicalInv_comm_charge (N : OnsiteCharge L S) {ν : ℝ} (hν : 0 < ν)
    {V : LabeledInteraction L S Λ P} (hV : chargeAvg N V = 0) :
    (homologicalInv N ν V).toOp * ((ν : ℂ) • N.regionOp Λ) -
      ((ν : ℂ) • N.regionOp Λ) * (homologicalInv N ν V).toOp = -V.toOp := by
  rw [toOp_homologicalInv]
  exact homologicalInvMat_comm_charge N Λ hν (by
    rw [← toOp_chargeAvg, hV, LabeledInteraction.toOp_zero])

/-- Every local component of `homologicalInv N ν V` is skew-Hermitian when `V` is Hermitian. -/
theorem conjTranspose_homologicalInv_apply (N : OnsiteCharge L S) (ν : ℝ)
    {V : LabeledInteraction L S Λ P} (hV : V.IsHermitian) (X : Finset L) :
    (homologicalInv N ν V X)ᴴ = -homologicalInv N ν V X :=
  conjTranspose_homologicalInvMat N X ν ((LabeledInteraction.isHermitian_iff V).mp hV X)

/-- The total operator of `homologicalInv N ν V` is skew-Hermitian when `V` is Hermitian. -/
theorem conjTranspose_toOp_homologicalInv (N : OnsiteCharge L S) (ν : ℝ)
    {V : LabeledInteraction L S Λ P} (hV : V.IsHermitian) :
    (homologicalInv N ν V).toOpᴴ = -(homologicalInv N ν V).toOp := by
  rw [toOp_homologicalInv]
  exact conjTranspose_homologicalInvMat N Λ ν (LabeledInteraction.isHermitian_toOp hV)

/-- Local-norm bound for the homological inverse:
`‖S_{N,ν}(Z)‖_κ ≤ (π / ν) ‖Z‖_κ` for `0 < ν`. -/
theorem localNorm_homologicalInv_le (κ : ℝ) (N : OnsiteCharge L S) {ν : ℝ} (hν : 0 < ν)
    (Z : LabeledInteraction L S Λ P) :
    localNorm κ (homologicalInv N ν Z) ≤ (Real.pi / ν) * localNorm κ Z := by
  rw [localNorm_le_iff (mul_nonneg (div_nonneg Real.pi_pos.le hν.le) (localNorm_nonneg κ Z))]
  intro x hx
  refine (Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left
    (norm_homologicalInvMat_le N X hν (Z X)) (Real.exp_pos _).le).trans ?_
  rw [show (∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
      Real.exp (κ * (X.card : ℝ)) * ((Real.pi / ν) * ‖Z X‖)) =
      (Real.pi / ν) * ∑ X ∈ Λ.powerset.filter (fun X ↦ x ∈ X),
      Real.exp (κ * (X.card : ℝ)) * ‖Z X‖ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun X _ ↦ by ring]
  exact mul_le_mul_of_nonneg_left (sum_exp_mul_norm_le_localNorm κ Z hx)
    (div_nonneg Real.pi_pos.le hν.le)

end HomologicalInverse

/-! ### ADHH recursion schedule, Duhamel average, and unitary conjugation -/

section ADHHRecursion

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
variable {Λ : Finset L} {P : Finset L → Prop}

/-- The ADHH decay-rate schedule `κ_j = κ₀ / (1 + log(j + 1))`. -/
noncomputable def adhhKappa (κ₀ : ℝ) (j : ℕ) : ℝ := κ₀ / (1 + Real.log ((j : ℝ) + 1))

theorem adhhKappa_def (κ₀ : ℝ) (j : ℕ) :
    adhhKappa κ₀ j = κ₀ / (1 + Real.log ((j : ℝ) + 1)) := by rfl

@[simp] theorem adhhKappa_zero (κ₀ : ℝ) : adhhKappa κ₀ 0 = κ₀ := by simp [adhhKappa_def]

theorem adhhKappa_pos {κ₀ : ℝ} (hκ : 0 < κ₀) (j : ℕ) : 0 < adhhKappa κ₀ j := by
  rw [adhhKappa_def]
  have hlog : 0 ≤ Real.log ((j : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
  exact div_pos hκ (by linarith)

theorem adhhKappa_antitone {κ₀ : ℝ} (hκ : 0 ≤ κ₀) : Antitone (adhhKappa κ₀) := by
  intro i j hij
  rw [adhhKappa_def, adhhKappa_def]
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hle : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by linarith [Nat.cast_le (α := ℝ).mpr hij]
  have hlog_le := Real.log_le_log hi_pos hle
  have hden_pos : 0 < 1 + Real.log ((i : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (i : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) i])]
  exact div_le_div_of_nonneg_left hκ hden_pos (by linarith)

section WithClosure

variable (hP : ∀ {X Y : Finset L}, P X → P Y → ¬ Disjoint X Y → P (X ∪ Y))

private lemma adLinearMap_smul_pow (c : ℂ) (A W : LabeledInteraction L S Λ P) (m : ℕ) :
    (adLinearMap hP (c • A) ^ m) W = c ^ m • (adLinearMap hP A ^ m) W := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, adLinearMap_apply, ih, comm_smul_left, comm_smul_right,
      smul_smul, pow_succ' c, pow_succ' (adLinearMap hP A), mul_apply_eq_comp, adLinearMap_apply]

private lemma summable_norm_conjExp_component (A W : LabeledInteraction L S Λ P) (X : Finset L) :
    Summable fun m : ℕ ↦ ‖(m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X‖ := by
  have hlim := (summable_conjExp_term hP ((2 : ℂ) • A) W X).tendsto_atTop_zero.norm
  rw [norm_zero] at hlim
  refine Summable.of_norm_bounded_eventually (g := fun m : ℕ ↦ (1 / 2 : ℝ) ^ m)
    summable_geometric_two ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), adLinearMap_smul_pow,
    LabeledInteraction.smul_apply, smul_comm, norm_smul, norm_pow, Complex.norm_ofNat] at hm
  rw [Real.norm_of_nonneg (norm_nonneg _), one_div_pow,
    le_div_iff₀' (by positivity : (0 : ℝ) < 2 ^ m)]
  exact hm.le

private lemma continuousOn_conjExp_smul (A W : LabeledInteraction L S Λ P) (X : Finset L) :
    ContinuousOn (fun t : ℝ ↦ conjExp hP ((t : ℂ) • A) W X) (Set.Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict,
    show (Set.Icc (0 : ℝ) 1).domRestrict (fun t : ℝ ↦ conjExp hP ((t : ℂ) • A) W X) =
      fun t : Set.Icc (0 : ℝ) 1 ↦
        ∑' m : ℕ, (t.1 : ℂ) ^ m • ((m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X) by
      funext t; rw [Set.domRestrict_apply, conjExp_apply]
      exact tsum_congr fun m ↦ by
        rw [adLinearMap_smul_pow, LabeledInteraction.smul_apply, smul_comm]]
  refine continuous_tsum
    (u := fun m : ℕ ↦ ‖(m.factorial : ℂ)⁻¹ • ((adLinearMap hP A ^ m) W) X‖)
    (fun m ↦ ((Complex.continuous_ofReal.comp continuous_subtype_val).pow m).smul continuous_const)
    (summable_norm_conjExp_component hP A W X) fun m t ↦ ?_
  rw [norm_smul, norm_pow, Complex.norm_of_nonneg t.2.1]
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ t.2.1 t.2.2) (norm_nonneg _)

/-- Duhamel conjugation average `α_A(W) = ∫_0^1 e^{t · ad_A}(W) dt` on labeled interactions. -/
noncomputable def conjExpAvg (A W : LabeledInteraction L S Λ P) :
    LabeledInteraction L S Λ P where
  toFun X := ∫ t in (0 : ℝ)..1, conjExp hP ((t : ℂ) • A) W X
  support_subset' X hX := by
    simp_rw [(conjExp hP _ W).apply_eq_zero_of_not_mem hX]; simp

theorem conjExpAvg_def (A W : LabeledInteraction L S Λ P) :
    (conjExpAvg hP A W : (X : Finset L) → Matrix (X → S) (X → S) ℂ) =
      fun X ↦ ∫ t in (0 : ℝ)..1, conjExp hP ((t : ℂ) • A) W X := by rfl

@[simp] theorem conjExpAvg_apply (A W : LabeledInteraction L S Λ P) (X : Finset L) :
    conjExpAvg hP A W X = ∫ t in (0 : ℝ)..1, conjExp hP ((t : ℂ) • A) W X := by rfl

/-- The total operator of `conjExpAvg hP A W` equals the matrix Duhamel average
`∫_0^1 exp(t A.toOp) * W.toOp * exp(-t A.toOp) dt`. -/
theorem toOp_conjExpAvg (A W : LabeledInteraction L S Λ P) :
    (conjExpAvg hP A W).toOp =
      ∫ t in (0 : ℝ)..1,
        NormedSpace.exp ((t : ℂ) • A.toOp) * W.toOp * NormedSpace.exp (-((t : ℂ) • A.toOp)) := by
  let g : Λ.powerset → ℝ → Matrix (Λ → S) (Λ → S) ℂ := fun X t ↦
    TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (conjExp hP ((t : ℂ) • A) W X.1)
  have hg : ∀ X : Λ.powerset, IntervalIntegrable (g X) MeasureTheory.volume 0 1 := fun X ↦
    ((TauCeti.QuantumSpin.continuous_inclusion _).comp_continuousOn
      (continuousOn_conjExp_smul hP A W X.1)).intervalIntegrable_of_Icc zero_le_one
  have hsum : ∀ s : Finset Λ.powerset,
      IntervalIntegrable (fun t ↦ ∑ X ∈ s, g X t) MeasureTheory.volume 0 1 ∧
        (∑ X ∈ s, ∫ t in (0 : ℝ)..1, g X t) = ∫ t in (0 : ℝ)..1, ∑ X ∈ s, g X t := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert X s hXs ih =>
      simp_rw [Finset.sum_insert hXs]
      exact ⟨(hg X).add ih.1, by rw [ih.2, ← intervalIntegral.integral_add (hg X) ih.1]⟩
  rw [LabeledInteraction.toOp_def]
  have hterm : ∀ X : Λ.powerset,
      TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (conjExpAvg hP A W X.1) =
        ∫ t in (0 : ℝ)..1, g X t := fun X ↦
    ((inclusionRealCLM (Finset.mem_powerset.1 X.2)).intervalIntegral_comp_comm
      (μ := MeasureTheory.volume)
      ((continuousOn_conjExp_smul hP A W X.1).intervalIntegrable_of_Icc zero_le_one)).symm
  simp_rw [hterm]
  rw [(hsum Λ.powerset.attach).2]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [← LabeledInteraction.toOp_def, toOp_conjExp, LabeledInteraction.toOp_smul]

private lemma isHermitian_comm_of_skew_herm {A W : LabeledInteraction L S Λ P}
    (hA : ∀ X, (A X)ᴴ = -A X) (hW : W.IsHermitian) : (comm hP A W).IsHermitian := by
  rw [LabeledInteraction.isHermitian_iff] at hW ⊢
  intro U; rw [comm_apply]
  refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.isHermitian_zero fun X _ ↦ Finset.sum_induction _ Matrix.IsHermitian
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isHermitian_zero fun Y _ ↦ ?_
  split_ifs
  · have hAX : (TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (A X.1))ᴴ =
        -TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 X.2) (A X.1) := by
      change star (TauCeti.QuantumSpin.inclusion _ _) = -_
      rw [← map_star, show star (A X.1) = (A X.1)ᴴ from rfl, hA X.1, map_neg]
    have hWY : (TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Y.2) (W Y.1))ᴴ =
        TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Y.2) (W Y.1) := by
      change star (TauCeti.QuantumSpin.inclusion _ _) = _
      rw [← map_star, show star (W Y.1) = (W Y.1)ᴴ from rfl, (hW Y.1).eq]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hAX, hWY, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub]
  · exact Matrix.isHermitian_zero

/-- Exponential conjugation by a skew-Hermitian interaction preserves Hermiticity. -/
theorem isHermitian_conjExp_of_skew {A W : LabeledInteraction L S Λ P}
    (hA : ∀ X, (A X)ᴴ = -A X) (hW : W.IsHermitian) : (conjExp hP A W).IsHermitian := by
  have hpow : ∀ m : ℕ, ((adLinearMap hP A ^ m) W).IsHermitian := fun m ↦ by
    induction m with
    | zero => simpa using hW
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, adLinearMap_apply]
      exact isHermitian_comm_of_skew_herm hP hA ih
  rw [LabeledInteraction.isHermitian_iff]
  intro X; rw [Matrix.IsHermitian, conjExp_apply]
  change conjTransposeCLM (X → S) _ = _
  rw [((summable_conjExp_term hP A W X).hasSum.map
    (conjTransposeCLM (X → S)) (conjTransposeCLM (X → S)).continuous).tsum_eq.symm]
  exact tsum_congr fun m ↦ by
    simp [conjTransposeCLM, Matrix.conjTranspose_smul,
      ((LabeledInteraction.isHermitian_iff _).mp (hpow m) X).eq]

/-- The Duhamel average `conjExpAvg` by a skew-Hermitian interaction preserves Hermiticity. -/
theorem isHermitian_conjExpAvg_of_skew {A W : LabeledInteraction L S Λ P}
    (hA : ∀ X, (A X)ᴴ = -A X) (hW : W.IsHermitian) : (conjExpAvg hP A W).IsHermitian := by
  rw [LabeledInteraction.isHermitian_iff]
  intro X; rw [Matrix.IsHermitian, conjExpAvg_apply]
  change conjTransposeCLM (X → S) _ = _
  rw [← (conjTransposeCLM (X → S)).intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    ((continuousOn_conjExp_smul hP A W X).intervalIntegrable_of_Icc zero_le_one)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have htA : ∀ Y, (((t : ℂ) • A) Y)ᴴ = -((t : ℂ) • A) Y := fun Y ↦ by
    rw [LabeledInteraction.smul_apply, Matrix.conjTranspose_smul, hA Y]; simp [smul_neg]
  simpa [conjTransposeCLM] using
    ((LabeledInteraction.isHermitian_iff _).mp (isHermitian_conjExp_of_skew hP htA hW) X).eq

/-- One step of the ADHH recursion expressed purely in terms of labeled interactions. -/
noncomputable def adhhStep (N : OnsiteCharge L S) (ν : ℝ) (H : LabeledInteraction L S Λ P) :
    LabeledInteraction L S Λ P :=
  let D := chargeAvg N H
  let V := H - D
  let A := homologicalInv N ν V
  conjExp hP A D + (conjExp hP A V - V) - (conjExpAvg hP A V - V)

theorem adhhStep_def (N : OnsiteCharge L S) (ν : ℝ) (H : LabeledInteraction L S Λ P) :
    adhhStep hP N ν H =
      conjExp hP (homologicalInv N ν (H - chargeAvg N H)) (chargeAvg N H) +
        (conjExp hP (homologicalInv N ν (H - chargeAvg N H)) (H - chargeAvg N H) -
          (H - chargeAvg N H)) -
        (conjExpAvg hP (homologicalInv N ν (H - chargeAvg N H)) (H - chargeAvg N H) -
          (H - chargeAvg N H)) := by rfl

/-- Exact equivalence between the interaction-level ADHH step and unitary conjugation of
`ν N_Λ + H.toOp` by `exp(A.toOp)`. -/
theorem toOp_adhhStep (N : OnsiteCharge L S) {ν : ℝ} (hν : 0 < ν)
    (H : LabeledInteraction L S Λ P) :
    (adhhStep hP N ν H).toOp =
      NormedSpace.exp (homologicalInv N ν (H - chargeAvg N H)).toOp *
          ((ν : ℂ) • N.regionOp Λ + H.toOp) *
          NormedSpace.exp (-(homologicalInv N ν (H - chargeAvg N H)).toOp) -
        (ν : ℂ) • N.regionOp Λ := by
  set D := chargeAvg N H; set V := H - D; set A := homologicalInv N ν V
  have hHDV : H.toOp = D.toOp + V.toOp := by simp [V, D]
  have hduh : NormedSpace.exp A.toOp * ((ν : ℂ) • N.regionOp Λ) * NormedSpace.exp (-A.toOp) -
      (ν : ℂ) • N.regionOp Λ = -(conjExpAvg hP A V).toOp := by
    rw [exp_conj_sub_eq_integral,
      toOp_homologicalInv_comm_charge N hν (chargeAvg_sub_chargeAvg N H),
      toOp_conjExpAvg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by noncomm_ring
  rw [adhhStep_def]
  change (conjExp hP A D + (conjExp hP A V - V) - (conjExpAvg hP A V - V)).toOp = _
  simp only [LabeledInteraction.toOp_sub, LabeledInteraction.toOp_add, toOp_conjExp]
  rw [show NormedSpace.exp A.toOp * D.toOp * NormedSpace.exp (-A.toOp) +
        (NormedSpace.exp A.toOp * V.toOp * NormedSpace.exp (-A.toOp) - V.toOp) -
        ((conjExpAvg hP A V).toOp - V.toOp) =
      NormedSpace.exp A.toOp * (D.toOp + V.toOp) * NormedSpace.exp (-A.toOp) +
        -(conjExpAvg hP A V).toOp by noncomm_ring, ← hHDV, ← hduh]
  noncomm_ring

/-- One step of the ADHH recursion preserves Hermiticity. -/
theorem isHermitian_adhhStep (N : OnsiteCharge L S) (ν : ℝ) {H : LabeledInteraction L S Λ P}
    (hH : H.IsHermitian) : (adhhStep hP N ν H).IsHermitian := by
  set D := chargeAvg N H; set V := H - D; set A := homologicalInv N ν V
  have hD : D.IsHermitian := isHermitian_chargeAvg N hH
  have hV : V.IsHermitian := (LabeledInteraction.isHermitian_iff _).mpr fun X ↦
    ((LabeledInteraction.isHermitian_iff H).mp hH X).sub
      ((LabeledInteraction.isHermitian_iff D).mp hD X)
  have hA : ∀ X, (A X)ᴴ = -A X := conjTranspose_homologicalInv_apply N ν hV
  rw [adhhStep_def, LabeledInteraction.isHermitian_iff]
  intro X
  exact (((LabeledInteraction.isHermitian_iff _).mp (isHermitian_conjExp_of_skew hP hA hD) X).add
      (((LabeledInteraction.isHermitian_iff _).mp (isHermitian_conjExp_of_skew hP hA hV) X).sub
        ((LabeledInteraction.isHermitian_iff _).mp hV X))).sub
    (((LabeledInteraction.isHermitian_iff _).mp (isHermitian_conjExpAvg_of_skew hP hA hV) X).sub
      ((LabeledInteraction.isHermitian_iff _).mp hV X))

/-- The iterated ADHH interaction sequence `H_j`. -/
noncomputable def adhhH (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) :
    ℕ → LabeledInteraction L S Λ P
  | 0 => Z
  | j + 1 => adhhStep hP N ν (adhhH N ν Z j)
@[simp] theorem adhhH_zero (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) :
    adhhH hP N ν Z 0 = Z := by rfl
@[simp] theorem adhhH_succ (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P)
    (j : ℕ) : adhhH hP N ν Z (j + 1) = adhhStep hP N ν (adhhH hP N ν Z j) := by rfl

/-- The charge-conserving (diagonal) part `D_j = ⟨H_j⟩_N` at ADHH step `j`. -/
noncomputable def adhhD (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) (j : ℕ) :
    LabeledInteraction L S Λ P := chargeAvg N (adhhH hP N ν Z j)
theorem adhhD_def (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) (j : ℕ) :
    adhhD hP N ν Z j = chargeAvg N (adhhH hP N ν Z j) := by rfl

/-- The charge-non-conserving (off-diagonal) part `V_j = H_j - D_j` at ADHH step `j`. -/
noncomputable def adhhV (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) (j : ℕ) :
    LabeledInteraction L S Λ P := adhhH hP N ν Z j - adhhD hP N ν Z j
theorem adhhV_def (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) (j : ℕ) :
    adhhV hP N ν Z j = adhhH hP N ν Z j - adhhD hP N ν Z j := by rfl

/-- The ADHH generator `A_j = S_{N,ν}(V_j)` at step `j`. -/
noncomputable def adhhA (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) (j : ℕ) :
    LabeledInteraction L S Λ P := homologicalInv N ν (adhhV hP N ν Z j)
theorem adhhA_def (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) (j : ℕ) :
    adhhA hP N ν Z j = homologicalInv N ν (adhhV hP N ν Z j) := by rfl

/-- Splitting identity `H_j = D_j + V_j`. -/
theorem adhhH_eq_add (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) (j : ℕ) :
    adhhH hP N ν Z j = adhhD hP N ν Z j + adhhV hP N ν Z j := by rw [adhhV_def, add_sub_cancel]

/-- The cumulative ADHH conjugation operator `U_s = exp(A_{s-1}) ⋯ exp(A_0)`. -/
noncomputable def adhhUnitary (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) :
    ℕ → Matrix (Λ → S) (Λ → S) ℂ
  | 0 => 1
  | j + 1 => NormedSpace.exp (adhhA hP N ν Z j).toOp * adhhUnitary N ν Z j
@[simp] theorem adhhUnitary_zero (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P) :
    adhhUnitary hP N ν Z 0 = 1 := by rfl
@[simp] theorem adhhUnitary_succ (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P)
    (j : ℕ) :
    adhhUnitary hP N ν Z (j + 1) =
      NormedSpace.exp (adhhA hP N ν Z j).toOp * adhhUnitary hP N ν Z j := by rfl

private lemma adhhUnitary_mul_inv (N : OnsiteCharge L S) (ν : ℝ) (Z : LabeledInteraction L S Λ P)
    (s : ℕ) : adhhUnitary hP N ν Z s * (adhhUnitary hP N ν Z s)⁻¹ = 1 := by
  have hunit : ∀ k : ℕ, ∃ B : Matrix (Λ → S) (Λ → S) ℂ, adhhUnitary hP N ν Z k * B = 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨B * NormedSpace.exp (-(adhhA hP N ν Z k).toOp), by
        rw [adhhUnitary_succ, Matrix.mul_assoc, ← Matrix.mul_assoc (adhhUnitary hP N ν Z k), hB,
          one_mul, exp_mul_exp_neg]⟩
  obtain ⟨B, hB⟩ := hunit s
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_exists_inv.mpr ⟨B.det, by
    rw [← Matrix.det_mul, hB, Matrix.det_one]⟩)

private lemma adhhUnitary_succ_inv (N : OnsiteCharge L S) (ν : ℝ)
    (Z : LabeledInteraction L S Λ P) (s : ℕ) :
    (adhhUnitary hP N ν Z (s + 1))⁻¹ =
      (adhhUnitary hP N ν Z s)⁻¹ * NormedSpace.exp (-(adhhA hP N ν Z s).toOp) :=
  Matrix.inv_eq_right_inv <| by
    rw [adhhUnitary_succ, Matrix.mul_assoc, ← Matrix.mul_assoc (adhhUnitary hP N ν Z s),
      adhhUnitary_mul_inv, one_mul, exp_mul_exp_neg]

/-- Exact ADHH conjugation identity at every iteration step `s`:
`U_s (ν N_Λ + Z.toOp) U_s⁻¹ = ν N_Λ + D_s.toOp + V_s.toOp`. -/
theorem adhhUnitary_conj_eq (N : OnsiteCharge L S) {ν : ℝ} (hν : 0 < ν)
    (Z : LabeledInteraction L S Λ P) (s : ℕ) :
    adhhUnitary hP N ν Z s * ((ν : ℂ) • N.regionOp Λ + Z.toOp) * (adhhUnitary hP N ν Z s)⁻¹ =
      (ν : ℂ) • N.regionOp Λ + (adhhD hP N ν Z s).toOp + (adhhV hP N ν Z s).toOp := by
  induction s with
  | zero =>
    have h0 := congrArg LabeledInteraction.toOp (adhhH_eq_add hP N ν Z 0)
    rw [adhhH_zero, LabeledInteraction.toOp_add] at h0; simp [h0, add_assoc]
  | succ s ih =>
    rw [adhhUnitary_succ_inv, adhhUnitary_succ,
      show NormedSpace.exp (adhhA hP N ν Z s).toOp * adhhUnitary hP N ν Z s *
          ((ν : ℂ) • N.regionOp Λ + Z.toOp) *
          ((adhhUnitary hP N ν Z s)⁻¹ * NormedSpace.exp (-(adhhA hP N ν Z s).toOp)) =
        NormedSpace.exp (adhhA hP N ν Z s).toOp *
          (adhhUnitary hP N ν Z s * ((ν : ℂ) • N.regionOp Λ + Z.toOp) *
            (adhhUnitary hP N ν Z s)⁻¹) *
          NormedSpace.exp (-(adhhA hP N ν Z s).toOp) by simp only [Matrix.mul_assoc],
      ih, show (ν : ℂ) • N.regionOp Λ + (adhhD hP N ν Z s).toOp + (adhhV hP N ν Z s).toOp =
        (ν : ℂ) • N.regionOp Λ + (adhhH hP N ν Z s).toOp by
          rw [adhhH_eq_add hP N ν Z s, LabeledInteraction.toOp_add, add_assoc],
      show NormedSpace.exp (adhhA hP N ν Z s).toOp *
          ((ν : ℂ) • N.regionOp Λ + (adhhH hP N ν Z s).toOp) *
          NormedSpace.exp (-(adhhA hP N ν Z s).toOp) =
        (ν : ℂ) • N.regionOp Λ + (adhhH hP N ν Z (s + 1)).toOp by
          rw [adhhH_succ, toOp_adhhStep hP N hν (adhhH hP N ν Z s)]
          simp [adhhA_def, adhhV_def, adhhD_def],
      adhhH_eq_add hP N ν Z (s + 1), LabeledInteraction.toOp_add, add_assoc]

/-- Hermiticity of `adhhH` is preserved at every ADHH step. -/
theorem isHermitian_adhhH (N : OnsiteCharge L S) (ν : ℝ) {Z : LabeledInteraction L S Λ P}
    (hZ : Z.IsHermitian) (j : ℕ) : (adhhH hP N ν Z j).IsHermitian := by
  induction j with
  | zero => exact hZ
  | succ j ih => exact isHermitian_adhhStep hP N ν ih
/-- Hermiticity of the diagonal part `adhhD` at every ADHH step. -/
theorem isHermitian_adhhD (N : OnsiteCharge L S) (ν : ℝ) {Z : LabeledInteraction L S Λ P}
    (hZ : Z.IsHermitian) (j : ℕ) : (adhhD hP N ν Z j).IsHermitian :=
  isHermitian_chargeAvg N (isHermitian_adhhH hP N ν hZ j)
/-- Hermiticity of the off-diagonal part `adhhV` at every ADHH step. -/
theorem isHermitian_adhhV (N : OnsiteCharge L S) (ν : ℝ) {Z : LabeledInteraction L S Λ P}
    (hZ : Z.IsHermitian) (j : ℕ) : (adhhV hP N ν Z j).IsHermitian :=
  (LabeledInteraction.isHermitian_iff _).mpr fun X ↦
    ((LabeledInteraction.isHermitian_iff _).mp (isHermitian_adhhH hP N ν hZ j) X).sub
      ((LabeledInteraction.isHermitian_iff _).mp (isHermitian_adhhD hP N ν hZ j) X)
/-- When `Z` is Hermitian, every cumulative ADHH transformation `adhhUnitary hP N ν Z s` belongs
to `Matrix.unitaryGroup (Λ → S) ℂ`. -/
theorem adhhUnitary_mem_unitaryGroup (N : OnsiteCharge L S) (ν : ℝ)
    {Z : LabeledInteraction L S Λ P} (hZ : Z.IsHermitian) (s : ℕ) :
    adhhUnitary hP N ν Z s ∈ Matrix.unitaryGroup (Λ → S) ℂ := by
  induction s with
  | zero => exact one_mem _
  | succ s ih =>
    rw [adhhUnitary_succ]
    exact mul_mem (exp_skewHermitian_mem_unitary
      (conjTranspose_toOp_homologicalInv N ν (isHermitian_adhhV hP N ν hZ s))) ih

end WithClosure

end ADHHRecursion

/-! ### Non-vacuity witness on a two-site spin-1/2 system -/

/-- Non-vacuity witness on a two-site spin-1/2 system (`L = Fin 2`, `S = Fin 2`,
`Λ = Finset.univ`, `P = Finset.Nonempty`): there exist an explicit integer-spectrum onsite
charge `N` and Hermitian interaction `Z` with strictly positive local norm, nonzero off-diagonal
part `adhhV`, nonzero homological generator `adhhA`, and unitary ADHH transformation
`adhhUnitary`. -/
theorem exists_nontrivial_two_site_charge_averaging :
    ∃ (N : OnsiteCharge (Fin 2) (Fin 2))
      (Z : LabeledInteraction (Fin 2) (Fin 2) Finset.univ Finset.Nonempty),
      Z.IsHermitian ∧ Z ≠ 0 ∧ 0 < localNorm 1 Z ∧
        adhhV (fun {_ _} hX _ _ ↦ hX.mono Finset.subset_union_left) N 1 Z 0 ≠ 0 ∧
        adhhA (fun {_ _} hX _ _ ↦ hX.mono Finset.subset_union_left) N 1 Z 0 ≠ 0 ∧
        adhhUnitary (fun {_ _} hX _ _ ↦ hX.mono Finset.subset_union_left) N 1 Z 1 ∈
          Matrix.unitaryGroup (↥(Finset.univ : Finset (Fin 2)) → Fin 2) ℂ := by
  let hP : ∀ {X Y : Finset (Fin 2)},
      X.Nonempty → Y.Nonempty → ¬ Disjoint X Y → (X ∪ Y).Nonempty :=
    fun hX _ _ ↦ hX.mono Finset.subset_union_left
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hQ_herm : Q.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ_idem : Q * Q = Q := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Q]
  let N : OnsiteCharge (Fin 2) (Fin 2) :=
    OnsiteCharge.ofIntSmulProj (fun _ ↦ 1) (fun _ ↦ Q) (fun _ ↦ hQ_herm) (fun _ ↦ hQ_idem)
  let X₀ : Finset (Fin 2) := {0}
  let σx : Matrix (X₀ → Fin 2) (X₀ → Fin 2) ℂ := Matrix.of fun σ τ ↦ if σ ≠ τ then 1 else 0
  let Z : LabeledInteraction (Fin 2) (Fin 2) Finset.univ Finset.Nonempty :=
    ⟨fun X ↦ if h : X = X₀ then h ▸ σx else 0, fun X hX ↦ by
      have hne : X ≠ X₀ := by
        rintro rfl; exact hX ⟨Finset.subset_univ _, Finset.singleton_nonempty 0⟩
      simp [hne]⟩
  have hZX₀ : Z X₀ = σx := by simp [Z]
  have hZ_herm : Z.IsHermitian := (LabeledInteraction.isHermitian_iff Z).mpr fun X ↦ by
    by_cases hX : X = X₀
    · subst hX; rw [hZX₀]; ext σ τ; simp only [Matrix.conjTranspose_apply, σx, Matrix.of_apply]
      by_cases h : σ = τ <;> simp [h, Ne.symm]
    · simp [Z, hX]
  let c0 : ↥(Finset.univ : Finset (Fin 2)) → Fin 2 := fun _ ↦ 0
  let c1 : ↥(Finset.univ : Finset (Fin 2)) → Fin 2 := fun x ↦ if x.1 = 0 then 1 else 0
  have hZ_toOp : Z.toOp = TauCeti.QuantumSpin.inclusion (Finset.subset_univ X₀) σx := by
    rw [LabeledInteraction.toOp_def, Finset.sum_eq_single
      (⟨X₀, Finset.mem_powerset.mpr (Finset.subset_univ X₀)⟩ :
        (Finset.univ : Finset (Fin 2)).powerset)]
    · simp [hZX₀]
    · intro X _ hXne; simp [Z, show X.1 ≠ X₀ from fun h ↦ hXne (Subtype.ext h)]
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  have hZ01 : Z.toOp c0 c1 = 1 := by
    rw [hZ_toOp, TauCeti.QuantumSpin.inclusion_apply]
    have hrest : ∀ i : ↥(Finset.univ : Finset (Fin 2)), (i : Fin 2) ∉ X₀ → c0 i = c1 i :=
      fun i hi ↦ by simp [c0, c1, show i.1 ≠ 0 by simpa [X₀] using hi]
    have hne : Finset.restrict₂ (π := fun _ ↦ Fin 2) (Finset.subset_univ X₀) c0 ≠
        Finset.restrict₂ (π := fun _ ↦ Fin 2) (Finset.subset_univ X₀) c1 := fun heq ↦ by
      have := congrFun heq ⟨0, by simp [X₀]⟩; norm_num [Finset.restrict₂, c0, c1] at this
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hrest h]; simp [σx, hne]
  have hZ_ne : Z ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrFun (congrArg LabeledInteraction.toOp h0) c0) c1
    rw [LabeledInteraction.toOp_zero, Matrix.zero_apply, hZ01] at h1; norm_num at h1
  have hnorm_pos : 0 < localNorm 1 Z := lt_of_le_of_ne (localNorm_nonneg 1 Z) fun h0 ↦
    hZ_ne ((localNorm_eq_zero_iff (fun _ h ↦ h) 1 Z).mp h0.symm)
  have hnot_comm : Z.toOp * N.regionOp Finset.univ ≠ N.regionOp Finset.univ * Z.toOp := by
    intro hcomm
    have hNdiag : ∀ σ τ : ↥(Finset.univ : Finset (Fin 2)) → Fin 2,
        N.regionOp Finset.univ σ τ =
          if σ = τ then (if σ ⟨0, Finset.mem_univ 0⟩ = 0 then (1 : ℂ) else 0) +
            (if σ ⟨1, Finset.mem_univ 1⟩ = 0 then (1 : ℂ) else 0) else 0 := fun σ τ ↦ by
      rw [OnsiteCharge.regionOp_def, Finset.sum_attach (Finset.univ : Finset (Fin 2))
          (fun x ↦ embedSite (Finset.mem_univ x) (N.siteOp x)),
        Matrix.sum_apply, Fin.sum_univ_two]
      by_cases hστ : σ = τ
      · subst hστ
        simp [embedSite_def, TauCeti.QuantumSpin.inclusion_apply, N, Q, Matrix.reindex_apply,
          Finset.restrict₂]
      · simp only [hστ, ↓reduceIte]
        have hterm : ∀ k : Fin 2, embedSite (Finset.mem_univ k) (N.siteOp k) σ τ = 0 := fun k ↦ by
          rw [embedSite_def, TauCeti.QuantumSpin.inclusion_apply]
          split_ifs with hrest
          · have hk : σ ⟨k, Finset.mem_univ k⟩ ≠ τ ⟨k, Finset.mem_univ k⟩ := fun hEq ↦ hστ <| by
              funext j; by_cases hjk : j.1 = k
              · simpa [show j = ⟨k, Finset.mem_univ k⟩ from Subtype.ext hjk] using hEq
              · exact hrest j (by simpa using hjk)
            simp only [N, OnsiteCharge.ofIntSmulProj_siteOp, Int.cast_one, one_smul, Q,
              Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
            exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2.symm) hk
          · rfl
        rw [hterm 0, hterm 1, add_zero]
    have hentry := congrFun (congrFun hcomm c0) c1
    have hmul1 : (Z.toOp * N.regionOp Finset.univ) c0 c1 = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single c1]
      · rw [hNdiag c1 c1, hZ01]; simp [c1]
      · intro ρ _ hρ; rw [hNdiag ρ c1, ite_eq_right_iff.mpr fun h ↦ absurd h hρ, mul_zero]
      · simp
    have hmul2 : (N.regionOp Finset.univ * Z.toOp) c0 c1 = 2 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single c0]
      · rw [hNdiag c0 c0, hZ01]; norm_num [c0]
      · intro ρ _ hρ; rw [hNdiag c0 ρ, ite_eq_right_iff.mpr fun h ↦ absurd h hρ.symm, zero_mul]
      · simp
    rw [hmul1, hmul2] at hentry; norm_num at hentry
  have hV_ne : adhhV hP N 1 Z 0 ≠ 0 := fun h0 ↦
    hnot_comm <| by
      simpa [← sub_eq_zero.mp (by simpa [adhhV_def, adhhD_def] using h0)] using
        commute_chargeAvg_regionOp N Z
  have hA_ne : adhhA hP N 1 Z 0 ≠ 0 := fun h0 ↦ by
    have hcomm := toOp_homologicalInv_comm_charge N (ν := 1) zero_lt_one
      (chargeAvg_sub_chargeAvg N Z)
    have hA0 : (homologicalInv N 1 (Z - chargeAvg N Z)).toOp = 0 := by
      change (adhhA hP N 1 Z 0).toOp = 0; rw [h0, LabeledInteraction.toOp_zero]
    rw [hA0, zero_mul, mul_zero, sub_zero] at hcomm
    have hZeq : Z.toOp = (chargeAvg N Z).toOp :=
      sub_eq_zero.mp (by rw [← LabeledInteraction.toOp_sub]; exact neg_eq_zero.mp hcomm.symm)
    exact hnot_comm (by simpa [← hZeq] using commute_chargeAvg_regionOp N Z)
  exact ⟨N, Z, hZ_herm, hZ_ne, hnorm_pos, hV_ne, hA_ne,
    adhhUnitary_mem_unitaryGroup hP N 1 hZ_herm 1⟩

end QuantumSpin

end
