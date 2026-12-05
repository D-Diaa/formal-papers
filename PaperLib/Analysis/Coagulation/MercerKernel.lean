module

public import PaperLib.Analysis.Coagulation.Spatial
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Mercer Spatial Kernels, Reproducing Kernel Hilbert Realizations, and Barycenters

Positive-semidefinite and Mercer spatial kernels on a discrete type $S$, their
Kolmogorov--Aronszajn equivalence via `Matrix.PosSemidef.KolmogorovSpace`, probability profiles on
$\Delta(S)$, quadratic payoffs, and Hilbert-space barycenter identities.

## Main declarations

* `Coagulation.IsPosSemidefKernel`, `Coagulation.isPosSemidefKernel_iff_finite_sum`,
  `Coagulation.isPosSemidefKernel_iff_pos_finite_sum`: finite quadratic-form characterization of
  positive-semidefinite spatial kernels.
* `Coagulation.IsMercerKernel`, `Coagulation.IsMercerKernel.of_preInner`,
  `Coagulation.IsMercerKernel.of_hilbert`, `Coagulation.aronszajnFeature`,
  `Coagulation.isMercerKernel_iff_symm_bdd_posSemidef`: Kolmogorov--Aronszajn characterization and
  canonical reproducing-kernel Hilbert realization.
* `Coagulation.IsProbProfile`, `Coagulation.kernelMulVec`, `Coagulation.kernelQuadForm`,
  `Coagulation.mercerAlphaMax`, `Coagulation.abs_kernelMulVec_sub_le`,
  `Coagulation.abs_kernelQuadForm_sub_le`: probability simplex, matrix-vector action, quadratic
  payoffs, and $\ell^1$ Lipschitz bounds.
* `Coagulation.barycenter`, `Coagulation.barycenter_summable`,
  `Coagulation.kernelQuadForm_eq_norm_barycenter_sq`, `Coagulation.mercerAlphaMax_eq_iSup_norm_sq`,
  `Coagulation.mercerAlphaMax_eq_iSup_diag`: Hilbert barycenter identity and simplex maximum
  equality $\alpha_{\max} = \sup_{x \in S} G(x, x)$.
-/

@[expose] public section

open Filter Function Set
open scoped BigOperators InnerProductSpace

namespace Coagulation

/-! ### Section 1: Positive-Semidefinite and Mercer Spatial Kernels -/

section MercerKernels
universe u v

/-- A kernel $G : S \to S \to \mathbb{R}$ is positive semidefinite if it is a positive
semidefinite matrix on $S$. -/
def IsPosSemidefKernel {S : Type*} (G : S → S → ℝ) : Prop := Matrix.PosSemidef G

theorem isPosSemidefKernel_def {S : Type*} (G : S → S → ℝ) :
    IsPosSemidefKernel G = Matrix.PosSemidef G := rfl

@[simp, grind =] theorem isPosSemidefKernel_iff {S : Type*} (G : S → S → ℝ) :
    IsPosSemidefKernel G ↔ Matrix.PosSemidef G := Iff.rfl

lemma IsPosSemidefKernel.symm {S : Type*} {G : S → S → ℝ}
    (hG : IsPosSemidefKernel G) (x y : S) : G x y = G y x := by
  simpa using hG.isHermitian.apply y x

lemma IsPosSemidefKernel.nonneg_diag {S : Type*} {G : S → S → ℝ}
    (hG : IsPosSemidefKernel G) (x : S) : 0 ≤ G x x := (hG : Matrix.PosSemidef G).diag_nonneg

lemma IsPosSemidefKernel.sq_le_mul_diag {S : Type*} {G : S → S → ℝ}
    (hG : IsPosSemidefKernel G) (x y : S) : G x y ^ 2 ≤ G x x * G y y := by
  have hG' : Matrix.PosSemidef G := hG
  have hsq : |G x y| ^ 2 ≤ (‖Matrix.PosSemidef.kolmogorovFeature hG' x‖ *
      ‖Matrix.PosSemidef.kolmogorovFeature hG' y‖) ^ 2 := by
    rw [← Matrix.PosSemidef.inner_kolmogorovFeature hG' x y]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  rw [sq_abs, mul_pow] at hsq; simpa [Matrix.PosSemidef.norm_kolmogorovFeature_sq] using hsq

theorem isPosSemidefKernel_iff_finite_sum {S : Type*} (G : S → S → ℝ) :
    IsPosSemidefKernel G ↔ (∀ x y, G x y = G y x) ∧
      ∀ (n : ℕ) (x : Fin n → S) (c : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * G (x i) (x j) := by
  rw [isPosSemidefKernel_iff, TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun ⟨hs, hp⟩ ↦ ⟨fun x y ↦ by simpa using hs x y, fun n x c ↦ by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hp x c⟩,
    fun ⟨hs, hp⟩ ↦ ⟨fun x y ↦ by simpa using hs x y, fun {ι} _ v c ↦ ?_⟩⟩
  let e := Fintype.equivFin ι
  have hsum : ∑ i : ι, ∑ j : ι, star (c i) * G (v i) (v j) * c j =
      ∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
        c (e.symm i) * c (e.symm j) * G (v (e.symm i)) (v (e.symm j)) :=
    Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ by
      simp only [star_trivial, e.symm_apply_apply]; ring
  rw [hsum]; exact hp (Fintype.card ι) (v ∘ e.symm) (c ∘ e.symm)

theorem isPosSemidefKernel_iff_pos_finite_sum {S : Type*} (G : S → S → ℝ) :
    IsPosSemidefKernel G ↔ (∀ x y, G x y = G y x) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (x : Fin n → S) (c : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * G (x i) (x j) := by
  rw [isPosSemidefKernel_iff_finite_sum]
  refine and_congr_right fun _ ↦ ⟨fun h n _ x c ↦ h n x c, fun h n x c ↦ ?_⟩
  cases n with | zero => simp | succ m => exact h (m + 1) (Nat.succ_pos m) x c

/-- A spatial kernel $G : S \to S \to \mathbb{R}$ is a *Mercer kernel* if there exist a real
Hilbert space $\mathcal{H}$ and a uniformly bounded feature map $\Phi : S \to \mathcal{H}$ such
that $G(x, y) = \langle \Phi(x), \Phi(y) \rangle_{\mathcal{H}}$ for all $x, y \in S$. -/
def IsMercerKernel {S : Type u} (G : S → S → ℝ) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (Φ : S → H) (C : ℝ), (∀ x, ‖Φ x‖ ≤ C) ∧ ∀ x y, G x y = ⟪Φ x, Φ y⟫_ℝ

theorem isMercerKernel_def {S : Type u} (G : S → S → ℝ) :
    IsMercerKernel G ↔ ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (Φ : S → H) (C : ℝ),
      (∀ x, ‖Φ x‖ ≤ C) ∧ ∀ x y, G x y = ⟪Φ x, Φ y⟫_ℝ := Iff.rfl

/-- Construct `IsMercerKernel G` from any real pre-inner-product realization in an arbitrary
universe `Type v` via the canonical Kolmogorov--Aronszajn space at universe `u`. -/
theorem IsMercerKernel.of_preInner {S : Type u} {E₀ : Type v}
    [SeminormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    {G : S → S → ℝ} (Φ₀ : S → E₀) (C : ℝ) (hC : ∀ x, ‖Φ₀ x‖ ≤ C)
    (hG : ∀ x y, G x y = ⟪Φ₀ x, Φ₀ y⟫_ℝ) : IsMercerKernel G := by
  have hpsd : Matrix.PosSemidef G := TauCeti.posSemidef_of_inner_eq fun x y ↦ (hG x y).symm
  refine ⟨Matrix.PosSemidef.KolmogorovSpace hpsd, inferInstance, inferInstance, inferInstance,
    Matrix.PosSemidef.kolmogorovFeature hpsd, C, fun x ↦ ?_,
    fun x y ↦ (Matrix.PosSemidef.inner_kolmogorovFeature hpsd x y).symm⟩
  have hnorm_sq : ‖Matrix.PosSemidef.kolmogorovFeature hpsd x‖ ^ 2 = ‖Φ₀ x‖ ^ 2 := by
    rw [Matrix.PosSemidef.norm_kolmogorovFeature_sq hpsd x, RCLike.re_to_real, hG x x,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (Matrix.PosSemidef.kolmogorovFeature hpsd x), norm_nonneg (Φ₀ x), hC x]

/-- Construct `IsMercerKernel G` from any real Hilbert-space realization in an arbitrary universe
`Type v`. -/
theorem IsMercerKernel.of_hilbert {S : Type u} {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : S → S → ℝ} (Φ : S → H) (C : ℝ) (hC : ∀ x, ‖Φ x‖ ≤ C)
    (hG : ∀ x y, G x y = ⟪Φ x, Φ y⟫_ℝ) : IsMercerKernel G := IsMercerKernel.of_preInner Φ C hC hG

lemma IsMercerKernel.symm {S : Type u} {G : S → S → ℝ} (hG : IsMercerKernel G) (x y : S) :
    G x y = G y x := by
  rcases hG with ⟨H, _, _, _, Φ, _, _, hrep⟩; rw [hrep x y, hrep y x, real_inner_comm]

lemma IsMercerKernel.bdd {S : Type u} {G : S → S → ℝ} (hG : IsMercerKernel G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, |G x y| ≤ M := by
  rcases hG with ⟨H, _, _, _, Φ, C, hC, hrep⟩
  refine ⟨max C 0 ^ 2, sq_nonneg _, fun x y ↦ ?_⟩; rw [hrep x y]
  calc |⟪Φ x, Φ y⟫_ℝ| ≤ ‖Φ x‖ * ‖Φ y‖ := abs_real_inner_le_norm (Φ x) (Φ y)
    _ ≤ max C 0 * max C 0 := mul_le_mul ((hC x).trans (le_max_left C 0))
        ((hC y).trans (le_max_left C 0)) (norm_nonneg _) (le_max_right C 0)
    _ = max C 0 ^ 2 := (sq _).symm

lemma IsMercerKernel.isPosSemidefKernel {S : Type u} {G : S → S → ℝ} (hG : IsMercerKernel G) :
    IsPosSemidefKernel G := by
  rcases hG with ⟨H, _, _, _, Φ, _, _, hrep⟩
  exact TauCeti.posSemidef_of_inner_eq fun x y ↦ (hrep x y).symm

lemma IsMercerKernel.nonneg_diag {S : Type u} {G : S → S → ℝ} (hG : IsMercerKernel G) (x : S) :
    0 ≤ G x x := hG.isPosSemidefKernel.nonneg_diag x

lemma IsMercerKernel.sq_le_mul_diag {S : Type u} {G : S → S → ℝ} (hG : IsMercerKernel G)
    (x y : S) : G x y ^ 2 ≤ G x x * G y y := hG.isPosSemidefKernel.sq_le_mul_diag x y

/-- Canonical Aronszajn feature vector $x \mapsto G(\cdot, x)$ in
`Matrix.PosSemidef.KolmogorovSpace hG`. -/
noncomputable def aronszajnFeature {S : Type u} {G : S → S → ℝ} (hG : Matrix.PosSemidef G)
    (x : S) : Matrix.PosSemidef.KolmogorovSpace hG :=
  let : Fact (TauCeti.positiveDefiniteKernelOperator G).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hG⟩
  RKHS.kerFun (Matrix.PosSemidef.KolmogorovSpace hG) x (1 : ℝ)

@[simp] theorem inner_aronszajnFeature_fun {S : Type u} {G : S → S → ℝ} (hG : Matrix.PosSemidef G)
    (x : S) (f : Matrix.PosSemidef.KolmogorovSpace hG) :
    ⟪aronszajnFeature hG x, f⟫_ℝ = f x := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator G).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hG⟩
  change ⟪RKHS.kerFun (Matrix.PosSemidef.KolmogorovSpace hG) x (1 : ℝ), f⟫_ℝ = f x
  rw [RKHS.kerFun_inner, RCLike.inner_apply']; simp

@[simp] theorem aronszajnFeature_apply {S : Type u} {G : S → S → ℝ} (hG : Matrix.PosSemidef G)
    (x y : S) : aronszajnFeature hG x y = G x y := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator G).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hG⟩
  change RKHS.kerFun (Matrix.PosSemidef.KolmogorovSpace hG) x (1 : ℝ) y = G x y
  rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel,
    TauCeti.positiveDefiniteKernelOperator_apply, mul_one]; exact hG.isHermitian.apply x y

theorem norm_sq_aronszajnFeature {S : Type u} {G : S → S → ℝ} (hG : Matrix.PosSemidef G)
    (x : S) : ‖aronszajnFeature hG x‖ ^ 2 = G x x := by
  rw [← real_inner_self_eq_norm_sq, inner_aronszajnFeature_fun, aronszajnFeature_apply]

theorem isMercerKernel_of_posSemidef_bdd_diag {S : Type u} {G : S → S → ℝ}
    (hG : IsPosSemidefKernel G) {B : ℝ} (hB : ∀ x, G x x ≤ B) : IsMercerKernel G := by
  have hG' : Matrix.PosSemidef G := hG
  refine ⟨Matrix.PosSemidef.KolmogorovSpace hG', inferInstance, inferInstance, inferInstance,
    aronszajnFeature hG', Real.sqrt (max B 0), fun x ↦ Real.le_sqrt_of_sq_le
      ((norm_sq_aronszajnFeature hG' x).symm ▸ (hB x).trans (le_max_left B 0)),
    fun x y ↦ by rw [inner_aronszajnFeature_fun, aronszajnFeature_apply, hG.symm y x]⟩

/-- **Kolmogorov--Aronszajn characterization of Mercer kernels**: $G : S \to S \to \mathbb{R}$ is a
Mercer kernel iff it is symmetric, uniformly bounded on $S^2$, and positive semidefinite. -/
theorem isMercerKernel_iff_symm_bdd_posSemidef {S : Type u} (G : S → S → ℝ) :
    IsMercerKernel G ↔
      (∀ x y, G x y = G y x) ∧ (∃ M : ℝ, ∀ x y, |G x y| ≤ M) ∧ IsPosSemidefKernel G := by
  refine ⟨fun hG ↦ ?_, fun ⟨_, ⟨M, hM⟩, hpsd⟩ ↦ ?_⟩
  · obtain ⟨M, _, hMbdd⟩ := hG.bdd; exact ⟨hG.symm, ⟨M, hMbdd⟩, hG.isPosSemidefKernel⟩
  · exact isMercerKernel_of_posSemidef_bdd_diag hpsd fun x ↦ (le_abs_self _).trans (hM x x)

theorem isMercerKernel_iff_finite_sum {S : Type u} (G : S → S → ℝ) :
    IsMercerKernel G ↔ (∀ x y, G x y = G y x) ∧ (∃ M : ℝ, ∀ x y, |G x y| ≤ M) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (x : Fin n → S) (c : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * G (x i) (x j) := by
  rw [isMercerKernel_iff_symm_bdd_posSemidef, isPosSemidefKernel_iff_pos_finite_sum]; tauto

end MercerKernels

/-! ### Section 2: Probability Profiles, Quadratic Payoffs, and Hilbert Barycenters -/

section ProfilesAndQuadForm
variable {S : Type*}

/-- A probability profile $q \in \Delta(S)$ satisfies $q \ge 0$ and $\sum_{x \in S} q(x) = 1$. -/
def IsProbProfile (q : S → ℝ) : Prop := (∀ x, 0 ≤ q x) ∧ HasSum q 1

theorem isProbProfile_def (q : S → ℝ) :
    IsProbProfile q ↔ (∀ x, 0 ≤ q x) ∧ HasSum q 1 := Iff.rfl

@[simp, grind =] theorem isProbProfile_iff (q : S → ℝ) :
    IsProbProfile q ↔ (∀ x, 0 ≤ q x) ∧ HasSum q 1 := Iff.rfl

lemma IsProbProfile.nonneg {q : S → ℝ} (hq : IsProbProfile q) (x : S) : 0 ≤ q x := hq.1 x

lemma IsProbProfile.hasSum {q : S → ℝ} (hq : IsProbProfile q) : HasSum q 1 := hq.2

lemma IsProbProfile.summable {q : S → ℝ} (hq : IsProbProfile q) : Summable q := hq.2.summable

lemma IsProbProfile.tsum_eq_one {q : S → ℝ} (hq : IsProbProfile q) : ∑' x : S, q x = 1 :=
  hq.2.tsum_eq

lemma IsProbProfile.summable_abs {q : S → ℝ} (hq : IsProbProfile q) : Summable fun x ↦ |q x| :=
  hq.summable.congr fun x ↦ (abs_of_nonneg (hq.nonneg x)).symm

lemma IsProbProfile.le_one {q : S → ℝ} (hq : IsProbProfile q) (x : S) : q x ≤ 1 := by
  have := hq.summable.le_tsum x fun y _ ↦ hq.nonneg y; rwa [hq.tsum_eq_one] at this

lemma IsProbProfile.nonempty {q : S → ℝ} (hq : IsProbProfile q) : Nonempty S := by
  by_contra hemp; have : IsEmpty S := not_nonempty_iff.mp hemp
  have h10 : (1 : ℝ) = 0 := hq.hasSum.unique hasSum_empty; norm_num at h10

lemma isProbProfile_single [DecidableEq S] (x₀ : S) : IsProbProfile (Pi.single x₀ (1 : ℝ)) :=
  ⟨fun x ↦ by by_cases hx : x = x₀ <;> simp [hx], by
    convert hasSum_ite_eq x₀ (1 : ℝ) using 1; ext x; simp [Pi.single_apply]⟩

theorem isProbProfile_iff_isProbDist [Fintype S] (q : S → ℝ) :
    IsProbProfile q ↔ ProbabilityTheory.IsProbDist q :=
  ⟨fun h ↦ ⟨h.1, by simpa using h.tsum_eq_one⟩, fun h ↦ ⟨h.nonneg, h.sum_eq_one ▸ hasSum_fintype q⟩⟩

/-- Matrix-vector action $(G q)(x) = \sum_{y \in S} G(x, y) q(y)$. -/
noncomputable def kernelMulVec (G : S → S → ℝ) (q : S → ℝ) (x : S) : ℝ := ∑' y : S, G x y * q y

theorem kernelMulVec_def (G : S → S → ℝ) (q : S → ℝ) :
    kernelMulVec G q = fun x ↦ ∑' y : S, G x y * q y := rfl

@[simp, grind =] theorem kernelMulVec_apply (G : S → S → ℝ) (q : S → ℝ) (x : S) :
    kernelMulVec G q x = ∑' y : S, G x y * q y := rfl

/-- Quadratic payoff $\langle q, G q \rangle = \sum_{x, y \in S} G(x, y) q(x) q(y)$. -/
noncomputable def kernelQuadForm (G : S → S → ℝ) (q : S → ℝ) : ℝ :=
  ∑' x : S, ∑' y : S, G x y * q x * q y

theorem kernelQuadForm_def (G : S → S → ℝ) (q : S → ℝ) :
    kernelQuadForm G q = ∑' x : S, ∑' y : S, G x y * q x * q y := rfl

/-- Supremum of the quadratic payoff over $\Delta(S)$:
$\alpha_{\max} = \sup_{q \in \Delta(S)} \langle q, G q \rangle$. -/
noncomputable def mercerAlphaMax (G : S → S → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ q : S → ℝ, IsProbProfile q ∧ r = kernelQuadForm G q}

theorem mercerAlphaMax_def (G : S → S → ℝ) :
    mercerAlphaMax G = sSup {r : ℝ | ∃ q : S → ℝ, IsProbProfile q ∧ r = kernelQuadForm G q} := rfl

lemma summable_kernelMulVec_terms {G : S → S → ℝ} {M : ℝ} (hG : ∀ x y, |G x y| ≤ M)
    {q : S → ℝ} (hq : Summable fun y ↦ |q y|) (x : S) : Summable fun y ↦ G x y * q y :=
  Summable.of_norm_bounded (hq.mul_left (max M 0)) fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hG x y).trans (le_max_left M 0)) le_rfl (abs_nonneg _) (le_max_right M 0)

lemma summable_kernelQuadForm_prod {G : S → S → ℝ} {M : ℝ} (hG : ∀ x y, |G x y| ≤ M)
    {q : S → ℝ} (hq : Summable fun x ↦ |q x|) :
    Summable fun p : S × S ↦ G p.1 p.2 * q p.1 * q p.2 :=
  Summable.of_norm_bounded
    ((hq.mul_of_nonneg hq (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).mul_left (max M 0))
    fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul ((hG p.1 p.2).trans (le_max_left M 0)) le_rfl (by positivity)
        (le_max_right M 0)

lemma kernelQuadForm_eq_tsum_prod {G : S → S → ℝ} {M : ℝ} (hG : ∀ x y, |G x y| ≤ M)
    {q : S → ℝ} (hq : Summable fun x ↦ |q x|) :
    kernelQuadForm G q = ∑' p : S × S, G p.1 p.2 * q p.1 * q p.2 :=
  ((summable_kernelQuadForm_prod hG hq).tsum_prod).symm

lemma kernelQuadForm_eq_tsum_mul_kernelMulVec {G : S → S → ℝ} {M : ℝ} (hG : ∀ x y, |G x y| ≤ M)
    {q : S → ℝ} (hq : Summable fun x ↦ |q x|) :
    kernelQuadForm G q = ∑' x : S, q x * kernelMulVec G q x := by
  refine tsum_congr fun x ↦ ?_
  rw [kernelMulVec_apply, ← (summable_kernelMulVec_terms hG hq x).tsum_mul_left (q x)]
  exact tsum_congr fun y ↦ by ring

lemma kernelMulVec_nonneg {G : S → S → ℝ} (hG : ∀ x y, 0 ≤ G x y) {q : S → ℝ}
    (hq : ∀ y, 0 ≤ q y) (x : S) : 0 ≤ kernelMulVec G q x :=
  tsum_nonneg fun y ↦ mul_nonneg (hG x y) (hq y)

lemma kernelMulVec_le {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {q : S → ℝ} (hq : IsProbProfile q) (x : S) : kernelMulVec G q x ≤ B := by
  have hM : ∀ a b, |G a b| ≤ B := fun a b ↦ (abs_of_nonneg (hG.nonneg a b)).symm ▸ hG.le a b
  calc kernelMulVec G q x ≤ ∑' y, B * q y :=
        (summable_kernelMulVec_terms hM hq.summable_abs x).tsum_le_tsum
          (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) (hq.nonneg y)) (hq.summable.mul_left B)
    _ = B := by rw [hq.summable.tsum_mul_left B, hq.tsum_eq_one, mul_one]

lemma kernelQuadForm_nonneg {G : S → S → ℝ} (hG : ∀ x y, 0 ≤ G x y) {q : S → ℝ}
    (hq : ∀ x, 0 ≤ q x) : 0 ≤ kernelQuadForm G q :=
  tsum_nonneg fun x ↦ tsum_nonneg fun y ↦ mul_nonneg (mul_nonneg (hG x y) (hq x)) (hq y)

lemma kernelQuadForm_le {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {q : S → ℝ} (hq : IsProbProfile q) : kernelQuadForm G q ≤ B := by
  have hM : ∀ a b, |G a b| ≤ B := fun a b ↦ (abs_of_nonneg (hG.nonneg a b)).symm ▸ hG.le a b
  rw [kernelQuadForm_eq_tsum_mul_kernelMulVec hM hq.summable_abs]
  have hs : Summable fun x ↦ q x * kernelMulVec G q x :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (kernelMulVec_nonneg hG.1 hq.1 x))
      (fun x ↦ mul_le_mul_of_nonneg_left (kernelMulVec_le hG hq x) (hq.nonneg x))
      (hq.summable.mul_right B)
  calc ∑' x, q x * kernelMulVec G q x ≤ ∑' x, q x * B :=
        hs.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (kernelMulVec_le hG hq x) (hq.nonneg x))
          (hq.summable.mul_right B)
    _ = B := by rw [hq.summable.tsum_mul_right B, hq.tsum_eq_one, one_mul]

@[simp] lemma kernelQuadForm_single [DecidableEq S] (G : S → S → ℝ) (x₀ : S) :
    kernelQuadForm G (Pi.single x₀ (1 : ℝ)) = G x₀ x₀ := by
  rw [kernelQuadForm_def]; simp [Pi.single_apply]

lemma kernelInf_le_kernelQuadForm {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {q : S → ℝ} (hq : IsProbProfile q) : kernelInf G ≤ kernelQuadForm G q := by
  have hM : ∀ a b, |G a b| ≤ B := fun a b ↦ (abs_of_nonneg (hG.nonneg a b)).symm ▸ hG.le a b
  have hrow (x : S) : kernelInf G ≤ kernelMulVec G q x := calc
    kernelInf G = ∑' y, kernelInf G * q y := by
        rw [hq.summable.tsum_mul_left, hq.tsum_eq_one, mul_one]
    _ ≤ ∑' y, G x y * q y := (hq.summable.mul_left _).tsum_le_tsum
        (fun y ↦ mul_le_mul_of_nonneg_right (kernelInf_le hG x y) (hq.nonneg y))
        (summable_kernelMulVec_terms hM hq.summable_abs x)
  have hs : Summable fun x ↦ q x * kernelMulVec G q x :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (kernelMulVec_nonneg hG.1 hq.1 x))
      (fun x ↦ mul_le_mul_of_nonneg_left (kernelMulVec_le hG hq x) (hq.nonneg x))
      (hq.summable.mul_right B)
  rw [kernelQuadForm_eq_tsum_mul_kernelMulVec hM hq.summable_abs]
  calc kernelInf G = ∑' x, q x * kernelInf G := by
        rw [hq.summable.tsum_mul_right, hq.tsum_eq_one, one_mul]
    _ ≤ ∑' x, q x * kernelMulVec G q x := (hq.summable.mul_right _).tsum_le_tsum
        (fun x ↦ mul_le_mul_of_nonneg_left (hrow x) (hq.nonneg x)) hs

lemma kernelQuadForm_le_kernelSup {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {q : S → ℝ} (hq : IsProbProfile q) : kernelQuadForm G q ≤ kernelSup G :=
  have : Nonempty S := hq.nonempty
  kernelQuadForm_le ⟨hG.nonneg, fun x y ↦ le_kernelSup hG x y⟩ hq

lemma kernelQuadForm_le_mercerAlphaMax {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {q : S → ℝ} (hq : IsProbProfile q) : kernelQuadForm G q ≤ mercerAlphaMax G :=
  le_csSup ⟨B, fun _ ⟨_, hq', hr⟩ ↦ hr ▸ kernelQuadForm_le hG hq'⟩ ⟨q, hq, rfl⟩

lemma le_mercerAlphaMax_of_diag {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (x : S) : G x x ≤ mercerAlphaMax G := by
  classical
  simpa only [kernelQuadForm_single] using
    kernelQuadForm_le_mercerAlphaMax hG (isProbProfile_single x)

private lemma summable_abs_sub {q₁ q₂ : S → ℝ} (hq₁ : Summable fun x ↦ |q₁ x|)
    (hq₂ : Summable fun x ↦ |q₂ x|) : Summable fun x ↦ |q₁ x - q₂ x| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun x ↦ (abs_sub_le (q₁ x) 0 (q₂ x)).trans_eq (by rw [sub_zero, zero_sub, abs_neg]))
    (hq₁.add hq₂)

lemma abs_kernelMulVec_sub_le {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {q₁ q₂ : S → ℝ} (hq₁ : Summable fun y ↦ |q₁ y|) (hq₂ : Summable fun y ↦ |q₂ y|) (x : S) :
    |kernelMulVec G q₁ x - kernelMulVec G q₂ x| ≤ B * ∑' y : S, |q₁ y - q₂ y| := by
  have hM : ∀ a b, |G a b| ≤ B := fun a b ↦ (abs_of_nonneg (hG.nonneg a b)).symm ▸ hG.le a b
  have hdiff := summable_abs_sub hq₁ hq₂
  have hnorm : Summable fun y ↦ ‖G x y * (q₁ y - q₂ y)‖ := Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM x y) (abs_nonneg _))
    (hdiff.mul_left B)
  simp only [kernelMulVec_apply]
  rw [← (summable_kernelMulVec_terms hM hq₁ x).tsum_sub (summable_kernelMulVec_terms hM hq₂ x)]
  calc |∑' y, (G x y * q₁ y - G x y * q₂ y)|
      = |∑' y, G x y * (q₁ y - q₂ y)| := by congr 1; exact tsum_congr fun y ↦ (mul_sub _ _ _).symm
    _ ≤ ∑' y, |G x y * (q₁ y - q₂ y)| := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' y, B * |q₁ y - q₂ y| := (hnorm.congr fun y ↦ Real.norm_eq_abs _).tsum_le_tsum
        (fun y ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM x y) (abs_nonneg _))
        (hdiff.mul_left B)
    _ = B * ∑' y, |q₁ y - q₂ y| := hdiff.tsum_mul_left B

lemma abs_kernelQuadForm_sub_le {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {q₁ q₂ : S → ℝ} (hq₁ : IsProbProfile q₁) (hq₂ : IsProbProfile q₂) :
    |kernelQuadForm G q₁ - kernelQuadForm G q₂| ≤ 2 * B * ∑' x : S, |q₁ x - q₂ x| := by
  have hM : ∀ a b, |G a b| ≤ B := fun a b ↦ (abs_of_nonneg (hG.nonneg a b)).symm ▸ hG.le a b
  have hdiff := summable_abs_sub hq₁.summable_abs hq₂.summable_abs
  have hs (q : S → ℝ) (hq : IsProbProfile q) : Summable fun x ↦ q x * kernelMulVec G q x :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hq.nonneg x) (kernelMulVec_nonneg hG.1 hq.1 x))
      (fun x ↦ mul_le_mul_of_nonneg_left (kernelMulVec_le hG hq x) (hq.nonneg x))
      (hq.summable.mul_right B)
  have hbd (x : S) : |q₁ x * kernelMulVec G q₁ x - q₂ x * kernelMulVec G q₂ x| ≤
      B * |q₁ x - q₂ x| + q₂ x * (B * ∑' y, |q₁ y - q₂ y|) := by
    have hnn := hq₂.nonneg x
    calc |q₁ x * kernelMulVec G q₁ x - q₂ x * kernelMulVec G q₂ x|
        = |(q₁ x - q₂ x) * kernelMulVec G q₁ x +
            q₂ x * (kernelMulVec G q₁ x - kernelMulVec G q₂ x)| := by ring_nf
      _ ≤ |(q₁ x - q₂ x) * kernelMulVec G q₁ x| +
            |q₂ x * (kernelMulVec G q₁ x - kernelMulVec G q₂ x)| := abs_add_le _ _
      _ = |q₁ x - q₂ x| * kernelMulVec G q₁ x +
            q₂ x * |kernelMulVec G q₁ x - kernelMulVec G q₂ x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (kernelMulVec_nonneg hG.1 hq₁.1 x), abs_of_nonneg hnn]
      _ ≤ B * |q₁ x - q₂ x| + q₂ x * (B * ∑' y, |q₁ y - q₂ y|) := by
          nlinarith [kernelMulVec_le hG hq₁ x, abs_nonneg (q₁ x - q₂ x),
            abs_kernelMulVec_sub_le hG hq₁.summable_abs hq₂.summable_abs x]
  have hmaj : Summable fun x ↦ B * |q₁ x - q₂ x| + q₂ x * (B * ∑' y, |q₁ y - q₂ y|) :=
    (hdiff.mul_left B).add (hq₂.summable.mul_right _)
  have hnorm : Summable fun x ↦ ‖q₁ x * kernelMulVec G q₁ x - q₂ x * kernelMulVec G q₂ x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ by simpa using hbd x) hmaj
  rw [kernelQuadForm_eq_tsum_mul_kernelMulVec hM hq₁.summable_abs,
    kernelQuadForm_eq_tsum_mul_kernelMulVec hM hq₂.summable_abs, ← (hs q₁ hq₁).tsum_sub (hs q₂ hq₂)]
  calc |∑' x, (q₁ x * kernelMulVec G q₁ x - q₂ x * kernelMulVec G q₂ x)|
      ≤ ∑' x, |q₁ x * kernelMulVec G q₁ x - q₂ x * kernelMulVec G q₂ x| :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' x, (B * |q₁ x - q₂ x| + q₂ x * (B * ∑' y, |q₁ y - q₂ y|)) :=
        (hnorm.congr fun x ↦ Real.norm_eq_abs _).tsum_le_tsum hbd hmaj
    _ = 2 * B * ∑' x, |q₁ x - q₂ x| := by
        rw [(hdiff.mul_left B).tsum_add (hq₂.summable.mul_right _), hdiff.tsum_mul_left,
          hq₂.summable.tsum_mul_right, hq₂.tsum_eq_one]; ring

end ProfilesAndQuadForm

section Barycenter

variable {S H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Hilbert-space barycenter $\mu(q) = \sum_{x \in S} q(x) \Phi(x)$. -/
noncomputable def barycenter (Φ : S → H) (q : S → ℝ) : H := ∑' x : S, q x • Φ x

theorem barycenter_def (Φ : S → H) (q : S → ℝ) : barycenter Φ q = ∑' x : S, q x • Φ x := rfl

lemma barycenter_summable_norm {Φ : S → H} {C : ℝ} (hΦ : ∀ x, ‖Φ x‖ ≤ C)
    {q : S → ℝ} (hq : Summable fun x ↦ |q x|) : Summable fun x ↦ ‖q x • Φ x‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hΦ x).trans (le_max_left C 0)) (abs_nonneg _))
    (hq.mul_left (max C 0))

lemma barycenter_summable [CompleteSpace H] {Φ : S → H} {C : ℝ} (hΦ : ∀ x, ‖Φ x‖ ≤ C)
    {q : S → ℝ} (hq : Summable fun x ↦ |q x|) : Summable fun x ↦ q x • Φ x :=
  Summable.of_norm (barycenter_summable_norm hΦ hq)

lemma norm_barycenter_le {Φ : S → H} {C : ℝ} (hΦ : ∀ x, ‖Φ x‖ ≤ C)
    {q : S → ℝ} (hq : IsProbProfile q) : ‖barycenter Φ q‖ ≤ max C 0 := by
  have hsum := barycenter_summable_norm hΦ hq.summable_abs
  calc ‖barycenter Φ q‖ ≤ ∑' x, ‖q x • Φ x‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' x, q x * max C 0 := hsum.tsum_le_tsum (fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hq.nonneg x)]
        exact mul_le_mul_of_nonneg_left ((hΦ x).trans (le_max_left C 0)) (hq.nonneg x))
        (hq.summable.mul_right (max C 0))
    _ = max C 0 := by rw [hq.summable.tsum_mul_right, hq.tsum_eq_one, one_mul]

lemma kernelMulVec_eq_inner_barycenter [CompleteSpace H] {G : S → S → ℝ} {Φ : S → H} {C : ℝ}
    (hΦ : ∀ x, ‖Φ x‖ ≤ C) (hG : ∀ x y, G x y = ⟪Φ x, Φ y⟫_ℝ)
    {q : S → ℝ} (hq : Summable fun x ↦ |q x|) (x : S) :
    kernelMulVec G q x = ⟪Φ x, barycenter Φ q⟫_ℝ := by
  change kernelMulVec G q x = (innerSL ℝ (Φ x)) (∑' y, q y • Φ y)
  rw [(innerSL ℝ (Φ x)).map_tsum (barycenter_summable hΦ hq), kernelMulVec_apply]
  refine tsum_congr fun y ↦ ?_
  change G x y * q y = ⟪Φ x, q y • Φ y⟫_ℝ
  rw [inner_smul_right, hG x y, mul_comm]

/-- **Barycenter norm-squared identity**: $\langle q, G q \rangle = \|\mu(q)\|_{\mathcal{H}}^2$. -/
theorem kernelQuadForm_eq_norm_barycenter_sq [CompleteSpace H] {G : S → S → ℝ} {Φ : S → H} {C : ℝ}
    (hΦ : ∀ x, ‖Φ x‖ ≤ C) (hG : ∀ x y, G x y = ⟪Φ x, Φ y⟫_ℝ)
    {q : S → ℝ} (hq : Summable fun x ↦ |q x|) :
    kernelQuadForm G q = ‖barycenter Φ q‖ ^ 2 := by
  have hM : ∀ x y, |G x y| ≤ max C 0 ^ 2 := fun x y ↦ by
    rw [hG x y]
    calc |⟪Φ x, Φ y⟫_ℝ| ≤ ‖Φ x‖ * ‖Φ y‖ := abs_real_inner_le_norm (Φ x) (Φ y)
      _ ≤ max C 0 * max C 0 := mul_le_mul ((hΦ x).trans (le_max_left C 0))
          ((hΦ y).trans (le_max_left C 0)) (norm_nonneg _) (le_max_right C 0)
      _ = max C 0 ^ 2 := (sq _).symm
  rw [← real_inner_self_eq_norm_sq, kernelQuadForm_eq_tsum_mul_kernelMulVec hM hq]
  change ∑' x, q x * kernelMulVec G q x = (innerSL ℝ (barycenter Φ q)) (∑' x, q x • Φ x)
  rw [(innerSL ℝ (barycenter Φ q)).map_tsum (barycenter_summable hΦ hq)]
  refine tsum_congr fun x ↦ ?_
  change q x * kernelMulVec G q x = ⟪barycenter Φ q, q x • Φ x⟫_ℝ
  rw [inner_smul_right, real_inner_comm, kernelMulVec_eq_inner_barycenter hΦ hG hq x]

/-- Simplex maximum identity in terms of a Hilbert-space feature map:
$\alpha_{\max} = \sup_{x \in S} \|\Phi(x)\|_{\mathcal{H}}^2$. -/
theorem mercerAlphaMax_eq_iSup_norm_sq [CompleteSpace H] {G : S → S → ℝ} {Φ : S → H} {C : ℝ}
    (hΦ : ∀ x, ‖Φ x‖ ≤ C) (hG : ∀ x y, G x y = ⟪Φ x, Φ y⟫_ℝ) :
    mercerAlphaMax G = ⨆ x : S, ‖Φ x‖ ^ 2 := by
  classical
  have hbdd : BddAbove (Set.range fun x : S ↦ ‖Φ x‖ ^ 2) := ⟨max C 0 ^ 2, forall_mem_range.2 fun x ↦
    pow_le_pow_left₀ (norm_nonneg _) ((hΦ x).trans (le_max_left C 0)) 2⟩
  by_cases hE : IsEmpty S
  · have hset : {r : ℝ | ∃ q : S → ℝ, IsProbProfile q ∧ r = kernelQuadForm G q} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro q hq _; exact absurd hq.nonempty (not_nonempty_iff.2 hE)
    rw [mercerAlphaMax_def, hset, Real.sSup_empty, Real.iSup_of_isEmpty]
  · have : Nonempty S := not_isEmpty_iff.1 hE
    refine le_antisymm (Real.sSup_le ?_ (Real.iSup_nonneg fun x ↦ sq_nonneg _))
      (ciSup_le fun x ↦ ?_)
    · rintro _ ⟨q, hq, rfl⟩
      rw [kernelQuadForm_eq_norm_barycenter_sq hΦ hG hq.summable_abs]
      have hsum_norm := barycenter_summable_norm hΦ hq.summable_abs
      have hnorm_le : ‖barycenter Φ q‖ ≤ Real.sqrt (⨆ y : S, ‖Φ y‖ ^ 2) := calc
        ‖barycenter Φ q‖ ≤ ∑' x, ‖q x • Φ x‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' x, q x * Real.sqrt (⨆ y : S, ‖Φ y‖ ^ 2) := hsum_norm.tsum_le_tsum (fun x ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hq.nonneg x)]
            exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_ciSup hbdd x)) (hq.nonneg x))
            (hq.summable.mul_right _)
        _ = Real.sqrt (⨆ y : S, ‖Φ y‖ ^ 2) := by
            rw [hq.summable.tsum_mul_right, hq.tsum_eq_one, one_mul]
      calc ‖barycenter Φ q‖ ^ 2 ≤ (Real.sqrt (⨆ y : S, ‖Φ y‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = ⨆ y : S, ‖Φ y‖ ^ 2 := Real.sq_sqrt (Real.iSup_nonneg fun y ↦ sq_nonneg _)
    · rw [← real_inner_self_eq_norm_sq, ← hG x x]
      refine le_csSup ⟨max C 0 ^ 2, fun _ ⟨q, hq, hr⟩ ↦ ?_⟩
        ⟨Pi.single x 1, isProbProfile_single x, (kernelQuadForm_single G x).symm⟩
      rw [hr, kernelQuadForm_eq_norm_barycenter_sq hΦ hG hq.summable_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_barycenter_le hΦ hq) 2

/-- **Simplex maximum identity**: for any Mercer kernel $G$,
$\alpha_{\max} = \sup_{x \in S} G(x, x)$. -/
theorem mercerAlphaMax_eq_iSup_diag {S : Type*} {G : S → S → ℝ} (hG : IsMercerKernel G) :
    mercerAlphaMax G = ⨆ x : S, G x x := by
  rcases hG with ⟨H, _, _, _, Φ, C, hC, hrep⟩
  rw [mercerAlphaMax_eq_iSup_norm_sq hC hrep]
  exact iSup_congr fun x ↦ by rw [hrep x x, real_inner_self_eq_norm_sq]

lemma mercerAlphaMax_nonneg {S : Type*} {G : S → S → ℝ} (hG : IsMercerKernel G) :
    0 ≤ mercerAlphaMax G := by
  rw [mercerAlphaMax_eq_iSup_diag hG]; exact Real.iSup_nonneg hG.nonneg_diag

lemma mercerAlphaMax_le_bound {S : Type*} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (hB : 0 ≤ B) : mercerAlphaMax G ≤ B :=
  Real.sSup_le (fun _ ⟨_, hq, hr⟩ ↦ hr ▸ kernelQuadForm_le hG hq) hB

lemma mercerAlphaMax_le_kernelSup {S : Type*} [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) : mercerAlphaMax G ≤ kernelSup G :=
  mercerAlphaMax_le_bound ⟨hG.nonneg, fun x y ↦ le_kernelSup hG x y⟩ (kernelSup_nonneg hG)

end Barycenter

end Coagulation
