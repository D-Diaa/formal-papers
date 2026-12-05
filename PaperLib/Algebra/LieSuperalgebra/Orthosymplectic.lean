module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.Superalgebra.NilpotentBinomial

public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Orthosymplectic Lie Superalgebra Action and Invariant Quadratic Form

Explicit construction of the orthosymplectic Lie superalgebra $\mathfrak{osp}(1|2M)$ acting by
graded superderivations on the semi-free supercommutative polynomial-Grassmann algebra
$S_M = R[\sigma] \otimes_R \Lambda_R(\theta_1, \dots, \theta_M, \bar{\theta}_1, \dots,
\bar{\theta}_M)$:
general even and odd superderivations on `SemiFreeAlgebra R Unit ι₁`, superderivation
extensionality, the odd supercharges $Q_k, \bar{Q}_k$ and even symplectic $\mathfrak{sp}(2M)$
generators, graded bracket closure into a `LieSuperalgebra` instance, invariance of the quadratic
form $\sigma^2 + 2 \sum_{i=1}^M \theta_i \bar{\theta}_i$ and all its powers, and a concrete
non-degenerate domain witness.

## Main declarations

- `LieSuperalgebra.semiFree_superderivation_ext`: extensionality on generators for
  superderivations of `SemiFreeAlgebra R ι₀ ι₁`.
- `LieSuperalgebra.semiFreeOddDeriv`, `LieSuperalgebra.isSuperderivation_semiFreeOddDeriv`,
  `LieSuperalgebra.semiFreeEvenOddPartDeriv`,
  `LieSuperalgebra.isSuperderivation_semiFreeEvenOddPartDeriv`,
  `LieSuperalgebra.supercommutator_semiFreeEvenOddPartDeriv_semiFreeOddDeriv`: general odd and even
  superderivations on `SemiFreeAlgebra R Unit ι₁`.
- `LieSuperalgebra.ospSigma`, `LieSuperalgebra.ospTheta`, `LieSuperalgebra.ospThetaBar`,
  `LieSuperalgebra.ospQuadInvariant`, `LieSuperalgebra.ospOddQ`, `LieSuperalgebra.ospOddQBar`,
  `LieSuperalgebra.ospSympA`, `LieSuperalgebra.ospSympB`, `LieSuperalgebra.ospSympC`.
- `LieSuperalgebra.ospEvenSubmodule`, `LieSuperalgebra.ospOddSubmodule`,
  `LieSuperalgebra.ospSubmodule`, `LieSuperalgebra.ospLieSuperalgebra`: graded Lie superalgebra
  $\mathfrak{osp}(1|2M)$ of superderivations on `SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)`.
- `LieSuperalgebra.apply_ospQuadInvariant_pow_eq_zero`,
  `LieSuperalgebra.apply_ospQuadInvariant_eq_zero`,
  `LieSuperalgebra.exists_ospLieSuperalgebra_witness`.
-/

public section

open Superalgebra PaperLib.Algebra.Superalgebra
open scoped TensorProduct

namespace LieSuperalgebra

/-! ### Superderivation extensionality and general builders on `SemiFreeAlgebra` -/

section SemiFreeDeriv

private lemma superderivation_mul_of_mem {R A : Type*} [Semiring R] [Ring A] [Module R A]
    {𝒜 : ZMod 2 → Submodule R A} {d : ZMod 2} {D₁ D₂ : A →ₗ[R] A}
    (hD₁ : IsSuperderivation 𝒜 d D₁) (hD₂ : IsSuperderivation 𝒜 d D₂)
    {a b : A} (ha : ∃ i : ZMod 2, a ∈ 𝒜 i) (h1 : D₁ a = D₂ a) (h2 : D₁ b = D₂ b) :
    D₁ (a * b) = D₂ (a * b) := by
  obtain ⟨i, hi⟩ := ha
  rw [hD₁.leibniz hi b, hD₂.leibniz hi b, h1, h2]

private lemma semiFree_grading_mem_zero_of_evenGen_prod {R ι₀ ι₁ : Type*} [CommRing R]
    (p : MvPolynomial ι₀ R) :
    (p ⊗ₜ[R] (1 : ExteriorAlgebra R (ι₁ →₀ R)) : SemiFreeAlgebra R ι₀ ι₁) ∈
      semiFreeGrading R ι₀ ι₁ 0 :=
  semiFreeEvenIncl_mem_zero R ι₀ ι₁ p

/-- Two parity-`d` superderivations on `SemiFreeAlgebra R ι₀ ι₁` agree if they agree on all
`evenGen i` and `oddGen j`. -/
theorem semiFree_superderivation_ext {R ι₀ ι₁ : Type*} [CommRing R] {d : ZMod 2}
    {D₁ D₂ : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁}
    (hD₁ : IsSuperderivation (semiFreeGrading R ι₀ ι₁) d D₁)
    (hD₂ : IsSuperderivation (semiFreeGrading R ι₀ ι₁) d D₂)
    (h0 : ∀ i : ι₀, D₁ (evenGen i) = D₂ (evenGen i))
    (h1 : ∀ j : ι₁, D₁ (oddGen j) = D₂ (oddGen j)) : D₁ = D₂ := by
  have heven : ∀ p : MvPolynomial ι₀ R,
      D₁ (semiFreeEvenIncl R ι₀ ι₁ p) = D₂ (semiFreeEvenIncl R ι₀ ι₁ p) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r =>
      have halg : semiFreeEvenIncl R ι₀ ι₁ (MvPolynomial.C r) =
          algebraMap R (SemiFreeAlgebra R ι₀ ι₁) r := by
        rw [semiFreeEvenIncl_apply, ← MvPolynomial.algebraMap_eq,
          Algebra.TensorProduct.algebraMap_apply]
      rw [halg, hD₁.map_algebraMap r, hD₂.map_algebraMap r]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, semiFreeEvenIncl_X]
      exact superderivation_mul_of_mem hD₁ hD₂
        ⟨0, semiFreeEvenIncl_mem_zero R ι₀ ι₁ p⟩ hp (h0 i)
  have hoddVec : ∀ m : ι₁ →₀ R,
      D₁ ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m) =
        D₂ ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m) := fun m ↦ by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hm₁ hm₂ => rw [map_add, TensorProduct.tmul_add, map_add, map_add, hm₁, hm₂]
    | single j r =>
      rw [← Finsupp.smul_single_one, map_smul, TensorProduct.tmul_smul, map_smul, map_smul]
      exact congrArg (r • ·) (h1 j)
  have hext : ∀ w : ExteriorAlgebra R (ι₁ →₀ R),
      D₁ ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w) = D₂ ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w) := fun w ↦ by
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r =>
      have halg : ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] algebraMap R _ r : SemiFreeAlgebra R ι₀ ι₁) =
          algebraMap R (SemiFreeAlgebra R ι₀ ι₁) r := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one]
        rfl
      rw [halg, hD₁.map_algebraMap r, hD₂.map_algebraMap r]
    | add _ _ hw₁ hw₂ => rw [TensorProduct.tmul_add, map_add, map_add, hw₁, hw₂]
    | ι_mul w m ih =>
      have hfac : ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] (ExteriorAlgebra.ι R m * w) :
          SemiFreeAlgebra R ι₀ ι₁) =
          ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m) *
            ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hfac]
      exact superderivation_mul_of_mem hD₁ hD₂
        ⟨1, tmul_mem_semiFreeGrading R ι₀ ι₁ 1 (CliffordAlgebra.ι_mem_evenOdd_one _ m)⟩
        (hoddVec m) ih
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add _ _ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
  | tmul p w =>
    have hfac : (p ⊗ₜ[R] w : SemiFreeAlgebra R ι₀ ι₁) =
        semiFreeEvenIncl R ι₀ ι₁ p * ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w) := by
      rw [semiFreeEvenIncl_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hfac]
    exact superderivation_mul_of_mem hD₁ hD₂
      ⟨0, semiFreeEvenIncl_mem_zero R ι₀ ι₁ p⟩ (heven p) (hext w)

section OddAndEvenDeriv

private noncomputable def extEvenDerivAux {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) :
    M →ₗ[R] ExteriorAlgebra R M × ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M where
  toFun m :=
    { toFun := fun p ↦ ExteriorAlgebra.ι R (f m) * p.1 + ExteriorAlgebra.ι R m * p.2
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, mul_add]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_add]

private lemma extEvenDerivAux_sq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (m : M) (x fx : ExteriorAlgebra R M) :
    extEvenDerivAux f m (ExteriorAlgebra.ι R m * x, extEvenDerivAux f m (x, fx)) =
      (0 : QuadraticForm R M) m • fx := by
  rw [show (0 : QuadraticForm R M) m = 0 from rfl, zero_smul]
  change ExteriorAlgebra.ι R (f m) * (ExteriorAlgebra.ι R m * x) +
      ExteriorAlgebra.ι R m * (ExteriorAlgebra.ι R (f m) * x + ExteriorAlgebra.ι R m * fx) = 0
  rw [mul_add, ← mul_assoc (ExteriorAlgebra.ι R m) (ExteriorAlgebra.ι R m),
    ExteriorAlgebra.ι_sq_zero, zero_mul, add_zero, ← mul_assoc, ← mul_assoc, ← add_mul, add_comm,
    ExteriorAlgebra.ι_add_mul_swap, zero_mul]

private noncomputable def extEvenDeriv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.foldr' (0 : QuadraticForm R M) (extEvenDerivAux f) (extEvenDerivAux_sq f) 0

private lemma extEvenDeriv_algebraMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (r : R) : extEvenDeriv f (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  rw [extEvenDeriv, CliffordAlgebra.foldr'_algebraMap, smul_zero]

private lemma extEvenDeriv_ι_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (m : M) (x : ExteriorAlgebra R M) :
    extEvenDeriv f (ExteriorAlgebra.ι R m * x) =
      ExteriorAlgebra.ι R (f m) * x + ExteriorAlgebra.ι R m * extEvenDeriv f x := by
  rw [extEvenDeriv, CliffordAlgebra.foldr'_ι_mul]; rfl

private lemma extEvenDeriv_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (m : M) :
    extEvenDeriv f (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (f m) := by
  rw [← mul_one (ExteriorAlgebra.ι R m), extEvenDeriv_ι_mul,
    ← map_one (algebraMap R (ExteriorAlgebra R M)), extEvenDeriv_algebraMap, mul_zero, add_zero,
    map_one, mul_one]

private lemma extEvenDeriv_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (a b : ExteriorAlgebra R M) :
    extEvenDeriv f (a * b) = extEvenDeriv f a * b + a * extEvenDeriv f b := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
      ← Algebra.algebraMap_eq_smul_one, extEvenDeriv_algebraMap, zero_mul, zero_add,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  | add _ _ ihu ihv => simp only [add_mul, map_add, ihu, ihv]; abel
  | ι_mul _ _ ih =>
    rw [mul_assoc, extEvenDeriv_ι_mul, ih, extEvenDeriv_ι_mul, mul_add, add_mul,
      mul_assoc, mul_assoc, mul_assoc, add_assoc]

private lemma isSuperderivation_extEvenDeriv {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : M →ₗ[R] M) :
    IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) 0 (extEvenDeriv f) := by
  refine isSuperderivation_iff.mpr ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_,
    fun _ _ _ _ ↦ by rw [koszulSign_zero_left, one_smul, extEvenDeriv_mul]⟩
  rw [add_zero]
  induction x, hx using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow _ hv =>
    rcases eq_zero_or_eq_one i with rfl | rfl
    · obtain ⟨_, rfl⟩ := CliffordAlgebra.exists_algebraMap_of_mem_range_ι_pow_zero hv
      rw [extEvenDeriv_algebraMap]; exact zero_mem _
    · obtain ⟨_, rfl⟩ := CliffordAlgebra.exists_ι_of_mem_range_ι_pow_one hv
      rw [extEvenDeriv_ι]; exact CliffordAlgebra.ι_mem_evenOdd_one _ _
  | add _ _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ x hx' ih =>
    have hm {a b y} (hy : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i) :
        ExteriorAlgebra.ι R a * (ExteriorAlgebra.ι R b * y) ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i := by
      rw [show i = (1 : ZMod 2) + (1 + i) by
        rw [← add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, zero_add]]
      exact SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ a)
        (SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ b) hy)
    change extEvenDeriv f (ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * x) ∈ _
    rw [mul_assoc, extEvenDeriv_ι_mul, extEvenDeriv_ι_mul, mul_add]
    exact add_mem (hm hx') (add_mem (hm hx') (hm ih))

variable {R ι₁ : Type*} [CommRing R]

/-- General odd superderivation on `SemiFreeAlgebra R Unit ι₁` sending `evenGen () ↦ 1 ⊗ₜ ι v`
and `oddGen j ↦ φ (single j 1) • evenGen ()`, given by
`(pderiv () ⊗ mulLeft (ι v)) + (mulLeft (X ()) ⊗ contractLeft 0 φ)`. -/
noncomputable def semiFreeOddDeriv (v : ι₁ →₀ R) (φ : Module.Dual R (ι₁ →₀ R)) :
    SemiFreeAlgebra R Unit ι₁ →ₗ[R] SemiFreeAlgebra R Unit ι₁ :=
  TensorProduct.map (MvPolynomial.pderiv (R := R) ()).toLinearMap
      (LinearMap.mulLeft R (ExteriorAlgebra.ι R v)) +
    TensorProduct.map (LinearMap.mulLeft R (MvPolynomial.X ()))
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (ι₁ →₀ R))) φ)

/-- Definitional unfolding of `semiFreeOddDeriv`. -/
theorem semiFreeOddDeriv_def (v : ι₁ →₀ R) (φ : Module.Dual R (ι₁ →₀ R)) :
    semiFreeOddDeriv v φ =
      TensorProduct.map (MvPolynomial.pderiv (R := R) ()).toLinearMap
          (LinearMap.mulLeft R (ExteriorAlgebra.ι R v)) +
        TensorProduct.map (LinearMap.mulLeft R (MvPolynomial.X ()))
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (ι₁ →₀ R))) φ) := by rfl

/-- Evaluation of `semiFreeOddDeriv v φ` on a pure tensor `p ⊗ₜ w`. -/
@[simp, grind =] theorem semiFreeOddDeriv_tmul (v : ι₁ →₀ R) (φ : Module.Dual R (ι₁ →₀ R))
    (p : MvPolynomial Unit R) (w : ExteriorAlgebra R (ι₁ →₀ R)) :
    semiFreeOddDeriv v φ (p ⊗ₜ[R] w) =
      (MvPolynomial.pderiv () p) ⊗ₜ[R] (ExteriorAlgebra.ι R v * w) +
        (MvPolynomial.X () * p) ⊗ₜ[R]
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (ι₁ →₀ R))) φ w) := by rfl

/-- Evaluation of `semiFreeOddDeriv v φ` on `evenGen ()`. -/
@[simp, grind =] theorem semiFreeOddDeriv_evenGen (v : ι₁ →₀ R) (φ : Module.Dual R (ι₁ →₀ R)) :
    semiFreeOddDeriv v φ (evenGen ()) =
      (1 : MvPolynomial Unit R) ⊗ₜ[R] ExteriorAlgebra.ι R v := by
  rw [evenGen_def, semiFreeOddDeriv_tmul, MvPolynomial.pderiv_X_self, mul_one,
    (isSuperderivation_contractLeft φ).map_one, TensorProduct.tmul_zero, add_zero]

/-- Evaluation of `semiFreeOddDeriv v φ` on `oddGen j`. -/
@[simp, grind =] theorem semiFreeOddDeriv_oddGen (v : ι₁ →₀ R) (φ : Module.Dual R (ι₁ →₀ R))
    (j : ι₁) :
    semiFreeOddDeriv v φ (oddGen j) = (φ (Finsupp.single j 1)) • evenGen () := by
  rw [oddGen_def, semiFreeOddDeriv_tmul, Derivation.map_one_eq_zero, TensorProduct.zero_tmul,
    zero_add, mul_one, CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R _),
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, evenGen_def]

private lemma semiFreeGrading_induction_tmul {ι₀ : Type*} {i : ZMod 2}
    (P : SemiFreeAlgebra R ι₀ ι₁ → Prop)
    (htmul : ∀ (p : MvPolynomial ι₀ R) (w : ExteriorAlgebra R (ι₁ →₀ R)),
      w ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (ι₁ →₀ R)) i → P (p ⊗ₜ[R] w))
    (hadd : ∀ x y, P x → P y → P (x + y))
    {a : SemiFreeAlgebra R ι₀ ι₁} (ha : a ∈ semiFreeGrading R ι₀ ι₁ i) : P a := by
  obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' _ _ ha; clear ha
  induction t using TensorProduct.inductionOn with
  | tmul p w => rw [Submodule.coe_toBaseChange_tmul]; exact htmul p w.1 w.2
  | add _ _ hx hy => rw [map_add, Submodule.coe_add]; exact hadd _ _ hx hy

/-- Every `semiFreeOddDeriv v φ` is an odd (`ZMod 2`-degree `1`) superderivation on
`SemiFreeAlgebra R Unit ι₁`. -/
theorem isSuperderivation_semiFreeOddDeriv (v : ι₁ →₀ R) (φ : Module.Dual R (ι₁ →₀ R)) :
    IsSuperderivation (semiFreeGrading R Unit ι₁) 1 (semiFreeOddDeriv v φ) := by
  rw [isSuperderivation_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun k x hx ↦ ?_, fun k x hx y ↦ ?_⟩
  · refine semiFreeGrading_induction_tmul
      (fun z ↦ semiFreeOddDeriv v φ z ∈ semiFreeGrading R Unit ι₁ (k + 1))
      (fun p w hw ↦ ?_) (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb) hx
    rw [semiFreeOddDeriv_tmul]
    exact add_mem
      (tmul_mem_semiFreeGrading R Unit ι₁ _ ((isHomogeneous_one_mulLeft_ι v).map_mem hw))
      (tmul_mem_semiFreeGrading R Unit ι₁ _ ((isSuperderivation_contractLeft φ).map_mem hw))
  · refine semiFreeGrading_induction_tmul
      (fun z ↦ semiFreeOddDeriv v φ (z * y) =
        semiFreeOddDeriv v φ z * y + koszulSign 1 k • (z * semiFreeOddDeriv v φ y))
      (fun p₁ w₁ hw₁ ↦ ?_) (fun _ _ hu hv ↦ by
        rw [add_mul, map_add, hu, hv, map_add, add_mul, add_mul, smul_add]; abel) hx
    induction y using TensorProduct.inductionOn with
    | add _ _ hy₁ hy₂ =>
      rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add, mul_add, smul_add]; abel
    | tmul p₂ w₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, semiFreeOddDeriv_tmul, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, TensorProduct.add_tmul, ← mul_assoc (ExteriorAlgebra.ι R v),
        (isSuperderivation_contractLeft φ).leibniz hw₁ w₂, TensorProduct.tmul_add]
      have hcomm1 : ExteriorAlgebra.ι R v * w₁ =
          koszulSign 1 k • (w₁ * ExteriorAlgebra.ι R v) :=
        IsSuperCommutative.mul_comm_koszul (CliffordAlgebra.ι_mem_evenOdd_one _ v) hw₁
      have hpart1 : (p₁ * MvPolynomial.pderiv () p₂) ⊗ₜ[R] (ExteriorAlgebra.ι R v * w₁ * w₂) =
          koszulSign 1 k • ((p₁ ⊗ₜ[R] w₁) *
            ((MvPolynomial.pderiv () p₂) ⊗ₜ[R] (ExteriorAlgebra.ι R v * w₂))) := by
        rw [hcomm1]
        rcases Int.units_eq_one_or (koszulSign 1 k) with h | h <;>
          simp [h, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, TensorProduct.tmul_neg]
      have hpart2 : (MvPolynomial.X () * (p₁ * p₂)) ⊗ₜ[R]
            (koszulSign 1 k • (w₁ * CliffordAlgebra.contractLeft (Q := 0) φ w₂)) =
          koszulSign 1 k •
            ((p₁ ⊗ₜ[R] w₁) * ((MvPolynomial.X () * p₂) ⊗ₜ[R]
              CliffordAlgebra.contractLeft (Q := 0) φ w₂)) := by
        have hp : MvPolynomial.X () * (p₁ * p₂) = p₁ * (MvPolynomial.X () * p₂) := by ring
        rw [hp]
        rcases Int.units_eq_one_or (koszulSign 1 k) with h | h <;>
          simp [h, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_neg]
      rw [hpart1, hpart2, semiFreeOddDeriv_tmul, semiFreeOddDeriv_tmul]
      simp only [add_mul, mul_add, smul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc,
        show MvPolynomial.pderiv () p₁ * p₂ = p₂ * MvPolynomial.pderiv () p₁ by ring,
        show MvPolynomial.X () * p₁ * p₂ = MvPolynomial.X () * (p₁ * p₂) by ring]
      abel

/-- General even (`ZMod 2`-degree `0`) superderivation on `SemiFreeAlgebra R Unit ι₁` acting as
`0` on `evenGen ()` and lifting `f : (ι₁ →₀ R) →ₗ[R] (ι₁ →₀ R)` on odd generators. -/
noncomputable def semiFreeEvenOddPartDeriv (f : (ι₁ →₀ R) →ₗ[R] (ι₁ →₀ R)) :
    SemiFreeAlgebra R Unit ι₁ →ₗ[R] SemiFreeAlgebra R Unit ι₁ :=
  (extEvenDeriv f).lTensor (MvPolynomial Unit R)

private lemma semiFreeEvenOddPartDeriv_tmul (f : (ι₁ →₀ R) →ₗ[R] (ι₁ →₀ R))
    (p : MvPolynomial Unit R) (w : ExteriorAlgebra R (ι₁ →₀ R)) :
    semiFreeEvenOddPartDeriv f (p ⊗ₜ[R] w) = p ⊗ₜ[R] extEvenDeriv f w := rfl

/-- Evaluation of `semiFreeEvenOddPartDeriv f` on `evenGen ()`. -/
@[simp, grind =] theorem semiFreeEvenOddPartDeriv_evenGen (f : (ι₁ →₀ R) →ₗ[R] (ι₁ →₀ R)) :
    semiFreeEvenOddPartDeriv f (evenGen ()) = 0 := by
  rw [evenGen_def, semiFreeEvenOddPartDeriv_tmul, ← map_one (algebraMap R _),
    extEvenDeriv_algebraMap, TensorProduct.tmul_zero]

/-- Evaluation of `semiFreeEvenOddPartDeriv f` on `oddGen j`. -/
@[simp, grind =] theorem semiFreeEvenOddPartDeriv_oddGen (f : (ι₁ →₀ R) →ₗ[R] (ι₁ →₀ R))
    (j : ι₁) :
    semiFreeEvenOddPartDeriv f (oddGen j) =
      (1 : MvPolynomial Unit R) ⊗ₜ[R] ExteriorAlgebra.ι R (f (Finsupp.single j 1)) := by
  rw [oddGen_def, semiFreeEvenOddPartDeriv_tmul, extEvenDeriv_ι]

/-- Every `semiFreeEvenOddPartDeriv f` is an even (`ZMod 2`-degree `0`) superderivation on
`SemiFreeAlgebra R Unit ι₁`. -/
theorem isSuperderivation_semiFreeEvenOddPartDeriv (f : (ι₁ →₀ R) →ₗ[R] (ι₁ →₀ R)) :
    IsSuperderivation (semiFreeGrading R Unit ι₁) 0 (semiFreeEvenOddPartDeriv f) := by
  rw [isSuperderivation_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun k x hx ↦ ?_, fun k x hx y ↦ ?_⟩
  · refine semiFreeGrading_induction_tmul
      (fun z ↦ semiFreeEvenOddPartDeriv f z ∈ semiFreeGrading R Unit ι₁ (k + 0))
      (fun p w hw ↦ by
        rw [semiFreeEvenOddPartDeriv_tmul]
        exact tmul_mem_semiFreeGrading R Unit ι₁ p ((isSuperderivation_extEvenDeriv f).map_mem hw))
      (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb) hx
  · rw [koszulSign_zero_left, one_smul]
    clear hx
    induction x using TensorProduct.inductionOn with
    | add _ _ hx₁ hx₂ =>
      simp only [add_mul, map_add, hx₁, hx₂]; abel
    | tmul p₁ w₁ =>
      induction y using TensorProduct.inductionOn with
      | add _ _ hy₁ hy₂ =>
        simp only [mul_add, map_add, hy₁, hy₂]; abel
      | tmul p₂ w₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, semiFreeEvenOddPartDeriv_tmul, extEvenDeriv_mul,
          TensorProduct.tmul_add, semiFreeEvenOddPartDeriv_tmul, semiFreeEvenOddPartDeriv_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The supercommutator of `semiFreeEvenOddPartDeriv f` and `semiFreeOddDeriv v φ` equals
`semiFreeOddDeriv (f v) (-φ.comp f)`. -/
theorem supercommutator_semiFreeEvenOddPartDeriv_semiFreeOddDeriv (f : (ι₁ →₀ R) →ₗ[R] (ι₁ →₀ R))
    (v : ι₁ →₀ R) (φ : Module.Dual R (ι₁ →₀ R)) :
    supercommutator 0 1 (semiFreeEvenOddPartDeriv f) (semiFreeOddDeriv v φ) =
      semiFreeOddDeriv (f v) (-φ.comp f) := by
  refine semiFree_superderivation_ext
    ((isSuperderivation_semiFreeEvenOddPartDeriv f).supercommutator
      (isSuperderivation_semiFreeOddDeriv v φ))
    (by simpa using isSuperderivation_semiFreeOddDeriv (f v) (-φ.comp f))
    (fun () ↦ ?_) (fun j ↦ ?_)
  · rw [supercommutator_zero_left, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      semiFreeOddDeriv_evenGen, semiFreeEvenOddPartDeriv_evenGen, map_zero, sub_zero,
      semiFreeEvenOddPartDeriv_tmul, extEvenDeriv_ι, semiFreeOddDeriv_evenGen]
  · rw [supercommutator_zero_left, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      semiFreeOddDeriv_oddGen, map_smul, semiFreeEvenOddPartDeriv_evenGen, smul_zero, zero_sub,
      semiFreeEvenOddPartDeriv_oddGen, semiFreeOddDeriv_tmul, Derivation.map_one_eq_zero,
      TensorProduct.zero_tmul, zero_add, mul_one,
      CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R _), Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, semiFreeOddDeriv_oddGen, LinearMap.neg_apply, LinearMap.comp_apply,
      ← evenGen_def, neg_smul]

end OddAndEvenDeriv

end SemiFreeDeriv

/-! ### $\mathfrak{osp}(1|2M)$ generators, bracket closure, and Lie superalgebra structure -/

section OspGenerators

variable (R : Type*) [CommRing R]

/-- Even bosonic generator `σ := evenGen ()` of `SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)`. -/
noncomputable def ospSigma (M : ℕ) : SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) := evenGen ()

/-- Definitional unfolding of `ospSigma`. -/
theorem ospSigma_def (M : ℕ) : ospSigma R M = evenGen () := by rfl

/-- `ospSigma R M` lies in the even piece `0`. -/
theorem ospSigma_mem_zero (M : ℕ) :
    ospSigma R M ∈ semiFreeGrading R Unit (Fin M ⊕ Fin M) 0 := evenGen_mem_zero ()

variable {R}

/-- Odd generator `θᵢ := oddGen (Sum.inl i)` in `SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)`. -/
noncomputable def ospTheta {M : ℕ} (i : Fin M) : SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) :=
  oddGen (Sum.inl i)

/-- Definitional unfolding of `ospTheta`. -/
theorem ospTheta_def {M : ℕ} (i : Fin M) :
    ospTheta (R := R) i = oddGen (Sum.inl i) := by rfl

/-- `ospTheta i` lies in the odd piece `1`. -/
theorem ospTheta_mem_one {M : ℕ} (i : Fin M) :
    ospTheta (R := R) i ∈ semiFreeGrading R Unit (Fin M ⊕ Fin M) 1 := oddGen_mem_one (Sum.inl i)

/-- Conjugate odd generator `θ̄ᵢ := oddGen (Sum.inr i)` in `SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)`.
-/
noncomputable def ospThetaBar {M : ℕ} (i : Fin M) : SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) :=
  oddGen (Sum.inr i)

/-- Definitional unfolding of `ospThetaBar`. -/
theorem ospThetaBar_def {M : ℕ} (i : Fin M) :
    ospThetaBar (R := R) i = oddGen (Sum.inr i) := by rfl

/-- `ospThetaBar i` lies in the odd piece `1`. -/
theorem ospThetaBar_mem_one {M : ℕ} (i : Fin M) :
    ospThetaBar (R := R) i ∈ semiFreeGrading R Unit (Fin M ⊕ Fin M) 1 := oddGen_mem_one (Sum.inr i)

variable (R)

/-- The canonical $\mathrm{OSp}(1|2M)$-invariant quadratic element
`σ^2 + 2 • ∑ i, θᵢ θ̄ᵢ` in `SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)`. -/
noncomputable def ospQuadInvariant (M : ℕ) : SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) :=
  ospSigma R M ^ 2 + (2 : R) • grassmannPairSum M

/-- Definitional unfolding of `ospQuadInvariant`. -/
theorem ospQuadInvariant_def (M : ℕ) :
    ospQuadInvariant R M = ospSigma R M ^ 2 + (2 : R) • grassmannPairSum M := by rfl

/-- `ospQuadInvariant R M` lies in the even piece `0`. -/
theorem ospQuadInvariant_mem_zero (M : ℕ) :
    ospQuadInvariant R M ∈ semiFreeGrading R Unit (Fin M ⊕ Fin M) 0 :=
  add_mem
    (by simpa [sq] using SetLike.mul_mem_graded (ospSigma_mem_zero R M) (ospSigma_mem_zero R M))
    (Submodule.smul_mem _ 2 (grassmannPairSum_mem_zero M))

variable {R}

/-- Odd $\mathfrak{osp}(1|2M)$ supercharge `Q_k` sending `σ ↦ θ_k`, `θ_j ↦ 0`, `θ̄_j ↦ δ_{jk} σ`. -/
noncomputable def ospOddQ {M : ℕ} (k : Fin M) :
    SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R] SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) :=
  semiFreeOddDeriv (Finsupp.single (Sum.inl k) (1 : R)) (Finsupp.lapply (Sum.inr k))

/-- Definitional unfolding of `ospOddQ`. -/
theorem ospOddQ_def {M : ℕ} (k : Fin M) :
    ospOddQ (R := R) k =
      semiFreeOddDeriv (Finsupp.single (Sum.inl k) (1 : R)) (Finsupp.lapply (Sum.inr k)) := by rfl

/-- Conjugate odd $\mathfrak{osp}(1|2M)$ supercharge `Q̄_k` sending `σ ↦ θ̄_k`, `θ_j ↦ -δ_{jk} σ`,
`θ̄_j ↦ 0`. -/
noncomputable def ospOddQBar {M : ℕ} (k : Fin M) :
    SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R] SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) :=
  semiFreeOddDeriv (Finsupp.single (Sum.inr k) (1 : R)) (-Finsupp.lapply (Sum.inl k))

/-- Definitional unfolding of `ospOddQBar`. -/
theorem ospOddQBar_def {M : ℕ} (k : Fin M) :
    ospOddQBar (R := R) k =
      semiFreeOddDeriv (Finsupp.single (Sum.inr k) (1 : R)) (-Finsupp.lapply (Sum.inl k)) := by
  rfl

/-- `ospOddQ k` is an odd (`ZMod 2`-degree `1`) superderivation. -/
theorem isSuperderivation_ospOddQ {M : ℕ} (k : Fin M) :
    IsSuperderivation (semiFreeGrading R Unit (Fin M ⊕ Fin M)) 1 (ospOddQ (R := R) k) :=
  isSuperderivation_semiFreeOddDeriv _ _

/-- `ospOddQBar k` is an odd (`ZMod 2`-degree `1`) superderivation. -/
theorem isSuperderivation_ospOddQBar {M : ℕ} (k : Fin M) :
    IsSuperderivation (semiFreeGrading R Unit (Fin M ⊕ Fin M)) 1 (ospOddQBar (R := R) k) :=
  isSuperderivation_semiFreeOddDeriv _ _

@[simp, grind =] theorem ospOddQ_sigma {M : ℕ} (k : Fin M) :
    ospOddQ (R := R) k (ospSigma R M) = ospTheta k := by
  rw [ospOddQ_def, ospSigma_def, semiFreeOddDeriv_evenGen, ospTheta_def, oddGen_def]

@[simp, grind =] theorem ospOddQ_theta {M : ℕ} (k j : Fin M) :
    ospOddQ (R := R) k (ospTheta j) = 0 := by
  rw [ospOddQ_def, ospTheta_def, semiFreeOddDeriv_oddGen, Finsupp.lapply_apply,
    Finsupp.single_apply]
  simp

@[simp, grind =] theorem ospOddQ_thetaBar {M : ℕ} (k j : Fin M) :
    ospOddQ (R := R) k (ospThetaBar j) = if j = k then ospSigma R M else 0 := by
  rw [ospOddQ_def, ospThetaBar_def, semiFreeOddDeriv_oddGen, Finsupp.lapply_apply,
    Finsupp.single_apply, ospSigma_def]
  by_cases h : j = k
  · simp [h]
  · have h' : (Sum.inr j : Fin M ⊕ Fin M) ≠ Sum.inr k := fun heq ↦ h (Sum.inr.inj heq)
    simp [h, h']

@[simp, grind =] theorem ospOddQBar_sigma {M : ℕ} (k : Fin M) :
    ospOddQBar (R := R) k (ospSigma R M) = ospThetaBar k := by
  rw [ospOddQBar_def, ospSigma_def, semiFreeOddDeriv_evenGen, ospThetaBar_def, oddGen_def]

@[simp, grind =] theorem ospOddQBar_theta {M : ℕ} (k j : Fin M) :
    ospOddQBar (R := R) k (ospTheta j) = if j = k then -ospSigma R M else 0 := by
  rw [ospOddQBar_def, ospTheta_def, semiFreeOddDeriv_oddGen, LinearMap.neg_apply,
    Finsupp.lapply_apply, Finsupp.single_apply, ospSigma_def]
  by_cases h : j = k
  · simp [h]
  · have h' : (Sum.inl j : Fin M ⊕ Fin M) ≠ Sum.inl k := fun heq ↦ h (Sum.inl.inj heq)
    simp [h, h']

@[simp, grind =] theorem ospOddQBar_thetaBar {M : ℕ} (k j : Fin M) :
    ospOddQBar (R := R) k (ospThetaBar j) = 0 := by
  rw [ospOddQBar_def, ospThetaBar_def, semiFreeOddDeriv_oddGen, LinearMap.neg_apply,
    Finsupp.lapply_apply, Finsupp.single_apply]
  simp

/-- Action of `ospOddQ k` on `grassmannPairSum M`: `Q_k (∑ i, θᵢ θ̄ᵢ) = -(σ * θ_k)`. -/
@[simp, grind =] theorem ospOddQ_grassmannPairSum {M : ℕ} (k : Fin M) :
    ospOddQ (R := R) k (grassmannPairSum M) = -(ospSigma R M * ospTheta k) := by
  rw [grassmannPairSum_def, map_sum]
  rw [Finset.sum_eq_single k]
  · change ospOddQ (R := R) k (ospTheta k * ospThetaBar k) = _
    rw [(isSuperderivation_ospOddQ (R := R) k).leibniz (ospTheta_mem_one (R := R) k),
      ospOddQ_theta, zero_mul, zero_add, ospOddQ_thetaBar,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      koszulSign_one_one, Units.neg_smul, one_smul,
      commute_of_mem_zero (ospSigma_mem_zero R M) (ospTheta k)]
  · intro j _ hjk
    change ospOddQ (R := R) k (ospTheta j * ospThetaBar j) = 0
    rw [(isSuperderivation_ospOddQ (R := R) k).leibniz (ospTheta_mem_one (R := R) j),
      ospOddQ_theta, zero_mul, zero_add, ospOddQ_thetaBar,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hjk h)), mul_zero, smul_zero]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Action of `ospOddQBar k` on `grassmannPairSum M`: `Q̄_k (∑ i, θᵢ θ̄ᵢ) = -(σ * θ̄_k)`. -/
@[simp, grind =] theorem ospOddQBar_grassmannPairSum {M : ℕ} (k : Fin M) :
    ospOddQBar (R := R) k (grassmannPairSum M) = -(ospSigma R M * ospThetaBar k) := by
  rw [grassmannPairSum_def, map_sum]
  rw [Finset.sum_eq_single k]
  · change ospOddQBar (R := R) k (ospTheta k * ospThetaBar k) = _
    rw [(isSuperderivation_ospOddQBar (R := R) k).leibniz (ospTheta_mem_one (R := R) k),
      ospOddQBar_theta, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), ospOddQBar_thetaBar,
      mul_zero, smul_zero, add_zero, neg_mul,
      commute_of_mem_zero (ospSigma_mem_zero R M) (ospThetaBar k)]
  · intro j _ hjk
    change ospOddQBar (R := R) k (ospTheta j * ospThetaBar j) = 0
    rw [(isSuperderivation_ospOddQBar (R := R) k).leibniz (ospTheta_mem_one (R := R) j),
      ospOddQBar_theta, ite_eq_right_iff.mpr (fun h ↦ False.elim (hjk h)), zero_mul, zero_add,
      ospOddQBar_thetaBar, mul_zero, smul_zero]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Every odd supercharge `ospOddQ k` annihilates `ospQuadInvariant R M`. -/
@[simp, grind =] theorem ospOddQ_ospQuadInvariant {M : ℕ} (k : Fin M) :
    ospOddQ (R := R) k (ospQuadInvariant R M) = 0 := by
  rw [ospQuadInvariant_def, map_add, sq,
    (isSuperderivation_ospOddQ (R := R) k).leibniz (ospSigma_mem_zero R M), koszulSign_zero_right,
    one_smul, ospOddQ_sigma, (commute_of_mem_zero (ospSigma_mem_zero R M) (ospTheta k)).symm.eq,
    ← two_smul R, map_smul, ospOddQ_grassmannPairSum, smul_neg, add_neg_cancel]

/-- Every conjugate odd supercharge `ospOddQBar k` annihilates `ospQuadInvariant R M`. -/
@[simp, grind =] theorem ospOddQBar_ospQuadInvariant {M : ℕ} (k : Fin M) :
    ospOddQBar (R := R) k (ospQuadInvariant R M) = 0 := by
  rw [ospQuadInvariant_def, map_add, sq,
    (isSuperderivation_ospOddQBar (R := R) k).leibniz (ospSigma_mem_zero R M),
    koszulSign_zero_right, one_smul, ospOddQBar_sigma,
    (commute_of_mem_zero (ospSigma_mem_zero R M) (ospThetaBar k)).symm.eq, ← two_smul R, map_smul,
    ospOddQBar_grassmannPairSum, smul_neg, add_neg_cancel]

private noncomputable def spEndoA {M : ℕ} (k l : Fin M) :
    (Fin M ⊕ Fin M →₀ R) →ₗ[R] (Fin M ⊕ Fin M →₀ R) :=
  (Finsupp.lsingle (Sum.inr l)).comp (Finsupp.lapply (Sum.inr k)) -
    (Finsupp.lsingle (Sum.inl k)).comp (Finsupp.lapply (Sum.inl l))

private noncomputable def spEndoB {M : ℕ} (k l : Fin M) :
    (Fin M ⊕ Fin M →₀ R) →ₗ[R] (Fin M ⊕ Fin M →₀ R) :=
  (Finsupp.lsingle (Sum.inl k)).comp (Finsupp.lapply (Sum.inr l)) +
    (Finsupp.lsingle (Sum.inl l)).comp (Finsupp.lapply (Sum.inr k))

private noncomputable def spEndoC {M : ℕ} (k l : Fin M) :
    (Fin M ⊕ Fin M →₀ R) →ₗ[R] (Fin M ⊕ Fin M →₀ R) :=
  -((Finsupp.lsingle (Sum.inr k)).comp (Finsupp.lapply (Sum.inl l)) +
    (Finsupp.lsingle (Sum.inr l)).comp (Finsupp.lapply (Sum.inl k)))

/-- Even $\mathfrak{sp}(2M)$ root/Cartan superderivation `[Q_k, Q̄_l]_s`: fixes `σ`, maps
`θ_l ↦ -θ_k` and `θ̄_k ↦ θ̄_l`. -/
noncomputable def ospSympA {M : ℕ} (k l : Fin M) :
    SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R] SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) :=
  semiFreeEvenOddPartDeriv
    ((Finsupp.lsingle (Sum.inr l)).comp (Finsupp.lapply (Sum.inr k)) -
      (Finsupp.lsingle (Sum.inl k)).comp (Finsupp.lapply (Sum.inl l)))

/-- Definitional unfolding of `ospSympA`. -/
theorem ospSympA_def {M : ℕ} (k l : Fin M) :
    ospSympA (R := R) k l = semiFreeEvenOddPartDeriv
      ((Finsupp.lsingle (R := R) (Sum.inr l)).comp (Finsupp.lapply (Sum.inr k)) -
        (Finsupp.lsingle (R := R) (Sum.inl k)).comp (Finsupp.lapply (Sum.inl l))) := by rfl

/-- Even $\mathfrak{sp}(2M)$ superderivation `[Q_k, Q_l]_s`: fixes `σ`, kills `θ_j`, and maps
`θ̄_l ↦ θ_k` (symmetrized in `k, l`). -/
noncomputable def ospSympB {M : ℕ} (k l : Fin M) :
    SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R] SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) :=
  semiFreeEvenOddPartDeriv
    ((Finsupp.lsingle (Sum.inl k)).comp (Finsupp.lapply (Sum.inr l)) +
      (Finsupp.lsingle (Sum.inl l)).comp (Finsupp.lapply (Sum.inr k)))

/-- Definitional unfolding of `ospSympB`. -/
theorem ospSympB_def {M : ℕ} (k l : Fin M) :
    ospSympB (R := R) k l = semiFreeEvenOddPartDeriv
      ((Finsupp.lsingle (R := R) (Sum.inl k)).comp (Finsupp.lapply (Sum.inr l)) +
        (Finsupp.lsingle (R := R) (Sum.inl l)).comp (Finsupp.lapply (Sum.inr k))) := by rfl

/-- Even $\mathfrak{sp}(2M)$ superderivation `[Q̄_k, Q̄_l]_s`: fixes `σ`, kills `θ̄_j`, and maps
`θ_l ↦ -θ̄_k` (symmetrized in `k, l`). -/
noncomputable def ospSympC {M : ℕ} (k l : Fin M) :
    SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R] SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) :=
  semiFreeEvenOddPartDeriv
    (-((Finsupp.lsingle (Sum.inr k)).comp (Finsupp.lapply (Sum.inl l)) +
      (Finsupp.lsingle (Sum.inr l)).comp (Finsupp.lapply (Sum.inl k))))

/-- Definitional unfolding of `ospSympC`. -/
theorem ospSympC_def {M : ℕ} (k l : Fin M) :
    ospSympC (R := R) k l = semiFreeEvenOddPartDeriv
      (-(((Finsupp.lsingle (Sum.inr k)).comp (Finsupp.lapply (Sum.inl l)) +
        (Finsupp.lsingle (Sum.inr l)).comp (Finsupp.lapply (Sum.inl k))) :
          (Fin M ⊕ Fin M →₀ R) →ₗ[R] (Fin M ⊕ Fin M →₀ R))) := by rfl

private lemma ospSympA_eq {M : ℕ} (k l : Fin M) :
    ospSympA (R := R) k l = semiFreeEvenOddPartDeriv (spEndoA k l) := rfl

private lemma ospSympB_eq {M : ℕ} (k l : Fin M) :
    ospSympB (R := R) k l = semiFreeEvenOddPartDeriv (spEndoB k l) := rfl

private lemma ospSympC_eq {M : ℕ} (k l : Fin M) :
    ospSympC (R := R) k l = semiFreeEvenOddPartDeriv (spEndoC k l) := rfl

/-- `ospSympA k l` is an even (`ZMod 2`-degree `0`) superderivation. -/
theorem isSuperderivation_ospSympA {M : ℕ} (k l : Fin M) :
    IsSuperderivation (semiFreeGrading R Unit (Fin M ⊕ Fin M)) 0 (ospSympA (R := R) k l) :=
  isSuperderivation_semiFreeEvenOddPartDeriv _

/-- `ospSympB k l` is an even (`ZMod 2`-degree `0`) superderivation. -/
theorem isSuperderivation_ospSympB {M : ℕ} (k l : Fin M) :
    IsSuperderivation (semiFreeGrading R Unit (Fin M ⊕ Fin M)) 0 (ospSympB (R := R) k l) :=
  isSuperderivation_semiFreeEvenOddPartDeriv _

/-- `ospSympC k l` is an even (`ZMod 2`-degree `0`) superderivation. -/
theorem isSuperderivation_ospSympC {M : ℕ} (k l : Fin M) :
    IsSuperderivation (semiFreeGrading R Unit (Fin M ⊕ Fin M)) 0 (ospSympC (R := R) k l) :=
  isSuperderivation_semiFreeEvenOddPartDeriv _

/-- Anticommutator relation `[Q_k, Q̄_l]_s = ospSympA k l`. -/
theorem supercommutator_ospOddQ_ospOddQBar {M : ℕ} (k l : Fin M) :
    supercommutator 1 1 (ospOddQ (R := R) k) (ospOddQBar l) = ospSympA k l := by
  refine semiFree_superderivation_ext
    (by rw [show (0 : ZMod 2) = 1 + 1 by decide]
        exact (isSuperderivation_ospOddQ (R := R) k).supercommutator
          (isSuperderivation_ospOddQBar (R := R) l))
    (isSuperderivation_ospSympA k l) (fun () ↦ ?_) (fun j ↦ ?_)
  · rw [supercommutator_one_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    change ospOddQ (R := R) k (ospOddQBar l (ospSigma R M)) +
        ospOddQBar (R := R) l (ospOddQ k (ospSigma R M)) = ospSympA k l (ospSigma R M)
    rw [ospOddQBar_sigma, ospOddQ_sigma, ospOddQ_thetaBar, ospOddQBar_theta, ospSympA_eq,
      ospSigma_def, semiFreeEvenOddPartDeriv_evenGen]
    rcases eq_or_ne k l with rfl | hkl
    · simp
    · simp [hkl, hkl.symm]
  · rcases j with j | j
    · rw [supercommutator_one_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      change ospOddQ (R := R) k (ospOddQBar l (ospTheta j)) +
          ospOddQBar (R := R) l (ospOddQ k (ospTheta j)) = ospSympA k l (ospTheta j)
      rw [ospOddQ_theta, map_zero, add_zero, ospOddQBar_theta, ospSympA_eq, ospTheta_def,
        semiFreeEvenOddPartDeriv_oddGen]
      split_ifs with h
      · subst h
        rw [map_neg, ospOddQ_sigma, spEndoA, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lapply_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, ite_eq_right_iff.mpr (by simp), map_zero, zero_sub, map_neg,
          Finsupp.lsingle_apply, TensorProduct.tmul_neg, ospTheta_def, oddGen_def]
      · rw [map_zero]; simp [spEndoA, h]
    · rw [supercommutator_one_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      change ospOddQ (R := R) k (ospOddQBar l (ospThetaBar j)) +
          ospOddQBar (R := R) l (ospOddQ k (ospThetaBar j)) = ospSympA k l (ospThetaBar j)
      rw [ospOddQBar_thetaBar, map_zero, zero_add, ospOddQ_thetaBar, ospSympA_eq, ospThetaBar_def,
        semiFreeEvenOddPartDeriv_oddGen]
      split_ifs with h
      · subst h
        rw [ospOddQBar_sigma, spEndoA, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lapply_apply, Finsupp.single_eq_same,
          Finsupp.single_apply, ite_eq_right_iff.mpr (by simp), map_zero, sub_zero,
          Finsupp.lsingle_apply, ospThetaBar_def, oddGen_def]
      · rw [map_zero]; simp [spEndoA, h]

/-- Anticommutator relation `[Q_k, Q_l]_s = ospSympB k l`. -/
theorem supercommutator_ospOddQ_ospOddQ {M : ℕ} (k l : Fin M) :
    supercommutator 1 1 (ospOddQ (R := R) k) (ospOddQ l) = ospSympB k l := by
  refine semiFree_superderivation_ext
    (by rw [show (0 : ZMod 2) = 1 + 1 by decide]
        exact (isSuperderivation_ospOddQ (R := R) k).supercommutator
          (isSuperderivation_ospOddQ (R := R) l))
    (isSuperderivation_ospSympB k l) (fun () ↦ ?_) (fun j ↦ ?_)
  · rw [supercommutator_one_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    change ospOddQ (R := R) k (ospOddQ l (ospSigma R M)) +
        ospOddQ (R := R) l (ospOddQ k (ospSigma R M)) = ospSympB k l (ospSigma R M)
    rw [ospOddQ_sigma, ospOddQ_sigma, ospOddQ_theta, ospOddQ_theta, add_zero, ospSympB_eq,
      ospSigma_def, semiFreeEvenOddPartDeriv_evenGen]
  · rcases j with j | j
    · rw [supercommutator_one_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      change ospOddQ (R := R) k (ospOddQ l (ospTheta j)) +
          ospOddQ (R := R) l (ospOddQ k (ospTheta j)) = ospSympB k l (ospTheta j)
      rw [ospOddQ_theta, ospOddQ_theta, map_zero, map_zero, add_zero, ospSympB_eq, ospTheta_def,
        semiFreeEvenOddPartDeriv_oddGen]
      simp [spEndoB]
    · rw [supercommutator_one_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      change ospOddQ (R := R) k (ospOddQ l (ospThetaBar j)) +
          ospOddQ (R := R) l (ospOddQ k (ospThetaBar j)) = ospSympB k l (ospThetaBar j)
      rw [ospOddQ_thetaBar, ospOddQ_thetaBar, ospSympB_eq, ospThetaBar_def,
        semiFreeEvenOddPartDeriv_oddGen, spEndoB, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply,
        Finsupp.lsingle_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hjl : j = l <;> by_cases hjk : j = k
      · subst hjl; subst hjk
        simp [ospOddQ_sigma, ospTheta_def, oddGen_def, map_add, TensorProduct.tmul_add]
      · subst hjl; simp [hjk, ospOddQ_sigma, ospTheta_def, oddGen_def]
      · subst hjk; simp [hjl, ospOddQ_sigma, ospTheta_def, oddGen_def]
      · simp [hjl, hjk]

/-- Anticommutator relation `[Q̄_k, Q̄_l]_s = ospSympC k l`. -/
theorem supercommutator_ospOddQBar_ospOddQBar {M : ℕ} (k l : Fin M) :
    supercommutator 1 1 (ospOddQBar (R := R) k) (ospOddQBar l) = ospSympC k l := by
  refine semiFree_superderivation_ext
    (by rw [show (0 : ZMod 2) = 1 + 1 by decide]
        exact (isSuperderivation_ospOddQBar (R := R) k).supercommutator
          (isSuperderivation_ospOddQBar (R := R) l))
    (isSuperderivation_ospSympC k l) (fun () ↦ ?_) (fun j ↦ ?_)
  · rw [supercommutator_one_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    change ospOddQBar (R := R) k (ospOddQBar l (ospSigma R M)) +
        ospOddQBar (R := R) l (ospOddQBar k (ospSigma R M)) = ospSympC k l (ospSigma R M)
    rw [ospOddQBar_sigma, ospOddQBar_sigma, ospOddQBar_thetaBar, ospOddQBar_thetaBar, add_zero,
      ospSympC_eq, ospSigma_def, semiFreeEvenOddPartDeriv_evenGen]
  · rcases j with j | j
    · rw [supercommutator_one_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      change ospOddQBar (R := R) k (ospOddQBar l (ospTheta j)) +
          ospOddQBar (R := R) l (ospOddQBar k (ospTheta j)) = ospSympC k l (ospTheta j)
      rw [ospOddQBar_theta, ospOddQBar_theta, ospSympC_eq, ospTheta_def,
        semiFreeEvenOddPartDeriv_oddGen, spEndoC, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lapply_apply,
        Finsupp.lsingle_apply, Finsupp.lsingle_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hjl : j = l <;> by_cases hjk : j = k
      · subst hjl; subst hjk
        simp [map_neg, ospOddQBar_sigma, ospThetaBar_def, oddGen_def, map_add,
          TensorProduct.tmul_add, TensorProduct.tmul_neg]
      · subst hjl
        simp [hjk, map_neg, ospOddQBar_sigma, ospThetaBar_def, oddGen_def, TensorProduct.tmul_neg]
      · subst hjk
        simp [hjl, map_neg, ospOddQBar_sigma, ospThetaBar_def, oddGen_def, TensorProduct.tmul_neg]
      · simp [hjl, hjk]
    · rw [supercommutator_one_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      change ospOddQBar (R := R) k (ospOddQBar l (ospThetaBar j)) +
          ospOddQBar (R := R) l (ospOddQBar k (ospThetaBar j)) = ospSympC k l (ospThetaBar j)
      rw [ospOddQBar_thetaBar, ospOddQBar_thetaBar, map_zero, map_zero, add_zero, ospSympC_eq,
        ospThetaBar_def, semiFreeEvenOddPartDeriv_oddGen]
      simp [spEndoC]

private lemma supercommutator_one_one_apply_of_mem_zero {A : Type*} [Ring A] [Module R A]
    {D₁ D₂ : A →ₗ[R] A} (x : A) (h1 : D₁ x = 0) (h2 : D₂ x = 0) :
    supercommutator 1 1 D₁ D₂ x = 0 := by
  rw [supercommutator_one_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    h1, h2, map_zero, map_zero, add_zero]

/-- Every even symplectic generator `ospSympA`, `ospSympB`, `ospSympC` annihilates
`ospSigma R M`. -/
theorem ospSymp_sigma {M : ℕ} (k l : Fin M) :
    ospSympA (R := R) k l (ospSigma R M) = 0 ∧
      ospSympB (R := R) k l (ospSigma R M) = 0 ∧
      ospSympC (R := R) k l (ospSigma R M) = 0 :=
  ⟨by rw [ospSympA_eq, ospSigma_def, semiFreeEvenOddPartDeriv_evenGen],
   by rw [ospSympB_eq, ospSigma_def, semiFreeEvenOddPartDeriv_evenGen],
   by rw [ospSympC_eq, ospSigma_def, semiFreeEvenOddPartDeriv_evenGen]⟩

/-- Every even symplectic generator `ospSympA`, `ospSympB`, `ospSympC` annihilates
`ospQuadInvariant R M`. -/
theorem ospSymp_ospQuadInvariant {M : ℕ} (k l : Fin M) :
    ospSympA (R := R) k l (ospQuadInvariant R M) = 0 ∧
      ospSympB (R := R) k l (ospQuadInvariant R M) = 0 ∧
      ospSympC (R := R) k l (ospQuadInvariant R M) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← supercommutator_ospOddQ_ospOddQBar]
    exact supercommutator_one_one_apply_of_mem_zero (ospQuadInvariant R M)
      (ospOddQ_ospQuadInvariant (R := R) k) (ospOddQBar_ospQuadInvariant (R := R) l)
  · rw [← supercommutator_ospOddQ_ospOddQ]
    exact supercommutator_one_one_apply_of_mem_zero (ospQuadInvariant R M)
      (ospOddQ_ospQuadInvariant (R := R) k) (ospOddQ_ospQuadInvariant (R := R) l)
  · rw [← supercommutator_ospOddQBar_ospOddQBar]
    exact supercommutator_one_one_apply_of_mem_zero (ospQuadInvariant R M)
      (ospOddQBar_ospQuadInvariant (R := R) k) (ospOddQBar_ospQuadInvariant (R := R) l)

/-- Brackets of `ospSympA`, `ospSympB`, `ospSympC` with `ospOddQ` and `ospOddQBar`. -/
theorem supercommutator_ospSymp_odd {M : ℕ} (k l m : Fin M) :
    supercommutator 0 1 (ospSympA (R := R) k l) (ospOddQ m) =
        (if l = m then -ospOddQ k else 0) ∧
      supercommutator 0 1 (ospSympA (R := R) k l) (ospOddQBar m) =
        (if k = m then ospOddQBar l else 0) ∧
      supercommutator 0 1 (ospSympB (R := R) k l) (ospOddQ m) = 0 ∧
      supercommutator 0 1 (ospSympB (R := R) k l) (ospOddQBar m) =
        (if l = m then ospOddQ k else 0) + (if k = m then ospOddQ l else 0) ∧
      supercommutator 0 1 (ospSympC (R := R) k l) (ospOddQ m) =
        -((if l = m then ospOddQBar k else 0) + (if k = m then ospOddQBar l else 0)) ∧
      supercommutator 0 1 (ospSympC (R := R) k l) (ospOddQBar m) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ospSympA_eq, ospOddQ_def, supercommutator_semiFreeEvenOddPartDeriv_semiFreeOddDeriv]
    split_ifs with hlm
    · subst hlm
      have hv : spEndoA k l (Finsupp.single (Sum.inl l) (1 : R)) =
          -(Finsupp.single (Sum.inl k) (1 : R)) := by
        ext x; rcases x with x | x <;> simp [spEndoA]
      have hphi : -(Finsupp.lapply (Sum.inr l) : Module.Dual R _).comp (spEndoA k l) =
          -(Finsupp.lapply (Sum.inr k)) := by
        ext j; rcases j with j | j <;> simp [spEndoA]
      rw [hv, hphi]
      refine LinearMap.ext fun x ↦ ?_
      induction x using TensorProduct.inductionOn with
      | add _ _ hx hy => rw [map_add, map_add, hx, hy]
      | tmul p w =>
        simp [ospOddQ_def, semiFreeOddDeriv_tmul, map_neg, TensorProduct.tmul_neg]; abel
    · have hv : spEndoA k l (Finsupp.single (Sum.inl m) (1 : R)) = 0 := by
        ext x; rcases x with x | x <;> simp [spEndoA, Ne.symm hlm]
      have hphi : -(Finsupp.lapply (Sum.inr m) : Module.Dual R _).comp (spEndoA k l) = 0 := by
        ext j; rcases j with j | j <;> simp [spEndoA, hlm]
      rw [hv, hphi]
      refine LinearMap.ext fun x ↦ ?_
      induction x using TensorProduct.inductionOn with
      | add _ _ hx hy => simp [map_add, hx, hy]
      | tmul p w => simp
  · rw [ospSympA_eq, ospOddQBar_def, supercommutator_semiFreeEvenOddPartDeriv_semiFreeOddDeriv]
    split_ifs with hkm
    · subst hkm
      have hv : spEndoA k l (Finsupp.single (Sum.inr k) (1 : R)) =
          Finsupp.single (Sum.inr l) (1 : R) := by
        ext x; rcases x with x | x <;> simp [spEndoA]
      have hphi : -((-Finsupp.lapply (Sum.inl k) : Module.Dual R _).comp (spEndoA k l)) =
          -Finsupp.lapply (Sum.inl l) := by
        ext j; rcases j with j | j <;> simp [spEndoA]
      rw [hv, hphi]; rfl
    · have hv : spEndoA k l (Finsupp.single (Sum.inr m) (1 : R)) = 0 := by
        ext x; rcases x with x | x <;> simp [spEndoA, hkm]
      have hphi : -((-Finsupp.lapply (Sum.inl m) : Module.Dual R _).comp (spEndoA k l)) = 0 := by
        ext j; rcases j with j | j <;> simp [spEndoA, Ne.symm hkm]
      rw [hv, hphi]
      refine LinearMap.ext fun x ↦ ?_
      induction x using TensorProduct.inductionOn with
      | add _ _ hx hy => simp [map_add, hx, hy]
      | tmul p w => simp
  · rw [ospSympB_eq, ospOddQ_def, supercommutator_semiFreeEvenOddPartDeriv_semiFreeOddDeriv]
    have hv : spEndoB k l (Finsupp.single (Sum.inl m) (1 : R)) = 0 := by
      ext x; rcases x with x | x <;> simp [spEndoB]
    have hphi : -(Finsupp.lapply (Sum.inr m) : Module.Dual R _).comp (spEndoB k l) = 0 := by
      ext j; rcases j with j | j <;> simp [spEndoB]
    rw [hv, hphi]
    refine LinearMap.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => simp [map_add, hx, hy]
    | tmul p w => simp
  · rw [ospSympB_eq, ospOddQBar_def, supercommutator_semiFreeEvenOddPartDeriv_semiFreeOddDeriv]
    have hv : spEndoB k l (Finsupp.single (Sum.inr m) (1 : R)) =
        (if l = m then Finsupp.single (Sum.inl k) (1 : R) else 0) +
        (if k = m then Finsupp.single (Sum.inl l) (1 : R) else 0) := by
      ext x; rcases x with x | x <;> by_cases hlm : l = m <;> by_cases hkm : k = m <;>
        simp [spEndoB, Finsupp.single_apply, hlm, Ne.symm, hkm]
    have hphi : -((-Finsupp.lapply (Sum.inl m) : Module.Dual R _).comp (spEndoB k l)) =
        (if l = m then Finsupp.lapply (Sum.inr k) else 0) +
        (if k = m then Finsupp.lapply (Sum.inr l) else 0) := by
      ext j; rcases j with j | j <;> by_cases hlm : l = m <;> by_cases hkm : k = m <;>
        simp [spEndoB, Finsupp.single_apply, hlm, hkm]
    rw [hv, hphi]
    refine LinearMap.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul p w =>
      by_cases hlm : l = m <;> by_cases hkm : k = m
      · simp only [hlm, hkm, ↓reduceIte, LinearMap.add_apply, ospOddQ_def, semiFreeOddDeriv_tmul,
          map_add, add_mul, TensorProduct.tmul_add]
        abel
      · simp [hlm, hkm, semiFreeOddDeriv_tmul, ospOddQ_def]
      · simp [hlm, hkm, semiFreeOddDeriv_tmul, ospOddQ_def]
      · simp [hlm, hkm]
  · rw [ospSympC_eq, ospOddQ_def, supercommutator_semiFreeEvenOddPartDeriv_semiFreeOddDeriv]
    have hv : spEndoC k l (Finsupp.single (Sum.inl m) (1 : R)) =
        -((if l = m then Finsupp.single (Sum.inr k) (1 : R) else 0) +
          (if k = m then Finsupp.single (Sum.inr l) (1 : R) else 0)) := by
      ext x; rcases x with x | x <;> by_cases hlm : l = m <;> by_cases hkm : k = m <;>
        simp [spEndoC, Finsupp.single_apply, hlm, hkm]
    have hphi : -(Finsupp.lapply (Sum.inr m) : Module.Dual R _).comp (spEndoC k l) =
        -((if l = m then -Finsupp.lapply (Sum.inl k) else 0) +
          (if k = m then -Finsupp.lapply (Sum.inl l) else 0)) := by
      ext j; rcases j with j | j <;> by_cases hlm : l = m <;> by_cases hkm : k = m <;>
        simp [spEndoC, Finsupp.single_apply, hlm, hkm]
    rw [hv, hphi]
    refine LinearMap.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply, hx, hy]
    | tmul p w =>
      by_cases hlm : l = m <;> by_cases hkm : k = m
      · simp only [hlm, hkm, ↓reduceIte, ospOddQBar_def, semiFreeOddDeriv_tmul, LinearMap.neg_apply,
          LinearMap.add_apply, map_neg, map_add, neg_add, neg_neg, add_mul, neg_mul,
          TensorProduct.tmul_add, TensorProduct.tmul_neg]
        abel
      · simp [hlm, hkm, semiFreeOddDeriv_tmul, ospOddQBar_def, TensorProduct.tmul_neg]; abel
      · simp [hlm, hkm, semiFreeOddDeriv_tmul, ospOddQBar_def, TensorProduct.tmul_neg]; abel
      · simp [hlm, hkm]
  · rw [ospSympC_eq, ospOddQBar_def, supercommutator_semiFreeEvenOddPartDeriv_semiFreeOddDeriv]
    have hv : spEndoC k l (Finsupp.single (Sum.inr m) (1 : R)) = 0 := by
      ext x; rcases x with x | x <;> simp [spEndoC]
    have hphi : -((-Finsupp.lapply (Sum.inl m) : Module.Dual R _).comp (spEndoC k l)) = 0 := by
      ext j; rcases j with j | j <;> simp [spEndoC]
    rw [hv, hphi]
    refine LinearMap.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => simp [map_add, hx, hy]
    | tmul p w => simp

section OspSubalgebra

variable (R)

private noncomputable abbrev S_alg (M : ℕ) := SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)

private noncomputable abbrev S_end_grad (M : ℕ) :=
  TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
    (semiFreeGrading R Unit (Fin M ⊕ Fin M)) (semiFreeGrading R Unit (Fin M ⊕ Fin M))

/-- The even symplectic Lie subalgebra $\mathfrak{sp}(2M)$ inside `End_R(S_M)` spanned by
`ospSympA`, `ospSympB`, and `ospSympC`. -/
noncomputable def ospEvenSubmodule (M : ℕ) :
    Submodule R (SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R]
      SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)) :=
  Submodule.span R
    ({D | ∃ k l : Fin M, D = ospSympA k l ∨ D = ospSympB k l ∨ D = ospSympC k l})

/-- Definitional unfolding of `ospEvenSubmodule`. -/
theorem ospEvenSubmodule_def (M : ℕ) :
    ospEvenSubmodule R M = Submodule.span R
      ({D | ∃ k l : Fin M, D = ospSympA k l ∨ D = ospSympB k l ∨ D = ospSympC k l}) := by rfl

/-- The odd part of $\mathfrak{osp}(1|2M)$ inside `End_R(S_M)` spanned by `ospOddQ` and
`ospOddQBar`. -/
noncomputable def ospOddSubmodule (M : ℕ) :
    Submodule R (SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R]
      SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)) :=
  Submodule.span R ({D | ∃ k : Fin M, D = ospOddQ k ∨ D = ospOddQBar k})

/-- Definitional unfolding of `ospOddSubmodule`. -/
theorem ospOddSubmodule_def (M : ℕ) :
    ospOddSubmodule R M =
      Submodule.span R ({D | ∃ k : Fin M, D = ospOddQ k ∨ D = ospOddQBar k}) := by rfl

/-- The orthosymplectic Lie superalgebra submodule
$\mathfrak{osp}(1|2M) \le \mathrm{End}_R(S_M)$. -/
noncomputable def ospSubmodule (M : ℕ) :
    Submodule R (SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R]
      SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)) :=
  ospEvenSubmodule R M ⊔ ospOddSubmodule R M

/-- Definitional unfolding of `ospSubmodule`. -/
theorem ospSubmodule_def (M : ℕ) :
    ospSubmodule R M = ospEvenSubmodule R M ⊔ ospOddSubmodule R M := by rfl

private lemma ospEvenSubmodule_le_homogeneous (M : ℕ) :
    ospEvenSubmodule R M ≤ S_end_grad R M 0 := by
  rw [ospEvenSubmodule_def, Submodule.span_le]
  rintro D ⟨k, l, rfl | rfl | rfl⟩
  · exact TauCeti.LinearMap.mem_homogeneousSubmodule.mpr
      (isSuperderivation_ospSympA k l).isHomogeneous
  · exact TauCeti.LinearMap.mem_homogeneousSubmodule.mpr
      (isSuperderivation_ospSympB k l).isHomogeneous
  · exact TauCeti.LinearMap.mem_homogeneousSubmodule.mpr
      (isSuperderivation_ospSympC k l).isHomogeneous

private lemma ospOddSubmodule_le_homogeneous (M : ℕ) :
    ospOddSubmodule R M ≤ S_end_grad R M 1 := by
  rw [ospOddSubmodule_def, Submodule.span_le]
  rintro D ⟨k, rfl | rfl⟩
  · exact TauCeti.LinearMap.mem_homogeneousSubmodule.mpr
      (isSuperderivation_ospOddQ k).isHomogeneous
  · exact TauCeti.LinearMap.mem_homogeneousSubmodule.mpr
      (isSuperderivation_ospOddQBar k).isHomogeneous

/-- Every element of `ospSubmodule R M` is a linear combination of superderivations of `S_M`, and
`ospSubmodule R M` is a graded submodule of the homogeneous endomorphism algebra. -/
theorem isGradedSubmodule_ospSubmodule (M : ℕ) :
    IsGradedSubmodule
      (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
        (semiFreeGrading R Unit (Fin M ⊕ Fin M))
        (semiFreeGrading R Unit (Fin M ⊕ Fin M)))
      (ospSubmodule R M) := by
  intro i x hx
  rw [ospSubmodule_def, Submodule.mem_sup] at hx
  obtain ⟨e, he, o, ho, rfl⟩ := hx
  have he0 := ospEvenSubmodule_le_homogeneous R M he
  have ho1 := ospOddSubmodule_le_homogeneous R M ho
  rw [map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same _ he0, proj_of_mem_ne _ ho1 (by decide), add_zero]
    exact Submodule.mem_sup_left he
  · rw [proj_of_mem_ne _ he0 (by decide), proj_of_mem_same _ ho1, zero_add]
    exact Submodule.mem_sup_right ho

private lemma ospOdd_supercommutator_mem {M : ℕ} {D₁ D₂ : S_alg R M →ₗ[R] S_alg R M}
    (h1 : D₁ ∈ ospOddSubmodule R M) (h2 : D₂ ∈ ospOddSubmodule R M) :
    supercommutator 1 1 D₁ D₂ ∈ ospEvenSubmodule R M := by
  rw [ospOddSubmodule_def] at h1 h2
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [supercommutator_add_left]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [supercommutator_smul_left]; exact Submodule.smul_mem _ r ha) h1
  rintro _ ⟨k, rfl | rfl⟩
  · refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [supercommutator_add_right]; exact add_mem ha hb)
      (fun r _ _ ha ↦ by rw [supercommutator_smul_right]; exact Submodule.smul_mem _ r ha) h2
    rintro _ ⟨l, rfl | rfl⟩
    · rw [supercommutator_ospOddQ_ospOddQ]; exact Submodule.subset_span ⟨k, l, Or.inr (Or.inl rfl)⟩
    · rw [supercommutator_ospOddQ_ospOddQBar]; exact Submodule.subset_span ⟨k, l, Or.inl rfl⟩
  · refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [supercommutator_add_right]; exact add_mem ha hb)
      (fun r _ _ ha ↦ by rw [supercommutator_smul_right]; exact Submodule.smul_mem _ r ha) h2
    rintro _ ⟨l, rfl | rfl⟩
    · rw [supercommutator_skew, supercommutator_ospOddQ_ospOddQBar, koszulSign_one_one,
        Units.neg_smul, one_smul, neg_neg]
      exact Submodule.subset_span ⟨l, k, Or.inl rfl⟩
    · rw [supercommutator_ospOddQBar_ospOddQBar]
      exact Submodule.subset_span ⟨k, l, Or.inr (Or.inr rfl)⟩

private lemma ospEven_supercommutator_odd_mem {M : ℕ} {D₀ D₁ : S_alg R M →ₗ[R] S_alg R M}
    (h0 : D₀ ∈ ospEvenSubmodule R M) (h1 : D₁ ∈ ospOddSubmodule R M) :
    supercommutator 0 1 D₀ D₁ ∈ ospOddSubmodule R M := by
  rw [ospEvenSubmodule_def] at h0
  rw [ospOddSubmodule_def] at h1
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [supercommutator_add_left]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [supercommutator_smul_left]; exact Submodule.smul_mem _ r ha) h0
  rintro _ ⟨k, l, rfl | rfl | rfl⟩
  · refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [supercommutator_add_right]; exact add_mem ha hb)
      (fun r _ _ ha ↦ by rw [supercommutator_smul_right]; exact Submodule.smul_mem _ r ha) h1
    rintro _ ⟨m, rfl | rfl⟩
    · rw [(supercommutator_ospSymp_odd k l m).1]
      split_ifs
      · exact neg_mem (Submodule.subset_span ⟨k, Or.inl rfl⟩)
      · exact zero_mem _
    · rw [(supercommutator_ospSymp_odd k l m).2.1]
      split_ifs
      · exact Submodule.subset_span ⟨l, Or.inr rfl⟩
      · exact zero_mem _
  · refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [supercommutator_add_right]; exact add_mem ha hb)
      (fun r _ _ ha ↦ by rw [supercommutator_smul_right]; exact Submodule.smul_mem _ r ha) h1
    rintro _ ⟨m, rfl | rfl⟩
    · rw [(supercommutator_ospSymp_odd k l m).2.2.1]; exact zero_mem _
    · rw [(supercommutator_ospSymp_odd k l m).2.2.2.1]
      refine add_mem ?_ ?_ <;> split_ifs
      · exact Submodule.subset_span ⟨k, Or.inl rfl⟩
      · exact zero_mem _
      · exact Submodule.subset_span ⟨l, Or.inl rfl⟩
      · exact zero_mem _
  · refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [supercommutator_add_right]; exact add_mem ha hb)
      (fun r _ _ ha ↦ by rw [supercommutator_smul_right]; exact Submodule.smul_mem _ r ha) h1
    rintro _ ⟨m, rfl | rfl⟩
    · rw [(supercommutator_ospSymp_odd k l m).2.2.2.2.1]
      refine neg_mem (add_mem ?_ ?_) <;> split_ifs
      · exact Submodule.subset_span ⟨k, Or.inr rfl⟩
      · exact zero_mem _
      · exact Submodule.subset_span ⟨l, Or.inr rfl⟩
      · exact zero_mem _
    · rw [(supercommutator_ospSymp_odd k l m).2.2.2.2.2]; exact zero_mem _

private lemma ospEven_supercommutator_even_mem {M : ℕ} {D₀ D₀' : S_alg R M →ₗ[R] S_alg R M}
    (h0 : D₀ ∈ ospEvenSubmodule R M) (h0' : D₀' ∈ ospEvenSubmodule R M) :
    supercommutator 0 0 D₀ D₀' ∈ ospEvenSubmodule R M := by
  have hgen : ∀ (k l : Fin M) {D : S_alg R M →ₗ[R] S_alg R M},
      D ∈ ospEvenSubmodule R M → supercommutator 0 0 D (ospSympA k l) ∈ ospEvenSubmodule R M ∧
        supercommutator 0 0 D (ospSympB k l) ∈ ospEvenSubmodule R M ∧
        supercommutator 0 0 D (ospSympC k l) ∈ ospEvenSubmodule R M := by
    intro k l D hD
    have hjac : ∀ {Q₁ Q₂ : S_alg R M →ₗ[R] S_alg R M},
        Q₁ ∈ ospOddSubmodule R M → Q₂ ∈ ospOddSubmodule R M →
        supercommutator 0 0 D (supercommutator 1 1 Q₁ Q₂) ∈ ospEvenSubmodule R M := by
      intro Q₁ Q₂ hQ₁ hQ₂
      have hcy := supercommutator_jacobi 0 1 1 D Q₁ Q₂
      have h2 : supercommutator 0 0 D (supercommutator 1 1 Q₁ Q₂) =
          supercommutator 1 1 (supercommutator 0 1 D Q₁) Q₂ +
            supercommutator 1 1 Q₁ (supercommutator 0 1 D Q₂) := by
        have h1 : supercommutator 1 1 Q₁ (supercommutator 1 0 Q₂ D) =
            -(supercommutator 1 1 Q₁ (supercommutator 0 1 D Q₂)) := by
          rw [supercommutator_skew 1 0 Q₂ D, koszulSign_zero_right, one_smul,
            supercommutator_neg_right]
        have h3 : supercommutator 1 1 Q₂ (supercommutator 0 1 D Q₁) =
            supercommutator 1 1 (supercommutator 0 1 D Q₁) Q₂ := by
          rw [supercommutator_skew 1 1 Q₂ (supercommutator 0 1 D Q₁), koszulSign_one_one,
            Units.neg_smul, one_smul, neg_neg]
        simp only [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one, one_smul,
          Units.neg_smul, show (1 + 1 : ZMod 2) = 0 by decide,
          show (1 + 0 : ZMod 2) = 1 by decide, show (0 + 1 : ZMod 2) = 1 by decide] at hcy
        rw [h1, h3] at hcy
        calc supercommutator 0 0 D (supercommutator 1 1 Q₁ Q₂)
            = supercommutator 0 0 D (supercommutator 1 1 Q₁ Q₂) +
                -(supercommutator 1 1 Q₁ (supercommutator 0 1 D Q₂)) +
                -(supercommutator 1 1 (supercommutator 0 1 D Q₁) Q₂) +
                (supercommutator 1 1 (supercommutator 0 1 D Q₁) Q₂ +
                  supercommutator 1 1 Q₁ (supercommutator 0 1 D Q₂)) := by abel
          _ = 0 + (supercommutator 1 1 (supercommutator 0 1 D Q₁) Q₂ +
                supercommutator 1 1 Q₁ (supercommutator 0 1 D Q₂)) := by rw [hcy]
          _ = supercommutator 1 1 (supercommutator 0 1 D Q₁) Q₂ +
                supercommutator 1 1 Q₁ (supercommutator 0 1 D Q₂) := zero_add _
      rw [h2]
      exact add_mem
        (ospOdd_supercommutator_mem R (ospEven_supercommutator_odd_mem R hD hQ₁) hQ₂)
        (ospOdd_supercommutator_mem R hQ₁ (ospEven_supercommutator_odd_mem R hD hQ₂))
    refine ⟨?_, ?_, ?_⟩
    · rw [← supercommutator_ospOddQ_ospOddQBar]
      exact hjac (Submodule.subset_span ⟨k, Or.inl rfl⟩) (Submodule.subset_span ⟨l, Or.inr rfl⟩)
    · rw [← supercommutator_ospOddQ_ospOddQ]
      exact hjac (Submodule.subset_span ⟨k, Or.inl rfl⟩) (Submodule.subset_span ⟨l, Or.inl rfl⟩)
    · rw [← supercommutator_ospOddQBar_ospOddQBar]
      exact hjac (Submodule.subset_span ⟨k, Or.inr rfl⟩) (Submodule.subset_span ⟨l, Or.inr rfl⟩)
  rw [ospEvenSubmodule_def] at h0'
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [supercommutator_add_right]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [supercommutator_smul_right]; exact Submodule.smul_mem _ r ha) h0'
  rintro _ ⟨k, l, rfl | rfl | rfl⟩
  · exact (hgen k l h0).1
  · exact (hgen k l h0).2.1
  · exact (hgen k l h0).2.2

/-- Closure of `ospSubmodule R M` under the endomorphism superbracket. -/
theorem bracket_mem_ospSubmodule (M : ℕ)
    {D₁ D₂ : SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R]
      SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)}
    (h1 : D₁ ∈ ospSubmodule R M) (h2 : D₂ ∈ ospSubmodule R M) :
    (ofGradedAlgebra (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
      (semiFreeGrading R Unit (Fin M ⊕ Fin M))
      (semiFreeGrading R Unit (Fin M ⊕ Fin M)))).bracket D₁ D₂ ∈ ospSubmodule R M := by
  rw [ospSubmodule_def, Submodule.mem_sup] at h1 h2
  obtain ⟨e₁, he₁, o₁, ho₁, rfl⟩ := h1
  obtain ⟨e₂, he₂, o₂, ho₂, rfl⟩ := h2
  have he₁' := ospEvenSubmodule_le_homogeneous R M he₁
  have ho₁' := ospOddSubmodule_le_homogeneous R M ho₁
  have he₂' := ospEvenSubmodule_le_homogeneous R M he₂
  have ho₂' := ospOddSubmodule_le_homogeneous R M ho₂
  change (ofGradedAlgebra (S_end_grad R M)).bracket (e₁ + o₁) (e₂ + o₂) ∈ ospSubmodule R M
  simp only [map_add, LinearMap.add_apply]
  rw [ofGradedAlgebra_bracket_apply_of_mem _ he₁' he₂',
    ofGradedAlgebra_bracket_apply_of_mem _ he₁' ho₂',
    ofGradedAlgebra_bracket_apply_of_mem _ ho₁' he₂',
    ofGradedAlgebra_bracket_apply_of_mem _ ho₁' ho₂']
  have heo : supercommutator 1 0 o₁ e₂ ∈ ospOddSubmodule R M := by
    rw [supercommutator_skew 1 0 o₁ e₂, koszulSign_zero_right, one_smul]
    exact neg_mem (ospEven_supercommutator_odd_mem R he₂ ho₁)
  exact add_mem
    (add_mem (Submodule.mem_sup_left (ospEven_supercommutator_even_mem R he₁ he₂))
      (Submodule.mem_sup_right heo))
    (add_mem (Submodule.mem_sup_right (ospEven_supercommutator_odd_mem R he₁ ho₂))
      (Submodule.mem_sup_left (ospOdd_supercommutator_mem R ho₁ ho₂)))

/-- The canonical `LieSuperalgebra` structure on `ospSubmodule R M` ($\mathfrak{osp}(1|2M)$). -/
@[instance_reducible] noncomputable def ospLieSuperalgebra (M : ℕ) :
    let _ := decompositionSubGrading
      (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
        (semiFreeGrading R Unit (Fin M ⊕ Fin M))
        (semiFreeGrading R Unit (Fin M ⊕ Fin M)))
      (isGradedSubmodule_ospSubmodule R M)
    LieSuperalgebra R (subGrading
      (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
        (semiFreeGrading R Unit (Fin M ⊕ Fin M))
        (semiFreeGrading R Unit (Fin M ⊕ Fin M)))
      (ospSubmodule R M)) :=
  let _ := ofGradedAlgebra (S_end_grad R M)
  LieSuperalgebra.subalgebra (S_end_grad R M) (isGradedSubmodule_ospSubmodule R M)
    (fun _ h1 _ h2 ↦ bracket_mem_ospSubmodule R M h1 h2)

/-- Every element `D ∈ ospSubmodule R M` annihilates `ospQuadInvariant R M` and all its powers
`ospQuadInvariant R M ^ k`. -/
theorem apply_ospQuadInvariant_pow_eq_zero (M : ℕ)
    {D : SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R]
      SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)}
    (hD : D ∈ ospSubmodule R M) (k : ℕ) : D (ospQuadInvariant R M ^ k) = 0 := by
  have h1 : ∀ {D₀ : S_alg R M →ₗ[R] S_alg R M},
      D₀ ∈ ospEvenSubmodule R M → IsSuperderivation (semiFreeGrading R Unit (Fin M ⊕ Fin M)) 0 D₀ ∧
        D₀ (ospQuadInvariant R M) = 0 := by
    intro D₀ h0
    rw [ospEvenSubmodule_def] at h0
    refine Submodule.span_induction ?_ ⟨isSuperderivation_zero _ 0, rfl⟩
      (fun _ _ _ _ ⟨ha, haq⟩ ⟨hb, hbq⟩ ↦ ⟨ha.add hb, by simp [haq, hbq]⟩)
      (fun r _ _ ⟨ha, haq⟩ ↦ ⟨ha.smul r, by simp [haq]⟩) h0
    rintro _ ⟨k₁, l₁, rfl | rfl | rfl⟩
    · exact ⟨isSuperderivation_ospSympA k₁ l₁, (ospSymp_ospQuadInvariant k₁ l₁).1⟩
    · exact ⟨isSuperderivation_ospSympB k₁ l₁, (ospSymp_ospQuadInvariant k₁ l₁).2.1⟩
    · exact ⟨isSuperderivation_ospSympC k₁ l₁, (ospSymp_ospQuadInvariant k₁ l₁).2.2⟩
  have h2 : ∀ {D₁ : S_alg R M →ₗ[R] S_alg R M},
      D₁ ∈ ospOddSubmodule R M → IsSuperderivation (semiFreeGrading R Unit (Fin M ⊕ Fin M)) 1 D₁ ∧
        D₁ (ospQuadInvariant R M) = 0 := by
    intro D₁ h1'
    rw [ospOddSubmodule_def] at h1'
    refine Submodule.span_induction ?_ ⟨isSuperderivation_zero _ 1, rfl⟩
      (fun _ _ _ _ ⟨ha, haq⟩ ⟨hb, hbq⟩ ↦ ⟨ha.add hb, by simp [haq, hbq]⟩)
      (fun r _ _ ⟨ha, haq⟩ ↦ ⟨ha.smul r, by simp [haq]⟩) h1'
    rintro _ ⟨k₁, rfl | rfl⟩
    · exact ⟨isSuperderivation_ospOddQ k₁, ospOddQ_ospQuadInvariant k₁⟩
    · exact ⟨isSuperderivation_ospOddQBar k₁, ospOddQBar_ospQuadInvariant k₁⟩
  have hpow : ∀ {d : ZMod 2} {D' : S_alg R M →ₗ[R] S_alg R M},
      IsSuperderivation (semiFreeGrading R Unit (Fin M ⊕ Fin M)) d D' →
      D' (ospQuadInvariant R M) = 0 → D' (ospQuadInvariant R M ^ k) = 0 := by
    intro d D' hder hq
    induction k with
    | zero => rw [pow_zero]; exact hder.map_one
    | succ m ih =>
      rw [pow_succ', hder.leibniz (ospQuadInvariant_mem_zero R M), hq, zero_mul, zero_add, ih,
        mul_zero, smul_zero]
  rw [ospSubmodule_def, Submodule.mem_sup] at hD
  obtain ⟨e, he, o, ho, rfl⟩ := hD
  rw [LinearMap.add_apply, hpow (h1 he).1 (h1 he).2, hpow (h2 ho).1 (h2 ho).2, add_zero]

/-- Every element `D ∈ ospSubmodule R M` annihilates `ospQuadInvariant R M`. -/
theorem apply_ospQuadInvariant_eq_zero (M : ℕ)
    {D : SemiFreeAlgebra R Unit (Fin M ⊕ Fin M) →ₗ[R]
      SemiFreeAlgebra R Unit (Fin M ⊕ Fin M)}
    (hD : D ∈ ospSubmodule R M) : D (ospQuadInvariant R M) = 0 := by
  simpa only [pow_one] using apply_ospQuadInvariant_pow_eq_zero R M hD 1

end OspSubalgebra

end OspGenerators

/-! ### Non-degenerate domain witness under standard Lean axioms -/

section OspWitness

/-- Concrete non-degenerate witness for $\mathfrak{osp}(1|2)$ over `ℚ`:
`ospQuadInvariant ℚ 1 ≠ 0`, `ospOddQ 0 ≠ 0`, and every `D ∈ ospSubmodule ℚ 1` annihilates
`ospQuadInvariant ℚ 1`. -/
theorem exists_ospLieSuperalgebra_witness :
    ospQuadInvariant ℚ 1 ≠ 0 ∧
      ospOddQ (R := ℚ) 0 (ospSigma ℚ 1) ≠ 0 ∧
      (∀ D ∈ ospSubmodule ℚ 1, D (ospQuadInvariant ℚ 1) = 0) := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, fun D hD ↦ apply_ospQuadInvariant_eq_zero ℚ 1 hD⟩
  · have hbody := congrArg (semiFreeBodyProj ℚ Unit (Fin 1 ⊕ Fin 1)) h0
    have hy : semiFreeBodyProj ℚ Unit (Fin 1 ⊕ Fin 1)
        (grassmannPairSum (R := ℚ) (ι₀ := Unit) 1) = 0 := by
      rw [grassmannPairSum_def, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, semiFreeBodyProj_oddGen, zero_mul]
    rw [ospQuadInvariant_def, map_add, map_pow, map_smul, ospSigma_def, semiFreeBodyProj_evenGen,
      hy, smul_zero, add_zero, map_zero] at hbody
    exact pow_ne_zero 2 (MvPolynomial.X_ne_zero ()) hbody
  · have hmap := congrArg (Algebra.TensorProduct.lift
      ((Algebra.ofId ℚ (ExteriorAlgebra ℚ ((Fin 1 ⊕ Fin 1) →₀ ℚ))).comp (MvPolynomial.aeval 0))
      (AlgHom.id ℚ (ExteriorAlgebra ℚ ((Fin 1 ⊕ Fin 1) →₀ ℚ))) fun _ w ↦ by
        simp only [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.id_apply]
        exact Algebra.commutes _ w)
      h0
    rw [ospOddQ_sigma, ospTheta_def, oddGen_def, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
      map_one, map_one, one_mul, AlgHom.id_apply, map_zero] at hmap
    have h1 := congrArg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ _))
      (Finsupp.lapply (Sum.inl (0 : Fin 1)))) hmap
    rw [CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℚ _), Finsupp.lapply_apply,
      Finsupp.single_eq_same, map_one, map_zero] at h1
    exact one_ne_zero h1

end OspWitness

end LieSuperalgebra
