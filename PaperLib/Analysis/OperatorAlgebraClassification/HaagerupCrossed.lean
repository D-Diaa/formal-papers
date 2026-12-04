module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
public import TauCeti.Analysis.VonNeumannAlgebra.Density

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Dyadic Crossed Product and Bounded Modular Data for Haagerup's Reduction

Under standard Lean axioms, crossed-product construction $N \rtimes_\sigma G$ over the countable
discrete dyadic
rationals $G = \bigcup_{n \ge 0} 2^{-n} \mathbb{Z} \subset \mathbb{Q}$, acting on the separable
Hilbert space $K' = \ell^2(G, K)$, together with its explicit bounded Tomita modular operators
$(\tilde{H}, \tilde{J}, \tilde{U})$ and canonical ucp compression $E_0 : \mathcal{B}(K')
\to \mathcal{B}(K)$.

## Main declarations
- `VonNeumannAlgebra.DyadicG`, `VonNeumannAlgebra.dyadicToReal`, `VonNeumannAlgebra.dyadicUnit`
- `VonNeumannAlgebra.antiConj`, `VonNeumannAlgebra.antiConjRealStarAlgHom`,
  `VonNeumannAlgebra.antiConj_cfc_real`
- `VonNeumannAlgebra.HaagerupSpace`, `VonNeumannAlgebra.lpDiag`, `VonNeumannAlgebra.lpDiagConst`,
  `VonNeumannAlgebra.lpShift`, `VonNeumannAlgebra.lpEmbed₀`, `VonNeumannAlgebra.lpCompress₀`
- `VonNeumannAlgebra.crossedRep`, `VonNeumannAlgebra.crossedVNA`, `VonNeumannAlgebra.crossedOmega`,
  `VonNeumannAlgebra.crossedJ`, `VonNeumannAlgebra.crossedOmega_isCyclic`,
  `VonNeumannAlgebra.crossedOmega_isSeparating`, `VonNeumannAlgebra.crossed_kms`
-/

@[expose] public section

noncomputable section

open TopologicalSpace
open scoped CStarAlgebra ComplexOrder InnerProductSpace NNReal ENNReal

namespace VonNeumannAlgebra

/-! ### Section 1: Countable Discrete Dyadic Rationals `DyadicG` -/

section DyadicGroup

/-- Subgroup of dyadic rationals $\bigcup_{n \ge 0} 2^{-n}\mathbb{Z} \subseteq \mathbb{Q}$. -/
def dyadicSubgroup : AddSubgroup ℚ :=
  AddSubgroup.closure (Set.range fun n : ℕ ↦ (2 : ℚ)⁻¹ ^ n)
/-- The countable discrete additive group of dyadic rationals $G = \mathbb{Z}[1/2]$. -/
def DyadicG : Type := dyadicSubgroup
/-- Additive commutative group structure on `DyadicG`. -/
instance : AddCommGroup DyadicG := inferInstanceAs (AddCommGroup dyadicSubgroup)
/-- Countability of `DyadicG`. -/
instance : Countable DyadicG := inferInstanceAs (Countable dyadicSubgroup)
/-- Decidable equality on `DyadicG`. -/
instance : DecidableEq DyadicG := inferInstanceAs (DecidableEq dyadicSubgroup)
/-- Underlying rational value of an element of `DyadicG`. -/
def dyadicToRat : DyadicG →+ ℚ := dyadicSubgroup.subtype
/-- `dyadicToRat` is injective. -/
theorem dyadicToRat_injective : Function.Injective dyadicToRat := Subtype.val_injective
/-- Real embedding $G \hookrightarrow \mathbb{R}$ of the dyadic rationals. -/
def dyadicToReal : DyadicG →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp dyadicToRat
/-- The $n$-th dyadic generator $2^{-n} \in G$. -/
def dyadicUnit (n : ℕ) : DyadicG := ⟨(2 : ℚ)⁻¹ ^ n, AddSubgroup.subset_closure ⟨n, rfl⟩⟩
/-- Rational value of `dyadicUnit n`. -/
@[simp] theorem dyadicToRat_dyadicUnit (n : ℕ) :
    dyadicToRat (dyadicUnit n) = (2 : ℚ)⁻¹ ^ n := rfl
/-- Real value of `dyadicUnit n`. -/
@[simp] theorem dyadicToReal_dyadicUnit (n : ℕ) :
    dyadicToReal (dyadicUnit n) = (2 : ℝ)⁻¹ ^ n := by
  change (((2 : ℚ)⁻¹ ^ n : ℚ) : ℝ) = (2 : ℝ)⁻¹ ^ n; simp
/-- Real value of an integer multiple of `dyadicUnit n`. -/
theorem dyadicToReal_zsmul_dyadicUnit (n : ℕ) (k : ℤ) :
    dyadicToReal (k • dyadicUnit n) = (k : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  rw [map_zsmul, zsmul_eq_mul, dyadicToReal_dyadicUnit]
/-- Integer multiples of `dyadicUnit n` are injective. -/
theorem zsmul_dyadicUnit_injective (n : ℕ) :
    Function.Injective fun k : ℤ ↦ k • dyadicUnit n := by
  intro k m h
  have hq : dyadicToRat (k • dyadicUnit n) = dyadicToRat (m • dyadicUnit n) :=
    congrArg dyadicToRat h
  simp only [map_zsmul, dyadicToRat_dyadicUnit, zsmul_eq_mul] at hq
  exact Int.cast_injective (mul_right_cancel₀ (pow_ne_zero n (inv_ne_zero two_ne_zero)) hq)

end DyadicGroup

/-! ### Section 2: Antilinear Unitary Conjugation `antiConj` -/

section AntiConj

/-- An antilinear inner-product-conjugating map preserves vector norms. -/
theorem norm_eq_of_antilinear_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {J : H → H}
    (hJ : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (x : H) : ‖J x‖ = ‖x‖ := by
  have hsq : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hJ]
  nlinarith [norm_nonneg (J x), norm_nonneg x]
/-- An isometry `star U * U = 1` preserves vector norms. -/
theorem norm_eq_of_unitary_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H →L[ℂ] H}
    (hU : star U * U = 1) (x : H) : ‖U x‖ = ‖x‖ := by
  have hinner : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hU, one_apply_eq_self]
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
  nlinarith [norm_nonneg (U x), norm_nonneg x]
/-- An isometry `star U * U = 1` has operator norm at most `1`. -/
theorem opNorm_le_one_of_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H →L[ℂ] H}
    (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, norm_eq_of_unitary_apply hU]

section AntiConjBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Conjugation $T \mapsto J T J$ of a bounded $\mathbb{C}$-linear operator by an antilinear
unitary map $J : H \to H$ (avoiding any `Module ℝ` instance diamond on `lp` spaces). -/
def antiConj (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (T : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ J (T (J ξ))
      map_add' := fun x y ↦ by rw [hJ_add, map_add, hJ_add]
      map_smul' := fun c x ↦ by simp only [hJ_smul, map_smul, star_star, RingHom.id_apply] }
    ‖T‖ fun ξ ↦ by
      change ‖J (T (J ξ))‖ ≤ ‖T‖ * ‖ξ‖
      rw [norm_eq_of_antilinear_inner hJ_inner, ← norm_eq_of_antilinear_inner hJ_inner ξ]
      exact T.le_opNorm (J ξ)
/-- Evaluation of `antiConj J ... T` on a vector. -/
@[simp] theorem antiConj_apply (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (T : H →L[ℂ] H) (ξ : H) :
    antiConj J hJ_add hJ_smul hJ_inner T ξ = J (T (J ξ)) := rfl
private lemma antiConj_zero_vec {J : H → H}
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x) : J 0 = 0 := by simpa using hJ_smul 0 0
/-- An antilinear map preserves vector subtraction. -/
theorem antiConj_sub_vec {J : H → H} (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x) (x y : H) :
    J (x - y) = J x - J y := by
  rw [sub_eq_add_neg, hJ_add, ← neg_one_smul ℂ y, hJ_smul, star_neg, star_one, neg_one_smul,
    ← sub_eq_add_neg]
/-- `antiConj` fixes the identity operator when `J` is involutive. -/
theorem antiConj_one (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : H, J (J x) = x) :
    antiConj J hJ_add hJ_smul hJ_inner 1 = 1 := by ext ξ; exact hJ_invol ξ
/-- `antiConj` maps zero to zero. -/
theorem antiConj_zero (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) :
    antiConj J hJ_add hJ_smul hJ_inner 0 = 0 := by ext ξ; exact antiConj_zero_vec hJ_smul
/-- `antiConj` preserves operator addition. -/
theorem antiConj_add (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (A B : H →L[ℂ] H) :
    antiConj J hJ_add hJ_smul hJ_inner (A + B) =
      antiConj J hJ_add hJ_smul hJ_inner A + antiConj J hJ_add hJ_smul hJ_inner B := by
  ext ξ; simp [hJ_add]
/-- `antiConj` preserves operator subtraction. -/
theorem antiConj_sub (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (A B : H →L[ℂ] H) :
    antiConj J hJ_add hJ_smul hJ_inner (A - B) =
      antiConj J hJ_add hJ_smul hJ_inner A - antiConj J hJ_add hJ_smul hJ_inner B := by
  ext ξ; simp [antiConj_sub_vec hJ_add hJ_smul]
/-- `antiConj` is conjugate-linear for complex scalar multiplication. -/
theorem antiConj_smul (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (c : ℂ) (A : H →L[ℂ] H) :
    antiConj J hJ_add hJ_smul hJ_inner (c • A) =
      star c • antiConj J hJ_add hJ_smul hJ_inner A := by ext ξ; simp [hJ_smul]
/-- `antiConj` is real-linear for real scalar multiplication. -/
theorem antiConj_real_smul (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (r : ℝ) (A : H →L[ℂ] H) :
    antiConj J hJ_add hJ_smul hJ_inner (r • A) =
      r • antiConj J hJ_add hJ_smul hJ_inner A := by
  ext ξ; change J ((r • A) (J ξ)) = r • J (A (J ξ))
  rw [smul_apply, ← Complex.coe_smul, hJ_smul, Complex.star_def, Complex.conj_ofReal,
    Complex.coe_smul]
/-- `antiConj` preserves operator multiplication when `J` is involutive. -/
theorem antiConj_mul (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : H, J (J x) = x)
    (A B : H →L[ℂ] H) :
    antiConj J hJ_add hJ_smul hJ_inner (A * B) =
      antiConj J hJ_add hJ_smul hJ_inner A * antiConj J hJ_add hJ_smul hJ_inner B := by
  ext ξ; simp [hJ_invol]
/-- `antiConj` is isometric on bounded operators when `J` is involutive. -/
theorem antiConj_norm (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : H, J (J x) = x)
    (A : H →L[ℂ] H) : ‖antiConj J hJ_add hJ_smul hJ_inner A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun ξ ↦ ?_
    rw [antiConj_apply, norm_eq_of_antilinear_inner hJ_inner,
      ← norm_eq_of_antilinear_inner hJ_inner ξ]
    exact A.le_opNorm (J ξ)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
    have h1 := (antiConj J hJ_add hJ_smul hJ_inner A).le_opNorm (J ξ)
    rwa [antiConj_apply, hJ_invol, norm_eq_of_antilinear_inner hJ_inner,
      norm_eq_of_antilinear_inner hJ_inner] at h1

end AntiConjBasic

section AntiConjComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `antiConj` commutes with operator adjoints when `J` is involutive. -/
theorem antiConj_star (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : H, J (J x) = x)
    (A : H →L[ℂ] H) :
    antiConj J hJ_add hJ_smul hJ_inner (star A) =
      star (antiConj J hJ_add hJ_smul hJ_inner A) := by
  ext1 ξ; apply ext_inner_right ℂ; intro η
  rw [antiConj_apply, ContinuousLinearMap.star_eq_adjoint (antiConj J hJ_add hJ_smul hJ_inner A),
    ContinuousLinearMap.adjoint_inner_left, antiConj_apply,
    ← hJ_inner η (J (star A (J ξ))), hJ_invol, ContinuousLinearMap.star_eq_adjoint A,
    ContinuousLinearMap.adjoint_inner_right, ← hJ_inner (J ξ) (A (J η)), hJ_invol]
/-- `antiConj` preserves self-adjoint operators when `J` is involutive. -/
theorem antiConj_isSelfAdjoint (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : H, J (J x) = x)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (antiConj J hJ_add hJ_smul hJ_inner A) := by
  rw [IsSelfAdjoint, ← antiConj_star J hJ_add hJ_smul hJ_inner hJ_invol, hA.star_eq]
/-- Conjugation by an antilinear involutive unitary `J` packaged as an `ℝ`-algebra
$*$-homomorphism `H →L[ℂ] H →⋆ₐ[ℝ] H →L[ℂ] H`. -/
def antiConjRealStarAlgHom (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : H, J (J x) = x) :
    (H →L[ℂ] H) →⋆ₐ[ℝ] (H →L[ℂ] H) where
  toFun := antiConj J hJ_add hJ_smul hJ_inner
  map_one' := antiConj_one J hJ_add hJ_smul hJ_inner hJ_invol
  map_mul' := antiConj_mul J hJ_add hJ_smul hJ_inner hJ_invol
  map_zero' := antiConj_zero J hJ_add hJ_smul hJ_inner
  map_add' := antiConj_add J hJ_add hJ_smul hJ_inner
  commutes' r := by
    change antiConj J hJ_add hJ_smul hJ_inner (r • (1 : H →L[ℂ] H)) = r • (1 : H →L[ℂ] H)
    rw [antiConj_real_smul, antiConj_one J hJ_add hJ_smul hJ_inner hJ_invol]
  map_star' := antiConj_star J hJ_add hJ_smul hJ_inner hJ_invol
/-- Continuity of `antiConjRealStarAlgHom`. -/
theorem continuous_antiConjRealStarAlgHom (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : H, J (J x) = x) :
    Continuous (antiConjRealStarAlgHom J hJ_add hJ_smul hJ_inner hJ_invol) :=
  AddMonoidHomClass.continuous_of_bound
    (antiConjRealStarAlgHom J hJ_add hJ_smul hJ_inner hJ_invol) 1 fun A ↦ by
    rw [one_mul]; exact (antiConj_norm J hJ_add hJ_smul hJ_inner hJ_invol A).le
/-- Conjugation by `J` intertwines the real continuous functional calculus on self-adjoint
operators: `J (cfc f A) J = cfc f (J A J)`. -/
theorem antiConj_cfc_real (J : H → H) (hJ_add : ∀ x y : H, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : H), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : H, J (J x) = x)
    (f : ℝ → ℝ) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hf : ContinuousOn f (spectrum ℝ A)) :
    antiConj J hJ_add hJ_smul hJ_inner (cfc f A) =
      cfc f (antiConj J hJ_add hJ_smul hJ_inner A) :=
  StarAlgHom.map_cfc (antiConjRealStarAlgHom J hJ_add hJ_smul hJ_inner hJ_invol) f A hf
    (continuous_antiConjRealStarAlgHom J hJ_add hJ_smul hJ_inner hJ_invol) hA
    (antiConj_isSelfAdjoint J hJ_add hJ_smul hJ_inner hJ_invol hA)

end AntiConjComplete

end AntiConj

/-! ### Section 3: Crossed-Product Hilbert Space `HaagerupSpace K` and Basic Operators -/

section CrossedSpace

/-- The Hilbert space $K' = \ell^2(G, K)$ on which the crossed product $N \rtimes_\sigma G$ acts. -/
abbrev HaagerupSpace (K : Type) [NormedAddCommGroup K] : Type := lp (fun _ : DyadicG ↦ K) 2
/-- `HaagerupSpace K` is separable whenever `K` is separable. -/
theorem separableSpace_haagerupSpace {K : Type} [NormedAddCommGroup K] [SeparableSpace K] :
    SeparableSpace (HaagerupSpace K) :=
  lp.separableSpace (E := fun _ : DyadicG ↦ K) (p := 2) (by norm_num)
/-- Squared $\ell^2$-norm expansion of a vector in `HaagerupSpace K`. -/
theorem norm_sq_haagerupSpace {K : Type} [NormedAddCommGroup K] (ξ : HaagerupSpace K) :
    HasSum (fun g : DyadicG ↦ ‖ξ g‖ ^ 2) (‖ξ‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) ξ
/-- Coordinate projection `HaagerupSpace K →L[ℂ] K` at `g : DyadicG`. -/
def haagerupCoordCLM {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (g : DyadicG) :
    HaagerupSpace K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ξ g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun ξ ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) ξ g
/-- Evaluation of `haagerupCoordCLM g` on a vector. -/
@[simp] theorem haagerupCoordCLM_apply {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (g : DyadicG) (ξ : HaagerupSpace K) : haagerupCoordCLM g ξ = ξ g := rfl

section CrossedSpaceInner

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Pointwise application of a uniformly bounded family of operators stays in $\ell^2(G, K)$. -/
theorem memℓp_lpDiag (T : DyadicG → (K →L[ℂ] K)) (M : ℝ) (hT : ∀ g, ‖T g‖ ≤ M)
    (ξ : HaagerupSpace K) : Memℓp (fun g ↦ T g (ξ g)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine ((norm_sq_haagerupSpace ξ).summable.mul_left (M ^ 2)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun g ↦ ?_
  have hle : ‖T g (ξ g)‖ ≤ M * ‖ξ g‖ :=
    (T g).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hT g) (norm_nonneg _))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
/-- Norm bound for the pointwise diagonal action of a uniformly bounded operator family. -/
theorem norm_lpDiag_mk_le (T : DyadicG → (K →L[ℂ] K)) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ g, ‖T g‖ ≤ M) (ξ : HaagerupSpace K) :
    ‖(⟨fun g ↦ T g (ξ g), memℓp_lpDiag T M hT ξ⟩ : HaagerupSpace K)‖ ≤ M * ‖ξ‖ := by
  let η : HaagerupSpace K := ⟨fun g ↦ T g (ξ g), memℓp_lpDiag T M hT ξ⟩
  have hsq : ‖η‖ ^ 2 ≤ (M * ‖ξ‖) ^ 2 := by
    have hle : ∀ g : DyadicG, ‖η g‖ ^ 2 ≤ M ^ 2 * ‖ξ g‖ ^ 2 := fun g ↦ by
      have hb : ‖T g (ξ g)‖ ≤ M * ‖ξ g‖ :=
        (T g).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hT g) (norm_nonneg _))
      simpa [η, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2
    simpa [mul_pow] using
      hasSum_le hle (norm_sq_haagerupSpace η) ((norm_sq_haagerupSpace ξ).mul_left (M ^ 2))
  nlinarith [norm_nonneg η, mul_nonneg hM (norm_nonneg ξ)]
/-- Bounded diagonal operator `(lpDiag T M hM hT ξ) g = T g (ξ g)` on `HaagerupSpace K`. -/
def lpDiag (T : DyadicG → (K →L[ℂ] K)) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ g, ‖T g‖ ≤ M) :
    HaagerupSpace K →L[ℂ] HaagerupSpace K :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun g ↦ T g (ξ g), memℓp_lpDiag T M hT ξ⟩
      map_add' := fun ξ η ↦ lp.ext <| funext fun g ↦ map_add (T g) (ξ g) (η g)
      map_smul' := fun c ξ ↦ lp.ext <| funext fun g ↦ map_smul (T g) c (ξ g) }
    M (norm_lpDiag_mk_le T M hM hT)
/-- Coordinate evaluation of `lpDiag`. -/
@[simp] theorem lpDiag_apply (T : DyadicG → (K →L[ℂ] K)) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ g, ‖T g‖ ≤ M) (ξ : HaagerupSpace K) (g : DyadicG) :
    lpDiag T M hM hT ξ g = T g (ξ g) := rfl
/-- Operator norm bound for `lpDiag`. -/
theorem norm_lpDiag_le (T : DyadicG → (K →L[ℂ] K)) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ g, ‖T g‖ ≤ M) : ‖lpDiag T M hM hT‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM (norm_lpDiag_mk_le T M hM hT)

/-- Left-translation unitary equivalence $(\lambda_h \xi)(g) = \xi(g - h)$ on `HaagerupSpace K`. -/
def lpShiftEquiv (h : DyadicG) : HaagerupSpace K ≃ₗᵢ[ℂ] HaagerupSpace K where
  toFun ξ := ⟨fun g ↦ ξ (g - h),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      (((Equiv.subRight h).summable_iff (f := fun g : DyadicG ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp ξ).summable (by norm_num)))⟩
  invFun ξ := ⟨fun g ↦ ξ (g + h),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      (((Equiv.addRight h).summable_iff (f := fun g : DyadicG ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp ξ).summable (by norm_num)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ξ := lp.ext <| funext fun g ↦ by simp
  right_inv ξ := lp.ext <| funext fun g ↦ by simp
  norm_map' ξ := by
    let η : HaagerupSpace K := ⟨fun g ↦ ξ (g - h),
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
        (((Equiv.subRight h).summable_iff (f := fun g : DyadicG ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
          ((lp.memℓp ξ).summable (by norm_num)))⟩
    change ‖η‖ = ‖ξ‖
    have hsq : ‖η‖ ^ 2 = ‖ξ‖ ^ 2 :=
      (norm_sq_haagerupSpace η).unique ((Equiv.subRight h).hasSum_iff.mpr (norm_sq_haagerupSpace ξ))
    nlinarith [norm_nonneg η, norm_nonneg ξ]
/-- Left-translation unitary operator $\lambda_h \in \mathcal{B}(\ell^2(G, K))$. -/
def lpShift (h : DyadicG) : HaagerupSpace K →L[ℂ] HaagerupSpace K :=
  (lpShiftEquiv h).toLinearIsometry.toContinuousLinearMap
/-- Coordinate evaluation of `lpShift h`. -/
@[simp] theorem lpShift_apply (h : DyadicG) (ξ : HaagerupSpace K) (g : DyadicG) :
    lpShift h ξ g = ξ (g - h) := rfl
/-- `lpShift 0` is the identity operator. -/
@[simp] theorem lpShift_zero : lpShift (K := K) 0 = 1 := by ext ξ g; simp
/-- `lpShift` is a group homomorphism from `DyadicG` into bounded operators. -/
theorem lpShift_add (h₁ h₂ : DyadicG) :
    lpShift (K := K) (h₁ + h₂) = lpShift h₁ * lpShift h₂ := by ext ξ g; simp [sub_sub]
/-- Action of `lpShift h` on a single-coordinate vector. -/
@[simp] theorem lpShift_single (h g : DyadicG) (v : K) :
    lpShift h (lp.single (E := fun _ : DyadicG ↦ K) 2 g v) =
      lp.single (E := fun _ : DyadicG ↦ K) 2 (g + h) v := by
  ext x
  rw [lpShift_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases hx : x = g + h
  · subst hx; simp
  · have hne : x - h ≠ g := fun heq ↦ hx (eq_add_of_sub_eq heq)
    simp [hx, hne]

/-- Isometric embedding $V_0 : K \hookrightarrow \ell^2(G, K)$ into the $0$-coordinate. -/
def lpEmbed₀ : K →ₗᵢ[ℂ] HaagerupSpace K where
  toLinearMap :=
    { toFun := lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG)
      map_add' := lp.single_add (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG)
      map_smul' := fun c v ↦ lp.single_smul (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) c v }
  norm_map' := fun v ↦ lp.norm_single (E := fun _ : DyadicG ↦ K) (by norm_num) (0 : DyadicG) v
/-- Evaluation of `lpEmbed₀` at a vector. -/
@[simp] theorem lpEmbed₀_apply (v : K) :
    lpEmbed₀ v = lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v := rfl

end CrossedSpaceInner

/-- Adjoint of a bounded diagonal operator `lpDiag` is the pointwise adjoint diagonal operator. -/
theorem star_lpDiag {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : DyadicG → (K →L[ℂ] K)) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ g, ‖T g‖ ≤ M) :
    star (lpDiag T M hM hT) =
      lpDiag (fun g ↦ star (T g)) M hM (fun g ↦ by rw [norm_star]; exact hT g) := by
  ext1 ξ; apply ext_inner_right ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  refine (lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : DyadicG ↦ K) _ _).unique
    ((lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : DyadicG ↦ K) _ _).congr_fun fun g ↦ ?_)
  rw [lpDiag_apply, lpDiag_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
/-- Constant diagonal unital $*$-homomorphism $A \mapsto \mathrm{diag}(A)$ from $\mathcal{B}(K)$
into $\mathcal{B}(\ell^2(G, K))$. -/
def lpDiagConstHom (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    (K →L[ℂ] K) →⋆ₐ[ℂ] (HaagerupSpace K →L[ℂ] HaagerupSpace K) where
  toFun A := lpDiag (fun _ ↦ A) ‖A‖ (norm_nonneg A) (fun _ ↦ le_rfl)
  map_one' := by ext ξ g; simp
  map_mul' A B := by ext ξ g; simp
  map_zero' := by ext ξ g; simp
  map_add' A B := by ext ξ g; simp
  commutes' c := by ext ξ g; simp [Algebra.algebraMap_eq_smul_one]
  map_star' A := by rw [star_lpDiag]; ext ξ g; rfl

section CrossedSpaceComplete

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Constant diagonal operator $\mathrm{diag}(A) \in \mathcal{B}(\ell^2(G, K))$. -/
abbrev lpDiagConst (A : K →L[ℂ] K) : HaagerupSpace K →L[ℂ] HaagerupSpace K := lpDiagConstHom K A
/-- Coordinate evaluation of `lpDiagConst A`. -/
theorem lpDiagConst_apply (A : K →L[ℂ] K) (ξ : HaagerupSpace K) (g : DyadicG) :
    lpDiagConst A ξ g = A (ξ g) := rfl
/-- Operator norm bound `‖lpDiagConst A‖ ≤ ‖A‖`. -/
theorem norm_lpDiagConst_le (A : K →L[ℂ] K) : ‖lpDiagConst A‖ ≤ ‖A‖ :=
  norm_lpDiag_le (fun _ ↦ A) ‖A‖ (norm_nonneg A) (fun _ ↦ le_rfl)
/-- Continuity of `lpDiagConstHom K`. -/
theorem continuous_lpDiagConstHom : Continuous (lpDiagConstHom K) :=
  AddMonoidHomClass.continuous_of_bound (lpDiagConstHom K) 1 fun A ↦ by
    rw [one_mul]; exact norm_lpDiagConst_le A
/-- `lpDiagConst` intertwines real continuous functional calculus on self-adjoint operators. -/
theorem lpDiagConst_cfc_real (f : ℝ → ℝ) {A : K →L[ℂ] K} (hA : IsSelfAdjoint A)
    (hf : ContinuousOn f (spectrum ℝ A)) :
    lpDiagConst (cfc f A) = cfc f (lpDiagConst A) :=
  StarAlgHom.map_cfc (R := ℝ) (lpDiagConstHom K) f A hf continuous_lpDiagConstHom hA
    (hA.map (lpDiagConstHom K))
/-- `lpDiagConst` preserves operator positivity. -/
theorem lpDiagConst_nonneg {A : K →L[ℂ] K} (hA : 0 ≤ A) : 0 ≤ lpDiagConst A := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  change 0 ≤ lpDiagConstHom K (star B * B)
  rw [map_mul, map_star]; exact star_mul_self_nonneg _
/-- `lpDiagConst` is monotone with respect to operator order. -/
theorem lpDiagConst_mono {A B : K →L[ℂ] K} (h : A ≤ B) : lpDiagConst A ≤ lpDiagConst B := by
  rw [← sub_nonneg]; change 0 ≤ lpDiagConstHom K B - lpDiagConstHom K A
  rw [← map_sub]; exact lpDiagConst_nonneg (sub_nonneg.mpr h)
/-- `lpDiagConst A` is injective whenever `A` is injective. -/
theorem lpDiagConst_injective_of_injective {A : K →L[ℂ] K} (hA : Function.Injective A) :
    Function.Injective (lpDiagConst A) := fun _ _ h ↦
  lp.ext <| funext fun g ↦ hA (congrArg (fun z : HaagerupSpace K ↦ z g) h)
/-- The adjoint of `lpShift h` is `lpShift (-h)`. -/
theorem star_lpShift (h : DyadicG) : star (lpShift (K := K) h) = lpShift (-h) := by
  ext1 ξ; apply ext_inner_right ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h1 := (lpShiftEquiv h).inner_map_map (lpShift (-h) ξ) η
  have h2 : lpShiftEquiv h (lpShift (-h) ξ) = ξ :=
    lp.ext <| funext fun g ↦ by change ξ (g - h - -h) = ξ g; simp
  rwa [h2] at h1
/-- Every left-translation operator `lpShift h` is unitary. -/
theorem lpShift_mem_unitary (h : DyadicG) :
    lpShift (K := K) h ∈ unitary (HaagerupSpace K →L[ℂ] HaagerupSpace K) := by
  rw [Unitary.mem_iff, star_lpShift, ← lpShift_add, ← lpShift_add, neg_add_cancel,
    add_neg_cancel, lpShift_zero]
  exact ⟨rfl, rfl⟩
/-- Every shift operator `lpShift h` commutes with every constant diagonal operator. -/
theorem lpShift_commute_lpDiagConst (h : DyadicG) (A : K →L[ℂ] K) :
    Commute (lpShift h) (lpDiagConst A) := by
  rw [commute_iff_eq]; ext ξ g; simp [lpDiagConst_apply]
/-- The adjoint of `lpEmbed₀` extracts the `0`-coordinate of a vector. -/
theorem adjoint_lpEmbed₀_apply (ξ : HaagerupSpace K) :
    ContinuousLinearMap.adjoint lpEmbed₀.toContinuousLinearMap ξ = ξ 0 := by
  apply ext_inner_left ℂ; intro v; rw [ContinuousLinearMap.adjoint_inner_right]
  exact lp.inner_single_left (𝕜 := ℂ) (G := fun _ : DyadicG ↦ K) (0 : DyadicG) v ξ

end CrossedSpaceComplete

/-- Canonical normal unital completely positive compression
$E_0(T) = V_0^* T V_0 : \mathcal{B}(\ell^2(G, K)) \to \mathcal{B}(K)$. -/
def lpCompress₀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    (HaagerupSpace K →L[ℂ] HaagerupSpace K) →CP (K →L[ℂ] K) where
  toLinearMap :=
    { toFun := fun T ↦
        (ContinuousLinearMap.adjoint (lpEmbed₀ (K := K)).toContinuousLinearMap).comp
          (T.comp (lpEmbed₀ (K := K)).toContinuousLinearMap)
      map_add' := fun S T ↦ by ext v; simp
      map_smul' := fun c T ↦ by ext v; simp }
  map_cstarMatrix_nonneg' := fun m M hM ↦ by
    let V : K →L[ℂ] HaagerupSpace K := lpEmbed₀.toContinuousLinearMap
    let Vs : HaagerupSpace K →L[ℂ] K := ContinuousLinearMap.adjoint V
    have hVsV (u : K) : Vs (V u) = u := by rw [adjoint_lpEmbed₀_apply]; simp [V]
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    let y : Fin m → (HaagerupSpace K →L[ℂ] HaagerupSpace K) := fun i ↦ V.comp ((x i).comp Vs)
    have hstar_y (i : Fin m) : star (y i) = V.comp ((star (x i)).comp Vs) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
    have hM_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, star (y i) * M i j * y j :=
      (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM) y
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM_nn
    have hsum : (∑ i : Fin m, ∑ j : Fin m,
        star (x i) * (Vs.comp ((M i j).comp V)) * x j) =
        Vs.comp ((∑ i : Fin m, ∑ j : Fin m, star (y i) * M i j * y j).comp V) := by
      ext v
      simp only [sum_apply, ContinuousLinearMap.comp_apply, mul_apply_eq_comp, map_sum,
        hstar_y, y, hVsV]
    have hpos : 0 ≤ Vs.comp ((star B * B).comp V) := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
      refine ⟨?_, fun v ↦ ?_⟩
      · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
          ← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star,
          ContinuousLinearMap.comp_assoc]
      · simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
          ← RCLike.ofReal_pow, RCLike.ofReal_nonneg]
        exact sq_nonneg _
    change 0 ≤ ∑ i : Fin m, ∑ j : Fin m, star (x i) * (Vs.comp ((M i j).comp V)) * x j
    rw [hsum, hB]
    exact hpos

section CrossedSpaceCompressLemmas

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Evaluation of the compression `lpCompress₀ K T` on a vector `v : K`. -/
theorem lpCompress₀_apply (T : HaagerupSpace K →L[ℂ] HaagerupSpace K) (v : K) :
    lpCompress₀ K T v = T (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v) 0 :=
  adjoint_lpEmbed₀_apply (T (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v))
/-- `lpCompress₀` is unital. -/
@[simp] theorem lpCompress₀_one : lpCompress₀ K 1 = 1 := by ext v; rw [lpCompress₀_apply]; simp
/-- Action of `lpCompress₀` on a diagonal-times-shift monomial. -/
theorem lpCompress₀_lpDiag_mul_lpShift (T : DyadicG → (K →L[ℂ] K)) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ g, ‖T g‖ ≤ M) (h : DyadicG) :
    lpCompress₀ K (lpDiag T M hM hT * lpShift h) = if h = 0 then T 0 else 0 := by
  ext v
  rw [lpCompress₀_apply, mul_apply_eq_comp, lpDiag_apply, lpShift_single, zero_add,
    lp.single_apply, Pi.single_apply]
  by_cases hh : h = 0
  · subst hh; simp
  · have hne : (0 : DyadicG) ≠ h := Ne.symm hh
    simp [hh, hne]

end CrossedSpaceCompressLemmas

end CrossedSpace

/-! ### Section 4: Crossed Product `N ⋊_σ G` and Bounded Modular Data -/

section CrossedProduct

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Crossed-product representation $\pi(x)$ acting on $\ell^2(G, K)$ by
$(\pi(x) \xi)(g) = U(-g) x U(g) (\xi(g))$. -/
def crossedRep (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) :
    (K →L[ℂ] K) →⋆ₐ[ℂ] (HaagerupSpace K →L[ℂ] HaagerupSpace K) where
  toFun x := lpDiag (fun g ↦ U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g))
    ‖x‖ (norm_nonneg x) fun g ↦ by
      calc ‖U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)‖
          ≤ ‖U_mod (-dyadicToReal g) * x‖ * ‖U_mod (dyadicToReal g)‖ := norm_mul_le _ _
        _ ≤ ‖U_mod (-dyadicToReal g)‖ * ‖x‖ * ‖U_mod (dyadicToReal g)‖ := by
            gcongr; exact norm_mul_le _ _
        _ ≤ 1 * ‖x‖ * 1 := by
            gcongr
            · exact opNorm_le_one_of_unitary (hU_unitary _).2
            · exact opNorm_le_one_of_unitary (hU_unitary _).2
        _ = ‖x‖ := by ring
  map_one' := by
    ext ξ g
    rw [lpDiag_apply, mul_one, ← hU_star, (hU_unitary _).2]; rfl
  map_mul' x y := by
    ext ξ g
    have hmid : U_mod (dyadicToReal g) * U_mod (-dyadicToReal g) = 1 := by
      rw [← hU_star]; exact (hU_unitary _).1
    have hassoc : U_mod (-dyadicToReal g) * (x * y) * U_mod (dyadicToReal g) =
        (U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) *
          (U_mod (-dyadicToReal g) * y * U_mod (dyadicToReal g)) := by
      calc U_mod (-dyadicToReal g) * (x * y) * U_mod (dyadicToReal g)
          = U_mod (-dyadicToReal g) * x * 1 * y * U_mod (dyadicToReal g) := by
            simp only [mul_one, mul_assoc]
        _ = U_mod (-dyadicToReal g) * x * (U_mod (dyadicToReal g) * U_mod (-dyadicToReal g)) *
              y * U_mod (dyadicToReal g) := by rw [hmid]
        _ = _ := by simp only [mul_assoc]
    change (U_mod (-dyadicToReal g) * (x * y) * U_mod (dyadicToReal g)) (ξ g) =
      ((U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) *
        (U_mod (-dyadicToReal g) * y * U_mod (dyadicToReal g))) (ξ g)
    rw [hassoc]
  map_zero' := by ext ξ g; simp
  map_add' x y := by ext ξ g; simp [mul_add, add_mul]
  commutes' c := by
    ext ξ g
    have hmid : U_mod (-dyadicToReal g) * U_mod (dyadicToReal g) = 1 := by
      rw [← hU_star]; exact (hU_unitary _).2
    simp only [Algebra.algebraMap_eq_smul_one, lpDiag_apply, smul_apply, lp.coeFn_smul,
      Pi.smul_apply, one_apply_eq_self, mul_smul_comm, smul_mul_assoc, mul_one, hmid]
  map_star' x := by
    rw [star_lpDiag]; ext ξ g
    simp only [lpDiag_apply, star_mul, hU_star, neg_neg, mul_assoc]

/-- Coordinate evaluation of `crossedRep`. -/
@[simp] theorem crossedRep_apply (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (x : K →L[ℂ] K) (ξ : HaagerupSpace K) (g : DyadicG) :
    crossedRep U_mod hU_unitary hU_star x ξ g =
      (U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) (ξ g) := rfl
/-- Compressing `crossedRep ... x` to the `0`-coordinate recovers `x`. -/
theorem lpCompress₀_crossedRep (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (hU_zero : U_mod 0 = 1)
    (x : K →L[ℂ] K) :
    lpCompress₀ K (crossedRep U_mod hU_unitary hU_star x) = x := by
  ext v; rw [lpCompress₀_apply, crossedRep_apply, map_zero, neg_zero, hU_zero, one_mul, mul_one]
  simp
/-- Covariance relation $\lambda_h \pi(x) \lambda_{-h} = \pi(U(h) x U(-h))$. -/
theorem lpShift_mul_crossedRep_mul_lpShift (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (h : DyadicG) (x : K →L[ℂ] K) :
    lpShift h * crossedRep U_mod hU_unitary hU_star x * lpShift (-h) =
      crossedRep U_mod hU_unitary hU_star
        (U_mod (dyadicToReal h) * x * U_mod (-dyadicToReal h)) := by
  ext ξ g
  have h1 : U_mod (-dyadicToReal (g - h)) = U_mod (-dyadicToReal g) * U_mod (dyadicToReal h) := by
    rw [map_sub, neg_sub, sub_eq_add_neg, add_comm, hU_add]
  have h2 : U_mod (dyadicToReal (g - h)) = U_mod (-dyadicToReal h) * U_mod (dyadicToReal g) := by
    rw [map_sub, sub_eq_neg_add, hU_add]
  have heq : U_mod (-dyadicToReal (g - h)) * x * U_mod (dyadicToReal (g - h)) =
      U_mod (-dyadicToReal g) * (U_mod (dyadicToReal h) * x * U_mod (-dyadicToReal h)) *
        U_mod (dyadicToReal g) := by
    rw [h1, h2]; simp only [mul_assoc]
  simpa only [mul_apply_eq_comp, lpShift_apply, crossedRep_apply, sub_neg_eq_add,
    sub_add_cancel] using congrArg (fun f : K →L[ℂ] K ↦ f (ξ g)) heq
/-- Conjugating `crossedRep ... x` by `lpDiagConst (U_mod t)` implements the modular flow on `x`. -/
theorem lpDiagConst_U_mul_crossedRep (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (t : ℝ) (x : K →L[ℂ] K) :
    lpDiagConst (U_mod t) * crossedRep U_mod hU_unitary hU_star x * lpDiagConst (U_mod (-t)) =
      crossedRep U_mod hU_unitary hU_star (U_mod t * x * U_mod (-t)) := by
  ext ξ g
  simp only [mul_apply_eq_comp, lpDiagConst_apply, crossedRep_apply]
  have hcomm (s r : ℝ) : U_mod s * U_mod r = U_mod r * U_mod s := by
    rw [← hU_add, ← hU_add, add_comm]
  have heq : U_mod t * (U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) * U_mod (-t) =
      U_mod (-dyadicToReal g) * (U_mod t * x * U_mod (-t)) * U_mod (dyadicToReal g) := by
    calc U_mod t * (U_mod (-dyadicToReal g) * x * U_mod (dyadicToReal g)) * U_mod (-t)
        = (U_mod t * U_mod (-dyadicToReal g)) * x * (U_mod (dyadicToReal g) * U_mod (-t)) := by
          simp only [mul_assoc]
      _ = (U_mod (-dyadicToReal g) * U_mod t) * x * (U_mod (-t) * U_mod (dyadicToReal g)) := by
          rw [hcomm t (-dyadicToReal g), hcomm (dyadicToReal g) (-t)]
      _ = _ := by simp only [mul_assoc]
  exact congrArg (fun f : K →L[ℂ] K ↦ f (ξ g)) heq

/-- Generating set of the crossed-product von Neumann algebra $N \rtimes_\sigma G$. -/
def crossedGenSet (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) :
    Set (HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
  (crossedRep U_mod hU_unitary hU_star '' (N : Set (K →L[ℂ] K))) ∪ Set.range (lpShift (K := K))
/-- Crossed-product von Neumann algebra $\tilde{N} = N \rtimes_\sigma G$ on `HaagerupSpace K`. -/
def crossedVNA (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) :
    VonNeumannAlgebra (HaagerupSpace K) :=
  VonNeumannAlgebra.adjoin (crossedGenSet N U_mod hU_unitary hU_star)
/-- Definitional unfolding of `crossedVNA`. -/
theorem crossedVNA_def (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) :
    crossedVNA N U_mod hU_unitary hU_star =
      VonNeumannAlgebra.adjoin (crossedGenSet N U_mod hU_unitary hU_star) := rfl
/-- Every represented element `crossedRep ... x` with `x ∈ N` belongs to `crossedVNA`. -/
theorem crossedRep_mem_crossedVNA (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) {x : K →L[ℂ] K} (hx : x ∈ N) :
    crossedRep U_mod hU_unitary hU_star x ∈ crossedVNA N U_mod hU_unitary hU_star :=
  VonNeumannAlgebra.subset_adjoin _ (Or.inl ⟨x, hx, rfl⟩)
/-- Every dyadic translation unitary `lpShift h` belongs to `crossedVNA`. -/
theorem lpShift_mem_crossedVNA (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (h : DyadicG) :
    lpShift (K := K) h ∈ crossedVNA N U_mod hU_unitary hU_star :=
  VonNeumannAlgebra.subset_adjoin _ (Or.inr ⟨h, rfl⟩)

/-- Every element of `StarAlgebra.adjoin ℂ (crossedGenSet ...)` is a finite linear combination
of monomials `π(x) * λ(h)` with `x ∈ N`. -/
theorem mem_starAlgebraAdjoin_crossedGenSet (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    {s : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hs : s ∈ StarAlgebra.adjoin ℂ (crossedGenSet N U_mod hU_unitary hU_star)) :
    s ∈ Submodule.span ℂ {T | ∃ (x : K →L[ℂ] K) (_ : x ∈ N) (h : DyadicG),
      T = crossedRep U_mod hU_unitary hU_star x * lpShift h} := by
  let S₀ : Set (HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
    {T | ∃ (x : K →L[ℂ] K) (_ : x ∈ N) (h : DyadicG),
      T = crossedRep U_mod hU_unitary hU_star x * lpShift h}
  let L : Submodule ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K) := Submodule.span ℂ S₀
  have hS₀_mul (A B : HaagerupSpace K →L[ℂ] HaagerupSpace K) (hA : A ∈ S₀) (hB : B ∈ S₀) :
      A * B ∈ S₀ := by
    rcases hA with ⟨x, hx, h₁, rfl⟩; rcases hB with ⟨y, hy, h₂, rfl⟩
    refine ⟨x * (U_mod (dyadicToReal h₁) * y * U_mod (-dyadicToReal h₁)),
      N.mul_mem hx (hU_N _ y hy), h₁ + h₂, ?_⟩
    rw [map_mul, lpShift_add, ← lpShift_mul_crossedRep_mul_lpShift U_mod hU_unitary hU_star hU_add]
    have hinv : lpShift (K := K) (-h₁) * lpShift h₁ = 1 := by
      rw [← lpShift_add, neg_add_cancel, lpShift_zero]
    calc crossedRep U_mod hU_unitary hU_star x * lpShift h₁ *
            (crossedRep U_mod hU_unitary hU_star y * lpShift h₂)
        = crossedRep U_mod hU_unitary hU_star x * lpShift h₁ *
            crossedRep U_mod hU_unitary hU_star y * 1 * lpShift h₂ := by
          simp only [mul_one, mul_assoc]
      _ = crossedRep U_mod hU_unitary hU_star x * lpShift h₁ *
            crossedRep U_mod hU_unitary hU_star y * (lpShift (-h₁) * lpShift h₁) * lpShift h₂ := by
          rw [hinv]
      _ = _ := by simp only [mul_assoc]
  have hS₀_star (A : HaagerupSpace K →L[ℂ] HaagerupSpace K) (hA : A ∈ S₀) : star A ∈ S₀ := by
    rcases hA with ⟨x, hx, h, rfl⟩
    refine ⟨U_mod (-dyadicToReal h) * star x * U_mod (dyadicToReal h),
      by simpa using hU_N (-dyadicToReal h) (star x) (star_mem hx), -h, ?_⟩
    rw [star_mul, star_lpShift, ← map_star]
    have hcov := lpShift_mul_crossedRep_mul_lpShift U_mod hU_unitary hU_star hU_add (-h) (star x)
    simp only [map_neg, neg_neg] at hcov
    have hinv : lpShift (K := K) h * lpShift (-h) = 1 := by
      rw [← lpShift_add, add_neg_cancel, lpShift_zero]
    rw [← hcov, mul_assoc, mul_assoc, hinv, mul_one]
  let A_star : StarSubalgebra ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
    { carrier := L
      mul_mem' := fun {a b} ha hb ↦ by
        induction ha using Submodule.span_induction with
        | mem u hu =>
          induction hb using Submodule.span_induction with
          | mem v hv => exact Submodule.subset_span (hS₀_mul u v hu hv)
          | zero => simp
          | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact L.add_mem ih₁ ih₂
          | smul c _ _ ih => rw [mul_smul_comm]; exact L.smul_mem c ih
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact L.add_mem ih₁ ih₂
        | smul c _ _ ih => rw [smul_mul_assoc]; exact L.smul_mem c ih
      one_mem' := Submodule.subset_span ⟨1, N.one_mem, 0, by simp⟩
      add_mem' := fun ha hb ↦ L.add_mem ha hb
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact L.smul_mem c (Submodule.subset_span ⟨1, N.one_mem, 0, by simp⟩)
      star_mem' := fun {a} ha ↦ by
        induction ha using Submodule.span_induction with
        | mem u hu => exact Submodule.subset_span (hS₀_star u hu)
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [star_add]; exact L.add_mem ih₁ ih₂
        | smul c _ _ ih => rw [star_smul]; exact L.smul_mem (star c) ih }
  exact (StarAlgebra.adjoin_le (S := A_star) (by
    rintro T (⟨x, hx, rfl⟩ | ⟨h, rfl⟩)
    · exact Submodule.subset_span ⟨x, hx, 0, by simp⟩
    · exact Submodule.subset_span ⟨1, N.one_mem, h, by simp⟩)) hs

/-- `lpCompress₀` maps the entire crossed-product von Neumann algebra `crossedVNA` into `N`. -/
theorem lpCompress₀_mem_of_mem_crossedVNA (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    lpCompress₀ K y ∈ N := by
  have hmem_adjoin (s : HaagerupSpace K →L[ℂ] HaagerupSpace K)
      (hs : s ∈ StarAlgebra.adjoin ℂ (crossedGenSet N U_mod hU_unitary hU_star)) :
      lpCompress₀ K s ∈ N := by
    have hsp := mem_starAlgebraAdjoin_crossedGenSet N U_mod hU_unitary hU_star hU_add hU_N hs
    clear hs
    induction hsp using Submodule.span_induction with
    | mem T hT =>
      rcases hT with ⟨x, hx, h, rfl⟩
      have hcmp : lpCompress₀ K (crossedRep U_mod hU_unitary hU_star x * lpShift h) =
          if h = 0 then x else 0 := by
        ext v
        rw [lpCompress₀_apply, mul_apply_eq_comp, crossedRep_apply, lpShift_single, zero_add,
          lp.single_apply, Pi.single_apply]
        by_cases hh : h = 0
        · subst hh; simp [hU_zero]
        · have hne : (0 : DyadicG) ≠ h := Ne.symm hh
          simp [hh, hne]
      rw [hcmp]; split_ifs <;> [exact hx; exact N.zero_mem]
    | zero => simp
    | add _ _ _ _ iha ihb => rw [map_add]; exact N.add_mem iha ihb
    | smul c _ _ iha => rw [map_smul]; exact N.smul_mem iha c
  rw [← N.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro B hB
  ext v
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [dist_eq_norm]
  let δ : ℝ := ε / (‖B‖ + 2)
  have hδ : 0 < δ := div_pos hε (by linarith [norm_nonneg B])
  let vecs : Fin 2 → HaagerupSpace K :=
    ![lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v,
      lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) (B v)]
  obtain ⟨s, hs, happrox⟩ :=
    VonNeumannAlgebra.exists_forall_norm_sub_apply_lt_of_mem_adjoin hy vecs hδ
  have hcomm_s : lpCompress₀ K s * B = B * lpCompress₀ K s :=
    (VonNeumannAlgebra.mem_commutant_iff.mp hB) (lpCompress₀ K s) (hmem_adjoin s hs)
  have h0 : ‖lpCompress₀ K y v - lpCompress₀ K s v‖ < δ := by
    rw [lpCompress₀_apply, lpCompress₀_apply]
    exact (lp.norm_apply_le_norm (by norm_num)
      (y (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v) -
        s (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) v)) (0 : DyadicG)).trans_lt
      (happrox 0)
  have h1 : ‖lpCompress₀ K y (B v) - lpCompress₀ K s (B v)‖ < δ := by
    rw [lpCompress₀_apply, lpCompress₀_apply]
    exact (lp.norm_apply_le_norm (by norm_num)
      (y (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) (B v)) -
        s (lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) (B v))) (0 : DyadicG)).trans_lt
      (happrox 1)
  have hdiff : (B * lpCompress₀ K y) v - (lpCompress₀ K y * B) v =
      B (lpCompress₀ K y v - lpCompress₀ K s v) -
        (lpCompress₀ K y (B v) - lpCompress₀ K s (B v)) := by
    have hs_v : B (lpCompress₀ K s v) = lpCompress₀ K s (B v) :=
      (congrArg (fun f : K →L[ℂ] K ↦ f v) hcomm_s).symm
    simp only [mul_apply_eq_comp, map_sub, hs_v]; abel
  rw [hdiff]
  calc ‖B (lpCompress₀ K y v - lpCompress₀ K s v) -
          (lpCompress₀ K y (B v) - lpCompress₀ K s (B v))‖
      ≤ ‖B (lpCompress₀ K y v - lpCompress₀ K s v)‖ +
          ‖lpCompress₀ K y (B v) - lpCompress₀ K s (B v)‖ := norm_sub_le _ _
    _ ≤ ‖B‖ * ‖lpCompress₀ K y v - lpCompress₀ K s v‖ +
          ‖lpCompress₀ K y (B v) - lpCompress₀ K s (B v)‖ := by gcongr; exact B.le_opNorm _
    _ ≤ ‖B‖ * δ + δ := by gcongr
    _ = (‖B‖ + 1) * δ := by ring
    _ ≤ (‖B‖ + 2) * δ := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε (by linarith [norm_nonneg B])

/-- Conjugation by `lpDiagConst (U_mod t)` preserves `crossedVNA`. -/
theorem lpDiagConst_U_conj_mem_crossedVNA (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    (t : ℝ) {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    lpDiagConst (U_mod t) * y * lpDiagConst (U_mod (-t)) ∈
      crossedVNA N U_mod hU_unitary hU_star := by
  have hu : lpDiagConst (U_mod t) ∈ unitary (HaagerupSpace K →L[ℂ] HaagerupSpace K) := by
    rw [Unitary.mem_iff]
    change star (lpDiagConstHom K (U_mod t)) * lpDiagConstHom K (U_mod t) = 1 ∧
      lpDiagConstHom K (U_mod t) * star (lpDiagConstHom K (U_mod t)) = 1
    rw [← map_star, ← map_mul, ← map_mul, (hU_unitary t).2, (hU_unitary t).1, map_one]
    exact ⟨rfl, rfl⟩
  have hstar_eq : star (lpDiagConst (U_mod t)) = lpDiagConst (U_mod (-t)) := by
    change star (lpDiagConstHom K (U_mod t)) = lpDiagConstHom K (U_mod (-t))
    rw [← map_star, hU_star]
  rw [← hstar_eq]
  refine VonNeumannAlgebra.conj_mem_adjoin hu ?_ hy
  rintro T (⟨x, hx, rfl⟩ | ⟨h, rfl⟩)
  · rw [hstar_eq, lpDiagConst_U_mul_crossedRep U_mod hU_unitary hU_star hU_add]
    exact Or.inl ⟨U_mod t * x * U_mod (-t), hU_N t x hx, rfl⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [hstar_eq, ← (lpShift_commute_lpDiagConst h (U_mod t)).eq, mul_assoc]
    have hcancel : lpDiagConstHom K (U_mod t) * lpDiagConstHom K (U_mod (-t)) = 1 := by
      rw [← map_mul, ← hU_star, (hU_unitary t).1, map_one]
    change lpShift h = lpShift h * (lpDiagConstHom K (U_mod t) * lpDiagConstHom K (U_mod (-t)))
    rw [hcancel, mul_one]

/-- The vacuum vector $\tilde{\Omega} = \delta_0 \otimes \Omega \in \ell^2(G, K)$. -/
def crossedOmega (Ω : K) : HaagerupSpace K :=
  lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) Ω
omit [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- Definitional unfolding of `crossedOmega Ω`. -/
theorem crossedOmega_def (Ω : K) :
    crossedOmega Ω = lp.single (E := fun _ : DyadicG ↦ K) 2 (0 : DyadicG) Ω := rfl
omit [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- The vacuum vector `crossedOmega Ω` has the same norm as `Ω`. -/
@[simp] theorem norm_crossedOmega (Ω : K) : ‖crossedOmega Ω‖ = ‖Ω‖ :=
  lp.norm_single (E := fun _ : DyadicG ↦ K) (by norm_num) (0 : DyadicG) Ω

/-- The modular conjugation $\tilde{J} : K' \to K'$ on $\ell^2(G, K)$ given by
$(\tilde{J} \xi)(g) = U(-g) (J (\xi(-g)))$. -/
def crossedJ (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (ξ : HaagerupSpace K) : HaagerupSpace K :=
  ⟨fun g ↦ U_mod (-dyadicToReal g) (J (ξ (-g))), by
    change Memℓp (fun g : DyadicG ↦ U_mod (-dyadicToReal g) (J (ξ (-g)))) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have hbase := ((Equiv.neg DyadicG).summable_iff
      (f := fun g : DyadicG ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
      ((lp.memℓp ξ).summable (by norm_num))
    refine hbase.congr fun g ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply,
      norm_eq_of_unitary_apply (hU_unitary _).2, norm_eq_of_antilinear_inner hJ_inner]⟩
/-- Coordinate evaluation of `crossedJ`. -/
@[simp] theorem crossedJ_apply (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (ξ : HaagerupSpace K) (g : DyadicG) :
    crossedJ U_mod J hJ_inner hU_unitary ξ g = U_mod (-dyadicToReal g) (J (ξ (-g))) := rfl
/-- `crossedJ` is additive. -/
theorem crossedJ_add (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (ξ η : HaagerupSpace K) :
    crossedJ U_mod J hJ_inner hU_unitary (ξ + η) =
      crossedJ U_mod J hJ_inner hU_unitary ξ + crossedJ U_mod J hJ_inner hU_unitary η := by
  ext g; simp [hJ_add]
/-- `crossedJ` is conjugate-linear for complex scalar multiplication. -/
theorem crossedJ_smul (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (c : ℂ) (ξ : HaagerupSpace K) :
    crossedJ U_mod J hJ_inner hU_unitary (c • ξ) =
      star c • crossedJ U_mod J hJ_inner hU_unitary ξ := by ext g; simp [hJ_smul]
/-- `crossedJ` conjugates inner products on `HaagerupSpace K`. -/
theorem crossedJ_inner (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (ξ η : HaagerupSpace K) :
    ⟪crossedJ U_mod J hJ_inner hU_unitary ξ,
      crossedJ U_mod J hJ_inner hU_unitary η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : DyadicG ↦ K)
    (crossedJ U_mod J hJ_inner hU_unitary ξ) (crossedJ U_mod J hJ_inner hU_unitary η)
  have h2 := (Equiv.neg DyadicG).hasSum_iff.mpr
    (lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : DyadicG ↦ K) η ξ)
  refine h1.unique (h2.congr_fun fun g ↦ ?_)
  simp only [Function.comp_apply, Equiv.neg_apply, crossedJ_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp, (hU_unitary _).2, one_apply_eq_self, hJ_inner]
/-- Continuity of `crossedJ`. -/
theorem continuous_crossedJ (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1) :
    Continuous (crossedJ U_mod J hJ_inner hU_unitary) :=
  Isometry.continuous fun ξ η ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ← antiConj_sub_vec (crossedJ_add U_mod J hJ_add hJ_inner hU_unitary)
        (crossedJ_smul U_mod J hJ_smul hJ_inner hU_unitary),
      norm_eq_of_antilinear_inner (crossedJ_inner U_mod J hJ_inner hU_unitary)]
/-- `crossedJ` is involutive when `J` is involutive and commutes with `U_mod`. -/
theorem crossedJ_invol (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : K, J (J x) = x)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
    (ξ : HaagerupSpace K) :
    crossedJ U_mod J hJ_inner hU_unitary (crossedJ U_mod J hJ_inner hU_unitary ξ) = ξ := by
  ext g; rw [crossedJ_apply, crossedJ_apply, map_neg, neg_neg, hU_J, hJ_invol,
    ← mul_apply_eq_comp, ← hU_star, (hU_unitary _).2, one_apply_eq_self, neg_neg]
/-- `crossedJ` fixes the vacuum vector `crossedOmega Ω`. -/
theorem crossedJ_omega (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K) (Ω : K)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_Ω : J Ω = Ω)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_zero : U_mod 0 = 1) :
    crossedJ U_mod J hJ_inner hU_unitary (crossedOmega Ω) = crossedOmega Ω := by
  ext g; rw [crossedJ_apply, crossedOmega, lp.single_apply, lp.single_apply, Pi.single_apply,
    Pi.single_apply]
  by_cases hg : g = 0
  · subst hg; simp [hJ_Ω, hU_zero]
  · have hng : -g ≠ 0 := neg_ne_zero.mpr hg; simp [hg, hng, antiConj_zero_vec hJ_smul]
/-- `crossedJ` intertwines `lpDiagConst H_mod` with `2 - lpDiagConst H_mod`. -/
theorem crossedJ_H (H_mod : K →L[ℂ] K) (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hJ_H : ∀ x : K, J (H_mod x) = ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) (J x))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_H : ∀ t : ℝ, U_mod t * H_mod = H_mod * U_mod t)
    (ξ : HaagerupSpace K) :
    crossedJ U_mod J hJ_inner hU_unitary (lpDiagConst H_mod ξ) =
      ((2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - lpDiagConst H_mod)
        (crossedJ U_mod J hJ_inner hU_unitary ξ) := by
  ext g
  simp only [crossedJ_apply, lpDiagConst_apply, hJ_H, sub_apply, smul_apply, one_apply_eq_self,
    map_sub, lp.coeFn_sub, Pi.sub_apply]
  change U_mod (-dyadicToReal g) ((2 : ℝ) • J (ξ (-g))) -
      U_mod (-dyadicToReal g) (H_mod (J (ξ (-g)))) =
    (2 : ℝ) • U_mod (-dyadicToReal g) (J (ξ (-g))) -
      H_mod (U_mod (-dyadicToReal g) (J (ξ (-g))))
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  congr 1; exact congrArg (fun f : K →L[ℂ] K ↦ f (J (ξ (-g)))) (hU_H (-dyadicToReal g))
/-- `crossedJ` commutes with the diagonal modular unitary `lpDiagConst (U_mod t)`. -/
theorem crossedJ_U (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
    (t : ℝ) (ξ : HaagerupSpace K) :
    crossedJ U_mod J hJ_inner hU_unitary (lpDiagConst (U_mod t) ξ) =
      lpDiagConst (U_mod t) (crossedJ U_mod J hJ_inner hU_unitary ξ) := by
  ext g; rw [crossedJ_apply, lpDiagConst_apply, lpDiagConst_apply, crossedJ_apply, hU_J,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← hU_add, ← hU_add, add_comm]

/-- `J̃ N_tilde J̃ ⊆ N_tilde'`: conjugating any element of `crossedVNA` by `crossedJ` yields an
element of its commutant. -/
theorem antiConj_crossedJ_mem_commutant (N : VonNeumannAlgebra K)
    (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hJ_invol : ∀ x : K, J (J x) = x)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
    (hJ_N : ∀ x : K →L[ℂ] K, x ∈ N →
      ∃ y : K →L[ℂ] K, y ∈ N.commutant ∧ ∀ ξ : K, y ξ = J (x (J ξ)))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    antiConj (crossedJ U_mod J hJ_inner hU_unitary)
      (crossedJ_add U_mod J hJ_add hJ_inner hU_unitary)
      (crossedJ_smul U_mod J hJ_smul hJ_inner hU_unitary)
      (crossedJ_inner U_mod J hJ_inner hU_unitary) y ∈
      (crossedVNA N U_mod hU_unitary hU_star).commutant := by
  let J' := crossedJ U_mod J hJ_inner hU_unitary
  have hJ'_add := crossedJ_add U_mod J hJ_add hJ_inner hU_unitary
  have hJ'_smul := crossedJ_smul U_mod J hJ_smul hJ_inner hU_unitary
  have hJ'_inner := crossedJ_inner U_mod J hJ_inner hU_unitary
  have hJ'_invol := crossedJ_invol U_mod J hJ_inner hJ_invol hU_unitary hU_star hU_J
  let M := crossedVNA N U_mod hU_unitary hU_star
  have hgen (T : HaagerupSpace K →L[ℂ] HaagerupSpace K)
      (hT : T ∈ crossedGenSet N U_mod hU_unitary hU_star) :
      antiConj J' hJ'_add hJ'_smul hJ'_inner T ∈ M.commutant := by
    change antiConj J' hJ'_add hJ'_smul hJ'_inner T ∈
      (VonNeumannAlgebra.adjoin (crossedGenSet N U_mod hU_unitary hU_star)).commutant
    rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
    have hcomm_gen (S : HaagerupSpace K →L[ℂ] HaagerupSpace K)
        (hS : S ∈ crossedGenSet N U_mod hU_unitary hU_star) :
        S * antiConj J' hJ'_add hJ'_smul hJ'_inner T =
          antiConj J' hJ'_add hJ'_smul hJ'_inner T * S := by
      rcases hT with ⟨x, hx, rfl⟩ | ⟨h, rfl⟩
      · obtain ⟨x', hx', hx'_eq⟩ := hJ_N x hx
        have hT_eq : antiConj J' hJ'_add hJ'_smul hJ'_inner
            (crossedRep U_mod hU_unitary hU_star x) = lpDiagConst x' := by
          ext ξ g
          dsimp only [J']
          simp only [antiConj_apply, crossedJ_apply, crossedRep_apply, lpDiagConst_apply,
            map_neg, neg_neg, hx'_eq]
          have h1 : (U_mod (dyadicToReal g) * x * U_mod (-dyadicToReal g))
              (U_mod (dyadicToReal g) (J (ξ g))) = U_mod (dyadicToReal g) (x (J (ξ g))) := by
            rw [← hU_star, mul_apply_eq_comp (U_mod _ * x), ← mul_apply_eq_comp (star _),
              (hU_unitary _).2, one_apply_eq_self, mul_apply_eq_comp]
          rw [h1, hU_J, ← mul_apply_eq_comp, ← hU_star, (hU_unitary _).2, one_apply_eq_self]
        rw [hT_eq]
        rcases hS with ⟨a, ha, rfl⟩ | ⟨k, rfl⟩
        · ext ξ g
          simp only [mul_apply_eq_comp, crossedRep_apply, lpDiagConst_apply]
          have ha_g : U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g) ∈ N := by
            simpa using hU_N (-dyadicToReal g) a ha
          exact congrArg (fun f : K →L[ℂ] K ↦ f (ξ g))
            ((VonNeumannAlgebra.mem_commutant_iff.mp hx') _ ha_g)
        · exact (lpShift_commute_lpDiagConst k x').eq
      · have hT_eq (ξ : HaagerupSpace K) (g : DyadicG) :
            antiConj J' hJ'_add hJ'_smul hJ'_inner (lpShift h) ξ g =
              U_mod (dyadicToReal h) (ξ (g + h)) := by
          dsimp only [J']
          simp only [antiConj_apply, crossedJ_apply, lpShift_apply]
          have hneg : -(-g - h) = g + h := by abel
          rw [hneg, hU_J, hJ_invol, ← mul_apply_eq_comp, ← hU_add]
          have harg : -dyadicToReal g + -dyadicToReal (-g - h) = dyadicToReal h := by
            rw [map_sub, map_neg]; ring
          rw [harg]
        rcases hS with ⟨a, _, rfl⟩ | ⟨k, rfl⟩
        · ext ξ g
          simp only [mul_apply_eq_comp, crossedRep_apply, hT_eq]
          have h1 : U_mod (dyadicToReal h) * U_mod (-dyadicToReal (g + h)) =
              U_mod (-dyadicToReal g) := by
            rw [← hU_add, map_add]; congr 1; ring
          have h2 : U_mod (dyadicToReal (g + h)) =
              U_mod (dyadicToReal g) * U_mod (dyadicToReal h) := by
            rw [map_add, hU_add]
          have heq : (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) *
              U_mod (dyadicToReal h) = U_mod (dyadicToReal h) *
                (U_mod (-dyadicToReal (g + h)) * a * U_mod (dyadicToReal (g + h))) := by
            calc (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) * U_mod (dyadicToReal h)
                = U_mod (-dyadicToReal g) * a *
                    (U_mod (dyadicToReal g) * U_mod (dyadicToReal h)) := by simp only [mul_assoc]
              _ = (U_mod (dyadicToReal h) * U_mod (-dyadicToReal (g + h))) * a *
                    U_mod (dyadicToReal (g + h)) := by rw [h1, h2]
              _ = _ := by simp only [mul_assoc]
          exact congrArg (fun f : K →L[ℂ] K ↦ f (ξ (g + h))) heq
        · ext ξ g
          simp only [mul_apply_eq_comp, lpShift_apply, hT_eq]
          have hidx : g - k + h = g + h - k := by abel
          rw [hidx]
    rintro S (hS | hS)
    · exact hcomm_gen S hS
    · rw [Set.mem_star] at hS
      rcases hS with ⟨x, hx, hSx⟩ | ⟨k, hSk⟩
      · have hS_eq : S = crossedRep U_mod hU_unitary hU_star (star x) := by
          rw [← star_star S, ← hSx, ← map_star]
        exact hcomm_gen S (hS_eq ▸ Or.inl ⟨star x, star_mem hx, rfl⟩)
      · have hS_eq : S = lpShift (-k) := by rw [← star_star S, ← hSk, star_lpShift]
        exact hcomm_gen S (hS_eq ▸ Or.inr ⟨-k, rfl⟩)
  have hadj (s : HaagerupSpace K →L[ℂ] HaagerupSpace K)
      (hs : s ∈ StarAlgebra.adjoin ℂ (crossedGenSet N U_mod hU_unitary hU_star)) :
      antiConj J' hJ'_add hJ'_smul hJ'_inner s ∈ M.commutant := by
    let S' : StarSubalgebra ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
      { carrier := {a | antiConj J' hJ'_add hJ'_smul hJ'_inner a ∈ M.commutant}
        mul_mem' := fun {a b} ha hb ↦ by
          change antiConj J' hJ'_add hJ'_smul hJ'_inner (a * b) ∈ M.commutant
          rw [antiConj_mul J' hJ'_add hJ'_smul hJ'_inner hJ'_invol]; exact M.commutant.mul_mem ha hb
        one_mem' := by
          change antiConj J' hJ'_add hJ'_smul hJ'_inner 1 ∈ M.commutant
          rw [antiConj_one J' hJ'_add hJ'_smul hJ'_inner hJ'_invol]; exact M.commutant.one_mem
        add_mem' := fun {a b} ha hb ↦ by
          change antiConj J' hJ'_add hJ'_smul hJ'_inner (a + b) ∈ M.commutant
          rw [antiConj_add]; exact M.commutant.add_mem ha hb
        zero_mem' := by
          change antiConj J' hJ'_add hJ'_smul hJ'_inner 0 ∈ M.commutant
          rw [antiConj_zero]; exact M.commutant.zero_mem
        algebraMap_mem' := fun c ↦ by
          change antiConj J' hJ'_add hJ'_smul hJ'_inner (algebraMap ℂ _ c) ∈ M.commutant
          rw [Algebra.algebraMap_eq_smul_one, antiConj_smul,
            antiConj_one J' hJ'_add hJ'_smul hJ'_inner hJ'_invol]
          exact M.commutant.smul_mem M.commutant.one_mem (star c)
        star_mem' := fun {a} ha ↦ by
          change antiConj J' hJ'_add hJ'_smul hJ'_inner (star a) ∈ M.commutant
          rw [antiConj_star J' hJ'_add hJ'_smul hJ'_inner hJ'_invol]; exact star_mem ha }
    exact (StarAlgebra.adjoin_le (S := S') hgen) hs
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro A hA
  ext1 ξ
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [dist_eq_norm]
  let δ : ℝ := ε / (‖A‖ + 2)
  have hδ : 0 < δ := div_pos hε (by linarith [norm_nonneg A])
  let vecs : Fin 2 → HaagerupSpace K := ![J' ξ, J' (A ξ)]
  obtain ⟨s, hs, happrox⟩ :=
    VonNeumannAlgebra.exists_forall_norm_sub_apply_lt_of_mem_adjoin hy vecs hδ
  have hcomm_s : A * antiConj J' hJ'_add hJ'_smul hJ'_inner s =
      antiConj J' hJ'_add hJ'_smul hJ'_inner s * A :=
    (VonNeumannAlgebra.mem_commutant_iff.mp (hadj s hs)) A hA
  have h0 : ‖antiConj J' hJ'_add hJ'_smul hJ'_inner y ξ -
      antiConj J' hJ'_add hJ'_smul hJ'_inner s ξ‖ < δ := by
    rw [antiConj_apply, antiConj_apply, ← antiConj_sub_vec hJ'_add hJ'_smul,
      norm_eq_of_antilinear_inner hJ'_inner]
    exact happrox 0
  have h1 : ‖antiConj J' hJ'_add hJ'_smul hJ'_inner y (A ξ) -
      antiConj J' hJ'_add hJ'_smul hJ'_inner s (A ξ)‖ < δ := by
    rw [antiConj_apply, antiConj_apply, ← antiConj_sub_vec hJ'_add hJ'_smul,
      norm_eq_of_antilinear_inner hJ'_inner]
    exact happrox 1
  have hdiff : (A * antiConj J' hJ'_add hJ'_smul hJ'_inner y) ξ -
      (antiConj J' hJ'_add hJ'_smul hJ'_inner y * A) ξ =
      A (antiConj J' hJ'_add hJ'_smul hJ'_inner y ξ -
          antiConj J' hJ'_add hJ'_smul hJ'_inner s ξ) -
        (antiConj J' hJ'_add hJ'_smul hJ'_inner y (A ξ) -
          antiConj J' hJ'_add hJ'_smul hJ'_inner s (A ξ)) := by
    have hs_ξ : A (antiConj J' hJ'_add hJ'_smul hJ'_inner s ξ) =
        antiConj J' hJ'_add hJ'_smul hJ'_inner s (A ξ) :=
      congrArg (fun f : HaagerupSpace K →L[ℂ] HaagerupSpace K ↦ f ξ) hcomm_s
    simp only [mul_apply_eq_comp, map_sub, hs_ξ]; abel
  rw [hdiff]
  calc ‖A (antiConj J' hJ'_add hJ'_smul hJ'_inner y ξ -
            antiConj J' hJ'_add hJ'_smul hJ'_inner s ξ) -
          (antiConj J' hJ'_add hJ'_smul hJ'_inner y (A ξ) -
            antiConj J' hJ'_add hJ'_smul hJ'_inner s (A ξ))‖
      ≤ ‖A (antiConj J' hJ'_add hJ'_smul hJ'_inner y ξ -
            antiConj J' hJ'_add hJ'_smul hJ'_inner s ξ)‖ +
          ‖antiConj J' hJ'_add hJ'_smul hJ'_inner y (A ξ) -
            antiConj J' hJ'_add hJ'_smul hJ'_inner s (A ξ)‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖antiConj J' hJ'_add hJ'_smul hJ'_inner y ξ -
          antiConj J' hJ'_add hJ'_smul hJ'_inner s ξ‖ +
          ‖antiConj J' hJ'_add hJ'_smul hJ'_inner y (A ξ) -
            antiConj J' hJ'_add hJ'_smul hJ'_inner s (A ξ)‖ := by gcongr; exact A.le_opNorm _
    _ ≤ ‖A‖ * δ + δ := by gcongr
    _ = (‖A‖ + 1) * δ := by ring
    _ ≤ (‖A‖ + 2) * δ := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε (by linarith [norm_nonneg A])

/-- The vacuum vector $\tilde{\Omega} = \delta_0 \otimes \Omega$ is cyclic for `crossedVNA`
whenever `Ω` is cyclic for `N`. -/
theorem crossedOmega_isCyclic (N : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N) :
    (crossedVNA N U_mod hU_unitary hU_star).IsCyclicVector (crossedOmega Ω) := by
  let M := crossedVNA N U_mod hU_unitary hU_star
  rw [VonNeumannAlgebra.isCyclicVector_iff, eq_top_iff]
  have hsingle (g : DyadicG) (v : K) :
      lp.single (E := fun _ : DyadicG ↦ K) 2 g v ∈ M.cyclicSubspace (crossedOmega Ω) := by
    have hv : v ∈ N.cyclicSubspace Ω := by
      rw [VonNeumannAlgebra.isCyclicVector_iff.mp hΩ_cyc]; trivial
    have hclosed : IsClosed (M.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) :=
      Submodule.isClosed_topologicalClosure _
    have hpre : N.cyclicSubspace Ω ≤
        (M.cyclicSubspace (crossedOmega Ω)).comap (lp.singleContinuousLinearMap ℂ
          (fun _ : DyadicG ↦ K) 2 g).toLinearMap := by
      rw [VonNeumannAlgebra.cyclicSubspace_def]
      refine Submodule.topologicalClosure_minimal _ ?_
        (hclosed.preimage (lp.singleContinuousLinearMap ℂ (fun _ : DyadicG ↦ K) 2 g).continuous)
      rintro _ ⟨x, hx, rfl⟩
      change lp.single (E := fun _ : DyadicG ↦ K) 2 g (x Ω) ∈ M.cyclicSubspace (crossedOmega Ω)
      let y : K →L[ℂ] K := U_mod (dyadicToReal g) * x * U_mod (-dyadicToReal g)
      have hy : y ∈ N := hU_N (dyadicToReal g) x hx
      have heq : (crossedRep U_mod hU_unitary hU_star y * lpShift (K := K) g) (crossedOmega Ω) =
          lp.single (E := fun _ : DyadicG ↦ K) 2 g (x Ω) := by
        ext h
        rw [mul_apply_eq_comp, crossedRep_apply, crossedOmega, lpShift_single, zero_add,
          lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
        split_ifs with hh
        · subst hh
          simp only [y, ← hU_star]
          have hu := (hU_unitary (dyadicToReal h)).2
          calc (star (U_mod (dyadicToReal h)) *
                  (U_mod (dyadicToReal h) * x * star (U_mod (dyadicToReal h))) *
                  U_mod (dyadicToReal h)) Ω
              = ((star (U_mod (dyadicToReal h)) * U_mod (dyadicToReal h)) * x *
                  (star (U_mod (dyadicToReal h)) * U_mod (dyadicToReal h))) Ω := by
                simp only [mul_assoc]
            _ = x Ω := by rw [hu, one_mul, mul_one]
        · simp
      rw [← heq]
      exact Submodule.le_topologicalClosure _ ⟨_, M.mul_mem
        (crossedRep_mem_crossedVNA N U_mod hU_unitary hU_star hy)
        (lpShift_mem_crossedVNA N U_mod hU_unitary hU_star g), rfl⟩
    exact hpre hv
  intro ξ _
  have hclosed : IsClosed (M.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) :=
    Submodule.isClosed_topologicalClosure _
  rw [← SetLike.mem_coe, ← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs⟩ :=
    ((lp.hasSum_single (by norm_num) ξ).eventually (Metric.ball_mem_nhds ξ hε)).exists
  refine ⟨∑ g ∈ s, lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g),
    Submodule.sum_mem _ fun g _ ↦ hsingle g (ξ g), ?_⟩
  rw [dist_comm]; exact hs

/-- The vacuum vector $\tilde{\Omega} = \delta_0 \otimes \Omega$ is separating for `crossedVNA`. -/
theorem crossedOmega_isSeparating (N : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (U_mod : ℝ → (K →L[ℂ] K)) (J : K → K)
    (hJ_add : ∀ x y : K, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hJ_invol : ∀ x : K, J (J x) = x) (hJ_Ω : J Ω = Ω)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
    (hJ_N : ∀ x : K →L[ℂ] K, x ∈ N →
      ∃ y : K →L[ℂ] K, y ∈ N.commutant ∧ ∀ ξ : K, y ξ = J (x (J ξ)))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N) :
    (crossedVNA N U_mod hU_unitary hU_star).IsSeparatingVector (crossedOmega Ω) := by
  let M := crossedVNA N U_mod hU_unitary hU_star
  let J' := crossedJ U_mod J hJ_inner hU_unitary
  have hJ'_add := crossedJ_add U_mod J hJ_add hJ_inner hU_unitary
  have hJ'_smul := crossedJ_smul U_mod J hJ_smul hJ_inner hU_unitary
  have hJ'_inner := crossedJ_inner U_mod J hJ_inner hU_unitary
  have hJ'_cont := continuous_crossedJ U_mod J hJ_add hJ_smul hJ_inner hU_unitary
  have hJ'_invol : ∀ ξ : HaagerupSpace K, J' (J' ξ) = ξ :=
    crossedJ_invol U_mod J hJ_inner hJ_invol hU_unitary hU_star hU_J
  have hJ'_Ω : J' (crossedOmega Ω) = crossedOmega Ω :=
    crossedJ_omega U_mod J Ω hJ_smul hJ_inner hJ_Ω hU_unitary hU_zero
  have hcyc : M.IsCyclicVector (crossedOmega Ω) :=
    crossedOmega_isCyclic N Ω hΩ_cyc U_mod hU_unitary hU_star hU_N
  rw [VonNeumannAlgebra.isSeparatingVector_iff_isCyclicVector_commutant,
    VonNeumannAlgebra.isCyclicVector_iff, eq_top_iff]
  intro ξ _
  have hJξ : J' ξ ∈ (M.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) := by
    rw [VonNeumannAlgebra.isCyclicVector_iff.mp hcyc]; trivial
  have hclosed : IsClosed (M.commutant.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) :=
    Submodule.isClosed_topologicalClosure _
  have hsub : (M.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) ⊆
      J' ⁻¹' (M.commutant.cyclicSubspace (crossedOmega Ω) : Set (HaagerupSpace K)) := by
    rw [VonNeumannAlgebra.cyclicSubspace_def, Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ (hclosed.preimage hJ'_cont)
    rintro _ ⟨y, hy, rfl⟩
    change J' (y (crossedOmega Ω)) ∈ M.commutant.cyclicSubspace (crossedOmega Ω)
    have hmem : antiConj J' hJ'_add hJ'_smul hJ'_inner y ∈ M.commutant :=
      antiConj_crossedJ_mem_commutant N U_mod J hJ_add hJ_smul hJ_inner hJ_invol hU_unitary
        hU_star hU_add hU_J hJ_N hU_N hy
    have heq : antiConj J' hJ'_add hJ'_smul hJ'_inner y (crossedOmega Ω) =
        J' (y (crossedOmega Ω)) := by
      rw [antiConj_apply, hJ'_Ω]
    rw [← heq]
    exact Submodule.le_topologicalClosure _ ⟨_, hmem, rfl⟩
  have hmem := hsub hJξ
  change J' (J' ξ) ∈ M.commutant.cyclicSubspace (crossedOmega Ω) at hmem
  rwa [hJ'_invol] at hmem

/-- **Bounded KMS identity on `crossedVNA`**: for every `y ∈ crossedVNA`,
`√(2 - H̃) (y Ω̃) = √H̃ (J̃ (star y Ω̃))`. -/
theorem crossed_kms (N : VonNeumannAlgebra K) (Ω : K)
    (H_mod : K →L[ℂ] K) (J : K → K) (U_mod : ℝ → (K →L[ℂ] K))
    (hH_sa : IsSelfAdjoint H_mod)
    (hJ_smul : ∀ (c : ℂ) (x : K), J (c • x) = star c • J x)
    (hJ_inner : ∀ x y : K, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hJ_invol : ∀ x : K, J (J x) = x)
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_Ω : ∀ t : ℝ, U_mod t Ω = Ω)
    (hU_J : ∀ (t : ℝ) (ξ : K), J (U_mod t ξ) = U_mod t (J ξ))
    (hU_H : ∀ t : ℝ, U_mod t * H_mod = H_mod * U_mod t)
    (hS_N : ∀ x : K →L[ℂ] K, x ∈ N →
      cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) (x Ω) =
        cfc Real.sqrt H_mod (J ((star x) Ω)))
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    cfc Real.sqrt ((2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - lpDiagConst H_mod)
        (y (crossedOmega Ω)) =
      cfc Real.sqrt (lpDiagConst H_mod)
        (crossedJ U_mod J hJ_inner hU_unitary ((star y) (crossedOmega Ω))) := by
  let H' := lpDiagConst (K := K) H_mod
  let J' := crossedJ U_mod J hJ_inner hU_unitary
  have hJ'_inner : ∀ ξ η : HaagerupSpace K, ⟪J' ξ, J' η⟫_ℂ = ⟪η, ξ⟫_ℂ :=
    crossedJ_inner U_mod J hJ_inner hU_unitary
  have hJ'_invol : ∀ ξ : HaagerupSpace K, J' (J' ξ) = ξ :=
    crossedJ_invol U_mod J hJ_inner hJ_invol hU_unitary hU_star hU_J
  have h2H_sa : IsSelfAdjoint ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) := by
    rw [IsSelfAdjoint, star_sub, star_smul, star_one, star_trivial, hH_sa.star_eq]
  have hA_eq : cfc Real.sqrt ((2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - H') =
      lpDiagConst (cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod)) := by
    have hsub : (2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - H' =
        lpDiagConst ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) := by
      ext ξ g
      simp only [H', sub_apply, smul_apply, one_apply_eq_self, lpDiagConst_apply,
        lp.coeFn_sub, Pi.sub_apply]
      rfl
    rw [hsub]
    exact (lpDiagConst_cfc_real Real.sqrt h2H_sa Real.continuous_sqrt.continuousOn).symm
  have hB_eq : cfc Real.sqrt H' = lpDiagConst (cfc Real.sqrt H_mod) :=
    (lpDiagConst_cfc_real Real.sqrt hH_sa Real.continuous_sqrt.continuousOn).symm
  let A := cfc Real.sqrt ((2 : ℝ) • (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) - H')
  let B := cfc Real.sqrt H'
  have hA_sa : IsSelfAdjoint A := cfc_predicate _ _
  have hB_sa : IsSelfAdjoint B := cfc_predicate _ _
  have hmon (x : K →L[ℂ] K) (hx : x ∈ N) (h : DyadicG) :
      A ((crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h) (crossedOmega Ω)) =
        B (J' ((star (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h))
          (crossedOmega Ω))) := by
    have hU_comm_sqrt (t : ℝ) :
        Commute (U_mod t) (cfc Real.sqrt H_mod) ∧
          Commute (U_mod t) (cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod)) := by
      have hc1 : Commute (U_mod t) H_mod := hU_H t
      have hc2 : Commute (U_mod t) ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) :=
        ((Commute.one_right (U_mod t)).smul_right (2 : ℝ)).sub_right hc1
      exact ⟨(hc1.symm.cfc_real Real.sqrt).symm, (hc2.symm.cfc_real Real.sqrt).symm⟩
    ext g
    dsimp only [A, B, J']
    rw [hA_eq, hB_eq, lpDiagConst_apply, lpDiagConst_apply, mul_apply_eq_comp, crossedRep_apply,
      crossedOmega, lpShift_single, zero_add, lp.single_apply, Pi.single_apply, crossedJ_apply,
      star_mul, star_lpShift, ← map_star, mul_apply_eq_comp (lpShift (-h)), lpShift_apply,
      crossedRep_apply, lp.single_apply, Pi.single_apply]
    have hcond : (-g - -h = 0) ↔ (g = h) :=
      ⟨fun heq ↦ neg_add_eq_zero.mp (by simpa [sub_neg_eq_add] using heq),
        fun heq ↦ by subst heq; simp⟩
    by_cases hg : g = h
    · subst hg
      have h0 : -g - -g = 0 := sub_self _
      simp only [ite_true, h0, map_zero, neg_zero, hU_zero, one_mul, mul_one, mul_apply_eq_comp,
        hU_Ω]
      have hcA : cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod)
          (U_mod (-dyadicToReal g) (x Ω)) =
          U_mod (-dyadicToReal g) (cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H_mod) (x Ω)) :=
        (congrArg (fun f : K →L[ℂ] K ↦ f (x Ω)) (hU_comm_sqrt (-dyadicToReal g)).2.eq).symm
      have hcB : cfc Real.sqrt H_mod (U_mod (-dyadicToReal g) (J (star x Ω))) =
          U_mod (-dyadicToReal g) (cfc Real.sqrt H_mod (J (star x Ω))) :=
        (congrArg (fun f : K →L[ℂ] K ↦ f (J (star x Ω))) (hU_comm_sqrt (-dyadicToReal g)).1.eq).symm
      rw [hcA, hcB, hS_N x hx]
    · have hne : -g - -h ≠ 0 := mt hcond.mp hg
      simp only [hg, hne, ite_false, map_zero, antiConj_zero_vec hJ_smul]
  have hinner_s (s : HaagerupSpace K →L[ℂ] HaagerupSpace K)
      (hs : s ∈ StarAlgebra.adjoin ℂ (crossedGenSet N U_mod hU_unitary hU_star))
      (ξ : HaagerupSpace K) :
      ⟪A ξ, s (crossedOmega Ω)⟫_ℂ = ⟪crossedOmega Ω, s (J' (B ξ))⟫_ℂ := by
    have hsp := mem_starAlgebraAdjoin_crossedGenSet N U_mod hU_unitary hU_star hU_add hU_N hs
    clear hs
    induction hsp using Submodule.span_induction with
    | mem T hT =>
      rcases hT with ⟨x, hx, h, rfl⟩
      calc ⟪A ξ, (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h) (crossedOmega Ω)⟫_ℂ
          = ⟪ξ, A ((crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h)
              (crossedOmega Ω))⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
              hA_sa.star_eq]
        _ = ⟪ξ, B (J' ((star (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h))
              (crossedOmega Ω)))⟫_ℂ := by rw [hmon x hx h]
        _ = ⟪B ξ, J' ((star (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h))
              (crossedOmega Ω))⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
              hB_sa.star_eq]
        _ = ⟪(star (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h)) (crossedOmega Ω),
              J' (B ξ)⟫_ℂ := by
            have hinv := hJ'_inner (J' (B ξ))
              ((star (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h))
                (crossedOmega Ω))
            rwa [hJ'_invol] at hinv
        _ = ⟪crossedOmega Ω, (crossedRep U_mod hU_unitary hU_star x * lpShift (K := K) h)
              (J' (B ξ))⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    | zero => simp
    | add _ _ _ _ iha ihb => simp [iha, ihb]
    | smul _ _ _ iha => simp [iha]
  apply ext_inner_left ℂ
  intro ξ
  have hinner_y : ⟪A ξ, y (crossedOmega Ω)⟫_ℂ = ⟪crossedOmega Ω, y (J' (B ξ))⟫_ℂ := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [dist_eq_norm]
    let C : ℝ := ‖A ξ‖ + ‖crossedOmega Ω‖ + 1
    have hC : 0 < C := by positivity
    let δ : ℝ := ε / C
    let vecs : Fin 2 → HaagerupSpace K := ![crossedOmega Ω, J' (B ξ)]
    obtain ⟨s, hs, happrox⟩ :=
      VonNeumannAlgebra.exists_forall_norm_sub_apply_lt_of_mem_adjoin hy vecs (div_pos hε hC)
    have hdiff : ⟪A ξ, y (crossedOmega Ω)⟫_ℂ - ⟪crossedOmega Ω, y (J' (B ξ))⟫_ℂ =
        ⟪A ξ, y (crossedOmega Ω) - s (crossedOmega Ω)⟫_ℂ -
          ⟪crossedOmega Ω, y (J' (B ξ)) - s (J' (B ξ))⟫_ℂ := by
      rw [inner_sub_right, inner_sub_right, hinner_s s hs ξ]; ring
    rw [hdiff]
    calc ‖⟪A ξ, y (crossedOmega Ω) - s (crossedOmega Ω)⟫_ℂ -
            ⟪crossedOmega Ω, y (J' (B ξ)) - s (J' (B ξ))⟫_ℂ‖
        ≤ ‖⟪A ξ, y (crossedOmega Ω) - s (crossedOmega Ω)⟫_ℂ‖ +
            ‖⟪crossedOmega Ω, y (J' (B ξ)) - s (J' (B ξ))⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖A ξ‖ * ‖y (crossedOmega Ω) - s (crossedOmega Ω)‖ +
            ‖crossedOmega Ω‖ * ‖y (J' (B ξ)) - s (J' (B ξ))‖ := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ ≤ ‖A ξ‖ * δ + ‖crossedOmega Ω‖ * δ := by
          gcongr
          · exact (happrox 0).le
          · exact (happrox 1).le
      _ ≤ C * δ := by
          have : (‖A ξ‖ + ‖crossedOmega Ω‖) * δ ≤ C * δ := by
            gcongr; dsimp [C]; linarith
          linarith
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)
  calc ⟪ξ, A (y (crossedOmega Ω))⟫_ℂ
      = ⟪A ξ, y (crossedOmega Ω)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hA_sa.star_eq]
    _ = ⟪crossedOmega Ω, y (J' (B ξ))⟫_ℂ := hinner_y
    _ = ⟪(star y) (crossedOmega Ω), J' (B ξ)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪B ξ, J' ((star y) (crossedOmega Ω))⟫_ℂ := by
        have hinv := hJ'_inner (J' (B ξ)) ((star y) (crossedOmega Ω))
        rw [hJ'_invol] at hinv; exact hinv.symm
    _ = ⟪ξ, B (J' ((star y) (crossedOmega Ω)))⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          hB_sa.star_eq]

end CrossedProduct

end VonNeumannAlgebra
