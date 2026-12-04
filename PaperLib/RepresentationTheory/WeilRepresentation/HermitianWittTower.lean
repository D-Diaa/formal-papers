module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hermitian Witt Towers and the Complementary Doubling Witt-Index Obstruction

This module develops the linear-algebraic theory of Hermitian $\star$-sesquilinear spaces,
$r$-fold hyperbolic spaces $\mathbb{H}_E^r$, Witt's exact isotropic-rank theorem
$\mathrm{wittIndex}(H_0 \perp \mathbb{H}_E^r) = r$, complementary Hermitian Witt towers of even
and odd dimension parity, and the fundamental Sun–Zhu doubling Witt-index obstruction
$\mathrm{wittIndex}(W_{r_+}^+ \oplus (-W_{r_-}^-)) = r_+ + r_- = (n_+ + n_-)/2 - 1$, following
M. Harris, S. S. Kudla, and W. J. Sweet (*Theta dichotomy for unitary groups*, J. Amer. Math. Soc.
9 (1996), 941–1004), S. S. Kudla and S. Rallis (*On first occurrence in the local theta
correspondence*, Ohio State Univ. Math. Res. Inst. Publ. 11, de Gruyter, 2005, 273–308), and
B. Sun and C.-B. Zhu (*Conservation relations for local theta correspondence*, J. Amer. Math. Soc.
28 (2015), 939–983).

## Main declarations

* **Hermitian sesquilinear forms, hyperbolic spaces, and exact Witt index**:
  `prodFinLinearEquiv`, `diagonalIsotropicMap`, `orthogonalSumSesq`, `hyperbolicPlaneSesq`,
  `hyperbolicSpaceSesq`, `IsAnisotropicSesq`, `IsIsotropicMap`, `SesqIsometry`, `sesqWittIndex`,
  `negHyperbolicSpaceIsometry`, `hyperbolicSpaceJoinIsometry`,
  `isotropicRank_le_of_anisotropic_orthSum`, `sesqWittIndex_orthSum_hyperbolic`,
  `sesqWittIndex_congr`.
* **Complementary Hermitian Witt towers and opposite-difference Witt-index obstruction**:
  `NonNormScalar`, `complexMinusOneNonNorm`, `complexMinusTwoNonNorm`,
  `rankOneHermitianForm`, `binaryNormPlaneForm`, `isAnisotropicSesq_binaryNormPlaneForm`,
  `complexHyperbolicSwapIsometry`, `complexNormPlanePhaseIsometry`,
  `HermitianWittTower`, `ComplementaryWittPair`, `evenComplementaryWittPair`,
  `oddComplementaryWittPair`, `complexSplitEvenWittTower`, `complexAnisotropicPlaneWittTower`,
  `complexEvenComplementaryPair`, `complexOddComplementaryPair`,
  `ComplementaryWittPair.stepDim_parity_eq`, `ComplementaryWittPair.stepDim_add_eq`,
  `ComplementaryWittPair.diffDecompIsometry`, `ComplementaryWittPair.sesqWittIndex_diffForm`,
  `ComplementaryWittPair.sesqWittIndex_diffForm_lt_of_sum_le_two_mul`,
  `complex_ground_isometries_properties`, `complex_ground_wittTowers_dims`.
-/

@[expose] public section

open scoped BigOperators

namespace WeilRepresentation.WittConservationSum

/-! ### 1. Hermitian Sesquilinear Forms, Hyperbolic Spaces, and Exact Witt Index -/

/-- Coordinate concatenation equivalence $(E^{r_1}) \times (E^{r_2}) \simeq_E E^{r_1 + r_2}$. -/
def prodFinLinearEquiv (E : Type*) [Field E] (r₁ r₂ : ℕ) :
    ((Fin r₁ → E) × (Fin r₂ → E)) ≃ₗ[E] (Fin (r₁ + r₂) → E) where
  toFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  invFun f := (fun i₁ ↦ f (finSumFinEquiv (Sum.inl i₁)),
    fun i₂ ↦ f (finSumFinEquiv (Sum.inr i₂)))
  left_inv p := by
    apply Prod.ext
    · ext i₁
      simp
    · ext i₂
      simp
  right_inv f := by
    ext i
    rcases h : finSumFinEquiv.symm i with i₁ | i₂
    · have hi : finSumFinEquiv (Sum.inl i₁) = i := by
        rw [← h, Equiv.apply_symm_apply]
      dsimp only
      rw [h]
      exact congrArg f hi
    · have hi : finSumFinEquiv (Sum.inr i₂) = i := by
        rw [← h, Equiv.apply_symm_apply]
      dsimp only
      rw [h]
      exact congrArg f hi
  map_add' p q := by
    ext i
    rcases h : finSumFinEquiv.symm i with i₁ | i₂
    · simp [h]
    · simp [h]
  map_smul' c p := by
    ext i
    rcases h : finSumFinEquiv.symm i with i₁ | i₂
    · simp [h]
    · simp [h]

/-- Diagonal $E$-linear embedding $\Delta_V : E^v \to E^v \times E^v$, $u \mapsto (u, u)$. -/
def diagonalIsotropicMap (E : Type*) [Field E] (v : ℕ) :
    (Fin v → E) →ₗ[E] (Fin v → E) × (Fin v → E) where
  toFun u := (u, u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp]
theorem diagonalIsotropicMap_apply {E : Type*} [Field E] (v : ℕ) (u : Fin v → E) :
    diagonalIsotropicMap E v u = (u, u) := rfl

/-- The diagonal embedding $E^v \to E^v \times E^v$ is injective. -/
theorem injective_diagonalIsotropicMap {E : Type*} [Field E] (v : ℕ) :
    Function.Injective (diagonalIsotropicMap E v) :=
  fun _ _ h ↦ congrArg Prod.fst h

/-- Standard $r$-dimensional isotropic embedding $E^r \to W_0 \times (E^r \times E^r)$,
$u \mapsto (0, (u, 0))$. -/
def stdHyperbolicIsotropicMap {E : Type*} [Field E] (W₀ : Type*)
    [AddCommGroup W₀] [Module E W₀] (r : ℕ) :
    (Fin r → E) →ₗ[E] W₀ × ((Fin r → E) × (Fin r → E)) where
  toFun u := (0, (u, 0))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem injective_stdHyperbolicIsotropicMap {E : Type*} [Field E]
    {W₀ : Type*} [AddCommGroup W₀] [Module E W₀] (r : ℕ) :
    Function.Injective (stdHyperbolicIsotropicMap (E := E) W₀ r) :=
  fun _ _ h ↦ congrArg (fun p ↦ p.2.1) h

section SesquilinearFoundations

/-- Orthogonal direct sum $H_1 \perp H_2$ of two $\star$-sesquilinear forms on $W_1 \times W_2$. -/
def orthogonalSumSesq {E : Type*} [Field E] [StarRing E]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module E W₁] [AddCommGroup W₂] [Module E W₂]
    (H₁ : W₁ →ₗ⋆[E] W₁ →ₗ[E] E) (H₂ : W₂ →ₗ⋆[E] W₂ →ₗ[E] E) :
    (W₁ × W₂) →ₗ⋆[E] (W₁ × W₂) →ₗ[E] E where
  toFun x :=
    { toFun := fun y ↦ H₁ x.1 y.1 + H₂ x.2 y.2
      map_add' := fun y₁ y₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel
      map_smul' := fun c y ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_eq_mul, mul_add] }
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    change H₁ (x₁ + x₂).1 y.1 + H₂ (x₁ + x₂).2 y.2 =
      (H₁ x₁.1 y.1 + H₂ x₁.2 y.2) + (H₁ x₂.1 y.1 + H₂ x₂.2 y.2)
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.map_add₂]
    abel
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change H₁ (c • x).1 y.1 + H₂ (c • x).2 y.2 = star c * (H₁ x.1 y.1 + H₂ x.2 y.2)
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smulₛₗ₂, starRingEnd_apply, smul_eq_mul,
      mul_add]

@[scoped simp]
theorem orthogonalSumSesq_apply {E : Type*} [Field E] [StarRing E]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module E W₁] [AddCommGroup W₂] [Module E W₂]
    (H₁ : W₁ →ₗ⋆[E] W₁ →ₗ[E] E) (H₂ : W₂ →ₗ⋆[E] W₂ →ₗ[E] E) (x y : W₁ × W₂) :
    orthogonalSumSesq H₁ H₂ x y = H₁ x.1 y.1 + H₂ x.2 y.2 := rfl

/-- Orthogonal direct sums of Hermitian sesquilinear forms are Hermitian. -/
theorem isSymm_orthogonalSumSesq {E : Type*} [Field E] [StarRing E]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module E W₁] [AddCommGroup W₂] [Module E W₂]
    {H₁ : W₁ →ₗ⋆[E] W₁ →ₗ[E] E} {H₂ : W₂ →ₗ⋆[E] W₂ →ₗ[E] E}
    (h₁ : H₁.IsSymm) (h₂ : H₂.IsSymm) : (orthogonalSumSesq H₁ H₂).IsSymm := by
  rw [LinearMap.isSymm_def] at h₁ h₂ ⊢
  intro x y
  simp only [orthogonalSumSesq_apply, starRingEnd_apply] at h₁ h₂ ⊢
  rw [star_add, h₁ x.1 y.1, h₂ x.2 y.2]

/-- Negating a Hermitian sesquilinear form preserves Hermitian symmetry. -/
theorem isSymm_neg_sesq {E : Type*} [Field E] [StarRing E]
    {W : Type*} [AddCommGroup W] [Module E W]
    {H : W →ₗ⋆[E] W →ₗ[E] E} (hH : H.IsSymm) : (-H).IsSymm := by
  rw [LinearMap.isSymm_def] at hH ⊢
  intro x y
  simp only [LinearMap.neg_apply, map_neg]
  rw [hH x y]

/-- Orthogonal direct sums of left-separating sesquilinear forms are left-separating. -/
theorem separatingLeft_orthogonalSumSesq {E : Type*} [Field E] [StarRing E]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module E W₁] [AddCommGroup W₂] [Module E W₂]
    {H₁ : W₁ →ₗ⋆[E] W₁ →ₗ[E] E} {H₂ : W₂ →ₗ⋆[E] W₂ →ₗ[E] E}
    (h₁ : H₁.SeparatingLeft) (h₂ : H₂.SeparatingLeft) :
    (orthogonalSumSesq H₁ H₂).SeparatingLeft := by
  intro x hx
  exact Prod.ext (h₁ x.1 fun y₁ ↦ by simpa using hx (y₁, 0))
    (h₂ x.2 fun y₂ ↦ by simpa using hx (0, y₂))

/-- Standard Hermitian hyperbolic plane $\mathbb{H}_E$ on $E \times E$ with pairing
$((x_+, x_-), (y_+, y_-)) \mapsto x_+^\star y_- + x_-^\star y_+$. -/
def hyperbolicPlaneSesq (K : Type*) [Field K] [StarRing K] :
    (K × K) →ₗ⋆[K] (K × K) →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ star x.1 * y.2 + star x.2 * y.1
      map_add' := fun y₁ y₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := fun c y ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    change star (x₁ + x₂).1 * y.2 + star (x₁ + x₂).2 * y.1 =
      (star x₁.1 * y.2 + star x₁.2 * y.1) + (star x₂.1 * y.2 + star x₂.2 * y.1)
    simp only [Prod.fst_add, Prod.snd_add, star_add]
    ring
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change star (c • x).1 * y.2 + star (c • x).2 * y.1 =
      star c * (star x.1 * y.2 + star x.2 * y.1)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul]
    ring

@[scoped simp]
theorem hyperbolicPlaneSesq_apply {E : Type*} [Field E] [StarRing E] (x y : E × E) :
    hyperbolicPlaneSesq E x y = star x.1 * y.2 + star x.2 * y.1 := rfl

/-- The standard Hermitian hyperbolic plane is Hermitian. -/
theorem isSymm_hyperbolicPlaneSesq (E : Type*) [Field E] [StarRing E] :
    (hyperbolicPlaneSesq E).IsSymm := by
  rw [LinearMap.isSymm_def]
  intro x y
  simp only [hyperbolicPlaneSesq_apply, starRingEnd_apply, star_add, star_mul, star_star]
  ring

/-- The $r$-fold Hermitian hyperbolic space $\mathbb{H}_E^r$ on $(E^r) \times (E^r)$ with pairing
$\sum_i (x_+(i)^\star y_-(i) + x_-(i)^\star y_+(i))$. -/
def hyperbolicSpaceSesq (K : Type*) [Field K] [StarRing K] (r : ℕ) :
    ((Fin r → K) × (Fin r → K)) →ₗ⋆[K] ((Fin r → K) × (Fin r → K)) →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ ∑ i : Fin r, (star (x.1 i) * y.2 i + star (x.2 i) * y.1 i)
      map_add' := fun y₁ y₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      map_smul' := fun c y ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    change ∑ i : Fin r, (star ((x₁ + x₂).1 i) * y.2 i + star ((x₁ + x₂).2 i) * y.1 i) =
      (∑ i : Fin r, (star (x₁.1 i) * y.2 i + star (x₁.2 i) * y.1 i)) +
        ∑ i : Fin r, (star (x₂.1 i) * y.2 i + star (x₂.2 i) * y.1 i)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, star_add]
    ring
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change ∑ i : Fin r, (star ((c • x).1 i) * y.2 i + star ((c • x).2 i) * y.1 i) =
      star c * ∑ i : Fin r, (star (x.1 i) * y.2 i + star (x.2 i) * y.1 i)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, star_mul]
    ring

@[scoped simp]
theorem hyperbolicSpaceSesq_apply {E : Type*} [Field E] [StarRing E]
    (r : ℕ) (x y : (Fin r → E) × (Fin r → E)) :
    hyperbolicSpaceSesq E r x y =
      ∑ i : Fin r, (star (x.1 i) * y.2 i + star (x.2 i) * y.1 i) := rfl

/-- Every $r$-fold Hermitian hyperbolic space $\mathbb{H}_E^r$ is Hermitian. -/
theorem isSymm_hyperbolicSpaceSesq {E : Type*} [Field E] [StarRing E] (r : ℕ) :
    (hyperbolicSpaceSesq E r).IsSymm := by
  rw [LinearMap.isSymm_def]
  intro x y
  simp only [hyperbolicSpaceSesq_apply, starRingEnd_apply, star_sum, star_add, star_mul, star_star]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Every $r$-fold Hermitian hyperbolic space $\mathbb{H}_E^r$ is left-separating. -/
theorem separatingLeft_hyperbolicSpaceSesq {E : Type*} [Field E] [StarRing E] (r : ℕ) :
    (hyperbolicSpaceSesq E r).SeparatingLeft := by
  intro x hx
  apply Prod.ext
  · ext j
    have hj := hx (0, Pi.single j 1)
    simp only [hyperbolicSpaceSesq_apply, Pi.zero_apply, mul_zero, add_zero] at hj
    rw [Finset.sum_eq_single j] at hj
    · simpa using hj
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hjmem
      exact False.elim (hjmem (Finset.mem_univ j))
  · ext j
    have hj := hx (Pi.single j 1, 0)
    simp only [hyperbolicSpaceSesq_apply, Pi.zero_apply, mul_zero, zero_add] at hj
    rw [Finset.sum_eq_single j] at hj
    · simpa using hj
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hjmem
      exact False.elim (hjmem (Finset.mem_univ j))

/-- A sesquilinear form $H$ is **anisotropic** if $H(x, x) = 0$ forces $x = 0$. -/
def IsAnisotropicSesq {E : Type*} [Field E] [StarRing E]
    {W : Type*} [AddCommGroup W] [Module E W]
    (H : W →ₗ⋆[E] W →ₗ[E] E) : Prop :=
  ∀ x : W, H x x = 0 → x = 0

/-- Every anisotropic sesquilinear form is automatically left-separating. -/
theorem IsAnisotropicSesq.separatingLeft {E : Type*} [Field E] [StarRing E]
    {W : Type*} [AddCommGroup W] [Module E W]
    {H : W →ₗ⋆[E] W →ₗ[E] E} (hH : IsAnisotropicSesq H) : H.SeparatingLeft :=
  fun x hx ↦ hH x (hx x)

/-- Negating an anisotropic sesquilinear form preserves anisotropy. -/
theorem IsAnisotropicSesq.neg {E : Type*} [Field E] [StarRing E]
    {W : Type*} [AddCommGroup W] [Module E W]
    {H : W →ₗ⋆[E] W →ₗ[E] E} (hH : IsAnisotropicSesq H) : IsAnisotropicSesq (-H) :=
  fun x hx ↦ hH x (by simpa using hx)

/-- An $E$-linear map $\iota : E^k \to W$ is **$H$-isotropic** if $H(\iota u, \iota w) = 0$ for all
$u, w \in E^k$. -/
def IsIsotropicMap {E : Type*} [Field E] [StarRing E]
    {W : Type*} [AddCommGroup W] [Module E W] {k : ℕ}
    (H : W →ₗ⋆[E] W →ₗ[E] E) (ι : (Fin k → E) →ₗ[E] W) : Prop :=
  ∀ u w : Fin k → E, H (ι u) (ι w) = 0

/-- An $E$-linear isomorphism between sesquilinear spaces preserving the sesquilinear forms. -/
structure SesqIsometry {E : Type*} [Field E] [StarRing E]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module E W₁] [AddCommGroup W₂] [Module E W₂]
    (H₁ : W₁ →ₗ⋆[E] W₁ →ₗ[E] E) (H₂ : W₂ →ₗ⋆[E] W₂ →ₗ[E] E) where
  /-- Underlying $E$-linear isomorphism. -/
  equiv : W₁ ≃ₗ[E] W₂
  /-- Preservation of the sesquilinear pairing. -/
  map_sesq : ∀ x y : W₁, H₂ (equiv x) (equiv y) = H₁ x y

/-- Symmetry of sesquilinear isometries. -/
def SesqIsometry.symm {E : Type*} [Field E] [StarRing E]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module E W₁] [AddCommGroup W₂] [Module E W₂]
    {H₁ : W₁ →ₗ⋆[E] W₁ →ₗ[E] E} {H₂ : W₂ →ₗ⋆[E] W₂ →ₗ[E] E}
    (f : SesqIsometry H₁ H₂) : SesqIsometry H₂ H₁ where
  equiv := f.equiv.symm
  map_sesq x y := by
    have h := f.map_sesq (f.equiv.symm x) (f.equiv.symm y)
    simp only [LinearEquiv.apply_symm_apply] at h
    exact h.symm

/-- Composition of sesquilinear isometries. -/
def SesqIsometry.trans {E : Type*} [Field E] [StarRing E]
    {W₁ W₂ W₃ : Type*} [AddCommGroup W₁] [Module E W₁]
    [AddCommGroup W₂] [Module E W₂] [AddCommGroup W₃] [Module E W₃]
    {H₁ : W₁ →ₗ⋆[E] W₁ →ₗ[E] E} {H₂ : W₂ →ₗ⋆[E] W₂ →ₗ[E] E}
    {H₃ : W₃ →ₗ⋆[E] W₃ →ₗ[E] E}
    (f : SesqIsometry H₁ H₂) (g : SesqIsometry H₂ H₃) : SesqIsometry H₁ H₃ where
  equiv := f.equiv.trans g.equiv
  map_sesq x y := by
    simp only [LinearEquiv.trans_apply]
    rw [g.map_sesq, f.map_sesq]

/-- Set of dimensions $k \in \mathbb{N}$ admitting an injective $H$-isotropic $E$-linear map
$E^k \hookrightarrow W$. -/
def isotropicRankSet {E : Type*} [Field E] [StarRing E]
    {W : Type*} [AddCommGroup W] [Module E W]
    (H : W →ₗ⋆[E] W →ₗ[E] E) : Set ℕ :=
  {k : ℕ | ∃ ι : (Fin k → E) →ₗ[E] W, Function.Injective ι ∧ IsIsotropicMap H ι}

/-- The **isotropic Witt index** $\sup \{k \in \mathbb{N} : \exists \iota : E^k \hookrightarrow W
\text{ injective and } H\text{-isotropic}\}$ of a sesquilinear form $H$. -/
noncomputable def sesqWittIndex {E : Type*} [Field E] [StarRing E]
    {W : Type*} [AddCommGroup W] [Module E W]
    (H : W →ₗ⋆[E] W →ₗ[E] E) : ℕ :=
  sSup (isotropicRankSet H)

/-- Sesquilinear isometries preserve the isotropic Witt index. -/
theorem sesqWittIndex_congr {E : Type*} [Field E] [StarRing E]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module E W₁] [AddCommGroup W₂] [Module E W₂]
    {H₁ : W₁ →ₗ⋆[E] W₁ →ₗ[E] E} {H₂ : W₂ →ₗ⋆[E] W₂ →ₗ[E] E}
    (f : SesqIsometry H₁ H₂) : sesqWittIndex H₁ = sesqWittIndex H₂ := by
  unfold sesqWittIndex
  congr 1
  ext k
  constructor
  · rintro ⟨ι, hinj, hiso⟩
    refine ⟨f.equiv.toLinearMap.comp ι, f.equiv.injective.comp hinj, fun u w ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [f.map_sesq, hiso]
  · rintro ⟨ι, hinj, hiso⟩
    refine ⟨f.symm.equiv.toLinearMap.comp ι, f.symm.equiv.injective.comp hinj, fun u w ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [f.symm.map_sesq, hiso]

/-- The diagonal embedding $E^v \to E^v \times E^v$ is totally isotropic for $H_V \perp (-H_V)$. -/
theorem isIsotropicMap_diagonalIsotropicMap {E : Type*} [Field E] [StarRing E] {v : ℕ}
    (H_V : (Fin v → E) →ₗ⋆[E] (Fin v → E) →ₗ[E] E) :
    IsIsotropicMap (orthogonalSumSesq H_V (-H_V)) (diagonalIsotropicMap E v) := by
  intro u w
  simp [diagonalIsotropicMap_apply]

/-- For every sesquilinear form $H_V$ on $E^v$, the doubled space $H_V \perp (-H_V)$ has Witt
index at least $v$. -/
theorem rank_le_sesqWittIndex_doubled {E : Type*} [Field E] [StarRing E] {v : ℕ}
    (H_V : (Fin v → E) →ₗ⋆[E] (Fin v → E) →ₗ[E] E) :
    v ≤ sesqWittIndex (orthogonalSumSesq H_V (-H_V)) := by
  apply le_csSup
  · refine ⟨2 * v, ?_⟩
    rintro k ⟨ι, hinj, -⟩
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at hfin
    omega
  · exact ⟨diagonalIsotropicMap E v, injective_diagonalIsotropicMap v,
      isIsotropicMap_diagonalIsotropicMap H_V⟩

/-- Explicit sesquilinear isometry $(E^r \times E^r, -\mathbb{H}_E^r) \xrightarrow{\sim}
(E^r \times E^r, \mathbb{H}_E^r)$ given by $(x_+, x_-) \mapsto (x_+, -x_-)$. -/
def negHyperbolicSpaceIsometry (K : Type*) [Field K] [StarRing K] (r : ℕ) :
    SesqIsometry (-hyperbolicSpaceSesq K r) (hyperbolicSpaceSesq K r) where
  equiv :=
    { toFun := fun x ↦ (x.1, -x.2)
      invFun := fun x ↦ (x.1, -x.2)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_add' := fun x y ↦ by
        apply Prod.ext
        · rfl
        · simp [add_comm]
      map_smul' := fun c x ↦ by
        apply Prod.ext
        · rfl
        · simp }
  map_sesq x y := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hyperbolicSpaceSesq_apply,
      Pi.neg_apply, star_neg, LinearMap.neg_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Explicit sesquilinear isometry $\mathbb{H}_E^{r_1} \perp \mathbb{H}_E^{r_2} \xrightarrow{\sim}
\mathbb{H}_E^{r_1 + r_2}$ obtained by concatenating Lagrangian coordinates. -/
def hyperbolicSpaceJoinIsometry (K : Type*) [Field K] [StarRing K] (r₁ r₂ : ℕ) :
    SesqIsometry (orthogonalSumSesq (hyperbolicSpaceSesq K r₁) (hyperbolicSpaceSesq K r₂))
      (hyperbolicSpaceSesq K (r₁ + r₂)) where
  equiv :=
    { toFun := fun p ↦ (prodFinLinearEquiv K r₁ r₂ (p.1.1, p.2.1),
        prodFinLinearEquiv K r₁ r₂ (p.1.2, p.2.2))
      invFun := fun q ↦
        let u := (prodFinLinearEquiv K r₁ r₂).symm q.1
        let v := (prodFinLinearEquiv K r₁ r₂).symm q.2
        ((u.1, v.1), (u.2, v.2))
      left_inv := fun p ↦ by simp only [LinearEquiv.symm_apply_apply]
      right_inv := fun q ↦
        Prod.ext ((prodFinLinearEquiv K r₁ r₂).apply_symm_apply q.1)
          ((prodFinLinearEquiv K r₁ r₂).apply_symm_apply q.2)
      map_add' := fun p₁ p₂ ↦
        Prod.ext ((prodFinLinearEquiv K r₁ r₂).map_add (p₁.1.1, p₁.2.1) (p₂.1.1, p₂.2.1))
          ((prodFinLinearEquiv K r₁ r₂).map_add (p₁.1.2, p₁.2.2) (p₂.1.2, p₂.2.2))
      map_smul' := fun c p ↦
        Prod.ext ((prodFinLinearEquiv K r₁ r₂).map_smul c (p.1.1, p.2.1))
          ((prodFinLinearEquiv K r₁ r₂).map_smul c (p.1.2, p.2.2)) }
  map_sesq p q := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hyperbolicSpaceSesq_apply,
      orthogonalSumSesq_apply]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      simp [prodFinLinearEquiv]
    · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      simp [prodFinLinearEquiv]

theorem isIsotropicMap_stdHyperbolicIsotropicMap {E : Type*} [Field E] [StarRing E]
    {W₀ : Type*} [AddCommGroup W₀] [Module E W₀]
    (H₀ : W₀ →ₗ⋆[E] W₀ →ₗ[E] E) (r : ℕ) :
    IsIsotropicMap (orthogonalSumSesq H₀ (hyperbolicSpaceSesq E r))
      (stdHyperbolicIsotropicMap W₀ r) := by
  intro u w
  simp [stdHyperbolicIsotropicMap]

private def starSubmodule {E : Type*} [Field E] [StarRing E] {r : ℕ}
    (S : Submodule E (Fin r → E)) : Submodule E (Fin r → E) where
  carrier := {w : Fin r → E | (fun i ↦ star (w i)) ∈ S}
  add_mem' {w₁ w₂} hw₁ hw₂ := by
    change (fun i ↦ star ((w₁ + w₂) i)) ∈ S
    have heq : (fun i ↦ star ((w₁ + w₂) i)) =
        (fun i ↦ star (w₁ i)) + (fun i ↦ star (w₂ i)) := by
      ext i
      exact star_add (w₁ i) (w₂ i)
    rw [heq]
    exact S.add_mem hw₁ hw₂
  zero_mem' := by
    change (fun _ : Fin r ↦ star (0 : E)) ∈ S
    have hz : (fun _ : Fin r ↦ star (0 : E)) = 0 := by
      ext i
      simp
    rw [hz]
    exact S.zero_mem
  smul_mem' c {w} hw := by
    change (fun i ↦ star ((c • w) i)) ∈ S
    have heq : (fun i ↦ star ((c • w) i)) = star c • (fun i ↦ star (w i)) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, star_mul, mul_comm]
    rw [heq]
    exact S.smul_mem (star c) hw

private theorem finrank_le_starSubmodule {E : Type*} [Field E] [StarRing E] {r : ℕ}
    (S : Submodule E (Fin r → E)) :
    Module.finrank E S ≤ Module.finrank E (starSubmodule S) := by
  let b := Module.finBasis E S
  let f : Fin (Module.finrank E S) → starSubmodule S := fun a ↦
    ⟨fun i ↦ star ((b a : Fin r → E) i), by
      change (fun i ↦ star (star ((b a : Fin r → E) i))) ∈ S
      simpa only [star_star] using (b a).2⟩
  have hli : LinearIndependent E f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hsum : ∑ j : Fin (Module.finrank E S), star (c j) • b j = 0 := by
      apply Subtype.ext
      ext i
      have hi := congrFun (congrArg Subtype.val hc) i
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, f] at hi ⊢
      have hstar := congrArg star hi
      simp only [star_sum, star_mul, star_star, star_zero] at hstar
      rw [← hstar]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    exact star_eq_zero.mp
      (Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ star (c j)) hsum a)
  simpa using hli.fintype_card_le_finrank

/-- **Witt's Sharp Isotropic Rank Bound**: for any anisotropic sesquilinear form $H_0$ on $W_0$
and any $r \in \mathbb{N}$, every injective $(H_0 \perp \mathbb{H}_E^r)$-isotropic linear map
$E^k \hookrightarrow W_0 \times (E^r \times E^r)$ satisfies $k \le r$. -/
theorem isotropicRank_le_of_anisotropic_orthSum {E : Type*} [Field E] [StarRing E]
    {W₀ : Type*} [AddCommGroup W₀] [Module E W₀]
    {H₀ : W₀ →ₗ⋆[E] W₀ →ₗ[E] E} (hH₀ : IsAnisotropicSesq H₀) {r k : ℕ}
    (ι : (Fin k → E) →ₗ[E] W₀ × ((Fin r → E) × (Fin r → E)))
    (hinj : Function.Injective ι)
    (hiso : IsIsotropicMap (orthogonalSumSesq H₀ (hyperbolicSpaceSesq E r)) ι) :
    k ≤ r := by
  let πPlus : (Fin k → E) →ₗ[E] (Fin r → E) :=
    { toFun := fun u ↦ (ι u).2.1, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  let K : Submodule E (Fin k → E) := LinearMap.ker πPlus
  let RPlus : Submodule E (Fin r → E) := LinearMap.range πPlus
  have hrn : Module.finrank E RPlus + Module.finrank E K = k := by
    simpa [RPlus, K, Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker πPlus
  have hK_fst : ∀ z : K, (ι z.1).1 = 0 := by
    intro z
    have hz_plus : (ι z.1).2.1 = 0 := z.2
    have hz_iso := hiso z.1 z.1
    simp only [orthogonalSumSesq_apply, hyperbolicSpaceSesq_apply, hz_plus, Pi.zero_apply,
      star_zero, zero_mul, mul_zero, add_zero, Finset.sum_const_zero] at hz_iso
    exact hH₀ (ι z.1).1 hz_iso
  let πMinus : K →ₗ[E] (Fin r → E) :=
    { toFun := fun z ↦ (ι z.1).2.2, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  have hπMinus_inj : Function.Injective πMinus := by
    intro z₁ z₂ h
    apply Subtype.ext
    apply hinj
    have hd1 : (ι (z₁ - z₂).1).1 = 0 := hK_fst (z₁ - z₂)
    have hd2 : (ι (z₁ - z₂).1).2.1 = 0 := (z₁ - z₂).2
    have hd3 : (ι (z₁ - z₂).1).2.2 = 0 := by
      have hm : πMinus (z₁ - z₂) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr h
      exact hm
    have hzero : ι (z₁.1 - z₂.1) = 0 := Prod.ext hd1 (Prod.ext hd2 hd3)
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero
  let M : Submodule E (Fin r → E) := LinearMap.range πMinus
  have hdimK : Module.finrank E K = Module.finrank E M :=
    LinearEquiv.finrank_eq (LinearEquiv.ofInjective πMinus hπMinus_inj)
  let dotMap : starSubmodule RPlus →ₗ[E] Module.Dual E (Fin r → E) :=
    { toFun := fun w ↦
        { toFun := fun v ↦ ∑ i : Fin r, w.1 i * v i
          map_add' := fun v₁ v₂ ↦ by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [mul_add]
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul]
            ring }
      map_add' := fun w₁ w₂ ↦ by
        apply LinearMap.ext
        intro v
        change (∑ i : Fin r, (w₁ + w₂).1 i * v i) =
          (∑ i : Fin r, w₁.1 i * v i) + ∑ i : Fin r, w₂.1 i * v i
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Submodule.coe_add, Pi.add_apply]
        ring
      map_smul' := fun c w ↦ by
        apply LinearMap.ext
        intro v
        change (∑ i : Fin r, (c • w).1 i * v i) = c * ∑ i : Fin r, w.1 i * v i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
        ring }
  have h_ann : ∀ (w : starSubmodule RPlus) (v : Fin r → E), v ∈ M → dotMap w v = 0 := by
    intro w v hv
    rcases w.2 with ⟨u, hu⟩
    rcases hv with ⟨z, rfl⟩
    have hz_iso := hiso u z.1
    have hz1 : (ι z.1).1 = 0 := hK_fst z
    have hz2 : (ι z.1).2.1 = 0 := z.2
    have hu_eq : (ι u).2.1 = fun i ↦ star (w.1 i) := hu
    simp only [orthogonalSumSesq_apply, hyperbolicSpaceSesq_apply, hz1, map_zero, hz2,
      hu_eq, Pi.zero_apply, mul_zero, add_zero, star_star, zero_add] at hz_iso
    exact hz_iso
  let quotDualMap : starSubmodule RPlus →ₗ[E] Module.Dual E ((Fin r → E) ⧸ M) :=
    { toFun := fun w ↦ M.liftQ (dotMap w) fun v hv ↦ h_ann w v hv
      map_add' := fun w₁ w₂ ↦ by
        apply LinearMap.ext
        intro q
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective M q
        exact LinearMap.congr_fun (map_add dotMap w₁ w₂) v
      map_smul' := fun c w ↦ by
        apply LinearMap.ext
        intro q
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective M q
        exact LinearMap.congr_fun (map_smul dotMap c w) v }
  have hquot_inj : Function.Injective quotDualMap := by
    intro w₁ w₂ h
    apply Subtype.ext
    ext j
    have hj := LinearMap.congr_fun h (Submodule.Quotient.mk (Pi.single j 1))
    simp only [quotDualMap, LinearMap.coe_mk, AddHom.coe_mk, Submodule.liftQ_apply, dotMap] at hj
    rw [Finset.sum_eq_single j, Finset.sum_eq_single j] at hj
    · simpa using hj
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hjmem
      exact False.elim (hjmem (Finset.mem_univ j))
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hjmem
      exact False.elim (hjmem (Finset.mem_univ j))
  have hstar_le : Module.finrank E (starSubmodule RPlus) ≤
      Module.finrank E ((Fin r → E) ⧸ M) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hquot_inj
    rwa [Subspace.dual_finrank_eq] at h1
  have hquot_sum : Module.finrank E ((Fin r → E) ⧸ M) + Module.finrank E M = r := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_quotient_add_finrank M
  have hR_le : Module.finrank E RPlus ≤ Module.finrank E (starSubmodule RPlus) :=
    finrank_le_starSubmodule RPlus
  omega

/-- **Exact Witt Index Theorem**: for any anisotropic sesquilinear form $H_0$ on $W_0$ and any
$r \in \mathbb{N}$, the orthogonal sum $H_0 \perp \mathbb{H}_E^r$ has exact Witt index $r$. -/
@[scoped simp]
theorem sesqWittIndex_orthSum_hyperbolic {E : Type*} [Field E] [StarRing E]
    {W₀ : Type*} [AddCommGroup W₀] [Module E W₀]
    {H₀ : W₀ →ₗ⋆[E] W₀ →ₗ[E] E} (hH₀ : IsAnisotropicSesq H₀) (r : ℕ) :
    sesqWittIndex (orthogonalSumSesq H₀ (hyperbolicSpaceSesq E r)) = r := by
  have hr_mem : r ∈ isotropicRankSet (orthogonalSumSesq H₀ (hyperbolicSpaceSesq E r)) :=
    ⟨stdHyperbolicIsotropicMap W₀ r, injective_stdHyperbolicIsotropicMap r,
      isIsotropicMap_stdHyperbolicIsotropicMap H₀ r⟩
  have hbound : ∀ k ∈ isotropicRankSet (orthogonalSumSesq H₀ (hyperbolicSpaceSesq E r)), k ≤ r := by
    rintro k ⟨ι, hinj, hiso⟩
    exact isotropicRank_le_of_anisotropic_orthSum hH₀ ι hinj hiso
  exact le_antisymm (csSup_le ⟨r, hr_mem⟩ hbound) (le_csSup ⟨r, hbound⟩ hr_mem)

end SesquilinearFoundations

/-! ### 2. Complementary Hermitian Witt Towers and Opposite-Difference Obstruction -/

section ComplementaryTowers

/-- A fixed nonzero scalar $\delta \in E^\times$ (`star δ = δ`) outside the norm subgroup
$\{z^\star z : z \in E\}$, representing the nontrivial norm coset of a quadratic extension. -/
structure NonNormScalar (E : Type*) [Field E] [StarRing E] where
  /-- Underlying fixed non-norm scalar $\delta \in E$. -/
  val : E
  /-- Fixed under the field involution $\star$. -/
  star_val : star val = val
  /-- Nonvanishing $\delta \ne 0$. -/
  val_ne_zero : val ≠ 0
  /-- Exclusion from norms: $z^\star z \ne \delta$ for all $z \in E$. -/
  not_norm : ∀ z : E, star z * z ≠ val

/-- Over $(\mathbb{C}, \overline{\,\cdot\,})$, $\delta = -1$ is a canonical non-norm scalar since
$\overline{z} z = |z|^2 \ge 0 > -1$. -/
def complexMinusOneNonNorm : NonNormScalar ℂ where
  val := -1
  star_val := by simp
  val_ne_zero := by norm_num
  not_norm z hz := by
    have hre := congrArg Complex.re hz
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add, Complex.neg_re, Complex.one_re] at hre
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- Over $(\mathbb{C}, \overline{\,\cdot\,})$, $\delta = -2$ is a second distinct non-norm scalar
since $\overline{z} z = |z|^2 \ge 0 > -2$. -/
def complexMinusTwoNonNorm : NonNormScalar ℂ where
  val := -2
  star_val := by simp
  val_ne_zero := by norm_num
  not_norm z hz := by
    have hre := congrArg Complex.re hz
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add, Complex.neg_re, Complex.re_ofNat] at hre
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- Rank-$1$ Hermitian sesquilinear form $H_{\langle c \rangle}(x, y) = c\, x(0)^\star y(0)$ on
$E^1$. -/
def rankOneHermitianForm {E : Type*} [Field E] [StarRing E] (c : E) :
    (Fin 1 → E) →ₗ⋆[E] (Fin 1 → E) →ₗ[E] E where
  toFun x :=
    { toFun := fun y ↦ c * (star (x 0) * y 0)
      map_add' := fun y₁ y₂ ↦ by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun a y ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    change c * (star ((x₁ + x₂) 0) * y 0) = c * (star (x₁ 0) * y 0) + c * (star (x₂ 0) * y 0)
    simp only [Pi.add_apply, star_add]
    ring
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change c * (star ((a • x) 0) * y 0) = star a * (c * (star (x 0) * y 0))
    simp only [Pi.smul_apply, smul_eq_mul, star_mul]
    ring

@[scoped simp]
theorem rankOneHermitianForm_apply {E : Type*} [Field E] [StarRing E]
    (c : E) (x y : Fin 1 → E) :
    rankOneHermitianForm c x y = c * (star (x 0) * y 0) := rfl

theorem isSymm_rankOneHermitianForm {E : Type*} [Field E] [StarRing E] {c : E}
    (hc : star c = c) : (rankOneHermitianForm c).IsSymm := by
  rw [LinearMap.isSymm_def]
  intro x y
  simp only [rankOneHermitianForm_apply, starRingEnd_apply, star_mul, star_star, hc]
  ring

theorem isAnisotropicSesq_rankOneHermitianForm {E : Type*} [Field E] [StarRing E] {c : E}
    (hc : c ≠ 0) : IsAnisotropicSesq (rankOneHermitianForm c) := by
  intro x hx
  simp only [rankOneHermitianForm_apply] at hx
  rcases mul_eq_zero.mp hx with hcz | hxx
  · exact False.elim (hc hcz)
  · ext i
    fin_cases i
    rcases mul_eq_zero.mp hxx with hsx | hx0
    · exact star_eq_zero.mp hsx
    · exact hx0

/-- Binary norm-coset Hermitian plane $H_{\langle 1, -\delta \rangle}(x, y) =
x(0)^\star y(0) - \delta\, x(1)^\star y(1)$ on $E^2$. -/
def binaryNormPlaneForm {E : Type*} [Field E] [StarRing E] (δ : NonNormScalar E) :
    (Fin 2 → E) →ₗ⋆[E] (Fin 2 → E) →ₗ[E] E where
  toFun x :=
    { toFun := fun y ↦ star (x 0) * y 0 - δ.val * (star (x 1) * y 1)
      map_add' := fun y₁ y₂ ↦ by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun a y ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    change star ((x₁ + x₂) 0) * y 0 - δ.val * (star ((x₁ + x₂) 1) * y 1) =
      (star (x₁ 0) * y 0 - δ.val * (star (x₁ 1) * y 1)) +
        (star (x₂ 0) * y 0 - δ.val * (star (x₂ 1) * y 1))
    simp only [Pi.add_apply, star_add]
    ring
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change star ((a • x) 0) * y 0 - δ.val * (star ((a • x) 1) * y 1) =
      star a * (star (x 0) * y 0 - δ.val * (star (x 1) * y 1))
    simp only [Pi.smul_apply, smul_eq_mul, star_mul]
    ring

@[scoped simp]
theorem binaryNormPlaneForm_apply {E : Type*} [Field E] [StarRing E]
    (δ : NonNormScalar E) (x y : Fin 2 → E) :
    binaryNormPlaneForm δ x y = star (x 0) * y 0 - δ.val * (star (x 1) * y 1) := rfl

theorem isSymm_binaryNormPlaneForm {E : Type*} [Field E] [StarRing E] (δ : NonNormScalar E) :
    (binaryNormPlaneForm δ).IsSymm := by
  rw [LinearMap.isSymm_def]
  intro x y
  simp only [binaryNormPlaneForm_apply, starRingEnd_apply, star_sub, star_mul, star_star,
    δ.star_val]
  ring

/-- The binary norm-coset plane $H_{\langle 1, -\delta \rangle}$ on $E^2$ is strictly anisotropic
whenever $\delta$ is a non-norm scalar. -/
theorem isAnisotropicSesq_binaryNormPlaneForm {E : Type*} [Field E] [StarRing E]
    (δ : NonNormScalar E) : IsAnisotropicSesq (binaryNormPlaneForm δ) := by
  intro x hx
  simp only [binaryNormPlaneForm_apply, sub_eq_zero] at hx
  by_cases hx1 : x 1 = 0
  · simp only [hx1, mul_zero] at hx
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.mp hx with hsx | hz
      · exact star_eq_zero.mp hsx
      · exact hz
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  · have hsx1 : star (x 1) ≠ 0 := star_ne_zero.mpr hx1
    have hnorm : star (x 0 * (x 1)⁻¹) * (x 0 * (x 1)⁻¹) = δ.val := by
      rw [star_mul, star_inv₀]
      have h1 : (star (x 1))⁻¹ * star (x 0) * (x 0 * (x 1)⁻¹) =
          (star (x 0) * x 0) * (star (x 1) * x 1)⁻¹ := by
        rw [mul_inv]
        ring
      rw [h1, hx]
      exact mul_inv_cancel_right₀ (mul_ne_zero hsx1 hx1) δ.val
    exact False.elim (δ.not_norm (x 0 * (x 1)⁻¹) hnorm)

/-- Closed rank-$4$ sesquilinear isometry of $\mathbb{H}_{\mathbb{C}}^2$ permuting hyperbolic
basis indices $0 \leftrightarrow 1$ on $\mathbb{C}^2 \times \mathbb{C}^2$. -/
noncomputable def complexHyperbolicSwapIsometry :
    SesqIsometry (hyperbolicSpaceSesq ℂ 2) (hyperbolicSpaceSesq ℂ 2) where
  equiv :=
    { toFun x := (fun i ↦ x.1 (1 - i), fun i ↦ x.2 (1 - i))
      invFun x := (fun i ↦ x.1 (1 - i), fun i ↦ x.2 (1 - i))
      left_inv x := by
        apply Prod.ext
        · ext i
          fin_cases i
          · rfl
          · rfl
        · ext i
          fin_cases i
          · rfl
          · rfl
      right_inv x := by
        apply Prod.ext
        · ext i
          fin_cases i
          · rfl
          · rfl
        · ext i
          fin_cases i
          · rfl
          · rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_sesq x y := by
    simp only [hyperbolicSpaceSesq_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.sum_univ_two]
    norm_num
    ring

/-- Closed rank-$2$ unitary phase-reflection sesquilinear isometry
$(z_0, z_1) \mapsto (i z_0, -z_1)$ of the positive-definite Hermitian plane
$H_{\langle 1, 1 \rangle}$ on $\mathbb{C}^2$. -/
noncomputable def complexNormPlanePhaseIsometry :
    SesqIsometry (binaryNormPlaneForm complexMinusOneNonNorm)
      (binaryNormPlaneForm complexMinusOneNonNorm) where
  equiv :=
    { toFun z i := if i = 0 then Complex.I * z 0 else -z 1
      invFun w i := if i = 0 then -Complex.I * w 0 else -w 1
      left_inv z := by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, ← mul_assoc]
          have hI : -Complex.I * Complex.I = 1 := by
            rw [neg_mul, Complex.I_mul_I, neg_neg]
          rw [hI, one_mul]
        · simp [Fin.mk_one]
      right_inv w := by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, ← mul_assoc]
          have hI : Complex.I * -Complex.I = 1 := by
            rw [mul_neg, Complex.I_mul_I, neg_neg]
          rw [hI, one_mul]
        · simp [Fin.mk_one]
      map_add' u v := by
        ext i
        fin_cases i
        · simp [Fin.zero_eta, mul_add]
        · simp [Fin.mk_one, neg_add_rev, add_comm]
      map_smul' c u := by
        ext i
        fin_cases i
        · simp [Fin.zero_eta, mul_left_comm]
        · simp [Fin.mk_one] }
  map_sesq x y := by
    have hI : star Complex.I * Complex.I = 1 := by simp [Complex.I_mul_I]
    simp only [binaryNormPlaneForm_apply, complexMinusOneNonNorm, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, ↓reduceIte, one_ne_zero, star_mul, star_neg]
    rw [show star (x 0) * star Complex.I * (Complex.I * y 0) =
      (star Complex.I * Complex.I) * (star (x 0) * y 0) by ring, hI, one_mul]
    ring

/-- A **Hermitian Witt tower** $\mathcal{W} = \{W_r\}_{r \ge 0}$ over $(E, \star)$, generated by
an anisotropic Hermitian seed $(E^{d_0}, H_0)$ and normalized Hasse sign $\epsilon$. -/
structure HermitianWittTower (E : Type*) [Field E] [StarRing E] where
  /-- Dimension $d_0 \in \mathbb{N}$ of the anisotropic seed space. -/
  seedDim : ℕ
  /-- Anisotropic Hermitian form on the seed space $E^{d_0}$. -/
  seedForm : (Fin seedDim → E) →ₗ⋆[E] (Fin seedDim → E) →ₗ[E] E
  /-- Hermitian symmetry of the seed form. -/
  seed_symm : seedForm.IsSymm
  /-- Anisotropy of the seed form. -/
  seed_anisotropic : IsAnisotropicSesq seedForm
  /-- Normalized Hasse sign $\epsilon \in \mathbb{Z}^\times = \{\pm 1\}$ of the Witt tower. -/
  hasseSign : ℤˣ

namespace HermitianWittTower

/-- Underlying $E$-vector space $W_r = E^{d_0} \times (E^r \times E^r)$ at Witt step $r$. -/
abbrev Space {E : Type*} [Field E] [StarRing E] (T : HermitianWittTower E) (r : ℕ) : Type _ :=
  (Fin T.seedDim → E) × ((Fin r → E) × (Fin r → E))

/-- Dimension $d_0 + 2r$ of the $r$-th Witt tower space $W_r$. -/
def stepDim {E : Type*} [Field E] [StarRing E] (T : HermitianWittTower E) (r : ℕ) : ℕ :=
  T.seedDim + 2 * r

@[scoped simp]
theorem stepDim_apply {E : Type*} [Field E] [StarRing E]
    (T : HermitianWittTower E) (r : ℕ) : T.stepDim r = T.seedDim + 2 * r := rfl

theorem stepDim_mod_two {E : Type*} [Field E] [StarRing E]
    (T : HermitianWittTower E) (r : ℕ) : T.stepDim r % 2 = T.seedDim % 2 := by
  simp only [stepDim_apply]
  omega

/-- Explicit $E$-linear coordinate equivalence $W_r \simeq_E E^{d_0 + 2r}$. -/
def stepCoordEquiv {E : Type*} [Field E] [StarRing E]
    (T : HermitianWittTower E) (r : ℕ) : T.Space r ≃ₗ[E] (Fin (T.stepDim r) → E) :=
  (LinearEquiv.prodCongr (LinearEquiv.refl E (Fin T.seedDim → E))
    (prodFinLinearEquiv E r r)).trans
    ((prodFinLinearEquiv E T.seedDim (r + r)).trans
      (LinearEquiv.piCongrLeft' E (fun _ ↦ E) (finCongr (by
        simp only [stepDim_apply]
        ring))))

/-- Hermitian sesquilinear form $H_r = H_0 \perp \mathbb{H}_E^r$ at Witt step $r$. -/
def stepForm {E : Type*} [Field E] [StarRing E]
    (T : HermitianWittTower E) (r : ℕ) : T.Space r →ₗ⋆[E] T.Space r →ₗ[E] E :=
  orthogonalSumSesq T.seedForm (hyperbolicSpaceSesq E r)

theorem isSymm_stepForm {E : Type*} [Field E] [StarRing E]
    (T : HermitianWittTower E) (r : ℕ) : (T.stepForm r).IsSymm :=
  isSymm_orthogonalSumSesq T.seed_symm (isSymm_hyperbolicSpaceSesq r)

theorem separatingLeft_stepForm {E : Type*} [Field E] [StarRing E]
    (T : HermitianWittTower E) (r : ℕ) : (T.stepForm r).SeparatingLeft :=
  separatingLeft_orthogonalSumSesq T.seed_anisotropic.separatingLeft
    (separatingLeft_hyperbolicSpaceSesq r)

@[scoped simp]
theorem sesqWittIndex_stepForm {E : Type*} [Field E] [StarRing E]
    (T : HermitianWittTower E) (r : ℕ) : sesqWittIndex (T.stepForm r) = r :=
  sesqWittIndex_orthSum_hyperbolic T.seed_anisotropic r

end HermitianWittTower

/-- A **complementary Witt pair** $(\mathcal{W}^+, \mathcal{W}^-)$ of Hermitian Witt towers of the
same dimension parity ($d_0^+ + d_0^- = 2$), opposite normalized Hasse signs, and anisotropic
orthogonal seed difference $W_0^+ \perp (-W_0^-)$. -/
structure ComplementaryWittPair (E : Type*) [Field E] [StarRing E] where
  /-- Positive Hermitian Witt tower $\mathcal{W}^+$. -/
  plus : HermitianWittTower E
  /-- Complementary negative Hermitian Witt tower $\mathcal{W}^-$. -/
  minus : HermitianWittTower E
  /-- Seed-dimension complementarity $d_0^+ + d_0^- = 2$. -/
  seedDim_sum : plus.seedDim + minus.seedDim = 2
  /-- Opposite normalized Hasse signs $\epsilon(\mathcal{W}^-) = -\epsilon(\mathcal{W}^+)$. -/
  hasseSign_neg : minus.hasseSign = -plus.hasseSign
  /-- Strict anisotropy of the $2$-dimensional seed difference $H_0^+ \perp (-H_0^-)$. -/
  seedDiff_anisotropic :
    IsAnisotropicSesq (orthogonalSumSesq plus.seedForm (-minus.seedForm))

/-- Canonical **even-parity complementary Witt pair**: split tower $d_0^+ = 0$ paired with the
anisotropic norm-coset plane tower $d_0^- = 2$. -/
def evenComplementaryWittPair {E : Type*} [Field E] [StarRing E] (δ : NonNormScalar E) :
    ComplementaryWittPair E where
  plus :=
    { seedDim := 0
      seedForm := 0
      seed_symm := by
        rw [LinearMap.isSymm_def]
        intro x y
        simp
      seed_anisotropic := fun x _ ↦ Subsingleton.elim x 0
      hasseSign := 1 }
  minus :=
    { seedDim := 2
      seedForm := binaryNormPlaneForm δ
      seed_symm := isSymm_binaryNormPlaneForm δ
      seed_anisotropic := isAnisotropicSesq_binaryNormPlaneForm δ
      hasseSign := -1 }
  seedDim_sum := rfl
  hasseSign_neg := rfl
  seedDiff_anisotropic := by
    intro z hz
    simp only [orthogonalSumSesq_apply, LinearMap.zero_apply, zero_add, LinearMap.neg_apply,
      neg_eq_zero] at hz
    exact Prod.ext (Subsingleton.elim z.1 0) (isAnisotropicSesq_binaryNormPlaneForm δ z.2 hz)

@[scoped simp]
theorem evenComplementaryWittPair_plus_seedDim {E : Type*} [Field E] [StarRing E]
    (δ : NonNormScalar E) : (evenComplementaryWittPair δ).plus.seedDim = 0 := rfl

@[scoped simp]
theorem evenComplementaryWittPair_minus_seedDim {E : Type*} [Field E] [StarRing E]
    (δ : NonNormScalar E) : (evenComplementaryWittPair δ).minus.seedDim = 2 := rfl

/-- Canonical **odd-parity complementary Witt pair**: unit anisotropic-line tower $d_0^+ = 1$
paired with the $\delta$-line tower $d_0^- = 1$. -/
def oddComplementaryWittPair {E : Type*} [Field E] [StarRing E] (δ : NonNormScalar E) :
    ComplementaryWittPair E where
  plus :=
    { seedDim := 1
      seedForm := rankOneHermitianForm 1
      seed_symm := isSymm_rankOneHermitianForm (star_one E)
      seed_anisotropic := isAnisotropicSesq_rankOneHermitianForm one_ne_zero
      hasseSign := 1 }
  minus :=
    { seedDim := 1
      seedForm := rankOneHermitianForm δ.val
      seed_symm := isSymm_rankOneHermitianForm δ.star_val
      seed_anisotropic := isAnisotropicSesq_rankOneHermitianForm δ.val_ne_zero
      hasseSign := -1 }
  seedDim_sum := rfl
  hasseSign_neg := rfl
  seedDiff_anisotropic := by
    intro z hz
    simp only [orthogonalSumSesq_apply, rankOneHermitianForm_apply, one_mul,
      LinearMap.neg_apply] at hz
    let w : Fin 2 → E := ![z.1 0, z.2 0]
    have hw : binaryNormPlaneForm δ w w = 0 := by
      simpa [binaryNormPlaneForm_apply, w, sub_eq_add_neg] using hz
    have hw0 := isAnisotropicSesq_binaryNormPlaneForm δ w hw
    apply Prod.ext
    · ext i
      fin_cases i
      simpa [w] using congrFun hw0 0
    · ext i
      fin_cases i
      simpa [w] using congrFun hw0 1

@[scoped simp]
theorem oddComplementaryWittPair_plus_seedDim {E : Type*} [Field E] [StarRing E]
    (δ : NonNormScalar E) : (oddComplementaryWittPair δ).plus.seedDim = 1 := rfl

@[scoped simp]
theorem oddComplementaryWittPair_minus_seedDim {E : Type*} [Field E] [StarRing E]
    (δ : NonNormScalar E) : (oddComplementaryWittPair δ).minus.seedDim = 1 := rfl

/-- Closed split even-parity Hermitian Witt tower over $\mathbb{C}$ ($d_0 = 0$, $\epsilon = +1$). -/
noncomputable def complexSplitEvenWittTower : HermitianWittTower ℂ :=
  (evenComplementaryWittPair complexMinusOneNonNorm).plus

/-- Closed anisotropic-plane even-parity Hermitian Witt tower over $\mathbb{C}$
($d_0 = 2$, $H_{\langle 1, 1 \rangle}$, $\epsilon = -1$). -/
noncomputable def complexAnisotropicPlaneWittTower : HermitianWittTower ℂ :=
  (evenComplementaryWittPair complexMinusOneNonNorm).minus

/-- Closed even-parity complementary Witt pair over $(\mathbb{C}, \overline{\,\cdot\,})$. -/
noncomputable def complexEvenComplementaryPair : ComplementaryWittPair ℂ :=
  evenComplementaryWittPair complexMinusOneNonNorm

/-- Closed odd-parity complementary Witt pair over $(\mathbb{C}, \overline{\,\cdot\,})$. -/
noncomputable def complexOddComplementaryPair : ComplementaryWittPair ℂ :=
  oddComplementaryWittPair complexMinusOneNonNorm

namespace ComplementaryWittPair

/-- Both towers in a complementary Witt pair share the same step-dimension parity. -/
theorem stepDim_parity_eq {E : Type*} [Field E] [StarRing E]
    (P : ComplementaryWittPair E) (r₁ r₂ : ℕ) :
    P.plus.stepDim r₁ % 2 = P.minus.stepDim r₂ % 2 := by
  have hsum := P.seedDim_sum
  rw [P.plus.stepDim_mod_two, P.minus.stepDim_mod_two]
  omega

/-- Total dimension identity $n_+ + n_- = 2(r_+ + r_- + 1)$ across complementary Witt steps. -/
theorem stepDim_add_eq {E : Type*} [Field E] [StarRing E]
    (P : ComplementaryWittPair E) (r₁ r₂ : ℕ) :
    P.plus.stepDim r₁ + P.minus.stepDim r₂ = 2 * (r₁ + r₂ + 1) := by
  have hsum := P.seedDim_sum
  simp only [HermitianWittTower.stepDim_apply]
  omega

/-- Product of normalized Hasse signs across a complementary Witt pair equals $-1$. -/
@[scoped simp]
theorem hasseSign_mul_eq_neg_one {E : Type*} [Field E] [StarRing E]
    (P : ComplementaryWittPair E) : P.plus.hasseSign * P.minus.hasseSign = -1 := by
  rw [P.hasseSign_neg, mul_neg, Int.units_mul_self]

/-- Orthogonal difference space $W_{r_+}^+ \times W_{r_-}^-$ at steps $(r_+, r_-)$. -/
abbrev DiffSpace {E : Type*} [Field E] [StarRing E]
    (P : ComplementaryWittPair E) (r₁ r₂ : ℕ) : Type _ :=
  P.plus.Space r₁ × P.minus.Space r₂

/-- Orthogonal difference Hermitian form $H_{r_+}^+ \perp (-H_{r_-}^-)$ at steps $(r_+, r_-)$. -/
def diffForm {E : Type*} [Field E] [StarRing E]
    (P : ComplementaryWittPair E) (r₁ r₂ : ℕ) :
    P.DiffSpace r₁ r₂ →ₗ⋆[E] P.DiffSpace r₁ r₂ →ₗ[E] E :=
  orthogonalSumSesq (P.plus.stepForm r₁) (-P.minus.stepForm r₂)

/-- Explicit $2$-dimensional coordinate isomorphism $(E^{d_0^+} \times E^{d_0^-}) \simeq_E E^2$
on the anisotropic seed kernel of $W_{r_+}^+ \oplus (-W_{r_-}^-)$. -/
def seedDiffCoordEquiv {E : Type*} [Field E] [StarRing E]
    (P : ComplementaryWittPair E) :
    ((Fin P.plus.seedDim → E) × (Fin P.minus.seedDim → E)) ≃ₗ[E] (Fin 2 → E) :=
  (prodFinLinearEquiv E P.plus.seedDim P.minus.seedDim).trans
    (LinearEquiv.piCongrLeft' E (fun _ ↦ E) (finCongr P.seedDim_sum))

/-- Explicit Witt-decomposition sesquilinear isometry identifying $W_{r_+}^+ \oplus (-W_{r_-}^-)$
with $(W_0^+ \perp (-W_0^-)) \perp \mathbb{H}_E^{r_+ + r_-}$. -/
def diffDecompIsometry {E : Type*} [Field E] [StarRing E]
    (P : ComplementaryWittPair E) (r₁ r₂ : ℕ) :
    SesqIsometry (P.diffForm r₁ r₂)
      (orthogonalSumSesq (orthogonalSumSesq P.plus.seedForm (-P.minus.seedForm))
        (hyperbolicSpaceSesq E (r₁ + r₂))) := by
  let negIso := negHyperbolicSpaceIsometry E r₂
  let joinIso := hyperbolicSpaceJoinIsometry E r₁ r₂
  refine
    { equiv :=
        { toFun := fun z ↦ ((z.1.1, z.2.1), joinIso.equiv (z.1.2, negIso.equiv z.2.2))
          invFun := fun w ↦
            let h := joinIso.equiv.symm w.2
            ((w.1.1, h.1), (w.1.2, negIso.equiv.symm h.2))
          left_inv := fun z ↦ by simp only [LinearEquiv.symm_apply_apply]
          right_inv := fun w ↦ by simp only [LinearEquiv.apply_symm_apply, Prod.mk.eta]
          map_add' := fun z₁ z₂ ↦ by
            apply Prod.ext
            · rfl
            · dsimp only
              simp only [Prod.fst_add, Prod.snd_add, map_add]
              exact joinIso.equiv.map_add (z₁.1.2, negIso.equiv z₁.2.2)
                (z₂.1.2, negIso.equiv z₂.2.2)
          map_smul' := fun c z ↦ by
            apply Prod.ext
            · rfl
            · dsimp only
              simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
              exact joinIso.equiv.map_smul c (z.1.2, negIso.equiv z.2.2) }
      map_sesq := fun z₁ z₂ ↦ ?_ }
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, orthogonalSumSesq_apply]
  rw [joinIso.map_sesq]
  simp only [orthogonalSumSesq_apply]
  rw [negIso.map_sesq]
  simp only [diffForm, HermitianWittTower.stepForm, orthogonalSumSesq_apply, LinearMap.neg_apply]
  ring

/-- **Fundamental Complementary Witt-Index Formula**: the orthogonal difference
$W_{r_+}^+ \oplus (-W_{r_-}^-)$ of spaces from complementary Witt towers has exact Witt index
$r_+ + r_- = (n_+ + n_-) / 2 - 1$. -/
@[scoped simp]
theorem sesqWittIndex_diffForm {E : Type*} [Field E] [StarRing E]
    (P : ComplementaryWittPair E) (r₁ r₂ : ℕ) :
    sesqWittIndex (P.diffForm r₁ r₂) = r₁ + r₂ := by
  rw [sesqWittIndex_congr (P.diffDecompIsometry r₁ r₂)]
  exact sesqWittIndex_orthSum_hyperbolic P.seedDiff_anisotropic (r₁ + r₂)

theorem sesqWittIndex_diffForm_eq_half_sum_sub_one {E : Type*} [Field E] [StarRing E]
    (P : ComplementaryWittPair E) (r₁ r₂ : ℕ) :
    sesqWittIndex (P.diffForm r₁ r₂) = (P.plus.stepDim r₁ + P.minus.stepDim r₂) / 2 - 1 := by
  rw [P.sesqWittIndex_diffForm, P.stepDim_add_eq]
  omega

/-- **Sub-Threshold Witt-Index Deficit**: whenever $n_+ + n_- \le 2v$, the Witt index of
$W_{r_+}^+ \oplus (-W_{r_-}^-)$ is strictly smaller than $v$. -/
theorem sesqWittIndex_diffForm_lt_of_sum_le_two_mul {E : Type*} [Field E] [StarRing E]
    (P : ComplementaryWittPair E) {r₁ r₂ v : ℕ}
    (hsum : P.plus.stepDim r₁ + P.minus.stepDim r₂ ≤ 2 * v) :
    sesqWittIndex (P.diffForm r₁ r₂) < v := by
  rw [P.sesqWittIndex_diffForm]
  have hadd := P.stepDim_add_eq r₁ r₂
  omega

end ComplementaryWittPair

/-- Anisotropy, involutivity, and nontriviality on the closed complex ground producers
`complexMinusTwoNonNorm`, `complexHyperbolicSwapIsometry`, and `complexNormPlanePhaseIsometry`. -/
theorem complex_ground_isometries_properties :
    complexMinusTwoNonNorm.val ≠ complexMinusOneNonNorm.val ∧
      IsAnisotropicSesq (binaryNormPlaneForm complexMinusTwoNonNorm) ∧
      (complexHyperbolicSwapIsometry.trans complexHyperbolicSwapIsometry).equiv =
        LinearEquiv.refl ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)) ∧
      sesqWittIndex (binaryNormPlaneForm complexMinusOneNonNorm) = 0 ∧
      complexNormPlanePhaseIsometry.equiv ≠ LinearEquiv.refl ℂ (Fin 2 → ℂ) := by
  refine ⟨by norm_num [complexMinusTwoNonNorm, complexMinusOneNonNorm],
    isAnisotropicSesq_binaryNormPlaneForm complexMinusTwoNonNorm, ?_, ?_, ?_⟩
  · ext x i
    · fin_cases i
      · rfl
      · rfl
    · fin_cases i
      · rfl
      · rfl
  · have h0 := sesqWittIndex_orthSum_hyperbolic
      (isAnisotropicSesq_binaryNormPlaneForm complexMinusOneNonNorm) 0
    have hiso : SesqIsometry (binaryNormPlaneForm complexMinusOneNonNorm)
        (orthogonalSumSesq (binaryNormPlaneForm complexMinusOneNonNorm)
          (hyperbolicSpaceSesq ℂ 0)) :=
      { equiv :=
          { toFun := fun z ↦ (z, (0, 0))
            invFun := fun p ↦ p.1
            left_inv := fun _ ↦ rfl
            right_inv := fun p ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _)
              (Subsingleton.elim _ _))
            map_add' := fun _ _ ↦ by simp
            map_smul' := fun _ _ ↦ by simp }
        map_sesq := fun x y ↦ by simp }
    rw [sesqWittIndex_congr hiso, h0]
  · intro heq
    have hval := congrFun (LinearEquiv.congr_fun heq (fun _ ↦ 1)) 1
    change (if (1 : Fin 2) = 0 then Complex.I * 1 else -(1 : ℂ)) = 1 at hval
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte] at hval
    norm_num at hval

/-- Explicit dimensions and difference-space Witt indices on the closed complex ground towers
`complexSplitEvenWittTower`, `complexAnisotropicPlaneWittTower`, `complexEvenComplementaryPair`,
`complexOddComplementaryPair`, and `hyperbolicPlaneSesq ℂ`. -/
theorem complex_ground_wittTowers_dims :
    Module.finrank ℂ (complexSplitEvenWittTower.Space 2) = 4 ∧
      Module.finrank ℂ (complexAnisotropicPlaneWittTower.Space 2) = 6 ∧
      sesqWittIndex (complexEvenComplementaryPair.diffForm 2 1) = 3 ∧
      sesqWittIndex (complexOddComplementaryPair.diffForm 2 1) = 3 ∧
      Module.finrank ℂ
        ((Fin complexOddComplementaryPair.plus.seedDim → ℂ) ×
          (Fin complexOddComplementaryPair.minus.seedDim → ℂ)) = 2 ∧
      (hyperbolicPlaneSesq ℂ).IsSymm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, isSymm_hyperbolicPlaneSesq ℂ⟩
  · rw [LinearEquiv.finrank_eq (complexSplitEvenWittTower.stepCoordEquiv 2),
      Module.finrank_fin_fun]
    rfl
  · rw [LinearEquiv.finrank_eq (complexAnisotropicPlaneWittTower.stepCoordEquiv 2),
      Module.finrank_fin_fun]
    rfl
  · rw [complexEvenComplementaryPair, ComplementaryWittPair.sesqWittIndex_diffForm]
  · rw [complexOddComplementaryPair, ComplementaryWittPair.sesqWittIndex_diffForm]
  · rw [LinearEquiv.finrank_eq complexOddComplementaryPair.seedDiffCoordEquiv,
      Module.finrank_fin_fun]

end ComplementaryTowers

end WeilRepresentation.WittConservationSum
