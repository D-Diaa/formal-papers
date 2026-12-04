module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Transvection.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Symplectic and Orthogonal Picard--Lefschetz Vanishing-Cycle Operators

This module develops the algebraic theory of local Picard--Lefschetz monodromy operators
associated with a vanishing cycle $\delta$ in middle cohomology equipped with a Poincaré-type
bilinear pairing, together with the parity dichotomy between symplectic transvections and
orthogonal reflections (Deligne, *La conjecture de Weil. II*, Publications Mathématiques de
l'IHÉS 52 (1980), §4.4, Katz, *Exponential Sums and Differential Equations*, Annals of
Mathematics Studies 124 (1990) and *Another Look at the Dwork Family*, Progress in Mathematics
270 (2009), and Harris, Shepherd-Barron, and Taylor, *A family of Calabi--Yau varieties and
potential automorphy*, Annals of Mathematics 171 (2010), §1, Lemmas 1.9--1.11).

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

- `symplecticPLVariation`, `symplecticPLTransvection`, `symplecticPLLinearEquiv`,
  `symplecticPLOneParamSubgroup`, `symplecticBilinGroup`: symplectic Picard--Lefschetz variation
  $N_{\delta, c}(v) = c \, \omega(v, \delta)\delta$, transvection $T_{\delta, c}$, linear
  automorphism, one-parameter subgroup, and symplectic isometry group $\mathrm{Sp}(V, \omega)$.
- `symplecticPLTransvection_preserves_form`, `symplecticPLTransvection_sub_id_sq_eq_zero`,
  `det_symplecticPLTransvection`, `conj_symplecticPLTransvection`,
  `orderOf_symplecticPLLinearEquiv_eq_zero`, `orderOf_symplecticPLLinearEquiv_eq_prime`:
  form preservation, index-two rank-one unipotency, unit determinant, equivariance, infinite
  order in characteristic zero, and exact prime order $p$ in characteristic $p$.
- `orthogonalPLReflection`, `normalizedOrthogonalPLReflection`, `orthogonalBilinGroup`,
  `specialOrthogonalBilinGroup`: orthogonal Picard--Lefschetz reflection
  $R_\delta(v) = v - (2 B(v, \delta) / B(\delta, \delta))\delta$, normalized specialization
  $B(\delta, \delta) = 2$, and isometry groups $\mathrm{O}(V, B)$ and $\mathrm{SO}(V, B)$.
- `orthogonalPLReflection_preserves_form`, `fixedSubmodule_orthogonalPLReflection`,
  `orderOf_orthogonalPLReflection`, `det_orthogonalPLReflection`, `conj_orthogonalPLReflection`:
  orthogonal form preservation, fixed-hyperplane identification and splitting
  $V = K\delta \oplus (K\delta)^\perp_B$, involutivity of order $2$, direct-sum proof of
  $\det(R_\delta) = -1$ placing $R_\delta \in \mathrm{O}(V, B) \setminus \mathrm{SO}(V, B)$,
  and equivariant conjugation.
- `picardLefschetz_parity_dichotomy`, `quinticPLSymplecticElement`, `quarticPLMatrix`,
  `charTwoIsotropicReflection_sharpness`, `unnormalizedPLPlusMap_preserves_iff_eq_neg_two`:
  unified parity dichotomy, $N = 5$ quintic $\mathrm{Sp}_4(\mathbb{Q})$ and $N = 4$ quartic
  $\mathrm{O}_3(\mathbb{Q})$ realizations, characteristic-$2$ isotropic degeneration, and
  sign-sensitivity characterization for symmetric pairings.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.PicardLefschetz

/-! ### 1. Symplectic Picard--Lefschetz Transvections -/

section SymplecticCommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The local Picard--Lefschetz variation endomorphism $N_{\delta, c}(v) = c \cdot (\omega(v,
\delta) \cdot \delta)$ associated with a bilinear form $\omega$, a vanishing cycle $\delta \in V$,
and a scalar parameter $c \in R$. -/
def symplecticPLVariation (ω : LinearMap.BilinForm R V) (δ : V) (c : R) : V →ₗ[R] V where
  toFun v := c • (ω v δ • δ)
  map_add' u v := by
    simp only [LinearMap.BilinForm.add_left, add_smul, smul_add]
  map_smul' r v := by
    simp only [LinearMap.BilinForm.smul_left, RingHom.id_apply, mul_smul]
    rw [smul_comm]

@[scoped simp] theorem symplecticPLVariation_apply (ω : LinearMap.BilinForm R V) (δ : V) (c : R)
    (v : V) : symplecticPLVariation ω δ c v = c • (ω v δ • δ) := rfl

/-- At scalar parameter $c = 0$, the local variation endomorphism vanishes identically. -/
@[simp] theorem symplecticPLVariation_zero (ω : LinearMap.BilinForm R V) (δ : V) :
    symplecticPLVariation ω δ 0 = 0 :=
  LinearMap.ext fun _ ↦ zero_smul R _

/-- For the zero cycle $\delta = 0$, the local variation endomorphism vanishes identically. -/
@[simp] theorem symplecticPLVariation_zero_cycle (ω : LinearMap.BilinForm R V) (c : R) :
    symplecticPLVariation ω 0 c = 0 := by
  ext v
  simp

/-- The local variation operator is additive in the scalar parameter $c$. -/
theorem symplecticPLVariation_add (ω : LinearMap.BilinForm R V) (δ : V) (c₁ c₂ : R) :
    symplecticPLVariation ω δ (c₁ + c₂) =
      symplecticPLVariation ω δ c₁ + symplecticPLVariation ω δ c₂ :=
  LinearMap.ext fun _ ↦ add_smul c₁ c₂ _

/-- When $\omega$ is alternating, the composition of any two variation operators along the same
vanishing cycle $\delta$ is zero because $\omega(\delta, \delta) = 0$. -/
theorem symplecticPLVariation_comp_eq_zero (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c₁ c₂ : R) : symplecticPLVariation ω δ c₁ ∘ₗ symplecticPLVariation ω δ c₂ = 0 := by
  ext v
  simp [hω.self_eq_zero δ]

/-- The symplectic Picard--Lefschetz transvection $T_{\delta, c} : V \to_R V$ sending
$v \mapsto v + c \cdot (\omega(v, \delta) \cdot \delta)$. -/
def symplecticPLTransvection (ω : LinearMap.BilinForm R V) (δ : V) (c : R) : V →ₗ[R] V where
  toFun v := v + c • (ω v δ • δ)
  map_add' u v := by
    simp only [LinearMap.BilinForm.add_left, add_smul, smul_add]
    abel
  map_smul' r v := by
    simp only [LinearMap.BilinForm.smul_left, RingHom.id_apply, smul_add, mul_smul]
    rw [smul_comm c r]

/-- Pointwise evaluation formula for `symplecticPLTransvection`. -/
@[scoped simp] theorem symplecticPLTransvection_apply (ω : LinearMap.BilinForm R V) (δ : V) (c : R)
    (v : V) : symplecticPLTransvection ω δ c v = v + c • (ω v δ • δ) := rfl

/-- Unfolding identity expressing `symplecticPLTransvection` as $\mathrm{id}_V + N_{\delta, c}$. -/
theorem symplecticPLTransvection_eq_id_add_variation (ω : LinearMap.BilinForm R V) (δ : V)
    (c : R) : symplecticPLTransvection ω δ c = LinearMap.id + symplecticPLVariation ω δ c :=
  LinearMap.ext fun _ ↦ rfl

/-- Subtracting $\mathrm{id}_V$ from `symplecticPLTransvection` recovers `symplecticPLVariation`. -/
theorem symplecticPLTransvection_sub_id (ω : LinearMap.BilinForm R V) (δ : V) (c : R) :
    symplecticPLTransvection ω δ c - LinearMap.id = symplecticPLVariation ω δ c := by
  ext v
  simp

/-- At scalar parameter $c = 0$, `symplecticPLTransvection` is the identity linear map. -/
@[simp] theorem symplecticPLTransvection_zero (ω : LinearMap.BilinForm R V) (δ : V) :
    symplecticPLTransvection ω δ 0 = LinearMap.id := by
  ext v
  simp

/-- For the zero cycle $\delta = 0$, `symplecticPLTransvection` is the identity linear map. -/
@[simp] theorem symplecticPLTransvection_zero_cycle (ω : LinearMap.BilinForm R V) (c : R) :
    symplecticPLTransvection ω 0 c = LinearMap.id := by
  ext v
  simp

/-- Bridge identifying `symplecticPLTransvection ω δ c` with `LinearMap.transvection` for the
linear functional $v \mapsto c \, \omega(v, \delta)$ and direction vector $\delta$. -/
theorem symplecticPLTransvection_eq_transvection (ω : LinearMap.BilinForm R V) (δ : V) (c : R) :
    symplecticPLTransvection ω δ c = LinearMap.transvection (c • ω.flip δ) δ := by
  ext v
  simp [LinearMap.transvection.apply, mul_smul]

/-- When $\omega$ is alternating, `symplecticPLTransvection` fixes its vanishing cycle $\delta$. -/
theorem symplecticPLTransvection_self (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c : R) : symplecticPLTransvection ω δ c δ = δ := by
  simp [hω.self_eq_zero δ]

/-- Every vector $v$ satisfying $\omega(v, \delta) = 0$ is fixed by `symplecticPLTransvection`. -/
theorem symplecticPLTransvection_apply_of_ortho (ω : LinearMap.BilinForm R V) (δ : V) (c : R)
    {v : V} (hv : ω v δ = 0) : symplecticPLTransvection ω δ c v = v := by
  simp [hv]

/-- Additive one-parameter composition law: for an alternating form $\omega$, composing the
transvections along $\delta$ with parameters $c_1$ and $c_2$ yields parameter $c_1 + c_2$. -/
theorem symplecticPLTransvection_comp (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c₁ c₂ : R) :
    symplecticPLTransvection ω δ c₁ ∘ₗ symplecticPLTransvection ω δ c₂ =
      symplecticPLTransvection ω δ (c₁ + c₂) := by
  ext v
  simp only [LinearMap.comp_apply, symplecticPLTransvection_apply, LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.smul_left, hω.self_eq_zero δ, mul_zero, add_zero, add_smul]
  abel

/-- Right-inverse law for `symplecticPLTransvection` along an alternating form $\omega$. -/
theorem symplecticPLTransvection_comp_neg (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c : R) : symplecticPLTransvection ω δ c ∘ₗ symplecticPLTransvection ω δ (-c) = LinearMap.id :=
  by rw [symplecticPLTransvection_comp ω hω δ c (-c), add_neg_cancel, symplecticPLTransvection_zero]

/-- Left-inverse law for `symplecticPLTransvection` along an alternating form $\omega$. -/
theorem symplecticPLTransvection_neg_comp (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c : R) : symplecticPLTransvection ω δ (-c) ∘ₗ symplecticPLTransvection ω δ c = LinearMap.id :=
  by rw [symplecticPLTransvection_comp ω hω δ (-c) c, neg_add_cancel, symplecticPLTransvection_zero]

/-- The symplectic Picard--Lefschetz transvection bundled as an $R$-linear automorphism
$V \simeq_R V$, with explicit inverse `symplecticPLTransvection ω δ (-c)`. -/
def symplecticPLLinearEquiv (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V) (c : R) :
    V ≃ₗ[R] V :=
  { symplecticPLTransvection ω δ c with
    invFun := symplecticPLTransvection ω δ (-c)
    left_inv := fun v ↦ LinearMap.congr_fun (symplecticPLTransvection_neg_comp ω hω δ c) v
    right_inv := fun v ↦ LinearMap.congr_fun (symplecticPLTransvection_comp_neg ω hω δ c) v }

@[scoped simp] theorem symplecticPLLinearEquiv_apply (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt)
    (δ : V) (c : R) (v : V) : symplecticPLLinearEquiv ω hω δ c v = v + c • (ω v δ • δ) := rfl

/-- Underlying linear map of `symplecticPLLinearEquiv`. -/
theorem toLinearMap_symplecticPLLinearEquiv (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c : R) : (symplecticPLLinearEquiv ω hω δ c : V →ₗ[R] V) = symplecticPLTransvection ω δ c := rfl

/-- At $c = 0$, `symplecticPLLinearEquiv` is the identity equivalence `LinearEquiv.refl R V`. -/
@[simp] theorem symplecticPLLinearEquiv_zero (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V) :
    symplecticPLLinearEquiv ω hω δ 0 = LinearEquiv.refl R V := by
  ext v
  simp

/-- The inverse equivalence of `symplecticPLLinearEquiv ω hω δ c` negates the scalar $c$. -/
theorem symplecticPLLinearEquiv_symm (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V) (c : R) :
    (symplecticPLLinearEquiv ω hω δ c).symm = symplecticPLLinearEquiv ω hω δ (-c) :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Group-inverse formula for `symplecticPLLinearEquiv` in the automorphism group $V \simeq_R V$. -/
theorem symplecticPLLinearEquiv_inv (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V) (c : R) :
    (symplecticPLLinearEquiv ω hω δ c)⁻¹ = symplecticPLLinearEquiv ω hω δ (-c) :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Group-multiplication law for `symplecticPLLinearEquiv` in $V \simeq_R V$. -/
theorem symplecticPLLinearEquiv_mul (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c₁ c₂ : R) :
    symplecticPLLinearEquiv ω hω δ c₁ * symplecticPLLinearEquiv ω hω δ c₂ =
      symplecticPLLinearEquiv ω hω δ (c₁ + c₂) :=
  LinearEquiv.toLinearMap_inj.mp (symplecticPLTransvection_comp ω hω δ c₁ c₂)

/-- Natural-number power formula for `symplecticPLLinearEquiv`. -/
theorem symplecticPLLinearEquiv_pow (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c : R) (n : ℕ) :
    symplecticPLLinearEquiv ω hω δ c ^ n = symplecticPLLinearEquiv ω hω δ ((n : R) * c) := by
  induction n with
  | zero =>
    ext v
    simp
  | succ k ih =>
    rw [pow_succ, ih, symplecticPLLinearEquiv_mul]
    push_cast
    rw [add_mul, one_mul]

/-- Integer power formula for `symplecticPLLinearEquiv`. -/
theorem symplecticPLLinearEquiv_zpow (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c : R) (n : ℤ) :
    symplecticPLLinearEquiv ω hω δ c ^ n = symplecticPLLinearEquiv ω hω δ ((n : R) * c) := by
  cases n with
  | ofNat k => simpa using symplecticPLLinearEquiv_pow ω hω δ c k
  | negSucc k =>
    rw [zpow_negSucc, symplecticPLLinearEquiv_pow, symplecticPLLinearEquiv_inv]
    congr 1
    push_cast
    ring

/-- The additive one-parameter subgroup $\mathrm{Multiplicative}(R) \to \mathrm{Aut}_R(V)$ sending
$c \mapsto T_{\delta, c}$. -/
def symplecticPLOneParamSubgroup (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V) :
    Multiplicative R →* (V ≃ₗ[R] V) where
  toFun c := symplecticPLLinearEquiv ω hω δ (Multiplicative.toAdd c)
  map_one' := by
    ext v
    simp
  map_mul' c₁ c₂ := by simp [symplecticPLLinearEquiv_mul]

@[scoped simp] theorem symplecticPLOneParamSubgroup_apply (ω : LinearMap.BilinForm R V)
    (hω : ω.IsAlt) (δ : V) (c : Multiplicative R) :
    symplecticPLOneParamSubgroup ω hω δ c =
      symplecticPLLinearEquiv ω hω δ (Multiplicative.toAdd c) := rfl

/-- The group $\mathrm{Sp}(V, \omega)$ of $R$-linear automorphisms of $V$ preserving a bilinear
form $\omega$. -/
def symplecticBilinGroup (ω : LinearMap.BilinForm R V) : Subgroup (V ≃ₗ[R] V) where
  carrier := { g | ∀ u v, ω (g u) (g v) = ω u v }
  one_mem' _ _ := rfl
  mul_mem' {g₁ g₂} hg₁ hg₂ u v := (hg₁ (g₂ u) (g₂ v)).trans (hg₂ u v)
  inv_mem' {g} hg u v := by
    have h := hg (g.symm u) (g.symm v)
    simpa using h.symm

/-- Membership in `symplecticBilinGroup ω` means preserving $\omega$ on all pairs of vectors. -/
theorem mem_symplecticBilinGroup_iff (ω : LinearMap.BilinForm R V) {g : V ≃ₗ[R] V} :
    g ∈ symplecticBilinGroup ω ↔ ∀ u v, ω (g u) (g v) = ω u v :=
  Iff.rfl

/-- Symplectic isometry preservation: for any alternating bilinear form $\omega$ over an arbitrary
commutative ring $R$, `symplecticPLTransvection ω δ c` preserves $\omega$. -/
theorem symplecticPLTransvection_preserves_form (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt)
    (δ : V) (c : R) (u v : V) :
    ω (symplecticPLTransvection ω δ c u) (symplecticPLTransvection ω δ c v) = ω u v := by
  have hδ : ω δ δ = 0 := hω.self_eq_zero δ
  have hskew : ω δ v = -ω v δ := (hω.neg_eq v δ).symm
  simp only [symplecticPLTransvection_apply, LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
    hδ, mul_zero, add_zero, hskew]
  ring

/-- Bilinear-form composition identity $\omega \circ (T_{\delta, c} \times T_{\delta, c}) = \omega$
for an alternating form $\omega$. -/
theorem comp_symplecticPLTransvection (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c : R) :
    ω.comp (symplecticPLTransvection ω δ c) (symplecticPLTransvection ω δ c) = ω := by
  ext u v
  exact symplecticPLTransvection_preserves_form ω hω δ c u v

/-- Every symplectic Picard--Lefschetz transvection belongs to `symplecticBilinGroup ω`. -/
theorem symplecticPLLinearEquiv_mem_symplecticBilinGroup (ω : LinearMap.BilinForm R V)
    (hω : ω.IsAlt) (δ : V) (c : R) :
    symplecticPLLinearEquiv ω hω δ c ∈ symplecticBilinGroup ω :=
  fun u v ↦ symplecticPLTransvection_preserves_form ω hω δ c u v

/-- Index-two unipotency: for an alternating form $\omega$, $(T_{\delta, c} - \mathrm{id}_V)^2 = 0$
in the endomorphism ring $\mathrm{End}_R(V)$. -/
theorem symplecticPLTransvection_sub_id_sq_eq_zero (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt)
    (δ : V) (c : R) :
    (symplecticPLTransvection ω δ c - LinearMap.id) ^ 2 = 0 := by
  rw [symplecticPLTransvection_sub_id, sq, Module.End.mul_eq_comp]
  exact symplecticPLVariation_comp_eq_zero ω hω δ c c

/-- Rank-at-most-one bound: the image of $T_{\delta, c} - \mathrm{id}_V$ lies inside the cyclic
submodule $R \cdot \delta$ spanned by the vanishing cycle $\delta$. -/
theorem range_symplecticPLTransvection_sub_id_le (ω : LinearMap.BilinForm R V) (δ : V) (c : R) :
    LinearMap.range (symplecticPLTransvection ω δ c - LinearMap.id) ≤ R ∙ δ := by
  rintro w ⟨v, rfl⟩
  rw [symplecticPLTransvection_sub_id, symplecticPLVariation_apply, smul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨c * ω v δ, rfl⟩

/-- Equivariant conjugation of `symplecticPLTransvection` by any $\omega$-isometry
$g : V \simeq_R V$: $g \circ T_{\delta, c} \circ g^{-1} = T_{g(\delta), c}$. -/
theorem conj_symplecticPLTransvection (ω : LinearMap.BilinForm R V) (δ : V) (c : R)
    (g : V ≃ₗ[R] V) (hg : ∀ u v, ω (g u) (g v) = ω u v) :
    (g : V →ₗ[R] V) ∘ₗ symplecticPLTransvection ω δ c ∘ₗ (g.symm : V →ₗ[R] V) =
      symplecticPLTransvection ω (g δ) c := by
  ext x
  have hx : ω (g.symm x) δ = ω x (g δ) := by
    have h := hg (g.symm x) δ
    simpa using h.symm
  simp [symplecticPLTransvection_apply, hx]

/-- Group-level equivariant conjugation of `symplecticPLLinearEquiv` in $\mathrm{Aut}_R(V)$ by any
$\omega$-isometry $g \in \mathrm{Sp}(V, \omega)$. -/
theorem conj_symplecticPLLinearEquiv (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c : R) (g : V ≃ₗ[R] V) (hg : ∀ u v, ω (g u) (g v) = ω u v) :
    g * symplecticPLLinearEquiv ω hω δ c * g⁻¹ = symplecticPLLinearEquiv ω hω (g δ) c := by
  apply LinearEquiv.toLinearMap_inj.mp
  exact conj_symplecticPLTransvection ω δ c g hg

/-- For any symmetric bilinear form $B$ over a commutative ring $R$, membership in the orthogonal
complement $(R \cdot \delta)^\perp_B$ is equivalent to $B(v, \delta) = 0$. -/
theorem mem_orthogonal_span_singleton_iff (B : LinearMap.BilinForm R V) (hB : B.IsSymm)
    (δ v : V) :
    v ∈ B.orthogonal (R ∙ δ) ↔ B v δ = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [hB.eq v δ]
    exact h δ (Submodule.mem_span_singleton_self δ)
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [LinearMap.BilinForm.smul_left, hB.eq δ v, h, mul_zero]

/-- Identification of $(R \cdot \delta)^\perp_B$ with $\ker(v \mapsto B(v, \delta))$ for any
symmetric bilinear form $B$. -/
theorem orthogonal_span_singleton_eq_ker (B : LinearMap.BilinForm R V) (hB : B.IsSymm) (δ : V) :
    B.orthogonal (R ∙ δ) = LinearMap.ker (B.flip δ) := by
  ext v
  exact mem_orthogonal_span_singleton_iff B hB δ v

end SymplecticCommRing

section SymplecticDet

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V]

/-- Over a finite free $R$-module $V$, every symplectic Picard--Lefschetz transvection has
determinant $+1$. -/
theorem det_symplecticPLTransvection (ω : LinearMap.BilinForm R V) (hω : ω.IsAlt) (δ : V)
    (c : R) :
    LinearMap.det (symplecticPLTransvection ω δ c) = 1 := by
  rw [symplecticPLTransvection_eq_transvection, LinearMap.transvection.det]
  have hδ : ω δ δ = 0 := hω.self_eq_zero δ
  simp [hδ]

end SymplecticDet

section SymplecticFieldOrder

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field $K$, the image of $T_{\delta, c} - \mathrm{id}_V$ has dimension at most $1$. -/
theorem finrank_range_symplecticPLTransvection_sub_id_le_one (ω : LinearMap.BilinForm K V)
    (δ : V) (c : K) :
    Module.finrank K (LinearMap.range (symplecticPLTransvection ω δ c - LinearMap.id)) ≤ 1 := by
  by_cases hδ : δ = 0
  · subst hδ
    rw [symplecticPLTransvection_zero_cycle, sub_self, LinearMap.range_zero, finrank_bot]
    exact Nat.zero_le 1
  · have hfin1 : Module.finrank K ↥(K ∙ δ) = 1 := finrank_span_singleton hδ
    have : FiniteDimensional K ↥(K ∙ δ) := FiniteDimensional.of_finrank_eq_succ hfin1
    exact (Submodule.finrank_mono (range_symplecticPLTransvection_sub_id_le ω δ c)).trans hfin1.le

/-- Exact vanishing characterization for powers of a nontrivial symplectic Picard--Lefschetz
transvection over a field $K$: if $c \ne 0$ and $\omega(v_0, \delta) \ne 0$, then
$T_{\delta, c}^n = 1$ if and only if $(n : K) = 0$. -/
theorem symplecticPLLinearEquiv_pow_eq_one_iff (ω : LinearMap.BilinForm K V) (hω : ω.IsAlt)
    {δ v₀ : V} {c : K} (hv₀ : ω v₀ δ ≠ 0) (hc : c ≠ 0) (n : ℕ) :
    symplecticPLLinearEquiv ω hω δ c ^ n = 1 ↔ (n : K) = 0 := by
  rw [symplecticPLLinearEquiv_pow]
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · have hδ_ne : δ ≠ 0 := by
      rintro rfl
      exact hv₀ (LinearMap.BilinForm.zero_right v₀)
    have happ : symplecticPLLinearEquiv ω hω δ ((n : K) * c) v₀ = v₀ := by
      simpa using LinearEquiv.congr_fun h v₀
    rw [symplecticPLLinearEquiv_apply, smul_smul, add_eq_left, smul_eq_zero] at happ
    have hmul : (n : K) * c * ω v₀ δ = 0 := by
      simpa [mul_assoc] using happ.resolve_right hδ_ne
    have hnc : (n : K) * c = 0 := (mul_eq_zero.mp hmul).resolve_right hv₀
    exact (mul_eq_zero.mp hnc).resolve_right hc
  · rw [hn, zero_mul, symplecticPLLinearEquiv_zero]
    rfl

/-- A symplectic Picard--Lefschetz transvection with $c \ne 0$ and $\omega(v_0, \delta) \ne 0$ is
nontrivial ($T_{\delta, c} \ne \mathrm{id}_V$). -/
theorem symplecticPLLinearEquiv_ne_one (ω : LinearMap.BilinForm K V) (hω : ω.IsAlt)
    {δ v₀ : V} {c : K} (hv₀ : ω v₀ δ ≠ 0) (hc : c ≠ 0) :
    symplecticPLLinearEquiv ω hω δ c ≠ 1 := by
  intro h
  have h1 : symplecticPLLinearEquiv ω hω δ c ^ 1 = 1 := by
    simpa using h
  have hcast : ((1 : ℕ) : K) = 0 := (symplecticPLLinearEquiv_pow_eq_one_iff ω hω hv₀ hc 1).mp h1
  simp at hcast

end SymplecticFieldOrder

section SymplecticCharZero

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Over a field $K$ of characteristic zero, any symplectic Picard--Lefschetz transvection with
$c \ne 0$ and $\omega(v_0, \delta) \ne 0$ does not have finite multiplicative order. -/
theorem not_isOfFinOrder_symplecticPLLinearEquiv (ω : LinearMap.BilinForm K V) (hω : ω.IsAlt)
    {δ v₀ : V} {c : K} (hv₀ : ω v₀ δ ≠ 0) (hc : c ≠ 0) :
    ¬IsOfFinOrder (symplecticPLLinearEquiv ω hω δ c) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn_pos, hn_eq⟩
  have hcast : (n : K) = 0 := (symplecticPLLinearEquiv_pow_eq_one_iff ω hω hv₀ hc n).mp hn_eq
  exact Nat.cast_ne_zero.mpr hn_pos.ne' hcast

/-- Over a field $K$ of characteristic zero, any symplectic Picard--Lefschetz transvection with
$c \ne 0$ and $\omega(v_0, \delta) \ne 0$ has infinite multiplicative order (`orderOf = 0`). -/
theorem orderOf_symplecticPLLinearEquiv_eq_zero (ω : LinearMap.BilinForm K V) (hω : ω.IsAlt)
    {δ v₀ : V} {c : K} (hv₀ : ω v₀ δ ≠ 0) (hc : c ≠ 0) :
    orderOf (symplecticPLLinearEquiv ω hω δ c) = 0 :=
  orderOf_eq_zero (not_isOfFinOrder_symplecticPLLinearEquiv ω hω hv₀ hc)

end SymplecticCharZero

section SymplecticCharP

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field $K$ of characteristic $p$, the $p$-th power of every symplectic Picard--Lefschetz
transvection is the identity. -/
theorem symplecticPLLinearEquiv_pow_char (p : ℕ) [CharP K p] (ω : LinearMap.BilinForm K V)
    (hω : ω.IsAlt) (δ : V) (c : K) :
    symplecticPLLinearEquiv ω hω δ c ^ p = 1 := by
  rw [symplecticPLLinearEquiv_pow, CharP.cast_eq_zero K p, zero_mul, symplecticPLLinearEquiv_zero]
  rfl

/-- Over a field $K$ of prime characteristic $p$, any symplectic Picard--Lefschetz transvection
with $c \ne 0$ and $\omega(v_0, \delta) \ne 0$ has exact multiplicative order $p$. -/
theorem orderOf_symplecticPLLinearEquiv_eq_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    (ω : LinearMap.BilinForm K V) (hω : ω.IsAlt) {δ v₀ : V} {c : K} (hv₀ : ω v₀ δ ≠ 0)
    (hc : c ≠ 0) :
    orderOf (symplecticPLLinearEquiv ω hω δ c) = p :=
  orderOf_eq_prime (symplecticPLLinearEquiv_pow_char p ω hω δ c)
    (symplecticPLLinearEquiv_ne_one ω hω hv₀ hc)

end SymplecticCharP

/-! ### 2. Orthogonal Picard--Lefschetz Reflections -/

section OrthogonalField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The orthogonal Picard--Lefschetz reflection $R_\delta : V \simeq_K V$ associated with a
bilinear form $B$ over a field $K$ and an anisotropic vanishing cycle $\delta \in V$
($B(\delta, \delta) \ne 0$), sending $v \mapsto v - (2 B(v, \delta) / B(\delta, \delta)) \delta$. -/
noncomputable def orthogonalPLReflection (B : LinearMap.BilinForm K V) (δ : V)
    (hδ : B δ δ ≠ 0) : V ≃ₗ[K] V where
  toFun v := v - (2 * B v δ / B δ δ) • δ
  invFun v := v - (2 * B v δ / B δ δ) • δ
  map_add' u v := by
    simp only [LinearMap.BilinForm.add_left, mul_add, add_div, add_smul]
    abel
  map_smul' r v := by
    simp only [LinearMap.BilinForm.smul_left, RingHom.id_apply, smul_sub]
    have hmul : 2 * (r * B v δ) / B δ δ = r * (2 * B v δ / B δ δ) := by
      ring
    rw [hmul, mul_smul]
  left_inv v := by
    dsimp only
    have hBδ : B (v - (2 * B v δ / B δ δ) • δ) δ = -B v δ := by
      rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left, div_mul_cancel₀ _ hδ]
      ring
    rw [hBδ, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv v := by
    dsimp only
    have hBδ : B (v - (2 * B v δ / B δ δ) • δ) δ = -B v δ := by
      rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left, div_mul_cancel₀ _ hδ]
      ring
    rw [hBδ, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Pointwise evaluation formula for `orthogonalPLReflection`. -/
@[scoped simp] theorem orthogonalPLReflection_apply (B : LinearMap.BilinForm K V) (δ : V)
    (hδ : B δ δ ≠ 0) (v : V) :
    orthogonalPLReflection B δ hδ v = v - (2 * B v δ / B δ δ) • δ := rfl

/-- Normalized Picard--Lefschetz reflection for a root cycle satisfying $B(\delta, \delta) = 2$,
sending $v \mapsto v - B(v, \delta) \cdot \delta$. -/
def normalizedOrthogonalPLReflection (B : LinearMap.BilinForm K V) (δ : V)
    (hδ2 : B δ δ = 2) : V ≃ₗ[K] V :=
  have hinv : ∀ v : V,
      (v - B v δ • δ) - B (v - B v δ • δ) δ • δ = v := fun v ↦ by
    simp only [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left, hδ2]
    rw [sub_sub, ← add_smul, show B v δ + (B v δ - B v δ * 2) = 0 by ring, zero_smul, sub_zero]
  { toFun := fun v ↦ v - B v δ • δ
    invFun := fun v ↦ v - B v δ • δ
    map_add' := fun u v ↦ by
      simp only [LinearMap.BilinForm.add_left, add_smul]
      abel
    map_smul' := fun r v ↦ by
      simp only [LinearMap.BilinForm.smul_left, RingHom.id_apply, smul_sub, mul_smul]
    left_inv := hinv
    right_inv := hinv }

@[scoped simp] theorem normalizedOrthogonalPLReflection_apply (B : LinearMap.BilinForm K V) (δ : V)
    (hδ2 : B δ δ = 2) (v : V) :
    normalizedOrthogonalPLReflection B δ hδ2 v = v - B v δ • δ := rfl

/-- When $\mathrm{char}(K) \ne 2$ and $B(\delta, \delta) = 2$, `orthogonalPLReflection` specializes
to `normalizedOrthogonalPLReflection`, i.e., $R_\delta(v) = v - B(v, \delta)\delta$. -/
theorem orthogonalPLReflection_eq_normalized (B : LinearMap.BilinForm K V) (h2 : (2 : K) ≠ 0)
    (δ : V) (hδ2 : B δ δ = 2) :
    orthogonalPLReflection B δ (hδ2.symm ▸ h2) = normalizedOrthogonalPLReflection B δ hδ2 := by
  ext v
  simp only [orthogonalPLReflection_apply, normalizedOrthogonalPLReflection_apply, hδ2]
  rw [mul_div_cancel_left₀ (B v δ) h2]

/-- The orthogonal group $\mathrm{O}(V, B)$ of $K$-linear automorphisms preserving $B$. -/
def orthogonalBilinGroup (B : LinearMap.BilinForm K V) : Subgroup (V ≃ₗ[K] V) :=
  symplecticBilinGroup B

/-- Membership in `orthogonalBilinGroup B` means preserving $B$ on all pairs of vectors. -/
theorem mem_orthogonalBilinGroup_iff (B : LinearMap.BilinForm K V) {g : V ≃ₗ[K] V} :
    g ∈ orthogonalBilinGroup B ↔ ∀ u v, B (g u) (g v) = B u v := Iff.rfl

/-- The special orthogonal group $\mathrm{SO}(V, B)$ of $B$-isometries of unit determinant. -/
def specialOrthogonalBilinGroup (B : LinearMap.BilinForm K V) : Subgroup (V ≃ₗ[K] V) where
  carrier := { g | g ∈ orthogonalBilinGroup B ∧ LinearMap.det (g : V →ₗ[K] V) = 1 }
  one_mem' := ⟨fun _ _ ↦ rfl, LinearMap.det_id⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨(orthogonalBilinGroup B).mul_mem hg₁.1 hg₂.1, by
    rw [LinearEquiv.coe_toLinearMap_mul, map_mul, hg₁.2, hg₂.2, mul_one]⟩
  inv_mem' {g} hg := ⟨(orthogonalBilinGroup B).inv_mem hg.1, by
    have hmul := LinearEquiv.det_mul_det_symm g
    rw [hg.2, one_mul] at hmul
    exact hmul⟩

/-- Membership characterization for `specialOrthogonalBilinGroup B`. -/
theorem mem_specialOrthogonalBilinGroup_iff (B : LinearMap.BilinForm K V) {g : V ≃ₗ[K] V} :
    g ∈ specialOrthogonalBilinGroup B ↔
      g ∈ orthogonalBilinGroup B ∧ LinearMap.det (g : V →ₗ[K] V) = 1 := Iff.rfl

/-- Orthogonal isometry preservation: when $B$ is symmetric, `orthogonalPLReflection B δ hδ`
preserves $B$ on all vectors $u, v \in V$. -/
theorem orthogonalPLReflection_preserves_form (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (δ : V) (hδ : B δ δ ≠ 0) (u v : V) :
    B (orthogonalPLReflection B δ hδ u) (orthogonalPLReflection B δ hδ v) = B u v := by
  simp only [orthogonalPLReflection_apply, LinearMap.BilinForm.sub_left,
    LinearMap.BilinForm.sub_right, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
    hB.eq δ v]
  field_simp
  ring

/-- Every orthogonal reflection for a symmetric form $B$ lies in $\mathrm{O}(V, B)$. -/
theorem orthogonalPLReflection_mem_orthogonalBilinGroup (B : LinearMap.BilinForm K V)
    (hB : B.IsSymm) (δ : V) (hδ : B δ δ ≠ 0) :
    orthogonalPLReflection B δ hδ ∈ orthogonalBilinGroup B :=
  fun u v ↦ orthogonalPLReflection_preserves_form B hB δ hδ u v

/-- `orthogonalPLReflection` negates the vanishing cycle $\delta$: $R_\delta(\delta) = -\delta$. -/
theorem orthogonalPLReflection_self (B : LinearMap.BilinForm K V) (δ : V) (hδ : B δ δ ≠ 0) :
    orthogonalPLReflection B δ hδ δ = -δ := by
  rw [orthogonalPLReflection_apply, mul_div_cancel_right₀ (2 : K) hδ, two_smul]
  abel

/-- On the cyclic line $K \cdot \delta$, `orthogonalPLReflection` acts by $-1$. -/
theorem orthogonalPLReflection_apply_of_mem_span (B : LinearMap.BilinForm K V) (δ : V)
    (hδ : B δ δ ≠ 0) {v : V} (hv : v ∈ K ∙ δ) : orthogonalPLReflection B δ hδ v = -v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, orthogonalPLReflection_self, smul_neg]

/-- Every vector in $(K \cdot \delta)^\perp_B$ is fixed pointwise by `orthogonalPLReflection`. -/
theorem orthogonalPLReflection_apply_of_mem_orthogonal (B : LinearMap.BilinForm K V)
    (hB : B.IsSymm) (δ : V) (hδ : B δ δ ≠ 0) {v : V} (hv : v ∈ B.orthogonal (K ∙ δ)) :
    orthogonalPLReflection B δ hδ v = v := by
  simp [(mem_orthogonal_span_singleton_iff B hB δ v).mp hv]

/-- When $\mathrm{char}(K) \ne 2$ and $B$ is symmetric, the fixed-point subspace of
`orthogonalPLReflection B δ hδ` is the orthogonal hyperplane $(K \cdot \delta)^\perp_B$. -/
theorem fixedSubmodule_orthogonalPLReflection (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (h2 : (2 : K) ≠ 0) (δ : V) (hδ : B δ δ ≠ 0) :
    LinearMap.fixedSubmodule (orthogonalPLReflection B δ hδ : V →ₗ[K] V) =
      B.orthogonal (K ∙ δ) := by
  have hδ_ne : δ ≠ 0 := LinearMap.BilinForm.ne_zero_of_not_isOrtho_self δ hδ
  ext v
  rw [LinearMap.mem_fixedSubmodule_iff, LinearEquiv.coe_coe,
    mem_orthogonal_span_singleton_iff B hB δ v]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  rw [orthogonalPLReflection_apply, sub_eq_self, smul_eq_zero] at hv
  have hdiv : 2 * B v δ / B δ δ = 0 := hv.resolve_right hδ_ne
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hδ)).resolve_left h2

/-- Direct-sum decomposition $V = (K \cdot \delta) \oplus (K \cdot \delta)^\perp_B$ for any
anisotropic vanishing cycle $\delta$ ($B(\delta, \delta) \ne 0$). -/
theorem isCompl_span_vanishingCycle_orthogonal (B : LinearMap.BilinForm K V) (δ : V)
    (hδ : B δ δ ≠ 0) : IsCompl (K ∙ δ) (B.orthogonal (K ∙ δ)) :=
  B.isCompl_span_singleton_orthogonal hδ

/-- Canonical direct-sum linear isomorphism $((K \cdot \delta) \times (K \cdot \delta)^\perp_B)
\simeq_K V$ induced by an anisotropic vanishing cycle $\delta$. -/
noncomputable def orthogonalPLDirectSumEquiv (B : LinearMap.BilinForm K V) (δ : V)
    (hδ : B δ δ ≠ 0) : (↥(K ∙ δ) × ↥(B.orthogonal (K ∙ δ))) ≃ₗ[K] V :=
  Submodule.prodEquivOfIsCompl (K ∙ δ) (B.orthogonal (K ∙ δ))
    (isCompl_span_vanishingCycle_orthogonal B δ hδ)

/-- `orthogonalPLReflection` is self-inverse (`R.symm = R`). -/
theorem orthogonalPLReflection_symm (B : LinearMap.BilinForm K V) (δ : V) (hδ : B δ δ ≠ 0) :
    (orthogonalPLReflection B δ hδ).symm = orthogonalPLReflection B δ hδ := rfl

/-- `orthogonalPLReflection` is a linear involution: $R_\delta \circ R_\delta = \mathrm{id}_V$. -/
theorem orthogonalPLReflection_comp_self (B : LinearMap.BilinForm K V) (δ : V) (hδ : B δ δ ≠ 0) :
    (orthogonalPLReflection B δ hδ : V →ₗ[K] V) ∘ₗ (orthogonalPLReflection B δ hδ : V →ₗ[K] V) =
      LinearMap.id :=
  LinearMap.ext (orthogonalPLReflection B δ hδ).left_inv

/-- In the automorphism group $V \simeq_K V$, `orthogonalPLReflection` squares to $1$. -/
theorem orthogonalPLReflection_sq (B : LinearMap.BilinForm K V) (δ : V) (hδ : B δ δ ≠ 0) :
    orthogonalPLReflection B δ hδ ^ 2 = 1 := by
  rw [sq]
  exact LinearEquiv.toLinearMap_inj.mp (orthogonalPLReflection_comp_self B δ hδ)

/-- When $\mathrm{char}(K) \ne 2$, `orthogonalPLReflection B δ hδ` is nontrivial ($R_\delta \ne 1$)
because $R_\delta(\delta) = -\delta \ne \delta$. -/
theorem orthogonalPLReflection_ne_one (B : LinearMap.BilinForm K V) (h2 : (2 : K) ≠ 0) (δ : V)
    (hδ : B δ δ ≠ 0) :
    orthogonalPLReflection B δ hδ ≠ 1 := by
  have hδ_ne : δ ≠ 0 := LinearMap.BilinForm.ne_zero_of_not_isOrtho_self δ hδ
  intro h
  have happ : orthogonalPLReflection B δ hδ δ = δ := by
    simpa using LinearEquiv.congr_fun h δ
  rw [orthogonalPLReflection_self] at happ
  have htwo : (2 : K) • δ = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp happ.symm
  exact h2 ((smul_eq_zero.mp htwo).resolve_right hδ_ne)

/-- When $\mathrm{char}(K) \ne 2$, `orthogonalPLReflection B δ hδ` has exact multiplicative order
$2$. -/
theorem orderOf_orthogonalPLReflection (B : LinearMap.BilinForm K V) (h2 : (2 : K) ≠ 0) (δ : V)
    (hδ : B δ δ ≠ 0) :
    orderOf (orthogonalPLReflection B δ hδ) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime
    (orthogonalPLReflection_sq B δ hδ) (orthogonalPLReflection_ne_one B h2 δ hδ)

/-- Non-unipotency in characteristic $\ne 2$: unlike symplectic transvections, an orthogonal
Picard--Lefschetz reflection satisfies $(R_\delta - \mathrm{id}_V)^2 \ne 0$. -/
theorem orthogonalPLReflection_sub_id_sq_ne_zero (B : LinearMap.BilinForm K V) (h2 : (2 : K) ≠ 0)
    (δ : V) (hδ : B δ δ ≠ 0) :
    ((orthogonalPLReflection B δ hδ : V →ₗ[K] V) - LinearMap.id) ^ 2 ≠ 0 := by
  have hδ_ne : δ ≠ 0 := LinearMap.BilinForm.ne_zero_of_not_isOrtho_self δ hδ
  intro hsq
  let N : V →ₗ[K] V := (orthogonalPLReflection B δ hδ : V →ₗ[K] V) - LinearMap.id
  have hNδ : N δ = -((2 : K) • δ) := by
    rw [LinearMap.sub_apply, LinearEquiv.coe_coe, orthogonalPLReflection_self,
      LinearMap.id_apply, two_smul]
    abel
  have happ : N (N δ) = 0 := by
    simpa [N, sq, Module.End.mul_eq_comp] using LinearMap.congr_fun hsq δ
  rw [hNδ, map_neg, map_smul, hNδ, smul_neg, neg_neg, smul_smul] at happ
  exact mul_ne_zero h2 h2 ((smul_eq_zero.mp happ).resolve_right hδ_ne)

/-- Equivariant conjugation of `orthogonalPLReflection` by any $B$-isometry $g : V \simeq_K V$:
$g \circ R_\delta \circ g^{-1} = R_{g(\delta)}$. -/
theorem conj_orthogonalPLReflection (B : LinearMap.BilinForm K V) (δ : V) (hδ : B δ δ ≠ 0)
    (g : V ≃ₗ[K] V) (hg : ∀ u v, B (g u) (g v) = B u v) :
    g * orthogonalPLReflection B δ hδ * g⁻¹ =
      orthogonalPLReflection B (g δ) ((hg δ δ).symm ▸ hδ) := by
  ext x
  have hx : B (g.symm x) δ = B x (g δ) := by
    have h := hg (g.symm x) δ
    simpa using h.symm
  simp [orthogonalPLReflection_apply, hx, hg δ δ]

/-- Linear-map composition form of equivariant conjugation for `orthogonalPLReflection`. -/
theorem conj_toLinearMap_orthogonalPLReflection (B : LinearMap.BilinForm K V) (δ : V)
    (hδ : B δ δ ≠ 0) (g : V ≃ₗ[K] V) (hg : ∀ u v, B (g u) (g v) = B u v) :
    (g : V →ₗ[K] V) ∘ₗ (orthogonalPLReflection B δ hδ : V →ₗ[K] V) ∘ₗ (g.symm : V →ₗ[K] V) =
      (orthogonalPLReflection B (g δ) ((hg δ δ).symm ▸ hδ) : V →ₗ[K] V) :=
  congrArg LinearEquiv.toLinearMap (conj_orthogonalPLReflection B δ hδ g hg)

/-- Block-diagonalization of `orthogonalPLReflection` along the direct sum
$V \cong (K \cdot \delta) \oplus (K \cdot \delta)^\perp_B$: under `orthogonalPLDirectSumEquiv`,
$R_\delta$ corresponds to $(-\mathrm{id}_{K\delta}) \times \mathrm{id}_{(K\delta)^\perp_B}$. -/
theorem orthogonalPLReflection_conj_directSum (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (δ : V) (hδ : B δ δ ≠ 0) :
    (orthogonalPLReflection B δ hδ : V →ₗ[K] V) =
      (orthogonalPLDirectSumEquiv B δ hδ :
          (↥(K ∙ δ) × ↥(B.orthogonal (K ∙ δ))) →ₗ[K] V) ∘ₗ
        LinearMap.prodMap (-LinearMap.id) LinearMap.id ∘ₗ
        ((orthogonalPLDirectSumEquiv B δ hδ).symm :
          V →ₗ[K] ↥(K ∙ δ) × ↥(B.orthogonal (K ∙ δ))) := by
  rw [← LinearMap.comp_assoc]
  apply ((orthogonalPLDirectSumEquiv B δ hδ).eq_comp_toLinearMap_symm _ _).mpr
  refine LinearMap.ext fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, orthogonalPLDirectSumEquiv,
    Submodule.coe_prodEquivOfIsCompl', map_add,
    orthogonalPLReflection_apply_of_mem_span B δ hδ hx,
    orthogonalPLReflection_apply_of_mem_orthogonal B hB δ hδ hy,
    LinearMap.prodMap_apply, LinearMap.neg_apply, LinearMap.id_apply, Submodule.coe_neg]

end OrthogonalField

section OrthogonalFiniteDimensional

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For an anisotropic vanishing cycle $\delta$, $(K \cdot \delta)^\perp_B$ has codimension $1$
in $V$: $\dim_K (K \cdot \delta)^\perp_B + 1 = \dim_K V$. -/
theorem finrank_orthogonal_vanishingCycle_add_one (B : LinearMap.BilinForm K V) (δ : V)
    (hδ : B δ δ ≠ 0) :
    Module.finrank K (B.orthogonal (K ∙ δ)) + 1 = Module.finrank K V := by
  have hδ_ne : δ ≠ 0 := LinearMap.BilinForm.ne_zero_of_not_isOrtho_self δ hδ
  have heq := LinearEquiv.finrank_eq (orthogonalPLDirectSumEquiv B δ hδ)
  rw [Module.finrank_prod, finrank_span_singleton hδ_ne, add_comm] at heq
  exact heq

/-- Exact determinant theorem for orthogonal Picard--Lefschetz reflections: on a
finite-dimensional $K$-vector space $V$ with symmetric form $B$ and anisotropic vanishing cycle
$\delta$ ($B(\delta, \delta) \ne 0$), $\det(R_\delta) = -1$, proved via the direct-sum
decomposition $V \cong (K \cdot \delta) \oplus (K \cdot \delta)^\perp_B$. -/
theorem det_orthogonalPLReflection (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (δ : V)
    (hδ : B δ δ ≠ 0) :
    LinearMap.det (orthogonalPLReflection B δ hδ : V →ₗ[K] V) = -1 := by
  have hδ_ne : δ ≠ 0 := LinearMap.BilinForm.ne_zero_of_not_isOrtho_self δ hδ
  rw [orthogonalPLReflection_conj_directSum B hB δ hδ, LinearMap.det_conj, LinearMap.det_prodMap]
  have hdet_neg : LinearMap.det (-LinearMap.id : ↥(K ∙ δ) →ₗ[K] ↥(K ∙ δ)) = -1 := by
    rw [← neg_one_smul K (LinearMap.id : ↥(K ∙ δ) →ₗ[K] ↥(K ∙ δ)), LinearMap.det_smul,
      finrank_span_singleton hδ_ne, pow_one, LinearMap.det_id, mul_one]
  rw [hdet_neg, LinearMap.det_id, mul_one]

/-- When $\mathrm{char}(K) \ne 2$, local monodromy $R_\delta$ around a single ordinary double point
has nontrivial quadratic determinant character $\det(R_\delta) = -1 \ne 1$, hence lies in
$\mathrm{O}(V, B) \setminus \mathrm{SO}(V, B)$. -/
theorem orthogonalPLReflection_notMem_specialOrthogonalBilinGroup (B : LinearMap.BilinForm K V)
    (hB : B.IsSymm) (h2 : (2 : K) ≠ 0) (δ : V) (hδ : B δ δ ≠ 0) :
    orthogonalPLReflection B δ hδ ∉ specialOrthogonalBilinGroup B := by
  rw [mem_specialOrthogonalBilinGroup_iff]
  rintro ⟨_, hdet⟩
  rw [det_orthogonalPLReflection B hB δ hδ] at hdet
  have htwo : (2 : K) = 0 := by
    linear_combination -hdet
  exact h2 htwo

end OrthogonalFiniteDimensional

/-! ### 3. Unified Parity Dichotomy, Dwork Realizations, and Sharpness Counterexamples -/

section ParityDichotomy

/-- For an $N$-variable projective hypersurface ($N \ge 2$), the smooth fiber dimension $d = N - 2$
has the same parity as $N$: $N$ is odd iff $N - 2$ is odd, and $N$ is even iff $N - 2$ is even. -/
theorem dworkFiberParity_iff {N : ℕ} (hN : 2 ≤ N) :
    (Odd N ↔ Odd (N - 2)) ∧ (Even N ↔ Even (N - 2)) :=
  ⟨⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by lia⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by lia⟩⟩,
   ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by lia⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by lia⟩⟩⟩

/-- **Picard--Lefschetz Parity Dichotomy**: over a field $K$ with $\mathrm{char}(K) \ne 2$,
(1) for an alternating pairing $\omega$ on a finite-dimensional space $V_1$, the symplectic
transvection $T_{\delta_1, c}$ preserves $\omega$, satisfies $(T_{\delta_1, c} - I)^2 = 0$, and has
$\det(T_{\delta_1, c}) = +1$; whereas
(2) for a symmetric pairing $B$ on a finite-dimensional space $V_2$ and an anisotropic cycle
$\delta_2$ ($B(\delta_2, \delta_2) \ne 0$), the orthogonal reflection $R_{\delta_2}$ preserves $B$,
satisfies $R_{\delta_2}^2 = I$ of exact order $2$, and has $\det(R_{\delta_2}) = -1$. -/
theorem picardLefschetz_parity_dichotomy {K V₁ V₂ : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ω : LinearMap.BilinForm K V₁) (hω : ω.IsAlt) (δ₁ : V₁) (c : K)
    (B : LinearMap.BilinForm K V₂) (hB : B.IsSymm) (δ₂ : V₂) (hδ₂ : B δ₂ δ₂ ≠ 0) :
    (symplecticPLLinearEquiv ω hω δ₁ c ∈ symplecticBilinGroup ω ∧
      (symplecticPLTransvection ω δ₁ c - LinearMap.id) ^ 2 = 0 ∧
      LinearMap.det (symplecticPLTransvection ω δ₁ c) = 1) ∧
    (orthogonalPLReflection B δ₂ hδ₂ ∈ orthogonalBilinGroup B ∧
      orthogonalPLReflection B δ₂ hδ₂ ^ 2 = 1 ∧
      orderOf (orthogonalPLReflection B δ₂ hδ₂) = 2 ∧
      LinearMap.det (orthogonalPLReflection B δ₂ hδ₂ : V₂ →ₗ[K] V₂) = -1) :=
  ⟨⟨symplecticPLLinearEquiv_mem_symplecticBilinGroup ω hω δ₁ c,
    symplecticPLTransvection_sub_id_sq_eq_zero ω hω δ₁ c,
    det_symplecticPLTransvection ω hω δ₁ c⟩,
   ⟨orthogonalPLReflection_mem_orthogonalBilinGroup B hB δ₂ hδ₂,
    orthogonalPLReflection_sq B δ₂ hδ₂,
    orderOf_orthogonalPLReflection B h2 δ₂ hδ₂,
    det_orthogonalPLReflection B hB δ₂ hδ₂⟩⟩

end ParityDichotomy

section ConcreteDworkRealizations

/-- Standard alternating bilinear form on $(l \oplus l) \to R$ induced by `Matrix.J l R`. -/
theorem isAlt_toBilin_J {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R] :
    (Matrix.toBilin' (Matrix.J l R)).IsAlt := by
  intro v
  rw [Matrix.toBilin'_apply', Matrix.J, Matrix.fromBlocks_mulVec]
  simp [dotProduct, Matrix.neg_mulVec, mul_comm]

/-- For every commutative ring $R$ and finite index type $l$, the matrix of any symplectic
Picard--Lefschetz transvection with respect to `Matrix.toBilin' (Matrix.J l R)` lies in
`Matrix.symplecticGroup l R`. -/
theorem toMatrix_symplecticPLTransvection_mem_symplecticGroup {l R : Type*} [Fintype l]
    [DecidableEq l] [CommRing R] (δ : (l ⊕ l) → R) (c : R) :
    LinearMap.toMatrix' (symplecticPLTransvection (Matrix.toBilin' (Matrix.J l R)) δ c) ∈
      Matrix.symplecticGroup l R := by
  rw [SymplecticGroup.mem_iff']
  have hcomp :=
    comp_symplecticPLTransvection (Matrix.toBilin' (Matrix.J l R)) isAlt_toBilin_J δ c
  have hmat := congrArg LinearMap.BilinForm.toMatrix' hcomp
  simpa only [LinearMap.BilinForm.toMatrix'_comp,
    LinearMap.BilinForm.toMatrix'_toBilin'] using hmat

/-- Canonical symplectic pairing on $\mathbb{Q}^4 \cong (\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,2)
\to \mathbb{Q}$ modeling the mirror middle-cohomology piece of the $N = 5$ quintic pencil. -/
def quinticSymplecticForm : LinearMap.BilinForm ℚ ((Fin 2 ⊕ Fin 2) → ℚ) :=
  Matrix.toBilin' (Matrix.J (Fin 2) ℚ)

/-- Alternating property of `quinticSymplecticForm`. -/
theorem isAlt_quinticSymplecticForm : quinticSymplecticForm.IsAlt :=
  isAlt_toBilin_J

/-- Standard vanishing cycle $e_0 = (\mathrm{inl}\,0)$ in $\mathbb{Q}^4$ for the $N = 5$ quintic
symplectic transvection realization. -/
def quinticVanishingCycle : (Fin 2 ⊕ Fin 2) → ℚ :=
  Pi.single (Sum.inl 0) 1

/-- Explicit $4 \times 4$ Picard--Lefschetz transvection matrix on $\mathbb{Q}^4$ for the $N = 5$
Calabi--Yau quintic vanishing cycle. -/
noncomputable def quinticPLMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  LinearMap.toMatrix' (symplecticPLTransvection quinticSymplecticForm quinticVanishingCycle 1)

/-- `quinticPLMatrix` belongs to `Matrix.symplecticGroup (Fin 2) ℚ`. -/
theorem quinticPLMatrix_mem_symplecticGroup :
    quinticPLMatrix ∈ Matrix.symplecticGroup (Fin 2) ℚ :=
  toMatrix_symplecticPLTransvection_mem_symplecticGroup quinticVanishingCycle 1

/-- `quinticPLMatrix` bundled as an element of $\mathrm{Sp}_4(\mathbb{Q})$. -/
noncomputable def quinticPLSymplecticElement : Matrix.symplecticGroup (Fin 2) ℚ :=
  ⟨quinticPLMatrix, quinticPLMatrix_mem_symplecticGroup⟩

/-- The $N = 5$ quintic Picard--Lefschetz matrix in $\mathrm{Sp}_4(\mathbb{Q})$ satisfies
$(M - I_4)^2 = 0$, $M \ne I_4$, $\det(M) = 1$, and `orderOf = 0` (infinite order). -/
theorem quinticPLMatrix_unipotent_and_det_one :
    (quinticPLMatrix - 1) ^ 2 = 0 ∧
      quinticPLMatrix ≠ 1 ∧
      quinticPLMatrix.det = 1 ∧
      orderOf quinticPLSymplecticElement = 0 := by
  have hpair : quinticSymplecticForm (Pi.single (Sum.inr 0) 1) quinticVanishingCycle = 1 := by
    rw [quinticSymplecticForm, quinticVanishingCycle, Matrix.toBilin'_single]
    simp [Matrix.J]
  refine ⟨?_, ?_, SymplecticGroup.det_eq_one quinticPLMatrix_mem_symplecticGroup, ?_⟩
  · rw [sq, quinticPLMatrix, ← LinearMap.toMatrix'_id, ← map_sub, ← LinearMap.toMatrix'_comp,
      ← Module.End.mul_eq_comp, ← sq,
      symplecticPLTransvection_sub_id_sq_eq_zero quinticSymplecticForm
        isAlt_quinticSymplecticForm quinticVanishingCycle 1,
      map_zero]
  · intro hM
    have hlin :
        symplecticPLTransvection quinticSymplecticForm quinticVanishingCycle 1 = LinearMap.id :=
      LinearMap.toMatrix'.injective (hM.trans LinearMap.toMatrix'_id.symm)
    have happ := LinearMap.congr_fun hlin (Pi.single (Sum.inr 0) 1)
    rw [symplecticPLTransvection_apply, hpair, one_smul, one_smul, LinearMap.id_apply,
      add_eq_left] at happ
    have h0 : quinticVanishingCycle (Sum.inl 0) = 0 := congrFun happ (Sum.inl 0)
    simp [quinticVanishingCycle] at h0
  · rw [orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn_pos, hn_eq⟩
    have hcoe : quinticPLMatrix ^ n = 1 := by
      simpa [quinticPLSymplecticElement] using
        congrArg (Subtype.val : Matrix.symplecticGroup (Fin 2) ℚ → _) hn_eq
    let e := symplecticPLLinearEquiv quinticSymplecticForm isAlt_quinticSymplecticForm
      quinticVanishingCycle 1
    have htoMat : ∀ k : ℕ,
        LinearMap.toMatrix' ((e ^ k : _ ≃ₗ[ℚ] _) : ((Fin 2 ⊕ Fin 2) → ℚ) →ₗ[ℚ] _) =
          quinticPLMatrix ^ k := by
      intro k
      induction k with
      | zero =>
        simp
      | succ m ih =>
        rw [pow_succ, LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp,
          LinearMap.toMatrix'_comp, ih, pow_succ]
        rfl
    have hlin_pow : ((e ^ n : _ ≃ₗ[ℚ] _) : ((Fin 2 ⊕ Fin 2) → ℚ) →ₗ[ℚ] _) = LinearMap.id := by
      apply LinearMap.toMatrix'.injective
      rw [htoMat n, hcoe, LinearMap.toMatrix'_id]
    have heq_one : e ^ n = 1 := LinearEquiv.toLinearMap_inj.mp hlin_pow
    have hord :=
      not_isOfFinOrder_symplecticPLLinearEquiv quinticSymplecticForm isAlt_quinticSymplecticForm
        (v₀ := Pi.single (Sum.inr 0) 1) (hpair.symm ▸ one_ne_zero) one_ne_zero
    exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, heq_one⟩)

/-- Standard symmetric bilinear pairing on $\mathbb{Q}^3 = (\mathrm{Fin}\,3 \to \mathbb{Q})$
modeling a rank-$3$ invariant slice of middle cohomology for the $N = 4$ K3 quartic pencil. -/
def quarticOrthogonalForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  Matrix.toBilin' (1 : Matrix (Fin 3) (Fin 3) ℚ)

/-- Root vanishing cycle $\delta = (1, 1, 0) \in \mathbb{Q}^3$ with normalized self-intersection
$B(\delta, \delta) = 2$. -/
def quarticVanishingCycle : Fin 3 → ℚ :=
  ![1, 1, 0]

/-- Symmetry of `quarticOrthogonalForm`. -/
theorem isSymm_quarticOrthogonalForm : quarticOrthogonalForm.IsSymm := by
  rw [quarticOrthogonalForm, Matrix.isSymm_toBilin'_iff_isSymm]
  exact Matrix.isSymm_one

/-- Normalized root norm $B(\delta, \delta) = 2$ for `quarticVanishingCycle` in $\mathbb{Q}^3$. -/
theorem quarticVanishingCycle_norm_eq_two :
    quarticOrthogonalForm quarticVanishingCycle quarticVanishingCycle = 2 := by
  rw [quarticOrthogonalForm, Matrix.toBilin'_apply']
  simp [quarticVanishingCycle, Fin.sum_univ_three, dotProduct]
  norm_num

/-- Anisotropy of `quarticVanishingCycle` under `quarticOrthogonalForm`. -/
theorem quarticVanishingCycle_anisotropic :
    quarticOrthogonalForm quarticVanishingCycle quarticVanishingCycle ≠ 0 := by
  rw [quarticVanishingCycle_norm_eq_two]
  norm_num

/-- Explicit $3 \times 3$ Picard--Lefschetz reflection matrix on $\mathbb{Q}^3$ for the $N = 4$
K3 quartic root vanishing cycle. -/
noncomputable def quarticPLMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  LinearMap.toMatrix'
    (orthogonalPLReflection quarticOrthogonalForm quarticVanishingCycle
      quarticVanishingCycle_anisotropic : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))

/-- The $N = 4$ K3 quartic reflection matrix on $\mathbb{Q}^3$ satisfies $M^{\mathsf{T}} M = I_3$,
$M^2 = I_3$, $M \ne I_3$, and $\det(M) = -1$. -/
theorem quarticPLMatrix_orthogonal_and_det_neg_one :
    quarticPLMatrix.transpose * quarticPLMatrix = 1 ∧
      quarticPLMatrix ^ 2 = 1 ∧
      quarticPLMatrix ≠ 1 ∧
      quarticPLMatrix.det = -1 := by
  set R := orthogonalPLReflection quarticOrthogonalForm quarticVanishingCycle
    quarticVanishingCycle_anisotropic
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcomp : quarticOrthogonalForm.comp (R : _ →ₗ[ℚ] _) (R : _ →ₗ[ℚ] _) =
        quarticOrthogonalForm :=
      LinearMap.BilinForm.ext fun u v ↦
        orthogonalPLReflection_preserves_form quarticOrthogonalForm
          isSymm_quarticOrthogonalForm quarticVanishingCycle quarticVanishingCycle_anisotropic u v
    have hmat := congrArg LinearMap.BilinForm.toMatrix' hcomp
    have hform : quarticOrthogonalForm.toMatrix' = 1 :=
      LinearMap.BilinForm.toMatrix'_toBilin' (1 : Matrix (Fin 3) (Fin 3) ℚ)
    rw [LinearMap.BilinForm.toMatrix'_comp, hform, Matrix.mul_one] at hmat
    exact hmat
  · rw [sq, quarticPLMatrix, ← LinearMap.toMatrix'_comp, orthogonalPLReflection_comp_self,
      LinearMap.toMatrix'_id]
  · intro hM
    have hlin : (R : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) = LinearMap.id :=
      LinearMap.toMatrix'.injective (hM.trans LinearMap.toMatrix'_id.symm)
    exact orthogonalPLReflection_ne_one quarticOrthogonalForm two_ne_zero
      quarticVanishingCycle quarticVanishingCycle_anisotropic (LinearEquiv.toLinearMap_inj.mp hlin)
  · rw [quarticPLMatrix, LinearMap.det_toMatrix']
    exact det_orthogonalPLReflection quarticOrthogonalForm isSymm_quarticOrthogonalForm
      quarticVanishingCycle quarticVanishingCycle_anisotropic

end ConcreteDworkRealizations

section SharpnessCounterexamples

/-- Standard nondegenerate symmetric bilinear pairing on $\mathbb{F}_2^2 = (\mathrm{Fin}\,2 \to
\mathrm{ZMod}\,2)$. -/
def charTwoSymmForm : LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2) :=
  Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))

/-- Nonzero self-orthogonal (isotropic) vector $\delta = (1, 1) \in \mathbb{F}_2^2$ satisfying
$B(\delta, \delta) = 1 + 1 = 0$. -/
def charTwoIsotropicCycle : Fin 2 → ZMod 2 :=
  ![1, 1]

/-- Reflection-shaped operator $v \mapsto v - B(v, \delta) \cdot \delta$ along the isotropic vector
$\delta = (1, 1)$ in characteristic $2$. -/
def charTwoIsotropicReflection : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v := v - charTwoSymmForm v charTwoIsotropicCycle • charTwoIsotropicCycle
  map_add' u v := by
    simp only [LinearMap.BilinForm.add_left, add_smul]
    abel
  map_smul' r v := by
    simp only [LinearMap.BilinForm.smul_left, RingHom.id_apply, smul_sub, mul_smul]

@[scoped simp]
theorem charTwoIsotropicReflection_apply (v : Fin 2 → ZMod 2) :
    charTwoIsotropicReflection v =
      v - charTwoSymmForm v charTwoIsotropicCycle • charTwoIsotropicCycle :=
  rfl

/-- **Sharpness Counterexample (i) (Characteristic-$2$ Isotropic Degeneration)**: over
$K = \mathrm{ZMod}\,2$, `charTwoSymmForm` is symmetric and $\delta = (1, 1) \ne 0$, yet
$B(\delta, \delta) = 0$, the map $v \mapsto v - B(v, \delta)\delta$ preserves $B$ while satisfying
$R \ne I$, $(R - I)^2 = 0$, $\det(R) = 1$, and $\mathbb{F}_2^2$ fails to decompose as
$\mathbb{F}_2 \delta \oplus (\mathbb{F}_2 \delta)^\perp_B$. -/
theorem charTwoIsotropicReflection_sharpness :
    charTwoIsotropicCycle ≠ 0 ∧
      charTwoSymmForm charTwoIsotropicCycle charTwoIsotropicCycle = 0 ∧
      (∀ u v,
        charTwoSymmForm (charTwoIsotropicReflection u) (charTwoIsotropicReflection v) =
          charTwoSymmForm u v) ∧
      charTwoIsotropicReflection ≠ LinearMap.id ∧
      (charTwoIsotropicReflection - LinearMap.id) ^ 2 = 0 ∧
      LinearMap.det charTwoIsotropicReflection = 1 ∧
      ¬IsCompl (ZMod 2 ∙ charTwoIsotropicCycle)
        (charTwoSymmForm.orthogonal (ZMod 2 ∙ charTwoIsotropicCycle)) := by
  have hsymm : charTwoSymmForm.IsSymm := by
    rw [charTwoSymmForm, Matrix.isSymm_toBilin'_iff_isSymm]
    exact Matrix.isSymm_one
  have hne : charTwoIsotropicCycle ≠ 0 := by
    intro h
    have h0 : charTwoIsotropicCycle 0 = 0 := congrFun h 0
    simp [charTwoIsotropicCycle] at h0
  have hiso : charTwoSymmForm charTwoIsotropicCycle charTwoIsotropicCycle = 0 := by
    rw [charTwoSymmForm, Matrix.toBilin'_apply']
    decide
  have htrans :
      charTwoIsotropicReflection =
        LinearMap.transvection (-charTwoSymmForm.flip charTwoIsotropicCycle)
          charTwoIsotropicCycle := by
    refine LinearMap.ext fun v ↦ ?_
    simp [LinearMap.transvection.apply, sub_eq_add_neg, ← neg_smul]
  refine ⟨hne, hiso, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    have hsymm_δ : charTwoSymmForm charTwoIsotropicCycle v =
        charTwoSymmForm v charTwoIsotropicCycle :=
      hsymm.eq charTwoIsotropicCycle v
    simp only [charTwoIsotropicReflection_apply, LinearMap.BilinForm.sub_left,
      LinearMap.BilinForm.sub_right, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hiso, mul_zero, sub_zero, hsymm_δ]
    have htwo : (2 : ZMod 2) = 0 := rfl
    linear_combination -charTwoSymmForm u charTwoIsotropicCycle *
      charTwoSymmForm v charTwoIsotropicCycle * htwo
  · intro hid
    have happ := LinearMap.congr_fun hid ![1, 0]
    have h0 : charTwoIsotropicReflection ![1, 0] 0 = (![1, 0] : Fin 2 → ZMod 2) 0 :=
      congrFun happ 0
    revert h0
    rw [charTwoIsotropicReflection_apply, charTwoSymmForm, Matrix.toBilin'_apply']
    decide
  · refine LinearMap.ext fun v ↦ ?_
    simp only [sq, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      charTwoIsotropicReflection_apply, LinearMap.id_apply, sub_sub_cancel_left, map_neg,
      map_smul, hiso, zero_smul, smul_zero, neg_zero, LinearMap.zero_apply]
  · rw [htrans, LinearMap.transvection.det]
    simp [hiso]
  · intro hcompl
    have hmem_left : charTwoIsotropicCycle ∈ ZMod 2 ∙ charTwoIsotropicCycle :=
      Submodule.mem_span_singleton_self charTwoIsotropicCycle
    have hmem_right :
        charTwoIsotropicCycle ∈ charTwoSymmForm.orthogonal (ZMod 2 ∙ charTwoIsotropicCycle) := by
      rw [mem_orthogonal_span_singleton_iff charTwoSymmForm hsymm]
      exact hiso
    have hbot : charTwoIsotropicCycle ∈ (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) := by
      rw [← hcompl.inf_eq_bot]
      exact ⟨hmem_left, hmem_right⟩
    exact hne ((Submodule.mem_bot (R := ZMod 2)).mp hbot)

/-- The positive-sign Picard--Lefschetz-shaped linear map $v \mapsto v + B(v, \delta) \cdot \delta$
associated with a bilinear form $B$ and vector $\delta$. -/
def unnormalizedPLPlusMap {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : LinearMap.BilinForm R V) (δ : V) : V →ₗ[R] V where
  toFun v := v + B v δ • δ
  map_add' u v := by
    simp only [LinearMap.BilinForm.add_left, add_smul]
    abel
  map_smul' r v := by
    simp only [LinearMap.BilinForm.smul_left, RingHom.id_apply, smul_add, mul_smul]

@[scoped simp] theorem unnormalizedPLPlusMap_apply {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (B : LinearMap.BilinForm R V) (δ v : V) :
    unnormalizedPLPlusMap B δ v = v + B v δ • δ := rfl

/-- At $\delta = 0$, `unnormalizedPLPlusMap` reduces to `LinearMap.id`. -/
@[simp] theorem unnormalizedPLPlusMap_zero {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (B : LinearMap.BilinForm R V) : unnormalizedPLPlusMap B 0 = LinearMap.id := by
  ext v
  simp

/-- **Sharpness Counterexample (ii) (Sign-Sensitivity Characterization on Symmetric Forms)**:
over any field $K$, for a symmetric bilinear form $B$ and an anisotropic cycle $\delta$
($B(\delta, \delta) \ne 0$), the positive-sign map $v \mapsto v + B(v, \delta)\delta$ preserves
$B$ if and only if $B(\delta, \delta) = -2$. -/
theorem unnormalizedPLPlusMap_preserves_iff_eq_neg_two {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (δ : V) (hδ : B δ δ ≠ 0) :
    (∀ u v, B (unnormalizedPLPlusMap B δ u) (unnormalizedPLPlusMap B δ v) = B u v) ↔
      B δ δ = -2 := by
  refine ⟨fun hpres ↦ ?_, fun hneg2 u v ↦ ?_⟩
  · have hself := hpres δ δ
    simp only [unnormalizedPLPlusMap_apply, LinearMap.BilinForm.add_left,
      LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right] at hself
    have hfactor : B δ δ * (B δ δ * (B δ δ + 2)) = 0 := by linear_combination hself
    have hadd : B δ δ + 2 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hδ)).resolve_left hδ
    linear_combination hadd
  · simp only [unnormalizedPLPlusMap_apply, LinearMap.BilinForm.add_left,
      LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hB.eq δ v, hneg2]
    ring

/-- Whenever $B(\delta, \delta) \ne 0$ and $B(\delta, \delta) \ne -2$, the positive-sign map
$v \mapsto v + B(v, \delta)\delta$ fails to preserve the symmetric bilinear form $B$. -/
theorem unnormalizedPLPlusMap_not_preserves_of_ne_neg_two {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (δ : V) (hδ : B δ δ ≠ 0)
    (hne : B δ δ ≠ -2) :
    ¬∀ u v, B (unnormalizedPLPlusMap B δ u) (unnormalizedPLPlusMap B δ v) = B u v :=
  mt (unnormalizedPLPlusMap_preserves_iff_eq_neg_two B hB δ hδ).mp hne

/-- In particular, over any field $K$ with $\mathrm{char}(K) \ne 2$, if $B(\delta, \delta) = +2$
(as for `quarticVanishingCycle` on $\mathbb{Q}^3$), then $v \mapsto v + B(v, \delta)\delta$ does
not preserve $B$, demonstrating that the minus sign in $R_\delta(v) = v - B(v, \delta)\delta$ is
indispensable. -/
theorem unnormalizedPLPlusMap_not_preserves_of_norm_two {K V : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (δ : V)
    (hδ2 : B δ δ = 2) :
    ¬∀ u v, B (unnormalizedPLPlusMap B δ u) (unnormalizedPLPlusMap B δ v) = B u v := by
  refine unnormalizedPLPlusMap_not_preserves_of_ne_neg_two B hB δ (hδ2.symm ▸ h2) ?_
  rw [hδ2]
  intro heq
  exact mul_ne_zero h2 h2 (by linear_combination heq)

end SharpnessCounterexamples

end NumberTheory.GaloisRepresentations.PicardLefschetz

end
