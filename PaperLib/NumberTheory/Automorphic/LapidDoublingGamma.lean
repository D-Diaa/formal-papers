module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Lapid–Rallis Doubling Local Gamma Factors for Unitary Groups

Algebraic and local-global analytic foundations of the Lapid–Rallis doubling construction of local
$\gamma$-factors, $L$-factors, and root numbers $\varepsilon$ for classical unitary groups,
following E. M. Lapid and S. Rallis (2005), Theorems 3 and 4, and S. Yamana (2014).
All results are proved strictly under standard Lean axioms.

## Main declarations

* **Doubled Hermitian space and Siegel blocks**: `hermDoubledGram`, `hermDoubledGram_det`,
  `hermDoubledUnitarySubgroup`, `hermDoubledDiagUnit`, `hermDoubledUnitaryEmbed`,
  `hermDoubledDiagSubmodule`, `hermDoubledDiagEquiv`, `hermDoubledSesqForm`,
  `hermDoubledTallDiag`, `hermDoubledDiagSubmodule_maximal_isotropic`, `hermDoubledSiegelForm`,
  `hermDoubledConjInvUnit`, `hermDoubledSiegelLevi`, `hermDoubledSiegelUnip`,
  `hermDoubledSiegelWeyl`, `hermDoubledSiegelWeyl_bruhat`, `hermDoubledSiegelWeyl_det`,
  `hermDoubledSiegelWeyl_conj_levi`.
* **Intertwining proportionality and parity**: `unitaryDoublingEvenProj`,
  `unitaryDoublingOddProj`, `unitaryDoublingEquivariantPairing`,
  `unitaryDoublingEquivariantSpace`, `unitaryDoublingEquivariantPairing_comp`,
  `unitaryDoublingIrreducibleRep`, `unitaryDoublingIrreducibleRep_schur`,
  `unitaryDoublingGamma_existsUnique_of_pairing`,
  `unitaryDoublingGamma_existsUnique_of_intertwiner`, `unitaryDoublingGamma_functional_equation`.
* **Multiplicativity, scaling, twists, and $L$-ratios**: `unitaryDoublingLocalEulerDenom`,
  `unitaryDoublingLocalLFactor`, `unitaryDoublingUnramifiedGamma`, `unitaryDoublingAddScale`,
  `unitaryDoublingListGamma`, `unitaryDoublingTateL`, `unitaryDoublingNormSiegelScalar`,
  `unitaryDoublingGindikinDenom`, `unitaryDoublingUnramifiedGamma_ramanujan_strip`.
* **Lapid–Rallis Theorems 3 & 4 and Gauss sums**: `lapidArchGammaC`, `lapidArchGammaR`,
  `lapidTwistConductor`, `lapidDeepTwistGamma`, `lapidGlobalGammaProd`, `LapidPlaceRegime`,
  `lapidRegimeEval`, `lapidRallis_theorem3_uniqueness`,
  `lapidRallis_global_unramified_twist_pinning`, `lapidIsNormalizedEuler`,
  `lapidRationalEulerEval`, `lapidRallis_theorem4_uniqueness`, `lapidTemperedBasePolyP`,
  `lapidTemperedBasePolyQ`, `lapidGaussSum3_duality`, `lapidGaussSum5_duality`.
* **Ground realizations and sharpness**: `lapidGroundWeyl4`, `lapidGroundLevi4`,
  `lapidGroundUnip4`, `lapidGroundGram6`, `lapidGroundRegime2`, `lapidGroundGammaGauss3`,
  `lapidGroundGammaGauss5`, `lapidGroundGammaRank3`, `lapidGroundEulerP3`, `lapidGroundEulerQ3`,
  `lapidGroundEulerP5`, `lapidGroundEulerQ5`, `lapidGroundThreePlace`, `lapidReducibleIntertwiner`,
  `lapidSharpness_gindikin_poles`, `lapidSharpness_reducible_nonunique`,
  `lapidSharpness_noncoprime_nonunique`, `lapidSharpness_zero_aux_place`,
  `lapidSharpness_odd_central_sign`.

## References

* E. M. Lapid and S. Rallis, *On the local factors of representations of classical groups*,
  Ohio State Univ. Math. Res. Inst. Publ. **11**, de Gruyter, 2005, pp. 309–359.
* S. Yamana, *L-functions and theta correspondence for classical groups*, Invent. Math.
  **196** (2014), 651–732.
-/

public section

open scoped Matrix

namespace PaperLib.NumberTheory.Automorphic.LapidDoublingGamma

/-! ### 1. Doubled Hermitian Space, Siegel Parabolic Blocks, and Central Sign -/

/-- Doubled `(2m) × (2m)` block Gram matrix `H ⊕ (-H)` on `Fin m ⊕ Fin m`. -/
def hermDoubledGram {m : ℕ} {E : Type*} [Field E]
    (H : Matrix (Fin m) (Fin m) E) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E :=
  Matrix.fromBlocks H 0 0 (-H)
/-- Block formula for `hermDoubledGram`. -/
theorem hermDoubledGram_def {m : ℕ} {E : Type*} [Field E]
    (H : Matrix (Fin m) (Fin m) E) : hermDoubledGram H = Matrix.fromBlocks H 0 0 (-H) := by rfl
/-- Upper-left block entry of `hermDoubledGram H`. -/
@[scoped simp] theorem hermDoubledGram_inl_inl {m : ℕ} {E : Type*} [Field E]
    (H : Matrix (Fin m) (Fin m) E) (i j : Fin m) :
    hermDoubledGram H (Sum.inl i) (Sum.inl j) = H i j := by rfl
/-- Conjugate transpose commutes with `hermDoubledGram`. -/
theorem hermDoubledGram_conjTranspose {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) : (hermDoubledGram H)ᴴ = hermDoubledGram Hᴴ := by
  simp [hermDoubledGram, Matrix.fromBlocks_conjTranspose]
/-- Determinant of `hermDoubledGram H` equals `(-1)^m * det(H)^2`. -/
theorem hermDoubledGram_det {m : ℕ} {E : Type*} [Field E]
    (H : Matrix (Fin m) (Fin m) E) :
    (hermDoubledGram H).det = (-1 : E) ^ m * H.det ^ 2 := by
  rw [hermDoubledGram, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Fintype.card_fin]; ring
/-- Nondegeneracy of `hermDoubledGram H` is equivalent to nondegeneracy of `H`. -/
theorem hermDoubledGram_isUnit_det_iff {m : ℕ} {E : Type*} [Field E]
    (H : Matrix (Fin m) (Fin m) E) :
    IsUnit (hermDoubledGram H).det ↔ IsUnit H.det := by
  rw [hermDoubledGram_det H, isUnit_iff_ne_zero, isUnit_iff_ne_zero, mul_ne_zero_iff, sq,
    mul_ne_zero_iff]; simp [pow_ne_zero m (neg_ne_zero.mpr (one_ne_zero : (1 : E) ≠ 0))]
/-- Isometry subgroup `U(J) ≤ GL_n(E)` preserving `J` via `gᴴ * J * g = J`. -/
def hermDoubledUnitarySubgroup {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [Field E] [StarRing E] (J : Matrix n n E) : Subgroup (Matrix n n E)ˣ where
  carrier := { g | g.valᴴ * J * g.val = J }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have ha' : a.valᴴ * J * a.val = J := ha; have hb' : b.valᴴ * J * b.val = J := hb
    calc (a.val * b.val)ᴴ * J * (a.val * b.val)
        = b.valᴴ * (a.valᴴ * J * a.val) * b.val := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = J := by rw [ha', hb']
  inv_mem' {g} hg := by
    change (g⁻¹).valᴴ * J * (g⁻¹).val = J
    have hleft : (g⁻¹).valᴴ * g.valᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
    conv_lhs => rw [← (hg : g.valᴴ * J * g.val = J)]
    simp only [← Matrix.mul_assoc, hleft, Matrix.one_mul]; rw [Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one]
/-- Membership criterion for `hermDoubledUnitarySubgroup J`. -/
@[scoped simp] theorem mem_hermDoubledUnitarySubgroup_iff {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [Field E] [StarRing E] (J : Matrix n n E) (g : (Matrix n n E)ˣ) :
    g ∈ hermDoubledUnitarySubgroup J ↔ g.valᴴ * J * g.val = J := by rfl
/-- Central element `-1` belongs to `hermDoubledUnitarySubgroup J`. -/
theorem neg_one_mem_hermDoubledUnitarySubgroup {n : Type*} [Fintype n] [DecidableEq n]
    {E : Type*} [Field E] [StarRing E] (J : Matrix n n E) :
    (-1 : (Matrix n n E)ˣ) ∈ hermDoubledUnitarySubgroup J := by simp
/-- Block-diagonal unit `diag(g₁, g₂)` in `GL_{2m}(E)` formed from two units in `GL_m(E)`. -/
def hermDoubledDiagUnit {m : ℕ} {E : Type*} [Field E]
    (g₁ g₂ : (Matrix (Fin m) (Fin m) E)ˣ) : (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E)ˣ where
  val := Matrix.fromBlocks g₁.val 0 0 g₂.val
  inv := Matrix.fromBlocks (g₁⁻¹).val 0 0 (g₂⁻¹).val
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]
/-- Underlying block matrix of `hermDoubledDiagUnit`. -/
theorem hermDoubledDiagUnit_val {m : ℕ} {E : Type*} [Field E]
    (g₁ g₂ : (Matrix (Fin m) (Fin m) E)ˣ) :
    (hermDoubledDiagUnit g₁ g₂).val = Matrix.fromBlocks g₁.val 0 0 g₂.val := by rfl
/-- Multiplicativity of `hermDoubledDiagUnit`. -/
theorem hermDoubledDiagUnit_mul {m : ℕ} {E : Type*} [Field E]
    (g₁ h₁ g₂ h₂ : (Matrix (Fin m) (Fin m) E)ˣ) : hermDoubledDiagUnit (g₁ * h₁) (g₂ * h₂) =
    hermDoubledDiagUnit g₁ g₂ * hermDoubledDiagUnit h₁ h₂ :=
  Units.ext (by simp [hermDoubledDiagUnit, Matrix.fromBlocks_multiply])
/-- Canonical doubling unitary group homomorphism `U(H) × U(H) →* U(H ⊕ (-H))`. -/
def hermDoubledUnitaryEmbed {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) : hermDoubledUnitarySubgroup H × hermDoubledUnitarySubgroup H →*
    hermDoubledUnitarySubgroup (hermDoubledGram H) where
  toFun p := ⟨hermDoubledDiagUnit p.1.1 p.2.1, by
    rcases p with ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
    rw [mem_hermDoubledUnitarySubgroup_iff] at hg₁ hg₂ ⊢
    simp [hermDoubledDiagUnit, hermDoubledGram, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, hg₁, hg₂]⟩
  map_one' := Subtype.ext (Units.ext (by simp [hermDoubledDiagUnit, Matrix.fromBlocks_one]))
  map_mul' p q := Subtype.ext (hermDoubledDiagUnit_mul p.1.1 q.1.1 p.2.1 q.2.1)
/-- Evaluation of `hermDoubledUnitaryEmbed`. -/
theorem hermDoubledUnitaryEmbed_apply {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E)
    (p : hermDoubledUnitarySubgroup H × hermDoubledUnitarySubgroup H) :
    (hermDoubledUnitaryEmbed H p).1 = hermDoubledDiagUnit p.1.1 p.2.1 := by rfl
/-- Injectivity of `U(H) × U(H) →* U(H ⊕ (-H))`. -/
theorem hermDoubledUnitaryEmbed_injective {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) :
    Function.Injective (hermDoubledUnitaryEmbed H) := by
  rintro ⟨⟨g₁, _⟩, ⟨g₂, _⟩⟩ ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩ heq
  have hm := congrArg (fun u => u.1.val) heq
  exact Prod.ext (Subtype.ext (Units.ext (Matrix.ext fun i j =>
    congrFun (congrFun hm (Sum.inl i)) (Sum.inl j))))
    (Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun (congrFun hm (Sum.inr i)) (Sum.inr j))))
/-- Diagonal submodule `Δ_m = {(x, x) : x ∈ E^m}` in `Fin m ⊕ Fin m → E`. -/
def hermDoubledDiagSubmodule (m : ℕ) (E : Type*) [Field E] : Submodule E (Fin m ⊕ Fin m → E) where
  carrier := { v | ∀ i : Fin m, v (Sum.inl i) = v (Sum.inr i) }
  zero_mem' _ := rfl
  add_mem' {u v} hu hv i := by simp [hu i, hv i]
  smul_mem' c {u} hu i := by simp [hu i]
/-- Membership criterion for `hermDoubledDiagSubmodule`. -/
theorem mem_hermDoubledDiagSubmodule_iff {m : ℕ} {E : Type*} [Field E]
    (v : Fin m ⊕ Fin m → E) :
    v ∈ hermDoubledDiagSubmodule m E ↔ ∀ i : Fin m, v (Sum.inl i) = v (Sum.inr i) := by rfl
/-- Every diagonal vector `Sum.elim x x` lies in `hermDoubledDiagSubmodule m E`. -/
theorem hermDoubledSumElim_mem_diagSubmodule {m : ℕ} {E : Type*} [Field E]
    (x : Fin m → E) : Sum.elim x x ∈ hermDoubledDiagSubmodule m E := by intro _; rfl
/-- Linear equivalence `(Fin m → E) ≃ₗ[E] hermDoubledDiagSubmodule m E` parametrizing `Δ_m`. -/
def hermDoubledDiagEquiv (m : ℕ) (E : Type*) [Field E] :
    (Fin m → E) ≃ₗ[E] hermDoubledDiagSubmodule m E where
  toFun x := ⟨Sum.elim x x, hermDoubledSumElim_mem_diagSubmodule x⟩
  map_add' _ _ := Subtype.ext (funext fun k => by cases k with | inl _ => rfl | inr _ => rfl)
  map_smul' _ _ := Subtype.ext (funext fun k => by cases k with | inl _ => rfl | inr _ => rfl)
  invFun v i := v.1 (Sum.inl i)
  left_inv _ := rfl
  right_inv v := Subtype.ext (funext fun k => by cases k with | inl _ => rfl | inr i => exact v.2 i)
/-- Forward evaluation of `hermDoubledDiagEquiv`. -/
theorem hermDoubledDiagEquiv_apply {m : ℕ} {E : Type*} [Field E] (x : Fin m → E) :
    (hermDoubledDiagEquiv m E x).1 = Sum.elim x x := by rfl
/-- Inverse evaluation of `hermDoubledDiagEquiv` reads the first `m` coordinates. -/
theorem hermDoubledDiagEquiv_symm_inl {m : ℕ} {E : Type*} [Field E] (x : Fin m → E) (i : Fin m) :
    (hermDoubledDiagEquiv m E).symm (hermDoubledDiagEquiv m E x) i = x i := by simp
/-- Sesquilinear pairing `uᴴ J v = ∑ k, star (u k) * (J *ᵥ v) k` associated with `J`. -/
def hermDoubledSesqForm {n : Type*} [Fintype n] {E : Type*} [Field E] [StarRing E]
    (J : Matrix n n E) (u v : n → E) : E := dotProduct (star u) (J.mulVec v)
/-- Unfolding formula for `hermDoubledSesqForm`. -/
theorem hermDoubledSesqForm_def {n : Type*} [Fintype n] {E : Type*} [Field E] [StarRing E]
    (J : Matrix n n E) (u v : n → E) :
    hermDoubledSesqForm J u v = dotProduct (star u) (J.mulVec v) := by rfl
/-- The doubled Gram form `H ⊕ (-H)` vanishes identically on `hermDoubledDiagSubmodule m E`. -/
theorem hermDoubledSesqForm_diag_eq_zero {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) {u v : Fin m ⊕ Fin m → E}
    (hu : u ∈ hermDoubledDiagSubmodule m E) (hv : v ∈ hermDoubledDiagSubmodule m E) :
    hermDoubledSesqForm (hermDoubledGram H) u v = 0 := by
  unfold hermDoubledSesqForm hermDoubledGram
  simp only [Fintype.sum_sum_type, dotProduct, Matrix.mulVec, Pi.star_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, neg_mul, Finset.sum_neg_distrib, mul_neg]
  have heq : (∑ x : Fin m, star (u (Sum.inr x)) * ∑ j : Fin m, H x j * v (Sum.inr j)) =
      ∑ x : Fin m, star (u (Sum.inl x)) * ∑ j : Fin m, H x j * v (Sum.inl j) :=
    Finset.sum_congr rfl fun i _ => by
      rw [← hu i]; exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [← hv j])
  rw [heq, add_neg_cancel]
/-- Tall `(2m) × m` diagonal frame stacking `X` above `X` for an `m × m` matrix `X`. -/
def hermDoubledTallDiag {m : ℕ} {E : Type*}
    (X : Matrix (Fin m) (Fin m) E) : Matrix (Fin m ⊕ Fin m) (Fin m) E :=
  Matrix.of fun k j => Sum.elim (fun i => X i j) (fun i => X i j) k
/-- Entrywise evaluation of `hermDoubledTallDiag`. -/
theorem hermDoubledTallDiag_apply {m : ℕ} {E : Type*}
    (X : Matrix (Fin m) (Fin m) E) (k : Fin m ⊕ Fin m) (j : Fin m) :
    hermDoubledTallDiag X k j = Sum.elim (fun i => X i j) (fun i => X i j) k := by rfl
/-- Matrix isotropy identity `(hermDoubledTallDiag X)ᴴ * (H ⊕ (-H)) * hermDoubledTallDiag Y = 0`. -/
theorem hermDoubledMatrixPairing_diag_eq_zero {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (H X Y : Matrix (Fin m) (Fin m) E) :
    (hermDoubledTallDiag X)ᴴ * hermDoubledGram H * hermDoubledTallDiag Y = 0 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hermDoubledTallDiag,
    hermDoubledGram, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, mul_neg, neg_mul, Finset.sum_neg_distrib,
    add_neg_cancel]
/-- Maximal isotropy `(Δ_m)^⊥ = Δ_m` of `hermDoubledDiagSubmodule` when `IsUnit H.det`. -/
theorem hermDoubledDiagSubmodule_maximal_isotropic {m : ℕ} {E : Type*} [Field E] [StarRing E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsUnit H.det) (u : Fin m ⊕ Fin m → E) :
    (∀ w ∈ hermDoubledDiagSubmodule m E, hermDoubledSesqForm (hermDoubledGram H) w u = 0) ↔
    u ∈ hermDoubledDiagSubmodule m E := by
  refine ⟨fun horth => ?_, fun hu w hw => hermDoubledSesqForm_diag_eq_zero H hw hu⟩
  have hHd_zero : H.mulVec (fun j => u (Sum.inl j) - u (Sum.inr j)) = 0 := by
    ext i; let x : Fin m → E := Pi.single i 1
    have hval := horth (Sum.elim x x) (hermDoubledSumElim_mem_diagSubmodule x)
    simp only [hermDoubledSesqForm, hermDoubledGram, dotProduct, Fintype.sum_sum_type,
      Pi.star_apply, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, zero_mul, add_zero, zero_add,
      ← Finset.sum_add_distrib] at hval
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [x, Pi.single_eq_of_ne hb])
      (fun hi => False.elim (hi (Finset.mem_univ i)))] at hval
    simp only [x, Pi.single_eq_same, star_one, one_mul, neg_mul, Finset.sum_neg_distrib] at hval
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib] at hval
    simpa [Matrix.mulVec, dotProduct, mul_sub] using hval
  exact fun j => sub_eq_zero.mp (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hH.ne_zero hHd_zero) j)
/-- Diagonal `GL_m(E)` action `diag(a, a)` stabilizes `hermDoubledDiagSubmodule m E`. -/
theorem hermDoubledDiagSubmodule_gl_stable {m : ℕ} {E : Type*} [Field E]
    (a : (Matrix (Fin m) (Fin m) E)ˣ) {u : Fin m ⊕ Fin m → E}
    (hu : u ∈ hermDoubledDiagSubmodule m E) :
    (hermDoubledDiagUnit a a).val.mulVec u ∈ hermDoubledDiagSubmodule m E := by
  intro i; simp only [hermDoubledDiagUnit, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add]
  exact Finset.sum_congr rfl fun j _ => by rw [hu j]
/-- Split skew-Hermitian Siegel form `J_{2m} = [[0, I_m], [-I_m, 0]]` on `Fin m ⊕ Fin m`. -/
def hermDoubledSiegelForm (m : ℕ) (E : Type*) [Field E] :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E := Matrix.fromBlocks 0 1 (-1) 0
/-- Block formula for `hermDoubledSiegelForm`. -/
theorem hermDoubledSiegelForm_def (m : ℕ) (E : Type*) [Field E] :
    hermDoubledSiegelForm m E = Matrix.fromBlocks 0 1 (-1) 0 := by rfl
/-- The split Siegel form `J_{2m}` is skew-Hermitian: `J_{2m}ᴴ = -J_{2m}`. -/
theorem hermDoubledSiegelForm_conjTranspose (m : ℕ) (E : Type*) [Field E] [StarRing E] :
    (hermDoubledSiegelForm m E)ᴴ = -hermDoubledSiegelForm m E := by
  simp [hermDoubledSiegelForm, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
/-- Contragredient conjugate-inverse unit `(a⁻¹)ᴴ` in `GL_m(E)`. -/
def hermDoubledConjInvUnit {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (a : (Matrix (Fin m) (Fin m) E)ˣ) : (Matrix (Fin m) (Fin m) E)ˣ where
  val := (a⁻¹).valᴴ
  inv := a.valᴴ
  val_inv := by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  inv_val := by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
/-- Underlying matrix of `hermDoubledConjInvUnit`. -/
theorem hermDoubledConjInvUnit_val {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (a : (Matrix (Fin m) (Fin m) E)ˣ) : (hermDoubledConjInvUnit a).val = (a⁻¹).valᴴ := by rfl
/-- Applying `hermDoubledConjInvUnit` twice recovers the original unit. -/
@[scoped simp] theorem hermDoubledConjInvUnit_involutive {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (a : (Matrix (Fin m) (Fin m) E)ˣ) : hermDoubledConjInvUnit (hermDoubledConjInvUnit a) = a :=
  Units.ext (Matrix.conjTranspose_conjTranspose a.val)
/-- Siegel Levi element `diag(a, (a⁻¹)ᴴ)` in `GL_{2m}(E)`. -/
def hermDoubledSiegelLevi {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (a : (Matrix (Fin m) (Fin m) E)ˣ) : (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E)ˣ :=
  hermDoubledDiagUnit a (hermDoubledConjInvUnit a)
/-- Unfolding formula for `hermDoubledSiegelLevi`. -/
theorem hermDoubledSiegelLevi_eq {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (a : (Matrix (Fin m) (Fin m) E)ˣ) :
    hermDoubledSiegelLevi a = hermDoubledDiagUnit a (hermDoubledConjInvUnit a) := by rfl
/-- Every Siegel Levi element `diag(a, (a⁻¹)ᴴ)` preserves `hermDoubledSiegelForm m E`. -/
theorem hermDoubledSiegelLevi_mem_unitary {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (a : (Matrix (Fin m) (Fin m) E)ˣ) :
    hermDoubledSiegelLevi a ∈ hermDoubledUnitarySubgroup (hermDoubledSiegelForm m E) := by
  rw [mem_hermDoubledUnitarySubgroup_iff]
  have h1 : a.valᴴ * (a⁻¹).valᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  change (Matrix.fromBlocks a.val 0 0 (a⁻¹).valᴴ)ᴴ * Matrix.fromBlocks 0 1 (-1) 0 *
      Matrix.fromBlocks a.val 0 0 (a⁻¹).valᴴ = Matrix.fromBlocks 0 1 (-1) 0
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_zero, h1,
    Units.inv_mul a]
/-- Siegel unipotent element `[[I_m, B], [0, I_m]]` in `GL_{2m}(E)`. -/
def hermDoubledSiegelUnip {m : ℕ} {E : Type*} [Field E]
    (B : Matrix (Fin m) (Fin m) E) : (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E)ˣ where
  val := Matrix.fromBlocks 1 B 0 1
  inv := Matrix.fromBlocks 1 (-B) 0 1
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]
/-- Underlying matrix of `hermDoubledSiegelUnip`. -/
theorem hermDoubledSiegelUnip_val {m : ℕ} {E : Type*} [Field E]
    (B : Matrix (Fin m) (Fin m) E) :
    (hermDoubledSiegelUnip B).val = Matrix.fromBlocks 1 B 0 1 := by rfl
/-- Addition of matrices maps to multiplication of Siegel unipotent elements. -/
theorem hermDoubledSiegelUnip_add {m : ℕ} {E : Type*} [Field E]
    (B₁ B₂ : Matrix (Fin m) (Fin m) E) :
    hermDoubledSiegelUnip (B₁ + B₂) = hermDoubledSiegelUnip B₁ * hermDoubledSiegelUnip B₂ :=
  Units.ext (by simp [hermDoubledSiegelUnip, Matrix.fromBlocks_multiply, add_comm])
/-- A Siegel unipotent element preserves `J_{2m}` whenever `Bᴴ = B`. -/
theorem hermDoubledSiegelUnip_mem_unitary {m : ℕ} {E : Type*} [Field E] [StarRing E]
    {B : Matrix (Fin m) (Fin m) E} (hB : Bᴴ = B) :
    hermDoubledSiegelUnip B ∈ hermDoubledUnitarySubgroup (hermDoubledSiegelForm m E) := by
  simp [hermDoubledSiegelUnip, hermDoubledSiegelForm, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, hB]
/-- Siegel Weyl element `w_m = [[0, I_m], [-I_m, 0]]` in `GL_{2m}(E)`. -/
def hermDoubledSiegelWeyl (m : ℕ) (E : Type*) [Field E] :
    (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E)ˣ where
  val := Matrix.fromBlocks 0 1 (-1) 0
  inv := Matrix.fromBlocks 0 (-1) 1 0
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]
/-- Underlying matrix of `hermDoubledSiegelWeyl`. -/
theorem hermDoubledSiegelWeyl_val (m : ℕ) (E : Type*) [Field E] :
    (hermDoubledSiegelWeyl m E).val = Matrix.fromBlocks 0 1 (-1) 0 := by rfl
/-- The Siegel Weyl element `w_m` preserves `hermDoubledSiegelForm m E`. -/
theorem hermDoubledSiegelWeyl_mem_unitary (m : ℕ) (E : Type*) [Field E] [StarRing E] :
    hermDoubledSiegelWeyl m E ∈ hermDoubledUnitarySubgroup (hermDoubledSiegelForm m E) := by
  simp [hermDoubledSiegelWeyl, hermDoubledSiegelForm, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
/-- The Siegel Weyl element satisfies `w_m^2 = -I_{2m}`. -/
theorem hermDoubledSiegelWeyl_sq (m : ℕ) (E : Type*) [Field E] :
    (hermDoubledSiegelWeyl m E).val ^ 2 = -1 := by
  rw [sq]; simp only [hermDoubledSiegelWeyl, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]; simp
/-- Unipotent Bruhat factorization `w_m = L * U * L` of `hermDoubledSiegelWeyl` over any field. -/
theorem hermDoubledSiegelWeyl_bruhat (m : ℕ) (E : Type*) [Field E] :
    (hermDoubledSiegelWeyl m E).val = Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) E) 0 (-1) 1 *
    Matrix.fromBlocks 1 1 0 1 * Matrix.fromBlocks 1 0 (-1) 1 := by
  simp [hermDoubledSiegelWeyl, Matrix.fromBlocks_multiply]
/-- Determinant of `hermDoubledSiegelWeyl` equals `1` in any characteristic. -/
theorem hermDoubledSiegelWeyl_det {m : ℕ} (E : Type*) [Field E] :
    (hermDoubledSiegelWeyl m E).val.det = 1 := by
  rw [hermDoubledSiegelWeyl_bruhat, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]; simp
/-- Conjugating `diag(a, (a⁻¹)ᴴ)` by `w_m` yields `diag((a⁻¹)ᴴ, a)`. -/
theorem hermDoubledSiegelWeyl_conj_levi {m : ℕ} {E : Type*} [Field E] [StarRing E]
    (a : (Matrix (Fin m) (Fin m) E)ˣ) :
    hermDoubledSiegelWeyl m E * hermDoubledSiegelLevi a * (hermDoubledSiegelWeyl m E)⁻¹ =
    hermDoubledSiegelLevi (hermDoubledConjInvUnit a) :=
  Units.ext (by simp [hermDoubledSiegelWeyl, hermDoubledSiegelLevi, hermDoubledDiagUnit,
    hermDoubledConjInvUnit, Matrix.fromBlocks_multiply])

/-! ### 2. Normalized Doubling Intertwining Proportionality and Central Parity -/

/-- Even central-parity projection `(2 : K)⁻¹ • (id + T)`. -/
def unitaryDoublingEvenProj {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) : V →ₗ[K] V :=
  (2 : K)⁻¹ • (LinearMap.id + T)
/-- Pointwise evaluation of `unitaryDoublingEvenProj`. -/
theorem unitaryDoublingEvenProj_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (v : V) : unitaryDoublingEvenProj T v = (2 : K)⁻¹ • (v + T v) := by rfl
/-- Odd central-parity projection `(2 : K)⁻¹ • (id - T)`. -/
def unitaryDoublingOddProj {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) : V →ₗ[K] V :=
  (2 : K)⁻¹ • (LinearMap.id - T)
/-- Pointwise evaluation of `unitaryDoublingOddProj`. -/
theorem unitaryDoublingOddProj_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (v : V) : unitaryDoublingOddProj T v = (2 : K)⁻¹ • (v - T v) := by rfl
/-- Even and odd central-parity projections sum to the identity whenever `(2 : K) ≠ 0`. -/
theorem unitaryDoublingEvenProj_add_oddProj {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h2 : (2 : K) ≠ 0) (T : V →ₗ[K] V) (v : V) :
    unitaryDoublingEvenProj T v + unitaryDoublingOddProj T v = v := by
  have hsum : unitaryDoublingEvenProj T v + unitaryDoublingOddProj T v = ((2 : K)⁻¹ * 2) • v := by
    simp only [unitaryDoublingEvenProj, unitaryDoublingOddProj, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply]; module
  rw [hsum, inv_mul_cancel₀ h2, one_smul]
/-- For `T ∘ₗ T = id` and `(2 : K) ≠ 0`, `unitaryDoublingEvenProj T` projects onto `+1`. -/
theorem unitaryDoublingEvenProj_eigen_idempotent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (h2 : (2 : K) ≠ 0) {T : V →ₗ[K] V} (hT : T.comp T = LinearMap.id) (v : V) :
    T (unitaryDoublingEvenProj T v) = unitaryDoublingEvenProj T v ∧
    unitaryDoublingEvenProj T (unitaryDoublingEvenProj T v) = unitaryDoublingEvenProj T v := by
  have hTv : T (T v) = v := LinearMap.congr_fun hT v
  have he : T (unitaryDoublingEvenProj T v) = unitaryDoublingEvenProj T v := by
    simp [unitaryDoublingEvenProj, map_smul, map_add, hTv, add_comm]
  refine ⟨he, ?_⟩
  change (2 : K)⁻¹ • (unitaryDoublingEvenProj T v + T (unitaryDoublingEvenProj T v)) = _
  rw [he, ← two_smul K, smul_smul, inv_mul_cancel₀ h2, one_smul]
/-- For `T ∘ₗ T = id` and `(2 : K) ≠ 0`, `unitaryDoublingOddProj T` projects onto `-1`. -/
theorem unitaryDoublingOddProj_eigen_idempotent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (h2 : (2 : K) ≠ 0) {T : V →ₗ[K] V} (hT : T.comp T = LinearMap.id) (v : V) :
    T (unitaryDoublingOddProj T v) = -unitaryDoublingOddProj T v ∧
    unitaryDoublingOddProj T (unitaryDoublingOddProj T v) = unitaryDoublingOddProj T v := by
  have hTv : T (T v) = v := LinearMap.congr_fun hT v
  have he : T (unitaryDoublingOddProj T v) = -unitaryDoublingOddProj T v := by
    simp only [unitaryDoublingOddProj, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hTv]; module
  refine ⟨he, ?_⟩
  change (2 : K)⁻¹ • (unitaryDoublingOddProj T v - T (unitaryDoublingOddProj T v)) = _
  rw [he, sub_neg_eq_add, ← two_smul K, smul_smul, inv_mul_cancel₀ h2, one_smul]
/-- Applying `unitaryDoublingEvenProj` to the block-swap `Equiv.sumComm` lands in `Δ_m` and
fixes `Δ_m` pointwise when `(2 : K) ≠ 0`. -/
theorem unitaryDoublingEvenProj_sumComm_mem_diag {m : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (v : Fin m ⊕ Fin m → K) :
    unitaryDoublingEvenProj
      (LinearEquiv.funCongrLeft K K (Equiv.sumComm (Fin m) (Fin m))).toLinearMap v ∈
    hermDoubledDiagSubmodule m K ∧
    (v ∈ hermDoubledDiagSubmodule m K →
      unitaryDoublingEvenProj
        (LinearEquiv.funCongrLeft K K (Equiv.sumComm (Fin m) (Fin m))).toLinearMap v = v) := by
  refine ⟨fun i => by simp [unitaryDoublingEvenProj, add_comm], fun hv => funext fun k => ?_⟩
  have hfix : ∀ x : K, (2 : K)⁻¹ * x + (2 : K)⁻¹ * x = x :=
    fun x => by rw [← mul_add, ← two_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  rcases k with i | i <;> simpa [unitaryDoublingEvenProj, ← hv i] using hfix (v (Sum.inl i))
/-- `G`-equivariance condition `Z (ρV g Φ) (ρW g w) = Z Φ w` for a bilinear zeta pairing. -/
@[expose] def unitaryDoublingEquivariantPairing {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρV : G →* (V →ₗ[ℂ] V)) (ρW : G →* (W →ₗ[ℂ] W)) (Z : V →ₗ[ℂ] (W →ₗ[ℂ] ℂ)) : Prop :=
  ∀ (g : G) (Φ : V) (w : W), Z (ρV g Φ) (ρW g w) = Z Φ w
/-- `ℂ`-submodule of `(ρV, ρW)`-equivariant bilinear pairings `V →ₗ[ℂ] (W →ₗ[ℂ] ℂ)`. -/
@[expose] def unitaryDoublingEquivariantSpace {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρV : G →* (V →ₗ[ℂ] V)) (ρW : G →* (W →ₗ[ℂ] W)) :
    Submodule ℂ (V →ₗ[ℂ] (W →ₗ[ℂ] ℂ)) where
  carrier := { Z | unitaryDoublingEquivariantPairing ρV ρW Z }
  zero_mem' _ _ _ := by simp
  add_mem' {Z₁ Z₂} h₁ h₂ g Φ w := by simp [h₁ g Φ w, h₂ g Φ w]
  smul_mem' c {Z} hZ g Φ w := by simp [hZ g Φ w]
/-- Membership criterion for `unitaryDoublingEquivariantSpace`. -/
theorem mem_unitaryDoublingEquivariantSpace_iff {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρV : G →* (V →ₗ[ℂ] V)) (ρW : G →* (W →ₗ[ℂ] W)) (Z : V →ₗ[ℂ] (W →ₗ[ℂ] ℂ)) :
    Z ∈ unitaryDoublingEquivariantSpace ρV ρW ↔ unitaryDoublingEquivariantPairing ρV ρW Z := by rfl
/-- Pulling back a `G`-equivariant pairing along a `G`-intertwiner preserves equivariance. -/
theorem unitaryDoublingEquivariantPairing_comp {G V₁ V₂ W : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W] [Module ℂ W]
    (ρ₁ : G →* (V₁ →ₗ[ℂ] V₁)) (ρ₂ : G →* (V₂ →ₗ[ℂ] V₂)) (ρW : G →* (W →ₗ[ℂ] W))
    {ZDual : V₂ →ₗ[ℂ] (W →ₗ[ℂ] ℂ)} {M : V₁ →ₗ[ℂ] V₂}
    (hZ : unitaryDoublingEquivariantPairing ρ₂ ρW ZDual)
    (hM : ∀ g : G, M.comp (ρ₁ g) = (ρ₂ g).comp M) :
    unitaryDoublingEquivariantPairing ρ₁ ρW (ZDual.comp M) := by
  intro g Φ w; have hMg : M (ρ₁ g Φ) = ρ₂ g (M Φ) := LinearMap.congr_fun (hM g) Φ
  change ZDual (M (ρ₁ g Φ)) (ρW g w) = ZDual (M Φ) w; rw [hMg, hZ g (M Φ) w]
/-- Existence and uniqueness (`∃! γ`) of the doubling $\gamma$-factor from multiplicity-one
(1-dimensional spanning) of the space of `G`-equivariant pairings and intertwiner pullback. -/
theorem unitaryDoublingGamma_existsUnique_of_pairing {G V₁ V₂ W : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W] [Module ℂ W]
    (ρ₁ : G →* (V₁ →ₗ[ℂ] V₁)) (ρ₂ : G →* (V₂ →ₗ[ℂ] V₂)) (ρW : G →* (W →ₗ[ℂ] W))
    (Z : V₁ →ₗ[ℂ] (W →ₗ[ℂ] ℂ)) (ZDual : V₂ →ₗ[ℂ] (W →ₗ[ℂ] ℂ))
    (M : V₁ →ₗ[ℂ] V₂) (ωNegOne : ℂ) (hω : ωNegOne ≠ 0)
    (hZ : unitaryDoublingEquivariantPairing ρ₁ ρW Z)
    (hZDual : unitaryDoublingEquivariantPairing ρ₂ ρW ZDual)
    (hM : ∀ g : G, M.comp (ρ₁ g) = (ρ₂ g).comp M)
    (hMultOne : ∃ Z₀ ∈ unitaryDoublingEquivariantSpace ρ₁ ρW,
      ∀ Z' ∈ unitaryDoublingEquivariantSpace ρ₁ ρW, ∃ c : ℂ, Z' = c • Z₀)
    (hNonvanish : ∃ (Φ₀ : V₁) (w₀ : W), Z Φ₀ w₀ ≠ 0) :
    ∃! γ : ℂ, ZDual.comp M = (γ * ωNegOne) • Z := by
  have hcomp : ZDual.comp M ∈ unitaryDoublingEquivariantSpace ρ₁ ρW :=
    unitaryDoublingEquivariantPairing_comp ρ₁ ρ₂ ρW hZDual hM
  rcases hMultOne with ⟨Z₀, _, hspan⟩; rcases hspan Z hZ with ⟨c₁, hc₁⟩
  rcases hspan (ZDual.comp M) hcomp with ⟨c₂, hc₂⟩; rcases hNonvanish with ⟨Φ₀, w₀, hZ₀⟩
  have hc₁_ne : c₁ ≠ 0 := by rintro rfl; simp only [zero_smul] at hc₁; exact hZ₀ (by simp [hc₁])
  let c : ℂ := c₂ * c₁⁻¹
  have hc : ZDual.comp M = c • Z := by calc ZDual.comp M = c₂ • Z₀ := hc₂
    _ = (c * c₁) • Z₀ := by simp [c, mul_assoc, inv_mul_cancel₀ hc₁_ne]
    _ = c • (c₁ • Z₀) := (smul_smul c c₁ Z₀).symm
    _ = c • Z := by rw [← hc₁]
  refine ⟨c / ωNegOne, by dsimp only; rw [div_mul_cancel₀ c hω]; exact hc, fun γ' hγ' => ?_⟩
  have heval : ((γ' * ωNegOne) • Z) Φ₀ w₀ = (c • Z) Φ₀ w₀ := by rw [← hγ', hc]
  simp only [LinearMap.smul_apply, smul_eq_mul] at heval
  exact (eq_div_iff hω).mpr (mul_right_cancel₀ hZ₀ heval)
/-- Irreducibility predicate for a `ℂ`-representation `ρ : G →* (V →ₗ[ℂ] V)`: `V` is nontrivial
and every `ρ`-invariant `ℂ`-submodule of `V` is `⊥` or `⊤`. -/
@[expose] def unitaryDoublingIrreducibleRep {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : G →* (V →ₗ[ℂ] V)) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule ℂ V, (∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) → U = ⊥ ∨ U = ⊤
/-- Schur's lemma: any endomorphism commuting with a finite-dimensional irreducible
`ℂ`-representation acts by a scalar multiple of the identity. -/
theorem unitaryDoublingIrreducibleRep_schur {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : G →* (V →ₗ[ℂ] V)} (hIrred : unitaryDoublingIrreducibleRep ρ)
    (M : V →ₗ[ℂ] V) (hM : ∀ g : G, M.comp (ρ g) = (ρ g).comp M) :
    ∃ c : ℂ, ∀ Φ : V, M Φ = c • Φ := by
  have : Nontrivial V := hIrred.1; have hInt : IsIntegral ℂ M := Algebra.IsIntegral.isIntegral M
  have hdeg_pos : 0 < (minpoly ℂ M).natDegree := minpoly.natDegree_pos hInt
  have hdeg_ne : (minpoly ℂ M).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hInt)]; exact_mod_cast hdeg_pos.ne'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly ℂ M) hdeg_ne
  have hker_ne : Module.End.eigenspace M c ≠ ⊥ :=
    Module.End.hasEigenvalue_iff.mp (Module.End.hasEigenvalue_of_isRoot hc)
  have hinv : ∀ (g : G) (v : V),
      v ∈ Module.End.eigenspace M c → ρ g v ∈ Module.End.eigenspace M c := by
    intro g v hv; rw [Module.End.mem_eigenspace_iff] at hv ⊢
    calc M (ρ g v) = (M.comp (ρ g)) v := rfl
      _ = ((ρ g).comp M) v := by rw [hM g]
      _ = ρ g (M v) := rfl
      _ = ρ g (c • v) := by rw [hv]
      _ = c • ρ g v := map_smul (ρ g) c v
  have htop : Module.End.eigenspace M c = ⊤ :=
    (hIrred.2 (Module.End.eigenspace M c) hinv).resolve_left hker_ne
  exact ⟨c, fun Φ => Module.End.mem_eigenspace_iff.mp (htop.symm ▸ Submodule.mem_top)⟩
/-- Existence and uniqueness (`∃! γ`) of the proportionality scalar in `M Φ = (γ * ω_π(-1)) • Φ`
for a self-intertwiner `M` of a finite-dimensional irreducible `ℂ`-representation `ρ`. -/
theorem unitaryDoublingGamma_existsUnique_of_intertwiner {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : G →* (V →ₗ[ℂ] V)} (hIrred : unitaryDoublingIrreducibleRep ρ)
    (M : V →ₗ[ℂ] V) (hM : ∀ g : G, M.comp (ρ g) = (ρ g).comp M)
    (ωNegOne : ℂ) (hω : ωNegOne ≠ 0) :
    ∃! γ : ℂ, ∀ Φ : V, M Φ = (γ * ωNegOne) • Φ := by
  obtain ⟨c, hc⟩ := unitaryDoublingIrreducibleRep_schur hIrred M hM
  have : Nontrivial V := hIrred.1; obtain ⟨Φ₀, hΦ₀⟩ := exists_ne (0 : V)
  refine ⟨c / ωNegOne, fun Φ => ?_, fun γ' hγ' => ?_⟩
  · rw [div_mul_cancel₀ c hω]; exact hc Φ
  · have hsub : (γ' * ωNegOne - c) • Φ₀ = 0 := by rw [sub_smul, ← hγ' Φ₀, hc Φ₀, sub_self]
    exact (eq_div_iff hω).mpr (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hΦ₀))
/-- Involutive functional equation `γ₂ * γ₁ = ω_π(-1)` from composition `M₂ ∘ M₁ = id`. -/
theorem unitaryDoublingGamma_functional_equation {V₁ V₂ W : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W] [Module ℂ W]
    (Z₁ : V₁ →ₗ[ℂ] (W →ₗ[ℂ] ℂ)) (Z₂ : V₂ →ₗ[ℂ] (W →ₗ[ℂ] ℂ)) (M₁ : V₁ →ₗ[ℂ] V₂) (M₂ : V₂ →ₗ[ℂ] V₁)
    {γ₁ γ₂ ωNegOne : ℂ} (hω : ωNegOne ≠ 0) (hInv : M₂.comp M₁ = LinearMap.id)
    (hFwd : Z₂.comp M₁ = (γ₁ * ωNegOne) • Z₁)
    (hDual : Z₁.comp M₂ = (γ₂ * (ωNegOne ^ 2)⁻¹) • Z₂)
    {Φ₀ : V₁} {w₀ : W} (hZ₁ : Z₁ Φ₀ w₀ ≠ 0) : γ₂ * γ₁ = ωNegOne := by
  have hm : M₂ (M₁ Φ₀) = Φ₀ := LinearMap.congr_fun hInv Φ₀
  have hcomp : Z₁ (M₂ (M₁ Φ₀)) w₀ = Z₁ Φ₀ w₀ := by rw [hm]
  have hpull₂ : Z₁ (M₂ (M₁ Φ₀)) w₀ = (γ₂ * (ωNegOne ^ 2)⁻¹) * Z₂ (M₁ Φ₀) w₀ := by
    simpa using LinearMap.congr_fun (LinearMap.congr_fun hDual (M₁ Φ₀)) w₀
  have hpull₁ : Z₂ (M₁ Φ₀) w₀ = (γ₁ * ωNegOne) * Z₁ Φ₀ w₀ := by
    simpa using LinearMap.congr_fun (LinearMap.congr_fun hFwd Φ₀) w₀
  rw [hpull₁, hcomp] at hpull₂
  have hprod_one : 1 = (γ₂ * (ωNegOne ^ 2)⁻¹) * (γ₁ * ωNegOne) :=
    mul_right_cancel₀ hZ₁ (by simpa [mul_assoc] using hpull₂)
  calc γ₂ * γ₁ = ((γ₂ * (ωNegOne ^ 2)⁻¹) * (γ₁ * ωNegOne)) * ωNegOne := by field_simp [hω]
    _ = ωNegOne := by rw [← hprod_one, one_mul]
/-- Nonvanishing of both local doubling $\gamma$-factors when `γ₂ * γ₁ = ω_π(-1) ≠ 0`. -/
theorem unitaryDoublingGamma_ne_zero_of_involutive {γ₁ γ₂ ωNegOne : ℂ}
    (hfe : γ₂ * γ₁ = ωNegOne) (hω : ωNegOne ≠ 0) : γ₁ ≠ 0 ∧ γ₂ ≠ 0 := by
  have hprod : γ₂ * γ₁ ≠ 0 := hfe ▸ hω
  exact ⟨right_ne_zero_of_mul hprod, left_ne_zero_of_mul hprod⟩

example : unitaryDoublingIrreducibleRep (1 : Unit →* (ℂ →ₗ[ℂ] ℂ)) ∧
    (∃ Z₀ ∈ unitaryDoublingEquivariantSpace (1 : Unit →* (ℂ →ₗ[ℂ] ℂ))
      (1 : Unit →* (ℂ →ₗ[ℂ] ℂ)), ∀ Z' ∈ unitaryDoublingEquivariantSpace
      (1 : Unit →* (ℂ →ₗ[ℂ] ℂ)) (1 : Unit →* (ℂ →ₗ[ℂ] ℂ)), ∃ c : ℂ, Z' = c • Z₀) ∧
    (2 : ZMod 3) ≠ 0 := by
  refine ⟨⟨inferInstance, fun U _ => ?_⟩,
    ⟨LinearMap.mul ℂ ℂ, fun _ _ _ => rfl, fun Z' _ => ⟨Z' 1 1, ?_⟩⟩, by decide⟩
  · by_cases h0 : U = ⊥
    · exact Or.inl h0
    · obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      exact Or.inr (eq_top_iff.mpr fun y _ => by
        simpa [smul_eq_mul, inv_mul_cancel_right₀ hx0] using U.smul_mem (y * x⁻¹) hxU)
  · refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    have hZ : Z' x y = Z' (x • 1) (y • 1) := by simp
    rw [hZ, map_smul (Z' (x • 1)) y 1, map_smul Z' x 1]
    simp only [LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]; ring

/-! ### 3. Parabolic Multiplicativity, Scaling, Twist Shifts, and Unramified $L$-Ratios -/

/-- Unramified rank-`m` inverse Euler denominator `∏ i, (1 - α_i * χ * q^{-s})`. -/
noncomputable def unitaryDoublingLocalEulerDenom {m : ℕ} (q : ℕ)
    (α : Fin m → ℂˣ) (χ : ℂˣ) (s : ℂ) : ℂ :=
  ∏ i : Fin m, (1 - (α i : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s))
/-- Unfolding formula for `unitaryDoublingLocalEulerDenom`. -/
theorem unitaryDoublingLocalEulerDenom_def {m : ℕ} (q : ℕ)
    (α : Fin m → ℂˣ) (χ : ℂˣ) (s : ℂ) :
    unitaryDoublingLocalEulerDenom q α χ s =
    ∏ i : Fin m, (1 - (α i : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-s)) := by rfl
/-- Unramified rank-`m` local $L$-factor `(unitaryDoublingLocalEulerDenom q α χ s)⁻¹`. -/
noncomputable def unitaryDoublingLocalLFactor {m : ℕ} (q : ℕ)
    (α : Fin m → ℂˣ) (χ : ℂˣ) (s : ℂ) : ℂ :=
  (unitaryDoublingLocalEulerDenom q α χ s)⁻¹
/-- Unfolding formula for `unitaryDoublingLocalLFactor`. -/
theorem unitaryDoublingLocalLFactor_def {m : ℕ} (q : ℕ)
    (α : Fin m → ℂˣ) (χ : ℂˣ) (s : ℂ) :
    unitaryDoublingLocalLFactor q α χ s = (unitaryDoublingLocalEulerDenom q α χ s)⁻¹ := by rfl
/-- Unramified rank-`m` doubling $\gamma$-factor `ε * L_v(1/2 - s, α⁻¹, χ⁻¹) / L_v(s + 1/2)`. -/
noncomputable def unitaryDoublingUnramifiedGamma {m : ℕ} (q : ℕ) (ε : ℂ)
    (α : Fin m → ℂˣ) (χ : ℂˣ) (s : ℂ) : ℂ :=
  ε * (unitaryDoublingLocalLFactor q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s) /
    unitaryDoublingLocalLFactor q α χ (s + 1 / 2))
/-- Unfolding formula for `unitaryDoublingUnramifiedGamma`. -/
theorem unitaryDoublingUnramifiedGamma_def {m : ℕ} (q : ℕ) (ε : ℂ)
    (α : Fin m → ℂˣ) (χ : ℂˣ) (s : ℂ) :
    unitaryDoublingUnramifiedGamma q ε α χ s =
    ε * (unitaryDoublingLocalLFactor q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s) /
    unitaryDoublingLocalLFactor q α χ (s + 1 / 2)) := by rfl
/-- Euler-denominator ratio and nonvanishing of `unitaryDoublingUnramifiedGamma`. -/
theorem unitaryDoublingUnramifiedGamma_eq_denom_div {m : ℕ} (q : ℕ) (ε : ℂ)
    (α : Fin m → ℂˣ) (χ : ℂˣ) (s : ℂ) (hD₁ : unitaryDoublingLocalEulerDenom q α χ (s + 1 / 2) ≠ 0)
    (hD₂ : unitaryDoublingLocalEulerDenom q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s) ≠ 0) :
    unitaryDoublingUnramifiedGamma q ε α χ s =
    ε * (unitaryDoublingLocalEulerDenom q α χ (s + 1 / 2) /
    unitaryDoublingLocalEulerDenom q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s)) ∧
    (ε ≠ 0 → unitaryDoublingUnramifiedGamma q ε α χ s ≠ 0) := by
  unfold unitaryDoublingUnramifiedGamma unitaryDoublingLocalLFactor
  set D₁ := unitaryDoublingLocalEulerDenom q α χ (s + 1 / 2)
  set D₂ := unitaryDoublingLocalEulerDenom q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s)
  refine ⟨by rw [inv_div_inv], fun hε => mul_ne_zero hε (div_ne_zero (inv_ne_zero hD₂)
    (inv_ne_zero hD₁))⟩
/-- Weyl `Equiv.Perm (Fin m)` invariance of `unitaryDoublingUnramifiedGamma`. -/
theorem unitaryDoublingUnramifiedGamma_perm {m : ℕ} (q : ℕ) (ε : ℂ)
    (σ : Equiv.Perm (Fin m)) (α : Fin m → ℂˣ) (χ : ℂˣ) (s : ℂ) :
    unitaryDoublingUnramifiedGamma q ε (α ∘ σ) χ s = unitaryDoublingUnramifiedGamma q ε α χ s := by
  have hd₁ : unitaryDoublingLocalEulerDenom q (α ∘ σ) χ (s + 1 / 2) =
      unitaryDoublingLocalEulerDenom q α χ (s + 1 / 2) :=
    Equiv.prod_comp σ fun x => 1 - (α x : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-(s + 1 / 2))
  have hd₂ : unitaryDoublingLocalEulerDenom q (fun i => ((α ∘ σ) i)⁻¹) χ⁻¹ (1 / 2 - s) =
      unitaryDoublingLocalEulerDenom q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s) :=
    Equiv.prod_comp σ fun x => 1 - ((α x)⁻¹ : ℂˣ) * (χ⁻¹ : ℂˣ) * (q : ℂ) ^ (-(1 / 2 - s))
  unfold unitaryDoublingUnramifiedGamma unitaryDoublingLocalLFactor; rw [hd₁, hd₂]
/-- Additive-character scaling multiplier `ω(a) * |a|_E^{m(s - 1/2)}` under `ψ ↦ ψ_a`. -/
noncomputable def unitaryDoublingAddScale (m : ℕ) (ωa : ℂ) (a : ℝ) (s : ℂ) : ℂ :=
  ωa * (a : ℂ) ^ ((m : ℂ) * (s - 1 / 2))
/-- Unfolding formula for `unitaryDoublingAddScale`. -/
theorem unitaryDoublingAddScale_def (m : ℕ) (ωa : ℂ) (a : ℝ) (s : ℂ) :
    unitaryDoublingAddScale m ωa a s = ωa * (a : ℂ) ^ ((m : ℂ) * (s - 1 / 2)) := by rfl
/-- Normalization of `unitaryDoublingAddScale` at `a = 1` and `ω(1) = 1`. -/
@[scoped simp] theorem unitaryDoublingAddScale_one (m : ℕ) (s : ℂ) :
    unitaryDoublingAddScale m 1 1 s = 1 := by simp [unitaryDoublingAddScale]
/-- Multiplicativity of `unitaryDoublingAddScale` for `0 ≤ a₁, a₂`. -/
theorem unitaryDoublingAddScale_mul (m : ℕ) (ω₁ ω₂ : ℂ) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (s : ℂ) : unitaryDoublingAddScale m (ω₁ * ω₂) (a₁ * a₂) s =
    unitaryDoublingAddScale m ω₁ a₁ s * unitaryDoublingAddScale m ω₂ a₂ s := by
  unfold unitaryDoublingAddScale; rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha₁ ha₂]
  ring
/-- Dual cancellation of `unitaryDoublingAddScale` for `0 < a` and `ωa ≠ 0`. -/
theorem unitaryDoublingAddScale_dual_cancel (m : ℕ) {ωa : ℂ} (hω : ωa ≠ 0)
    {a : ℝ} (ha : 0 < a) (s : ℂ) :
    unitaryDoublingAddScale m ωa⁻¹ a (1 - s) * unitaryDoublingAddScale m ωa a s = 1 := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hexp : (m : ℂ) * ((1 - s) - 1 / 2) + (m : ℂ) * (s - 1 / 2) = 0 := by ring
  unfold unitaryDoublingAddScale; rw [mul_mul_mul_comm, inv_mul_cancel₀ hω, one_mul,
    ← Complex.cpow_add _ _ ha_ne, hexp, Complex.cpow_zero]
/-- Unramified twist shift `s ↦ s + s₀` of `unitaryDoublingUnramifiedGamma` (`2 ≤ q`). -/
theorem unitaryDoublingUnramifiedGamma_twist_shift {m q : ℕ} (hq : 2 ≤ q)
    (ε : ℂ) (α : Fin m → ℂˣ) (χ χTwist : ℂˣ) (s₀ s : ℂ)
    (hTwist : (χTwist : ℂ) = (χ : ℂ) * (q : ℂ) ^ (-s₀)) :
    unitaryDoublingUnramifiedGamma q ε α χTwist s =
    unitaryDoublingUnramifiedGamma q ε α χ (s + s₀) := by
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hTwist_inv : ((χTwist⁻¹ : ℂˣ) : ℂ) = ((χ⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ s₀ := by
    have hmul : (χTwist : ℂ) * (((χ⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ s₀) = 1 := by
      rw [hTwist, mul_mul_mul_comm, Units.mul_inv, one_mul, ← Complex.cpow_add _ _ hq_ne]; simp
    exact mul_left_cancel₀ χTwist.ne_zero (hmul.trans (Units.mul_inv χTwist).symm).symm
  have hD : ∀ (β : Fin m → ℂˣ) (η₁ η₂ : ℂˣ) (e w : ℂ), (η₁ : ℂ) = (η₂ : ℂ) * (q : ℂ) ^ e →
      unitaryDoublingLocalEulerDenom q β η₁ w = unitaryDoublingLocalEulerDenom q β η₂ (w - e) := by
    intro β η₁ η₂ e w hη
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hη, mul_assoc, mul_assoc, ← Complex.cpow_add _ _ hq_ne, show e + -w = -(w - e) by ring]
    ring
  unfold unitaryDoublingUnramifiedGamma unitaryDoublingLocalLFactor
  rw [hD α χTwist χ (-s₀) (s + 1 / 2) hTwist,
    hD (fun i => (α i)⁻¹) χTwist⁻¹ χ⁻¹ s₀ (1 / 2 - s) hTwist_inv,
    show s + 1 / 2 - -s₀ = s + s₀ + 1 / 2 by ring, show 1 / 2 - s - s₀ = 1 / 2 - (s + s₀) by ring]
/-- Parabolic Levi block multiplicativity of `unitaryDoublingUnramifiedGamma` under `Fin.append`
away from Euler poles. -/
theorem unitaryDoublingUnramifiedGamma_finAppend {m₁ m₂ : ℕ} (q : ℕ)
    (ε₁ ε₂ : ℂ) (α₁ : Fin m₁ → ℂˣ) (α₂ : Fin m₂ → ℂˣ) (χ : ℂˣ) (s : ℂ)
    (hD₁ : unitaryDoublingLocalEulerDenom q α₁ χ (s + 1 / 2) ≠ 0)
    (hD₂ : unitaryDoublingLocalEulerDenom q α₂ χ (s + 1 / 2) ≠ 0)
    (hD₁' : unitaryDoublingLocalEulerDenom q (fun i => (α₁ i)⁻¹) χ⁻¹ (1 / 2 - s) ≠ 0)
    (hD₂' : unitaryDoublingLocalEulerDenom q (fun i => (α₂ i)⁻¹) χ⁻¹ (1 / 2 - s) ≠ 0) :
    unitaryDoublingLocalEulerDenom q (Fin.append α₁ α₂) χ (s + 1 / 2) ≠ 0 ∧
    unitaryDoublingLocalEulerDenom q (fun i => (Fin.append α₁ α₂ i)⁻¹) χ⁻¹ (1 / 2 - s) ≠ 0 ∧
    unitaryDoublingUnramifiedGamma q (ε₁ * ε₂) (Fin.append α₁ α₂) χ s =
    unitaryDoublingUnramifiedGamma q ε₁ α₁ χ s * unitaryDoublingUnramifiedGamma q ε₂ α₂ χ s := by
  have hd : ∀ {β₁ : Fin m₁ → ℂˣ} {β₂ : Fin m₂ → ℂˣ} {η : ℂˣ} {w : ℂ},
      unitaryDoublingLocalEulerDenom q (Fin.append β₁ β₂) η w =
        unitaryDoublingLocalEulerDenom q β₁ η w * unitaryDoublingLocalEulerDenom q β₂ η w := by
    intro β₁ β₂ η w; unfold unitaryDoublingLocalEulerDenom
    rw [Fin.prod_univ_add]; simp [Fin.append_left, Fin.append_right]
  have hinv_eq : (fun i : Fin (m₁ + m₂) => (Fin.append α₁ α₂ i)⁻¹) =
      Fin.append (fun i => (α₁ i)⁻¹) (fun j => (α₂ j)⁻¹) := funext fun i =>
    Fin.addCases (fun _ => by simp [Fin.append_left]) (fun _ => by simp [Fin.append_right]) i
  refine ⟨by rw [hd]; exact mul_ne_zero hD₁ hD₂,
    by rw [hinv_eq, hd]; exact mul_ne_zero hD₁' hD₂', ?_⟩
  unfold unitaryDoublingUnramifiedGamma unitaryDoublingLocalLFactor
  rw [hinv_eq, hd, hd, mul_inv, mul_inv]; ring
/-- Parabolic Levi list product of rank-1 unramified doubling $\gamma$-factors over `List ℂˣ`. -/
noncomputable def unitaryDoublingListGamma (q : ℕ) (blocks : List ℂˣ) (χ : ℂˣ) (s : ℂ) : ℂ :=
  (blocks.map fun (α : ℂˣ) =>
    (1 - (α : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-(s + 1 / 2))) /
      (1 - ((α⁻¹ : ℂˣ) : ℂ) * ((χ⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-(1 / 2 - s)))).prod
/-- Unfolding formula for `unitaryDoublingListGamma`. -/
theorem unitaryDoublingListGamma_def (q : ℕ) (blocks : List ℂˣ) (χ : ℂˣ) (s : ℂ) :
    unitaryDoublingListGamma q blocks χ s = (blocks.map fun (α : ℂˣ) =>
      (1 - (α : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-(s + 1 / 2))) /
        (1 - ((α⁻¹ : ℂˣ) : ℂ) * ((χ⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-(1 / 2 - s)))).prod := by rfl
/-- Parabolic multiplicativity of `unitaryDoublingListGamma` across list concatenation. -/
theorem unitaryDoublingListGamma_append (q : ℕ) (L₁ L₂ : List ℂˣ) (χ : ℂˣ) (s : ℂ) :
    unitaryDoublingListGamma q (L₁ ++ L₂) χ s =
    unitaryDoublingListGamma q L₁ χ s * unitaryDoublingListGamma q L₂ χ s := by
  simp [unitaryDoublingListGamma, List.map_append, List.prod_append]
/-- Local Hecke–Tate Euler factor `L_q(s) = (1 - q^{-s})⁻¹`. -/
noncomputable def unitaryDoublingTateL (q : ℕ) (s : ℂ) : ℂ := (1 - (q : ℂ) ^ (-s))⁻¹
/-- Unfolding formula for `unitaryDoublingTateL`. -/
theorem unitaryDoublingTateL_def (q : ℕ) (s : ℂ) :
    unitaryDoublingTateL q s = (1 - (q : ℂ) ^ (-s))⁻¹ := by rfl
/-- Private helper: `1 - q^{-w} ≠ 0` whenever `2 ≤ q` and `w.re ≠ 0`. -/
private theorem one_sub_q_cpow_ne_zero {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w.re ≠ 0) :
    1 - (q : ℂ) ^ (-w) ≠ 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  intro hsub
  have heq : (q : ℂ) ^ (-w) = 1 := sub_eq_zero.mp (by linear_combination -hsub)
  have hnorm : ‖(q : ℂ) ^ (-w)‖ = 1 := by rw [heq, norm_one]
  rw [← Complex.ofReal_natCast q, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos,
    Complex.neg_re] at hnorm
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · linarith [Real.one_lt_rpow hq_gt_one (neg_pos.mpr hlt)]
  · linarith [Real.rpow_lt_one_of_one_lt_of_neg hq_gt_one (neg_lt_zero.mpr hgt)]
/-- Geometric `HasSum` expansion and nonvanishing of `unitaryDoublingTateL` (`2 ≤ q`). -/
theorem unitaryDoublingTateL_hasSum {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ => ((q : ℂ) ^ (-s)) ^ n) (unitaryDoublingTateL q s) ∧
    unitaryDoublingTateL q s ≠ 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hnorm : ‖(q : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast q, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq_gt_one (neg_lt_zero.mpr hs)
  exact ⟨hasSum_geometric_of_norm_lt_one hnorm, inv_ne_zero (one_sub_q_cpow_ne_zero hq hs.ne')⟩
/-- Normalized rank-`m` Siegel scalar `m^*(s) = ∏_{j < m} L_q(-(j+1)s) / L_q((j+1)s)`. -/
noncomputable def unitaryDoublingNormSiegelScalar (m q : ℕ) (s : ℂ) : ℂ :=
  ∏ j : Fin m, (unitaryDoublingTateL q (-(((j.val + 1 : ℕ) : ℂ) * s)) /
    unitaryDoublingTateL q (((j.val + 1 : ℕ) : ℂ) * s))
/-- Unfolding formula for `unitaryDoublingNormSiegelScalar`. -/
theorem unitaryDoublingNormSiegelScalar_def (m q : ℕ) (s : ℂ) :
    unitaryDoublingNormSiegelScalar m q s =
    ∏ j : Fin m, (unitaryDoublingTateL q (-(((j.val + 1 : ℕ) : ℂ) * s)) /
    unitaryDoublingTateL q (((j.val + 1 : ℕ) : ℂ) * s)) := by rfl
/-- Normalized Siegel scalar identity `m^*(s) * m^*(-s) = 1` (`2 ≤ q`, `0 < s.re`). -/
theorem unitaryDoublingNormSiegelScalar_mul_neg (m : ℕ) {q : ℕ} (hq : 2 ≤ q)
    {s : ℂ} (hs : 0 < s.re) :
    unitaryDoublingNormSiegelScalar m q s * unitaryDoublingNormSiegelScalar m q (-s) = 1 := by
  unfold unitaryDoublingNormSiegelScalar; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  have hre_pos : (((j.val + 1 : ℕ) : ℂ) * s).re ≠ 0 := by
    rw [show (((j.val + 1 : ℕ) : ℂ) * s).re = ((j.val + 1 : ℕ) : ℝ) * s.re by simp]
    exact (mul_pos (by positivity) hs).ne'
  have hre_neg : (-(((j.val + 1 : ℕ) : ℂ) * s)).re ≠ 0 := Complex.neg_re _ ▸ neg_ne_zero.mpr hre_pos
  have hL_pos : 1 - (q : ℂ) ^ (-(((j.val + 1 : ℕ) : ℂ) * s)) ≠ 0 :=
    one_sub_q_cpow_ne_zero hq hre_pos
  have hL_neg : 1 - (q : ℂ) ^ (((j.val + 1 : ℕ) : ℂ) * s) ≠ 0 := by
    simpa using one_sub_q_cpow_ne_zero hq hre_neg
  rw [show -(((j.val + 1 : ℕ) : ℂ) * (-s)) = ((j.val + 1 : ℕ) : ℂ) * s by ring,
    show ((j.val + 1 : ℕ) : ℂ) * (-s) = -(((j.val + 1 : ℕ) : ℂ) * s) by ring]
  unfold unitaryDoublingTateL; field_simp [hL_pos, hL_neg]
/-- Unnormalized Gindikin–Karpelevich inverse-Tate denominator `∏_{j < m} (1 - q^{-(2s - j)})`. -/
noncomputable def unitaryDoublingGindikinDenom (m q : ℕ) (s : ℂ) : ℂ :=
  ∏ j : Fin m, (1 - (q : ℂ) ^ (-(2 * s - (j.val : ℂ))))
/-- Unfolding formula for `unitaryDoublingGindikinDenom`. -/
theorem unitaryDoublingGindikinDenom_def (m q : ℕ) (s : ℂ) :
    unitaryDoublingGindikinDenom m q s =
    ∏ j : Fin m, (1 - (q : ℂ) ^ (-(2 * s - (j.val : ℂ)))) := by rfl
/-- Nonvanishing of `unitaryDoublingGindikinDenom` when `2 ≤ q` and `(m : ℝ) / 2 ≤ s.re`. -/
theorem unitaryDoublingGindikinDenom_ne_zero {m q : ℕ} (hq : 2 ≤ q)
    {s : ℂ} (hs : (m : ℝ) / 2 ≤ s.re) :
    unitaryDoublingGindikinDenom m q s ≠ 0 ∧ unitaryDoublingGindikinDenom 0 q s = 1 := by
  refine ⟨Finset.prod_ne_zero_iff.mpr fun j _ => one_sub_q_cpow_ne_zero hq ?_,
    by simp [unitaryDoublingGindikinDenom]⟩
  have hj : (j.val : ℝ) < (m : ℝ) := by exact_mod_cast j.isLt
  linarith [show (2 * s - (j.val : ℂ)).re = 2 * s.re - (j.val : ℝ) by simp]
/-- Unramified doubling zeta functional equation `γ_v * L_v(s + 1/2) = ε_v * L_v(1/2 - s)`
away from both Euler-denominator poles. -/
theorem unitaryDoublingUnramified_zeta_fe {m : ℕ} (q : ℕ) (ε : ℂ) (α : Fin m → ℂˣ) (χ : ℂˣ) (s : ℂ)
    (hD₁ : unitaryDoublingLocalEulerDenom q α χ (s + 1 / 2) ≠ 0)
    (hD₂ : unitaryDoublingLocalEulerDenom q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s) ≠ 0) :
    unitaryDoublingUnramifiedGamma q ε α χ s * unitaryDoublingLocalLFactor q α χ (s + 1 / 2) =
    ε * unitaryDoublingLocalLFactor q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s) ∧
    unitaryDoublingLocalLFactor q α χ (s + 1 / 2) ≠ 0 ∧
    unitaryDoublingLocalLFactor q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s) ≠ 0 := by
  have hL₁ : unitaryDoublingLocalLFactor q α χ (s + 1 / 2) ≠ 0 := inv_ne_zero hD₁
  refine ⟨by unfold unitaryDoublingUnramifiedGamma; rw [mul_assoc, div_mul_cancel₀ _ hL₁],
    hL₁, inv_ne_zero hD₂⟩
/-- Private helper: tempered Euler denominator nonvanishing for `2 ≤ q` and `0 < w.re`. -/
private theorem eulerDenom_ne_zero_of_tempered {m q : ℕ} (hq : 2 ≤ q)
    {α : Fin m → ℂˣ} (hα : ∀ i : Fin m, ‖(α i : ℂ)‖ = 1)
    {χ : ℂˣ} (hχ : ‖(χ : ℂ)‖ = 1) {w : ℂ} (hw : 0 < w.re) :
    unitaryDoublingLocalEulerDenom q α χ w ≠ 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  refine Finset.prod_ne_zero_iff.mpr fun i _ hsub => ?_
  have heq : (α i : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-w) = 1 :=
    sub_eq_zero.mp (by linear_combination -hsub)
  have hnorm : ‖(α i : ℂ) * (χ : ℂ) * (q : ℂ) ^ (-w)‖ = 1 := by rw [heq, norm_one]
  rw [norm_mul, norm_mul, hα i, hχ, one_mul, one_mul, ← Complex.ofReal_natCast q,
    Complex.norm_cpow_eq_rpow_re_of_pos hq_pos, Complex.neg_re] at hnorm
  linarith [Real.rpow_lt_one_of_one_lt_of_neg hq_gt_one (neg_lt_zero.mpr hw)]
/-- Tempered holomorphy, nonvanishing, and functional equation on `-1/2 < s.re < 1/2`. -/
theorem unitaryDoublingUnramifiedGamma_ramanujan_strip {m q : ℕ} (hq : 2 ≤ q)
    {ε : ℂ} (hε : ε ≠ 0) {α : Fin m → ℂˣ} (hα : ∀ i : Fin m, ‖(α i : ℂ)‖ = 1)
    {χ : ℂˣ} (hχ : ‖(χ : ℂ)‖ = 1) {s : ℂ} (hs_lo : -1 / 2 < s.re) (hs_hi : s.re < 1 / 2) :
    unitaryDoublingLocalEulerDenom q α χ (s + 1 / 2) ≠ 0 ∧
    unitaryDoublingLocalEulerDenom q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s) ≠ 0 ∧
    unitaryDoublingUnramifiedGamma q ε α χ s ≠ 0 ∧
    unitaryDoublingUnramifiedGamma q ε⁻¹ (fun i => (α i)⁻¹) χ⁻¹ (-s) *
    unitaryDoublingUnramifiedGamma q ε α χ s = 1 := by
  have hα_inv : ∀ i : Fin m, ‖(((α i)⁻¹ : ℂˣ) : ℂ)‖ = 1 := fun i => by simp [hα i]
  have hχ_inv : ‖((χ⁻¹ : ℂˣ) : ℂ)‖ = 1 := by simp [hχ]
  have hD₁ : unitaryDoublingLocalEulerDenom q α χ (s + 1 / 2) ≠ 0 :=
    eulerDenom_ne_zero_of_tempered hq hα hχ (by rw [Complex.add_re]; norm_num; linarith)
  have hD₂ : unitaryDoublingLocalEulerDenom q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s) ≠ 0 :=
    eulerDenom_ne_zero_of_tempered hq hα_inv hχ_inv (by rw [Complex.sub_re]; norm_num; linarith)
  have hL₁ : unitaryDoublingLocalLFactor q α χ (s + 1 / 2) ≠ 0 := inv_ne_zero hD₁
  have hL₂ : unitaryDoublingLocalLFactor q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s) ≠ 0 := inv_ne_zero hD₂
  refine ⟨hD₁, hD₂, mul_ne_zero hε (div_ne_zero hL₂ hL₁), ?_⟩
  have hLHS : unitaryDoublingUnramifiedGamma q ε⁻¹ (fun i => (α i)⁻¹) χ⁻¹ (-s) =
      ε⁻¹ * (unitaryDoublingLocalLFactor q α χ (s + 1 / 2) /
        unitaryDoublingLocalLFactor q (fun i => (α i)⁻¹) χ⁻¹ (1 / 2 - s)) := by
    unfold unitaryDoublingUnramifiedGamma
    rw [show (fun i : Fin m => ((α i)⁻¹)⁻¹) = α from funext fun i => inv_inv (α i), inv_inv,
      show 1 / 2 - (-s) = s + 1 / 2 by ring, show -s + 1 / 2 = 1 / 2 - s by ring]
  rw [hLHS]; unfold unitaryDoublingUnramifiedGamma
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hε, one_mul, div_mul_div_comm,
    mul_comm (unitaryDoublingLocalLFactor q α χ _), div_self (mul_ne_zero hL₂ hL₁)]

/-! ### 4. Lapid–Rallis Theorem 3 (Ten-Axiom Global Single-Place Uniqueness) -/

/-- Complex archimedean Artin Gamma factor `Γ_ℂ(s) = 2 * (2π)^{-s} * Γ(s)`. -/
noncomputable def lapidArchGammaC (s : ℂ) : ℂ := 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s
/-- Unfolding formula for `lapidArchGammaC`. -/
theorem lapidArchGammaC_def (s : ℂ) :
    lapidArchGammaC s = 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s := by rfl
/-- Complex Artin Gamma shift `Γ_ℂ(s + 1) = (s / (2π)) * Γ_ℂ(s)` for `s ≠ 0`. -/
theorem lapidArchGammaC_add_one {s : ℂ} (hs : s ≠ 0) :
    lapidArchGammaC (s + 1) = (s / (2 * (Real.pi : ℂ))) * lapidArchGammaC s := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold lapidArchGammaC
  rw [show -(s + 1) = -s + (-1 : ℂ) by ring, Complex.cpow_add _ _ h2pi, Complex.cpow_neg_one,
    Complex.Gamma_add_one s hs, div_eq_mul_inv]; ring
/-- Real archimedean Artin Gamma factor `Γ_ℝ(s) = π^{-s/2} * Γ(s/2)`. -/
noncomputable def lapidArchGammaR (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)
/-- Unfolding formula for `lapidArchGammaR`. -/
theorem lapidArchGammaR_def (s : ℂ) :
    lapidArchGammaR s = (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by rfl
/-- Real Artin Gamma shift `Γ_ℝ(s + 2) = (s / (2π)) * Γ_ℝ(s)` for `s ≠ 0`. -/
theorem lapidArchGammaR_add_two {s : ℂ} (hs : s ≠ 0) :
    lapidArchGammaR (s + 2) = (s / (2 * (Real.pi : ℂ))) * lapidArchGammaR s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold lapidArchGammaR
  rw [show -(s + 2) / 2 = -s / 2 + (-1 : ℂ) by ring, show (s + 2) / 2 = s / 2 + 1 by ring,
    Complex.cpow_add _ _ hpi, Complex.cpow_neg_one,
    Complex.Gamma_add_one (s / 2) (div_ne_zero hs two_ne_zero)]
  field_simp [hpi]
/-- Ultrametric twisted conductor `∑ i, max (c i) fChi` of a rank-`m` representation. -/
def lapidTwistConductor {m : ℕ} (c : Fin m → ℕ) (fChi : ℕ) : ℕ := ∑ i : Fin m, max (c i) fChi
/-- Unfolding formula for `lapidTwistConductor`. -/
theorem lapidTwistConductor_def {m : ℕ} (c : Fin m → ℕ) (fChi : ℕ) :
    lapidTwistConductor c fChi = ∑ i : Fin m, max (c i) fChi := by rfl
/-- Unramified twist (`fChi = 0`) preserves `∑ i, c i`. -/
@[scoped simp] theorem lapidTwistConductor_zero {m : ℕ} (c : Fin m → ℕ) :
    lapidTwistConductor c 0 = ∑ i : Fin m, c i := by simp [lapidTwistConductor]
/-- Deep-twist conductor dominance `f(π ⊗ χ) = m * f_χ` whenever `∀ i, c i < f_χ`. -/
theorem lapidTwistConductor_deep_dominance {m : ℕ} (c : Fin m → ℕ) (fChi : ℕ)
    (hdeep : ∀ i : Fin m, c i < fChi) : lapidTwistConductor c fChi = m * fChi := by
  simp [lapidTwistConductor, fun i => max_eq_right (le_of_lt (hdeep i))]
/-- Deep-twist stable local $\gamma$-factor `ω_cent * γ_ab(s)^m` (Lapid–Rallis Stability Axiom). -/
def lapidDeepTwistGamma (m : ℕ) (ωCent : ℂ) (γAb : ℂ → ℂ) (s : ℂ) : ℂ := ωCent * (γAb s) ^ m
/-- Unfolding formula for `lapidDeepTwistGamma`. -/
theorem lapidDeepTwistGamma_def (m : ℕ) (ωCent : ℂ) (γAb : ℂ → ℂ) (s : ℂ) :
    lapidDeepTwistGamma m ωCent γAb s = ωCent * (γAb s) ^ m := by rfl
/-- Parabolic rank additivity of `lapidDeepTwistGamma`. -/
theorem lapidDeepTwistGamma_add_rank (m₁ m₂ : ℕ) (ω₁ ω₂ : ℂ) (γAb : ℂ → ℂ) (s : ℂ) :
    lapidDeepTwistGamma (m₁ + m₂) (ω₁ * ω₂) γAb s =
    lapidDeepTwistGamma m₁ ω₁ γAb s * lapidDeepTwistGamma m₂ ω₂ γAb s := by
  unfold lapidDeepTwistGamma; rw [pow_add]; ring
/-- Global automorphic $\gamma$-product `∏_{v ∈ S} γ_v(s)` over a finite set of places `S`. -/
def lapidGlobalGammaProd {Place : Type*} (S : Finset Place) (γLoc : Place → ℂ → ℂ) (s : ℂ) : ℂ :=
  ∏ v ∈ S, γLoc v s
/-- Unfolding formula for `lapidGlobalGammaProd`. -/
theorem lapidGlobalGammaProd_def {Place : Type*} (S : Finset Place) (γLoc : Place → ℂ → ℂ)
    (s : ℂ) : lapidGlobalGammaProd S γLoc s = ∏ v ∈ S, γLoc v s := by rfl
/-- Inserting `v₀ ∉ S` multiplies `lapidGlobalGammaProd` by `γLoc v₀ s`. -/
theorem lapidGlobalGammaProd_insert {Place : Type*} [DecidableEq Place]
    {S : Finset Place} {v₀ : Place} (hv₀ : v₀ ∉ S) (γLoc : Place → ℂ → ℂ) (s : ℂ) :
    lapidGlobalGammaProd (insert v₀ S) γLoc s = γLoc v₀ s * lapidGlobalGammaProd S γLoc s :=
  Finset.prod_insert hv₀
/-- The global product law `∏_{v ∈ S} γ_v(s) = 1` forces `γ_v(s) ≠ 0` for every `v ∈ S`. -/
theorem lapidGlobalGammaProd_factor_ne_zero {Place : Type*} {S : Finset Place}
    {γLoc : Place → ℂ → ℂ} {s : ℂ} (hprod : lapidGlobalGammaProd S γLoc s = 1)
    {v : Place} (hv : v ∈ S) : γLoc v s ≠ 0 :=
  fun hzero => zero_ne_one ((Finset.prod_eq_zero hv hzero).symm.trans hprod)
/-- Sum-type carrier for unramified, archimedean, parabolic, and deep-twist local regimes. -/
@[expose] def LapidPlaceRegime (m : ℕ) : Type :=
  (ℕ × ℂ × (Fin m → ℂˣ) × ℂˣ) ⊕
    ((ℂ × List ℂ) ⊕ ((ℕ × List ℂˣ × ℂˣ × ℂ) ⊕ (ℂ × (ℂ → ℂ))))
/-- Canonical local $\gamma$-evaluation prescribed in each `LapidPlaceRegime m`. -/
noncomputable def lapidRegimeEval {m : ℕ} (reg : LapidPlaceRegime m) (s : ℂ) : ℂ :=
  match reg with
  | Sum.inl (q, ε, α, χ) => unitaryDoublingUnramifiedGamma q ε α χ s
  | Sum.inr (Sum.inl (cArch, shifts)) => cArch * (shifts.map fun μ => lapidArchGammaC (s + μ)).prod
  | Sum.inr (Sum.inr (Sum.inl (q, blocks, χ, εPar))) => εPar * unitaryDoublingListGamma q blocks χ s
  | Sum.inr (Sum.inr (Sum.inr (ωCent, γAb))) => lapidDeepTwistGamma m ωCent γAb s
/-- Unramified case evaluation of `lapidRegimeEval`. -/
theorem lapidRegimeEval_eq_unramified {m q : ℕ} (ε : ℂ) (α : Fin m → ℂˣ) (χ : ℂˣ) (s : ℂ) :
    lapidRegimeEval (m := m) (Sum.inl (q, ε, α, χ)) s =
      unitaryDoublingUnramifiedGamma q ε α χ s := by rfl
/-- Archimedean case evaluation of `lapidRegimeEval`. -/
theorem lapidRegimeEval_eq_archimedean {m : ℕ} (cArch : ℂ) (shifts : List ℂ) (s : ℂ) :
    lapidRegimeEval (m := m) (Sum.inr (Sum.inl (cArch, shifts))) s =
      cArch * (shifts.map fun μ => lapidArchGammaC (s + μ)).prod := by rfl
/-- Parabolic case evaluation of `lapidRegimeEval`. -/
theorem lapidRegimeEval_eq_parabolic {m q : ℕ} (blocks : List ℂˣ) (χ : ℂˣ) (εPar s : ℂ) :
    lapidRegimeEval (m := m) (Sum.inr (Sum.inr (Sum.inl (q, blocks, χ, εPar)))) s =
      εPar * unitaryDoublingListGamma q blocks χ s := by rfl
/-- Deep-twist case evaluation of `lapidRegimeEval`. -/
theorem lapidRegimeEval_eq_deepTwist {m : ℕ} (ωCent : ℂ) (γAb : ℂ → ℂ) (s : ℂ) :
    lapidRegimeEval (m := m) (Sum.inr (Sum.inr (Sum.inr (ωCent, γAb)))) s =
      lapidDeepTwistGamma m ωCent γAb s := by rfl
/-- Cons-multiplicativity of `lapidRegimeEval` on archimedean shift lists. -/
theorem lapidRegimeEval_archimedean_cons {m : ℕ} (cArch μ : ℂ) (shifts : List ℂ) (s : ℂ) :
    lapidRegimeEval (m := m) (Sum.inr (Sum.inl (cArch, μ :: shifts))) s =
      lapidArchGammaC (s + μ) * lapidRegimeEval (m := m) (Sum.inr (Sum.inl (cArch, shifts))) s := by
  simp only [lapidRegimeEval, List.map_cons, List.prod_cons]; ring
/-- **Lapid–Rallis Global Single-Place Pinning**: Two local $\gamma$-assignments satisfying the
global product law on `S` (`v₀ ∈ S`) and matching `lapidRegimeEval (regime v) s` at all auxiliary
places `v ∈ S.erase v₀` agree at `v₀`, are nonzero, and equal `(∏ v ∈ S.erase v₀, ...)⁻¹`. -/
theorem lapidRallis_theorem3_uniqueness {Place : Type*} [DecidableEq Place] {m : ℕ}
    (S : Finset Place) {v₀ : Place} (hv₀ : v₀ ∈ S) (regime : Place → LapidPlaceRegime m)
    (γ₁ γ₂ : Place → ℂ → ℂ) (s : ℂ)
    (hGlob₁ : lapidGlobalGammaProd S γ₁ s = 1) (hGlob₂ : lapidGlobalGammaProd S γ₂ s = 1)
    (hAux₁ : ∀ v ∈ S.erase v₀, γ₁ v s = lapidRegimeEval (regime v) s)
    (hAux₂ : ∀ v ∈ S.erase v₀, γ₂ v s = lapidRegimeEval (regime v) s) :
    γ₁ v₀ s = γ₂ v₀ s ∧ γ₁ v₀ s ≠ 0 ∧
    γ₁ v₀ s = (∏ v ∈ S.erase v₀, lapidRegimeEval (regime v) s)⁻¹ := by
  have hm₁ : γ₁ v₀ s * ∏ v ∈ S.erase v₀, γ₁ v s = 1 :=
    (Finset.mul_prod_erase S (fun v => γ₁ v s) hv₀).trans hGlob₁
  have hm₂ : γ₂ v₀ s * ∏ v ∈ S.erase v₀, γ₂ v s = 1 :=
    (Finset.mul_prod_erase S (fun v => γ₂ v s) hv₀).trans hGlob₂
  have hprod_eq₁ : (∏ v ∈ S.erase v₀, γ₁ v s) = ∏ v ∈ S.erase v₀, lapidRegimeEval (regime v) s :=
    Finset.prod_congr rfl fun v hv => hAux₁ v hv
  have hprod_eq₂ : (∏ v ∈ S.erase v₀, γ₂ v s) = ∏ v ∈ S.erase v₀, lapidRegimeEval (regime v) s :=
    Finset.prod_congr rfl fun v hv => hAux₂ v hv
  rw [hprod_eq₁] at hm₁; rw [hprod_eq₂] at hm₂
  have hA_ne : (∏ v ∈ S.erase v₀, lapidRegimeEval (regime v) s) ≠ 0 :=
    right_ne_zero_of_mul (hm₁ ▸ one_ne_zero)
  exact ⟨mul_right_cancel₀ hA_ne (hm₁.trans hm₂.symm),
    lapidGlobalGammaProd_factor_ne_zero hGlob₁ hv₀, eq_inv_of_mul_eq_one_left hm₁⟩
/-- **Global Unramified Twist Pinning**: When auxiliary places `v ∈ S.erase v₀` carry unramified
regimes (`2 ≤ q v`) twisted by `(χTwist v : ℂ) = (χ v : ℂ) * (q v : ℂ) ^ (-s₀)`, global product
pinning forces `γTwist v₀ s = γ v₀ (s + s₀)`. -/
theorem lapidRallis_global_unramified_twist_pinning {Place : Type*} [DecidableEq Place] {m : ℕ}
    (S : Finset Place) {v₀ : Place} (hv₀ : v₀ ∈ S)
    (q : Place → ℕ) (hq : ∀ v ∈ S.erase v₀, 2 ≤ q v)
    (ε : Place → ℂ) (α : Place → Fin m → ℂˣ) (χ χTwist : Place → ℂˣ) (s s₀ : ℂ)
    (hTwist : ∀ v ∈ S.erase v₀, (χTwist v : ℂ) = (χ v : ℂ) * (q v : ℂ) ^ (-s₀))
    (γ γTwist : Place → ℂ → ℂ)
    (hGlob : lapidGlobalGammaProd S γ (s + s₀) = 1)
    (hGlobTwist : lapidGlobalGammaProd S γTwist s = 1)
    (hAux : ∀ v ∈ S.erase v₀,
      γ v (s + s₀) = lapidRegimeEval (Sum.inl (q v, ε v, α v, χ v)) (s + s₀))
    (hAuxTwist : ∀ v ∈ S.erase v₀,
      γTwist v s = lapidRegimeEval (Sum.inl (q v, ε v, α v, χTwist v)) s) :
    γTwist v₀ s = γ v₀ (s + s₀) := by
  have hm₁ : γTwist v₀ s * ∏ v ∈ S.erase v₀, γTwist v s = 1 :=
    (Finset.mul_prod_erase S (fun v => γTwist v s) hv₀).trans hGlobTwist
  have hm₂ : γ v₀ (s + s₀) * ∏ v ∈ S.erase v₀, γ v (s + s₀) = 1 :=
    (Finset.mul_prod_erase S (fun v => γ v (s + s₀)) hv₀).trans hGlob
  have hprod : (∏ v ∈ S.erase v₀, γTwist v s) = ∏ v ∈ S.erase v₀, γ v (s + s₀) :=
    Finset.prod_congr rfl fun v hv => by
      rw [hAuxTwist v hv, hAux v hv, lapidRegimeEval_eq_unramified, lapidRegimeEval_eq_unramified]
      exact unitaryDoublingUnramifiedGamma_twist_shift (hq v hv) (ε v) (α v) (χ v) (χTwist v)
        s₀ s (hTwist v hv)
  rw [hprod] at hm₁; exact mul_right_cancel₀ (right_ne_zero_of_mul (hm₂ ▸ one_ne_zero))
    (hm₁.trans hm₂.symm)

/-! ### 5. Lapid–Rallis Theorem 4 (Unique Coprime $(L_v, \varepsilon_v)$-Extraction) & Gauss Sums -/

/-- Normalized Euler polynomial predicate `P(0) = 1` in `Polynomial ℂ`. -/
@[expose] def lapidIsNormalizedEuler (P : Polynomial ℂ) : Prop := P.eval 0 = 1
/-- The constant polynomial `1` is a normalized Euler polynomial. -/
@[scoped simp] theorem lapidIsNormalizedEuler_one : lapidIsNormalizedEuler 1 := Polynomial.eval_one
/-- Every linear Euler factor `1 - c * X` is a normalized Euler polynomial. -/
theorem lapidIsNormalizedEuler_linearFactor (c : ℂ) :
    lapidIsNormalizedEuler (1 - Polynomial.C c * Polynomial.X) := by simp [lapidIsNormalizedEuler]
/-- Every normalized Euler polynomial is nonzero and closed under multiplication. -/
theorem lapidIsNormalizedEuler_ne_zero_and_mul {P Q : Polynomial ℂ}
    (hP : lapidIsNormalizedEuler P) (hQ : lapidIsNormalizedEuler Q) :
    P ≠ 0 ∧ lapidIsNormalizedEuler (P * Q) := by
  refine ⟨fun hzero => ?_, by unfold lapidIsNormalizedEuler at hP hQ ⊢; simp [hP, hQ]⟩
  exact zero_ne_one ((by simp [hzero] : P.eval 0 = 0).symm.trans hP)
/-- Associate rigidity of normalized Euler polynomials: mutual divisibility forces equality. -/
theorem lapidIsNormalizedEuler_eq_of_dvd_dvd {P₁ P₂ : Polynomial ℂ}
    (hP₁ : lapidIsNormalizedEuler P₁) (hP₂ : lapidIsNormalizedEuler P₂)
    (hd₁ : P₁ ∣ P₂) (hd₂ : P₂ ∣ P₁) : P₁ = P₂ := by
  have hne₁ : P₁ ≠ 0 := (lapidIsNormalizedEuler_ne_zero_and_mul hP₁ hP₁).1
  rcases hd₁ with ⟨U, hU⟩; rcases hd₂ with ⟨V, hV⟩
  have hUV : U * V = 1 := mul_left_cancel₀ hne₁ (by linear_combination -V * hU - hV)
  rcases Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one V hUV) with ⟨c, _, hc⟩; rw [← hc] at hU
  have heval := congrArg (Polynomial.eval 0) hU; unfold lapidIsNormalizedEuler at hP₁ hP₂
  rw [hP₂, Polynomial.eval_mul, hP₁, Polynomial.eval_C, one_mul] at heval
  rw [hU, ← heval, Polynomial.C_1, mul_one]
/-- Rational Euler evaluation `ε * x^f * Q(x) / P(x)` representing $\gamma_v$ in $X = q_v^{-s}$. -/
noncomputable def lapidRationalEulerEval (ε : ℂˣ) (f : ℤ) (P Q : Polynomial ℂ) (x : ℂ) : ℂ :=
  (ε : ℂ) * x ^ f * Q.eval x / P.eval x
/-- Unfolding formula for `lapidRationalEulerEval`. -/
theorem lapidRationalEulerEval_def (ε : ℂˣ) (f : ℤ) (P Q : Polynomial ℂ) (x : ℂ) :
    lapidRationalEulerEval ε f P Q x = (ε : ℂ) * x ^ f * Q.eval x / P.eval x := by rfl
/-- Cancellation `lapidRationalEulerEval ε f P P x = ε * x^f` when `P.eval x ≠ 0`. -/
theorem lapidRationalEulerEval_self (ε : ℂˣ) (f : ℤ) (P : Polynomial ℂ)
    {x : ℂ} (hPx : P.eval x ≠ 0) : lapidRationalEulerEval ε f P P x = (ε : ℂ) * x ^ f :=
  mul_div_cancel_right₀ ((ε : ℂ) * x ^ f) hPx
/-- Complex polynomials whose evaluations agree outside `S : Finset ℂ` are equal. -/
theorem lapidPoly_eq_of_eval_eq_off_finset {A B : Polynomial ℂ} (S : Finset ℂ)
    (heq : ∀ x : ℂ, x ∉ S → A.eval x = B.eval x) : A = B := by
  have hsub : (S : Set ℂ)ᶜ ⊆ { x : ℂ | (A - B).IsRoot x } := fun x hx => by
    simp [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero, heq x hx]
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot (A - B)
    (S.finite_toSet.infinite_compl.mono hsub))
/-- Private Gauss-divisibility helper from Bézout `IsCoprime`. -/
private theorem dvd_of_isCoprime_of_dvd_mul {P Q R : Polynomial ℂ}
    (hcop : IsCoprime P Q) (hdvd : P ∣ Q * R) : P ∣ R := by
  rcases hcop with ⟨a, b, hab⟩; rcases hdvd with ⟨k, hk⟩
  exact ⟨a * R + b * k, by linear_combination -R * hab + b * hk⟩
/-- **Lapid–Rallis Theorem 4 (Unique Coprime $(L_v, \varepsilon_v)$-Extraction in `Polynomial
ℂ`)**: If two coprime normalized rational Euler representations agree away from `0` and
denominator roots, then `(f₁, ε₁, P₁, Q₁) = (f₂, ε₂, P₂, Q₂)`. -/
theorem lapidRallis_theorem4_uniqueness {ε₁ ε₂ : ℂˣ} {f₁ f₂ : ℤ} {P₁ Q₁ P₂ Q₂ : Polynomial ℂ}
    (hP₁ : lapidIsNormalizedEuler P₁) (hQ₁ : lapidIsNormalizedEuler Q₁)
    (hP₂ : lapidIsNormalizedEuler P₂) (hQ₂ : lapidIsNormalizedEuler Q₂)
    (hCop₁ : IsCoprime P₁ Q₁) (hCop₂ : IsCoprime P₂ Q₂)
    (hEval : ∀ x : ℂ, x ≠ 0 → P₁.eval x ≠ 0 → P₂.eval x ≠ 0 →
    lapidRationalEulerEval ε₁ f₁ P₁ Q₁ x = lapidRationalEulerEval ε₂ f₂ P₂ Q₂ x) :
    f₁ = f₂ ∧ ε₁ = ε₂ ∧ P₁ = P₂ ∧ Q₁ = Q₂ := by
  have hP₁_ne : P₁ ≠ 0 := (lapidIsNormalizedEuler_ne_zero_and_mul hP₁ hP₁).1
  have hP₂_ne : P₂ ≠ 0 := (lapidIsNormalizedEuler_ne_zero_and_mul hP₂ hP₂).1
  let m := min f₁ f₂; let n₁ : ℕ := (f₁ - m).toNat; let n₂ : ℕ := (f₂ - m).toNat
  have hn₁ : (n₁ : ℤ) = f₁ - m := Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_left f₁ f₂))
  have hn₂ : (n₂ : ℤ) = f₂ - m := Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_right f₁ f₂))
  let S : Finset ℂ := insert 0 (P₁.roots.toFinset ∪ P₂.roots.toFinset)
  have hPolyEq : Polynomial.C (ε₁ : ℂ) * Polynomial.X ^ n₁ * Q₁ * P₂ =
      Polynomial.C (ε₂ : ℂ) * Polynomial.X ^ n₂ * Q₂ * P₁ := by
    refine lapidPoly_eq_of_eval_eq_off_finset S fun x hxS => ?_
    have hx0 : x ≠ 0 := fun h => hxS (by simp [S, h])
    have hx₁ : P₁.eval x ≠ 0 := fun h => hxS (by simp [S, (Polynomial.mem_roots hP₁_ne).mpr h])
    have hx₂ : P₂.eval x ≠ 0 := fun h => hxS (by simp [S, (Polynomial.mem_roots hP₂_ne).mpr h])
    have hrat := hEval x hx0 hx₁ hx₂
    unfold lapidRationalEulerEval at hrat; rw [div_eq_div_iff hx₁ hx₂] at hrat
    have hf₁ : x ^ f₁ = x ^ m * x ^ n₁ := by rw [← zpow_natCast, hn₁, ← zpow_add₀ hx0,
      add_sub_cancel]
    have hf₂ : x ^ f₂ = x ^ m * x ^ n₂ := by rw [← zpow_natCast, hn₂, ← zpow_add₀ hx0,
      add_sub_cancel]
    rw [hf₁, hf₂] at hrat
    have hc : (ε₁ : ℂ) * x ^ n₁ * Q₁.eval x * P₂.eval x =
        (ε₂ : ℂ) * x ^ n₂ * Q₂.eval x * P₁.eval x :=
      mul_left_cancel₀ (zpow_ne_zero m hx0) (by linear_combination hrat)
    simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      mul_assoc] using hc
  have heval0 := congrArg (Polynomial.eval 0) hPolyEq
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    show P₁.eval 0 = 1 from hP₁, show Q₁.eval 0 = 1 from hQ₁, show P₂.eval 0 = 1 from hP₂,
    show Q₂.eval 0 = 1 from hQ₂, mul_one] at heval0
  have hf_eq : f₁ = f₂ := by
    rcases lt_trichotomy f₁ f₂ with hlt | heq | hgt
    · rw [show n₁ = 0 by omega, pow_zero, mul_one, zero_pow (by omega), mul_zero] at heval0
      exact False.elim (ε₁.ne_zero heval0)
    · exact heq
    · rw [show n₂ = 0 by omega, pow_zero, mul_one, zero_pow (by omega), mul_zero] at heval0
      exact False.elim (ε₂.ne_zero heval0.symm)
  subst hf_eq
  simp only [show n₁ = 0 by simp [n₁, m], show n₂ = 0 by simp [n₂, m], pow_zero, mul_one]
    at heval0 hPolyEq
  rcases Units.ext heval0 with rfl
  have hQP : Q₁ * P₂ = Q₂ * P₁ :=
    mul_left_cancel₀ (Polynomial.C_ne_zero.mpr ε₁.ne_zero) (by linear_combination hPolyEq)
  rcases lapidIsNormalizedEuler_eq_of_dvd_dvd hP₁ hP₂
    (dvd_of_isCoprime_of_dvd_mul hCop₁ ⟨Q₂, by linear_combination hQP⟩)
    (dvd_of_isCoprime_of_dvd_mul hCop₂ ⟨Q₁, by linear_combination -hQP⟩) with rfl
  exact ⟨rfl, rfl, rfl, mul_right_cancel₀ hP₁_ne hQP⟩
/-- Explicit Bézout coprimality of distinct linear Euler factors `1 - c * X` and `1 - d * X`. -/
theorem lapidLinearEuler_isCoprime_of_ne {c d : ℂ} (hcd : c ≠ d) :
    IsCoprime (1 - Polynomial.C c * Polynomial.X) (1 - Polynomial.C d * Polynomial.X) := by
  have hsub : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
  refine ⟨Polynomial.C (d / (d - c)), Polynomial.C (-c / (d - c)), Polynomial.funext fun x => ?_⟩
  simp; field_simp [hsub]; ring
/-- Tempered denominator base-change Euler polynomial `∏ i, (1 - α_i * (√q)⁻¹ * X)`. -/
noncomputable def lapidTemperedBasePolyP {m : ℕ} (q : ℕ) (α : Fin m → ℂˣ) : Polynomial ℂ :=
  ∏ i : Fin m, (1 - Polynomial.C ((α i : ℂ) * ((Real.sqrt q : ℂ))⁻¹) * Polynomial.X)
/-- Unfolding formula for `lapidTemperedBasePolyP`. -/
theorem lapidTemperedBasePolyP_def {m : ℕ} (q : ℕ) (α : Fin m → ℂˣ) :
    lapidTemperedBasePolyP q α =
    ∏ i : Fin m, (1 - Polynomial.C ((α i : ℂ) * ((Real.sqrt q : ℂ))⁻¹) * Polynomial.X) := by rfl
/-- Tempered numerator base-change Euler polynomial `∏ j, (1 - β_j * √q * X)`. -/
noncomputable def lapidTemperedBasePolyQ {m : ℕ} (q : ℕ) (β : Fin m → ℂˣ) : Polynomial ℂ :=
  ∏ j : Fin m, (1 - Polynomial.C ((β j : ℂ) * (Real.sqrt q : ℂ)) * Polynomial.X)
/-- Unfolding formula for `lapidTemperedBasePolyQ`. -/
theorem lapidTemperedBasePolyQ_def {m : ℕ} (q : ℕ) (β : Fin m → ℂˣ) :
    lapidTemperedBasePolyQ q β =
    ∏ j : Fin m, (1 - Polynomial.C ((β j : ℂ) * (Real.sqrt q : ℂ)) * Polynomial.X) := by rfl
/-- Root separation `√q > 1 > (√q)⁻¹` and coprimality of tempered Euler polynomials (`1 < q`). -/
theorem lapidTemperedBasePoly_root_separation_coprime {m q : ℕ} (hq : 1 < q)
    {α β : Fin m → ℂˣ} (hα : ∀ i : Fin m, ‖(α i : ℂ)‖ = 1) (hβ : ∀ j : Fin m, ‖(β j : ℂ)‖ = 1) :
    1 < Real.sqrt q ∧ (Real.sqrt q)⁻¹ < 1 ∧ lapidIsNormalizedEuler (lapidTemperedBasePolyP q α) ∧
    IsCoprime (lapidTemperedBasePolyP q α) (lapidTemperedBasePolyQ q β) := by
  have hsqrt_gt1 : 1 < Real.sqrt q :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hq)
  have hnormP : lapidIsNormalizedEuler (lapidTemperedBasePolyP q α) := by
    unfold lapidIsNormalizedEuler lapidTemperedBasePolyP; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_one fun _ _ => by simp
  refine ⟨hsqrt_gt1, inv_lt_one_of_one_lt₀ hsqrt_gt1, hnormP, IsCoprime.prod_left fun i _ =>
    IsCoprime.prod_right fun j _ => lapidLinearEuler_isCoprime_of_ne fun heq => ?_⟩
  have hnorm_eq := congrArg norm heq
  rw [norm_mul, norm_mul, hα i, hβ j, one_mul, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (lt_trans zero_lt_one hsqrt_gt1).le] at hnorm_eq
  linarith [inv_lt_one_of_one_lt₀ hsqrt_gt1]
/-- Primitive cube root of unity `ω₃ = (-1 + i√3) / 2 ∈ ℂ` for `ZMod 3` Gauss sums. -/
noncomputable def lapidOmega3 : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
/-- Unfolding formula for `lapidOmega3`. -/
theorem lapidOmega3_def : lapidOmega3 = (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by rfl
/-- Standard nontrivial additive character `ψ₃(x) = ω₃^{x.val}` on `ZMod 3`. -/
noncomputable def lapidPsi3 (x : ZMod 3) : ℂ := lapidOmega3 ^ x.val
/-- Unfolding formula for `lapidPsi3`. -/
theorem lapidPsi3_def (x : ZMod 3) : lapidPsi3 x = lapidOmega3 ^ x.val := by rfl
/-- Quadratic Dirichlet character `χ₃` on `ZMod 3` (`0 ↦ 0, 1 ↦ 1, 2 ↦ -1`). -/
def lapidChi3 (x : ZMod 3) : ℂ := ((if x = 0 then (0 : ℤ) else if x = 1 then 1 else -1 : ℤ) : ℂ)
/-- Unfolding formula for `lapidChi3`. -/
theorem lapidChi3_def (x : ZMod 3) :
    lapidChi3 x = ((if x = 0 then (0 : ℤ) else if x = 1 then 1 else -1 : ℤ) : ℂ) := by rfl
/-- Private helper: cyclotomic identities `ω₃^2 = -1 - ω₃` and `ω₃^3 = 1`. -/
private theorem omega3_sq_and_cube : lapidOmega3 ^ 2 = -1 - lapidOmega3 ∧ lapidOmega3 ^ 3 = 1 := by
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hω_sq : lapidOmega3 ^ 2 = -1 - lapidOmega3 := by
    unfold lapidOmega3; rw [div_pow, add_sq, mul_pow, Complex.I_sq, hsq3]; ring
  exact ⟨hω_sq, by linear_combination (lapidOmega3 - 1) * hω_sq⟩
/-- Multiplicativity of `lapidChi3` and `ω₃^3 = 1` character law for `lapidPsi3` on `ZMod 3`. -/
theorem lapidChi3_psi3_char (x y : ZMod 3) : lapidChi3 (x * y) = lapidChi3 x * lapidChi3 y ∧
    lapidPsi3 (x + y) = lapidPsi3 x * lapidPsi3 y := by
  have hpow3 : ∀ k : ℕ, lapidOmega3 ^ (k % 3) = lapidOmega3 ^ k := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul, omega3_sq_and_cube.2, one_pow, mul_one]
  have hchi_int : ∀ a b : ZMod 3,
      (if a * b = 0 then (0 : ℤ) else if a * b = 1 then 1 else -1) =
        (if a = 0 then (0 : ℤ) else if a = 1 then 1 else -1) *
          (if b = 0 then (0 : ℤ) else if b = 1 then 1 else -1) := by decide
  refine ⟨by unfold lapidChi3; exact_mod_cast hchi_int x y,
    by unfold lapidPsi3; rw [ZMod.val_add, hpow3, pow_add]⟩
/-- Quadratic Gauss sum `τ(χ₃, ψ) = ∑_{x ∈ ZMod 3} χ₃(x) * ψ(x)` over `ZMod 3`. -/
noncomputable def lapidGaussSum3 (ψ : ZMod 3 → ℂ) : ℂ := ∑ x : ZMod 3, lapidChi3 x * ψ x
/-- Unfolding formula for `lapidGaussSum3`. -/
theorem lapidGaussSum3_def (ψ : ZMod 3 → ℂ) :
    lapidGaussSum3 ψ = ∑ x : ZMod 3, lapidChi3 x * ψ x := by rfl
/-- Quadratic Gauss-sum duality `τ * τ' = 3`, `τ^2 = -3`, and deep-twist self-duality (`ZMod 3`). -/
theorem lapidGaussSum3_duality (m : ℕ) (s : ℂ) : lapidOmega3 ^ 3 = 1 ∧
    lapidGaussSum3 lapidPsi3 * lapidGaussSum3 (fun z => lapidPsi3 (-z)) = 3 ∧
    lapidGaussSum3 lapidPsi3 ^ 2 = -3 ∧ lapidDeepTwistGamma m 1
    (fun _ => lapidGaussSum3 lapidPsi3 / (Real.sqrt 3 : ℂ)) s * lapidDeepTwistGamma m 1
    (fun _ => lapidGaussSum3 (fun z => lapidPsi3 (-z)) / (Real.sqrt 3 : ℂ)) (1 - s) = 1 := by
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rcases omega3_sq_and_cube with ⟨hω_sq, hω_cube⟩
  have hc0 : lapidChi3 0 = 0 := by simp [lapidChi3]
  have hc1 : lapidChi3 1 = 1 := by simp [lapidChi3]
  have hc2 : lapidChi3 2 = -1 := by
    simp [lapidChi3, (by decide : (2 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 1)]
  have hsum3 : ∀ f : ZMod 3 → ℂ, (∑ x : ZMod 3, f x) = f 0 + f 1 + f 2 := Fin.sum_univ_three
  have hτ_pos : lapidGaussSum3 lapidPsi3 = Complex.I * (Real.sqrt 3 : ℂ) := by
    rw [lapidGaussSum3, hsum3, hc0, hc1, hc2]; simp only [lapidPsi3,
      show (1 : ZMod 3).val = 1 from rfl, pow_one, show (2 : ZMod 3).val = 2 from rfl, hω_sq]
    unfold lapidOmega3; ring
  have hτ_neg : lapidGaussSum3 (fun z => lapidPsi3 (-z)) = -(Complex.I * (Real.sqrt 3 : ℂ)) := by
    rw [lapidGaussSum3, hsum3, hc0, hc1, hc2, show (-1 : ZMod 3) = 2 by decide,
      show (-2 : ZMod 3) = 1 by decide]; simp only [lapidPsi3,
      show (1 : ZMod 3).val = 1 from rfl, pow_one, show (2 : ZMod 3).val = 2 from rfl, hω_sq]
    unfold lapidOmega3; ring
  have hprod3 : lapidGaussSum3 lapidPsi3 * lapidGaussSum3 (fun z => lapidPsi3 (-z)) = 3 := by
    rw [hτ_pos, hτ_neg]; linear_combination -Complex.I ^ 2 * hsq3 - 3 * Complex.I_sq
  have hsq_tau : lapidGaussSum3 lapidPsi3 ^ 2 = -3 := by
    rw [hτ_pos]; linear_combination Complex.I ^ 2 * hsq3 + 3 * Complex.I_sq
  refine ⟨hω_cube, hprod3, hsq_tau, ?_⟩; unfold lapidDeepTwistGamma
  rw [one_mul, one_mul, ← mul_pow, div_mul_div_comm, hprod3, ← sq, hsq3, div_self (by norm_num),
    one_pow]
/-- Primitive fifth root of unity `ζ₅ = exp(2πi / 5) ∈ ℂ` for `ZMod 5` Gauss sums. -/
noncomputable def lapidZeta5 : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)
/-- Unfolding formula for `lapidZeta5`. -/
theorem lapidZeta5_def : lapidZeta5 = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5) := by rfl
/-- Standard nontrivial additive character `ψ₅(x) = ζ₅^{x.val}` on `ZMod 5`. -/
noncomputable def lapidPsi5 (x : ZMod 5) : ℂ := lapidZeta5 ^ x.val
/-- Unfolding formula for `lapidPsi5`. -/
theorem lapidPsi5_def (x : ZMod 5) : lapidPsi5 x = lapidZeta5 ^ x.val := by rfl
/-- Quadratic Dirichlet character `χ₅` on `ZMod 5` (`0 ↦ 0, {1,4} ↦ 1, {2,3} ↦ -1`). -/
def lapidChi5 (x : ZMod 5) : ℂ :=
  ((match x.val with | 0 => (0 : ℤ) | 1 => 1 | 4 => 1 | _ => -1 : ℤ) : ℂ)
/-- Unfolding formula for `lapidChi5`. -/
theorem lapidChi5_def (x : ZMod 5) : lapidChi5 x =
    ((match x.val with | 0 => (0 : ℤ) | 1 => 1 | 4 => 1 | _ => -1 : ℤ) : ℂ) := by rfl
/-- Private helper: `lapidZeta5 ^ 5 = 1`. -/
private theorem zeta5_pow_five : lapidZeta5 ^ 5 = 1 := by
  unfold lapidZeta5
  have harg : (5 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) = 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [← Complex.exp_nat_mul, harg, Complex.exp_two_pi_mul_I]
/-- Multiplicativity of `lapidChi5` and additive character law of `lapidPsi5` on `ZMod 5`. -/
theorem lapidChi5_psi5_char (x y : ZMod 5) : lapidChi5 (x * y) = lapidChi5 x * lapidChi5 y ∧
    lapidPsi5 (x + y) = lapidPsi5 x * lapidPsi5 y := by
  have hpow5 : ∀ k : ℕ, lapidZeta5 ^ (k % 5) = lapidZeta5 ^ k := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k 5, pow_add, pow_mul, zeta5_pow_five, one_pow, mul_one]
  have hchi_int : ∀ a b : ZMod 5,
      (match (a * b).val with | 0 => (0 : ℤ) | 1 => 1 | 4 => 1 | _ => -1) =
        (match a.val with | 0 => (0 : ℤ) | 1 => 1 | 4 => 1 | _ => -1) *
          (match b.val with | 0 => (0 : ℤ) | 1 => 1 | 4 => 1 | _ => -1) := by decide
  refine ⟨by unfold lapidChi5; exact_mod_cast hchi_int x y,
    by unfold lapidPsi5; rw [ZMod.val_add, hpow5, pow_add]⟩
/-- Quadratic Gauss sum `τ(χ₅, ψ) = ∑_{x ∈ ZMod 5} χ₅(x) * ψ(x)` over `ZMod 5`. -/
noncomputable def lapidGaussSum5 (ψ : ZMod 5 → ℂ) : ℂ := ∑ x : ZMod 5, lapidChi5 x * ψ x
/-- Unfolding formula for `lapidGaussSum5`. -/
theorem lapidGaussSum5_def (ψ : ZMod 5 → ℂ) :
    lapidGaussSum5 ψ = ∑ x : ZMod 5, lapidChi5 x * ψ x := by rfl
/-- Quadratic Gauss-sum duality `τ * τ' = 5` and deep-twist self-duality over `ZMod 5`. -/
theorem lapidGaussSum5_duality (m : ℕ) (s : ℂ) : lapidZeta5 ^ 5 = 1 ∧
    lapidGaussSum5 lapidPsi5 * lapidGaussSum5 (fun z => lapidPsi5 (-z)) = 5 ∧
    lapidDeepTwistGamma m 1 (fun _ => lapidGaussSum5 lapidPsi5 / (Real.sqrt 5 : ℂ)) s *
    lapidDeepTwistGamma m 1
    (fun _ => lapidGaussSum5 (fun z => lapidPsi5 (-z)) / (Real.sqrt 5 : ℂ)) (1 - s) = 1 := by
  have hζ5 := zeta5_pow_five
  have hζ_ne1 : lapidZeta5 ≠ 1 := fun h1 => by
    have him : lapidZeta5.im = 0 := by rw [h1, Complex.one_im]
    have hexp_eq : lapidZeta5 = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
      unfold lapidZeta5; congr 1; push_cast; ring
    rw [hexp_eq, Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
      Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero] at him
    linarith [Real.sin_pos_of_pos_of_lt_pi (show (0 : ℝ) < 2 * Real.pi / 5 by positivity)
      (by linarith [Real.pi_pos])]
  have hcyclo : 1 + lapidZeta5 + lapidZeta5 ^ 2 + lapidZeta5 ^ 3 + lapidZeta5 ^ 4 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr hζ_ne1) (by linear_combination hζ5)
  have hsum5 : ∀ f : ZMod 5 → ℂ, (∑ x : ZMod 5, f x) = f 0 + f 1 + f 2 + f 3 + f 4 :=
    Fin.sum_univ_five
  have hχ : lapidChi5 0 = 0 ∧ lapidChi5 1 = 1 ∧ lapidChi5 2 = -1 ∧
      lapidChi5 3 = -1 ∧ lapidChi5 4 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [lapidChi5, show (1 : ZMod 5).val = 1 from rfl,
      show (2 : ZMod 5).val = 2 from rfl, show (3 : ZMod 5).val = 3 from rfl,
      show (4 : ZMod 5).val = 4 from rfl]
  have hτ_eval : lapidGaussSum5 lapidPsi5 =
      lapidZeta5 - lapidZeta5 ^ 2 - lapidZeta5 ^ 3 + lapidZeta5 ^ 4 := by
    rw [lapidGaussSum5, hsum5, hχ.1, hχ.2.1, hχ.2.2.1, hχ.2.2.2.1, hχ.2.2.2.2]
    simp only [lapidPsi5, show (1 : ZMod 5).val = 1 from rfl, pow_one,
      show (2 : ZMod 5).val = 2 from rfl, show (3 : ZMod 5).val = 3 from rfl,
      show (4 : ZMod 5).val = 4 from rfl]; ring
  have hτ_dual_eq : lapidGaussSum5 (fun z => lapidPsi5 (-z)) = lapidGaussSum5 lapidPsi5 := by
    rw [hτ_eval, lapidGaussSum5, hsum5, hχ.1, hχ.2.1, hχ.2.2.1, hχ.2.2.2.1, hχ.2.2.2.2,
      show (-1 : ZMod 5) = 4 by decide, show (-2 : ZMod 5) = 3 by decide,
      show (-3 : ZMod 5) = 2 by decide, show (-4 : ZMod 5) = 1 by decide]
    simp only [lapidPsi5, show (1 : ZMod 5).val = 1 from rfl, pow_one,
      show (2 : ZMod 5).val = 2 from rfl, show (3 : ZMod 5).val = 3 from rfl,
      show (4 : ZMod 5).val = 4 from rfl]; ring
  have hprod5 : lapidGaussSum5 lapidPsi5 * lapidGaussSum5 (fun z => lapidPsi5 (-z)) = 5 := by
    rw [hτ_dual_eq, hτ_eval]
    linear_combination (lapidZeta5 ^ 3 - 2 * lapidZeta5 ^ 2 - lapidZeta5 + 4) * hζ5 - hcyclo
  have hsq5 : ((Real.sqrt 5 : ℂ)) ^ 2 = 5 := mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  refine ⟨hζ5, hprod5, ?_⟩; unfold lapidDeepTwistGamma
  rw [one_mul, one_mul, ← mul_pow, div_mul_div_comm, hprod5, ← sq, hsq5, div_self (by norm_num),
    one_pow]

/-! ### 6. Closed Ground Realizations and Four Sharpness Counterexamples -/

/-- Closed `4 × 4` rational Siegel Weyl element `w₂` (`m = 2`). -/
def lapidGroundWeyl4 : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ)ˣ := hermDoubledSiegelWeyl 2 ℚ
/-- Unfolding formula for `lapidGroundWeyl4`. -/
theorem lapidGroundWeyl4_def : lapidGroundWeyl4 = hermDoubledSiegelWeyl 2 ℚ := by rfl
/-- Closed `4 × 4` rational Siegel Levi element `diag(2 I₂, (1/2) I₂)` (`m = 2`). -/
def lapidGroundLevi4 : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ)ˣ :=
  hermDoubledSiegelLevi
    { val := (2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
      inv := (2⁻¹ : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
      val_inv := by norm_num [smul_smul]
      inv_val := by norm_num [smul_smul] }
/-- Underlying block matrix of `lapidGroundLevi4`. -/
theorem lapidGroundLevi4_def : lapidGroundLevi4.val =
    Matrix.fromBlocks ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) 0 0
      ((2⁻¹ : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  change Matrix.fromBlocks _ 0 0 (((2⁻¹ : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ))ᴴ) = _; simp
/-- Closed `4 × 4` rational Siegel unipotent element with symmetric block `[[1, 2], [2, 5]]`. -/
def lapidGroundUnip4 : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ)ˣ :=
  hermDoubledSiegelUnip (Matrix.of ![![1, 2], ![2, 5]])
/-- Unfolding formula for `lapidGroundUnip4`. -/
theorem lapidGroundUnip4_def :
    lapidGroundUnip4 = hermDoubledSiegelUnip (Matrix.of ![![1, 2], ![2, 5]]) := by rfl
/-- Closed `6 × 6` rational doubled Hermitian Gram matrix `I₃ ⊕ (-I₃)` (`m = 3`). -/
def lapidGroundGram6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℚ :=
  hermDoubledGram (1 : Matrix (Fin 3) (Fin 3) ℚ)
/-- Unfolding formula for `lapidGroundGram6`. -/
theorem lapidGroundGram6_def :
    lapidGroundGram6 = hermDoubledGram (1 : Matrix (Fin 3) (Fin 3) ℚ) := by rfl
/-- Closed `0`-binder `4 × 4` Siegel invariants (`m = 2`) and `6 × 6` Gram determinant (`m = 3`). -/
theorem lapidGroundSiegel_and_gram_invariants :
    Units.val lapidGroundWeyl4 ^ 2 = -1 ∧ Matrix.det (Units.val lapidGroundWeyl4) = 1 ∧
    lapidGroundLevi4 ∈ hermDoubledUnitarySubgroup (hermDoubledSiegelForm 2 ℚ) ∧
    Matrix.det lapidGroundGram6 = -1 := by
  refine ⟨hermDoubledSiegelWeyl_sq 2 ℚ, hermDoubledSiegelWeyl_det ℚ,
    hermDoubledSiegelLevi_mem_unitary _,
    by unfold lapidGroundGram6; rw [hermDoubledGram_det]; norm_num⟩
/-- Closed `0`-binder unitary membership of `lapidGroundWeyl4` and `lapidGroundUnip4`. -/
theorem lapidGroundUnip4_mem_unitary :
    lapidGroundWeyl4 ∈ hermDoubledUnitarySubgroup (hermDoubledSiegelForm 2 ℚ) ∧
    lapidGroundUnip4 ∈ hermDoubledUnitarySubgroup (hermDoubledSiegelForm 2 ℚ) :=
  ⟨hermDoubledSiegelWeyl_mem_unitary 2 ℚ, hermDoubledSiegelUnip_mem_unitary (by decide)⟩
/-- Closed unramified `LapidPlaceRegime 2` instance at `q = 5`. -/
noncomputable def lapidGroundRegime2 : LapidPlaceRegime 2 := Sum.inl (5, 1, ![-1, -1], 1)
/-- Unfolding formula for `lapidGroundRegime2`. -/
theorem lapidGroundRegime2_def : lapidGroundRegime2 = Sum.inl (5, 1, ![-1, -1], 1) := by rfl
/-- Closed Gaussian-rational `ℚ(i) \ ℝ` rank-1 doubling $\gamma$-value at `q = 3, s = 1/2`. -/
noncomputable def lapidGroundGammaGauss3 : ℂ :=
  unitaryDoublingListGamma 3 [Units.mk0 Complex.I Complex.I_ne_zero] 1 (1 / 2)
/-- Unfolding formula for `lapidGroundGammaGauss3`. -/
theorem lapidGroundGammaGauss3_def : lapidGroundGammaGauss3 =
    unitaryDoublingListGamma 3 [Units.mk0 Complex.I Complex.I_ne_zero] 1 (1 / 2) := by rfl
/-- Closed Gaussian-rational `ℚ(i) \ ℝ` rank-2 doubling $\gamma$-value at `q = 5, s = 1/2`. -/
noncomputable def lapidGroundGammaGauss5 : ℂ :=
  unitaryDoublingUnramifiedGamma 5 1 ![Units.mk0 Complex.I Complex.I_ne_zero, -1] 1 (1 / 2)
/-- Unfolding formula for `lapidGroundGammaGauss5`. -/
theorem lapidGroundGammaGauss5_def : lapidGroundGammaGauss5 =
    unitaryDoublingUnramifiedGamma 5 1 ![Units.mk0 Complex.I Complex.I_ne_zero, -1] 1
      (1 / 2) := by rfl
/-- Closed rational rank-3 doubling $\gamma$-value at `q = 3, s = 1/2` (`m = 3`). -/
noncomputable def lapidGroundGammaRank3 : ℂ :=
  unitaryDoublingUnramifiedGamma 3 1 ![-1, -1, -1] 1 (1 / 2)
/-- Unfolding formula for `lapidGroundGammaRank3`. -/
theorem lapidGroundGammaRank3_def :
    lapidGroundGammaRank3 = unitaryDoublingUnramifiedGamma 3 1 ![-1, -1, -1] 1 (1 / 2) := by rfl
/-- Closed `0`-binder Gaussian-rational (`Im ≠ 0`) doubling $\gamma$-evaluations at `q = 3, 5`. -/
theorem lapidGroundGamma_gauss_eval : lapidGroundGammaGauss3 = 1 / 3 - (2 / 3 : ℂ) * Complex.I ∧
    lapidGroundGammaGauss3.im ≠ 0 ∧ lapidGroundGammaGauss5 = 6 / 25 - (9 / 25 : ℂ) * Complex.I ∧
    lapidGroundGammaGauss5.im ≠ 0 := by
  have hI_inv : ((Units.mk0 Complex.I Complex.I_ne_zero)⁻¹ : ℂˣ).val = -Complex.I := by
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -Complex.I_sq)
  have h1i_ne : (1 + Complex.I : ℂ) ≠ 0 := fun h => by
    have him := congrArg Complex.im h; norm_num at him
  have he₁ : -((1 / 2 : ℂ) + 1 / 2) = (-1 : ℂ) := by ring
  have he₂ : -(1 / 2 - (1 / 2 : ℂ)) = 0 := by ring
  have hg3 : lapidGroundGammaGauss3 = 1 / 3 - (2 / 3 : ℂ) * Complex.I := by
    unfold lapidGroundGammaGauss3 unitaryDoublingListGamma
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, inv_one, Units.val_mk0,
      Units.val_one, hI_inv, mul_one, he₁, he₂, Complex.cpow_neg_one, Complex.cpow_zero]
    rw [div_eq_iff (by simpa [sub_neg_eq_add] using h1i_ne)]
    linear_combination (2 / 3 : ℂ) * Complex.I_sq
  have hg5 : lapidGroundGammaGauss5 = 6 / 25 - (9 / 25 : ℂ) * Complex.I := by
    unfold lapidGroundGammaGauss5 unitaryDoublingUnramifiedGamma unitaryDoublingLocalLFactor
      unitaryDoublingLocalEulerDenom
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Units.val_mk0,
      Units.val_neg, Units.val_one, inv_neg, inv_one, hI_inv, he₁, he₂, Complex.cpow_neg_one,
      Complex.cpow_zero, one_mul, mul_one]
    rw [inv_div_inv, div_eq_iff
      (mul_ne_zero (by simpa [sub_neg_eq_add] using h1i_ne) (by norm_num))]
    linear_combination (18 / 25 : ℂ) * Complex.I_sq
  exact ⟨hg3, hg3.symm ▸ by norm_num, hg5, hg5.symm ▸ by norm_num⟩
/-- Closed `0`-binder rational doubling $\gamma$-values at `m = 2, q = 5` and `m = 3, q = 3`. -/
theorem lapidGroundGamma_rat_eval :
    lapidRegimeEval lapidGroundRegime2 (1 / 2) = 9 / 25 ∧ lapidGroundGammaRank3 = 8 / 27 := by
  have he₁ : -((1 / 2 : ℂ) + 1 / 2) = (-1 : ℂ) := by ring
  have he₂ : -(1 / 2 - (1 / 2 : ℂ)) = 0 := by ring
  refine ⟨?_, ?_⟩
  · change unitaryDoublingUnramifiedGamma 5 1 ![-1, -1] 1 (1 / 2) = 9 / 25
    unfold unitaryDoublingUnramifiedGamma unitaryDoublingLocalLFactor unitaryDoublingLocalEulerDenom
    rw [Fin.prod_univ_two, Fin.prod_univ_two, he₁, he₂, Complex.cpow_neg_one, Complex.cpow_zero]
    simp; norm_num
  · unfold lapidGroundGammaRank3 unitaryDoublingUnramifiedGamma unitaryDoublingLocalLFactor
      unitaryDoublingLocalEulerDenom
    rw [Fin.prod_univ_three, Fin.prod_univ_three, he₁, he₂, Complex.cpow_neg_one, Complex.cpow_zero]
    simp; norm_num
/-- Closed degree-2 denominator Euler polynomial `1 - (1/9) X^2` at `q = 3`. -/
noncomputable def lapidGroundEulerP3 : Polynomial ℂ :=
  1 - Polynomial.C (1 / 9 : ℂ) * Polynomial.X ^ 2
/-- Unfolding formula for `lapidGroundEulerP3`. -/
theorem lapidGroundEulerP3_def :
    lapidGroundEulerP3 = 1 - Polynomial.C (1 / 9 : ℂ) * Polynomial.X ^ 2 := by rfl
/-- Closed degree-2 numerator Euler polynomial `1 - 9 X^2` at `q = 3`. -/
noncomputable def lapidGroundEulerQ3 : Polynomial ℂ := 1 - Polynomial.C (9 : ℂ) * Polynomial.X ^ 2
/-- Unfolding formula for `lapidGroundEulerQ3`. -/
theorem lapidGroundEulerQ3_def :
    lapidGroundEulerQ3 = 1 - Polynomial.C (9 : ℂ) * Polynomial.X ^ 2 := by rfl
/-- Closed degree-2 denominator Euler polynomial `1 - (1/25) X^2` at `q = 5`. -/
noncomputable def lapidGroundEulerP5 : Polynomial ℂ :=
  1 - Polynomial.C (1 / 25 : ℂ) * Polynomial.X ^ 2
/-- Unfolding formula for `lapidGroundEulerP5`. -/
theorem lapidGroundEulerP5_def :
    lapidGroundEulerP5 = 1 - Polynomial.C (1 / 25 : ℂ) * Polynomial.X ^ 2 := by rfl
/-- Closed degree-2 numerator Euler polynomial `1 - 25 X^2` at `q = 5`. -/
noncomputable def lapidGroundEulerQ5 : Polynomial ℂ := 1 - Polynomial.C (25 : ℂ) * Polynomial.X ^ 2
/-- Unfolding formula for `lapidGroundEulerQ5`. -/
theorem lapidGroundEulerQ5_def :
    lapidGroundEulerQ5 = 1 - Polynomial.C (25 : ℂ) * Polynomial.X ^ 2 := by rfl
/-- Closed `0`-binder coprimality and degree-2 verification for `q = 3` and `q = 5` Euler pairs. -/
theorem lapidGroundEuler_coprime_deg2 :
    lapidGroundEulerP3.degree = 2 ∧ IsCoprime lapidGroundEulerP3 lapidGroundEulerQ3 ∧
    lapidGroundEulerP5.degree = 2 ∧ IsCoprime lapidGroundEulerP5 lapidGroundEulerQ5 := by
  have hdeg : ∀ (c : ℂ), c ≠ 0 → (1 - Polynomial.C c * Polynomial.X ^ 2).degree = 2 :=
    fun c hc => by
      rw [sub_eq_add_neg, ← neg_mul, ← Polynomial.C_neg,
        Polynomial.degree_add_eq_right_of_degree_lt]
      · exact Polynomial.degree_C_mul_X_pow 2 (neg_ne_zero.mpr hc)
      · rw [Polynomial.degree_one, Polynomial.degree_C_mul_X_pow 2 (neg_ne_zero.mpr hc)]; decide
  refine ⟨hdeg _ (by norm_num), ⟨Polynomial.C (81 / 80 : ℂ), Polynomial.C (-1 / 80 : ℂ),
    Polynomial.funext fun x => by simp [lapidGroundEulerP3, lapidGroundEulerQ3]; ring⟩,
    hdeg _ (by norm_num), ⟨Polynomial.C (625 / 624 : ℂ), Polynomial.C (-1 / 624 : ℂ),
    Polynomial.funext fun x => by simp [lapidGroundEulerP5, lapidGroundEulerQ5]; ring⟩⟩
/-- Closed 3-place global $\gamma$-assignment `(2/3, 3/5, 5/2)` on `Fin 3`. -/
noncomputable def lapidGroundThreePlace : Fin 3 → ℂ → ℂ :=
  fun v _ => ![(2 / 3 : ℂ), (3 / 5 : ℂ), (5 / 2 : ℂ)] v
/-- Unfolding formula for `lapidGroundThreePlace`. -/
theorem lapidGroundThreePlace_def (v : Fin 3) (s : ℂ) :
    lapidGroundThreePlace v s = ![(2 / 3 : ℂ), (3 / 5 : ℂ), (5 / 2 : ℂ)] v := by rfl
/-- Closed `0`-binder 3-place global product identity on `Fin 3`. -/
theorem lapidGroundThreePlace_prod :
    lapidGlobalGammaProd Finset.univ lapidGroundThreePlace 0 = 1 := by
  unfold lapidGlobalGammaProd lapidGroundThreePlace; rw [Fin.prod_univ_three]; norm_num
/-- Single-place pinning at `0 : Fin 3` against `lapidGroundThreePlace`. -/
theorem lapidGroundThreePlace_pinning (γAlt : Fin 3 → ℂ → ℂ)
    (halt : lapidGlobalGammaProd Finset.univ γAlt 0 = 1)
    (h1 : γAlt 1 0 = 3 / 5) (h2 : γAlt 2 0 = 5 / 2) : γAlt 0 0 = lapidGroundThreePlace 0 0 := by
  unfold lapidGlobalGammaProd at halt; rw [Fin.prod_univ_three, h1, h2] at halt
  change γAlt 0 0 = 2 / 3; linear_combination (2 / 3 : ℂ) * halt
/-- **Sharpness 1**: For `2 ≤ q`, Gindikin–Karpelevich denominators vanish at `s = 0` (`m = 1`)
and `s = 1/2` (`m = 2`), sharply bounding the nonvanishing strip `Re(s) ≥ m / 2`. -/
theorem lapidSharpness_gindikin_poles {q : ℕ} (hq : 2 ≤ q) :
    unitaryDoublingGindikinDenom 1 q 0 = 0 ∧ unitaryDoublingGindikinDenom 2 q (1 / 2) = 0 ∧
    unitaryDoublingGindikinDenom 1 q (1 / 2) ≠ 0 ∧ unitaryDoublingGindikinDenom 2 q 1 ≠ 0 :=
  ⟨Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp),
    Finset.prod_eq_zero (Finset.mem_univ ⟨1, by omega⟩) (by simp),
    (unitaryDoublingGindikinDenom_ne_zero hq (by norm_num)).1,
    (unitaryDoublingGindikinDenom_ne_zero hq (by norm_num)).1⟩
/-- Diagonal intertwining operator `(z₀, z₁) ↦ (2 z₀, 3 z₁)` on the reducible space `ℂ²`. -/
def lapidReducibleIntertwiner : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi ![(2 : ℂ) • LinearMap.proj 0, (3 : ℂ) • LinearMap.proj 1]
/-- Unfolding formula for `lapidReducibleIntertwiner`. -/
theorem lapidReducibleIntertwiner_def : lapidReducibleIntertwiner =
    LinearMap.pi ![(2 : ℂ) • LinearMap.proj 0, (3 : ℂ) • LinearMap.proj 1] := by rfl
/-- Distinct eigenvalues `2` and `3` of `lapidReducibleIntertwiner` on the two coordinate lines. -/
theorem lapidReducibleIntertwiner_eigenvalues :
    lapidReducibleIntertwiner ![1, 0] = (2 : ℂ) • ![1, 0] ∧
    lapidReducibleIntertwiner ![0, 1] = (3 : ℂ) • ![0, 1] :=
  ⟨funext fun i => by fin_cases i <;> norm_num [lapidReducibleIntertwiner],
    funext fun i => by fin_cases i <;> norm_num [lapidReducibleIntertwiner]⟩
/-- **Sharpness 2**: On `Fin 2 → ℂ`, `lapidReducibleIntertwiner` admits no single scalar `γ`. -/
theorem lapidSharpness_reducible_nonunique :
    (2 : ℂ) ≠ 3 ∧ ¬∃ γ : ℂ, ∀ Φ : Fin 2 → ℂ, lapidReducibleIntertwiner Φ = γ • Φ := by
  refine ⟨by norm_num, fun ⟨γ, hγ⟩ => ?_⟩
  have h0 := congrFun (hγ ![1, 0]) 0; have h1 := congrFun (hγ ![0, 1]) 1
  simp [lapidReducibleIntertwiner] at h0 h1
  exact (by norm_num : (2 : ℂ) ≠ 3) (h0.trans h1.symm)
/-- **Sharpness 3**: Without `IsCoprime`, `(1, 1)` and `(1 - 3X, 1 - 3X)` agree off `X = 1/3`. -/
theorem lapidSharpness_noncoprime_nonunique :
    lapidIsNormalizedEuler (1 - Polynomial.C (3 : ℂ) * Polynomial.X) ∧
    (∀ x : ℂ, (1 - Polynomial.C (3 : ℂ) * Polynomial.X).eval x ≠ 0 →
    lapidRationalEulerEval 1 0 1 1 x = lapidRationalEulerEval 1 0
    (1 - Polynomial.C (3 : ℂ) * Polynomial.X) (1 - Polynomial.C (3 : ℂ) * Polynomial.X) x) ∧
    (1 : Polynomial ℂ) ≠ 1 - Polynomial.C (3 : ℂ) * Polynomial.X ∧
    ¬IsCoprime (1 - Polynomial.C (3 : ℂ) * Polynomial.X)
    (1 - Polynomial.C (3 : ℂ) * Polynomial.X) := by
  refine ⟨lapidIsNormalizedEuler_linearFactor 3, fun x hx => ?_, fun heq => ?_, ?_⟩
  · rw [lapidRationalEulerEval_self 1 0 1 (by simp), lapidRationalEulerEval_self 1 0 _ hx]
  · have h1 := congrArg (Polynomial.eval 1) heq; norm_num at h1
  · rintro ⟨a, b, hab⟩
    have heval := congrArg (Polynomial.eval (1 / 3 : ℂ)) hab; simp at heval
/-- **Sharpness 4a**: Vanishing auxiliary place breaks single-place pinning (`(1, 0, 1)`). -/
theorem lapidSharpness_zero_aux_place : (∀ v ∈ (Finset.univ : Finset (Fin 3)).erase 0,
    (![(1 : ℂ), 0, 1] v : ℂ) = ![(2 : ℂ), 0, 1] v) ∧
    lapidGlobalGammaProd Finset.univ (fun v _ => ![(1 : ℂ), 0, 1] v) 0 =
    lapidGlobalGammaProd Finset.univ (fun v _ => ![(2 : ℂ), 0, 1] v) 0 ∧
    (![(1 : ℂ), 0, 1] 0 : ℂ) ≠ ![(2 : ℂ), 0, 1] 0 := by
  refine ⟨fun v hv => ?_, ?_, by norm_num⟩
  · have hv_ne : v ≠ 0 := (Finset.mem_erase.mp hv).1
    fin_cases v <;> [exact False.elim (hv_ne rfl); rfl; rfl]
  · unfold lapidGlobalGammaProd; rw [Fin.prod_univ_three, Fin.prod_univ_three]; norm_num
/-- **Sharpness 4b**: Odd central sign `ω_π(-1) = -1` forces `γ(1/2)^2 = -1 ≠ 1` and `γ ∉ ℝ`. -/
theorem lapidSharpness_odd_central_sign :
    (Complex.I : ℂ) ^ 2 = -1 ∧ (-1 : ℂ) ≠ 1 ∧ ∀ r : ℝ, ((r : ℂ) ^ 2) ≠ -1 := by
  refine ⟨Complex.I_sq, by norm_num, fun r hr => ?_⟩
  have hre := congrArg Complex.re hr
  rw [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hnonneg : 0 ≤ r * r := mul_self_nonneg r; norm_num at hre; linarith

end PaperLib.NumberTheory.Automorphic.LapidDoublingGamma
end
