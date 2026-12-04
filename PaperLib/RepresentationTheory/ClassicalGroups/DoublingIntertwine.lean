module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Siegel Intertwining Operators and Local Doubling Functional Equations

This module develops the algebraic and analytic foundations of the Piatetski-Shapiro–Rallis
local doubling method for classical and unitary groups following Lapid–Rallis (2005) and
Gan (2012) directly over block matrices, linear equivalences, subgroups of matrix units, and
convergent complex Dirichlet-type series:

1. **Doubled Unitary Geometry and Siegel Parabolic Structure**: `doubledGram H = H ⊕ (-H)`,
   `gramUnitary`, diagonal `U(H) × U(H)` embedding, maximal isotropic `diagIsotropicSub`, and
   split skew-Hermitian Siegel Levi, unipotent, and Weyl matrices (`w_n^2 = -I_{2n}`, `det = 1`).
2. **Conjugate-Self-Dual Characters and Normalized Siegel Intertwining Operators**: `conjDualVal`
   on `ℂˣ`, local place signs `±1`, `localHeckeFactor`, `gkIntertwineRatio`, and the Lapid–Rallis
   normalizing factor yielding `m*(s) m*(-s) = 1` and `normIntertwineMap`.
3. **Convergent Doubling Zeta Series and Multiplicity-One Functional Equation**: geometric and
   half-plane summability, bilinearity, single-coset nonvanishing, and unique `γ_v` existence.
4. **Involutive Self-Duality and Central-Sign Action**: `γ_v(1/2 - s) γ_v(s + 1/2) = ω_π(-1)`,
   nonvanishing from `w_n^2 = -I_{2n}`, and central-parity eigenspace splitting.
5. **Unramified Rank-`n` Satake Doubling Gamma Formula**: unramified functional equation, Weyl
   `Equiv.Perm (Fin n)` symmetry, involutive inversion, and Ramanujan strip holomorphy.
6. **Ground Realizations and Sharpness Counterexamples**: concrete `4 × 4` rational Siegel
   matrices, closed rank-`1, 2, 3` evaluations at `q = 3, 5`, and three sharpness counterexamples.

## References

* E. M. Lapid and S. Rallis, *On the local factors of representations of classical groups*, Ohio
  State Univ. Math. Res. Inst. Publ. **11**, de Gruyter, 2005, pp. 309–359, Section 4.
* W. T. Gan, *Doubling zeta integrals and local factors for metaplectic groups*, Nagoya Math. J.
  **208** (2012), 67–95, Sections 2–4.
-/

@[expose] public section

namespace RepresentationTheory.ClassicalGroups.DoublingIntertwine

open scoped Matrix BigOperators

/-! ### 1. Doubled Unitary Geometry, Diagonal Isotropic Subspace, and Siegel Weyl Structure -/

section DoubledGeometry

variable {n : ℕ} {E : Type*} [Field E]

/-- The doubled `(2n) × (2n)` Gram matrix `diag(H, -H)` on `Fin n ⊕ Fin n`. -/
def doubledGram (H : Matrix (Fin n) (Fin n) E) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks H 0 0 (-H)

/-- Determinant factorization `det(H ⊕ (-H)) = (-1)^n det(H)^2` in arbitrary characteristic. -/
theorem doubledGram_det (H : Matrix (Fin n) (Fin n) E) :
    (doubledGram H).det = (-1 : E) ^ n * (H.det * H.det) := by
  rw [doubledGram, Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Fintype.card_fin]
  ring

/-- Nondegeneracy (`IsUnit det`) transfers from `H` to `doubledGram H`. -/
theorem isUnit_doubledGram_det {H : Matrix (Fin n) (Fin n) E} (hH : IsUnit H.det) :
    IsUnit (doubledGram H).det := by
  rw [doubledGram_det]
  exact (IsUnit.pow n isUnit_one.neg).mul (hH.mul hH)

/-- Block-diagonal `(2n) × (2n)` matrix `diag(g₁, g₂)` embedding pairs of `n × n` matrices. -/
def diagBlockMat (g₁ g₂ : Matrix (Fin n) (Fin n) E) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks g₁ 0 0 g₂

/-- `diagBlockMat 1 1` is the `(2n) × (2n)` identity matrix. -/
@[scoped simp]
theorem diagBlockMat_one (m : ℕ) (F : Type*) [Field F] :
    diagBlockMat (1 : Matrix (Fin m) (Fin m) F) 1 = 1 := Matrix.fromBlocks_one

/-- Block-diagonal embedding respects matrix multiplication. -/
theorem diagBlockMat_mul (g₁ g₂ h₁ h₂ : Matrix (Fin n) (Fin n) E) :
    diagBlockMat g₁ g₂ * diagBlockMat h₁ h₂ = diagBlockMat (g₁ * h₁) (g₂ * h₂) := by
  simp only [diagBlockMat, Matrix.fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add]

/-- Block-diagonal embedding of matrix units `GL_n(E) × GL_n(E) → GL_{2n}(E)`. -/
def diagBlockUnits (g₁ g₂ : (Matrix (Fin n) (Fin n) E)ˣ) :
    (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E)ˣ where
  val := diagBlockMat g₁.1 g₂.1
  inv := diagBlockMat (g₁⁻¹).1 (g₂⁻¹).1
  val_inv := by rw [diagBlockMat_mul, Units.mul_inv, Units.mul_inv, diagBlockMat_one]
  inv_val := by rw [diagBlockMat_mul, Units.inv_mul, Units.inv_mul, diagBlockMat_one]

/-- Underlying matrix of `diagBlockUnits g₁ g₂`. -/
@[scoped simp]
theorem diagBlockUnits_val (g₁ g₂ : (Matrix (Fin n) (Fin n) E)ˣ) :
    (diagBlockUnits g₁ g₂).1 = diagBlockMat g₁.1 g₂.1 := rfl

/-- Diagonal vector `(v, v) : Fin n ⊕ Fin n → E` associated to `v : Fin n → E`. -/
def diagVec (v : Fin n → E) : Fin n ⊕ Fin n → E := Sum.elim v v

/-- Linear embedding `v ↦ (v, v)` from `E^n` into the doubled vector space `E^n ⊕ E^n`. -/
def diagLinearMap (m : ℕ) (F : Type*) [Field F] : (Fin m → F) →ₗ[F] (Fin m ⊕ Fin m → F) where
  toFun := diagVec
  map_add' _ _ := funext fun x ↦ Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl) x
  map_smul' _ _ := funext fun x ↦ Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl) x

/-- The diagonal subspace `Δ_n = {(v, v) | v ∈ E^n}` inside `Fin n ⊕ Fin n → E`. -/
def diagIsotropicSub (m : ℕ) (F : Type*) [Field F] : Submodule F (Fin m ⊕ Fin m → F) :=
  LinearMap.range (diagLinearMap m F)

/-- `diagLinearMap n E` maps `v` to `diagVec v` inside `diagIsotropicSub n E`. -/
theorem diagVec_mem_diagIsotropicSub (v : Fin n → E) :
    diagLinearMap n E v = diagVec v ∧ diagVec v ∈ diagIsotropicSub n E :=
  ⟨rfl, v, rfl⟩

/-- Characterization of `diagIsotropicSub n E` by equality of left and right components. -/
theorem mem_diagIsotropicSub_iff {w : Fin n ⊕ Fin n → E} :
    w ∈ diagIsotropicSub n E ↔ ∀ i : Fin n, w (Sum.inl i) = w (Sum.inr i) := by
  refine ⟨fun ⟨_, h⟩ _ ↦ h ▸ rfl, fun hw ↦ ⟨fun i ↦ w (Sum.inl i), funext fun x ↦ ?_⟩⟩
  exact Sum.rec (fun _ ↦ rfl) (fun i ↦ hw i) x

/-- Diagonal action `diagBlockMat g g` maps `diagIsotropicSub n E` into itself. -/
theorem diagBlockMat_maps_isotropic (g : Matrix (Fin n) (Fin n) E)
    {w : Fin n ⊕ Fin n → E} (hw : w ∈ diagIsotropicSub n E) :
    diagBlockMat g g *ᵥ w ∈ diagIsotropicSub n E := by
  rcases hw with ⟨v, rfl⟩
  refine ⟨g *ᵥ v, funext fun x ↦ ?_⟩
  cases x with
  | inl _ =>
    simp only [diagLinearMap, LinearMap.coe_mk, AddHom.coe_mk, diagVec, Sum.elim_inl,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, diagBlockMat, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  | inr _ =>
    simp only [diagLinearMap, LinearMap.coe_mk, AddHom.coe_mk, diagVec, Sum.elim_inr,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, diagBlockMat, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]

/-- Invertible diagonal matrices stabilize `diagIsotropicSub n E` with submodule equality. -/
theorem diagBlockUnits_map_isotropic (g : (Matrix (Fin n) (Fin n) E)ˣ) :
    Submodule.map (Matrix.toLin' (diagBlockMat g.1 g.1)) (diagIsotropicSub n E) =
      diagIsotropicSub n E := by
  refine le_antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact diagBlockMat_maps_isotropic g.1 hw
  · refine ⟨diagBlockMat (g⁻¹).1 (g⁻¹).1 *ᵥ w, diagBlockMat_maps_isotropic (g⁻¹).1 hw, ?_⟩
    change diagBlockMat g.1 g.1 *ᵥ (diagBlockMat (g⁻¹).1 (g⁻¹).1 *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, diagBlockMat_mul, Units.mul_inv, diagBlockMat_one, Matrix.one_mulVec]

/-- Standard split `(2n) × (2n)` skew-Hermitian Siegel form `[[0, I_n], [-I_n, 0]]`. -/
def siegelSkewForm (m : ℕ) (F : Type*) [Field F] :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := Matrix.fromBlocks 0 1 (-1) 0

/-- Siegel unipotent radical matrix `u(B) = [[I_n, B], [0, I_n]]`. -/
def siegelUnip (B : Matrix (Fin n) (Fin n) E) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks 1 B 0 1

/-- Additive matrices map to multiplicative Siegel unipotents: `u(B₁ + B₂) = u(B₁) u(B₂)`. -/
theorem siegelUnip_add (B₁ B₂ : Matrix (Fin n) (Fin n) E) :
    siegelUnip (B₁ + B₂) = siegelUnip B₁ * siegelUnip B₂ := by
  simp only [siegelUnip, Matrix.fromBlocks_multiply, one_mul, mul_one, mul_zero, zero_mul,
    add_zero, zero_add]
  rw [add_comm B₁ B₂]

/-- Every Siegel unipotent matrix has determinant `1`. -/
theorem siegelUnip_det (B : Matrix (Fin n) (Fin n) E) : (siegelUnip B).det = 1 := by
  rw [siegelUnip, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- The Siegel Weyl element `w_n = [[0, I_n], [-I_n, 0]]` on `Fin n ⊕ Fin n`. -/
def siegelWeyl (m : ℕ) (F : Type*) [Field F] :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := Matrix.fromBlocks 0 1 (-1) 0

/-- Squaring `siegelWeyl n E` gives the central element `-I_{2n}`. -/
theorem siegelWeyl_sq (m : ℕ) (F : Type*) [Field F] : (siegelWeyl m F) ^ 2 = -1 := by
  rw [sq, siegelWeyl, Matrix.fromBlocks_multiply]
  simp only [zero_mul, mul_zero, one_mul, neg_mul, zero_add, add_zero]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]

/-- `(siegelWeyl n E) ^ 2` coincides with the diagonal central matrix `diagBlockMat (-1) (-1)`. -/
theorem siegelWeyl_sq_eq_diag_neg (m : ℕ) (F : Type*) [Field F] :
    (siegelWeyl m F) ^ 2 = diagBlockMat (-1) (-1) := by
  rw [siegelWeyl_sq, diagBlockMat, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]

/-- `siegelWeyl n E` has determinant `1` for every rank `n` and every field `E`. -/
theorem siegelWeyl_det (m : ℕ) (F : Type*) [Field F] : (siegelWeyl m F).det = 1 := by
  let L : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := Matrix.fromBlocks 1 0 (-1) 1
  let U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := Matrix.fromBlocks 1 1 0 1
  have hbruhat : siegelWeyl m F = L * U * L := by
    simp only [siegelWeyl, L, U, Matrix.fromBlocks_multiply, mul_one, mul_zero, add_zero,
      zero_add, mul_neg, neg_zero, add_neg_cancel, neg_add_cancel]
  have hL : L.det = 1 := by rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hU : U.det = 1 := by rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [hbruhat, Matrix.det_mul, Matrix.det_mul, hL, hU, one_mul, one_mul]

private theorem inv_eq_nonsing (a : (Matrix (Fin n) (Fin n) E)ˣ) : a.1⁻¹ = (a⁻¹).1 := by
  have hdet : IsUnit a.1.det := (Matrix.isUnit_iff_isUnit_det a.1).mp a.isUnit
  calc
    a.1⁻¹ = a.1⁻¹ * (a.1 * (a⁻¹).1) := by rw [Units.mul_inv, mul_one]
    _ = (a.1⁻¹ * a.1) * (a⁻¹).1 := by rw [Matrix.mul_assoc]
    _ = (a⁻¹).1 := by rw [Matrix.nonsing_inv_mul a.1 hdet, one_mul]

end DoubledGeometry

section StarDoubledGeometry

variable {n : ℕ} {E : Type*} [Field E] [StarRing E]

/-- When `H` is Hermitian (`Hᴴ = H`), `doubledGram H` is Hermitian. -/
theorem doubledGram_conjTranspose {H : Matrix (Fin n) (Fin n) E} (hH : Hᴴ = H) :
    (doubledGram H)ᴴ = doubledGram H := by
  rw [doubledGram, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_neg, hH]

/-- The unitary subgroup `U(J) ≤ GL_m(E)` of invertible matrices preserving `J`. -/
def gramUnitary {m : Type*} [Fintype m] [DecidableEq m] (J : Matrix m m E) :
    Subgroup (Matrix m m E)ˣ where
  carrier := {g | (g.1)ᴴ * J * g.1 = J}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one, Matrix.conjTranspose_one, one_mul, mul_one]
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.conjTranspose_mul] at hg hh ⊢
    calc
      (h.1)ᴴ * (g.1)ᴴ * J * (g.1 * h.1)
          = (h.1)ᴴ * ((g.1)ᴴ * J * g.1) * h.1 := by simp only [Matrix.mul_assoc]
      _ = J := by rw [hg, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    calc
      ((g⁻¹).1)ᴴ * J * (g⁻¹).1
          = ((g⁻¹).1)ᴴ * ((g.1)ᴴ * J * g.1) * (g⁻¹).1 := by nth_rw 1 [← hg]
      _ = ((g.1 * (g⁻¹).1)ᴴ) * J * (g.1 * (g⁻¹).1) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = J := by rw [Units.mul_inv, Matrix.conjTranspose_one, one_mul, mul_one]

/-- Membership in `gramUnitary J` is equivalent to `(g.1)ᴴ * J * g.1 = J`. -/
@[scoped simp]
theorem mem_gramUnitary_iff {m : Type*} [Fintype m] [DecidableEq m]
    {J : Matrix m m E} {g : (Matrix m m E)ˣ} :
    g ∈ gramUnitary J ↔ (g.1)ᴴ * J * g.1 = J := Iff.rfl

/-- The identity matrix unit belongs to `gramUnitary J`. -/
theorem one_mem_gramUnitary {m : Type*} [Fintype m] [DecidableEq m] (J : Matrix m m E) :
    (1 : (Matrix m m E)ˣ) ∈ gramUnitary J := (gramUnitary J).one_mem

/-- If `g₁` and `g₂` each preserve `H`, then `diagBlockMat g₁ g₂` preserves `doubledGram H`. -/
theorem diagBlockMat_preserves_gram {H g₁ g₂ : Matrix (Fin n) (Fin n) E}
    (hg₁ : g₁ᴴ * H * g₁ = H) (hg₂ : g₂ᴴ * H * g₂ = H) :
    (diagBlockMat g₁ g₂)ᴴ * doubledGram H * diagBlockMat g₁ g₂ = doubledGram H := by
  simp only [diagBlockMat, doubledGram, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, mul_zero, zero_mul, add_zero,
    zero_add, mul_neg, neg_mul, neg_zero, hg₁, hg₂]

/-- Pairs of `H`-unitary matrices map into `gramUnitary (doubledGram H)`. -/
theorem diagBlockUnits_mem_unitary {H : Matrix (Fin n) (Fin n) E}
    {g₁ g₂ : (Matrix (Fin n) (Fin n) E)ˣ}
    (hg₁ : g₁ ∈ gramUnitary H) (hg₂ : g₂ ∈ gramUnitary H) :
    diagBlockUnits g₁ g₂ ∈ gramUnitary (doubledGram H) :=
  diagBlockMat_preserves_gram hg₁ hg₂

/-- The canonical doubling group homomorphism `ι : U(H) × U(H) →* U(H ⊕ (-H))`. -/
def diagUnitaryHom (H : Matrix (Fin n) (Fin n) E) :
    gramUnitary H × gramUnitary H →* gramUnitary (doubledGram H) where
  toFun p := ⟨diagBlockUnits p.1.1 p.2.1, diagBlockUnits_mem_unitary p.1.2 p.2.2⟩
  map_one' := by
    ext r c
    change diagBlockMat (1 : Matrix (Fin n) (Fin n) E) 1 r c = (1 : Matrix _ _ E) r c
    rw [diagBlockMat_one]
  map_mul' p q := by
    ext r c
    change diagBlockMat (p.1.1.1 * q.1.1.1) (p.2.1.1 * q.2.1.1) r c =
      (diagBlockMat p.1.1.1 p.2.1.1 * diagBlockMat q.1.1.1 q.2.1.1) r c
    rw [diagBlockMat_mul]

/-- The doubling group embedding `U(H) × U(H) →* U(H ⊕ (-H))` is injective. -/
theorem diagUnitaryHom_injective (H : Matrix (Fin n) (Fin n) E) :
    Function.Injective (diagUnitaryHom H) := fun p q hpq ↦ by
  have hmat : diagBlockMat p.1.1.1 p.2.1.1 = diagBlockMat q.1.1.1 q.2.1.1 :=
    congrArg (fun u ↦ u.1.1) hpq
  refine Prod.ext (Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
  · exact Matrix.ext fun i j ↦ congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) hmat
  · exact Matrix.ext fun i j ↦ congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) hmat

/-- `diagIsotropicSub n E` is totally isotropic for `doubledGram H` on vectors. -/
theorem doubledGram_isotropic_vec (H : Matrix (Fin n) (Fin n) E)
    {x y : Fin n ⊕ Fin n → E}
    (hx : x ∈ diagIsotropicSub n E) (hy : y ∈ diagIsotropicSub n E) :
    star x ⬝ᵥ (doubledGram H *ᵥ y) = 0 := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, diagLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, diagVec, Sum.elim_inl, Sum.elim_inr, Pi.star_apply,
    doubledGram, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
    mul_neg, add_neg_cancel]

/-- Matrix-level total isotropy `Xᴴ * doubledGram H * Y = 0` when all columns lie in `Δ_n`. -/
theorem doubledGram_isotropic_mat {ι : Type*} (H : Matrix (Fin n) (Fin n) E)
    {X Y : Matrix (Fin n ⊕ Fin n) ι E}
    (hX : ∀ r : ι, (fun p ↦ X p r) ∈ diagIsotropicSub n E)
    (hY : ∀ s : ι, (fun p ↦ Y p s) ∈ diagIsotropicSub n E) :
    Xᴴ * doubledGram H * Y = 0 :=
  Matrix.ext fun r s ↦ Matrix.mul_assoc Xᴴ (doubledGram H) Y ▸
    doubledGram_isotropic_vec H (hX r) (hY s)

/-- `siegelSkewForm n E` is skew-Hermitian (`Jᴴ = -J`) in all characteristics. -/
theorem siegelSkewForm_conjTranspose (m : ℕ) (F : Type*) [Field F] [StarRing F] :
    (siegelSkewForm m F)ᴴ = -siegelSkewForm m F := by
  rw [siegelSkewForm, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_one, Matrix.fromBlocks_neg, neg_zero, neg_neg]

/-- Siegel Levi matrix `m(a) = diag(a, (a⁻¹)ᴴ)` for `a ∈ GL_n(E)`. -/
noncomputable def siegelLevi (a : (Matrix (Fin n) (Fin n) E)ˣ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks a.1 0 0 ((a.1⁻¹)ᴴ)

/-- The Siegel Levi embedding `a ↦ diag(a, (a⁻¹)ᴴ)` preserves multiplication. -/
theorem siegelLevi_mul (a b : (Matrix (Fin n) (Fin n) E)ˣ) :
    siegelLevi (a * b) = siegelLevi a * siegelLevi b := by
  simp only [siegelLevi, inv_eq_nonsing]
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, Matrix.conjTranspose_mul,
    Matrix.fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add]

/-- Every Siegel Levi element `siegelLevi a` preserves `siegelSkewForm n E`. -/
theorem siegelLevi_preserves_skew (a : (Matrix (Fin n) (Fin n) E)ˣ) :
    (siegelLevi a)ᴴ * siegelSkewForm n E * siegelLevi a = siegelSkewForm n E := by
  simp only [siegelLevi, siegelSkewForm, inv_eq_nonsing, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose, Matrix.fromBlocks_multiply,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_mul, mul_neg, neg_zero]
  have hR : (a.1)ᴴ * ((a⁻¹).1)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  rw [hR, Units.inv_mul]

/-- When `B` is Hermitian (`Bᴴ = B`), `siegelUnip B` preserves `siegelSkewForm n E`. -/
theorem siegelUnip_preserves_skew {B : Matrix (Fin n) (Fin n) E} (hB : Bᴴ = B) :
    (siegelUnip B)ᴴ * siegelSkewForm n E * siegelUnip B = siegelSkewForm n E := by
  simp only [siegelUnip, siegelSkewForm, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
    one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_zero,
    hB, neg_add_cancel]

/-- `siegelWeyl n E` preserves the split skew-Hermitian Siegel form `siegelSkewForm n E`. -/
theorem siegelWeyl_preserves_skew (m : ℕ) (F : Type*) [Field F] [StarRing F] :
    (siegelWeyl m F)ᴴ * siegelSkewForm m F * siegelWeyl m F = siegelSkewForm m F := by
  simp only [siegelWeyl, siegelSkewForm, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
    Matrix.fromBlocks_multiply, mul_zero, mul_one, add_zero, zero_add, mul_neg, neg_zero, neg_neg]

/-- Conjugating `siegelLevi a` by `siegelWeyl n E` swaps `a` with `(a⁻¹)ᴴ`. -/
theorem siegelWeyl_conj_levi (a : (Matrix (Fin n) (Fin n) E)ˣ) :
    (-siegelWeyl n E) * siegelLevi a * siegelWeyl n E =
      Matrix.fromBlocks ((a.1⁻¹)ᴴ) 0 0 a.1 := by
  simp only [siegelWeyl, siegelLevi, Matrix.fromBlocks_neg, neg_zero, neg_neg,
    Matrix.fromBlocks_multiply, zero_mul, mul_zero, one_mul, mul_one, neg_mul, mul_neg,
    add_zero, zero_add]

end StarDoubledGeometry

/-! ### 2. Conjugate-Self-Dual Characters and Normalized Siegel Intertwining Operator -/

/-- The conjugate-dual character involution `z ↦ (conj z)⁻¹` on `ℂˣ`. -/
noncomputable def conjDualVal (z : ℂˣ) : ℂˣ :=
  Units.mk0 (star (z : ℂ))⁻¹ (inv_ne_zero (star_ne_zero.mpr z.ne_zero))

/-- `conjDualVal` is an involution on `ℂˣ`. -/
@[scoped simp]
theorem conjDualVal_involution (z : ℂˣ) : conjDualVal (conjDualVal z) = z := by
  ext
  simp only [conjDualVal, Units.val_mk0, star_inv₀, star_star, inv_inv]

/-- `conjDualVal` is a multiplicative group homomorphism on `ℂˣ`. -/
theorem conjDualVal_mul (z₁ z₂ : ℂˣ) :
    conjDualVal (z₁ * z₂) = conjDualVal z₁ * conjDualVal z₂ := by
  ext
  simp only [conjDualVal, Units.val_mul, Units.val_mk0, star_mul, mul_inv_rev, mul_comm]

/-- A unit `z : ℂˣ` is fixed by `conjDualVal` iff it lies on the unit circle `z * star z = 1`. -/
theorem conjDualVal_eq_self_iff (z : ℂˣ) :
    conjDualVal z = z ↔ (z : ℂ) * star (z : ℂ) = 1 := by
  refine ⟨fun hz ↦ ?_, fun hnorm ↦ Units.ext ?_⟩
  · have hval : (star (z : ℂ))⁻¹ = (z : ℂ) := congrArg Units.val hz
    nth_rw 1 [← hval]
    exact inv_mul_cancel₀ (star_ne_zero.mpr z.ne_zero)
  · simp only [conjDualVal, Units.val_mk0]
    exact inv_eq_of_mul_eq_one_left (mul_comm (z : ℂ) (star (z : ℂ)) ▸ hnorm)

/-- Predicate for a local quadratic place sign `eps ∈ {1, -1} ⊂ ℂ` (`+1` split, `-1` inert). -/
def IsQuadraticSign (eps : ℂ) : Prop := eps = 1 ∨ eps = -1

/-- Both split (`+1`) and inert (`-1`) place signs satisfy `IsQuadraticSign`. -/
theorem isQuadraticSign_signs : IsQuadraticSign 1 ∧ IsQuadraticSign (-1) :=
  ⟨Or.inl rfl, Or.inr rfl⟩

/-- Any Kudla rank-`n` parity power `eps ^ n` of a quadratic sign is a quadratic sign. -/
theorem isQuadraticSign_pow {eps : ℂ} (heps : IsQuadraticSign eps) (n : ℕ) :
    IsQuadraticSign (eps ^ n) := by
  rcases heps with rfl | rfl
  · rw [one_pow]
    exact Or.inl rfl
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [pow_mul, neg_one_sq, one_pow]
      exact Or.inl rfl
    · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      exact Or.inr rfl

/-- Every quadratic sign has complex norm `1`. -/
theorem isQuadraticSign_norm_eq_one {eps : ℂ} (heps : IsQuadraticSign eps) : ‖eps‖ = 1 := by
  rcases heps with rfl | rfl
  · exact norm_one
  · rw [norm_neg, norm_one]

/-- Inverse Euler polynomial `1 - eps^j q^{-s}` of the `j`-th unramified Hecke–Tate factor. -/
noncomputable def localHeckeDenom (eps : ℂ) (q j : ℕ) (s : ℂ) : ℂ :=
  1 - eps ^ j * (q : ℂ) ^ (-s)

/-- Local unramified Hecke–Tate `L`-factor `(1 - eps^j q^{-s})⁻¹`. -/
noncomputable def localHeckeFactor (eps : ℂ) (q j : ℕ) (s : ℂ) : ℂ :=
  (1 - eps ^ j * (q : ℂ) ^ (-s))⁻¹

/-- `localHeckeFactor eps q j s` is nonzero whenever its Euler denominator is nonzero. -/
theorem localHeckeFactor_ne_zero {eps : ℂ} {q j : ℕ} {s : ℂ}
    (h : localHeckeDenom eps q j s ≠ 0) : localHeckeFactor eps q j s ≠ 0 := inv_ne_zero h

private theorem cpow_norm_lt {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : 0 < w.re) :
    ‖(q : ℂ) ^ (-w)‖ < 1 := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqgt1 : (1 : ℝ) < (q : ℝ) := by linarith
  rw [show (q : ℂ) = ((q : ℝ) : ℂ) from (Complex.ofReal_natCast q).symm,
    Complex.norm_cpow_eq_rpow_re_of_pos hqpos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hqgt1 (neg_lt_zero.mpr hw)

/-- On `0 < s.re` with `2 ≤ q` and `IsQuadraticSign eps`, `localHeckeDenom` never vanishes. -/
theorem localHeckeDenom_ne_zero_re {eps : ℂ} (heps : IsQuadraticSign eps)
    {q : ℕ} (hq : 2 ≤ q) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    localHeckeDenom eps q j s ≠ 0 := fun hzero ↦ by
  have hnorm : ‖eps ^ j * (q : ℂ) ^ (-s)‖ = 1 := by
    rw [(sub_eq_zero.mp hzero).symm, norm_one]
  rw [norm_mul, norm_pow, isQuadraticSign_norm_eq_one heps, one_pow, one_mul] at hnorm
  exact (ne_of_lt (cpow_norm_lt hq hs)) hnorm

/-- Denominator `b_n(s) = ∏_{k=0}^{n-1} L_v(2s + k + 1, ω_v^{k+1})` of Siegel intertwining. -/
noncomputable def siegelDenomFactor (eps : ℂ) (q n : ℕ) (s : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n, localHeckeFactor eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ))

/-- Unnormalized Gindikin–Karpelevich spherical intertwining scalar
`∏_{k=0}^{n-1} L_v(2s + k + 1 - n, ω_v^{k+1}) / L_v(2s + k + 1, ω_v^{k+1})`. -/
noncomputable def gkIntertwineRatio (eps : ℂ) (q n : ℕ) (s : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n,
    localHeckeFactor eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ) - (n : ℂ)) /
      localHeckeFactor eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ))

/-- Lapid–Rallis normalizing factor matching `L_v(2s + k + 1 - n)` to `L_v(-2s + k + 1)`. -/
noncomputable def intertwineNormFactor (eps : ℂ) (q n : ℕ) (s : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n,
    localHeckeFactor eps q (k + 1) (-2 * s + ((k + 1 : ℕ) : ℂ)) /
      localHeckeFactor eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ) - (n : ℂ))

/-- Normalized spherical Siegel intertwining scalar `m*(s)`. -/
noncomputable def normIntertwineScalar (eps : ℂ) (q n : ℕ) (s : ℂ) : ℂ :=
  intertwineNormFactor eps q n s * gkIntertwineRatio eps q n s

/-- On the punctured locus, `normIntertwineScalar` simplifies to `b_n(-s) / b_n(s)`. -/
theorem normIntertwineScalar_eq_ratio {eps : ℂ} {q n : ℕ} {s : ℂ}
    (hMid : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ) - (n : ℂ)) ≠ 0) :
    normIntertwineScalar eps q n s =
      siegelDenomFactor eps q n (-s) / siegelDenomFactor eps q n s := by
  rw [normIntertwineScalar, intertwineNormFactor, gkIntertwineRatio, ← Finset.prod_mul_distrib,
    siegelDenomFactor, siegelDenomFactor, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hneg : 2 * (-s) + ((k + 1 : ℕ) : ℂ) = -2 * s + ((k + 1 : ℕ) : ℂ) := by ring
  rw [hneg, div_mul_div_cancel₀ (localHeckeFactor_ne_zero (hMid k hk))]

/-- Lapid–Rallis Proposition 2(1) spherical involutive identity: `m*(s) * m*(-s) = 1`. -/
theorem normIntertwineScalar_inv_mul {eps : ℂ} {q n : ℕ} {s : ℂ}
    (hMidPos : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ) - (n : ℂ)) ≠ 0)
    (hMidNeg : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * (-s) + ((k + 1 : ℕ) : ℂ) - (n : ℂ)) ≠ 0)
    (hDenPos : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ)) ≠ 0)
    (hDenNeg : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * (-s) + ((k + 1 : ℕ) : ℂ)) ≠ 0) :
    normIntertwineScalar eps q n s * normIntertwineScalar eps q n (-s) = 1 := by
  rw [normIntertwineScalar_eq_ratio hMidPos, normIntertwineScalar_eq_ratio hMidNeg, neg_neg]
  have hbPos : siegelDenomFactor eps q n s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ localHeckeFactor_ne_zero (hDenPos k hk)
  have hbNeg : siegelDenomFactor eps q n (-s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ localHeckeFactor_ne_zero (hDenNeg k hk)
  field_simp [hbPos, hbNeg]

/-- At split places (`eps = 1`), reindexing along `Fin.revPerm` identifies
`intertwineNormFactor` with the product of local Tate ratios `L_v(1 - w_k) / L_v(w_k)`. -/
theorem intertwineNormFactor_reflect (q n : ℕ) (s : ℂ) :
    intertwineNormFactor 1 q n s =
      ∏ k ∈ Finset.range n,
        localHeckeFactor 1 q (k + 1) (1 - (2 * s + ((k + 1 : ℕ) : ℂ) - (n : ℂ))) /
          localHeckeFactor 1 q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ) - (n : ℂ)) := by
  rw [intertwineNormFactor, Finset.prod_div_distrib, Finset.prod_div_distrib]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
  refine Fintype.prod_equiv Fin.revPerm
    (fun i : Fin n ↦ localHeckeFactor 1 q ((i : ℕ) + 1) (-2 * s + (((i : ℕ) + 1 : ℕ) : ℂ)))
    (fun j : Fin n ↦ localHeckeFactor 1 q ((j : ℕ) + 1)
      (1 - (2 * s + (((j : ℕ) + 1 : ℕ) : ℂ) - (n : ℂ))))
    fun i ↦ ?_
  have hrev_val := Fin.val_rev i
  have hlt : (i : ℕ) < n := i.isLt
  have hsum_nat : (i : ℕ) + ((Fin.revPerm i : Fin n) : ℕ) + 1 = n := by
    change (i : ℕ) + (i.rev : ℕ) + 1 = n
    omega
  have hsum_cpx : ((i : ℕ) : ℂ) + (((Fin.revPerm i : Fin n) : ℕ) : ℂ) + 1 = (n : ℂ) := by
    exact_mod_cast hsum_nat
  simp only [localHeckeFactor, one_pow, one_mul]
  congr 3
  push_cast
  linear_combination -hsum_cpx

/-- Coordinate-reversal linear equivalence `(Fin k → R) ≃ₗ[R] (Fin k → R)` via `Fin.rev`. -/
def coordRevEquiv (k : ℕ) (R : Type*) [Semiring R] : (Fin k → R) ≃ₗ[R] (Fin k → R) where
  toFun v i := v i.rev
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v i := v i.rev
  left_inv v := funext fun i ↦ congrArg v (Fin.rev_rev i)
  right_inv v := funext fun i ↦ congrArg v (Fin.rev_rev i)

/-- Reversing coordinates twice via `coordRevEquiv` is the identity. -/
theorem coordRevEquiv_involutive (k : ℕ) {R : Type*} [Semiring R] (v : Fin k → R) :
    coordRevEquiv k R (coordRevEquiv k R v) = v :=
  (coordRevEquiv k R).left_inv v

/-- Signed Siegel Weyl block-swap linear equivalence `(u, v) ↦ (v, -u)` on `Fin n ⊕ Fin n → R`. -/
def siegelSignedSwapEquiv (n : ℕ) (R : Type*) [Ring R] :
    (Fin n ⊕ Fin n → R) ≃ₗ[R] (Fin n ⊕ Fin n → R) where
  toFun w := Sum.elim (fun i ↦ w (Sum.inr i)) (fun i ↦ -w (Sum.inl i))
  map_add' u v := funext (Sum.rec (fun _ ↦ rfl) fun i ↦ neg_add (u (Sum.inl i)) (v (Sum.inl i)))
  map_smul' c w := funext (Sum.rec (fun _ ↦ rfl) fun i ↦ (mul_neg c (w (Sum.inl i))).symm)
  invFun w := Sum.elim (fun i ↦ -w (Sum.inr i)) (fun i ↦ w (Sum.inl i))
  left_inv w := funext (Sum.rec (fun i ↦ neg_neg (w (Sum.inl i))) fun _ ↦ rfl)
  right_inv w := funext (Sum.rec (fun _ ↦ rfl) fun i ↦ neg_neg (w (Sum.inr i)))

section IntertwineOperator

variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]

/-- Concrete `ℂ`-linear normalized Siegel intertwining operator `mStar • flip.toLinearMap`. -/
def normIntertwineMap (mStar : ℂ) (flip : V₁ ≃ₗ[ℂ] V₂) : V₁ →ₗ[ℂ] V₂ :=
  mStar • flip.toLinearMap

/-- Pointwise evaluation of `normIntertwineMap`. -/
@[scoped simp]
theorem normIntertwineMap_apply (mStar : ℂ) (flip : V₁ ≃ₗ[ℂ] V₂) (v : V₁) :
    normIntertwineMap mStar flip v = mStar • flip v := rfl

/-- Composition of `normIntertwineMap` multiplies scalars and composes linear equivalences. -/
theorem normIntertwineMap_comp (m₂ m₁ : ℂ) (flip₁ : V₁ ≃ₗ[ℂ] V₂) (flip₂ : V₂ ≃ₗ[ℂ] V₃) :
    normIntertwineMap m₂ flip₂ ∘ₗ normIntertwineMap m₁ flip₁ =
      normIntertwineMap (m₂ * m₁) (flip₁.trans flip₂) := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, normIntertwineMap_apply, map_smul,
    smul_smul, LinearEquiv.trans_apply]
  rw [mul_comm]

/-- Composing `normIntertwineMap mPos flip` with `normIntertwineMap mNeg flip.symm` acts by
`(mNeg * mPos) • v`. -/
theorem normIntertwineMap_comp_symm (mNeg mPos : ℂ) (flip : V₁ ≃ₗ[ℂ] V₂) (v : V₁) :
    (normIntertwineMap mNeg flip.symm ∘ₗ normIntertwineMap mPos flip) v =
      (mNeg * mPos) • v := by
  simp only [LinearMap.coe_comp, Function.comp_apply, normIntertwineMap_apply, map_smul,
    LinearEquiv.symm_apply_apply, smul_smul]
  rw [mul_comm]

/-- On `[Nontrivial V₁]`, `normIntertwineMap mNeg flip.symm ∘ₗ normIntertwineMap mPos flip`
is `LinearMap.id` if and only if `mNeg * mPos = 1`. -/
theorem normIntertwineMap_id_iff [Nontrivial V₁] (mNeg mPos : ℂ) (flip : V₁ ≃ₗ[ℂ] V₂) :
    normIntertwineMap mNeg flip.symm ∘ₗ normIntertwineMap mPos flip = LinearMap.id ↔
      mNeg * mPos = 1 := by
  refine ⟨fun hid ↦ ?_, fun hmul ↦ LinearMap.ext fun v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V₁)
    have hv_eq := LinearMap.congr_fun hid v
    rw [normIntertwineMap_comp_symm, LinearMap.id_apply] at hv_eq
    have hsub : (mNeg * mPos - 1) • v = 0 := by rw [sub_smul, one_smul, hv_eq, sub_self]
    rcases smul_eq_zero.mp hsub with hscalar | hv0
    · exact sub_eq_zero.mp hscalar
    · exact False.elim (hv hv0)
  · rw [normIntertwineMap_comp_symm, hmul, one_smul, LinearMap.id_apply]

/-- Operator-level Lapid–Rallis Proposition 2(1) involution for `normIntertwineScalar`. -/
theorem normIntertwineMap_scalar_id (flip : V₁ ≃ₗ[ℂ] V₂) {eps : ℂ} {q n : ℕ} {s : ℂ}
    (hMidPos : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ) - (n : ℂ)) ≠ 0)
    (hMidNeg : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * (-s) + ((k + 1 : ℕ) : ℂ) - (n : ℂ)) ≠ 0)
    (hDenPos : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ)) ≠ 0)
    (hDenNeg : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * (-s) + ((k + 1 : ℕ) : ℂ)) ≠ 0) :
    normIntertwineMap (normIntertwineScalar eps q n (-s)) flip.symm ∘ₗ
      normIntertwineMap (normIntertwineScalar eps q n s) flip = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  rw [normIntertwineMap_comp_symm, mul_comm,
    normIntertwineScalar_inv_mul hMidPos hMidNeg hDenPos hDenNeg, one_smul, LinearMap.id_apply]

end IntertwineOperator

/-! ### 3. Convergent Doubling Zeta Series and Multiplicity-One Functional Equation -/

/-- The `k`-th Cartan/Iwasawa shell term `Φ(k) w(k) (q^{-(s + 1/2)})^k` of the doubling series. -/
noncomputable def zetaTerm (q : ℕ) (s : ℂ) (Φ w : ℕ → ℂ) (k : ℕ) : ℂ :=
  Φ k * w k * ((q : ℂ) ^ (-(s + 1 / 2))) ^ k

/-- The `k = 0` identity-shell term of `zetaTerm` is `Φ 0 * w 0` for all `q` and `s`. -/
@[scoped simp]
theorem zetaTerm_zero (q : ℕ) (s : ℂ) (Φ w : ℕ → ℂ) :
    zetaTerm q s Φ w 0 = Φ 0 * w 0 := by rw [zetaTerm, pow_zero, mul_one]

/-- Single-coset indicator sequence `deltaSeq` supported on the `k = 0` identity shell. -/
def deltaSeq : ℕ → ℂ
  | 0 => 1
  | _ + 1 => 0

/-- Evaluation of `deltaSeq` at `0`. -/
@[scoped simp]
theorem deltaSeq_zero : deltaSeq 0 = 1 := rfl

/-- Evaluation of `deltaSeq` at `k + 1`. -/
@[scoped simp]
theorem deltaSeq_succ (k : ℕ) : deltaSeq (k + 1) = 0 := rfl

/-- For `deltaSeq`, the doubling zeta series converges to `w 0` for every `q` and `s`. -/
theorem hasSum_zetaTerm_deltaSeq (q : ℕ) (s : ℂ) (w : ℕ → ℂ) :
    HasSum (zetaTerm q s deltaSeq w) (w 0) := by
  have hsingle : HasSum (zetaTerm q s deltaSeq w) (zetaTerm q s deltaSeq w 0) := by
    refine hasSum_single 0 fun k hk ↦ ?_
    cases k with
    | zero => exact False.elim (hk rfl)
    | succ _ => simp only [zetaTerm, deltaSeq_succ, zero_mul]
  simpa only [zetaTerm_zero, deltaSeq_zero, one_mul] using hsingle

/-- Single-coset nonvanishing: whenever `w 0 ≠ 0`, any sum `Z` of `zetaTerm q s deltaSeq w`
is strictly nonzero (`Z = w 0 ≠ 0`). -/
theorem zetaTerm_deltaSeq_ne_zero {q : ℕ} {s : ℂ} {w : ℕ → ℂ} {Z : ℂ}
    (hZ : HasSum (zetaTerm q s deltaSeq w) Z) (hw : w 0 ≠ 0) : Z ≠ 0 :=
  hZ.unique (hasSum_zetaTerm_deltaSeq q s w) ▸ hw

/-- Linearity of `HasSum (zetaTerm q s Φ w)` in the section argument `Φ`. -/
theorem hasSum_zetaTerm_linear_left {q : ℕ} {s : ℂ} (c₁ c₂ : ℂ)
    {Φ₁ Φ₂ w : ℕ → ℂ} {Z₁ Z₂ : ℂ}
    (h₁ : HasSum (zetaTerm q s Φ₁ w) Z₁) (h₂ : HasSum (zetaTerm q s Φ₂ w) Z₂) :
    HasSum (zetaTerm q s (c₁ • Φ₁ + c₂ • Φ₂) w) (c₁ * Z₁ + c₂ * Z₂) := by
  have hpt : zetaTerm q s (c₁ • Φ₁ + c₂ • Φ₂) w =
      fun k ↦ c₁ * zetaTerm q s Φ₁ w k + c₂ * zetaTerm q s Φ₂ w k := by
    ext k
    simp only [zetaTerm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact hpt ▸ (h₁.const_smul c₁).add (h₂.const_smul c₂)

/-- Linearity of `HasSum (zetaTerm q s Φ w)` in the matrix-coefficient argument `w`. -/
theorem hasSum_zetaTerm_linear_right {q : ℕ} {s : ℂ} (c₁ c₂ : ℂ)
    {Φ w₁ w₂ : ℕ → ℂ} {Z₁ Z₂ : ℂ}
    (h₁ : HasSum (zetaTerm q s Φ w₁) Z₁) (h₂ : HasSum (zetaTerm q s Φ w₂) Z₂) :
    HasSum (zetaTerm q s Φ (c₁ • w₁ + c₂ • w₂)) (c₁ * Z₁ + c₂ * Z₂) := by
  have hpt : zetaTerm q s Φ (c₁ • w₁ + c₂ • w₂) =
      fun k ↦ c₁ * zetaTerm q s Φ w₁ k + c₂ * zetaTerm q s Φ w₂ k := by
    ext k
    simp only [zetaTerm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact hpt ▸ (h₁.const_smul c₁).add (h₂.const_smul c₂)

/-- Geometric matrix-coefficient bounds imply absolute and norm summability of `zetaTerm`. -/
theorem summable_zetaTerm_geom (q : ℕ) (s : ℂ) (Φ w : ℕ → ℂ) (C R : ℝ)
    (hR : 0 ≤ R) (hbound : ∀ k : ℕ, ‖Φ k * w k‖ ≤ C * R ^ k)
    (hratio : R * ‖(q : ℂ) ^ (-(s + 1 / 2))‖ < 1) :
    Summable (fun k ↦ ‖zetaTerm q s Φ w k‖) ∧ Summable (zetaTerm q s Φ w) := by
  let r : ℝ := R * ‖(q : ℂ) ^ (-(s + 1 / 2))‖
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg hR (norm_nonneg _))]
    exact hratio
  have hdom : ∀ k : ℕ, ‖zetaTerm q s Φ w k‖ ≤ C * r ^ k := fun k ↦ by
    rw [zetaTerm, norm_mul, norm_pow]
    calc
      ‖Φ k * w k‖ * ‖(q : ℂ) ^ (-(s + 1 / 2))‖ ^ k
          ≤ (C * R ^ k) * ‖(q : ℂ) ^ (-(s + 1 / 2))‖ ^ k :=
            mul_le_mul_of_nonneg_right (hbound k) (pow_nonneg (norm_nonneg _) k)
      _ = C * r ^ k := by simp only [r, mul_pow, mul_assoc]
  have habs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
    ((summable_geometric_of_norm_lt_one hr1).mul_left C)
  exact ⟨habs, Summable.of_norm habs⟩

/-- Right half-plane convergence criterion for `zetaTerm` when `2 ≤ q`. -/
theorem summable_zetaTerm_halfplane {q : ℕ} (hq : 2 ≤ q) (s : ℂ) (Φ w : ℕ → ℂ)
    (C R : ℝ) (hR : 0 ≤ R) (hbound : ∀ k : ℕ, ‖Φ k * w k‖ ≤ C * R ^ k)
    (hre : R * (q : ℝ) ^ (-(s.re + 1 / 2)) < 1) :
    Summable (zetaTerm q s Φ w) := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hnorm : ‖(q : ℂ) ^ (-(s + 1 / 2))‖ = (q : ℝ) ^ (-(s.re + 1 / 2)) := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) from (Complex.ofReal_natCast q).symm,
      Complex.norm_cpow_eq_rpow_re_of_pos hqpos]
    congr 1
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.div_ofNat_re]
  exact (summable_zetaTerm_geom q s Φ w C R hR hbound (hnorm.symm ▸ hre)).2

/-- Quantitative geometric bound `‖Z‖ ≤ C / (1 - R ‖q^{-(s+1/2)}‖)` proved via `HasSum`. -/
theorem hasSum_zetaTerm_norm_le {q : ℕ} {s : ℂ} {Φ w : ℕ → ℂ} {Z : ℂ}
    (hZ : HasSum (zetaTerm q s Φ w) Z) (C R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ k : ℕ, ‖Φ k * w k‖ ≤ C * R ^ k)
    (hratio : R * ‖(q : ℂ) ^ (-(s + 1 / 2))‖ < 1) :
    ‖Z‖ ≤ C / (1 - R * ‖(q : ℂ) ^ (-(s + 1 / 2))‖) := by
  let r : ℝ := R * ‖(q : ℂ) ^ (-(s + 1 / 2))‖
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg hR (norm_nonneg _))]
    exact hratio
  have hgeom := (hasSum_geometric_of_norm_lt_one hr1).const_smul C
  rw [div_eq_mul_inv]
  refine le_of_tendsto_of_tendsto hZ.tendsto_sum_nat.norm hgeom.tendsto_sum_nat
    (Filter.Eventually.of_forall fun N ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
  rw [zetaTerm, norm_mul, norm_pow]
  calc
    ‖Φ k * w k‖ * ‖(q : ℂ) ^ (-(s + 1 / 2))‖ ^ k
        ≤ (C * R ^ k) * ‖(q : ℂ) ^ (-(s + 1 / 2))‖ ^ k :=
          mul_le_mul_of_nonneg_right (hbound k) (pow_nonneg (norm_nonneg _) k)
    _ = C * r ^ k := by simp only [r, mul_pow, mul_assoc]

section EquivarianceAndMultiplicityOne

variable {G V₁ V₂ W₁ W₂ : Type*} [Monoid G]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]

/-- `G`-equivariance predicate for a `ℂ`-linear operator `M : V₁ →ₗ[ℂ] V₂`. -/
def IsIntertwiningMap (ρ₁ : G →* (V₁ →ₗ[ℂ] V₁)) (ρ₂ : G →* (V₂ →ₗ[ℂ] V₂))
    (M : V₁ →ₗ[ℂ] V₂) : Prop :=
  ∀ (g : G) (v : V₁), M (ρ₁ g v) = ρ₂ g (M v)

/-- The identity linear map intertwines any representation `ρ` with itself. -/
theorem isIntertwiningMap_id (ρ : G →* (V₁ →ₗ[ℂ] V₁)) :
    IsIntertwiningMap ρ ρ LinearMap.id := fun _ _ ↦ rfl

/-- `G`-invariance predicate for a `ℂ`-bilinear pairing `B : V₁ →ₗ[ℂ] (W₁ →ₗ[ℂ] ℂ)`. -/
def IsEquivariantPairing (ρ : G →* (V₁ →ₗ[ℂ] V₁)) (σ : G →* (W₁ →ₗ[ℂ] W₁))
    (B : V₁ →ₗ[ℂ] (W₁ →ₗ[ℂ] ℂ)) : Prop :=
  ∀ (g : G) (v : V₁) (w : W₁), B (ρ g v) (σ g w) = B v w

/-- Pullback of a bilinear pairing `Z` along linear maps `M` and `ιW`. -/
def pullbackPairing (Z : V₂ →ₗ[ℂ] (W₂ →ₗ[ℂ] ℂ)) (M : V₁ →ₗ[ℂ] V₂)
    (ιW : W₁ →ₗ[ℂ] W₂) : V₁ →ₗ[ℂ] (W₁ →ₗ[ℂ] ℂ) where
  toFun v := (Z (M v)).comp ιW
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
      RingHom.id_apply]

/-- Pointwise evaluation of `pullbackPairing`. -/
@[scoped simp]
theorem pullbackPairing_apply (Z : V₂ →ₗ[ℂ] (W₂ →ₗ[ℂ] ℂ)) (M : V₁ →ₗ[ℂ] V₂)
    (ιW : W₁ →ₗ[ℂ] W₂) (v : V₁) (w : W₁) :
    pullbackPairing Z M ιW v w = Z (M v) (ιW w) := rfl

/-- Pulling back a `G`-equivariant pairing along `G`-intertwining operators preserves
`G`-equivariance. -/
theorem isEquivariantPairing_pullback {ρ₁ : G →* (V₁ →ₗ[ℂ] V₁)} {ρ₂ : G →* (V₂ →ₗ[ℂ] V₂)}
    {σ₁ : G →* (W₁ →ₗ[ℂ] W₁)} {σ₂ : G →* (W₂ →ₗ[ℂ] W₂)}
    {Z : V₂ →ₗ[ℂ] (W₂ →ₗ[ℂ] ℂ)} {M : V₁ →ₗ[ℂ] V₂} {ιW : W₁ →ₗ[ℂ] W₂}
    (hZ : IsEquivariantPairing ρ₂ σ₂ Z) (hM : IsIntertwiningMap ρ₁ ρ₂ M)
    (hW : IsIntertwiningMap σ₁ σ₂ ιW) :
    IsEquivariantPairing ρ₁ σ₁ (pullbackPairing Z M ιW) := fun g v w ↦ by
  rw [pullbackPairing_apply, hM g v, hW g w, hZ g (M v) (ιW w), pullbackPairing_apply]

/-- **Lapid–Rallis Proposition 2 (Local Doubling Functional Equation & Uniqueness)**:
Given `G`-equivariant zeta pairings `Z_pos` and `Z_neg`, `G`-intertwining maps `M_star` and
`wDual`, multiplicity-one proportionality onto `Z_pos`, and nonvanishing `Z_pos Φ₀ w₀ ≠ 0`,
there exists a **unique** scalar `γ : ℂ` with `Z_neg (M_star Φ) (wDual w) = γ * Z_pos Φ w`. -/
theorem existsUnique_doubling_gamma {ρ_pos : G →* (V₁ →ₗ[ℂ] V₁)}
    {ρ_neg : G →* (V₂ →ₗ[ℂ] V₂)} {σ_pos : G →* (W₁ →ₗ[ℂ] W₁)}
    {σ_neg : G →* (W₂ →ₗ[ℂ] W₂)} {Z_pos : V₁ →ₗ[ℂ] (W₁ →ₗ[ℂ] ℂ)}
    {Z_neg : V₂ →ₗ[ℂ] (W₂ →ₗ[ℂ] ℂ)} {M_star : V₁ →ₗ[ℂ] V₂} {wDual : W₁ →ₗ[ℂ] W₂}
    (hZneg : IsEquivariantPairing ρ_neg σ_neg Z_neg)
    (hM : IsIntertwiningMap ρ_pos ρ_neg M_star)
    (hW : IsIntertwiningMap σ_pos σ_neg wDual)
    (hMultOne : ∀ B : V₁ →ₗ[ℂ] (W₁ →ₗ[ℂ] ℂ),
      IsEquivariantPairing ρ_pos σ_pos B → ∃ c : ℂ, B = c • Z_pos)
    (hNonvanish : ∃ (Φ₀ : V₁) (w₀ : W₁), Z_pos Φ₀ w₀ ≠ 0) :
    ∃! γ : ℂ, ∀ (Φ : V₁) (w : W₁), Z_neg (M_star Φ) (wDual w) = γ * Z_pos Φ w := by
  obtain ⟨γ, hγ⟩ := hMultOne (pullbackPairing Z_neg M_star wDual)
    (isEquivariantPairing_pullback hZneg hM hW)
  refine ⟨γ, fun Φ w ↦ ?_, fun γ' hγ' ↦ ?_⟩
  · simpa only [pullbackPairing_apply, LinearMap.smul_apply, smul_eq_mul] using
      LinearMap.congr_fun (LinearMap.congr_fun hγ Φ) w
  · obtain ⟨Φ₀, w₀, hne⟩ := hNonvanish
    have h1 : Z_neg (M_star Φ₀) (wDual w₀) = γ * Z_pos Φ₀ w₀ := by
      simpa only [pullbackPairing_apply, LinearMap.smul_apply, smul_eq_mul] using
        LinearMap.congr_fun (LinearMap.congr_fun hγ Φ₀) w₀
    exact mul_right_cancel₀ hne ((hγ' Φ₀ w₀).symm.trans h1)

end EquivarianceAndMultiplicityOne

/-- Coordinate permutation representation of `Equiv.Perm (Fin n)` on `Fin n → ℂ`. -/
def permLinRep (n : ℕ) : Equiv.Perm (Fin n) →* ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) where
  toFun τ :=
    { toFun := fun v i ↦ v (τ⁻¹ i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ rfl

/-- Standard `ℂ`-bilinear dot pairing `(u, v) ↦ ∑ i, u i * v i` on `Fin n → ℂ`. -/
def stdDotPairing (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] ℂ) where
  toFun u :=
    { toFun := fun v ↦ ∑ i : Fin n, u i * v i
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    change (∑ i : Fin n, (u₁ i + u₂ i) * v i) =
      (∑ i : Fin n, u₁ i * v i) + ∑ i : Fin n, u₂ i * v i
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c u := LinearMap.ext fun v ↦ by
    change (∑ i : Fin n, (c * u i) * v i) = c * ∑ i : Fin n, u i * v i
    simp only [Finset.mul_sum, mul_assoc]

/-- `stdDotPairing n` is `Equiv.Perm (Fin n)`-equivariant under `permLinRep n`. -/
theorem isEquivariantPairing_stdDot (n : ℕ) :
    IsEquivariantPairing (permLinRep n) (permLinRep n) (stdDotPairing n) := fun τ u v ↦ by
  change (∑ i : Fin n, u (τ⁻¹ i) * v (τ⁻¹ i)) = ∑ i : Fin n, u i * v i
  exact Equiv.Perm.sum_comp τ⁻¹ Finset.univ (fun i ↦ u i * v i) (by simp)

/-! ### 4. Involutive Self-Duality `γ_v(1/2 - s) γ_v(s + 1/2) = ω_π(-1)` and Central Sign -/

section CentralSignSelfDuality

variable {V₁ V₂ W₁ W₂ : Type*}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
  {Z_pos : V₁ →ₗ[ℂ] (W₁ →ₗ[ℂ] ℂ)} {Z_neg : V₂ →ₗ[ℂ] (W₂ →ₗ[ℂ] ℂ)}
  {M_pos : V₁ →ₗ[ℂ] V₂} {M_neg : V₂ →ₗ[ℂ] V₁}
  {wDual_pos : W₁ →ₗ[ℂ] W₂} {wDual_neg : W₂ →ₗ[ℂ] W₁}
  {γ_pos γ_neg centralSign : ℂ}

/-- **Lapid–Rallis Proposition 2(2) (Involutive Gamma Self-Duality)**:
If `M_neg ∘ M_pos` acts by `centralSign` (`ω_π(-1)`), `wDual_neg ∘ wDual_pos` is involutive,
and `Z_pos Φ₀ w₀ ≠ 0`, then `γ_neg * γ_pos = centralSign`. -/
theorem doubling_gamma_self_duality
    (hFE_pos : ∀ (Φ : V₁) (w : W₁), Z_neg (M_pos Φ) (wDual_pos w) = γ_pos * Z_pos Φ w)
    (hFE_neg : ∀ (Ψ : V₂) (u : W₂), Z_pos (M_neg Ψ) (wDual_neg u) = γ_neg * Z_neg Ψ u)
    (hM_inv : ∀ Φ : V₁, M_neg (M_pos Φ) = centralSign • Φ)
    (hW_inv : ∀ w : W₁, wDual_neg (wDual_pos w) = w)
    {Φ₀ : V₁} {w₀ : W₁} (hZ₀ : Z_pos Φ₀ w₀ ≠ 0) : γ_neg * γ_pos = centralSign := by
  have hiter : Z_pos (M_neg (M_pos Φ₀)) (wDual_neg (wDual_pos w₀)) =
      (γ_neg * γ_pos) * Z_pos Φ₀ w₀ := by
    rw [hFE_neg (M_pos Φ₀) (wDual_pos w₀), hFE_pos Φ₀ w₀, mul_assoc]
  rw [hM_inv Φ₀, hW_inv w₀, map_smul, LinearMap.smul_apply, smul_eq_mul] at hiter
  exact mul_right_cancel₀ hZ₀ hiter.symm

/-- Nonvanishing and reciprocal formula for local doubling gamma factors (`centralSign ≠ 0`). -/
theorem doubling_gamma_ne_zero
    (hFE_pos : ∀ (Φ : V₁) (w : W₁), Z_neg (M_pos Φ) (wDual_pos w) = γ_pos * Z_pos Φ w)
    (hFE_neg : ∀ (Ψ : V₂) (u : W₂), Z_pos (M_neg Ψ) (wDual_neg u) = γ_neg * Z_neg Ψ u)
    (hM_inv : ∀ Φ : V₁, M_neg (M_pos Φ) = centralSign • Φ)
    (hW_inv : ∀ w : W₁, wDual_neg (wDual_pos w) = w)
    {Φ₀ : V₁} {w₀ : W₁} (hZ₀ : Z_pos Φ₀ w₀ ≠ 0) (hSign : centralSign ≠ 0) :
    γ_pos ≠ 0 ∧ γ_neg ≠ 0 ∧ γ_neg = centralSign * γ_pos⁻¹ := by
  have hprod := doubling_gamma_self_duality hFE_pos hFE_neg hM_inv hW_inv hZ₀
  have hne : γ_neg * γ_pos ≠ 0 := hprod ▸ hSign
  have hpos : γ_pos ≠ 0 := right_ne_zero_of_mul hne
  exact ⟨hpos, left_ne_zero_of_mul hne, (eq_mul_inv_iff_mul_eq₀ hpos).mpr hprod⟩

end CentralSignSelfDuality

/-- Applying `siegelSignedSwapEquiv` twice negates every vector, realizing `w_n^2 = -I_{2n}`. -/
theorem siegelSignedSwap_sq_neg {n : ℕ} {R : Type*} [Ring R] (v : Fin n ⊕ Fin n → R) :
    siegelSignedSwapEquiv n R (siegelSignedSwapEquiv n R v) = -v :=
  funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)

/-- Composing `normIntertwineMap` with `siegelSignedSwapEquiv` twice acts by `-(mNeg * mPos)`. -/
theorem normIntertwine_signedSwap_sq (n : ℕ) (mNeg mPos : ℂ) (v : Fin n ⊕ Fin n → ℂ) :
    (normIntertwineMap mNeg (siegelSignedSwapEquiv n ℂ) ∘ₗ
      normIntertwineMap mPos (siegelSignedSwapEquiv n ℂ)) v = (-(mNeg * mPos)) • v := by
  simp only [LinearMap.coe_comp, Function.comp_apply, normIntertwineMap_apply, map_smul,
    siegelSignedSwap_sq_neg, smul_neg, smul_smul, neg_smul]
  rw [mul_comm]

/-- Over `[Field K] [CharZero K]`, any involutive central operator `T` (`T (T v) = v`) decomposes
`v` into `+1` and `-1` central-sign eigenvectors `(2 : K)⁻¹ • (v ± T v)`. -/
theorem centralParity_decomp {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {T : V →ₗ[K] V} (hT : ∀ x : V, T (T x) = x) (v : V) :
    (2 : K)⁻¹ • (v + T v) + (2 : K)⁻¹ • (v - T v) = v ∧
      T ((2 : K)⁻¹ • (v + T v)) = (2 : K)⁻¹ • (v + T v) ∧
      T ((2 : K)⁻¹ • (v - T v)) = -((2 : K)⁻¹ • (v - T v)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← smul_add]
    have hsum : (v + T v) + (v - T v) = (2 : K) • v := by rw [add_add_sub_cancel, two_smul]
    rw [hsum, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := K)), one_smul]
  · simp only [map_smul, map_add, hT v, add_comm v (T v)]
  · simp only [map_smul, map_sub, hT v, ← smul_neg, neg_sub]

/-! ### 5. Unramified Rank-`n` Satake Doubling Gamma Formula and Ramanujan Holomorphy -/

/-- Degree-`2` Satake Euler polynomial `(1 - z q^{-w})(1 - eps z⁻¹ q^{-w})`. -/
noncomputable def satakeEulerDenom (eps : ℂ) (q : ℕ) (z : ℂˣ) (w : ℂ) : ℂ :=
  (1 - (z : ℂ) * (q : ℂ) ^ (-w)) * (1 - eps * ((z⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-w))

/-- At `eps = -1` and `z = 1`, `satakeEulerDenom` simplifies to `1 - (q^{-w})^2`. -/
theorem satakeEulerDenom_inert_one (q : ℕ) (w : ℂ) :
    satakeEulerDenom (-1) q 1 w = 1 - ((q : ℂ) ^ (-w)) ^ 2 := by
  simp only [satakeEulerDenom, inv_one, Units.val_one]
  ring

/-- Unramified rank-`n` local standard `L`-factor `∏_i (satakeEulerDenom eps q (α i) w)⁻¹`. -/
noncomputable def unramLocalL (eps : ℂ) (q n : ℕ) (α : Fin n → ℂˣ) (w : ℂ) : ℂ :=
  ∏ i : Fin n, (satakeEulerDenom eps q (α i) w)⁻¹

/-- `unramLocalL` is nonzero whenever all `n` Satake Euler denominators are nonzero. -/
theorem unramLocalL_ne_zero {eps : ℂ} {q n : ℕ} {α : Fin n → ℂˣ} {w : ℂ}
    (h : ∀ i : Fin n, satakeEulerDenom eps q (α i) w ≠ 0) :
    unramLocalL eps q n α w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (h i)

/-- Unramified spherical doubling zeta value `Z_v(s, α) = L_v(s + 1/2, α) / b_n(s)`. -/
noncomputable def unramDoublingZeta (eps : ℂ) (q n : ℕ) (α : Fin n → ℂˣ) (s : ℂ) : ℂ :=
  unramLocalL eps q n α (s + 1 / 2) / siegelDenomFactor eps q n s

/-- Unramified rank-`n` local doubling gamma factor `γ_v(s + 1/2, π_v, ψ_v)`. -/
noncomputable def unramDoublingGamma (eps : ℂ) (q n : ℕ) (α : Fin n → ℂˣ) (s : ℂ) : ℂ :=
  ∏ i : Fin n,
    satakeEulerDenom eps q (α i) (s + 1 / 2) / satakeEulerDenom eps q ((α i)⁻¹) (1 / 2 - s)

/-- On the punctured locus, `unramDoublingGamma` equals `L_v(1/2 - s, α⁻¹) / L_v(s + 1/2, α)`. -/
theorem unramDoublingGamma_eq_l_ratio {eps : ℂ} {q n : ℕ} {α : Fin n → ℂˣ} {s : ℂ}
    (hPos : ∀ i : Fin n, satakeEulerDenom eps q (α i) (s + 1 / 2) ≠ 0)
    (hNeg : ∀ i : Fin n, satakeEulerDenom eps q ((α i)⁻¹) (1 / 2 - s) ≠ 0) :
    unramDoublingGamma eps q n α s =
      unramLocalL eps q n (fun i ↦ (α i)⁻¹) (1 / 2 - s) / unramLocalL eps q n α (s + 1 / 2) := by
  rw [unramDoublingGamma, unramLocalL, unramLocalL, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  set p := satakeEulerDenom eps q (α i) (s + 1 / 2)
  set m := satakeEulerDenom eps q ((α i)⁻¹) (1 / 2 - s)
  have hp : p ≠ 0 := hPos i
  have hm : m ≠ 0 := hNeg i
  field_simp [hp, hm]

/-- **Unramified Doubling Functional Equation**: multiplying `unramDoublingZeta` at `(s, α)` by
`unramDoublingGamma` recovers `normIntertwineScalar * unramDoublingZeta` at `(-s, α⁻¹)`. -/
theorem unramDoublingZeta_func_eq {eps : ℂ} {q n : ℕ} {α : Fin n → ℂˣ} {s : ℂ}
    (hPos : ∀ i : Fin n, satakeEulerDenom eps q (α i) (s + 1 / 2) ≠ 0)
    (hNeg : ∀ i : Fin n, satakeEulerDenom eps q ((α i)⁻¹) (1 / 2 - s) ≠ 0)
    (hMid : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ) - (n : ℂ)) ≠ 0)
    (hDenPos : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ)) ≠ 0)
    (hDenNeg : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * (-s) + ((k + 1 : ℕ) : ℂ)) ≠ 0) :
    normIntertwineScalar eps q n s * unramDoublingZeta eps q n (fun i ↦ (α i)⁻¹) (-s) =
      unramDoublingGamma eps q n α s * unramDoublingZeta eps q n α s := by
  rw [normIntertwineScalar_eq_ratio hMid, unramDoublingGamma_eq_l_ratio hPos hNeg,
    unramDoublingZeta, unramDoublingZeta, show -s + (1 : ℂ) / 2 = 1 / 2 - s by ring]
  set bPos := siegelDenomFactor eps q n s
  set bNeg := siegelDenomFactor eps q n (-s)
  set LPos := unramLocalL eps q n α (s + 1 / 2)
  have hbPos : bPos ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ localHeckeFactor_ne_zero (hDenPos k hk)
  have hbNeg : bNeg ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ localHeckeFactor_ne_zero (hDenNeg k hk)
  have hLPos : LPos ≠ 0 := unramLocalL_ne_zero hPos
  field_simp [hbPos, hbNeg, hLPos]

/-- Weyl permutation symmetry of `unramDoublingGamma` and `unramDoublingZeta` under
`Equiv.Perm (Fin n)`. -/
theorem unramDoublingGamma_perm (eps : ℂ) (q n : ℕ) (α : Fin n → ℂˣ)
    (σ : Equiv.Perm (Fin n)) (s : ℂ) :
    unramDoublingGamma eps q n (α ∘ σ) s = unramDoublingGamma eps q n α s ∧
      unramDoublingZeta eps q n (α ∘ σ) s = unramDoublingZeta eps q n α s := by
  refine ⟨Fintype.prod_equiv σ
    (fun i ↦ satakeEulerDenom eps q (α (σ i)) (s + 1 / 2) /
      satakeEulerDenom eps q ((α (σ i))⁻¹) (1 / 2 - s))
    (fun i ↦ satakeEulerDenom eps q (α i) (s + 1 / 2) /
      satakeEulerDenom eps q ((α i)⁻¹) (1 / 2 - s)) (fun _ ↦ rfl), ?_⟩
  simp only [unramDoublingZeta, unramLocalL]
  congr 1
  exact Fintype.prod_equiv σ (fun i ↦ (satakeEulerDenom eps q (α (σ i)) (s + 1 / 2))⁻¹)
    (fun i ↦ (satakeEulerDenom eps q (α i) (s + 1 / 2))⁻¹) (fun _ ↦ rfl)

/-- Involutive inversion identity `γ_v(1/2 - s, α⁻¹) * γ_v(s + 1/2, α) = 1`. -/
theorem unramDoublingGamma_inv_mul {eps : ℂ} {q n : ℕ} {α : Fin n → ℂˣ} {s : ℂ}
    (hPos : ∀ i : Fin n, satakeEulerDenom eps q (α i) (s + 1 / 2) ≠ 0)
    (hNeg : ∀ i : Fin n, satakeEulerDenom eps q ((α i)⁻¹) (1 / 2 - s) ≠ 0) :
    unramDoublingGamma eps q n (fun i ↦ (α i)⁻¹) (-s) * unramDoublingGamma eps q n α s = 1 := by
  rw [unramDoublingGamma, unramDoublingGamma, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [inv_inv, show -s + (1 : ℂ) / 2 = 1 / 2 - s by ring,
    show (1 : ℂ) / 2 - (-s) = s + 1 / 2 by ring]
  set p := satakeEulerDenom eps q (α i) (s + 1 / 2)
  set m := satakeEulerDenom eps q ((α i)⁻¹) (1 / 2 - s)
  have hp : p ≠ 0 := hPos i
  have hm : m ≠ 0 := hNeg i
  field_simp [hp, hm]

/-- Tempered / Ramanujan unit-circle condition `‖(α i : ℂ)‖ = 1` on a Satake tuple. -/
def IsTemperedSatake {n : ℕ} (α : Fin n → ℂˣ) : Prop := ∀ i : Fin n, ‖((α i : ℂˣ) : ℂ)‖ = 1

/-- The trivial Satake tuple `i ↦ 1` is tempered. -/
theorem isTemperedSatake_ones (n : ℕ) : IsTemperedSatake (fun _ : Fin n ↦ (1 : ℂˣ)) := fun _ ↦ by
  simp only [Units.val_one, norm_one]

/-- Contragredient inversion preserves temperedness of Satake tuples. -/
theorem isTemperedSatake_inv {n : ℕ} {α : Fin n → ℂˣ} (hα : IsTemperedSatake α) :
    IsTemperedSatake (fun i ↦ (α i)⁻¹) := fun i ↦ by
  rw [Units.val_inv_eq_inv_val, norm_inv, hα i, inv_one]

/-- For tempered `α`, `2 ≤ q`, `IsQuadraticSign eps`, and `0 < w.re`, `satakeEulerDenom ≠ 0`. -/
theorem satakeEulerDenom_ne_zero_re {eps : ℂ} (heps : IsQuadraticSign eps)
    {q n : ℕ} (hq : 2 ≤ q) {α : Fin n → ℂˣ} (hα : IsTemperedSatake α)
    (i : Fin n) {w : ℂ} (hw : 0 < w.re) :
    satakeEulerDenom eps q (α i) w ≠ 0 := by
  have hlt : ‖(q : ℂ) ^ (-w)‖ < 1 := cpow_norm_lt hq hw
  have hf1 : 1 - ((α i : ℂˣ) : ℂ) * (q : ℂ) ^ (-w) ≠ 0 := fun h0 ↦ by
    have hn : ‖((α i : ℂˣ) : ℂ) * (q : ℂ) ^ (-w)‖ = 1 := by
      rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, hα i, one_mul] at hn
    exact (ne_of_lt hlt) hn
  have hf2 : 1 - eps * (((α i)⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-w) ≠ 0 := fun h0 ↦ by
    have hn : ‖eps * (((α i)⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-w)‖ = 1 := by
      rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, norm_mul, isQuadraticSign_norm_eq_one heps, (isTemperedSatake_inv hα) i, mul_one,
      one_mul] at hn
    exact (ne_of_lt hlt) hn
  exact mul_ne_zero hf1 hf2

/-- Ramanujan half-plane nonvanishing (`-1/2 < s.re`) and critical strip holomorphy
(`-1/2 < s.re < 1/2`) for tempered Satake tuples. -/
theorem unramDoublingGamma_strip_nz {eps : ℂ} (heps : IsQuadraticSign eps)
    {q n : ℕ} (hq : 2 ≤ q) {α : Fin n → ℂˣ} (hα : IsTemperedSatake α)
    {s : ℂ} (hlo : -1 / 2 < s.re) (hhi : s.re < 1 / 2) :
    unramLocalL eps q n α (s + 1 / 2) ≠ 0 ∧ unramDoublingGamma eps q n α s ≠ 0 := by
  have hw_pos : 0 < (s + 1 / 2).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re]
    linarith
  have hw_neg : 0 < ((1 : ℂ) / 2 - s).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]
    linarith
  refine ⟨unramLocalL_ne_zero fun i ↦ satakeEulerDenom_ne_zero_re heps hq hα i hw_pos,
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero
      (satakeEulerDenom_ne_zero_re heps hq hα i hw_pos)
      (satakeEulerDenom_ne_zero_re heps hq (isTemperedSatake_inv hα) i hw_neg)⟩

/-! ### 6. Closed Ground Realizations (`q = 3, 5`, Ranks `1, 2, 3`) and `3` Counterexamples -/

/-- Concrete `4 × 4` (`n = 2`) Siegel Weyl matrix over `ℚ`. -/
def siegelWeylFourRat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ := siegelWeyl 2 ℚ

/-- Closed `4 × 4` verification of `w_2^2 = -I_4`, `det(w_2) = 1`, and skew-form preservation. -/
theorem siegelWeylFourRat_props :
    siegelWeylFourRat ^ 2 = -1 ∧ siegelWeylFourRat.det = 1 ∧
      (siegelWeylFourRat)ᴴ * siegelSkewForm 2 ℚ * siegelWeylFourRat = siegelSkewForm 2 ℚ :=
  ⟨siegelWeyl_sq 2 ℚ, siegelWeyl_det 2 ℚ, siegelWeyl_preserves_skew 2 ℚ⟩

/-- Concrete invertible `2 × 2` diagonal matrix unit `diag(2, 3)` over `ℚ`. -/
def diagLeviUnitTwoRat : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := Matrix.diagonal ![2, 3]
  inv := Matrix.diagonal ![1 / 2, 1 / 3]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩))
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩))

/-- Concrete `4 × 4` (`n = 2`) Siegel Levi matrix `diag(2, 3, 1/2, 1/3)` over `ℚ`. -/
noncomputable def siegelLeviFourRat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  siegelLevi diagLeviUnitTwoRat

/-- Closed `4 × 4` verification of `det(a_0) = 6`, skew-form preservation, and `det(M_4) = 1`. -/
theorem siegelLeviFourRat_props :
    diagLeviUnitTwoRat.1.det = 6 ∧
      (siegelLeviFourRat)ᴴ * siegelSkewForm 2 ℚ * siegelLeviFourRat = siegelSkewForm 2 ℚ ∧
      siegelLeviFourRat.det = 1 := by
  have hdet6 : diagLeviUnitTwoRat.1.det = 6 := by
    change (Matrix.diagonal ![(2 : ℚ), 3]).det = 6
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  refine ⟨hdet6, siegelLevi_preserves_skew diagLeviUnitTwoRat, ?_⟩
  rw [siegelLeviFourRat, siegelLevi, inv_eq_nonsing, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_conjTranspose, star_trivial, hdet6,
    show (diagLeviUnitTwoRat⁻¹).1.det = 1 / 6 by
      change (Matrix.diagonal ![(1 : ℚ) / 2, 1 / 3]).det = 1 / 6
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      norm_num]
  norm_num

/-- Concrete symmetric `2 × 2` matrix `[[3, 2], [2, 5]]` over `ℚ`. -/
def symmTwoRat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![3, 2], ![2, 5]]

/-- Concrete `4 × 4` (`n = 2`) Siegel unipotent matrix `[[I_2, B], [0, I_2]]` over `ℚ`. -/
def siegelUnipFourRat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ := siegelUnip symmTwoRat

/-- Closed `4 × 4` verification of `B_0^T = B_0`, skew-form preservation, and `det(U_4) = 1`. -/
theorem siegelUnipFourRat_props :
    (symmTwoRat)ᴴ = symmTwoRat ∧
      (siegelUnipFourRat)ᴴ * siegelSkewForm 2 ℚ * siegelUnipFourRat = siegelSkewForm 2 ℚ ∧
      siegelUnipFourRat.det = 1 := by
  have hB : (symmTwoRat)ᴴ = symmTwoRat := Matrix.ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)
  exact ⟨hB, siegelUnip_preserves_skew hB, siegelUnip_det symmTwoRat⟩

private theorem cpow_neg_nat (q m : ℕ) : (q : ℂ) ^ (-(m : ℕ) : ℂ) = ((q : ℂ) ^ m)⁻¹ := by
  rw [Complex.cpow_neg, Complex.cpow_natCast]

/-- Closed rank-`1`, `q = 3`, `s = 1` split Gindikin–Karpelevich intertwining value. -/
noncomputable def gkRatioRankOneQ3Val : ℂ := gkIntertwineRatio 1 3 1 1

/-- Exact rational evaluation `gkIntertwineRatio 1 3 1 1 = 13 / 12`. -/
theorem gkRatioRankOneQ3Val_eq : gkRatioRankOneQ3Val = 13 / 12 := by
  rw [gkRatioRankOneQ3Val, gkIntertwineRatio, Finset.prod_range_one, localHeckeFactor,
    localHeckeFactor,
    show -(2 * (1 : ℂ) + ((0 + 1 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) = -((2 : ℕ) : ℂ) by norm_num,
    show -(2 * (1 : ℂ) + ((0 + 1 : ℕ) : ℂ)) = -((3 : ℕ) : ℂ) by norm_num,
    cpow_neg_nat 3 2, cpow_neg_nat 3 3]
  norm_num

/-- Closed rank-`2`, `q = 3`, `s = 1` inert Gindikin–Karpelevich intertwining value. -/
noncomputable def gkRatioRankTwoQ3Val : ℂ := gkIntertwineRatio (-1) 3 2 1

/-- Exact rational evaluation `gkIntertwineRatio (-1) 3 2 1 = 70 / 81`. -/
theorem gkRatioRankTwoQ3Val_eq : gkRatioRankTwoQ3Val = 70 / 81 := by
  rw [gkRatioRankTwoQ3Val, gkIntertwineRatio, Finset.prod_range_succ, Finset.prod_range_one]
  simp only [localHeckeFactor]
  rw [show -(2 * (1 : ℂ) + ((0 + 1 : ℕ) : ℂ) - ((2 : ℕ) : ℂ)) = -((1 : ℕ) : ℂ) by norm_num,
    show -(2 * (1 : ℂ) + ((0 + 1 : ℕ) : ℂ)) = -((3 : ℕ) : ℂ) by norm_num,
    show -(2 * (1 : ℂ) + ((1 + 1 : ℕ) : ℂ) - ((2 : ℕ) : ℂ)) = -((2 : ℕ) : ℂ) by norm_num,
    show -(2 * (1 : ℂ) + ((1 + 1 : ℕ) : ℂ)) = -((4 : ℕ) : ℂ) by norm_num,
    cpow_neg_nat 3 1, cpow_neg_nat 3 3, cpow_neg_nat 3 2, cpow_neg_nat 3 4]
  norm_num

/-- Closed rank-`3`, `q = 5`, `s = 2` split Gindikin–Karpelevich intertwining value. -/
noncomputable def gkRatioRankThreeQ5Val : ℂ := gkIntertwineRatio 1 5 3 2

/-- Exact rational evaluation of `gkIntertwineRatio 1 5 3 2` at `q = 5`, rank `3`, `s = 2`. -/
theorem gkRatioRankThreeQ5Val_eq :
    gkRatioRankThreeQ5Val = (3124 * 126 * 78124) / (24 * 624 * 1953125) := by
  rw [gkRatioRankThreeQ5Val, gkIntertwineRatio, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one]
  simp only [localHeckeFactor, one_pow, one_mul]
  rw [show -(2 * (2 : ℂ) + ((0 + 1 : ℕ) : ℂ) - ((3 : ℕ) : ℂ)) = -((2 : ℕ) : ℂ) by norm_num,
    show -(2 * (2 : ℂ) + ((0 + 1 : ℕ) : ℂ)) = -((5 : ℕ) : ℂ) by norm_num,
    show -(2 * (2 : ℂ) + ((1 + 1 : ℕ) : ℂ) - ((3 : ℕ) : ℂ)) = -((3 : ℕ) : ℂ) by norm_num,
    show -(2 * (2 : ℂ) + ((1 + 1 : ℕ) : ℂ)) = -((6 : ℕ) : ℂ) by norm_num,
    show -(2 * (2 : ℂ) + ((2 + 1 : ℕ) : ℂ) - ((3 : ℕ) : ℂ)) = -((4 : ℕ) : ℂ) by norm_num,
    show -(2 * (2 : ℂ) + ((2 + 1 : ℕ) : ℂ)) = -((7 : ℕ) : ℂ) by norm_num,
    cpow_neg_nat 5 2, cpow_neg_nat 5 5, cpow_neg_nat 5 3, cpow_neg_nat 5 6, cpow_neg_nat 5 4,
    cpow_neg_nat 5 7]
  norm_num

/-- Closed rank-`1`, `q = 3`, `s = 1` inert unramified doubling gamma value. -/
noncomputable def gammaRankOneQ3Val : ℂ := unramDoublingGamma (-1) 3 1 (fun _ ↦ 1) 1

/-- Exact rational evaluation `unramDoublingGamma (-1) 3 1 (fun _ ↦ 1) 1 = -13 / 27`. -/
theorem gammaRankOneQ3Val_eq : gammaRankOneQ3Val = -13 / 27 := by
  rw [gammaRankOneQ3Val, unramDoublingGamma, Fin.prod_univ_one, inv_one,
    satakeEulerDenom_inert_one, satakeEulerDenom_inert_one, ← Complex.cpow_mul_nat,
    ← Complex.cpow_mul_nat,
    show -((1 : ℂ) + 1 / 2) * ((2 : ℕ) : ℂ) = -((3 : ℕ) : ℂ) by norm_num,
    show -((1 : ℂ) / 2 - 1) * ((2 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) by norm_num,
    cpow_neg_nat 3 3, Complex.cpow_natCast]
  norm_num

/-- Invertible Gaussian-integer Satake unit `1 + i ∈ ℂˣ`. -/
noncomputable def gaussUnitPlus : ℂˣ :=
  Units.mk0 (1 + Complex.I) fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.zero_im] at him
    exact one_ne_zero him

/-- Rank-`2` Gaussian-rational Satake tuple `(1 + i, -(1 + i))`. -/
noncomputable def gaussSatakeTwo : Fin 2 → ℂˣ := ![gaussUnitPlus, -gaussUnitPlus]

/-- Closed rank-`2`, `q = 3`, `s = 1` split Gaussian-rational doubling gamma value. -/
noncomputable def gammaRankTwoGaussQ3Val : ℂ := unramDoublingGamma 1 3 2 gaussSatakeTwo 1

private theorem pair_satake_prod (z : ℂˣ) (q : ℕ) (w : ℂ) :
    satakeEulerDenom 1 q z w * satakeEulerDenom 1 q (-z) w =
      (1 - (z : ℂ) ^ 2 * ((q : ℂ) ^ (-w)) ^ 2) *
        (1 - (((z⁻¹ : ℂˣ) : ℂ)) ^ 2 * ((q : ℂ) ^ (-w)) ^ 2) := by
  simp only [satakeEulerDenom, Units.val_neg, inv_neg, one_mul]
  ring

/-- Exact non-real Gaussian-rational evaluation of `gammaRankTwoGaussQ3Val` in `ℚ(i) \ ℝ`. -/
theorem gammaRankTwoGaussQ3Val_eq :
    gaussSatakeTwo 0 = gaussUnitPlus ∧
      ((gaussUnitPlus : ℂˣ) : ℂ) ^ 2 = 2 * Complex.I ∧
      gammaRankTwoGaussQ3Val =
        (730 / 729 - (1 / 18 : ℂ) * Complex.I) / (10 - (9 / 2 : ℂ) * Complex.I) ∧
      gammaRankTwoGaussQ3Val.im = 1280 / 38961 := by
  have hz2 : ((gaussUnitPlus : ℂˣ) : ℂ) ^ 2 = 2 * Complex.I := by
    change (1 + Complex.I) ^ 2 = 2 * Complex.I
    linear_combination Complex.I_sq
  have hinv2 : (((gaussUnitPlus⁻¹ : ℂˣ) : ℂ)) ^ 2 = -(1 / 2 : ℂ) * Complex.I := by
    rw [Units.val_inv_eq_inv_val, inv_pow, hz2]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -Complex.I_sq)
  have hquad : ∀ X2 : ℂ, (1 - (2 * Complex.I) * X2) * (1 - (-(1 / 2 : ℂ) * Complex.I) * X2) =
      1 - (3 / 2 : ℂ) * Complex.I * X2 + X2 ^ 2 :=
    fun X2 ↦ by linear_combination -X2 ^ 2 * Complex.I_sq
  have hp3 : (((3 : ℕ) : ℂ) ^ (-((1 : ℂ) + 1 / 2))) ^ 2 = (27 : ℂ)⁻¹ := by
    rw [← Complex.cpow_mul_nat,
      show -((1 : ℂ) + 1 / 2) * ((2 : ℕ) : ℂ) = -((3 : ℕ) : ℂ) by norm_num, cpow_neg_nat 3 3]
    norm_num
  have hm3 : (((3 : ℕ) : ℂ) ^ (-((1 : ℂ) / 2 - 1))) ^ 2 = 3 := by
    rw [← Complex.cpow_mul_nat,
      show -((1 : ℂ) / 2 - 1) * ((2 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    norm_num
  have hmain : gammaRankTwoGaussQ3Val =
      (730 / 729 - (1 / 18 : ℂ) * Complex.I) / (10 - (9 / 2 : ℂ) * Complex.I) := by
    rw [gammaRankTwoGaussQ3Val, unramDoublingGamma, Finset.prod_div_distrib,
      Fin.prod_univ_two, Fin.prod_univ_two]
    change (satakeEulerDenom 1 3 gaussUnitPlus (1 + 1 / 2) *
        satakeEulerDenom 1 3 (-gaussUnitPlus) (1 + 1 / 2)) /
      (satakeEulerDenom 1 3 (gaussUnitPlus⁻¹) (1 / 2 - 1) *
        satakeEulerDenom 1 3 (-(gaussUnitPlus⁻¹)) (1 / 2 - 1)) = _
    rw [pair_satake_prod, pair_satake_prod, inv_inv, hz2, hinv2]
    nth_rw 2 [mul_comm (1 - _ * _) (1 - _ * _)]
    rw [hquad, hquad, hp3, hm3]
    ring
  refine ⟨rfl, hz2, hmain, ?_⟩
  have hden : (10 - (9 / 2 : ℂ) * Complex.I) ≠ 0 := fun hz ↦ by
    have hre := congrArg Complex.re hz
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
      Complex.zero_re] at hre
    norm_num at hre
  have hrect : (730 / 729 - (1 / 18 : ℂ) * Complex.I) / (10 - (9 / 2 : ℂ) * Complex.I) =
      (29929 : ℂ) / (2916 * (481 / 4)) + ((1280 : ℂ) / 38961) * Complex.I :=
    (div_eq_iff hden).mpr (by linear_combination (5760 / 38961 : ℂ) * Complex.I_sq)
  rw [hmain, hrect]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero]
  norm_num

/-- Closed rank-`3`, `q = 5`, `s = 1` inert unramified doubling gamma value. -/
noncomputable def gammaRankThreeQ5Val : ℂ := unramDoublingGamma (-1) 5 3 (fun _ ↦ 1) 1

/-- Exact rational evaluation `unramDoublingGamma (-1) 5 3 (fun _ ↦ 1) 1 = -29791 / 1953125`. -/
theorem gammaRankThreeQ5Val_eq : gammaRankThreeQ5Val = -29791 / 1953125 := by
  rw [gammaRankThreeQ5Val, unramDoublingGamma, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_one, satakeEulerDenom_inert_one, satakeEulerDenom_inert_one,
    ← Complex.cpow_mul_nat, ← Complex.cpow_mul_nat,
    show -((1 : ℂ) + 1 / 2) * ((2 : ℕ) : ℂ) = -((3 : ℕ) : ℂ) by norm_num,
    show -((1 : ℂ) / 2 - 1) * ((2 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) by norm_num,
    cpow_neg_nat 5 3, Complex.cpow_natCast]
  norm_num

/-- Polynomial Euler denominator of the unnormalized Gindikin–Karpelevich intertwining ratio. -/
noncomputable def gkUnnormDenom (eps : ℂ) (q n : ℕ) (s : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n, localHeckeDenom eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ) - (n : ℂ))

/-- Polynomial Euler numerator of the unnormalized Gindikin–Karpelevich intertwining ratio. -/
noncomputable def gkUnnormNumer (eps : ℂ) (q n : ℕ) (s : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n, localHeckeDenom eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ))

/-- On the non-polar locus, `gkIntertwineRatio` equals `gkUnnormNumer / gkUnnormDenom`. -/
theorem gkIntertwineRatio_eq_div {eps : ℂ} {q n : ℕ} {s : ℂ}
    (hD : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ) - (n : ℂ)) ≠ 0)
    (hN : ∀ k ∈ Finset.range n,
      localHeckeDenom eps q (k + 1) (2 * s + ((k + 1 : ℕ) : ℂ)) ≠ 0) :
    gkIntertwineRatio eps q n s = gkUnnormNumer eps q n s / gkUnnormDenom eps q n s := by
  rw [gkIntertwineRatio, gkUnnormNumer, gkUnnormDenom, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  simp only [localHeckeFactor, localHeckeDenom]
  have hd := hD k hk
  have hn := hN k hk
  field_simp [hd, hn]

/-- **Sharpness Counterexample 1 (Necessity of Lapid–Rallis Normalization)**:
At `q = 3`, `gkUnnormDenom` vanishes at `s = 0` (`n = 1`) and `s = 1/2` (`n = 2`), and at
`2s = n` (`n = 2, s = 1`) `localHeckeDenom 1 3 2 (-2s + 2) = 0`, while `gkUnnormNumer ≠ 0`. -/
theorem gkUnnormDenom_poles_sharp :
    gkUnnormDenom 1 3 1 0 = 0 ∧ gkUnnormDenom 1 3 2 (1 / 2) = 0 ∧
      localHeckeDenom 1 3 2 (-2 * (1 : ℂ) + 2) = 0 ∧ gkUnnormNumer 1 3 1 0 = 2 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gkUnnormDenom, Finset.prod_range_one, localHeckeDenom, one_pow, one_mul]
    norm_num
  · rw [gkUnnormDenom, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [localHeckeDenom, one_pow, one_mul]
    norm_num
  · simp only [localHeckeDenom, one_pow, one_mul]
    norm_num
  · simp only [gkUnnormNumer, Finset.prod_range_one, localHeckeDenom, one_pow, one_mul]
    rw [show -(2 * (0 : ℂ) + ((0 + 1 : ℕ) : ℂ)) = -((1 : ℕ) : ℂ) by norm_num, cpow_neg_nat 3 1]
    norm_num

/-- Diagonal representation `(t₁, t₂) • (x₀, x₁) = (t₁ x₀, t₂ x₁)` on reducible `Fin 2 → ℂ`. -/
def torusTwoRep : (ℂˣ × ℂˣ) →* ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) where
  toFun t := Matrix.toLin' (Matrix.diagonal ![(t.1 : ℂ), (t.2 : ℂ)])
  map_one' := LinearMap.ext fun v ↦ funext (Fin.forall_fin_two.mpr
    ⟨by simp [Matrix.mulVec_diagonal], by simp [Matrix.mulVec_diagonal]⟩)
  map_mul' s t := LinearMap.ext fun v ↦ funext (Fin.forall_fin_two.mpr
    ⟨by simp [Matrix.mulVec_diagonal, mul_assoc], by simp [Matrix.mulVec_diagonal, mul_assoc]⟩)

/-- Contragredient diagonal representation `(t₁, t₂) • (y₀, y₁) = (t₁⁻¹ y₀, t₂⁻¹ y₁)`. -/
def torusTwoDualRep : (ℂˣ × ℂˣ) →* ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) :=
  torusTwoRep.comp (MulEquiv.inv (ℂˣ × ℂˣ)).toMonoidHom

/-- Diagonal intertwining operator `(x₀, x₁) ↦ (γ₁ x₀, γ₂ x₁)` on reducible `ℂ²`. -/
def reducibleDiagOp (γ₁ γ₂ : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  Matrix.toLin' (Matrix.diagonal ![γ₁, γ₂])

/-- Equivariance of `stdDotPairing 2` and `reducibleDiagOp γ₁ γ₂` on reducible `ℂ²`. -/
theorem reducibleDiag_equivariant (γ₁ γ₂ : ℂ) :
    IsEquivariantPairing torusTwoRep torusTwoDualRep (stdDotPairing 2) ∧
      IsIntertwiningMap torusTwoRep torusTwoRep (reducibleDiagOp γ₁ γ₂) := by
  refine ⟨fun t u v ↦ ?_, fun t v ↦ ?_⟩
  · simp only [stdDotPairing, torusTwoDualRep, torusTwoRep, MonoidHom.coe_comp,
      MulEquiv.coe_toMonoidHom, MulEquiv.inv_apply, Function.comp_apply, MonoidHom.coe_mk,
      OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_apply,
      Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.fst_inv, Prod.snd_inv, Units.val_inv_eq_inv_val]
    have h1 := t.1.ne_zero
    have h2 := t.2.ne_zero
    field_simp [h1, h2]
  · simp only [reducibleDiagOp, torusTwoRep, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.diagonal_mul_diagonal]
    refine congrArg (fun d ↦ Matrix.diagonal d *ᵥ v) (funext fun i ↦ ?_)
    fin_cases i
    · simp only [mul_comm]
    · simp only [mul_comm]

/-- **Sharpness Counterexample 2 (Necessity of Irreducibility / Multiplicity One)**:
On reducible `ℂ² = ℂ ⊕ ℂ`, when `γ₁ = 2 ≠ 3 = γ₂`, no single scalar `γ : ℂ` satisfies
`Z(M Φ, w) = γ Z(Φ, w)` for all `(Φ, w)`. -/
theorem no_scalar_gamma_reducible_c2 :
    ¬ ∃ γ : ℂ, ∀ Φ w : Fin 2 → ℂ,
      stdDotPairing 2 (reducibleDiagOp 2 3 Φ) w = γ * stdDotPairing 2 Φ w := by
  rintro ⟨γ, hγ⟩
  have he0 := hγ ![1, 0] ![1, 0]
  have he1 := hγ ![0, 1] ![0, 1]
  simp only [stdDotPairing, reducibleDiagOp, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.toLin'_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at he0 he1
  norm_num at he0 he1
  have h23 : (2 : ℂ) = 3 := he0.trans he1.symm
  norm_num at h23

/-- Concrete symmetric-point (`s = 0`) normalized intertwining operator `i • coordRevEquiv 2 ℂ`
with odd central sign `ω_π(-1) = -1`. -/
noncomputable def oddSignIntertwineOp : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  normIntertwineMap Complex.I (coordRevEquiv 2 ℂ)

/-- Nonvanishing symmetric bilinear zeta pairing `(Φ, w) ↦ (Φ 0 + Φ 1)(w 0 + w 1)` on `ℂ²`. -/
def oddSignZetaPair : (Fin 2 → ℂ) →ₗ[ℂ] ((Fin 2 → ℂ) →ₗ[ℂ] ℂ) where
  toFun Φ :=
    { toFun := fun w ↦ (Φ 0 + Φ 1) * (w 0 + w 1)
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' Φ₁ Φ₂ := LinearMap.ext fun w ↦ by
    change ((Φ₁ 0 + Φ₂ 0) + (Φ₁ 1 + Φ₂ 1)) * (w 0 + w 1) =
      (Φ₁ 0 + Φ₁ 1) * (w 0 + w 1) + (Φ₂ 0 + Φ₂ 1) * (w 0 + w 1)
    ring
  map_smul' c Φ := LinearMap.ext fun w ↦ by
    change (c * Φ 0 + c * Φ 1) * (w 0 + w 1) = c * ((Φ 0 + Φ 1) * (w 0 + w 1))
    ring

/-- Closed symmetric-point local doubling gamma scalar `γ(1/2) = i` for odd central sign. -/
def oddSignSymGammaVal : ℂ := Complex.I

/-- **Sharpness Counterexample 3 (Odd Central Sign `ω_π(-1) = -1`)**:
For `oddSignIntertwineOp` (`M^2 = -id`) and `oddSignZetaPair`, the symmetric-point (`s = 0`)
doubling gamma factor is `γ = i`, so `γ(1/2 - 0) * γ(0 + 1/2) = -1 ≠ +1`. -/
theorem odd_central_sign_gamma_sq_neg :
    (∀ v : Fin 2 → ℂ, oddSignIntertwineOp (oddSignIntertwineOp v) = (-1 : ℂ) • v) ∧
      (∀ Φ w : Fin 2 → ℂ,
        oddSignZetaPair (oddSignIntertwineOp Φ) w = oddSignSymGammaVal * oddSignZetaPair Φ w) ∧
      oddSignSymGammaVal * oddSignSymGammaVal = -1 ∧
      oddSignSymGammaVal * oddSignSymGammaVal ≠ 1 := by
  refine ⟨fun v ↦ funext fun _ ↦ ?_, fun Φ w ↦ ?_, ?_, ?_⟩
  · simp only [oddSignIntertwineOp, normIntertwineMap_apply, coordRevEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      Fin.rev_rev, ← mul_assoc, ← sq, Complex.I_sq]
  · simp only [oddSignZetaPair, oddSignIntertwineOp, oddSignSymGammaVal,
      normIntertwineMap_apply, coordRevEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    have hrev0 : (0 : Fin 2).rev = 1 := rfl
    have hrev1 : (1 : Fin 2).rev = 0 := rfl
    rw [hrev0, hrev1]
    ring
  · simp only [oddSignSymGammaVal, ← sq, Complex.I_sq]
  · simp only [oddSignSymGammaVal, ← sq, Complex.I_sq]
    norm_num

end RepresentationTheory.ClassicalGroups.DoublingIntertwine

end
