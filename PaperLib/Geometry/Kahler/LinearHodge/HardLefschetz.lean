module

public import PaperLib.Geometry.Kahler.LinearHodge.LefschetzCommutator
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Complex
public import TauCeti.LinearAlgebra.Complex.Orientation

/-!
# Linear Hard Lefschetz Isomorphism, Primitive Decomposition, and Kähler Hodge Star

Builds on `KahlerBidegree` and `LefschetzCommutator` to establish the linear Hard Lefschetz
theorem, orthogonal primitive decomposition, and canonical Kähler Hodge star pairing on a
finite-dimensional Kähler vector space `(V, g, ω, J)` of complex dimension `n = K.complexDim`:

1. **Iterated Lefschetz powers and primitive subspaces**:
   defines `lefschetzPow` (`L^r : ⋀^k → ⋀^{k + 2r}`), its adjoint `lambdaPow` (`Λ^r`), the
   primitive subspace `primitiveSubspace K k = ker Λ_k`, primitive `(p, q)`-subspaces
   `primitiveBidegreeSubspace`, and the Lefschetz summands
   `lefschetzImageSubspace K k r = L^r P^{k - 2r}`.
2. **Hard Lefschetz isomorphism and orthogonal primitive decomposition
   (`hardLefschetz_primitiveDecomposition`)**:
   proves the `𝔰𝔩_2` power commutator `[Λ, L^{r+1}]`, norm identity on primitive forms, vanishing
   of `P^k` for `k > n`, kernel characterization `P^k = ker L^{n - k + 1}` for `k ≤ n`,
   bijectivity `hardLefschetzEquiv : ⋀^k ≃ₗ[ℂ] ⋀^{2n - k}`, and the orthogonal internal direct-sum
   decomposition `⋀^k = ⨁_{r ≤ k/2} L^r P^{k - 2r}`.
3. **Canonical Kähler orientation, Hodge star, and wedge pairing**:
   defines `kahlerOrientation`, complex/conjugate Hodge star operators `kahlerHodgeStar` and
   `kahlerBarHodgeStar`, and the Kähler wedge pairing `kahlerWedgePairing`, proving positive
   orientation of adapted orthonormal bases, conjugation compatibility, and graded/Lefschetz
   pairing symmetries.

All results are proved under standard Lean axioms.

## Main declarations

- `Geometry.Kahler.LinearHodge.exteriorComplexCast`, `realLefschetzPow`, `lefschetzPow`,
  `lambdaPow`, `primitiveSubspace`, `primitiveBidegreeSubspace`, `lefschetzImageSubspace`:
  degree casts, iterated Lefschetz powers, primitive subspaces, and Lefschetz summands.
- `Geometry.Kahler.LinearHodge.hardLefschetzEquiv`,
  `hardLefschetz_primitiveDecomposition`:
  Hard Lefschetz isomorphism and orthogonal primitive decomposition.
- `Geometry.Kahler.LinearHodge.kahlerConj`, `kahlerOrientation`, `kahlerHodgeStar`,
  `kahlerBarHodgeStar`, `kahlerWedgePairing`:
  coefficient conjugation, canonical Kähler orientation, Hodge stars, and wedge pairing.
-/

public section

noncomputable section

open Module exteriorPower TauCeti
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace RealInnerProductSpace
  TensorProduct WithLp

namespace Geometry.Kahler.LinearHodge

private lemma complexifyL2_equivTensor {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →ₗ[ℝ] F) (x : ℂ ⊗[ℝ] E) :
    T.toContinuousLinearMap.complexifyL2 (WithLp.complexificationEquivTensorLeft x) =
      WithLp.complexificationEquivTensorLeft (T.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [WithLp.complexificationEquivTensorLeft_tmul_ofRealLI, map_smul,
      WithLp.complexificationOfRealLI_apply, ContinuousLinearMap.complexifyL2_toLp_ofReal,
      LinearMap.baseChange_tmul, WithLp.complexificationEquivTensorLeft_tmul_ofRealLI,
      WithLp.complexificationOfRealLI_apply]; rfl
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]

/-! ### 1. Iterated Lefschetz Powers and Primitive Subspaces -/

section IteratedLefschetz

/-- Canonical isometric equivalence `ExteriorComplexSpace V a ≃ₗᵢ[ℂ] ExteriorComplexSpace V b`
induced by a degree equality `a = b`. -/
def exteriorComplexCast (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {a b : ℕ} (h : a = b) :
    ExteriorComplexSpace V a ≃ₗᵢ[ℂ] ExteriorComplexSpace V b :=
  h ▸ LinearIsometryEquiv.refl ℂ (ExteriorComplexSpace V a)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

@[simp]
theorem exteriorComplexCast_rfl (a : ℕ) (z : ExteriorComplexSpace V a) :
    exteriorComplexCast V (rfl : a = a) z = z := by rfl

/-- Applying the inverse of `exteriorComplexCast` cancels the forward degree cast. -/
theorem exteriorComplexCast_symm {a b : ℕ} (h : a = b) (z : ExteriorComplexSpace V a) :
    (exteriorComplexCast V h).symm (exteriorComplexCast V h z) = z :=
  (exteriorComplexCast V h).symm_apply_apply z

/-- Composition of two `exteriorComplexCast` isometries along `a = b = c`. -/
theorem exteriorComplexCast_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (z : ExteriorComplexSpace V a) :
    exteriorComplexCast V h2 (exteriorComplexCast V h1 z) =
      exteriorComplexCast V (h1.trans h2) z := by
  subst h1; subst h2; simp only [exteriorComplexCast_rfl]

/-- Iterated real Lefschetz power `L^r : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^(k + 2 * r) V`. -/
def realLefschetzPow (K : KahlerVectorSpace V) (k : ℕ) :
    (r : ℕ) → ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^(k + 2 * r) V
  | 0 => LinearMap.id
  | r + 1 => (realLefschetzMap K (k + 2 * r)).comp (realLefschetzPow K k r)

/-- Base case `r = 0` of `realLefschetzPow`: the identity linear map. -/
@[simp]
theorem realLefschetzPow_zero (K : KahlerVectorSpace V) (k : ℕ) :
    realLefschetzPow K k 0 = LinearMap.id := by rfl

/-- Inductive step for `realLefschetzPow K k (r + 1)`. -/
@[simp]
theorem realLefschetzPow_succ (K : KahlerVectorSpace V) (k r : ℕ) :
    realLefschetzPow K k (r + 1) =
      (realLefschetzMap K (k + 2 * r)).comp (realLefschetzPow K k r) := by rfl

/-- First real Lefschetz power `L^1 = L_k`. -/
theorem realLefschetzPow_one (K : KahlerVectorSpace V) (k : ℕ) :
    realLefschetzPow K k 1 = realLefschetzMap K k := by ext x; simp

/-- In the exterior algebra, `realLefschetzPow K k r x` equals `ω_Biv^r * x`. -/
theorem coe_realLefschetzPow_apply (K : KahlerVectorSpace V) (k r : ℕ) (x : ⋀[ℝ]^k V) :
    (realLefschetzPow K k r x : _root_.ExteriorAlgebra ℝ V) =
      (K.kahlerBivector : _root_.ExteriorAlgebra ℝ V) ^ r * x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [realLefschetzPow_succ, LinearMap.comp_apply, coe_realLefschetzMap_apply, ih, pow_succ',
      mul_assoc]

/-- Iterated complexified Lefschetz power
`L^r : ExteriorComplexSpace V k →L[ℂ] ExteriorComplexSpace V (k + 2 * r)`. -/
def lefschetzPow (K : KahlerVectorSpace V) (k : ℕ) :
    (r : ℕ) → ExteriorComplexSpace V k →L[ℂ] ExteriorComplexSpace V (k + 2 * r)
  | 0 => ContinuousLinearMap.id ℂ _
  | r + 1 => (lefschetzMap K (k + 2 * r)).comp (lefschetzPow K k r)

@[simp]
theorem lefschetzPow_zero (K : KahlerVectorSpace V) (k : ℕ) :
    lefschetzPow K k 0 = ContinuousLinearMap.id ℂ _ := by rfl

@[simp]
theorem lefschetzPow_succ (K : KahlerVectorSpace V) (k r : ℕ) :
    lefschetzPow K k (r + 1) =
      (lefschetzMap K (k + 2 * r)).comp (lefschetzPow K k r) := by rfl

theorem lefschetzPow_one (K : KahlerVectorSpace V) (k : ℕ) :
    lefschetzPow K k 1 = lefschetzMap K k := by ext z; simp

theorem lefschetzPow_eq_complexify (K : KahlerVectorSpace V) (k r : ℕ) :
    lefschetzPow K k r = ((realLefschetzPow K k r).toContinuousLinearMap).complexifyL2 := by
  induction r with
  | zero =>
    have hid : (LinearMap.id : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^k V).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ _ := by ext; rfl
    rw [lefschetzPow_zero, realLefschetzPow_zero, hid, ContinuousLinearMap.complexifyL2_id]
  | succ r ih =>
    rw [lefschetzPow_succ, ih, lefschetzMap_def, realLefschetzPow_succ,
      ← ContinuousLinearMap.complexifyL2_comp]; rfl

/-- Iterated dual Lefschetz contraction operator
`Λ^r = (L^r)* : ExteriorComplexSpace V (k + 2 * r) →L[ℂ] ExteriorComplexSpace V k`. -/
def lambdaPow (K : KahlerVectorSpace V) (k r : ℕ) :
    ExteriorComplexSpace V (k + 2 * r) →L[ℂ] ExteriorComplexSpace V k :=
  ContinuousLinearMap.adjoint (lefschetzPow K k r)

theorem lambdaPow_def (K : KahlerVectorSpace V) (k r : ℕ) :
    lambdaPow K k r = ContinuousLinearMap.adjoint (lefschetzPow K k r) := by rfl

@[simp]
theorem lambdaPow_zero (K : KahlerVectorSpace V) (k : ℕ) :
    lambdaPow K k 0 = ContinuousLinearMap.id ℂ _ := by
  rw [lambdaPow_def, lefschetzPow_zero]; exact ContinuousLinearMap.adjoint_id

@[simp]
theorem lambdaPow_succ (K : KahlerVectorSpace V) (k r : ℕ) :
    lambdaPow K k (r + 1) = (lambdaPow K k r).comp (lambdaMap K (k + 2 * r)) := by
  rw [lambdaPow_def, lefschetzPow_succ, ContinuousLinearMap.adjoint_comp, lambdaPow_def,
    lambdaMap_def]

@[simp]
theorem inner_lefschetzPow_eq (K : KahlerVectorSpace V) (k r : ℕ)
    (x : ExteriorComplexSpace V k) (y : ExteriorComplexSpace V (k + 2 * r)) :
    ⟪lefschetzPow K k r x, y⟫_ℂ = ⟪x, lambdaPow K k r y⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right (lefschetzPow K k r) x y).symm

/-- `L^r` shifts bidegree `(p, q)` to `(p + r, q + r)`. -/
theorem lefschetzPow_mem_bidegreeSubspace (K : KahlerVectorSpace V) {k p q : ℕ} (r : ℕ)
    {z : ExteriorComplexSpace V k} (hz : z ∈ bidegreeSubspace K k p q) :
    lefschetzPow K k r z ∈ bidegreeSubspace K (k + 2 * r) (p + r) (q + r) := by
  induction r with
  | zero => simpa using hz
  | succ r ih =>
    rw [lefschetzPow_succ, ContinuousLinearMap.comp_apply]
    exact lefschetzMap_mem_bidegreeSubspace K ih

/-- `Λ^r` shifts bidegree `(p, q)` to `(p - r, q - r)`. -/
theorem lambdaPow_mem_bidegreeSubspace (K : KahlerVectorSpace V) {k p q : ℕ} (r : ℕ)
    {z : ExteriorComplexSpace V (k + 2 * r)} (hz : z ∈ bidegreeSubspace K (k + 2 * r) p q) :
    lambdaPow K k r z ∈ bidegreeSubspace K k (p - r) (q - r) := by
  induction r generalizing p q with
  | zero => simpa using hz
  | succ r ih =>
    rw [lambdaPow_succ, ContinuousLinearMap.comp_apply]
    have h2 := ih (lambdaMap_mem_bidegreeSubspace K hz)
    rwa [show p - 1 - r = p - (r + 1) by omega, show q - 1 - r = q - (r + 1) by omega] at h2

private lemma exteriorComplexSpace_eq_zero_of_gt (K : KahlerVectorSpace V) {k : ℕ}
    (hk : 2 * K.complexDim < k) (z : ExteriorComplexSpace V k) : z = 0 := by
  have hfin : Module.finrank ℝ V < k := by rw [K.finrank_eq]; exact hk
  have hzero : ∀ x : ℂ ⊗[ℝ] ⋀[ℝ]^k V, x = 0 := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul c y => rw [exteriorPower.eq_zero_of_finrank_lt k hfin y, TensorProduct.tmul_zero]
    | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  obtain ⟨x, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective z
  rw [hzero x, map_zero]

private lemma piLp_single_eq_zero_iff {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    [∀ i, NormedAddCommGroup (β i)] (i : ι) (z : β i) :
    (PiLp.single 2 i z : PiLp 2 β) = 0 ↔ z = 0 := by
  constructor
  · intro h
    simpa only [PiLp.single_eq_same, PiLp.zero_apply] using congrArg (fun f : PiLp 2 β ↦ f i) h
  · rintro rfl
    ext j
    by_cases hij : j = i
    · subst hij; simp
    · simp [PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞)) hij]

private lemma piLp_single_smul_aux {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℂ (β i)] (i : ι) (c : ℂ) (x : β i) :
    (PiLp.single 2 i (c • x) : PiLp 2 β) = c • (PiLp.single 2 i x : PiLp 2 β) := by
  ext j; simp only [PiLp.smul_apply]
  by_cases h : j = i
  · subst h; simp
  · rw [PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞)) h, PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞)) h,
      smul_zero]

private lemma piLp_inner_single_single {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℂ (β i)]
    (i : ι) (x y : β i) :
    ⟪(PiLp.single 2 i x : PiLp 2 β), (PiLp.single 2 i y : PiLp 2 β)⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞)) hji, inner_zero_left]
  · intro h; exact False.elim (h (Finset.mem_univ i))

private lemma lefschetzL_pow_apply_single (K : KahlerVectorSpace V) (k r : ℕ)
    (hk : k + 2 * r < 2 * K.complexDim + 1) (z : ExteriorComplexSpace V k) :
    (lefschetzL K ^ r) (PiLp.single 2 ⟨k, by omega⟩ z) =
      PiLp.single 2 ⟨k + 2 * r, hk⟩ (lefschetzPow K k r z) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih (by omega), lefschetzL_apply_single]
    split_ifs with h
    · rfl
    · exact False.elim (h hk)

private lemma lefschetzLambda_pow_apply_single (K : KahlerVectorSpace V) (k r : ℕ)
    (hk : k + 2 * r < 2 * K.complexDim + 1) (z : ExteriorComplexSpace V (k + 2 * r)) :
    (lefschetzLambda K ^ r) (PiLp.single 2 ⟨k + 2 * r, hk⟩ z) =
      PiLp.single 2 ⟨k, by omega⟩ (lambdaPow K k r z) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp]
    have h1 : lefschetzLambda K (PiLp.single 2 ⟨k + 2 * (r + 1), hk⟩ z) =
        PiLp.single 2 ⟨k + 2 * r, by omega⟩ (lambdaMap K (k + 2 * r) z) :=
      lefschetzLambda_apply_single_add_two K (k + 2 * r) hk z
    rw [h1, ih (by omega), lambdaPow_succ, ContinuousLinearMap.comp_apply]

/-- The primitive subspace `P^k = ker Λ_{k - 2} ⊆ ExteriorComplexSpace V k` (`⊤` for `k < 2`). -/
def primitiveSubspace (K : KahlerVectorSpace V) :
    (k : ℕ) → Submodule ℂ (ExteriorComplexSpace V k)
  | 0 => ⊤
  | 1 => ⊤
  | m + 2 => LinearMap.ker (lambdaMap K m).toLinearMap

@[simp]
theorem primitiveSubspace_zero (K : KahlerVectorSpace V) : primitiveSubspace K 0 = ⊤ := by rfl

@[simp]
theorem primitiveSubspace_one (K : KahlerVectorSpace V) : primitiveSubspace K 1 = ⊤ := by rfl

@[simp]
theorem primitiveSubspace_add_two (K : KahlerVectorSpace V) (m : ℕ) :
    primitiveSubspace K (m + 2) = LinearMap.ker (lambdaMap K m).toLinearMap := by rfl

theorem mem_primitiveSubspace_add_two_iff (K : KahlerVectorSpace V) (m : ℕ)
    (z : ExteriorComplexSpace V (m + 2)) :
    z ∈ primitiveSubspace K (m + 2) ↔ lambdaMap K m z = 0 := Iff.rfl

/-- Membership in `primitiveSubspace K k` is equivalent to annihilation by `lefschetzLambda K`. -/
theorem mem_primitiveSubspace_iff_lefschetzLambda (K : KahlerVectorSpace V) {k : ℕ}
    (hk : k < 2 * K.complexDim + 1) (z : ExteriorComplexSpace V k) :
    z ∈ primitiveSubspace K k ↔ lefschetzLambda K (PiLp.single 2 ⟨k, hk⟩ z) = 0 := by
  match k with
  | 0 => rw [primitiveSubspace_zero, lefschetzLambda_apply_single_of_lt K 0 (by omega) hk z]; simp
  | 1 => rw [primitiveSubspace_one, lefschetzLambda_apply_single_of_lt K 1 (by omega) hk z]; simp
  | m + 2 =>
    rw [mem_primitiveSubspace_add_two_iff, lefschetzLambda_apply_single_add_two K m hk z,
      piLp_single_eq_zero_iff]

/-- The primitive `(p, q)`-bidegree subspace `P^{p, q} = P^k ∩ ⋀^{p, q}`. -/
def primitiveBidegreeSubspace (K : KahlerVectorSpace V) (k p q : ℕ) :
    Submodule ℂ (ExteriorComplexSpace V k) :=
  primitiveSubspace K k ⊓ bidegreeSubspace K k p q

theorem primitiveBidegreeSubspace_def (K : KahlerVectorSpace V) (k p q : ℕ) :
    primitiveBidegreeSubspace K k p q = primitiveSubspace K k ⊓ bidegreeSubspace K k p q := by rfl

@[simp]
theorem mem_primitiveBidegreeSubspace_iff (K : KahlerVectorSpace V) (k p q : ℕ)
    (z : ExteriorComplexSpace V k) :
    z ∈ primitiveBidegreeSubspace K k p q ↔
      z ∈ primitiveSubspace K k ∧ z ∈ bidegreeSubspace K k p q := Iff.rfl

/-- The `r`-th Lefschetz summand `L^r P^{k - 2r} ⊆ ExteriorComplexSpace V k` (for `2 * r ≤ k`,
and `⊥` otherwise). -/
def lefschetzImageSubspace (K : KahlerVectorSpace V) (k r : ℕ) :
    Submodule ℂ (ExteriorComplexSpace V k) :=
  if h : 2 * r ≤ k then
    ((primitiveSubspace K (k - 2 * r)).map (lefschetzPow K (k - 2 * r) r).toLinearMap).map
      (exteriorComplexCast V (by omega : k - 2 * r + 2 * r = k)).toLinearMap
  else ⊥

theorem lefschetzImageSubspace_def (K : KahlerVectorSpace V) (k r : ℕ) :
    lefschetzImageSubspace K k r =
      if h : 2 * r ≤ k then
        ((primitiveSubspace K (k - 2 * r)).map (lefschetzPow K (k - 2 * r) r).toLinearMap).map
          (exteriorComplexCast V (by omega : k - 2 * r + 2 * r = k)).toLinearMap
      else ⊥ := by rfl

@[simp]
theorem lefschetzImageSubspace_zero (K : KahlerVectorSpace V) (k : ℕ) :
    lefschetzImageSubspace K k 0 = primitiveSubspace K k := by
  rw [lefschetzImageSubspace_def, dite_eq_left (by omega)]; ext z; simp [exteriorComplexCast]

theorem mem_lefschetzImageSubspace_of_le (K : KahlerVectorSpace V) {k r : ℕ} (h : 2 * r ≤ k)
    (z : ExteriorComplexSpace V k) :
    z ∈ lefschetzImageSubspace K k r ↔
      ∃ y ∈ primitiveSubspace K (k - 2 * r),
        exteriorComplexCast V (by omega : k - 2 * r + 2 * r = k)
          (lefschetzPow K (k - 2 * r) r y) = z := by
  rw [lefschetzImageSubspace_def, dite_eq_left h]
  simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨lefschetzPow K (k - 2 * r) r y, ⟨y, hy, rfl⟩, rfl⟩

theorem mem_lefschetzImageSubspace_add_two_mul (K : KahlerVectorSpace V) (m r : ℕ)
    (z : ExteriorComplexSpace V (m + 2 * r)) :
    z ∈ lefschetzImageSubspace K (m + 2 * r) r ↔
      ∃ y ∈ primitiveSubspace K m, lefschetzPow K m r y = z := by
  rw [mem_lefschetzImageSubspace_of_le K (by omega)]
  have hcast : ∀ (a : ℕ) (ha : a = m),
      (∃ y ∈ primitiveSubspace K a,
        exteriorComplexCast V (by omega : a + 2 * r = m + 2 * r) (lefschetzPow K a r y) = z) ↔
      ∃ y ∈ primitiveSubspace K m, lefschetzPow K m r y = z := by rintro a rfl; simp
  exact hcast (m + 2 * r - 2 * r) (by omega)

end IteratedLefschetz

/-! ### 2. Hard Lefschetz Isomorphism and Orthogonal Primitive Decomposition -/

section HardLefschetz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma lefschetzH_apply_lefschetzL_pow (K : KahlerVectorSpace V)
    {x : TotalExteriorSpace K} {m : ℂ} (hx : lefschetzH K x = m • x) (r : ℕ) :
    lefschetzH K ((lefschetzL K ^ r) x) = (m + 2 * (r : ℂ)) • (lefschetzL K ^ r) x := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hcomm := DFunLike.congr_fun (lefschetzH_comp_lefschetzL_sub K) ((lefschetzL K ^ r) x)
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply] at hcomm
    rw [eq_add_of_sub_eq' hcomm, ih, map_smul, ← add_smul]; congr 1; push_cast; ring

/-- The `𝔰𝔩_2` power commutator identity on weight vectors of `lefschetzH K`:
`Λ (L^{r + 1} x) - L^{r + 1} (Λ x) = -((r + 1) * (m + r)) • L^r x` whenever `H x = m • x`. -/
theorem lefschetzLambda_comp_lefschetzL_pow_sub (K : KahlerVectorSpace V)
    {x : TotalExteriorSpace K} {m : ℂ} (hx : lefschetzH K x = m • x) (r : ℕ) :
    lefschetzLambda K ((lefschetzL K ^ (r + 1)) x) -
        (lefschetzL K ^ (r + 1)) (lefschetzLambda K x) =
      -(((r + 1 : ℂ) * (m + r)) • (lefschetzL K ^ r) x) := by
  induction r with
  | zero =>
    simp only [pow_one, pow_zero, one_apply_eq_self, Nat.cast_zero, zero_add, one_mul, add_zero]
    have hcomm := DFunLike.congr_fun (lefschetzL_comp_lefschetzLambda_sub K) x
    simp only [sub_apply, ContinuousLinearMap.comp_apply] at hcomm
    rw [← hx, ← hcomm, neg_sub]
  | succ r ih =>
    have hcomm := DFunLike.congr_fun (lefschetzL_comp_lefschetzLambda_sub K)
      ((lefschetzL K ^ (r + 1)) x)
    simp only [sub_apply, ContinuousLinearMap.comp_apply] at hcomm
    have hstep : lefschetzLambda K ((lefschetzL K ^ (r + 2)) x) =
        lefschetzL K (lefschetzLambda K ((lefschetzL K ^ (r + 1)) x)) -
          lefschetzH K ((lefschetzL K ^ (r + 1)) x) := by
      rw [pow_succ', mul_apply_eq_comp, ← hcomm, sub_sub_cancel]
    have hih : lefschetzLambda K ((lefschetzL K ^ (r + 1)) x) =
        (lefschetzL K ^ (r + 1)) (lefschetzLambda K x) -
          (((r + 1 : ℂ) * (m + r)) • (lefschetzL K ^ r) x) := by
      rw [eq_add_of_sub_eq ih]; abel
    have hLpow : lefschetzL K ((lefschetzL K ^ (r + 1)) (lefschetzLambda K x)) =
        (lefschetzL K ^ (r + 2)) (lefschetzLambda K x) := by
      symm; rw [show r + 2 = (r + 1) + 1 from rfl, pow_succ', mul_apply_eq_comp]
    have hLr : lefschetzL K ((lefschetzL K ^ r) x) = (lefschetzL K ^ (r + 1)) x := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hstep, hih, map_sub, map_smul, lefschetzH_apply_lefschetzL_pow K hx (r + 1), hLpow, hLr]
    have hcancel : ∀ a b c : TotalExteriorSpace K, a - b - c - a = -(b + c) := fun _ _ _ ↦ by abel
    rw [hcancel, ← add_smul]; congr 2; push_cast; ring

private lemma lefschetzLambda_pow_lefschetzL_pow_of_primitive (K : KahlerVectorSpace V)
    {x : TotalExteriorSpace K} {m : ℂ} (hxH : lefschetzH K x = m • x)
    (hxΛ : lefschetzLambda K x = 0) (r : ℕ) :
    (lefschetzLambda K ^ r) ((lefschetzL K ^ r) x) =
      ((r.factorial : ℂ) * ∏ j ∈ Finset.range r, (-(m + j))) • x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp]
    have hcomm := lefschetzLambda_comp_lefschetzL_pow_sub K hxH r
    rw [hxΛ, map_zero, sub_zero] at hcomm
    rw [hcomm, map_neg, map_smul, ih, smul_smul, ← neg_smul, Nat.factorial_succ,
      Finset.prod_range_succ]; congr 1; push_cast; ring

private lemma lefschetzLambda_pow_lefschetzL_pow_exists_smul (K : KahlerVectorSpace V)
    {x : TotalExteriorSpace K} {m : ℂ} (hxH : lefschetzH K x = m • x)
    (hxΛ : lefschetzLambda K x = 0) {r s : ℕ} (hrs : r ≤ s) :
    ∃ c : ℂ, (lefschetzLambda K ^ r) ((lefschetzL K ^ s) x) = c • (lefschetzL K ^ (s - r)) x := by
  induction r generalizing s with
  | zero => exact ⟨1, by simp⟩
  | succ r ih =>
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [pow_succ, mul_apply_eq_comp]
    have hcomm := lefschetzLambda_comp_lefschetzL_pow_sub K hxH s'
    rw [hxΛ, map_zero, sub_zero] at hcomm
    obtain ⟨c, hc⟩ := ih (by omega : r ≤ s')
    refine ⟨-(((s' + 1 : ℂ) * (m + s')) * c), ?_⟩
    rw [hcomm, map_neg, map_smul, hc, smul_smul, neg_smul, show s' + 1 - (r + 1) = s' - r by omega]

/-- Action of `Λ^r ∘ L^r` on a primitive `k`-form for `k + 2 * r ≤ 2 * n`. -/
theorem lambdaPow_lefschetzPow_of_mem_primitive (K : KahlerVectorSpace V) {k r : ℕ}
    (hkr : k + 2 * r ≤ 2 * K.complexDim) {z : ExteriorComplexSpace V k}
    (hz : z ∈ primitiveSubspace K k) :
    lambdaPow K k r (lefschetzPow K k r z) =
      ((r.factorial : ℂ) * ∏ j ∈ Finset.range r, ((K.complexDim : ℂ) - k - j)) • z := by
  have hk0 : k < 2 * K.complexDim + 1 := by omega
  have hpow := lefschetzLambda_pow_lefschetzL_pow_of_primitive K
    (lefschetzH_apply_single K ⟨k, hk0⟩ z)
    ((mem_primitiveSubspace_iff_lefschetzLambda K hk0 z).mp hz) r
  rw [lefschetzL_pow_apply_single K k r (by omega) z,
    lefschetzLambda_pow_apply_single K k r (by omega) (lefschetzPow K k r z),
    show ∏ j ∈ Finset.range r, -(((k : ℂ) - K.complexDim) + j) =
      ∏ j ∈ Finset.range r, ((K.complexDim : ℂ) - k - j) from
      Finset.prod_congr rfl fun _ _ ↦ by ring, ← piLp_single_smul_aux] at hpow
  simpa only [PiLp.single_eq_same] using congrArg (fun f : TotalExteriorSpace K ↦ f ⟨k, hk0⟩) hpow

/-- Exact norm identity for `L^r` on a primitive `k`-form (`k + 2 * r ≤ 2 * n`). -/
theorem norm_sq_lefschetzPow_of_mem_primitive (K : KahlerVectorSpace V) {k r : ℕ}
    (hkr : k + 2 * r ≤ 2 * K.complexDim) {z : ExteriorComplexSpace V k}
    (hz : z ∈ primitiveSubspace K k) :
    ‖lefschetzPow K k r z‖ ^ 2 =
      (r.factorial : ℝ) * (∏ j ∈ Finset.range r, ((K.complexDim : ℝ) - k - j)) * ‖z‖ ^ 2 := by
  have h1 := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (lefschetzPow K k r z)).symm
  rw [inner_lefschetzPow_eq, lambdaPow_lefschetzPow_of_mem_primitive K hkr hz, inner_smul_right,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h1
  have h2 : ((‖lefschetzPow K k r z‖ ^ 2 : ℝ) : ℂ) =
      (((r.factorial : ℝ) * (∏ j ∈ Finset.range r, ((K.complexDim : ℝ) - k - j)) *
        ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact h1
  exact_mod_cast h2

/-- There are no nonzero primitive `k`-forms in degrees `k > dim_ℂ V`. -/
theorem primitiveSubspace_eq_bot_of_gt (K : KahlerVectorSpace V) {k : ℕ}
    (hk : K.complexDim < k) : primitiveSubspace K k = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]
  by_cases htop : 2 * K.complexDim < k
  · exact exteriorComplexSpace_eq_zero_of_gt K htop z
  · have hk' : k < 2 * K.complexDim + 1 := by omega
    set x : TotalExteriorSpace K := PiLp.single 2 ⟨k, hk'⟩ z
    have hcomm := lefschetzLambda_comp_lefschetzL_pow_sub K (lefschetzH_apply_single K ⟨k, hk'⟩ z) 0
    simp only [pow_one, pow_zero, one_apply_eq_self, Nat.cast_zero, zero_add, one_mul, add_zero,
      (mem_primitiveSubspace_iff_lefschetzLambda K hk' z).mp hz, map_zero, sub_zero] at hcomm
    have h1 := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (lefschetzL K x)).symm
    rw [← ContinuousLinearMap.adjoint_inner_right (lefschetzL K) x (lefschetzL K x),
      ← lefschetzLambda_def, hcomm, inner_neg_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h1
    have hre : ‖lefschetzL K x‖ ^ 2 = -(((k : ℝ) - K.complexDim) * ‖x‖ ^ 2) := by
      have h2 : ((‖lefschetzL K x‖ ^ 2 : ℝ) : ℂ) =
          ((-(((k : ℝ) - K.complexDim) * ‖x‖ ^ 2) : ℝ) : ℂ) := by push_cast; exact h1
      exact_mod_cast h2
    have hpos : (0 : ℝ) < (k : ℝ) - K.complexDim := by
      have : (K.complexDim : ℝ) < k := Nat.cast_lt.mpr hk; linarith
    have hx_zero : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖lefschetzL K x‖, sq_nonneg ‖x‖]))
    exact (piLp_single_eq_zero_iff (β := fun i : Fin (2 * K.complexDim + 1) ↦
      ExteriorComplexSpace V i.val) ⟨k, hk'⟩ z).mp hx_zero

/-- For `k ≤ dim_ℂ V`, `L^{n - k + 1}` annihilates every primitive `k`-form. -/
theorem lefschetzPow_succ_eq_zero_of_mem_primitive (K : KahlerVectorSpace V) {k : ℕ}
    (hk : k ≤ K.complexDim) {z : ExteriorComplexSpace V k} (hz : z ∈ primitiveSubspace K k) :
    lefschetzPow K k (K.complexDim - k + 1) z = 0 := by
  by_cases hgt : 2 * K.complexDim < k + 2 * (K.complexDim - k + 1)
  · exact exteriorComplexSpace_eq_zero_of_gt K hgt _
  · have hlt : k + 2 * (K.complexDim - k + 1) < 2 * K.complexDim + 1 := by omega
    have hcomm := lefschetzLambda_comp_lefschetzL_pow_sub K
      (lefschetzH_apply_single K ⟨k, by omega⟩ z) (K.complexDim - k)
    rw [(mem_primitiveSubspace_iff_lefschetzLambda K (by omega) z).mp hz, map_zero, sub_zero,
      show ((k : ℂ) - K.complexDim) + ((K.complexDim - k : ℕ) : ℂ) = 0 by
        rw [Nat.cast_sub hk]; ring,
      mul_zero, zero_smul, neg_zero,
      lefschetzL_pow_apply_single K k (K.complexDim - k + 1) hlt z] at hcomm
    have hprim : lefschetzPow K k (K.complexDim - k + 1) z ∈
        primitiveSubspace K (k + 2 * (K.complexDim - k + 1)) :=
      (mem_primitiveSubspace_iff_lefschetzLambda K hlt _).mpr hcomm
    rw [primitiveSubspace_eq_bot_of_gt K (by omega)] at hprim
    simpa only [Submodule.mem_bot] using hprim

/-- Distinct Lefschetz summands `L^r P^{k - 2r}` and `L^s P^{k - 2s}` (`r ≠ s`) are mutually
orthogonal in `ExteriorComplexSpace V k`. -/
theorem lefschetzImageSubspace_orthogonal (K : KahlerVectorSpace V) (k : ℕ) {r s : ℕ}
    (hrs : r ≠ s) :
    lefschetzImageSubspace K k r ⟂ lefschetzImageSubspace K k s := by
  have hlt_case : ∀ {a b : ℕ}, a < b →
      lefschetzImageSubspace K k a ⟂ lefschetzImageSubspace K k b := by
    intro a b hab u hu v hv
    rw [← inner_conj_symm, starRingEnd_apply, star_eq_zero]
    by_cases htop : 2 * K.complexDim < k
    · rw [exteriorComplexSpace_eq_zero_of_gt K htop u, inner_zero_left]
    · by_cases h2b : 2 * b ≤ k
      · obtain ⟨x, hx, rfl⟩ := (mem_lefschetzImageSubspace_of_le K (by omega) u).mp hu
        obtain ⟨y, hy, rfl⟩ := (mem_lefschetzImageSubspace_of_le K h2b v).mp hv
        have hklt : k < 2 * K.complexDim + 1 := by omega
        have hsing : ∀ {m t : ℕ} (hmt : m + 2 * t = k) (w : ExteriorComplexSpace V m),
            (PiLp.single 2 (⟨k, hklt⟩ : Fin (2 * K.complexDim + 1))
              (exteriorComplexCast V hmt (lefschetzPow K m t w)) : TotalExteriorSpace K) =
              (lefschetzL K ^ t) (PiLp.single 2 ⟨m, by omega⟩ w) := by
          intro m t hmt w; subst hmt; exact (lefschetzL_pow_apply_single K m t hklt w).symm
        rw [← piLp_inner_single_single (β := fun i : Fin (2 * K.complexDim + 1) ↦
          ExteriorComplexSpace V i.val) ⟨k, hklt⟩, hsing (by omega) x, hsing (by omega) y]
        have hadj : ∀ (t : ℕ) (p q : TotalExteriorSpace K),
            ⟪(lefschetzL K ^ t) p, q⟫_ℂ = ⟪p, (lefschetzLambda K ^ t) q⟫_ℂ := fun t p q ↦ by
          induction t generalizing q with
          | zero => simp
          | succ t iht =>
            rw [pow_succ', mul_apply_eq_comp,
              ← ContinuousLinearMap.adjoint_inner_right (lefschetzL K) _ q,
              ← lefschetzLambda_def, iht, pow_succ, mul_apply_eq_comp]
        rw [hadj]
        obtain ⟨c, hc⟩ := lefschetzLambda_pow_lefschetzL_pow_exists_smul K
          (lefschetzH_apply_single K ⟨k - 2 * b, by omega⟩ y)
          ((mem_primitiveSubspace_iff_lefschetzLambda K (by omega) y).mp hy) (by omega : a ≤ b)
        obtain ⟨d, hd⟩ : ∃ d, b - a = d + 1 := ⟨b - a - 1, by omega⟩
        rw [hc, inner_smul_right, hd, pow_succ', mul_apply_eq_comp,
          show ∀ p q, ⟪p, lefschetzL K q⟫_ℂ = ⟪lefschetzLambda K p, q⟫_ℂ from
            fun p q ↦ by rw [lefschetzLambda_def, ContinuousLinearMap.adjoint_inner_left],
          (mem_primitiveSubspace_iff_lefschetzLambda K (by omega) x).mp hx, inner_zero_left,
          mul_zero]
      · rw [lefschetzImageSubspace_def, dite_eq_right (fun h ↦ False.elim (h2b h))] at hv
        rw [show v = 0 by simpa only [Submodule.mem_bot] using hv, inner_zero_right]
  rcases Nat.lt_or_gt_of_ne hrs with hlt | hgt
  · exact hlt_case hlt
  · exact (hlt_case hgt).symm

private lemma lefschetzPow_add_apply (K : KahlerVectorSpace V) (m r t : ℕ)
    (y : ExteriorComplexSpace V m) :
    exteriorComplexCast V (by omega : m + 2 * (r + t) = (m + 2 * r) + 2 * t)
        (lefschetzPow K m (r + t) y) =
      lefschetzPow K (m + 2 * r) t (lefschetzPow K m r y) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : ∀ (a b : ℕ) (hab : a = b) (w : ExteriorComplexSpace V a),
        exteriorComplexCast V (by omega : a + 2 = b + 2) (lefschetzMap K a w) =
          lefschetzMap K b (exteriorComplexCast V hab w) := by rintro a _ rfl w; rfl
    change exteriorComplexCast V (by omega : m + 2 * ((r + t) + 1) = (m + 2 * r) + 2 * (t + 1))
        (lefschetzPow K m ((r + t) + 1) y) = _
    rw [lefschetzPow_succ, lefschetzPow_succ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hstep (m + 2 * (r + t)) (m + 2 * r + 2 * t) (by omega), ih]

private lemma lefschetzPow_mem_lefschetzImageSubspace (K : KahlerVectorSpace V) {k r t : ℕ}
    {z : ExteriorComplexSpace V k} (hz : z ∈ lefschetzImageSubspace K k r) :
    lefschetzPow K k t z ∈ lefschetzImageSubspace K (k + 2 * t) (r + t) := by
  by_cases h2r : 2 * r ≤ k
  · obtain ⟨y, hy, rfl⟩ := (mem_lefschetzImageSubspace_of_le K h2r z).mp hz
    rw [mem_lefschetzImageSubspace_of_le K (by omega)]
    have hgen : ∀ (a : ℕ) (ha : a = k - 2 * r),
        ∃ y' ∈ primitiveSubspace K a,
          exteriorComplexCast V (by omega : a + 2 * (r + t) = k + 2 * t)
            (lefschetzPow K a (r + t) y') =
          lefschetzPow K k t (exteriorComplexCast V (by omega : k - 2 * r + 2 * r = k)
            (lefschetzPow K (k - 2 * r) r y)) := by
      rintro a rfl; refine ⟨y, hy, ?_⟩
      have hcomm : ∀ (d b : ℕ) (hb : d + 2 * r = b) (w : ExteriorComplexSpace V d),
          exteriorComplexCast V (by omega : d + 2 * (r + t) = b + 2 * t)
            (lefschetzPow K d (r + t) w) =
          lefschetzPow K b t (exteriorComplexCast V hb (lefschetzPow K d r w)) := by
        rintro d _ rfl w; exact lefschetzPow_add_apply K d r t w
      exact hcomm (k - 2 * r) k (by omega) y
    exact hgen _ (by omega)
  · rw [lefschetzImageSubspace_def, dite_eq_right (fun h ↦ False.elim (h2r h))] at hz
    rw [show z = 0 by simpa only [Submodule.mem_bot] using hz, map_zero]
    exact Submodule.zero_mem _

private lemma lefschetzImageSubspace_iSup_eq_top (K : KahlerVectorSpace V) (k : ℕ) :
    (⨆ r : Fin (k / 2 + 1), lefschetzImageSubspace K k r.val) = ⊤ := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rw [eq_top_iff]; intro z _; exact Submodule.mem_iSup_of_mem ⟨0, by omega⟩ (by simp)
    | 1 => rw [eq_top_iff]; intro z _; exact Submodule.mem_iSup_of_mem ⟨0, by omega⟩ (by simp)
    | m + 2 =>
      let R : Submodule ℂ (ExteriorComplexSpace V (m + 2)) :=
        LinearMap.range (lefschetzMap K m).toLinearMap
      have hR_orth : Rᗮ = primitiveSubspace K (m + 2) := by
        ext z; rw [Submodule.mem_orthogonal, mem_primitiveSubspace_add_two_iff]
        constructor
        · intro hz
          refine ext_inner_left ℂ fun w ↦ ?_
          rw [inner_zero_right, ← inner_lefschetzMap_eq]
          exact hz (lefschetzMap K m w) ⟨w, rfl⟩
        · rintro hz _ ⟨w, rfl⟩
          change ⟪lefschetzMap K m w, z⟫_ℂ = 0
          rw [inner_lefschetzMap_eq, hz, inner_zero_right]
      have hsup : R ⊔ primitiveSubspace K (m + 2) = ⊤ := by
        rw [← hR_orth]; exact (Submodule.isCompl_orthogonal (K := R)).sup_eq_top
      rw [eq_top_iff]; intro z _
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : z ∈ _)
      refine Submodule.add_mem _ ?_ (Submodule.mem_iSup_of_mem ⟨0, by omega⟩ (by simpa using hv))
      obtain ⟨w, rfl⟩ := hu
      have hw : w ∈ ⨆ r : Fin (m / 2 + 1), lefschetzImageSubspace K m r.val := by
        rw [ih m (by omega)]; trivial
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hw
      obtain ⟨f, hfmem, hfsum⟩ := hw
      rw [ContinuousLinearMap.coe_coe, ← hfsum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), map_sum]
      refine Submodule.sum_mem _ fun r _ ↦ Submodule.mem_iSup_of_mem ⟨r.val + 1, by omega⟩ ?_
      simpa only [lefschetzPow_one] using lefschetzPow_mem_lefschetzImageSubspace K (t := 1)
        (hfmem r)

private lemma lefschetzImageSubspace_iSupIndep (K : KahlerVectorSpace V) (k : ℕ) :
    iSupIndep (fun r : Fin (k / 2 + 1) ↦ lefschetzImageSubspace K k r.val) := by
  rw [iSupIndep_def]; intro i; rw [Submodule.disjoint_def]; intro x hxi hx_sup
  have hle : (⨆ j ≠ i, lefschetzImageSubspace K k j.val) ≤
      (lefschetzImageSubspace K k i.val)ᗮ :=
    iSup₂_le fun j hji _ hw _ hu ↦
      (lefschetzImageSubspace_orthogonal K k (fun h ↦ hji (Fin.ext h.symm))).inner_eq hu hw
  exact inner_self_eq_zero.mp (hle hx_sup x hxi)

/-- Vanishing of Lefschetz summands `L^r P^{k - 2r}` whenever `k - 2 * r > dim_ℂ V`. -/
theorem lefschetzImageSubspace_eq_bot_of_lt_sub (K : KahlerVectorSpace V) {k r : ℕ}
    (h : K.complexDim < k - 2 * r) : lefschetzImageSubspace K k r = ⊥ := by
  rw [lefschetzImageSubspace_def]; split_ifs with h2r
  · rw [primitiveSubspace_eq_bot_of_gt K h, Submodule.map_bot, Submodule.map_bot]
  · rfl

private lemma eq_zero_of_lefschetzPow_sum_eq_zero (K : KahlerVectorSpace V) {k t : ℕ}
    (f : Fin (k / 2 + 1) → ExteriorComplexSpace V k)
    (hfmem : ∀ r, f r ∈ lefschetzImageSubspace K k r.val)
    (hz : ∑ r : Fin (k / 2 + 1), lefschetzPow K k t (f r) = 0)
    (r : Fin (k / 2 + 1)) (ht : k - 2 * r.val + (r.val + t) ≤ K.complexDim) : f r = 0 := by
  have horth_r : lefschetzPow K k t (f r) = 0 := by
    have hinner := congrArg (fun w ↦ ⟪lefschetzPow K k t (f r), w⟫_ℂ) hz
    rw [inner_zero_right, inner_sum, Finset.sum_eq_single r] at hinner
    · exact inner_self_eq_zero.mp hinner
    · intro j _ hjr
      exact (lefschetzImageSubspace_orthogonal K _ (fun h ↦ hjr (Fin.ext (by omega)))).inner_eq
        (lefschetzPow_mem_lefschetzImageSubspace K (hfmem r))
        (lefschetzPow_mem_lefschetzImageSubspace K (hfmem j))
    · intro h; exact False.elim (h (Finset.mem_univ r))
  obtain ⟨y, hy, hy_eq⟩ := (mem_lefschetzImageSubspace_of_le K (by have := r.isLt; omega) (f r)).mp
    (hfmem r)
  have hpow0 : lefschetzPow K (k - 2 * r.val) (r.val + t) y = 0 := by
    have hcomm : ∀ (d b : ℕ) (hb : d + 2 * r.val = b) (w : ExteriorComplexSpace V d),
        exteriorComplexCast V (by omega : d + 2 * (r.val + t) = b + 2 * t)
          (lefschetzPow K d (r.val + t) w) =
        lefschetzPow K b t (exteriorComplexCast V hb (lefschetzPow K d r.val w)) := by
      rintro d _ rfl w; exact lefschetzPow_add_apply K d r.val t w
    have h1 := hcomm (k - 2 * r.val) k (by omega) y
    rw [hy_eq, horth_r] at h1
    exact (exteriorComplexCast V _).injective (h1.trans (map_zero _).symm)
  have hnorm := norm_sq_lefschetzPow_of_mem_primitive K (k := k - 2 * r.val) (r := r.val + t)
    (by omega) hy
  rw [hpow0, norm_zero, zero_pow (by omega)] at hnorm
  have hprod_pos : 0 < ∏ j ∈ Finset.range (r.val + t),
      ((K.complexDim : ℝ) - (k - 2 * r.val : ℕ) - j) :=
    Finset.prod_pos fun j hj ↦ by
      have : ((k - 2 * r.val : ℕ) : ℝ) + j < K.complexDim := by
        exact_mod_cast (by have :=
          Finset.mem_range.mp hj; omega : (k - 2 * r.val) + j < K.complexDim)
      linarith
  have hmul_pos : 0 < ((r.val + t).factorial : ℝ) *
      ∏ j ∈ Finset.range (r.val + t), ((K.complexDim : ℝ) - (k - 2 * r.val : ℕ) - j) :=
    mul_pos (by positivity) hprod_pos
  have hy0 : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖y‖]))
  rw [← hy_eq, hy0, map_zero, map_zero]

private lemma lefschetzPow_injective_of_le (K : KahlerVectorSpace V) {k : ℕ}
    (hk : k ≤ K.complexDim) : Function.Injective (lefschetzPow K k (K.complexDim - k)) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  have hmem : z ∈ ⨆ r : Fin (k / 2 + 1), lefschetzImageSubspace K k r.val := by
    rw [lefschetzImageSubspace_iSup_eq_top K k]; trivial
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hmem
  obtain ⟨f, hfmem, hfsum⟩ := hmem
  rw [← hfsum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hz ⊢; rw [map_sum] at hz
  exact Finset.sum_eq_zero fun r _ ↦
    eq_zero_of_lefschetzPow_sum_eq_zero K f hfmem hz r (by have := r.isLt; omega)

/-- **Linear Hard Lefschetz isomorphism**: for `k ≤ dim_ℂ V`,
`L^{n - k} : ExteriorComplexSpace V k ≃ₗ[ℂ] ExteriorComplexSpace V (2 * n - k)`. -/
def hardLefschetzEquiv (K : KahlerVectorSpace V) {k : ℕ} (hk : k ≤ K.complexDim) :
    ExteriorComplexSpace V k ≃ₗ[ℂ] ExteriorComplexSpace V (2 * K.complexDim - k) :=
  let e := exteriorComplexCast V (by omega : k + 2 * (K.complexDim - k) = 2 * K.complexDim - k)
  let f : ExteriorComplexSpace V k →ₗ[ℂ] ExteriorComplexSpace V (2 * K.complexDim - k) :=
    e.toLinearMap.comp (lefschetzPow K k (K.complexDim - k)).toLinearMap
  have hinj : Function.Injective f := e.injective.comp (lefschetzPow_injective_of_le K hk)
  have hfin : ∀ d, Module.finrank ℂ (ExteriorComplexSpace V d) = (2 * K.complexDim).choose d :=
    fun d ↦ by
      rw [WithLp.complexificationEquivTensorLeft.symm.finrank_eq, Module.finrank_tensorProduct,
        Module.finrank_self, one_mul, exteriorPower.finrank_eq, K.finrank_eq]
  LinearEquiv.ofBijective f ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hfin, hfin, Nat.choose_symm (by omega : k ≤ 2 * K.complexDim)])).mp hinj⟩

theorem hardLefschetzEquiv_apply (K : KahlerVectorSpace V) {k : ℕ} (hk : k ≤ K.complexDim)
    (z : ExteriorComplexSpace V k) :
    hardLefschetzEquiv K hk z =
      exteriorComplexCast V (by omega : k + 2 * (K.complexDim - k) = 2 * K.complexDim - k)
        (lefschetzPow K k (K.complexDim - k) z) := by rfl

/-- Kernel characterization of primitive `k`-forms for `k ≤ dim_ℂ V`:
`z ∈ P^k ↔ L^{n - k + 1} z = 0`. -/
theorem mem_primitiveSubspace_iff_lefschetzPow_eq_zero (K : KahlerVectorSpace V) {k : ℕ}
    (hk : k ≤ K.complexDim) (z : ExteriorComplexSpace V k) :
    z ∈ primitiveSubspace K k ↔ lefschetzPow K k (K.complexDim - k + 1) z = 0 := by
  refine ⟨fun hz ↦ lefschetzPow_succ_eq_zero_of_mem_primitive K hk hz, fun hz ↦ ?_⟩
  have hmem : z ∈ ⨆ r : Fin (k / 2 + 1), lefschetzImageSubspace K k r.val := by
    rw [lefschetzImageSubspace_iSup_eq_top K k]; trivial
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hmem
  obtain ⟨f, hfmem, hfsum⟩ := hmem
  rw [← hfsum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hz ⊢; rw [map_sum] at hz
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simpa using hfmem ⟨0, by omega⟩
  · intro r _ hr0
    exact eq_zero_of_lefschetzPow_sum_eq_zero K f hfmem hz r
      (by have : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h); have := r.isLt; omega)
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Hard Lefschetz isomorphism and orthogonal primitive decomposition**:
1. For `k ≤ dim_ℂ V`, `lefschetzPow K k (n - k)` is bijective (`hardLefschetzEquiv`) and maps
   `⋀^{p, q}` into `⋀^{n - q, n - p}` for `p + q = k`,
2. For `k ≤ dim_ℂ V`, `z ∈ primitiveSubspace K k ↔ lefschetzPow K k (n - k + 1) z = 0`, and for
   `dim_ℂ V < k`, `primitiveSubspace K k = ⊥`,
3. Internal direct sum `ExteriorComplexSpace V k = ⨁_{r ≤ k/2} L^r P^{k - 2r}` with pairwise
   orthogonality of distinct summands and vanishing of summands with `k - 2 * r > dim_ℂ V`. -/
theorem hardLefschetz_primitiveDecomposition (K : KahlerVectorSpace V) (k : ℕ) :
    (∀ _ : k ≤ K.complexDim,
        Function.Bijective (lefschetzPow K k (K.complexDim - k)) ∧
        ∀ {p q : ℕ}, p + q = k → ∀ z ∈ bidegreeSubspace K k p q,
          lefschetzPow K k (K.complexDim - k) z ∈
            bidegreeSubspace K (k + 2 * (K.complexDim - k))
              (K.complexDim - q) (K.complexDim - p)) ∧
    (∀ _ : k ≤ K.complexDim, ∀ z : ExteriorComplexSpace V k,
        z ∈ primitiveSubspace K k ↔ lefschetzPow K k (K.complexDim - k + 1) z = 0) ∧
    (K.complexDim < k → primitiveSubspace K k = ⊥) ∧
    DirectSum.IsInternal (fun r : Fin (k / 2 + 1) ↦ lefschetzImageSubspace K k r.val) ∧
    (∀ r s : ℕ, r ≠ s → lefschetzImageSubspace K k r ⟂ lefschetzImageSubspace K k s) ∧
    (∀ r : ℕ, K.complexDim < k - 2 * r → lefschetzImageSubspace K k r = ⊥) := by
  refine ⟨fun hk ↦ ⟨?_, ?_⟩, fun hk z ↦ mem_primitiveSubspace_iff_lefschetzPow_eq_zero K hk z,
    primitiveSubspace_eq_bot_of_gt K,
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (lefschetzImageSubspace_iSupIndep K k) (lefschetzImageSubspace_iSup_eq_top K k),
    fun _ _ hne ↦ lefschetzImageSubspace_orthogonal K k hne,
    fun _ h ↦ lefschetzImageSubspace_eq_bot_of_lt_sub K h⟩
  · have hbij := (hardLefschetzEquiv K hk).bijective
    have hcomp : (hardLefschetzEquiv K hk : ExteriorComplexSpace V k → _) =
        (exteriorComplexCast V (by omega : k + 2 * (K.complexDim - k) = 2 * K.complexDim - k)) ∘
        (lefschetzPow K k (K.complexDim - k)) := by ext z; exact hardLefschetzEquiv_apply K hk z
    rw [hcomp] at hbij
    exact (exteriorComplexCast V _).bijective.of_comp_iff' _ |>.mp hbij
  · intro p q hpq z hz
    have hmem := lefschetzPow_mem_bidegreeSubspace K (K.complexDim - k) hz
    rwa [show p + (K.complexDim - k) = K.complexDim - q by omega,
      show q + (K.complexDim - k) = K.complexDim - p by omega] at hmem

end HardLefschetz

/-! ### 3. Canonical Kähler Orientation, Hodge Star, and Wedge Pairing -/

section KahlerOrientationAndHodgeStar

/-- Coefficient conjugation on `ExteriorComplexSpace V k`. -/
def kahlerConj (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k : ℕ) :
    ExteriorComplexSpace V k →ₗ⋆[ℂ] ExteriorComplexSpace V k :=
  WithLp.complexificationEquivTensorLeft.toLinearMap.comp
    ((TauCeti.tmulConj (⋀[ℝ]^k V)).comp
      WithLp.complexificationEquivTensorLeft.symm.toLinearMap)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The canonical real orientation on `V` induced by the complex structure `K.complexModule`. -/
def kahlerOrientation (K : KahlerVectorSpace V) : Orientation ℝ V (Fin (2 * K.complexDim)) :=
  let := K.complexModule
  have : IsScalarTower ℝ ℂ V := K.J.complexModule_isScalarTower
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  Orientation.reindex ℝ V (finCongr (by rw [K.complexDim_def, K.J.complexFinrank_def]))
    (TauCeti.complexOrientation V)

/-- Every `J`-adapted orthonormal basis `(e_0, J e_0, …, e_{n-1}, J e_{n-1})` is positively
oriented for `kahlerOrientation K`. -/
theorem adaptedBasis_orientation_eq_kahlerOrientation (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ i : Fin K.complexDim,
      b ⟨2 * i.val + 1, by omega⟩ = K.J (b ⟨2 * i.val, by omega⟩)) :
    b.toBasis.orientation = kahlerOrientation K := by
  let := K.complexModule
  have : IsScalarTower ℝ ℂ V := K.J.complexModule_isScalarTower
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let v : Fin K.complexDim → V := fun i ↦ b ⟨2 * i.val, by omega⟩
  have hIv : ∀ i : Fin K.complexDim, (Complex.I : ℂ) • v i = b ⟨2 * i.val + 1, by omega⟩ :=
    fun i ↦ by rw [K.J.complexModule_I_smul, hb i]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    let e := TauCeti.complexRealIndexEquiv K.complexDim
    let a : Fin (2 * K.complexDim) → ℝ := fun r ↦
      if (e.symm r).2 = 0 then (g (e.symm r).1).re else (g (e.symm r).1).im
    have hsum : ∑ r : Fin (2 * K.complexDim), a r • b r = 0 := by
      rw [← hg, ← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_two, K.J.complexModule_smul_def, ← hb j]
      have h0 : e (j, 0) = ⟨2 * j.val, by omega⟩ := Fin.ext (by simp [e])
      have h1 : e (j, 1) = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by simp [e])
      dsimp only [a, v]
      simp only [Equiv.symm_apply_apply]
      rw [h0, h1]
      have h1' : ¬((1 : Fin 2) = 0) := by decide
      simp [h1']
    have ha0 := Fintype.linearIndependent_iff.mp b.toBasis.linearIndependent a
      (by simpa [OrthonormalBasis.coe_toBasis] using hsum)
    have ha0_0 := ha0 (e (i, 0))
    have ha0_1 := ha0 (e (i, 1))
    dsimp only [a] at ha0_0 ha0_1
    simp only [Equiv.symm_apply_apply] at ha0_0 ha0_1
    have h1' : ¬((1 : Fin 2) = 0) := by decide
    simp only [↓reduceIte] at ha0_0
    simp only [h1', ↓reduceIte] at ha0_1
    exact Complex.ext ha0_0 ha0_1
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro w _; rw [← b.sum_repr w]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [← K.J.complexModule_ofReal_smul]
    refine Submodule.smul_mem _ _ ?_
    rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [show r = ⟨2 * a, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact Submodule.subset_span ⟨⟨a, by omega⟩, rfl⟩
    · rw [show r = ⟨2 * a + 1, by omega⟩ from Fin.ext (by dsimp; omega), ← hIv ⟨a, by omega⟩]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, by omega⟩, rfl⟩)
  let c : Module.Basis (Fin K.complexDim) ℂ V := Module.Basis.mk hli hsp
  have hceq : c.complexToReal.reindex (TauCeti.complexRealIndexEquiv K.complexDim) = b.toBasis := by
    ext r
    obtain ⟨⟨i, k2⟩, rfl⟩ := (TauCeti.complexRealIndexEquiv K.complexDim).surjective r
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.complexToReal_apply]
    fin_cases k2
    · have hreq : TauCeti.complexRealIndexEquiv K.complexDim (i, 0) = ⟨2 * i.val, by omega⟩ :=
        Fin.ext (by simp)
      change Complex.basisOneI 0 • c i = b (TauCeti.complexRealIndexEquiv K.complexDim (i, 0))
      rw [hreq]; simp [c, v]
    · have hreq : TauCeti.complexRealIndexEquiv K.complexDim (i, 1) =
          ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by simp)
      change Complex.basisOneI 1 • c i = b (TauCeti.complexRealIndexEquiv K.complexDim (i, 1))
      rw [hreq]; simp [c, hIv i]
  rw [← hceq, Module.Basis.orientation_reindex]
  have hdim : K.complexDim = Module.finrank ℂ V := by rw [K.complexDim_def, K.J.complexFinrank_def]
  simpa [kahlerOrientation] using c.complexOrientation_eq_reindex hdim

/-- Complex-linear Hodge star on `ExteriorComplexSpace V k` induced by `kahlerOrientation K`. -/
def kahlerHodgeStar (K : KahlerVectorSpace V) {k l : ℕ} (hkl : k + l = 2 * K.complexDim) :
    ExteriorComplexSpace V k ≃ₗ[ℂ] ExteriorComplexSpace V l :=
  have : Fact (Module.finrank ℝ V = 2 * K.complexDim) := ⟨K.finrank_eq⟩
  WithLp.complexificationEquivTensorLeft.symm.trans
    (((kahlerOrientation K).complexHodgeStar (by rw [K.finrank_eq]; exact hkl)).trans
      WithLp.complexificationEquivTensorLeft)

theorem kahlerHodgeStar_def (K : KahlerVectorSpace V) {k l : ℕ} (hkl : k + l = 2 * K.complexDim)
    (α : ExteriorComplexSpace V k) :
    let _ : Fact (Module.finrank ℝ V = 2 * K.complexDim) := ⟨K.finrank_eq⟩
    kahlerHodgeStar K hkl α =
      WithLp.complexificationEquivTensorLeft
        ((kahlerOrientation K).complexHodgeStar (by rw [K.finrank_eq]; exact hkl)
          (WithLp.complexificationEquivTensorLeft.symm α)) := by rfl

omit [FiniteDimensional ℝ V] in
theorem kahlerConj_apply (k : ℕ) (α : ExteriorComplexSpace V k) :
    kahlerConj V k α = WithLp.complexificationEquivTensorLeft
      (TauCeti.tmulConj _ (WithLp.complexificationEquivTensorLeft.symm α)) := by rfl

omit [FiniteDimensional ℝ V] in
@[simp]
theorem kahlerConj_kahlerConj (k : ℕ) (α : ExteriorComplexSpace V k) :
    kahlerConj V k (kahlerConj V k α) = α := by
  rw [kahlerConj_apply, kahlerConj_apply, LinearEquiv.symm_apply_apply, TauCeti.tmulConj_tmulConj,
    LinearEquiv.apply_symm_apply]

/-- Conjugate-linear Hodge star `α ↦ ⋆(ᾱ)` on `ExteriorComplexSpace V k`. -/
def kahlerBarHodgeStar (K : KahlerVectorSpace V) {k l : ℕ} (hkl : k + l = 2 * K.complexDim) :
    ExteriorComplexSpace V k →ₗ⋆[ℂ] ExteriorComplexSpace V l :=
  (kahlerHodgeStar K hkl).toLinearMap.comp (kahlerConj V k)

theorem kahlerBarHodgeStar_apply (K : KahlerVectorSpace V) {k l : ℕ}
    (hkl : k + l = 2 * K.complexDim) (α : ExteriorComplexSpace V k) :
    kahlerBarHodgeStar K hkl α = kahlerHodgeStar K hkl (kahlerConj V k α) := by rfl

/-- Complex-bilinear wedge pairing `ExteriorComplexSpace V k → ExteriorComplexSpace V l → ℂ`
normalized by the canonical Kähler orientation. -/
def kahlerWedgePairing (K : KahlerVectorSpace V) {k l : ℕ} (hkl : k + l = 2 * K.complexDim) :
    ExteriorComplexSpace V k →ₗ[ℂ] ExteriorComplexSpace V l →ₗ[ℂ] ℂ :=
  have : Fact (Module.finrank ℝ V = 2 * K.complexDim) := ⟨K.finrank_eq⟩
  ((kahlerOrientation K).complexWedgePairing (by rw [K.finrank_eq]; exact hkl)).compl₁₂
    WithLp.complexificationEquivTensorLeft.symm.toLinearMap
    WithLp.complexificationEquivTensorLeft.symm.toLinearMap

theorem kahlerWedgePairing_apply (K : KahlerVectorSpace V) {k l : ℕ}
    (hkl : k + l = 2 * K.complexDim) (α : ExteriorComplexSpace V k)
    (β : ExteriorComplexSpace V l) :
    let _ : Fact (Module.finrank ℝ V = 2 * K.complexDim) := ⟨K.finrank_eq⟩
    kahlerWedgePairing K hkl α β =
      (kahlerOrientation K).complexWedgePairing (by rw [K.finrank_eq]; exact hkl)
        (WithLp.complexificationEquivTensorLeft.symm α)
        (WithLp.complexificationEquivTensorLeft.symm β) := by rfl

/-- Volume pairing with `kahlerBarHodgeStar` recovers the Hermitian inner product `⟪β, α⟫_ℂ`. -/
@[simp]
theorem kahlerWedgePairing_kahlerBarHodgeStar (K : KahlerVectorSpace V) {k l : ℕ}
    (hkl : k + l = 2 * K.complexDim) (α β : ExteriorComplexSpace V k) :
    kahlerWedgePairing K hkl α (kahlerBarHodgeStar K hkl β) = ⟪β, α⟫_ℂ := by
  have : Fact (Module.finrank ℝ V = 2 * K.complexDim) := ⟨K.finrank_eq⟩
  rw [kahlerWedgePairing_apply, kahlerBarHodgeStar_apply, kahlerHodgeStar_def, kahlerConj_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← Orientation.barHodgeStar_apply,
    Orientation.complexWedgePairing_barHodgeStar, ← inner_complexificationEquivTensorLeft,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem kahlerConj_mem_bidegreeSubspace_iff (K : KahlerVectorSpace V) {k p q : ℕ}
    (α : ExteriorComplexSpace V k) :
    kahlerConj V k α ∈ bidegreeSubspace K k q p ↔ α ∈ bidegreeSubspace K k p q := by
  simp only [mem_bidegreeSubspace_iff, kahlerConj_apply, LinearEquiv.symm_apply_apply]
  exact (bidegreeDecomposition_exterior K k).2.2.2.1 p q _

/-- Coefficient conjugation commutes with iterated Lefschetz powers `L^r`. -/
theorem kahlerConj_lefschetzPow (K : KahlerVectorSpace V) (k r : ℕ)
    (α : ExteriorComplexSpace V k) :
    kahlerConj V (k + 2 * r) (lefschetzPow K k r α) =
      lefschetzPow K k r (kahlerConj V k α) := by
  obtain ⟨x, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective α
  rw [lefschetzPow_eq_complexify, complexifyL2_equivTensor, kahlerConj_apply, kahlerConj_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, complexifyL2_equivTensor,
    TauCeti.tmulConj_baseChange]

theorem kahlerConj_mem_primitiveSubspace_iff (K : KahlerVectorSpace V) {k : ℕ}
    (α : ExteriorComplexSpace V k) :
    kahlerConj V k α ∈ primitiveSubspace K k ↔ α ∈ primitiveSubspace K k := by
  match k with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    rw [mem_primitiveSubspace_add_two_iff, mem_primitiveSubspace_add_two_iff]
    obtain ⟨x, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective α
    rw [lambdaMap_eq_complexify, kahlerConj_apply, LinearEquiv.symm_apply_apply,
      complexifyL2_equivTensor, complexifyL2_equivTensor, ← TauCeti.tmulConj_baseChange]
    constructor
    · intro h
      have h1 : TauCeti.tmulConj _ ((realLambdaMap K m).baseChange ℂ x) = 0 :=
        WithLp.complexificationEquivTensorLeft.injective (h.trans (map_zero _).symm)
      have h2 := congrArg (TauCeti.tmulConj _) h1
      rw [TauCeti.tmulConj_tmulConj, map_zero] at h2; rw [h2, map_zero]
    · intro h
      have h1 : (realLambdaMap K m).baseChange ℂ x = 0 :=
        WithLp.complexificationEquivTensorLeft.injective (h.trans (map_zero _).symm)
      rw [h1, map_zero, map_zero]

private lemma kahlerBivector_mul_comm (K : KahlerVectorSpace V)
    (a : _root_.ExteriorAlgebra ℝ V) :
    (K.kahlerBivector : _root_.ExteriorAlgebra ℝ V) * a =
      a * (K.kahlerBivector : _root_.ExteriorAlgebra ℝ V) := by
  have hanti : ∀ u v : V,
      _root_.ExteriorAlgebra.ι ℝ u * _root_.ExteriorAlgebra.ι ℝ v =
        -(_root_.ExteriorAlgebra.ι ℝ v * _root_.ExteriorAlgebra.ι ℝ u) := fun u v ↦ by
    have h := _root_.ExteriorAlgebra.ι_sq_zero (R := ℝ) (u + v)
    rw [map_add, add_mul, mul_add, mul_add, _root_.ExteriorAlgebra.ι_sq_zero,
      _root_.ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have h2 : ∀ (u v : V) (x : _root_.ExteriorAlgebra ℝ V),
      (_root_.ExteriorAlgebra.ι ℝ u * _root_.ExteriorAlgebra.ι ℝ v) * x =
        x * (_root_.ExteriorAlgebra.ι ℝ u * _root_.ExteriorAlgebra.ι ℝ v) := fun u v x ↦ by
    induction x using _root_.ExteriorAlgebra.induction with
    | algebraMap r => simp [Algebra.commutes]
    | ι w =>
      rw [mul_assoc, hanti v w, mul_neg, ← mul_assoc, hanti u w, neg_mul, neg_neg, mul_assoc]
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  have hall : ∀ z : ⋀[ℝ]^2 V, (z : _root_.ExteriorAlgebra ℝ V) * a = a * z := fun z ↦ by
    have hz : z ∈ (⊤ : Submodule ℝ (⋀[ℝ]^2 V)) := trivial
    rw [← exteriorPower.ιMulti_span ℝ 2 V] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨m, rfl⟩ := hw
      change (_root_.ExteriorAlgebra.ιMulti ℝ 2 m) * a = a * (_root_.ExteriorAlgebra.ιMulti ℝ 2 m)
      rw [_root_.ExteriorAlgebra.ιMulti_succ_apply, _root_.ExteriorAlgebra.ιMulti_succ_apply,
        _root_.ExteriorAlgebra.ιMulti_zero_apply, mul_one]
      exact h2 (m 0) (m 1) a
    | zero => simp
    | add x y _ _ hx hy => simp only [Submodule.coe_add, add_mul, mul_add]; rw [hx, hy]
    | smul r x _ hx =>
      simp only [Submodule.coe_smul_of_tower, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hx]
  exact hall K.kahlerBivector

/-- Moving `L^r` across `kahlerWedgePairing`: `W(L^r α, β) = W(α, L^r β)`. -/
theorem kahlerWedgePairing_lefschetzPow_left (K : KahlerVectorSpace V) {k l r : ℕ}
    (h1 : (k + 2 * r) + l = 2 * K.complexDim) (h2 : k + (l + 2 * r) = 2 * K.complexDim)
    (α : ExteriorComplexSpace V k) (β : ExteriorComplexSpace V l) :
    kahlerWedgePairing K h1 (lefschetzPow K k r α) β =
      kahlerWedgePairing K h2 α (lefschetzPow K l r β) := by
  have : Fact (Module.finrank ℝ V = 2 * K.complexDim) := ⟨K.finrank_eq⟩
  have hcoe : ∀ (t d : ℕ) (w : ⋀[ℝ]^d V),
      (realLefschetzPow K d t w : _root_.ExteriorAlgebra ℝ V) =
        (K.kahlerBivector : _root_.ExteriorAlgebra ℝ V) ^ t * w :=
    fun t d w ↦ coe_realLefschetzPow_apply K d t w
  have hcomm : ∀ (t : ℕ) (a : _root_.ExteriorAlgebra ℝ V),
      (K.kahlerBivector : _root_.ExteriorAlgebra ℝ V) ^ t * a =
        a * (K.kahlerBivector : _root_.ExteriorAlgebra ℝ V) ^ t := fun t a ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, kahlerBivector_mul_comm K, mul_assoc]
  have hreal : ∀ (x : ⋀[ℝ]^k V) (y : ⋀[ℝ]^l V),
      wedgePairing (kahlerOrientation K).volumeEquiv (by rw [K.finrank_eq]; exact h1)
          (realLefschetzPow K k r x) y =
        wedgePairing (kahlerOrientation K).volumeEquiv (by rw [K.finrank_eq]; exact h2)
          x (realLefschetzPow K l r y) := fun x y ↦ by
    have hmul : ((realLefschetzPow K k r x : _root_.ExteriorAlgebra ℝ V) * y) =
        (x : _root_.ExteriorAlgebra ℝ V) * (realLefschetzPow K l r y : _root_.ExteriorAlgebra ℝ V)
          := by
      rw [hcoe, hcoe, ← mul_assoc, hcomm, mul_assoc]
    have htop : (realLefschetzPow K k r x : _root_.ExteriorAlgebra ℝ V) * y ∈
        ⋀[ℝ]^(Module.finrank ℝ V) V := by
      have hdeg : (k + 2 * r) + l = Module.finrank ℝ V := by rw [K.finrank_eq]; exact h1
      rw [← hdeg, ← exteriorPower.coe_wedge]
      exact (exteriorPower.wedge ℝ V (k + 2 * r) l (realLefschetzPow K k r x) y).2
    let z : ⋀[ℝ]^(Module.finrank ℝ V) V := ⟨_, htop⟩
    rw [exteriorPower.wedgePairing_apply_eq_of_coe_mul_eq _ _ _ _ z rfl,
      exteriorPower.wedgePairing_apply_eq_of_coe_mul_eq _ _ _ _ z hmul.symm]
  obtain ⟨x, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective α
  obtain ⟨y, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective β
  rw [lefschetzPow_eq_complexify, lefschetzPow_eq_complexify, complexifyL2_equivTensor,
    complexifyL2_equivTensor, kahlerWedgePairing_apply, kahlerWedgePairing_apply]
  simp only [LinearEquiv.symm_apply_apply]
  induction x using TensorProduct.inductionOn with
  | tmul c u =>
    induction y using TensorProduct.inductionOn with
    | tmul d w =>
      simp only [LinearMap.baseChange_tmul, Orientation.complexWedgePairing_tmul_tmul, hreal u w]
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx₁, hx₂]

/-- Graded commutativity of `kahlerWedgePairing`: `W(α, β) = (-1)^(k * l) W(β, α)`. -/
theorem kahlerWedgePairing_swap (K : KahlerVectorSpace V) {k l : ℕ}
    (hkl : k + l = 2 * K.complexDim) (hlk : l + k = 2 * K.complexDim)
    (α : ExteriorComplexSpace V k) (β : ExteriorComplexSpace V l) :
    kahlerWedgePairing K hkl α β = (-1 : ℂ) ^ (k * l) * kahlerWedgePairing K hlk β α := by
  have : Fact (Module.finrank ℝ V = 2 * K.complexDim) := ⟨K.finrank_eq⟩
  obtain ⟨x, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective α
  obtain ⟨y, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective β
  rw [kahlerWedgePairing_apply, kahlerWedgePairing_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  have hreal : ∀ (u : ⋀[ℝ]^k V) (w : ⋀[ℝ]^l V),
      wedgePairing (kahlerOrientation K).volumeEquiv (by rw [K.finrank_eq]; exact hkl) u w =
        (-1 : ℝ) ^ (k * l) *
          wedgePairing (kahlerOrientation K).volumeEquiv (by rw [K.finrank_eq]; exact hlk) w u :=
    fun u w ↦ by
      rw [← Orientation.inner_hodgeStar_apply, ← Orientation.inner_hodgeStar_apply, real_inner_comm,
        ← Orientation.inner_hodgeStar_hodgeStar (kahlerOrientation K)
          (by rw [K.finrank_eq]; exact hlk),
        Orientation.hodgeStar_hodgeStar, real_inner_smul_right, mul_comm k l]
  induction x using TensorProduct.inductionOn with
  | tmul c u =>
    induction y using TensorProduct.inductionOn with
    | tmul d w =>
      simp only [Orientation.complexWedgePairing_tmul_tmul, hreal u w]; push_cast; ring
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂, mul_add]
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂, mul_add]

/-- Complex conjugation of `kahlerWedgePairing`. -/
theorem star_kahlerWedgePairing (K : KahlerVectorSpace V) {k l : ℕ}
    (hkl : k + l = 2 * K.complexDim) (α : ExteriorComplexSpace V k)
    (β : ExteriorComplexSpace V l) :
    star (kahlerWedgePairing K hkl α β) =
      kahlerWedgePairing K hkl (kahlerConj V k α) (kahlerConj V l β) := by
  have : Fact (Module.finrank ℝ V = 2 * K.complexDim) := ⟨K.finrank_eq⟩
  obtain ⟨x, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective α
  obtain ⟨y, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective β
  rw [kahlerWedgePairing_apply, kahlerWedgePairing_apply, kahlerConj_apply, kahlerConj_apply]
  simp only [LinearEquiv.symm_apply_apply]
  induction x using TensorProduct.inductionOn with
  | tmul c u =>
    induction y using TensorProduct.inductionOn with
    | tmul d w => simp [TauCeti.tmulConj_tmul, mul_assoc]
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]

end KahlerOrientationAndHodgeStar

end Geometry.Kahler.LinearHodge
