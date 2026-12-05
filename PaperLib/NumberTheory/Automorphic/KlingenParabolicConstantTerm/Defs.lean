module

public import PaperLib.Geometry.Building.UnitaryTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Klingen Parabolic Subgroups, Levi Decomposition, Heisenberg Radicals, and Modular Characters

Structure theory of maximal parabolic subgroups `Q_r` (`0 ≤ r ≤ n`) of the split unitary group
`U(n, n)` (and similitude group `GU(n, n)`) over a commutative ring `K` with involution `σ`,
proved strictly from standard Lean axioms: 3×3 block characterization, Levi isomorphism
`M_r ≃* GL_r(K) × U(n - r, n - r)`, two-step Heisenberg unipotent radical `U_r` with short exact
sequence `1 → Z_r → U_r → Mat_{r × 2(n-r)}(K) → 1` and center `Z_r ≅ Herm_r(K, σ)`, Levi
conjugation action, and the modular character `δ_{Q_r}(a, h) = |N(det a)|^{2n - r}`.

## Main definitions

- `antiDiagMat`, `splitSkewForm`, `starMat`: anti-diagonal reversal matrix `A_r`, skew-Hermitian
  form `J_n`, and `σ`-conjugate transpose.
- `splitUnitaryGroup`, `splitSimilitudeGroup`, `similitudeChar`: split unitary group `U(n, n)`,
  similitude group `GU(n, n)`, and similitude character `μ : GU(n, n) →* Kˣ`.
- `stdIsotropicSubspace`, `block3Equiv`, `block3Mat`, `antiDiagStarInv`, `klingenParabolic`:
  standard isotropic subspace `X_r`, 3×3 block decomposition, and maximal Klingen parabolic `Q_r`.
- `leviEmbed`, `leviProj`, `leviSubgroup`, `leviEquiv`: Levi embedding, projection, subgroup `M_r`,
  and isomorphism `GL_r(K) × U(n - r, n - r) ≃* M_r`.
- `unipotentRadical`, `heisenbergMat`, `heisenbergElem`, `heisenbergAbProj`, `heisenbergCenter`,
  `hermitianMatSubgroup`, `HermitianMat`, `heisenbergCenterEquivHermitian`: two-step Heisenberg
  unipotent radical `U_r`, abelianization projection, and center `Z_r ≃* Herm_r(K, σ)`.
- `leftMulMatrix`, `rightMulMatrix`, `klingenModChar`: adjoint matrix multiplication maps and
  modular character `δ_{Q_r}`.

## Main results

- `inv_val_of_mem_splitUnitaryGroup`, `det_mul_sigma_det_eq_one`,
  `ker_similitudeChar_eq_splitUnitaryGroup`: basic invariants of `U(n, n)` and `GU(n, n)`.
- `mem_klingenParabolic_iff_map_eq`, `mem_klingenParabolic_iff_block3`: 3×3 block-upper-triangular
  characterization of `Q_r`.
- `klingenParabolic_levi_unipotent_factor`: unique Levi decomposition `Q_r = M_r ⋉ U_r`.
- `heisenbergElem_mul`, `heisenbergElem_inv`, `heisenbergElem_commutator`,
  `exists_unique_heisenbergElem`, `ker_heisenbergAbProj_eq_heisenbergCenter`,
  `heisenbergAbProj_surjective`, `heisenbergCenter_le_center`,
  `commutator_unipotentRadical_le_heisenbergCenter`, `leviEmbed_conj_heisenbergElem`:
  Heisenberg group law, short exact sequence, and Levi conjugation action.
- `det_leftMulMatrix`, `det_rightMulMatrix`, `det_conjStarMatrix`, `klingenModChar_mul`,
  `klingenModChar_leviEmbed`, `klingenModChar_unipotent_eq_one`,
  `klingenModChar_eq_hom_mul_center`: adjoint determinants and modular character identities.

## References

- H. Klingen, *Zum Darstellungssatz für Siegelsche Modulformen*, Math. Z. 102 (1967), 30–43,
  doi:10.1007/bf01110283.
- S. Böcherer, *Über die Fourier-Jacobi-Entwicklung Siegelscher Eisensteinreihen*, Math. Z. 183
  (1983), 21–46, doi:10.1007/bf01187213.
- H. Klingen, *Introductory Lectures on Siegel Modular Forms*, Cambridge University Press (1990),
  doi:10.1017/cbo9780511619878.
- G. Shimura, *Eisenstein series and zeta functions on symplectic groups*, Invent. Math. 119
  (1995), 539–584, doi:10.1007/bf01245192.
- M.-L. Hsieh, *Eisenstein congruence on unitary groups and Iwasawa main conjectures for CM
  fields*, J. Amer. Math. Soc. 27 (2014), 753–862, doi:10.1090/s0894-0347-2014-00786-4.
-/

public section
open Matrix
open scoped commutatorElement
namespace PaperLib.NumberTheory.Automorphic.UnitaryKlingen

/-! ### 1. Split Unitary and Similitude Groups `U(n, n)` and `GU(n, n)` -/
section SplitUnitary

/-- The `r × r` anti-diagonal reversal matrix `A_r` with `1`s on the anti-diagonal. -/
@[expose] def antiDiagMat (K : Type*) [CommRing K] (r : ℕ) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0

theorem antiDiagMat_def (K : Type*) [CommRing K] (r : ℕ) :
    antiDiagMat K r = Matrix.of fun i j ↦ if i.rev = j then 1 else 0 := rfl

@[simp, grind =] theorem antiDiagMat_apply (K : Type*) [CommRing K] (r : ℕ) (i j : Fin r) :
    antiDiagMat K r i j = if i.rev = j then 1 else 0 := rfl

theorem antiDiagMat_transpose (K : Type*) [CommRing K] (r : ℕ) :
    (antiDiagMat K r)ᵀ = antiDiagMat K r := by
  ext i j
  simp only [transpose_apply, antiDiagMat_apply,
    show j.rev = i ↔ i.rev = j by constructor <;> rintro rfl <;> exact Fin.rev_rev _]

@[simp] theorem antiDiagMat_mul_self (K : Type*) [CommRing K] (r : ℕ) :
    antiDiagMat K r * antiDiagMat K r = 1 := by
  ext i j
  simp only [Matrix.mul_apply, antiDiagMat_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp [Fin.rev_rev]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ i.rev) h

/-- The standard anti-diagonal skew-Hermitian form `J_n` on `K^{2n}`. -/
@[expose] def splitSkewForm (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
  Matrix.of fun i j ↦
    if i.1 < n then (if i.1 + j.1 = 2 * n - 1 then 1 else 0)
    else (if i.1 + j.1 = 2 * n - 1 then -1 else 0)

theorem splitSkewForm_def (K : Type*) [CommRing K] (n : ℕ) :
    splitSkewForm K n = Matrix.of fun i j ↦
      if i.1 < n then (if i.1 + j.1 = 2 * n - 1 then 1 else 0)
      else (if i.1 + j.1 = 2 * n - 1 then -1 else 0) := rfl

@[simp, grind =] theorem splitSkewForm_apply (K : Type*) [CommRing K] (n : ℕ)
    (i j : Fin (2 * n)) :
    splitSkewForm K n i j =
      if i.1 < n then (if i.1 + j.1 = 2 * n - 1 then 1 else 0)
      else (if i.1 + j.1 = 2 * n - 1 then -1 else 0) := rfl

theorem splitSkewForm_transpose (K : Type*) [CommRing K] (n : ℕ) :
    (splitSkewForm K n)ᵀ = -splitSkewForm K n := by
  ext i j
  simp only [transpose_apply, splitSkewForm_apply]
  by_cases h : j.1 + i.1 = 2 * n - 1
  · have h' : i.1 + j.1 = 2 * n - 1 := by omega
    by_cases hj : j.1 < n
    · have hi : ¬ i.1 < n := by omega
      simp [h, h', hj, hi]
    · have hi : i.1 < n := by omega
      simp [h, h', hj, hi]
  · have h' : i.1 + j.1 ≠ 2 * n - 1 := by omega
    by_cases hj : j.1 < n <;> by_cases hi : i.1 < n <;> simp [h, h', hj, hi]

@[simp] theorem splitSkewForm_mul_self (K : Type*) [CommRing K] (n : ℕ) :
    splitSkewForm K n * splitSkewForm K n = -1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, splitSkewForm_apply]
  rw [Finset.sum_eq_single i.rev]
  · have hsum : i.1 + i.rev.1 = 2 * n - 1 := by rw [Fin.val_rev]; omega
    have hrev : i.rev.1 + j.1 = 2 * n - 1 ↔ i = j := by
      constructor
      · intro h; ext; rw [Fin.val_rev] at h; omega
      · rintro rfl; rw [Fin.val_rev]; omega
    by_cases hi : i.1 < n
    · have hri : ¬ i.rev.1 < n := by rw [Fin.val_rev]; omega
      simp only [hsum, hi, hri, hrev, ↓reduceIte, one_mul]; split_ifs <;> simp
    · have hri : i.rev.1 < n := by rw [Fin.val_rev]; omega
      simp only [hsum, hi, hri, hrev, ↓reduceIte, neg_one_mul]
  · intro k _ hk
    have hne : i.1 + k.1 ≠ 2 * n - 1 := by
      intro h; apply hk; ext; rw [Fin.val_rev]; omega
    by_cases hi : i.1 < n <;> simp [hi, hne]
  · intro h; exact absurd (Finset.mem_univ i.rev) h

variable {K : Type*} [CommRing K]

/-- The `σ`-conjugate transpose `M^* = (M.map σ)ᵀ`. -/
def starMat {m n : Type*} (σ : K →+* K) (M : Matrix m n K) : Matrix n m K := (M.map σ)ᵀ
section StarMatAPI
variable (σ : K →+* K)
theorem starMat_def {m n : Type*} (M : Matrix m n K) : starMat σ M = (M.map σ)ᵀ := by rfl

@[simp, grind =] theorem starMat_apply {m n : Type*} (M : Matrix m n K) (i : n) (j : m) :
    starMat σ M i j = σ (M j i) := by rfl

@[simp] theorem starMat_zero {m n : Type*} : starMat σ (0 : Matrix m n K) = 0 := by ext i j; simp

@[simp] theorem starMat_one {n : Type*} [DecidableEq n] : starMat σ (1 : Matrix n n K) = 1 := by
  ext i j; simp only [starMat_apply, Matrix.one_apply, eq_comm]; split_ifs <;> simp

@[simp] theorem starMat_add {m n : Type*} (M N : Matrix m n K) :
    starMat σ (M + N) = starMat σ M + starMat σ N := by ext i j; simp

@[simp] theorem starMat_neg {m n : Type*} (M : Matrix m n K) :
    starMat σ (-M) = -starMat σ M := by ext i j; simp

@[simp] theorem starMat_sub {m n : Type*} (M N : Matrix m n K) :
    starMat σ (M - N) = starMat σ M - starMat σ N := by ext i j; simp

@[simp] theorem starMat_smul {m n : Type*} (c : K) (M : Matrix m n K) :
    starMat σ (c • M) = σ c • starMat σ M := by ext i j; simp

@[simp] theorem starMat_mul {l m n : Type*} [Fintype m] (M : Matrix l m K) (N : Matrix m n K) :
    starMat σ (M * N) = starMat σ N * starMat σ M := by
  rw [starMat_def, Matrix.map_mul, transpose_mul]; rfl

@[simp] theorem starMat_antiDiagMat (r : ℕ) : starMat σ (antiDiagMat K r) = antiDiagMat K r := by
  ext i j; simp only [starMat_apply, antiDiagMat_apply,
    show j.rev = i ↔ i.rev = j by constructor <;> rintro rfl <;> exact Fin.rev_rev _]
  split_ifs <;> simp

@[simp] theorem starMat_splitSkewForm (n : ℕ) :
    starMat σ (splitSkewForm K n) = -splitSkewForm K n := by
  rw [starMat_def, show (splitSkewForm K n).map σ = splitSkewForm K n by
    ext i j; simp only [Matrix.map_apply, splitSkewForm_apply]; split_ifs <;> simp,
      splitSkewForm_transpose]
end StarMatAPI
@[simp] theorem starMat_starMat {m n : Type*} {σ : K →+* K} (hσ : Function.Involutive σ)
    (M : Matrix m n K) : starMat σ (starMat σ M) = M := by ext i j; simp [hσ (M i j)]
local notation "J_" => splitSkewForm K
/-- The split unitary group `U(n, n) ≤ GL_{2n}(K)` preserving `splitSkewForm K n`. -/
@[expose] def splitUnitaryGroup (σ : K →+* K) (n : ℕ) : Subgroup (GL (Fin (2 * n)) K) :=
  BruhatTits.unitaryGroup σ (splitSkewForm K n)

theorem splitUnitaryGroup_def (σ : K →+* K) (n : ℕ) :
    splitUnitaryGroup σ n = BruhatTits.unitaryGroup σ (splitSkewForm K n) := by rfl

@[simp, grind =] theorem mem_splitUnitaryGroup_iff {σ : K →+* K} {n : ℕ} {g : GL (Fin (2 * n)) K} :
    g ∈ splitUnitaryGroup σ n ↔ starMat σ g.val * J_ n * g.val = J_ n := by rfl

/-- Inverse formula `g⁻¹ = -J_n g^* J_n` for elements of `U(n, n)`. -/
theorem inv_val_of_mem_splitUnitaryGroup {σ : K →+* K} {n : ℕ} {g : GL (Fin (2 * n)) K}
    (hg : g ∈ splitUnitaryGroup σ n) : g.inv = -J_ n * starMat σ g.val * J_ n := by
  have hm : (-J_ n * starMat σ g.val * J_ n) * g.val = 1 := by
    rw [neg_mul, neg_mul, neg_mul, mul_assoc, mul_assoc, ← mul_assoc (starMat σ g.val),
      mem_splitUnitaryGroup_iff.mp hg, splitSkewForm_mul_self, neg_neg]
  rw [← one_mul g.inv, ← hm, mul_assoc, g.val_inv, mul_one]

/-- The determinant of any element of `U(n, n)` has `σ`-norm `1`. -/
theorem det_mul_sigma_det_eq_one {σ : K →+* K} {n : ℕ} {g : GL (Fin (2 * n)) K}
    (hg : g ∈ splitUnitaryGroup σ n) : σ (g.det : K) * (g.det : K) = 1 := by
  change σ g.val.det * g.val.det = 1
  have hsq : (J_ n).det * (J_ n).det = 1 := by
    rw [← det_mul, splitSkewForm_mul_self, det_neg, det_one]; simp [pow_mul]
  have h1 := congrArg Matrix.det (mem_splitUnitaryGroup_iff.mp hg)
  have hmap : (g.val.map σ).det = σ g.val.det := (RingHom.map_det σ g.val).symm
  rw [det_mul, det_mul, starMat_def, det_transpose, hmap] at h1
  refine (IsUnit.of_mul_eq_one _ hsq).mul_right_cancel ?_; rw [one_mul, mul_right_comm, h1]

private theorem similitude_mul_eq {σ : K →+* K} {n : ℕ} {g h : GL (Fin (2 * n)) K} {μ₁ μ₂ : Kˣ}
    (h1 : starMat σ g.val * J_ n * g.val = (μ₁ : K) • J_ n)
    (h2 : starMat σ h.val * J_ n * h.val = (μ₂ : K) • J_ n) :
    starMat σ (g.val * h.val) * J_ n * (g.val * h.val) = ((μ₁ * μ₂ : Kˣ) : K) • J_ n := by
  rw [starMat_mul, show starMat σ h.val * starMat σ g.val * J_ n * (g.val * h.val) =
    starMat σ h.val * (starMat σ g.val * J_ n * g.val) * h.val by simp only [mul_assoc],
    h1, Matrix.mul_smul, Matrix.smul_mul, h2, smul_smul, Units.val_mul]

private theorem sigma_unit_inv_eq {σ : K →+* K} {u : Kˣ} (hu : σ (u : K) = (u : K)) :
    σ (u⁻¹ : Kˣ) = (u⁻¹ : Kˣ) := by
  have hp : σ (u⁻¹ : Kˣ) * (u : K) = 1 := by rw [← hu, ← _root_.map_mul, Units.inv_mul, map_one]
  rw [← _root_.mul_one (σ (u⁻¹ : Kˣ)), ← Units.mul_inv u, ← _root_.mul_assoc, hp, _root_.one_mul]

/-- The split unitary similitude group `GU(n, n) ≤ GL_{2n}(K)`. -/
def splitSimilitudeGroup (σ : K →+* K) (n : ℕ) : Subgroup (GL (Fin (2 * n)) K) where
  carrier := {g | ∃ μ : Kˣ, σ μ = μ ∧ starMat σ g.val * J_ n * g.val = (μ : K) • J_ n}
  one_mem' := ⟨1, map_one σ, by simp⟩
  mul_mem' {_ _} := fun ⟨μ₁, hσ₁, h1⟩ ⟨μ₂, hσ₂, h2⟩ ↦
    ⟨μ₁ * μ₂, by simp [hσ₁, hσ₂], similitude_mul_eq h1 h2⟩
  inv_mem' {g} := fun ⟨μ, hσμ, h1⟩ ↦ ⟨μ⁻¹, sigma_unit_inv_eq hσμ, by
    have hl : starMat σ (g⁻¹ : GL (Fin (2 * n)) K).val * starMat σ g.val = 1 := by
      rw [← starMat_mul, Units.mul_inv, starMat_one]
    nth_rw 1 [show J_ n = ((μ⁻¹ : Kˣ) : K) • (starMat σ g.val * J_ n * g.val) by
      rw [h1, smul_smul, Units.inv_mul, one_smul]]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, ← mul_assoc, hl, one_mul, mul_assoc,
      Units.mul_inv, mul_one]⟩

theorem splitSimilitudeGroup_def (σ : K →+* K) (n : ℕ) :
    (splitSimilitudeGroup σ n : Set (GL (Fin (2 * n)) K)) =
      {g | ∃ μ : Kˣ, σ μ = μ ∧ starMat σ g.val * J_ n * g.val = (μ : K) • J_ n} := by rfl

@[grind =] theorem mem_splitSimilitudeGroup_iff {σ : K →+* K} {n : ℕ}
    {g : GL (Fin (2 * n)) K} : g ∈ splitSimilitudeGroup σ n ↔
      ∃ μ : Kˣ, σ μ = μ ∧ starMat σ g.val * J_ n * g.val = (μ : K) • J_ n := by rfl

theorem splitUnitaryGroup_le_splitSimilitudeGroup (σ : K →+* K) (n : ℕ) :
    splitUnitaryGroup σ n ≤ splitSimilitudeGroup σ n :=
  fun _ hg ↦ ⟨1, map_one σ, by simpa [mem_splitUnitaryGroup_iff] using hg⟩

/-- Uniqueness of the similitude factor when `0 < n`. -/
theorem similitude_factor_unique {n : ℕ} (hn : 0 < n) {μ₁ μ₂ : Kˣ}
    (h : (μ₁ : K) • J_ n = (μ₂ : K) • J_ n) : μ₁ = μ₂ := by
  ext; simpa [splitSkewForm_apply, hn] using congrFun (congrFun h ⟨0, by omega⟩) ⟨2 * n -
    1, by omega⟩

/-- The similitude character `μ : GU(n, n) →* Kˣ` for `0 < n`. -/
noncomputable def similitudeChar (σ : K →+* K) {n : ℕ} (hn : 0 < n) :
    splitSimilitudeGroup σ n →* Kˣ where
  toFun g := Classical.choose (mem_splitSimilitudeGroup_iff.mp g.2)
  map_one' := similitude_factor_unique (K := K) hn (by
    simpa using (Classical.choose_spec
      (mem_splitSimilitudeGroup_iff.mp (1 : splitSimilitudeGroup σ n).2)).2.symm)
  map_mul' g h := similitude_factor_unique (K := K) hn (by
    rw [← (Classical.choose_spec (mem_splitSimilitudeGroup_iff.mp (g * h).2)).2]
    exact similitude_mul_eq (Classical.choose_spec (mem_splitSimilitudeGroup_iff.mp g.2)).2
      (Classical.choose_spec (mem_splitSimilitudeGroup_iff.mp h.2)).2)

theorem similitudeChar_spec {σ : K →+* K} {n : ℕ} (hn : 0 < n) (g : splitSimilitudeGroup σ n) :
    σ (similitudeChar σ hn g : K) = (similitudeChar σ hn g : K) ∧
      starMat σ g.1.val * J_ n * g.1.val = (similitudeChar σ hn g : K) • J_ n :=
  Classical.choose_spec (mem_splitSimilitudeGroup_iff.mp g.2)

theorem mem_ker_similitudeChar_iff {σ : K →+* K} {n : ℕ} (hn : 0 < n)
    (g : splitSimilitudeGroup σ n) :
    g ∈ (similitudeChar σ hn).ker ↔ g.1 ∈ splitUnitaryGroup σ n := by
  rw [MonoidHom.mem_ker, mem_splitUnitaryGroup_iff]
  exact ⟨fun h ↦ by have hs := (similitudeChar_spec hn g).2; rwa [h, Units.val_one, one_smul] at hs,
    fun h ↦ similitude_factor_unique (K := K) hn
      (by rw [← (similitudeChar_spec hn g).2, h, Units.val_one, one_smul])⟩

theorem ker_similitudeChar_eq_splitUnitaryGroup (σ : K →+* K) {n : ℕ} (hn : 0 < n) :
    (similitudeChar σ hn).ker.map (splitSimilitudeGroup σ n).subtype = splitUnitaryGroup σ n := by
  ext g; simp only [Subgroup.mem_map, Subgroup.coe_subtype]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (mem_ker_similitudeChar_iff hn x).mp hx, fun hg ↦
    ⟨⟨g, splitUnitaryGroup_le_splitSimilitudeGroup σ n hg⟩,
      (mem_ker_similitudeChar_iff hn _).mpr hg, rfl⟩⟩
end SplitUnitary

/-! ### 2. Standard Isotropic Subspaces `X_r`, 3×3 Block Algebra, and Maximal Parabolics `Q_r` -/
section BlockParabolic
/-- The standard `r`-dimensional totally isotropic subspace `X_r ≤ K^{2n}` (`r ≤ n`). -/
def stdIsotropicSubspace (K : Type*) [CommRing K] (n r : ℕ) (hr : r ≤ n) :
    Submodule K (Fin (2 * n) → K) :=
  Submodule.span K (Set.range fun i : Fin r ↦ Pi.single (⟨i.1, by omega⟩ : Fin (2 * n)) (1 : K))

theorem stdIsotropicSubspace_def (K : Type*) [CommRing K] (n r : ℕ) (hr : r ≤ n) :
    stdIsotropicSubspace K n r hr = Submodule.span K
      (Set.range fun i : Fin r ↦ Pi.single (⟨i.1, by omega⟩ : Fin (2 * n)) (1 : K)) := by rfl
variable {K : Type*} [CommRing K]
local notation "J_" => splitSkewForm K
local notation "A_" => antiDiagMat K
@[grind =] theorem mem_stdIsotropicSubspace_iff {n r : ℕ} (hr : r ≤ n)
    {v : Fin (2 * n) → K} :
    v ∈ stdIsotropicSubspace K n r hr ↔ ∀ j : Fin (2 * n), r ≤ j.1 → v j = 0 := by
  refine ⟨fun hv ↦ Submodule.span_induction (fun _ ⟨i, hi⟩ j hj ↦ hi ▸ Pi.single_eq_of_ne
      (fun h ↦ by have := i.2; have := congrArg Fin.val h; dsimp at this; omega) _)
    (fun _ _ ↦ rfl) (fun _ _ _ _ hx hy j hj ↦ by simp [hx j hj, hy j hj])
    (fun _ _ _ hx j hj ↦ by simp [hx j hj]) hv, fun hv ↦ ?_⟩
  rw [show v = ∑ i : Fin r, v ⟨i.1, by omega⟩ • Pi.single (⟨i.1, by omega⟩ : Fin (2 * n)) (1 : K) by
    ext j; rw [Finset.sum_apply]; by_cases hj : j.1 < r
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩ (fun i _ hi ↦ by
        have hne : j ≠ ⟨i.1, by omega⟩ := fun h ↦ hi (Fin.ext (congrArg Fin.val h).symm)
        simp [Pi.single_eq_of_ne hne]) (by simp)]; simp
    · rw [hv j (by omega)]; symm; exact Finset.sum_eq_zero fun i _ ↦ by
        have hne : j ≠ ⟨i.1, by omega⟩ := fun h ↦ by
          have := i.2; have := congrArg Fin.val h; dsimp at this; omega
        simp [Pi.single_eq_of_ne hne]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `X_r` is totally isotropic for `hermitianPairing σ (splitSkewForm K n)`. -/
theorem isTotallyIsotropic_stdIsotropicSubspace (σ : K →+* K) {n r : ℕ} (hr : r ≤ n)
    {u v : Fin (2 * n) → K} (hu : u ∈ stdIsotropicSubspace K n r hr)
    (hv : v ∈ stdIsotropicSubspace K n r hr) : BruhatTits.hermitianPairing σ (J_ n) u v = 0 := by
  rw [BruhatTits.hermitianPairing_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hi : r ≤ i.1; · simp [(mem_stdIsotropicSubspace_iff hr).mp hu i hi]
  · by_cases hj : r ≤ j.1; · simp [(mem_stdIsotropicSubspace_iff hr).mp hv j hj]
    · simp only [splitSkewForm_apply, show i.1 + j.1 ≠
      2 * n - 1 by omega, ↓reduceIte]; split_ifs <;> simp

/-- Over a field, `dim_K X_r = r`. -/
theorem finrank_stdIsotropicSubspace {F : Type*} [Field F] {n r : ℕ} (hr : r ≤ n) :
    Module.finrank F (stdIsotropicSubspace F n r hr) = r := by
  let e : (Fin r → F) ≃ₗ[F] stdIsotropicSubspace F n r hr :=
    ⟨⟨⟨fun c ↦ ⟨fun j ↦ if h : j.1 < r then c ⟨j.1, h⟩ else 0,
      (mem_stdIsotropicSubspace_iff hr).mpr fun j hj ↦ by simp [Nat.not_lt.mpr hj]⟩,
      fun _ _ ↦ Subtype.ext (funext fun j ↦ by simp; split_ifs <;> simp)⟩,
      fun _ _ ↦ Subtype.ext (funext fun j ↦ by simp)⟩, fun v i ↦ v.1 ⟨i.1, by omega⟩,
      fun _ ↦ by ext i; simp, fun v ↦ Subtype.ext (funext fun j ↦ by
        by_cases h : j.1 < r; · simp [h]
        · simp [h, (mem_stdIsotropicSubspace_iff hr).mp v.2 j (by omega)])⟩
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- The 3-block index equivalence `Fin r ⊕ (Fin (2*(n-r)) ⊕ Fin r) ≃ Fin (2*n)`. -/
@[expose] def block3Equiv {n r : ℕ} (hr : r ≤
  n) : Fin r ⊕ (Fin (2 * (n - r)) ⊕ Fin r) ≃ Fin (2 * n) where
  toFun | .inl i => ⟨i.1, by omega⟩ | .inr (.inl j) => ⟨r + j.1, by omega⟩
        | .inr (.inr k) => ⟨r + 2 * (n - r) + k.1, by omega⟩
  invFun i := if h1 : i.1 < r then .inl ⟨i.1, h1⟩
    else if h2 : i.1 < r + 2 * (n - r) then .inr (.inl ⟨i.1 - r, by omega⟩)
    else .inr (.inr ⟨i.1 - (r + 2 * (n - r)), by omega⟩)
  left_inv x := by
    rcases x with i | (j | k)
    · dsimp; rw [dite_eq_left i.2]
    · dsimp; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; congr 2; ext; dsimp; omega
    · dsimp; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; congr 2; ext; dsimp; omega
  right_inv i := by
    by_cases h1 : i.1 < r; · simp [h1]
    · by_cases h2 : i.1 < r + 2 * (n - r) <;>
        exact Fin.ext (by simp only [h1, h2, ↓reduceDIte]; omega)

@[simp] theorem block3Equiv_inl_val {n r : ℕ} (hr : r ≤ n) (i : Fin r) :
    (block3Equiv hr (.inl i)).1 = i.1 := rfl

@[simp] theorem block3Equiv_mid_val {n r : ℕ} (hr : r ≤ n) (j : Fin (2 * (n - r))) :
    (block3Equiv hr (.inr (.inl j))).1 = r + j.1 := rfl

@[simp] theorem block3Equiv_inr_val {n r : ℕ} (hr : r ≤ n) (k : Fin r) :
    (block3Equiv hr (.inr (.inr k))).1 = r + 2 * (n - r) + k.1 := rfl

private abbrev Mf (K : Type*) (a b : ℕ) := Matrix (Fin a) (Fin b) K

private abbrev B3 (n r : ℕ) := Fin r ⊕ (Fin (2 * (n - r)) ⊕ Fin r)

private def block3Raw {n r : ℕ} (a0 : Mf K r r) (a1 : Mf K r (2 * (n - r))) (a2 : Mf K r r)
    (a3 : Mf K (2 * (n - r)) r) (a4 : Mf K (2 * (n - r)) (2 * (n - r))) (a5 : Mf K (2 * (n - r)) r)
    (a6 : Mf K r r) (a7 : Mf K r (2 * (n - r))) (a8 : Mf K r r) : Matrix (B3 n r) (B3 n r) K
  | .inl i, .inl j => a0 i j | .inl i, .inr (.inl j) => a1 i j | .inl i, .inr (.inr j) => a2 i j
  | .inr (.inl i), .inl j => a3 i j | .inr (.inl i), .inr (.inl j) => a4 i j
  | .inr (.inl i), .inr (.inr j) => a5 i j | .inr (.inr i), .inl j => a6 i j
  | .inr (.inr i), .inr (.inl j) => a7 i j | .inr (.inr i), .inr (.inr j) => a8 i j

/-- Construct a `2n × 2n` matrix from its `3 × 3` blocks of sizes `(r, 2(n-r), r)`. -/
def block3Mat {n r : ℕ} (hr : r ≤ n) (a₀₀ : Matrix (Fin r) (Fin r) K)
    (a₀₁ : Matrix (Fin r) (Fin (2 * (n - r))) K) (a₀₂ : Matrix (Fin r) (Fin r) K)
    (a₁₀ : Matrix (Fin (2 * (n - r))) (Fin r) K)
    (a₁₁ : Matrix (Fin (2 * (n - r))) (Fin (2 * (n - r))) K)
    (a₁₂ : Matrix (Fin (2 * (n - r))) (Fin r) K) (a₂₀ : Matrix (Fin r) (Fin r) K)
    (a₂₁ : Matrix (Fin r) (Fin (2 * (n - r))) K) (a₂₂ : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
  (block3Raw a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂).submatrix
    (block3Equiv hr).symm (block3Equiv hr).symm

omit [CommRing K] in
@[simp] theorem block3Mat_apply_inl_inl {n r : ℕ} (hr : r ≤ n) (a0 a1 a2 a3 a4 a5 a6 a7 a8)
    (i j : Fin r) : block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8
      (block3Equiv hr (.inl i)) (block3Equiv hr (.inl j)) = a0 i j := by
  simp [block3Mat, block3Raw]

omit [CommRing K] in
@[simp] theorem block3Mat_apply_inl_mid {n r : ℕ} (hr : r ≤ n) (a0 a1 a2 a3 a4 a5 a6 a7 a8)
    (i : Fin r) (j : Fin (2 * (n - r))) : block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8
      (block3Equiv hr (.inl i)) (block3Equiv hr (.inr (.inl j))) = a1 i j := by
  simp [block3Mat, block3Raw]

omit [CommRing K] in
@[simp] theorem block3Mat_apply_inl_inr {n r : ℕ} (hr : r ≤ n) (a0 a1 a2 a3 a4 a5 a6 a7 a8)
    (i j : Fin r) : block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8
      (block3Equiv hr (.inl i)) (block3Equiv hr (.inr (.inr j))) = a2 i j := by
  simp [block3Mat, block3Raw]

omit [CommRing K] in
@[simp] theorem block3Mat_apply_mid_inl {n r : ℕ} (hr : r ≤ n) (a0 a1 a2 a3 a4 a5 a6 a7 a8)
    (i : Fin (2 * (n - r))) (j : Fin r) : block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8
      (block3Equiv hr (.inr (.inl i))) (block3Equiv hr (.inl j)) = a3 i j := by
  simp [block3Mat, block3Raw]

omit [CommRing K] in
@[simp] theorem block3Mat_apply_mid_mid {n r : ℕ} (hr : r ≤ n) (a0 a1 a2 a3 a4 a5 a6 a7 a8)
    (i j : Fin (2 * (n - r))) : block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8
      (block3Equiv hr (.inr (.inl i))) (block3Equiv hr (.inr (.inl j))) = a4 i j := by
  simp [block3Mat, block3Raw]

omit [CommRing K] in
@[simp] theorem block3Mat_apply_mid_inr {n r : ℕ} (hr : r ≤ n) (a0 a1 a2 a3 a4 a5 a6 a7 a8)
    (i : Fin (2 * (n - r))) (j : Fin r) : block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8
      (block3Equiv hr (.inr (.inl i))) (block3Equiv hr (.inr (.inr j))) = a5 i j := by
  simp [block3Mat, block3Raw]

omit [CommRing K] in
@[simp] theorem block3Mat_apply_inr_inl {n r : ℕ} (hr : r ≤ n) (a0 a1 a2 a3 a4 a5 a6 a7 a8)
    (i j : Fin r) : block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8
      (block3Equiv hr (.inr (.inr i))) (block3Equiv hr (.inl j)) = a6 i j := by
  simp [block3Mat, block3Raw]

omit [CommRing K] in
@[simp] theorem block3Mat_apply_inr_mid {n r : ℕ} (hr : r ≤ n) (a0 a1 a2 a3 a4 a5 a6 a7 a8)
    (i : Fin r) (j : Fin (2 * (n - r))) : block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8
      (block3Equiv hr (.inr (.inr i))) (block3Equiv hr (.inr (.inl j))) = a7 i j := by
  simp [block3Mat, block3Raw]

omit [CommRing K] in
@[simp] theorem block3Mat_apply_inr_inr {n r : ℕ} (hr : r ≤ n) (a0 a1 a2 a3 a4 a5 a6 a7 a8)
    (i j : Fin r) : block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8
      (block3Equiv hr (.inr (.inr i))) (block3Equiv hr (.inr (.inr j))) = a8 i j := by
  simp [block3Mat, block3Raw]

private abbrev blk {n r a b : ℕ} (hr : r ≤ n) (M : Mf K (2 * n) (2 * n))
    (f : Fin a → B3 n r) (g : Fin b → B3 n r) : Mf K a b :=
  Matrix.of fun i j ↦ M (block3Equiv hr (f i)) (block3Equiv hr (g j))

private abbrev blk01 {n r : ℕ} (hr : r ≤ n) (M : Mf K (2 * n) (2 * n)) :=
    blk hr M .inl (.inr ∘ .inl)

private abbrev blk02 {n r : ℕ} (hr : r ≤ n) (M : Mf K (2 * n) (2 * n)) :=
    blk hr M .inl (.inr ∘ .inr)

private abbrev blk10 {n r : ℕ} (hr : r ≤ n) (M : Mf K (2 * n) (2 * n)) :=
    blk hr M (.inr ∘ .inl) .inl

private abbrev blk20 {n r : ℕ} (hr : r ≤ n) (M : Mf K (2 * n) (2 * n)) :=
    blk hr M (.inr ∘ .inr) .inl

omit [CommRing K] in
private theorem eq_block3Mat {n r : ℕ} (hr : r ≤ n) (M : Mf K (2 * n) (2 * n)) :
    M = block3Mat hr (blk hr M .inl .inl) (blk01 hr M) (blk02 hr M) (blk10 hr M)
      (blk hr M (.inr ∘ .inl) (.inr ∘ .inl)) (blk hr M (.inr ∘ .inl) (.inr ∘ .inr)) (blk20 hr M)
      (blk hr M (.inr ∘ .inr) (.inr ∘ .inl)) (blk hr M (.inr ∘ .inr) (.inr ∘ .inr)) := by
  ext i j; rw [← (block3Equiv hr).apply_symm_apply i, ← (block3Equiv hr).apply_symm_apply j]
  change M _ _ = block3Raw _ _ _ _ _ _ _ _ _ ((block3Equiv hr).symm _) _
  simp only [Equiv.symm_apply_apply]
  rcases (block3Equiv hr).symm i with _ | (_ | _) <;>
    rcases (block3Equiv hr).symm j with _ | (_ | _) <;> rfl

omit [CommRing K] in
private theorem block3Mat_eq_iff {n r : ℕ} (hr : r ≤ n)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8) :
    block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8 = block3Mat hr b0 b1 b2 b3 b4 b5 b6 b7 b8 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ by subst_vars; rfl⟩
  have hs x y : block3Raw a0 a1 a2 a3 a4 a5 a6 a7 a8 x y =
    block3Raw b0 b1 b2 b3 b4 b5 b6 b7 b8 x y := by
    simpa [block3Mat] using congrFun (congrFun h (block3Equiv hr x)) (block3Equiv hr y)
  exact ⟨by ext i j; exact hs (.inl i) (.inl j), by ext i j; exact hs (.inl i) (.inr (.inl j)),
    by ext i j; exact hs (.inl i) (.inr (.inr j)), by ext i j; exact hs (.inr (.inl i)) (.inl j),
    by ext i j; exact hs (.inr (.inl i)) (.inr (.inl j)),
    by ext i j; exact hs (.inr (.inl i)) (.inr (.inr j)),
    by ext i j; exact hs (.inr (.inr i)) (.inl j),
    by ext i j; exact hs (.inr (.inr i)) (.inr (.inl j)),
    by ext i j; exact hs (.inr (.inr i)) (.inr (.inr j))⟩

theorem block3Mat_one {n r : ℕ} (hr : r ≤ n) : block3Mat (K := K) hr 1 0 0 0 1 0 0 0 1 = 1 := by
  ext i j; change block3Raw 1 0 0 0 1 0 0 0 1 ((block3Equiv hr).symm i) ((block3Equiv hr).symm j) =
    (1 : Matrix _ _ K) i j; simp only [Matrix.one_apply]; split_ifs with h1
  · subst h1; rcases (block3Equiv hr).symm i with _ | (_ | _) <;> simp [block3Raw]
  · have hne : (block3Equiv hr).symm i ≠ (block3Equiv hr).symm j :=
      fun h ↦ h1 ((block3Equiv hr).symm.injective h)
    rcases hi : (block3Equiv hr).symm i with _ | (_ | _) <;>
      rcases hj : (block3Equiv hr).symm j with _ | (_ | _) <;> simp_all [block3Raw]

theorem block3Mat_neg {n r : ℕ} (hr : r ≤ n) (a0 a1 a2 a3 a4 a5 a6 a7 a8) :
    -block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8 =
      block3Mat hr (-a0) (-a1) (-a2) (-a3) (-a4) (-a5) (-a6) (-a7) (-a8) := by
  ext i j; change -block3Raw _ _ _ _ _ _ _ _ _ _ _ = block3Raw _ _ _ _ _ _ _ _ _ _ _
  rcases (block3Equiv hr).symm i with _ | (_ | _) <;>
    rcases (block3Equiv hr).symm j with _ | (_ | _) <;> rfl

theorem starMat_block3Mat (σ : K →+* K) {n r : ℕ} (hr : r ≤ n) (a0 a1 a2 a3 a4 a5 a6 a7 a8) :
    starMat σ (block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8) =
      block3Mat hr (starMat σ a0) (starMat σ a3) (starMat σ a6) (starMat σ a1)
        (starMat σ a4) (starMat σ a7) (starMat σ a2) (starMat σ a5) (starMat σ a8) := by
  ext i j; change σ (block3Raw _ _ _ _ _ _ _ _ _ _ _) = block3Raw _ _ _ _ _ _ _ _ _ _ _
  rcases (block3Equiv hr).symm i with _ | (_ | _) <;>
    rcases (block3Equiv hr).symm j with _ | (_ | _) <;> rfl

theorem block3Mat_mul {n r : ℕ} (hr : r ≤ n)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8) :
    block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8 * block3Mat hr b0 b1 b2 b3 b4 b5 b6 b7 b8 =
      block3Mat hr (a0 * b0 + a1 * b3 + a2 * b6) (a0 * b1 + a1 * b4 + a2 * b7)
        (a0 * b2 + a1 * b5 + a2 * b8) (a3 * b0 + a4 * b3 + a5 * b6) (a3 * b1 + a4 * b4 + a5 * b7)
        (a3 * b2 + a4 * b5 + a5 * b8) (a6 * b0 + a7 * b3 + a8 * b6) (a6 * b1 + a7 * b4 + a8 * b7)
        (a6 * b2 + a7 * b5 + a8 * b8) := by
  ext i j; rw [← (block3Equiv hr).apply_symm_apply i, ← (block3Equiv hr).apply_symm_apply j]
  change submatrix (block3Mat (K := K) hr a0 a1 a2 a3 a4 a5 a6 a7 a8 *
      block3Mat hr b0 b1 b2 b3 b4 b5 b6 b7 b8) (block3Equiv hr) (block3Equiv hr) _ _ = _
  rw [← submatrix_mul_equiv _ _ _ (block3Equiv hr)]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, submatrix_apply, block3Mat,
    Equiv.symm_apply_apply]
  rcases (block3Equiv hr).symm i with _ | (_ | _) <;>
    rcases (block3Equiv hr).symm j with _ | (_ | _) <;> simp [block3Raw, Matrix.mul_apply,
      add_assoc]

private theorem block3Mat_upper_mul {n r : ℕ} (hr : r ≤ n) (a1 b1 c1 h1 d1 f1 a2 b2 c2 h2 d2 f2) :
    block3Mat (K := K) hr a1 b1 c1 0 h1 d1 0 0 f1 * block3Mat hr a2 b2 c2 0 h2 d2 0 0 f2 =
      block3Mat hr (a1 * a2) (a1 * b2 + b1 * h2) (a1 * c2 + b1 * d2 + c1 * f2) 0 (h1 * h2)
        (h1 * d2 + d1 * f2) 0 0 (f1 * f2) := by
  simp [block3Mat_mul]

/-- `splitSkewForm K n` in 3×3 block form: `[[0, 0, A_r], [0, J_{n-r}, 0], [-A_r, 0, 0]]`. -/
theorem splitSkewForm_eq_block3Mat {n r : ℕ} (hr : r ≤ n) :
    J_ n = block3Mat hr 0 0 (A_ r) 0 (J_ (n - r)) 0 (-A_ r) 0 0 := by
  ext i j; rw [← (block3Equiv hr).apply_symm_apply i, ← (block3Equiv hr).apply_symm_apply j]
  change J_ n _ _ = block3Raw _ _ _ _ _ _ _ _ _ ((block3Equiv hr).symm _) _
  simp only [Equiv.symm_apply_apply]
  rcases (block3Equiv hr).symm i with i0 | (i1 | i2) <;>
    rcases (block3Equiv hr).symm j with j0 | (j1 | j2) <;>
    simp only [block3Raw, block3Equiv, Equiv.coe_fn_mk, splitSkewForm_apply, antiDiagMat_apply,
      Matrix.zero_apply, Matrix.neg_apply] <;>
    first
    | (have := i0.2; have := j2.2; simp only [show (i0.rev = j2) ↔
         (i0.1 + (r + 2 * (n - r) + j2.1) = 2 * n - 1) by rw [Fin.ext_iff, Fin.val_rev]; omega]
       split_ifs <;> first | rfl | omega)
    | (have := i1.2; have := j1.2; simp only [show (r + i1.1 < n) ↔ (i1.1 < n - r) by omega,
         show (r + i1.1 + (r + j1.1) = 2 * n - 1) ↔ (i1.1 + j1.1 = 2 * (n - r) - 1) by omega])
    | (have := i2.2; have := j0.2; simp only [show (i2.rev = j0) ↔
         (r + 2 * (n - r) + i2.1 + j0.1 = 2 * n - 1) by rw [Fin.ext_iff, Fin.val_rev]; omega]
       split_ifs <;> first | rfl | simp | omega)
    | (split_ifs <;> first | rfl | omega)

/-- The anti-diagonal `σ`-conjugate inverse-transpose `A_r (a⁻¹)^* A_r`. -/
def antiDiagStarInv (σ : K →+* K) {r : ℕ} (a : GL (Fin r) K) : Matrix (Fin r) (Fin r) K :=
  A_ r * starMat σ a.inv * A_ r

theorem antiDiagStarInv_def (σ : K →+* K) {r : ℕ} (a : GL (Fin r) K) :
    antiDiagStarInv σ a = A_ r * starMat σ a.inv * A_ r := by rfl

@[simp] theorem antiDiagStarInv_one (σ : K →+* K) (r : ℕ) :
    antiDiagStarInv σ (1 : GL (Fin r) K) = 1 := by
  rw [antiDiagStarInv_def, Units.inv_eq_val_inv, inv_one, Units.val_one, starMat_one,
    Matrix.mul_one, antiDiagMat_mul_self]

theorem antiDiagStarInv_mul (σ : K →+* K) {r : ℕ} (a b : GL (Fin r) K) :
    antiDiagStarInv σ (a * b) = antiDiagStarInv σ a * antiDiagStarInv σ b := by
  have hinv : (a * b).inv = b.inv * a.inv := rfl
  simp only [antiDiagStarInv_def, hinv, starMat_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (A_ r) (A_ r), antiDiagMat_mul_self, Matrix.one_mul]

theorem antiDiagStarInv_mul_star (σ : K →+* K) {r : ℕ} (a : GL (Fin r) K) :
    antiDiagStarInv σ a * (A_ r * starMat σ a.val * A_ r) = 1 := by
  simp only [antiDiagStarInv_def, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (A_ r) (A_ r), antiDiagMat_mul_self, Matrix.one_mul,
    ← Matrix.mul_assoc (starMat σ a.inv), ← starMat_mul, a.val_inv, starMat_one, Matrix.one_mul,
    antiDiagMat_mul_self]

private theorem preserves_stdIsotropic_iff_blk {n r : ℕ} (hr : r ≤ n) (M : Mf K (2 * n) (2 * n)) :
    (∀ v ∈ stdIsotropicSubspace K n r hr, M *ᵥ v ∈ stdIsotropicSubspace K n r hr) ↔
      blk10 hr M = 0 ∧ blk20 hr M = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h10, h20⟩ v hv ↦ ?_⟩
  · have hc (i : Fin r) (j : Fin (2 * n)) (hj : r ≤ j.1) : M j ⟨i.1, by omega⟩ = 0 := by
      simpa [mulVec_single] using
        (mem_stdIsotropicSubspace_iff hr).mp (h _ (Submodule.subset_span ⟨i, rfl⟩)) j hj
    exact ⟨by ext i j; exact hc j ⟨r + i.1, by omega⟩ (by dsimp; omega),
      by ext i j; exact hc j ⟨r + 2 * (n - r) + i.1, by omega⟩ (by dsimp; omega)⟩
  · rw [mem_stdIsotropicSubspace_iff hr] at hv ⊢; intro j hj; rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_; by_cases hk : r ≤ k.1; · simp [hv k hk]
    · have hMjk : M j k = 0 := by
        by_cases hj1 : j.1 < r + 2 * (n - r)
        · simpa [blk10, blk, show block3Equiv hr (.inr (.inl ⟨j.1 - r, by omega⟩)) = j from
              Fin.ext (by dsimp [block3Equiv]; omega),
            show block3Equiv hr (.inl ⟨k.1, by omega⟩) = k from Fin.ext rfl]
            using congrFun (congrFun h10 ⟨j.1 - r, by omega⟩) ⟨k.1, by omega⟩
        · simpa [blk20, blk, show block3Equiv hr (.inr (.inr ⟨j.1 - (r + 2 * (n - r)),
              by omega⟩)) = j from Fin.ext (by dsimp [block3Equiv]; omega),
            show block3Equiv hr (.inl ⟨k.1, by omega⟩) = k from Fin.ext rfl]
            using congrFun (congrFun h20 ⟨j.1 - (r + 2 * (n - r)), by omega⟩) ⟨k.1, by omega⟩
      simp [hMjk]

private theorem block3_structure_of_lower_zero {σ : K →+* K} {n r : ℕ} (hr : r ≤ n)
    {g : GL (Fin (2 * n)) K} (hg : g ∈ splitUnitaryGroup σ n)
    (h10 : blk10 hr g.val = 0) (h20 : blk20 hr g.val = 0) :
    blk10 hr g.inv = 0 ∧ blk20 hr g.inv = 0 ∧
      ∃ (a : GL (Fin r) K) (h : splitUnitaryGroup σ (n - r)) (b : Mf K r (2 * (n - r)))
        (c : Mf K r r) (d : Mf K (2 * (n - r)) r),
        g.val = block3Mat hr a.val b c 0 h.1.val d 0 0 (antiDiagStarInv σ a) := by
  let a := blk hr g.val .inl .inl; let h := blk hr g.val (.inr ∘ .inl) (.inr ∘ .inl)
  let d := blk hr g.val (.inr ∘ .inl) (.inr ∘ .inr); let e :=
    blk hr g.val (.inr ∘ .inr) (.inr ∘ .inl)
  let f := blk hr g.val (.inr ∘ .inr) (.inr ∘ .inr); let b01 := blk01 hr g.val
  let b02 := blk02 hr g.val
  have hg_blk : g.val = block3Mat hr a b01 b02 0 h d 0 e f := by
    rw [← h10, ← h20]; exact eq_block3Mat hr g.val
  have hg_unit := mem_splitUnitaryGroup_iff.mp hg
  rw [hg_blk, starMat_block3Mat, splitSkewForm_eq_block3Mat hr, block3Mat_mul,
    block3Mat_mul] at hg_unit
  simp only [starMat_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    block3Mat_eq_iff hr] at hg_unit
  rcases hg_unit with ⟨_, h01, h02, _, h11, _, _, _, _⟩
  have hf_l : (A_ r * starMat σ a * A_ r) * f = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (starMat σ a), h02,
      antiDiagMat_mul_self]
  have he : e = 0 := calc
    e = 1 * e := (Matrix.one_mul e).symm
    _ = f * (A_ r * starMat σ a * A_ r) * e := by rw [← mul_eq_one_comm.mp hf_l]
    _ = f * A_ r * (starMat σ a * A_ r * e) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h01, Matrix.mul_zero]
  have hinv_blk : g.inv =
    block3Mat hr (A_ r * starMat σ f * A_ r) (-(A_ r * starMat σ d * J_ (n - r)))
      (-(A_ r * starMat σ b02 * A_ r)) 0 (-(J_ (n - r) * starMat σ h * J_ (n - r)))
      (-(J_ (n - r) * starMat σ b01 * A_ r)) 0 0 (A_ r * starMat σ a * A_ r) := by
    rw [inv_val_of_mem_splitUnitaryGroup hg, hg_blk, he, starMat_block3Mat,
      splitSkewForm_eq_block3Mat hr, block3Mat_neg, block3Mat_mul, block3Mat_mul]
    simp only [starMat_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, neg_zero,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hgg := g.val_inv
  rw [hg_blk, he, hinv_blk, block3Mat_upper_mul, ← block3Mat_one hr, block3Mat_eq_iff hr] at hgg
  rcases hgg with ⟨ha_r, _, _, _, hh_r, _, _, _, _⟩
  let aU : GL (Fin r) K := ⟨a, A_ r * starMat σ f * A_ r, ha_r, mul_eq_one_comm.mp ha_r⟩
  have hf_eq : f = antiDiagStarInv σ aU := by
    have h1 : starMat σ aU.inv * starMat σ aU.val = 1 := by
      rw [← starMat_mul, aU.val_inv, starMat_one]
    calc f = (A_ r * (starMat σ aU.inv * starMat σ aU.val) * A_ r) * f := by
          rw [h1, Matrix.mul_one, antiDiagMat_mul_self, Matrix.one_mul]
      _ = A_ r * starMat σ aU.inv * (starMat σ a * A_ r * f) := by simp only [aU, Matrix.mul_assoc]
      _ = antiDiagStarInv σ aU := by rw [h02, antiDiagStarInv_def]
  let hU : GL (Fin (2 * (n - r))) K :=
    ⟨h, -(J_ (n - r) * starMat σ h * J_ (n - r)), hh_r, mul_eq_one_comm.mp hh_r⟩
  exact ⟨by rw [hinv_blk]; ext i j; simp [blk10, blk, block3Mat, block3Raw],
    by rw [hinv_blk]; ext i j; simp [blk20, blk, block3Mat, block3Raw],
    aU, ⟨hU, by simpa [he, hU] using h11⟩, b01, b02, d,
      by rw [hg_blk, hf_eq]; exact congrArg (fun x ↦ block3Mat hr a b01 b02 0 h d 0 x _) he⟩

/-- The maximal parabolic subgroup `Q_r ≤ U(n, n)` stabilizing `X_r` (`0 ≤ r ≤ n`). -/
def klingenParabolic (σ : K →+* K) (n r : ℕ) (hr : r ≤ n) : Subgroup (splitUnitaryGroup σ n) where
  carrier := {g | ∀ v ∈ stdIsotropicSubspace K n r hr, g.1.val *ᵥ v ∈ stdIsotropicSubspace K n r hr}
  one_mem' v hv := by simpa using hv
  mul_mem' {_ _} hg hh v hv := by
    change (_ * _) *ᵥ v ∈ _; rw [← mulVec_mulVec]; exact hg _ (hh v hv)
  inv_mem' {g} hg := by
    change ∀ v ∈ stdIsotropicSubspace K n r hr, g.1.inv *ᵥ v ∈ stdIsotropicSubspace K n r hr
    rw [preserves_stdIsotropic_iff_blk hr]
    have h1020 := (preserves_stdIsotropic_iff_blk hr g.1.val).mp hg
    have hstr := block3_structure_of_lower_zero hr g.2 h1020.1 h1020.2; exact ⟨hstr.1, hstr.2.1⟩

theorem klingenParabolic_def (σ : K →+* K) (n r : ℕ) (hr : r ≤ n) :
    (klingenParabolic σ n r hr : Set (splitUnitaryGroup σ n)) =
      {g | ∀ v ∈ stdIsotropicSubspace K n r hr, g.1.val *ᵥ v ∈ stdIsotropicSubspace K n r hr} := by
  rfl

@[grind =] theorem mem_klingenParabolic_iff {σ : K →+* K} {n r : ℕ} (hr : r ≤ n)
    {g : splitUnitaryGroup σ n} : g ∈ klingenParabolic σ n r hr ↔
      ∀ v ∈ stdIsotropicSubspace K n r hr, g.1.val *ᵥ v ∈ stdIsotropicSubspace K n r hr := by rfl

/-- Over a field, `g ∈ Q_r` iff `g(X_r) = X_r`. -/
theorem mem_klingenParabolic_iff_map_eq {F : Type*} [Field F] {σ : F →+* F} {n r : ℕ}
    (hr : r ≤ n) {g : splitUnitaryGroup σ n} : g ∈ klingenParabolic σ n r hr ↔
      (stdIsotropicSubspace F n r hr).map (toLin' g.1.val) = stdIsotropicSubspace F n r hr :=
  ⟨fun hg ↦ le_antisymm (fun _ ⟨v, hv, heq⟩ ↦ heq ▸ hg v hv) fun v hv ↦
      ⟨g.1.inv *ᵥ v, (klingenParabolic σ n r hr).inv_mem hg v hv, by
        change g.1.val *ᵥ (g.1.inv *ᵥ v) = v; rw [mulVec_mulVec, g.1.val_inv, one_mulVec]⟩,
    fun hmap v hv ↦ by rw [← hmap]; exact ⟨v, hv, rfl⟩⟩

/-- 3×3 block-upper-triangular characterization of `g ∈ Q_r`. -/
theorem mem_klingenParabolic_iff_block3 {σ : K →+* K} {n r : ℕ} (hr : r ≤ n)
    {g : splitUnitaryGroup σ n} : g ∈ klingenParabolic σ n r hr ↔
      (∃ (a : GL (Fin r) K) (h : splitUnitaryGroup σ (n - r))
        (b : Matrix (Fin r) (Fin (2 * (n - r))) K) (c : Matrix (Fin r) (Fin r) K)
        (d : Matrix (Fin (2 * (n - r))) (Fin r) K),
        g.1.val = block3Mat hr a.val b c 0 h.1.val d 0 0 (antiDiagStarInv σ a)) :=
  ⟨fun hg ↦ (block3_structure_of_lower_zero hr g.2
      ((preserves_stdIsotropic_iff_blk hr g.1.val).mp hg).1
      ((preserves_stdIsotropic_iff_blk hr g.1.val).mp hg).2).2.2,
    fun ⟨_, _, _, _, _, hv⟩ ↦ by
      rw [mem_klingenParabolic_iff, preserves_stdIsotropic_iff_blk hr, hv]
      exact ⟨by ext i j; simp [blk10, blk, block3Mat, block3Raw],
        by ext i j; simp [blk20, blk, block3Mat, block3Raw]⟩⟩
end BlockParabolic

/-! ### 3. Levi Subgroup `M_r` and Isomorphism `M_r ≃* GL_r(K) × U(n - r, n - r)` -/
section LeviSubgroup
variable {K : Type*} [CommRing K]
private theorem klingenParabolic_ext {σ : K →+* K} {n r : ℕ} {hr : r ≤ n}
    {q₁ q₂ : klingenParabolic σ n r hr} (h : q₁.1.1.val = q₂.1.1.val) : q₁ = q₂ :=
  Subtype.ext (Subtype.ext (Units.ext h))

private theorem block3_fst_snd_eq {σ : K →+* K} {n r : ℕ} {hr : r ≤ n}
    {a₁ a₂ : GL (Fin r) K} {h₁ h₂ : splitUnitaryGroup σ (n - r)} {b₁ b₂ c₁ c₂ d₁ d₂}
    (heq : block3Mat hr a₁.val b₁ c₁ 0 h₁.1.val d₁ 0 0 (antiDiagStarInv σ a₁) =
      block3Mat hr a₂.val b₂ c₂ 0 h₂.1.val d₂ 0 0 (antiDiagStarInv σ a₂)) : (a₁, h₁) =
        (a₂, h₂) := by
  rw [block3Mat_eq_iff hr] at heq
  exact Prod.ext (Units.ext heq.1) (Subtype.ext (Units.ext heq.2.2.2.2.1))
section LeviAPI
variable (σ : K →+* K) (hσ : Function.Involutive σ) {n r : ℕ} (hr : r ≤ n)
local notation "Aᵣ" => antiDiagMat K r
local notation "Uₘ" => splitUnitaryGroup σ (n - r)
local notation "Qᵣ" => klingenParabolic σ n r hr
/-- The diagonal Levi embedding `GL_r(K) × U(n-r, n-r) →* Q_r`. -/
def leviEmbed : GL (Fin r) K × Uₘ →* Qᵣ where
  toFun p :=
    let a := p.1; let h := p.2
    let M := block3Mat hr a.val 0 0 0 h.1.val 0 0 0 (antiDiagStarInv σ a)
    let Minv := block3Mat hr a.inv 0 0 0 h.1.inv 0 0 0 (Aᵣ * starMat σ a.val * Aᵣ)
    let gGL : GL (Fin (2 * n)) K := ⟨M, Minv,
      by simp [M, Minv, block3Mat_upper_mul, antiDiagStarInv_mul_star, block3Mat_one],
      by simp [M, Minv, block3Mat_upper_mul,
        mul_eq_one_comm.mp (antiDiagStarInv_mul_star σ a), block3Mat_one]⟩
    have hgU : gGL ∈ splitUnitaryGroup σ n := by
      rw [mem_splitUnitaryGroup_iff]; change starMat σ M * splitSkewForm K n * M = splitSkewForm K n
      simp only [M, starMat_block3Mat, splitSkewForm_eq_block3Mat hr, block3Mat_mul, starMat_zero,
        Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
      rw [show starMat σ a.val * Aᵣ * antiDiagStarInv σ a = Aᵣ by
            simp only [antiDiagStarInv_def, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Aᵣ Aᵣ, antiDiagMat_mul_self, Matrix.one_mul,
              ← Matrix.mul_assoc (starMat σ a.val), ← starMat_mul, a.inv_val, starMat_one,
              Matrix.one_mul],
          show starMat σ (antiDiagStarInv σ a) * (-Aᵣ) * a.val = -Aᵣ by
            simp only [antiDiagStarInv_def, starMat_mul, starMat_antiDiagMat, starMat_starMat hσ,
              Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Aᵣ Aᵣ, antiDiagMat_mul_self, Matrix.one_mul, a.inv_val,
              Matrix.mul_one],
          mem_splitUnitaryGroup_iff.mp h.2]
    ⟨⟨gGL, hgU⟩, (mem_klingenParabolic_iff_block3 hr).mpr ⟨a, h, 0, 0, 0, rfl⟩⟩
  map_one' := klingenParabolic_ext (by
    change block3Mat hr 1 0 0 0 1 0 0 0 (antiDiagStarInv σ 1) = 1
    rw [antiDiagStarInv_one, block3Mat_one])
  map_mul' p₁ p₂ := klingenParabolic_ext (by
    change block3Mat hr (p₁.1.val * p₂.1.val) 0 0 0 (p₁.2.1.val * p₂.2.1.val) 0 0 0
      (antiDiagStarInv σ (p₁.1 * p₂.1)) = _ * _; simp [block3Mat_upper_mul, antiDiagStarInv_mul])

theorem leviEmbed_val (a : GL (Fin r) K) (h : Uₘ) :
    (leviEmbed σ hσ hr (a, h)).1.1.val =
      block3Mat hr a.val 0 0 0 h.1.val 0 0 0 (antiDiagStarInv σ a) := by rfl

/-- The Levi projection `Q_r →* GL_r(K) × U(n-r, n-r)`. -/
noncomputable def leviProj : Qᵣ →* GL (Fin r) K × Uₘ where
  toFun q := (Classical.choose ((mem_klingenParabolic_iff_block3 hr).mp q.2),
    Classical.choose (Classical.choose_spec ((mem_klingenParabolic_iff_block3 hr).mp q.2)))
  map_one' := by
    rcases Classical.choose_spec (Classical.choose_spec
      ((mem_klingenParabolic_iff_block3 hr).mp (1 : Qᵣ).2)) with ⟨_, _, _, h⟩
    change (1 : Matrix _ _ K) = _ at h; rw [← block3Mat_one hr, block3Mat_eq_iff hr] at h
    exact Prod.ext (Units.ext h.1.symm) (Subtype.ext (Units.ext h.2.2.2.2.1.symm))
  map_mul' q₁ q₂ := by
    have hs (q : Qᵣ) := Classical.choose_spec (Classical.choose_spec
      ((mem_klingenParabolic_iff_block3 hr).mp q.2))
    rcases hs q₁ with ⟨_, _, _, h₁⟩; rcases hs q₂ with ⟨_, _, _, h₂⟩
    rcases hs (q₁ * q₂) with ⟨_, _, _, h₁₂⟩
    change q₁.1.1.val * q₂.1.1.val = _ at h₁₂
    rw [h₁, h₂, block3Mat_upper_mul, ← antiDiagStarInv_mul] at h₁₂
    exact (block3_fst_snd_eq h₁₂).symm

private theorem leviProj_block3 (q : Qᵣ) :
    ∃ b c d, q.1.1.val = block3Mat hr (leviProj σ hr q).1.val b c 0
      (leviProj σ hr q).2.1.val d 0 0 (antiDiagStarInv σ (leviProj σ hr q).1) :=
  Classical.choose_spec (Classical.choose_spec ((mem_klingenParabolic_iff_block3 hr).mp q.2))

@[simp] theorem leviProj_comp_leviEmbed (p : GL (Fin r) K × Uₘ) :
    leviProj σ hr (leviEmbed σ hσ hr p) = p := by
  rcases leviProj_block3 σ hr (leviEmbed σ hσ hr p) with ⟨_, _, _, h⟩
  exact (block3_fst_snd_eq (by rwa [leviEmbed_val] at h)).symm

theorem leviEmbed_injective : Function.Injective (leviEmbed σ hσ hr) :=
  Function.LeftInverse.injective (leviProj_comp_leviEmbed σ hσ hr)

include hσ in
theorem leviProj_surjective : Function.Surjective (leviProj σ hr) :=
  Function.RightInverse.surjective (leviProj_comp_leviEmbed σ hσ hr)

/-- The Levi subgroup `M_r ≤ Q_r` as the image of `leviEmbed`. -/
def leviSubgroup : Subgroup Qᵣ := (leviEmbed σ hσ hr).range

/-- The canonical group isomorphism `GL_r(K) × U(n-r, n-r) ≃* M_r`. -/
noncomputable def leviEquiv : GL (Fin r) K × Uₘ ≃* leviSubgroup σ hσ hr :=
  MulEquiv.ofBijective (leviEmbed σ hσ hr).rangeRestrict
    ⟨fun _ _ h ↦ leviEmbed_injective σ hσ hr (congrArg Subtype.val h),
     (leviEmbed σ hσ hr).rangeRestrict_surjective⟩
end LeviAPI
end LeviSubgroup

/-! ### 4. Two-Step Heisenberg Unipotent Radical `U_r` -/
section HeisenbergRadical
variable {K : Type*} [CommRing K]
/-- Explicit 3×3 block matrix `u(b, z) = [[I, b, z A_r], [0, I, J_{n-r} b^* A_r], [0, 0, I]]`. -/
def heisenbergMat (σ : K →+* K) {n r : ℕ} (hr : r ≤ n)
    (b : Matrix (Fin r) (Fin (2 * (n - r))) K) (z : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
  block3Mat hr 1 b (z * antiDiagMat K r) 0 1
    (splitSkewForm K (n - r) * starMat σ b * antiDiagMat K r) 0 0 1

theorem heisenbergMat_def (σ : K →+* K) {n r : ℕ} (hr : r ≤ n)
    (b : Matrix (Fin r) (Fin (2 * (n - r))) K) (z : Matrix (Fin r) (Fin r) K) :
    heisenbergMat σ hr b z = block3Mat hr 1 b (z * antiDiagMat K r) 0 1
      (splitSkewForm K (n - r) * starMat σ b * antiDiagMat K r) 0 0 1 := by rfl

theorem heisenbergMat_mul (σ : K →+* K) {n r : ℕ} (hr : r ≤ n)
    (b₁ b₂ : Matrix (Fin r) (Fin (2 * (n - r))) K) (z₁ z₂ : Matrix (Fin r) (Fin r) K) :
    heisenbergMat σ hr b₁ z₁ * heisenbergMat σ hr b₂ z₂ =
      heisenbergMat σ hr (b₁ + b₂) (z₁ + z₂ + b₁ * splitSkewForm K (n - r) * starMat σ b₂) := by
  simp only [heisenbergMat, block3Mat_upper_mul, Matrix.mul_one, Matrix.one_mul, starMat_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; congr 1 <;> abel

theorem heisenbergMat_zero (σ : K →+* K) {n r : ℕ} (hr : r ≤ n) :
    heisenbergMat σ hr (0 : Matrix (Fin r) (Fin (2 * (n - r))) K) 0 = 1 := by
  simp [heisenbergMat, block3Mat_one]

/-- A parabolic element lies in `unipotentRadical σ hr` iff its 3×3 block form has identity
diagonal blocks. -/
theorem mem_unipotentRadical_iff_block3 (σ : K →+* K) {n r : ℕ} (hr : r ≤ n)
    {q : klingenParabolic σ n r hr} :
    q ∈ (leviProj σ hr).ker ↔
      ∃ b c d, q.1.1.val = block3Mat hr 1 b c 0 1 d 0 0 1 := by
  constructor
  · intro hq
    rcases leviProj_block3 σ hr q with ⟨b, c, d, hblk⟩
    rw [MonoidHom.mem_ker.mp hq] at hblk
    exact ⟨b, c, d, by simpa [antiDiagStarInv_one] using hblk⟩
  · rintro ⟨b, c, d, hblk⟩
    rcases leviProj_block3 σ hr q with ⟨b', c', d', hblk'⟩
    rw [hblk] at hblk'
    rcases (block3Mat_eq_iff hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hblk' with
      ⟨ha, _, _, _, hh, _, _, _, _⟩
    exact MonoidHom.mem_ker.mpr
      (Prod.ext (Units.ext ha.symm) (Subtype.ext (Units.ext hh.symm)))

/-- The additive subgroup of `σ`-Hermitian `r × r` matrices `{z | z^* = z}`. -/
def hermitianMatSubgroup (σ : K →+* K) (r : ℕ) : AddSubgroup (Matrix (Fin r) (Fin r) K) where
  carrier := {z | starMat σ z = z}; zero_mem' := starMat_zero σ
  add_mem' {_ _} hx hy := by change starMat σ (_ + _) = _; rw [starMat_add, hx, hy]
  neg_mem' {_} hx := by change starMat σ (-_) = _; rw [starMat_neg, hx]

/-- Type abbreviation for the additive group of `σ`-Hermitian `r × r` matrices. -/
abbrev HermitianMat (σ : K →+* K) (r : ℕ) := hermitianMatSubgroup σ r

private theorem blk01_heis (σ : K →+* K) {n r : ℕ} (hr : r ≤ n) (b z) :
    blk01 hr (heisenbergMat σ hr b z) = b := by
  ext i j; simp [blk01, blk, heisenbergMat, block3Mat, block3Raw]

private theorem blk02_heis (σ : K →+* K) {n r : ℕ} (hr : r ≤ n) (b z) :
    blk02 hr (heisenbergMat σ hr b z) = z * antiDiagMat K r := by
  ext i j; simp [blk02, blk, heisenbergMat, block3Mat, block3Raw]

private theorem starMat_b_J_b {σ : K →+* K} (hσ : Function.Involutive σ) {r m : ℕ}
    (b₁ b₂ : Mf K r (2 * m)) :
    starMat σ (b₁ * splitSkewForm K m * starMat σ b₂) =
      -(b₂ * splitSkewForm K m * starMat σ b₁) := by
  simp only [starMat_mul, starMat_starMat hσ, starMat_splitSkewForm, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]

private theorem unitary_val_mul_J {σ : K →+* K} {m : ℕ} (h : splitUnitaryGroup σ m) :
    h.1.val * splitSkewForm K m = splitSkewForm K m * starMat σ h.1.inv := by
  have h1 := inv_val_of_mem_splitUnitaryGroup ((splitUnitaryGroup σ m).inv_mem h.2)
  change h.1.val = -splitSkewForm K m * starMat σ h.1.inv * splitSkewForm K m at h1
  rw [h1]; simp only [Matrix.neg_mul, Matrix.mul_assoc, splitSkewForm_mul_self, Matrix.mul_neg,
    Matrix.mul_one, neg_neg]

private theorem unit_upper_one_iff {σ : K →+* K} (hσ : Function.Involutive σ) {n r : ℕ} (hr : r ≤ n)
    (b : Mf K r (2 * (n - r))) (d : Mf K (2 * (n - r)) r) (z : Mf K r r) :
    starMat σ (block3Mat hr 1 b (z * antiDiagMat K r) 0 1 d 0 0 1) * splitSkewForm K n *
      block3Mat hr 1 b (z * antiDiagMat K r) 0 1 d 0 0 1 = splitSkewForm K n ↔
      d = splitSkewForm K (n - r) * starMat σ b * antiDiagMat K r ∧
      z - starMat σ z = b * splitSkewForm K (n - r) * starMat σ b := by
  set A := antiDiagMat K r; set Jm := splitSkewForm K (n - r)
  have hsd : starMat σ (Jm * starMat σ b * A) = -A * b * Jm := by
    simp only [starMat_mul, starMat_antiDiagMat, starMat_starMat hσ, starMat_splitSkewForm,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, A, Jm]
  have hd_t : starMat σ (Jm * starMat σ b * A) * Jm * (Jm * starMat σ b * A) =
      A * (b * Jm * starMat σ b) * A := by
    rw [hsd, Matrix.mul_assoc (-A * b), splitSkewForm_mul_self]
    simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  rw [starMat_block3Mat, splitSkewForm_eq_block3Mat hr, block3Mat_mul, block3Mat_mul]
  simp only [starMat_zero, starMat_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
    Matrix.mul_one, zero_add, add_zero, block3Mat_eq_iff hr, true_and]
  constructor
  · rintro ⟨h12, _, h22⟩
    have hd : d = Jm * starMat σ b * A := by
      have hm := congrArg (Jm * ·) h12
      rw [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, splitSkewForm_mul_self,
        Matrix.neg_mul,
        Matrix.one_mul] at hm; exact neg_add_eq_zero.mp (by simpa [Matrix.mul_assoc] using hm)
    refine ⟨hd, neg_add_eq_zero.mp ?_⟩; rw [hd, hd_t, starMat_mul, starMat_antiDiagMat] at h22
    have hm := congrArg (fun X ↦ A * X * A) h22
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc] at hm
    dsimp only [A] at hm
    simp only [← Matrix.mul_assoc, antiDiagMat_mul_self, Matrix.one_mul] at hm
    simp only [Matrix.mul_one] at hm
    calc -(z - starMat σ z) + b * Jm * starMat σ b = -z + b * Jm * starMat σ b + starMat σ z := by
          abel
      _ = 0 := hm
  · rintro ⟨rfl, hz⟩; refine ⟨?_, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, splitSkewForm_mul_self, Matrix.neg_mul,
        Matrix.one_mul, Matrix.neg_mul, neg_add_cancel]
    · rw [hsd, Matrix.mul_assoc (-A * b), splitSkewForm_mul_self]; simp [A, Matrix.neg_mul]
    · rw [hd_t, ← hz, starMat_mul, starMat_antiDiagMat]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]; abel

section HeisenbergAPI
variable (σ : K →+* K) (hσ : Function.Involutive σ) {n r : ℕ} (hr : r ≤ n)
local notation "Aᵣ" => antiDiagMat K r
local notation "Jₘ" => splitSkewForm K (n - r)
local notation "Mᵣ" => Matrix (Fin r) (Fin r) K
local notation "Mᵣₘ" => Matrix (Fin r) (Fin (2 * (n - r))) K
local notation "Qᵣ" => klingenParabolic σ n r hr
local notation "Uₘ" => splitUnitaryGroup σ (n - r)
/-- The unipotent radical `U_r = ker(leviProj) ◁ Q_r`. -/
noncomputable def unipotentRadical : Subgroup Qᵣ := (leviProj σ hr).ker

theorem unipotentRadical_def : unipotentRadical σ hr = (leviProj σ hr).ker := by rfl
local notation "Ur" => unipotentRadical σ hr
private theorem unipotentRadical_ext {σ : K →+* K} {n r : ℕ} {hr : r ≤ n}
    {u₁ u₂ : unipotentRadical σ hr} (h : u₁.1.1.1.val = u₂.1.1.1.val) : u₁ = u₂ :=
  Subtype.ext (klingenParabolic_ext h)

/-- Unique Levi decomposition `q = leviEmbed (a, h) * u` with `u ∈ U_r`. -/
theorem klingenParabolic_levi_unipotent_factor (q : Qᵣ) :
    ∃! x : (GL (Fin r) K × Uₘ) × Ur, q = leviEmbed σ hσ hr x.1 * x.2.1 := by
  let p := leviProj σ hr q; let u : Qᵣ := (leviEmbed σ hσ hr p)⁻¹ * q
  have hu : u ∈ Ur := by
    rw [unipotentRadical_def, MonoidHom.mem_ker, map_mul, map_inv, leviProj_comp_leviEmbed,
      inv_mul_cancel]
  refine ⟨(p, ⟨u, hu⟩), by simp [u], fun ⟨p', ⟨u', hu'⟩⟩ hq ↦ ?_⟩
  have hp : p' = p := by
    have hq' := congrArg (leviProj σ hr) hq
    rw [map_mul, leviProj_comp_leviEmbed, MonoidHom.mem_ker.mp hu', mul_one] at hq'; exact hq'.symm
  subst hp; exact Prod.ext rfl (Subtype.ext (by simp only [u]; rw [hq, inv_mul_cancel_left]))

/-- Construct an element of `U_r` from `(b, z)` satisfying `z - z^* = b J_{n-r} b^*`. -/
def heisenbergElem (b : Mᵣₘ) (z : Mᵣ) (hz : z - starMat σ z = b * Jₘ * starMat σ b) : Ur := by
  let M := heisenbergMat σ hr b z; let Minv := heisenbergMat σ hr (-b) (-starMat σ z)
  have hMM : M * Minv = 1 := by
    simp only [M, Minv, heisenbergMat_mul, add_neg_cancel, starMat_neg, Matrix.mul_neg]
    rw [show z + -starMat σ z + -(b * Jₘ * starMat σ b) = (z - starMat σ z) - b * Jₘ * starMat σ b
      by abel, hz, sub_self, heisenbergMat_zero]
  let gGL : GL (Fin (2 * n)) K := ⟨M, Minv, hMM, mul_eq_one_comm.mp hMM⟩
  have hgU : gGL ∈ splitUnitaryGroup σ n := (unit_upper_one_iff hσ hr b _ z).mpr ⟨rfl, hz⟩
  have hgQ : (⟨gGL, hgU⟩ : splitUnitaryGroup σ n) ∈ Qᵣ :=
    (mem_klingenParabolic_iff_block3 hr).mpr ⟨1, 1, b, z * Aᵣ, Jₘ * starMat σ b * Aᵣ,
      by simp [gGL, M, heisenbergMat]⟩
  refine ⟨⟨⟨gGL, hgU⟩, hgQ⟩, ?_⟩; rw [unipotentRadical_def, MonoidHom.mem_ker]
  rcases leviProj_block3 σ hr ⟨⟨gGL, hgU⟩, hgQ⟩ with ⟨_, _, _, heq⟩
  change heisenbergMat σ hr b z = _ at heq; rw [heisenbergMat, block3Mat_eq_iff hr] at heq
  exact Prod.ext (Units.ext heq.1.symm) (Subtype.ext (Units.ext heq.2.2.2.2.1.symm))

@[simp] theorem heisenbergElem_val (b : Mᵣₘ) (z : Mᵣ)
    (hz : z - starMat σ z = b * Jₘ * starMat σ b) :
    (heisenbergElem σ hσ hr b z hz).1.1.1.val = heisenbergMat σ hr b z := by rfl

theorem heisenbergElem_mul (b₁ b₂ : Mᵣₘ) (z₁ z₂ : Mᵣ)
    (hz₁ : z₁ - starMat σ z₁ = b₁ * Jₘ * starMat σ b₁)
    (hz₂ : z₂ - starMat σ z₂ = b₂ * Jₘ * starMat σ b₂) :
    heisenbergElem σ hσ hr b₁ z₁ hz₁ * heisenbergElem σ hσ hr b₂ z₂ hz₂ =
      heisenbergElem σ hσ hr (b₁ + b₂) (z₁ + z₂ + b₁ * Jₘ * starMat σ b₂) (by
        rw [starMat_add, starMat_add, starMat_b_J_b hσ b₁ b₂,
          show (z₁ + z₂ + b₁ * Jₘ * starMat σ b₂) -
            (starMat σ z₁ + starMat σ z₂ + -(b₂ * Jₘ * starMat σ b₁)) = (z₁ - starMat σ z₁) +
            (z₂ - starMat σ z₂) + b₁ * Jₘ * starMat σ b₂ + b₂ * Jₘ * starMat σ b₁ by abel,
          hz₁, hz₂, starMat_add]; simp only [Matrix.add_mul, Matrix.mul_add]; abel) :=
  unipotentRadical_ext (heisenbergMat_mul σ hr b₁ b₂ z₁ z₂)

theorem heisenbergElem_inv (b : Mᵣₘ) (z : Mᵣ) (hz : z - starMat σ z = b * Jₘ * starMat σ b) :
    (heisenbergElem σ hσ hr b z hz)⁻¹ = heisenbergElem σ hσ hr (-b) (-starMat σ z) (by
      rw [starMat_neg, starMat_starMat hσ, sub_neg_eq_add, neg_add_eq_sub, hz]
      simp [Matrix.neg_mul, Matrix.mul_neg]) := by
  refine inv_eq_of_mul_eq_one_right (unipotentRadical_ext ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, heisenbergElem_val,
    heisenbergElem_val, heisenbergMat_mul, add_neg_cancel, starMat_neg, Matrix.mul_neg,
    show z + -starMat σ z + -(b * Jₘ * starMat σ b) = (z - starMat σ z) - b * Jₘ * starMat σ b
      by abel, hz, sub_self, heisenbergMat_zero]; rfl

theorem heisenbergElem_commutator (b₁ b₂ : Mᵣₘ) (z₁ z₂ : Mᵣ)
    (hz₁ : z₁ - starMat σ z₁ = b₁ * Jₘ * starMat σ b₁)
    (hz₂ : z₂ - starMat σ z₂ = b₂ * Jₘ * starMat σ b₂) :
    ⁅heisenbergElem σ hσ hr b₁ z₁ hz₁, heisenbergElem σ hσ hr b₂ z₂ hz₂⁆ =
      heisenbergElem σ hσ hr 0 (b₁ * Jₘ * starMat σ b₂ - b₂ * Jₘ * starMat σ b₁) (by
        rw [starMat_sub, starMat_b_J_b hσ b₁ b₂, starMat_b_J_b hσ b₂ b₁]
        simp only [Matrix.zero_mul]; abel) := by
  rw [commutatorElement_def, heisenbergElem_inv, heisenbergElem_inv, heisenbergElem_mul,
    heisenbergElem_mul, heisenbergElem_mul]; apply unipotentRadical_ext
  simp only [heisenbergElem_val]; congr 1; · abel
  · rw [show b₁ + b₂ + -b₁ = b₂ by abel, starMat_neg, starMat_neg, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_neg,
      show z₁ + z₂ + b₁ * Jₘ * starMat σ b₂ + -starMat σ z₁ +
        (-(b₁ * Jₘ * starMat σ b₁) + -(b₂ * Jₘ * starMat σ b₁)) + -starMat σ z₂ +
        -(b₂ * Jₘ * starMat σ b₂) = (z₁ - starMat σ z₁) + (z₂ - starMat σ z₂) +
        b₁ * Jₘ * starMat σ b₂ - b₁ * Jₘ * starMat σ b₁ - b₂ * Jₘ * starMat σ b₁ -
        b₂ * Jₘ * starMat σ b₂ by abel, hz₁, hz₂]; abel

/-- Every `u ∈ U_r` is uniquely of the form `heisenbergElem b z hz`. -/
theorem exists_unique_heisenbergElem (u : Ur) :
    ∃! p : Mᵣₘ × Mᵣ, ∃ hz : p.2 - starMat σ p.2 = p.1 * Jₘ * starMat σ p.1,
      u = heisenbergElem σ hσ hr p.1 p.2 hz := by
  rcases leviProj_block3 σ hr u.1 with ⟨b, c, d, hM⟩; rw [MonoidHom.mem_ker.mp u.2] at hM
  simp only [Prod.fst_one, Prod.snd_one, Units.val_one, Subgroup.coe_one, antiDiagStarInv_one] at hM
  set z := c * Aᵣ
  have hzA : z * Aᵣ = c := by rw [Matrix.mul_assoc, antiDiagMat_mul_self, Matrix.mul_one]
  have hU := mem_splitUnitaryGroup_iff.mp u.1.1.2; rw [hM, ← hzA] at hU
  rcases (unit_upper_one_iff hσ hr b d z).mp hU with ⟨hd, hz_rel⟩
  refine ⟨(b, z), ⟨hz_rel, unipotentRadical_ext (by
      rw [heisenbergElem_val, heisenbergMat, hM, ← hzA, hd])⟩, fun ⟨b', z'⟩ ⟨_, hu'⟩ ↦ ?_⟩
  have hval := congrArg (fun x : Ur ↦ x.1.1.1.val) hu'
  rw [heisenbergElem_val, hM, heisenbergMat, block3Mat_eq_iff hr] at hval
  exact Prod.ext hval.2.1.symm (by
    rw [← Matrix.mul_one z', ← antiDiagMat_mul_self K r, ← Matrix.mul_assoc, ← hval.2.2.1])

/-- The abelianization projection `U_r →* Multiplicative (Mat_{r × 2(n-r)}(K))`. -/
noncomputable def heisenbergAbProj : Ur →* Multiplicative Mᵣₘ where
  toFun u := Multiplicative.ofAdd (blk01 hr u.1.1.1.val)
  map_one' := Multiplicative.toAdd.injective (by
    change blk01 hr (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K) = 0
    rw [← block3Mat_one hr]; ext i j; simp [blk01, blk, block3Mat, block3Raw])
  map_mul' u₁ u₂ := by
    rcases (exists_unique_heisenbergElem σ hσ hr u₁).exists with ⟨⟨b₁, z₁⟩, hz₁, rfl⟩
    rcases (exists_unique_heisenbergElem σ hσ hr u₂).exists with ⟨⟨b₂, z₂⟩, hz₂, rfl⟩
    apply Multiplicative.toAdd.injective; rw [heisenbergElem_mul]; simp [blk01_heis]

/-- The central subgroup `Z_r = ker(heisenbergAbProj) ≤ U_r`. -/
noncomputable def heisenbergCenter : Subgroup Ur := (heisenbergAbProj σ hσ hr).ker

theorem ker_heisenbergAbProj_eq_heisenbergCenter :
    (heisenbergAbProj σ hσ hr).ker = heisenbergCenter σ hσ hr := by rfl

theorem mem_heisenbergCenter_iff {u : Ur} :
    u ∈ heisenbergCenter σ hσ hr ↔
      ∃ (z : Mᵣ) (hz : z - starMat σ z = (0 : Mᵣₘ) * Jₘ * starMat σ 0),
        u = heisenbergElem σ hσ hr 0 z hz := by
  change Multiplicative.ofAdd (blk01 hr u.1.1.1.val) = 1 ↔ _; constructor
  · intro hu; have h0 : blk01 hr u.1.1.1.val = 0 := Multiplicative.ofAdd.injective hu
    rcases (exists_unique_heisenbergElem σ hσ hr u).exists with ⟨⟨b, z⟩, hz, rfl⟩
    have hb : b = 0 := by simpa [blk01_heis] using h0
    subst hb; exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩; apply Multiplicative.toAdd.injective; simp [blk01_heis]

/-- Group isomorphism `Multiplicative (HermitianMat σ r) ≃* Z_r`. -/
noncomputable def heisenbergCenterEquivHermitian :
    Multiplicative (HermitianMat σ r) ≃* heisenbergCenter σ hσ hr where
  toFun z :=
    let zM : Mᵣ := (Multiplicative.toAdd z).1
    have hz : zM - starMat σ zM = (0 : Mᵣₘ) * Jₘ * starMat σ 0 := by
      rw [(Multiplicative.toAdd z).2, sub_self, Matrix.zero_mul, Matrix.zero_mul]
    ⟨heisenbergElem σ hσ hr 0 zM hz, (mem_heisenbergCenter_iff σ hσ hr).mpr ⟨zM, hz, rfl⟩⟩
  invFun u :=
    let zM := blk02 hr u.1.1.1.1.val * Aᵣ
    have hz_herm : starMat σ zM = zM := by
      rcases (mem_heisenbergCenter_iff σ hσ hr).mp u.2 with ⟨z, hz, hu⟩
      rw [show zM = z by simp [zM, hu, blk02_heis, Matrix.mul_assoc, antiDiagMat_mul_self]]
      simp only [Matrix.zero_mul, sub_eq_zero] at hz; exact hz.symm
    Multiplicative.ofAdd ⟨zM, hz_herm⟩
  left_inv z := Multiplicative.toAdd.injective (Subtype.ext (by
    simp [blk02_heis, Matrix.mul_assoc, antiDiagMat_mul_self]))
  right_inv u := by
    rcases (mem_heisenbergCenter_iff σ hσ hr).mp u.2 with ⟨z, hz, hu⟩
    exact Subtype.ext (unipotentRadical_ext (by
      simp [hu, blk02_heis, Matrix.mul_assoc, antiDiagMat_mul_self]))
  map_mul' _ _ := Subtype.ext (unipotentRadical_ext (by
    simp only [Subgroup.coe_mul, Units.val_mul, heisenbergElem_val, heisenbergMat_mul]; simp))

theorem heisenbergCenter_le_center : heisenbergCenter σ hσ hr ≤ Subgroup.center Ur := by
  intro u hu; rw [Subgroup.mem_center_iff]; intro v
  rcases (mem_heisenbergCenter_iff σ hσ hr).mp hu with ⟨z₁, hz₁, rfl⟩
  rcases (exists_unique_heisenbergElem σ hσ hr v).exists with ⟨⟨b₂, z₂⟩, hz₂, rfl⟩
  rw [heisenbergElem_mul, heisenbergElem_mul]
  exact unipotentRadical_ext (by simp [heisenbergElem_val, add_comm])

theorem commutator_unipotentRadical_le_heisenbergCenter :
    commutator Ur ≤ heisenbergCenter σ hσ hr := by
  rw [commutator_eq_closure]; refine (Subgroup.closure_le _).mpr ?_; rintro _ ⟨u₁, u₂, rfl⟩
  rcases (exists_unique_heisenbergElem σ hσ hr u₁).exists with ⟨⟨b₁, z₁⟩, hz₁, rfl⟩
  rcases (exists_unique_heisenbergElem σ hσ hr u₂).exists with ⟨⟨b₂, z₂⟩, hz₂, rfl⟩
  change _ ∈ heisenbergCenter σ hσ hr
  rw [heisenbergElem_commutator, mem_heisenbergCenter_iff]; exact ⟨_, _, rfl⟩

/-- When `2` is a unit in `K`, `heisenbergAbProj` is surjective. -/
theorem heisenbergAbProj_surjective (h2 : IsUnit (2 : K)) :
    Function.Surjective (heisenbergAbProj σ hσ hr) := by
  intro y; let b := Multiplicative.toAdd y; rcases h2 with ⟨u2, hu2⟩
  have hσ2 : σ (u2⁻¹ : Kˣ) = (u2⁻¹ : Kˣ) := sigma_unit_inv_eq (by rw [hu2]; exact map_ofNat σ 2)
  let z := ((u2⁻¹ : Kˣ) : K) • (b * Jₘ * starMat σ b)
  have hz : z - starMat σ z = b * Jₘ * starMat σ b := by
    simp only [z, starMat_smul, hσ2, starMat_b_J_b hσ b b, smul_neg, sub_neg_eq_add, ← add_smul]
    rw [show ((u2⁻¹ : Kˣ) : K) + ((u2⁻¹ : Kˣ) : K) = 1 by rw [← two_mul, ← hu2, Units.mul_inv],
      one_smul]
  exact ⟨heisenbergElem σ hσ hr b z hz, Multiplicative.toAdd.injective (by
    simp [heisenbergAbProj, blk01_heis, b])⟩

/-- Exact Levi conjugation action: `m(a, h) u(b, z) m(a, h)⁻¹ = u(a b h⁻¹, a z a^*)`. -/
theorem leviEmbed_conj_heisenbergElem (a : GL (Fin r) K) (h : Uₘ) (b : Mᵣₘ) (z : Mᵣ)
    (hz : z - starMat σ z = b * Jₘ * starMat σ b) :
    leviEmbed σ hσ hr (a, h) * (heisenbergElem σ hσ hr b z hz).1 * (leviEmbed σ hσ hr (a, h))⁻¹ =
      (heisenbergElem σ hσ hr (a.val * b * h.1.inv) (a.val * z * starMat σ a.val) (by
        have hJ : h.1.inv * Jₘ * starMat σ h.1.inv = Jₘ := by
          rw [Matrix.mul_assoc, ← unitary_val_mul_J h, ← Matrix.mul_assoc, h.1.inv_val,
            Matrix.one_mul]
        rw [starMat_mul, starMat_mul, starMat_starMat hσ, starMat_mul, starMat_mul]
        calc a.val * z * starMat σ a.val - a.val * (starMat σ z * starMat σ a.val)
            = a.val * (z - starMat σ z) * starMat σ a.val := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          _ = a.val * b * (h.1.inv * Jₘ * starMat σ h.1.inv) * starMat σ b * starMat σ a.val := by
              rw [hz, hJ]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc])).1 := by
  refine klingenParabolic_ext ?_
  have hinv_val : ((leviEmbed σ hσ hr (a, h))⁻¹).1.1.val =
      block3Mat hr a.inv 0 0 0 h.1.inv 0 0 0 (Aᵣ * starMat σ a.val * Aᵣ) := by rw [← map_inv]; rfl
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul,
    Units.val_mul, leviEmbed_val, heisenbergElem_val, heisenbergElem_val, hinv_val,
    heisenbergMat, heisenbergMat, block3Mat_upper_mul, block3Mat_upper_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one,
    a.val_inv, h.1.val_inv, antiDiagStarInv_mul_star, starMat_mul]
  rw [show a.val * (z * Aᵣ) * (Aᵣ * starMat σ a.val * Aᵣ) = a.val * z * starMat σ a.val * Aᵣ by
      rw [Matrix.mul_assoc a.val, Matrix.mul_assoc z, ← Matrix.mul_assoc Aᵣ, ← Matrix.mul_assoc Aᵣ,
        antiDiagMat_mul_self, Matrix.one_mul]; simp only [Matrix.mul_assoc],
    show h.1.val * (Jₘ * starMat σ b * Aᵣ) * (Aᵣ * starMat σ a.val * Aᵣ) =
      Jₘ * (starMat σ h.1.inv * (starMat σ b * starMat σ a.val)) * Aᵣ by
      calc _ = (h.1.val * Jₘ) * starMat σ b * (Aᵣ * Aᵣ) * starMat σ a.val * Aᵣ := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [unitary_val_mul_J h, antiDiagMat_mul_self, Matrix.mul_one]
                    simp only [Matrix.mul_assoc]]
end HeisenbergAPI
end HeisenbergRadical

/-! ### 5. Modular Character `δ_{Q_r}(a, h) = |N_{K/F}(det a)|_F^{2n - r}` -/
section ModularCharacter
variable {K : Type*} [CommRing K]
/-- Left multiplication by `a : Matrix (Fin r) (Fin r) K` on `Mat_{r × k}(K)`. -/
def leftMulMatrix {r k : ℕ} (a : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin r) (Fin k) K →ₗ[K] Matrix (Fin r) (Fin k) K where
  toFun M := a * M; map_add' := Matrix.mul_add a; map_smul' _ _ := by simp

/-- Right multiplication by `c : Matrix (Fin k) (Fin k) K` on `Mat_{r × k}(K)`. -/
def rightMulMatrix {r k : ℕ} (c : Matrix (Fin k) (Fin k) K) :
    Matrix (Fin r) (Fin k) K →ₗ[K] Matrix (Fin r) (Fin k) K where
  toFun M := M * c; map_add' _ _ := Matrix.add_mul _ _ c; map_smul' _ _ := by simp

/-- The Jacobian determinant of `M ↦ a * M` on `Mat_{r × k}(K)` equals `(det a)^k`. -/
theorem det_leftMulMatrix {r k : ℕ} (a : Matrix (Fin r) (Fin r) K) :
    LinearMap.det (leftMulMatrix (k := k) a) = a.det ^ k := by
  let b := Pi.basisFun K (Fin r × Fin k)
  let e : Matrix (Fin r) (Fin k) K ≃ₗ[K] (Fin r × Fin k → K) :=
    ⟨⟨⟨fun M p ↦ M p.1 p.2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun f i j ↦ f (i, j),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← LinearMap.det_conj (leftMulMatrix (k := k) a) e, ← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (e.toLinearMap ∘ₗ leftMulMatrix (k := k) a ∘ₗ
      e.symm.toLinearMap) = blockDiagonal (fun _ : Fin k ↦ a) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    change (a * Matrix.of (fun i j ↦ (Pi.single (i₂, j₂) (1 : K) : Fin r × Fin k → K) (i, j)))
      i₁ j₁ = blockDiagonal (fun _ : Fin k ↦ a) (i₁, j₁) (i₂, j₂)
    rw [Matrix.mul_apply, blockDiagonal_apply]; by_cases hj : j₁ = j₂
    · subst hj; simp only [↓reduceIte]
      rw [Finset.sum_eq_single i₂ (fun i _ hi ↦ by simp [hi]) (by simp)]; simp
    · simp only [hj, ↓reduceIte]; exact Finset.sum_eq_zero fun i _ ↦ by
        simp [show (i, j₁) ≠ (i₂, j₂) from fun h ↦ hj (congrArg Prod.snd h)]
  rw [hmat, det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The Jacobian determinant of `M ↦ M * c` on `Mat_{r × k}(K)` equals `(det c)^r`. -/
theorem det_rightMulMatrix {r k : ℕ} (c : Matrix (Fin k) (Fin k) K) :
    LinearMap.det (rightMulMatrix (r := r) c) = c.det ^ r := by
  let tE : Matrix (Fin r) (Fin k) K ≃ₗ[K] Matrix (Fin k) (Fin r) K :=
    ⟨⟨⟨Matrix.transpose, transpose_add⟩, transpose_smul⟩, Matrix.transpose,
      transpose_transpose, transpose_transpose⟩
  rw [← LinearMap.det_conj (rightMulMatrix (r := r) c) tE,
    show tE.toLinearMap ∘ₗ rightMulMatrix (r := r) c ∘ₗ tE.symm.toLinearMap =
      leftMulMatrix (k := r) cᵀ by
      ext M i j; change (Mᵀ * c)ᵀ i j = (cᵀ * M) i j; rw [transpose_mul, transpose_transpose],
    det_leftMulMatrix, det_transpose]

/-- The Jacobian determinant of `M ↦ a * M * c` on `Mat_{r × k}(K)` is `(det a)^k * (det c)^r`. -/
theorem det_mulLeftRightMatrix {r k : ℕ} (a : Matrix (Fin r) (Fin r) K)
    (c : Matrix (Fin k) (Fin k) K) :
    LinearMap.det ((leftMulMatrix (k := k) a).comp (rightMulMatrix (r := r) c)) =
      a.det ^ k * c.det ^ r := by rw [LinearMap.det_comp, det_leftMulMatrix, det_rightMulMatrix]

/-- On `Mat_{r × r}(K)`, `z ↦ a * z * a^*` has determinant `(det a * σ (det a))^r`. -/
theorem det_conjStarMatrix (σ : K →+* K) {r : ℕ} (a : Matrix (Fin r) (Fin r) K) :
    LinearMap.det ((leftMulMatrix (k := r) a).comp (rightMulMatrix (r := r) (starMat σ a))) =
      (a.det * σ a.det) ^ r := by
  have hmap : (a.map σ).det = σ a.det := (RingHom.map_det σ a).symm
  rw [det_mulLeftRightMatrix, starMat_def, det_transpose, hmap, mul_pow]
section ModCharAPI
variable {σ : K →+* K} {n r : ℕ} (hr : r ≤ n)
local notation "Qᵣ" => klingenParabolic σ n r hr
/-- The modular character `δ_{Q_r}(q) = |N_{K/F}(det a)|_F^{2n - r}`. -/
noncomputable def klingenModChar (absNorm : K → ℝ) (q : Qᵣ) : ℝ :=
  (absNorm ((leviProj σ hr q).1.det : K)) ^ (2 * n - r)

theorem klingenModChar_def (absNorm : K → ℝ) (q : Qᵣ) :
    klingenModChar hr absNorm q = (absNorm ((leviProj σ hr q).1.det : K)) ^ (2 * n - r) := by rfl

theorem klingenModChar_one {absNorm : K → ℝ} (h1 : absNorm 1 = 1) :
    klingenModChar (σ := σ) hr absNorm 1 = 1 := by rw [klingenModChar_def, map_one]; simp [h1]

theorem klingenModChar_mul {absNorm : K → ℝ}
    (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y) (q₁ q₂ : Qᵣ) :
    klingenModChar hr absNorm (q₁ * q₂) =
      klingenModChar hr absNorm q₁ * klingenModChar hr absNorm q₂ := by
  simp only [klingenModChar_def, map_mul, Prod.fst_mul, Units.val_mul, hmul, mul_pow]

theorem klingenModChar_leviEmbed (hσ : Function.Involutive σ) (absNorm : K → ℝ)
    (a : GL (Fin r) K) (h : splitUnitaryGroup σ (n - r)) :
    klingenModChar hr absNorm (leviEmbed σ hσ hr (a, h)) = (absNorm (a.det : K)) ^ (2 * n - r) := by
  rw [klingenModChar_def, leviProj_comp_leviEmbed]

theorem klingenModChar_unipotent_eq_one {absNorm : K → ℝ} (h1 : absNorm 1 = 1)
    (u : unipotentRadical σ hr) : klingenModChar hr absNorm u.1 = 1 := by
  rw [klingenModChar_def, MonoidHom.mem_ker.mp u.2]; simp [h1]

theorem klingenModChar_unitary_eq_one (hσ : Function.Involutive σ) {absNorm : K → ℝ}
    (h1 : absNorm 1 = 1) (h : splitUnitaryGroup σ (n - r)) :
    klingenModChar hr absNorm (leviEmbed σ hσ hr (1, h)) = 1 := by
  rw [klingenModChar_leviEmbed]; simp [h1]

theorem klingenModChar_eq_hom_mul_center (absNorm : K → ℝ) (q : Qᵣ) :
    klingenModChar hr absNorm q =
      (absNorm ((leviProj σ hr q).1.det : K)) ^ (2 * (n - r)) *
        (absNorm ((leviProj σ hr q).1.det : K)) ^ r := by
  rw [klingenModChar_def, ← pow_add]; congr 1; omega

theorem klingenModChar_nonneg {absNorm : K → ℝ} (hnonneg : ∀ x, 0 ≤ absNorm x) (q : Qᵣ) :
    0 ≤ klingenModChar hr absNorm q := pow_nonneg (hnonneg _) _

theorem klingenModChar_pos {absNorm : K → ℝ} (hpos : ∀ x : Kˣ, 0 < absNorm (x : K)) (q : Qᵣ) :
    0 < klingenModChar hr absNorm q := pow_pos (hpos (leviProj σ hr q).1.det) _
end ModCharAPI
end ModularCharacter


end PaperLib.NumberTheory.Automorphic.UnitaryKlingen
end
