module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Kudla's Unitary Metaplectic Splitting Sign and Vacuum K-Type Shifts

This module formalizes S. S. Kudla (1994), *Splitting metaplectic covers of dual reductive pairs*,
Israel Journal of Mathematics, vol. 87, pp. 361-406, Theorem 3.1 and Proposition 4.3.
For signature $(p, q)$ ($m = p + q \ge 2$) and split skew-Hermitian signature $(r, r)$ ($r \ge 2$),
$U(p, q) \times U(r, r)$ preserves the real trace-symplectic pairing on
$\mathbb{C}^m \otimes_{\mathbb{C}} \mathbb{C}^{2r}$. Every character
$\chi_\kappa(z) = (z / \lVert z \rVert)^\kappa$ with $\kappa \equiv p + q \pmod 2$ splits the
restricted Lion-Vergne-Rao $2$-cocycle via $(\det g)^r$, the unitary Landherr sign $(-1)^q$ to the
Bruhat rank $j(h)$, and the $\chi_\kappa$ determinant branch on $U(r, r)$, shifting the minimal
Fock $K$-type on $U(r) \times U(r)$ to $((p - q + \kappa)/2, (-(p - q) + \kappa)/2)$.

## Main declarations

- **Groups & Landherr sign**: `hermGram`, `IsIndefiniteUnitary`, `unitaryInv`, `unitarySplitRank`,
  `IsQuasiSplit`, `skewGram`, `IsSkewUnitary`, `landherrSign`, `det_hermGram_eq_landherrSign`.
- **Characters & parity**: `phaseChar`, `quadNormSign`, `conjSymplectic_parity_iff`.
- **Dual pair & Theorem 3.1**: `dualPairMat`, `traceSympForm_preserved`, `dualPairGL`,
  `bruhatRank`, `bruhatInv`, `raoCocycle`, `kudlaSplit`, `kudlaSplit_trivializes_cocycle`,
  `kudlaSplit_shift_char`, `kudlaSplit_orthogSum`.
- **Compact $K$-type shift (Proposition 4.3)**: `blockCompact`, `cayleyCompact`, `fockSplit`,
  `compactCharW`, `compactCharV`, `fockSplit_cayleyCompact`, `kType_center_compat_equal_rank`.
- **Ground configurations & sharpness**: `DualPair`, `IsAdmissiblePair`, `oddDualPair`,
  `evenDualPair`, `oddDualPair_admissible`, `evenDualPair_admissible`,
  `sharpness_cocycle_split_failure`.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.UnitarySplittingSign

open Matrix Complex
open scoped Kronecker

/-! ### Section 1: Indefinite Unitary Groups, Split Skew-Hermitian Groups, and Landherr Sign -/

private theorem norm_eq_one_of_conj_mul_eq_one {z : ℂ} (hz : star z * z = 1) : ‖z‖ = 1 := by
  have hnorm : ‖star z * z‖ = ‖(1 : ℂ)‖ := congrArg norm hz
  rw [norm_mul, norm_star, norm_one] at hnorm
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
private theorem ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.mp
    (hz.trans_ne one_ne_zero)
private theorem norm_det_of_unitary {n : ℕ} {u : Matrix (Fin n) (Fin n) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖u.det‖ = 1 := by
  have hm : uᴴ * u = 1 := by simpa [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] using hu
  have hd : star u.det * u.det = 1 := by
    simpa [det_mul, det_conjTranspose] using congrArg Matrix.det hm
  exact norm_eq_one_of_conj_mul_eq_one hd
/-- Signature $(p, q)$ Hermitian Gram matrix $\mathrm{diag}(I_p, -I_q)$ in canonical ordering. -/
def hermGram (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := fromBlocks 1 0 0 (-1)
/-- The signature $(p, q)$ Gram matrix is Hermitian. -/
@[scoped simp] theorem hermGram_conjTranspose (p q : ℕ) : (hermGram p q)ᴴ = hermGram p q := by
  simp [hermGram, fromBlocks_conjTranspose]
/-- The signature $(p, q)$ Gram matrix is an involution. -/
@[scoped simp] theorem hermGram_mul_self (p q : ℕ) : hermGram p q * hermGram p q = 1 := by
  simp [hermGram, fromBlocks_multiply, fromBlocks_one]
/-- The determinant of $I_{p, q}$ equals $(-1)^q$. -/
@[scoped simp] theorem det_hermGram (p q : ℕ) : (hermGram p q).det = (-1 : ℂ) ^ q := by
  unfold hermGram
  rw [det_fromBlocks_zero₂₁, det_one, one_mul, det_neg, Fintype.card_fin, det_one, mul_one]
/-- Predicate $g^{\mathrm{H}} I_{p, q} g = I_{p, q}$ defining $U(p, q)$ in $(p, q)$ ordering. -/
def IsIndefiniteUnitary (p q : ℕ) (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) : Prop := gᴴ *
    hermGram p q * g = hermGram p q
/-- Explicit algebraic inverse $I_{p, q} g^{\mathrm{H}} I_{p, q}$ of an element of $U(p, q)$. -/
def unitaryInv (p q : ℕ) (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) : Matrix (Fin p ⊕ Fin q)
    (Fin p ⊕ Fin q) ℂ := hermGram p q * gᴴ * hermGram p q
/-- The identity matrix belongs to $U(p, q)$. -/
@[scoped simp] theorem isIndefiniteUnitary_one (p q : ℕ) : IsIndefiniteUnitary p q 1 := by
  simp [IsIndefiniteUnitary]
/-- $U(p, q)$ is closed under matrix multiplication. -/
theorem IsIndefiniteUnitary.mul {p q : ℕ} {g₁ g₂ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hg₁ :
    IsIndefiniteUnitary p q g₁) (hg₂ : IsIndefiniteUnitary p q g₂) : IsIndefiniteUnitary p q (g₁ *
    g₂) := by
  unfold IsIndefiniteUnitary at hg₁ hg₂ ⊢
  calc (g₁ * g₂)ᴴ * hermGram p q * (g₁ * g₂)
      = g₂ᴴ * (g₁ᴴ * hermGram p q * g₁) * g₂ := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = hermGram p q := by rw [hg₁, hg₂]
/-- Left inverse identity $(I_{p, q} g^{\mathrm{H}} I_{p, q}) g = I$ for $g \in U(p, q)$. -/
theorem IsIndefiniteUnitary.unitaryInv_mul {p q : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hg : IsIndefiniteUnitary p q g) : unitaryInv p q g * g = 1 := by
  unfold unitaryInv
  calc hermGram p q * gᴴ * hermGram p q * g
      = hermGram p q * (gᴴ * hermGram p q * g) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hg, hermGram_mul_self]
/-- Right inverse identity $g (I_{p, q} g^{\mathrm{H}} I_{p, q}) = I$ for $g \in U(p, q)$. -/
theorem IsIndefiniteUnitary.mul_unitaryInv {p q : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hg : IsIndefiniteUnitary p q g) : g * unitaryInv p q g = 1 := mul_eq_one_comm.mpr
    hg.unitaryInv_mul
/-- Every matrix $g \in U(p, q)$ satisfies $\lVert \det g \rVert = 1$. -/
theorem IsIndefiniteUnitary.norm_det {p q : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hg :
    IsIndefiniteUnitary p q g) : ‖g.det‖ = 1 := by
  have hdet := congrArg Matrix.det hg
  rw [det_mul, det_mul, det_conjTranspose, det_hermGram] at hdet
  have hsign : ((-1 : ℂ) ^ q) ≠ 0 := pow_ne_zero q (by norm_num)
  have hmul : (-1 : ℂ) ^ q * (star g.det * g.det) = (-1 : ℂ) ^ q * 1 := by linear_combination hdet
  exact norm_eq_one_of_conj_mul_eq_one (mul_left_cancel₀ hsign hmul)
/-- Every matrix $g \in U(p, q)$ has nonzero determinant. -/
theorem IsIndefiniteUnitary.det_ne_zero {p q : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hg : IsIndefiniteUnitary p q g) : g.det ≠ 0 := ne_zero_of_norm_eq_one hg.norm_det
/-- Every matrix $g \in U(p, q)$ has a unit determinant. -/
theorem IsIndefiniteUnitary.isUnit_det {p q : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hg
    : IsIndefiniteUnitary p q g) : IsUnit g.det := hg.det_ne_zero.isUnit
/-- Nonsingular matrix inverse of $g \in U(p, q)$ equals $I_{p, q} g^{\mathrm{H}} I_{p, q}$. -/
theorem IsIndefiniteUnitary.inv_eq {p q : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hg :
    IsIndefiniteUnitary p q g) (hdet : IsUnit g.det) : g⁻¹ = unitaryInv p q g := by
  have hleft : g⁻¹ * g = 1 := nonsing_inv_mul g hdet
  calc g⁻¹ = g⁻¹ * (g * unitaryInv p q g) := by rw [hg.mul_unitaryInv, Matrix.mul_one]
    _ = unitaryInv p q g := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
/-- The algebraic inverse $I_{p, q} g^{\mathrm{H}} I_{p, q}$ belongs to $U(p, q)$. -/
theorem IsIndefiniteUnitary.unitaryInv_mem {p q : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hg : IsIndefiniteUnitary p q g) : IsIndefiniteUnitary p q (unitaryInv p q g) := by
  unfold IsIndefiniteUnitary unitaryInv
  have hmul : g * (hermGram p q * gᴴ * hermGram p q) = 1 := hg.mul_unitaryInv
  have hconj : (hermGram p q * gᴴ * hermGram p q)ᴴ = hermGram p q * g * hermGram p q := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hermGram_conjTranspose,
      Matrix.mul_assoc]
  rw [hconj]
  calc hermGram p q * g * hermGram p q * hermGram p q * (hermGram p q * gᴴ * hermGram p q)
      = hermGram p q * (g * (hermGram p q * gᴴ * hermGram p q)) := by
        simp only [Matrix.mul_assoc, hermGram_mul_self, Matrix.mul_one]
    _ = hermGram p q := by rw [hmul, Matrix.mul_one]
/-- Closure of $U(p, q)$ under nonsingular matrix inversion. -/
theorem IsIndefiniteUnitary.inv_mem {p q : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hg :
    IsIndefiniteUnitary p q g) (hdet : IsUnit g.det) : IsIndefiniteUnitary p q g⁻¹ := by
  rw [hg.inv_eq hdet]
  exact hg.unitaryInv_mem
/-- Absolute rank $m = p + q$ of the real reductive group $U(p, q)$. -/
def unitaryAbsRank (p q : ℕ) : ℕ := p + q
/-- Relative $\mathbb{R}$-split rank (Witt index) $\min(p, q)$ of $U(p, q)$. -/
def unitarySplitRank (p q : ℕ) : ℕ := min p q
/-- Quasi-split signature condition $\lvert p - q \rvert \le 1$ on $U(p, q)$. -/
def IsQuasiSplit (p q : ℕ) : Prop := p = q ∨ p = q + 1 ∨ q = p + 1
/-- Adjacent signatures `(n + 1, n)` satisfy `IsQuasiSplit`. -/
theorem isQuasiSplit_succ (n : ℕ) : IsQuasiSplit (n + 1) n := Or.inr (Or.inl rfl)
/-- Twice the $\mathbb{R}$-split rank of $U(p, q)$ never exceeds its absolute rank $p + q$. -/
theorem two_mul_splitRank_le_absRank (p q : ℕ) : 2 * unitarySplitRank p q ≤ unitaryAbsRank p q
    := by
  unfold unitarySplitRank unitaryAbsRank
  omega
/-- Strict rank gap $\min(p, q) < p + q$ between split rank and absolute rank for $p + q \ge 1$. -/
theorem splitRank_lt_absRank {p q : ℕ} (hm : 1 ≤ p + q) : unitarySplitRank p q < unitaryAbsRank p q
    := by
  unfold unitarySplitRank unitaryAbsRank
  omega
/-- Even-rank quasi-split characterization: $p = q$ and split rank equals $(p + q) / 2$. -/
theorem quasiSplit_even_splitRank {p q : ℕ} (heven : Even (p + q)) : IsQuasiSplit p q ↔ p = q ∧
    unitarySplitRank p q = (p + q) / 2 := by
  unfold IsQuasiSplit unitarySplitRank
  rcases heven with ⟨k, hk⟩
  omega
/-- Odd-rank quasi-split split-rank formula $(p + q - 1) / 2$ under $1 \le p + q$. -/
theorem quasiSplit_odd_splitRank {p q : ℕ} (hm : 1 ≤ p + q) (hodd : Even (p + q - 1)) (hqs :
    IsQuasiSplit p q) : unitarySplitRank p q = (p + q - 1) / 2 := by
  unfold IsQuasiSplit unitarySplitRank at *
  rcases hodd with ⟨k, hk⟩
  omega
/-- Standard split skew-Hermitian Gram matrix $J_r$ on $\mathbb{C}^r \oplus \mathbb{C}^r$. -/
def skewGram (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := fromBlocks 0 1 (-1) 0
/-- $J_r$ is skew-Hermitian: $J_r^{\mathrm{H}} = -J_r$. -/
@[scoped simp] theorem skewGram_conjTranspose (r : ℕ) : (skewGram r)ᴴ = -skewGram r := by
  simp [skewGram, fromBlocks_conjTranspose, fromBlocks_neg]
/-- $J_r^2 = -I_{2r}$. -/
@[scoped simp] theorem skewGram_mul_self (r : ℕ) : skewGram r * skewGram r = -1 := by
  simp [skewGram, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
/-- Associated Hermitian matrix $i J_r$ satisfies $(i J_r)^{\mathrm{H}} = i J_r$. -/
theorem hermitianSkewGram_conjTranspose (r : ℕ) : (Complex.I • skewGram r)ᴴ = Complex.I • skewGram
    r := by
  rw [conjTranspose_smul, RCLike.star_def, Complex.conj_I, skewGram_conjTranspose, smul_neg,
    neg_smul, neg_neg]
/-- Predicate $h^{\mathrm{H}} J_r h = J_r$ defining the split skew-Hermitian group $U(r, r)$. -/
def IsSkewUnitary (r : ℕ) (h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : Prop := hᴴ * skewGram r
    * h = skewGram r
/-- Explicit algebraic inverse $-J_r h^{\mathrm{H}} J_r$ of $h \in U(r, r)$. -/
def skewUnitaryInv (r : ℕ) (h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : Matrix (Fin r ⊕ Fin r)
    (Fin r ⊕ Fin r) ℂ := -skewGram r * hᴴ * skewGram r
/-- Preserving $J_r$ is equivalent to preserving the signature-$(r, r)$ Hermitian form $i J_r$. -/
theorem isSkewUnitary_iff_herm (r : ℕ) (h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) :
    IsSkewUnitary r h ↔ hᴴ * (Complex.I • skewGram r) * h = Complex.I • skewGram r := by
  unfold IsSkewUnitary
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨fun hh => congrArg (Complex.I • ·) hh,
    fun hh => smul_right_injective _ Complex.I_ne_zero hh⟩
/-- The identity matrix belongs to $U(r, r)$. -/
@[scoped simp] theorem isSkewUnitary_one (r : ℕ) : IsSkewUnitary r 1 := by
  simp [IsSkewUnitary]
/-- $U(r, r)$ is closed under matrix multiplication. -/
theorem IsSkewUnitary.mul {r : ℕ} {h₁ h₂ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh₁ :
    IsSkewUnitary r h₁) (hh₂ : IsSkewUnitary r h₂) : IsSkewUnitary r (h₁ * h₂) := by
  unfold IsSkewUnitary at hh₁ hh₂ ⊢
  calc (h₁ * h₂)ᴴ * skewGram r * (h₁ * h₂)
      = h₂ᴴ * (h₁ᴴ * skewGram r * h₁) * h₂ := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = skewGram r := by rw [hh₁, hh₂]
/-- Left inverse identity $(-J_r h^{\mathrm{H}} J_r) h = I_{2r}$ for $h \in U(r, r)$. -/
theorem IsSkewUnitary.skewInv_mul {r : ℕ} {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh :
    IsSkewUnitary r h) : skewUnitaryInv r h * h = 1 := by
  unfold skewUnitaryInv
  calc -skewGram r * hᴴ * skewGram r * h
      = -skewGram r * (hᴴ * skewGram r * h) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hh, Matrix.neg_mul, skewGram_mul_self, neg_neg]
/-- Right inverse identity $h (-J_r h^{\mathrm{H}} J_r) = I_{2r}$ for $h \in U(r, r)$. -/
theorem IsSkewUnitary.mul_skewInv {r : ℕ} {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh :
    IsSkewUnitary r h) : h * skewUnitaryInv r h = 1 := mul_eq_one_comm.mpr hh.skewInv_mul
/-- $J_r$ itself belongs to $U(r, r)$. -/
theorem isSkewUnitary_skewGram (r : ℕ) : IsSkewUnitary r (skewGram r) := by
  unfold IsSkewUnitary
  rw [skewGram_conjTranspose, Matrix.neg_mul, skewGram_mul_self, neg_neg, Matrix.one_mul]
/-- Split rank $r$ vs absolute rank $2r$ strict inequality on $U(r, r)$ for $r \ge 1$. -/
theorem splitSkew_rank_lt_absRank {r : ℕ} (hr : 1 ≤ r) : unitarySplitRank r r < unitaryAbsRank r r
    := splitRank_lt_absRank (by omega)
/-- Archimedean unitary Kottwitz/Landherr sign $(-1)^q$ of signature $(p, q)$. -/
def landherrSign (q : ℕ) : ℤ := (-1 : ℤ) ^ q
/-- Base value of the unitary Landherr sign at $q = 0$. -/
@[scoped simp] theorem landherrSign_zero : landherrSign 0 = 1 := rfl
/-- Multiplicativity of $(-1)^q$ under orthogonal direct sum $(p_1, q_1) \oplus (p_2, q_2)$. -/
theorem landherrSign_add (q₁ q₂ : ℕ) : landherrSign (q₁ + q₂) = landherrSign q₁ * landherrSign q₂
    := pow_add (-1 : ℤ) q₁ q₂
/-- Involution property $\mathrm{landherrSign}(q)^2 = 1$. -/
@[scoped simp] theorem landherrSign_sq (q : ℕ) : landherrSign q ^ 2 = 1 := by
  unfold landherrSign
  rw [← pow_mul, mul_comm]
  simp
/-- The Hermitian Gram determinant $\det I_{p, q}$ equals the unitary Landherr sign $(-1)^q$. -/
theorem det_hermGram_eq_landherrSign (p q : ℕ) : (hermGram p q).det = (landherrSign q : ℂ) := by
  rw [det_hermGram]
  unfold landherrSign
  push_cast
  rfl

/-! ### Section 2: Conjugate-Symplectic Unitary Characters and Parity Congruence -/

/-- Normalized unit-circle phase character $\chi_\kappa(z) = (z / \lVert z \rVert)^\kappa$. -/
noncomputable def phaseChar (κ : ℤ) (z : ℂ) : ℂ := (z / (‖z‖ : ℂ)) ^ κ
/-- Archimedean quadratic norm-residue sign $\omega_{\mathbb{C}/\mathbb{R}}(x) = x / |x|$. -/
noncomputable def quadNormSign (x : ℝ) : ℂ := (x : ℂ) / ((|x| : ℝ) : ℂ)
/-- Any phase character evaluates to $1$ at $z = 1$. -/
@[scoped simp] theorem phaseChar_apply_one (κ : ℤ) : phaseChar κ 1 = 1 := by
  simp [phaseChar]
/-- Unit modulus $\lVert \chi_\kappa(z) \rVert = 1$ under guard $0 < \lVert z \rVert$. -/
theorem norm_phaseChar_of_pos (κ : ℤ) {z : ℂ} (hpos : 0 < ‖z‖) : ‖phaseChar κ z‖ = 1 := by
  unfold phaseChar
  rw [norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne',
    one_zpow]
/-- Unit-circle modulus $\lVert \chi_\kappa(z) \rVert = 1$ for $z \ne 0$. -/
theorem norm_phaseChar (κ : ℤ) {z : ℂ} (hz : z ≠ 0) : ‖phaseChar κ z‖ = 1 := norm_phaseChar_of_pos
    κ (norm_pos_iff.mpr hz)
/-- Nonvanishing of $\chi_\kappa(z)$ for $z \ne 0$. -/
theorem phaseChar_ne_zero (κ : ℤ) {z : ℂ} (hz : z ≠ 0) : phaseChar κ z ≠ 0 :=
    ne_zero_of_norm_eq_one (norm_phaseChar κ hz)
/-- On the unit circle $\lVert z \rVert = 1$, $\chi_\kappa(z)$ coincides with $z^\kappa$. -/
theorem phaseChar_of_norm_one (κ : ℤ) {z : ℂ} (hu : ‖z‖ = 1) : phaseChar κ z = z ^ κ := by
  unfold phaseChar
  rw [hu, Complex.ofReal_one, div_one]
/-- Multiplicativity $\chi_\kappa(z_1 z_2) = \chi_\kappa(z_1) \chi_\kappa(z_2)$ for $z_i \ne 0$. -/
theorem phaseChar_mul (κ : ℤ) {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) : phaseChar κ (z₁ * z₂) =
    phaseChar κ z₁ * phaseChar κ z₂ := by
  have hn₁ : (‖z₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₁)
  have hn₂ : (‖z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₂)
  unfold phaseChar
  rw [norm_mul, Complex.ofReal_mul]
  have hdiv : z₁ * z₂ / ((‖z₁‖ : ℂ) * (‖z₂‖ : ℂ)) =
      (z₁ / (‖z₁‖ : ℂ)) * (z₂ / (‖z₂‖ : ℂ)) := by field_simp [hn₁, hn₂]
  rw [hdiv, mul_zpow]
/-- Character addition $\chi_{\kappa_1 + \kappa_2}(z) = \chi_{\kappa_1}(z) \chi_{\kappa_2}(z)$. -/
theorem phaseChar_add (κ₁ κ₂ : ℤ) {z : ℂ} (hz : z ≠ 0) : phaseChar (κ₁ + κ₂) z = phaseChar κ₁ z *
    phaseChar κ₂ z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hbase : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz (Complex.ofReal_ne_zero.mpr hpos.ne')
  unfold phaseChar
  exact zpow_add₀ hbase κ₁ κ₂
/-- Zero-exponent phase character evaluates to $1$ for $z \ne 0$. -/
theorem phaseChar_zero {z : ℂ} (hz : z ≠ 0) : phaseChar 0 z = 1 := by
  apply mul_left_cancel₀ (phaseChar_ne_zero 0 hz)
  rw [mul_one, ← phaseChar_add 0 0 hz, add_zero]
/-- Inverse exponent law $\chi_{-\kappa}(z) = \chi_\kappa(z)^{-1}$ for $z \ne 0$. -/
theorem phaseChar_neg_eq_inv (κ : ℤ) {z : ℂ} (hz : z ≠ 0) : phaseChar (-κ) z = (phaseChar κ z)⁻¹
    := by
  apply eq_inv_of_mul_eq_one_left
  rw [← phaseChar_add (-κ) κ hz, neg_add_cancel, phaseChar_zero hz]
/-- Complex conjugation $\overline{\chi_\kappa(z)} = \chi_{-\kappa}(z)$ for $z \ne 0$. -/
theorem star_phaseChar (κ : ℤ) {z : ℂ} (hz : z ≠ 0) : star (phaseChar κ z) = phaseChar (-κ) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hunit : star (z / (‖z‖ : ℂ)) = (z / (‖z‖ : ℂ))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have hmul : star z * z = (‖z‖ : ℂ) ^ 2 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    calc star (z / (‖z‖ : ℂ)) * (z / (‖z‖ : ℂ))
        = (star z * z) / ((‖z‖ : ℂ) * (‖z‖ : ℂ)) := by
          rw [star_div₀, RCLike.star_def, Complex.conj_ofReal, div_mul_div_comm]
      _ = 1 := by rw [hmul, ← sq, div_self (pow_ne_zero 2 hn)]
  unfold phaseChar
  rw [star_zpow₀, hunit, inv_zpow, ← zpow_neg]
/-- Unitarity $\overline{\chi_\kappa(z)} = \chi_\kappa(z)^{-1}$ for $z \ne 0$. -/
theorem star_phaseChar_eq_inv (κ : ℤ) {z : ℂ} (hz : z ≠ 0) : star (phaseChar κ z) = (phaseChar κ
    z)⁻¹ := by
  rw [star_phaseChar κ hz, phaseChar_neg_eq_inv κ hz]
/-- On positive reals $0 < x$, the quadratic norm-residue sign equals $1$. -/
theorem quadNormSign_of_pos {x : ℝ} (hx : 0 < x) : quadNormSign x = 1 := by
  unfold quadNormSign
  rw [abs_of_pos hx, div_self (Complex.ofReal_ne_zero.mpr hx.ne')]
/-- On negative reals $x < 0$, the quadratic norm-residue sign equals $-1$. -/
theorem quadNormSign_of_neg {x : ℝ} (hx : x < 0) : quadNormSign x = -1 := by
  unfold quadNormSign
  rw [abs_of_neg hx, Complex.ofReal_neg, div_neg, div_self (Complex.ofReal_ne_zero.mpr hx.ne)]
/-- Quadratic involution $\omega_{\mathbb{C}/\mathbb{R}}(x)^2 = 1$ for $x \ne 0$. -/
theorem quadNormSign_sq {x : ℝ} (hx : x ≠ 0) : quadNormSign x ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [quadNormSign_of_neg hneg]
    norm_num
  · rw [quadNormSign_of_pos hpos]
    norm_num
/-- Triviality of $\omega_{\mathbb{C}/\mathbb{R}}$ on nonzero complex norms $\mathrm{normSq}(z)$. -/
theorem quadNormSign_normSq {z : ℂ} (hz : z ≠ 0) : quadNormSign (Complex.normSq z) = 1 :=
    quadNormSign_of_pos (Complex.normSq_pos.mpr hz)
/-- For $0 < x$, $\chi_\kappa(x) = 1$. -/
theorem phaseChar_real_of_pos (κ : ℤ) {x : ℝ} (hx : 0 < x) : phaseChar κ (x : ℂ) = 1 := by
  unfold phaseChar
  rw [Complex.norm_real, Real.norm_of_nonneg hx.le, div_self (Complex.ofReal_ne_zero.mpr hx.ne'),
    one_zpow]
/-- For $x < 0$, $\chi_\kappa(x) = (-1)^\kappa$. -/
theorem phaseChar_real_of_neg (κ : ℤ) {x : ℝ} (hx : x < 0) : phaseChar κ (x : ℂ) = (-1 : ℂ) ^ κ
    := by
  unfold phaseChar
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx, Complex.ofReal_neg, div_neg, div_self
    (Complex.ofReal_ne_zero.mpr hx.ne)]
/-- Restriction of $\chi_\kappa$ to $\mathbb{R}^\times$: $\chi_\kappa(x) = \omega(x)^\kappa$. -/
theorem phaseChar_real (κ : ℤ) {x : ℝ} (hx : x ≠ 0) : phaseChar κ (x : ℂ) = quadNormSign x ^ κ
    := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [phaseChar_real_of_neg κ hneg, quadNormSign_of_neg hneg]
  · rw [phaseChar_real_of_pos κ hpos, quadNormSign_of_pos hpos, one_zpow]
/-- **Kudla's conjugate-symplectic parity theorem**: $\chi_\kappa|_{\mathbb{R}^\times}$ equals
$\omega_{\mathbb{C}/\mathbb{R}}^m$ on $\mathbb{R}^\times$ iff $\kappa \equiv m \pmod 2$. -/
theorem conjSymplectic_parity_iff (κ : ℤ) (m : ℕ) : (∀ x : ℝ, x ≠ 0 → phaseChar κ (x : ℂ) =
    quadNormSign x ^ m) ↔ Even (κ - (m : ℤ)) := by
  constructor
  · intro hall
    have hneg_lt : (-1 : ℝ) < 0 := by norm_num
    have heval := hall (-1) (by norm_num)
    have hlhs : phaseChar κ ((-1 : ℝ) : ℂ) = (-1 : ℂ) ^ κ := phaseChar_real_of_neg κ hneg_lt
    rw [hlhs, quadNormSign_of_neg hneg_lt] at heval
    by_contra hnot
    rcases Int.not_even_iff_odd.mp hnot with ⟨ℓ, hℓ⟩
    have hexp : κ = (m : ℤ) + 2 * ℓ + 1 := by omega
    rw [hexp, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one] at heval
    have h1 : (-1 : ℂ) = 1 :=
      mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : ℂ) ≠ 0)) (by linear_combination heval)
    norm_num at h1
  · rintro ⟨ℓ, hℓ⟩ x hx
    rw [phaseChar_real κ hx]
    have hexp : κ = (m : ℤ) + (ℓ + ℓ) := by omega
    have hnz : quadNormSign x ≠ 0 := by
      rcases lt_or_gt_of_ne hx with hn | hp
      · rw [quadNormSign_of_neg hn]
        norm_num
      · rw [quadNormSign_of_pos hp]
        norm_num
    rw [hexp, zpow_add₀ hnz, zpow_natCast, ← two_mul, zpow_mul, zpow_two, ← sq, quadNormSign_sq hx,
      one_zpow, mul_one]

/-! ### Section 3: Maximal Compact Embeddings, Dual-Pair Symplectic Form, and Theorem 3.1 -/

/-- Block-diagonal maximal compact embedding $U(p) \times U(q) \hookrightarrow U(p, q)$. -/
def blockCompact (p q : ℕ) (kPos : Matrix (Fin p) (Fin p) ℂ) (kNeg : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := fromBlocks kPos 0 0 kNeg
/-- Identity preservation of the $U(p) \times U(q)$ compact embedding. -/
@[scoped simp] theorem blockCompact_one (p q : ℕ) : blockCompact p q 1 1 = 1 := fromBlocks_one
/-- Multiplicativity of the $U(p) \times U(q)$ compact embedding. -/
theorem blockCompact_mul (p q : ℕ) (kPos₁ kPos₂ : Matrix (Fin p) (Fin p) ℂ) (kNeg₁ kNeg₂ : Matrix
    (Fin q) (Fin q) ℂ) : blockCompact p q (kPos₁ * kPos₂) (kNeg₁ * kNeg₂) = blockCompact p q kPos₁
    kNeg₁ * blockCompact p q kPos₂ kNeg₂ := by simp [blockCompact, fromBlocks_multiply]
/-- Determinant of the block-diagonal compact embedding. -/
@[scoped simp] theorem det_blockCompact (p q : ℕ) (kPos : Matrix (Fin p) (Fin p) ℂ) (kNeg : Matrix
    (Fin q) (Fin q) ℂ) : (blockCompact p q kPos kNeg).det = kPos.det * kNeg.det :=
    det_fromBlocks_zero₂₁ kPos 0 kNeg
/-- Scalar center compatibility $\mathrm{blockCompact}(z I_p, z I_q) = z I_{p \oplus q}$. -/
theorem blockCompact_scalar (p q : ℕ) (z : ℂ) : blockCompact p q (z • 1) (z • 1) = z • 1 := by
  simp [blockCompact, ← fromBlocks_one, fromBlocks_smul]
/-- Unitary matrices $(k_+, k_-) \in U(p) \times U(q)$ map into $U(p, q)$. -/
theorem isIndefiniteUnitary_blockCompact {p q : ℕ} {kPos : Matrix (Fin p) (Fin p) ℂ} {kNeg : Matrix
    (Fin q) (Fin q) ℂ} (hPos : kPos ∈ Matrix.unitaryGroup (Fin p) ℂ) (hNeg : kNeg ∈
    Matrix.unitaryGroup (Fin q) ℂ) : IsIndefiniteUnitary p q (blockCompact p q kPos kNeg) := by
  have h1 : kPosᴴ * kPos = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] using hPos
  have h2 : kNegᴴ * kNeg = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] using hNeg
  unfold IsIndefiniteUnitary blockCompact hermGram
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp [h1, h2]
/-- Algebraic Cayley embedding $U(r) \times U(r) \hookrightarrow U(r, r)$ with eigenblocks
$(u_+, u_-)$. -/
noncomputable def cayleyCompact (r : ℕ) (uPos uNeg : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r ⊕
    Fin r) (Fin r ⊕ Fin r) ℂ := (2⁻¹ : ℂ) • fromBlocks (uPos + uNeg) (Complex.I • (uPos - uNeg))
    (-(Complex.I • (uPos - uNeg))) (uPos + uNeg)
/-- Identity preservation of the Cayley compact embedding. -/
@[scoped simp] theorem cayleyCompact_one (r : ℕ) : cayleyCompact r 1 1 = 1 := by
  unfold cayleyCompact
  rw [sub_self, smul_zero, neg_zero, ← fromBlocks_one, fromBlocks_smul, smul_zero]
  have htwo : (2⁻¹ : ℂ) • ((1 : Matrix (Fin r) (Fin r) ℂ) + 1) = 1 := by
    ext i j
    simp [Matrix.one_apply]
    split_ifs
    · norm_num
    · norm_num
  rw [htwo]
/-- Scalar center compatibility $k_r(z I_r, z I_r) = z I_{2r}$. -/
theorem cayleyCompact_scalar (r : ℕ) (z : ℂ) : cayleyCompact r (z • 1) (z • 1) = z • 1 := by
  have hmul : z • cayleyCompact r 1 1 = cayleyCompact r (z • 1) (z • 1) := by
    unfold cayleyCompact
    rw [smul_comm, fromBlocks_smul]
    simp [smul_add]
  rw [cayleyCompact_one] at hmul
  exact hmul.symm
/-- The split skew-Hermitian Gram matrix $J_r$ equals $k_r(-i I_r, i I_r)$. -/
theorem cayleyCompact_skewGram (r : ℕ) : cayleyCompact r ((-Complex.I) • 1) (Complex.I • 1) =
    skewGram r := by
  unfold cayleyCompact skewGram
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · simp
    · simp [Matrix.one_apply]
      split_ifs
      · ring_nf
        simp [Complex.I_sq]
      · simp
  · rcases j with j | j
    · simp [Matrix.one_apply]
      split_ifs
      · ring_nf
        simp [Complex.I_sq]
      · simp
    · simp
/-- Conjugate-transpose equivariance of `cayleyCompact`. -/
theorem cayleyCompact_conjTranspose (r : ℕ) (uPos uNeg : Matrix (Fin r) (Fin r) ℂ) : (cayleyCompact
    r uPos uNeg)ᴴ = cayleyCompact r uPosᴴ uNegᴴ := by
  unfold cayleyCompact
  rw [conjTranspose_smul, fromBlocks_conjTranspose]
  simp [RCLike.star_def, Complex.conj_I]
/-- Exact multiplicativity $k_r(u_1, v_1) k_r(u_2, v_2) = k_r(u_1 u_2, v_1 v_2)$. -/
theorem cayleyCompact_mul (r : ℕ) (u₁ v₁ u₂ v₂ : Matrix (Fin r) (Fin r) ℂ) : cayleyCompact r u₁ v₁
    * cayleyCompact r u₂ v₂ = cayleyCompact r (u₁ * u₂) (v₁ * v₂) := by
  unfold cayleyCompact
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, fromBlocks_multiply]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · simp only [fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.sub_apply, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq]
      ring
    · simp only [fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, smul_eq_mul]
      ring
  · rcases j with j | j
    · simp only [fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.sub_apply, smul_eq_mul]
      ring
    · simp only [fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.sub_apply, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq]
      ring
/-- Determinant formula $\det k_r(u_+, u_-) = \det u_+ \cdot \det u_-$. -/
@[scoped simp] theorem det_cayleyCompact (r : ℕ) (uPos uNeg : Matrix (Fin r) (Fin r) ℂ) :
    (cayleyCompact r uPos uNeg).det = uPos.det * uNeg.det := by
  let L : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := fromBlocks 1 (Complex.I • 1) 0 1
  let R : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := fromBlocks 1 (-(Complex.I • 1)) 0 1
  have hL : L.det = 1 := by simp [L, det_fromBlocks_zero₂₁]
  have hR : R.det = 1 := by simp [R, det_fromBlocks_zero₂₁]
  have hprod : L * cayleyCompact r uPos uNeg * R = fromBlocks uPos 0 (-(2⁻¹ : ℂ) • (Complex.I •
      (uPos - uNeg))) uNeg := by
    dsimp [L, R, cayleyCompact]
    rw [Matrix.mul_smul, Matrix.smul_mul, fromBlocks_multiply, fromBlocks_multiply]
    ext i j
    rcases i with i | i
    · rcases j with j | j
      · simp
        ring_nf
        simp [Complex.I_sq]
        ring
      · simp
        ring_nf
        have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
        rw [hI3]
        ring
    · rcases j with j | j
      · simp
      · simp
        ring_nf
        simp [Complex.I_sq]
        ring
  have hdet := congrArg Matrix.det hprod
  rw [det_mul, det_mul, hL, hR, one_mul, mul_one, det_fromBlocks_zero₁₂] at hdet
  exact hdet
/-- The split skew-Hermitian Gram matrix $J_r$ has determinant $1$. -/
@[scoped simp] theorem det_skewGram (r : ℕ) : (skewGram r).det = 1 := by
  rw [← cayleyCompact_skewGram, det_cayleyCompact, det_smul, det_smul, det_one, mul_one, mul_one, ←
    mul_pow]
  have hIi : (-Complex.I) * Complex.I = 1 := by simp
  rw [hIi, one_pow]
/-- Every matrix $h \in U(r, r)$ satisfies $\lVert \det h \rVert = 1$. -/
theorem IsSkewUnitary.norm_det {r : ℕ} {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh :
    IsSkewUnitary r h) : ‖h.det‖ = 1 := by
  have hdet := congrArg Matrix.det hh
  rw [det_mul, det_mul, det_conjTranspose, det_skewGram, mul_one] at hdet
  exact norm_eq_one_of_conj_mul_eq_one hdet
/-- Every matrix $h \in U(r, r)$ has nonzero determinant. -/
theorem IsSkewUnitary.det_ne_zero {r : ℕ} {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh :
    IsSkewUnitary r h) : h.det ≠ 0 := ne_zero_of_norm_eq_one hh.norm_det
/-- Every matrix $h \in U(r, r)$ has a unit determinant. -/
theorem IsSkewUnitary.isUnit_det {r : ℕ} {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh :
    IsSkewUnitary r h) : IsUnit h.det := hh.det_ne_zero.isUnit
/-- Closure of $U(r, r)$ under nonsingular matrix inversion. -/
theorem IsSkewUnitary.inv_mem {r : ℕ} {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh :
    IsSkewUnitary r h) (hdet : IsUnit h.det) : IsSkewUnitary r h⁻¹ := by
  have hinv : h⁻¹ = skewUnitaryInv r h := by
    have hleft : h⁻¹ * h = 1 := nonsing_inv_mul h hdet
    calc h⁻¹ = h⁻¹ * (h * skewUnitaryInv r h) := by rw [hh.mul_skewInv, Matrix.mul_one]
      _ = skewUnitaryInv r h := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
  rw [hinv]
  unfold IsSkewUnitary skewUnitaryInv
  have hmul : h * (-skewGram r * hᴴ * skewGram r) = 1 := hh.mul_skewInv
  have hconj : (-skewGram r * hᴴ * skewGram r)ᴴ = -skewGram r * h * skewGram r := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_neg,
      skewGram_conjTranspose, neg_neg, Matrix.mul_assoc]
  rw [hconj]
  calc -skewGram r * h * skewGram r * skewGram r * (-skewGram r * hᴴ * skewGram r)
      = -skewGram r * h * (skewGram r * skewGram r) * (-skewGram r * hᴴ * skewGram r) := by
        simp only [Matrix.mul_assoc]
    _ = skewGram r * (h * (-skewGram r * hᴴ * skewGram r)) := by
        rw [skewGram_mul_self]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg, Matrix.mul_assoc]
    _ = skewGram r := by rw [hmul, Matrix.mul_one]
/-- Unitary pairs $(u_+, u_-) \in U(r) \times U(r)$ embed into $U(r, r) \cap U(2r)$. -/
theorem isSkewUnitary_cayleyCompact {r : ℕ} {uPos uNeg : Matrix (Fin r) (Fin r) ℂ} (hPos : uPos ∈
    Matrix.unitaryGroup (Fin r) ℂ) (hNeg : uNeg ∈ Matrix.unitaryGroup (Fin r) ℂ) : IsSkewUnitary r
    (cayleyCompact r uPos uNeg) ∧ cayleyCompact r uPos uNeg ∈ Matrix.unitaryGroup (Fin r ⊕ Fin r) ℂ
    := by
  have h1 : uPosᴴ * uPos = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] using hPos
  have h2 : uNegᴴ * uNeg = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] using hNeg
  constructor
  · unfold IsSkewUnitary
    rw [← cayleyCompact_skewGram, cayleyCompact_conjTranspose, cayleyCompact_mul,
      cayleyCompact_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1, h2]
  · rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, cayleyCompact_conjTranspose,
      cayleyCompact_mul, h1, h2, cayleyCompact_one]
/-- Kronecker matrix $\iota_{V, W}(g, h) = g \otimes_k h$ on $\mathbb{C}^{p \oplus q} \otimes
\mathbb{C}^{r \oplus r}$. -/
def dualPairMat {p q r : ℕ} (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (h : Matrix (Fin r ⊕ Fin
    r) (Fin r ⊕ Fin r) ℂ) : Matrix ((Fin p ⊕ Fin q) × (Fin r ⊕ Fin r)) ((Fin p ⊕ Fin q) × (Fin r ⊕
    Fin r)) ℂ := g ⊗ₖ h
/-- Identity preservation of the dual-pair Kronecker embedding. -/
@[scoped simp] theorem dualPairMat_one (p q r : ℕ) : dualPairMat (1 : Matrix (Fin p ⊕ Fin q) (Fin p
    ⊕ Fin q) ℂ) (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) = 1 := one_kronecker_one
/-- Multiplicativity of the dual-pair Kronecker embedding. -/
theorem dualPairMat_mul {p q r : ℕ} (g₁ g₂ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (h₁ h₂ :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : dualPairMat (g₁ * g₂) (h₁ * h₂) = dualPairMat g₁ h₁
    * dualPairMat g₂ h₂ := mul_kronecker_mul g₁ g₂ h₁ h₂
/-- The embedded actions of $U(p, q)$ and $U(r, r)$ commute. -/
theorem dualPairMat_comm_factors {p q r : ℕ} (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (h :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : dualPairMat g (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕
    Fin r) ℂ) * dualPairMat (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) h = dualPairMat (1 :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) h * dualPairMat g (1 : Matrix (Fin r ⊕ Fin r) (Fin r
    ⊕ Fin r) ℂ) := by
  rw [← dualPairMat_mul, ← dualPairMat_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]
/-- Real trace-symplectic pairing $\mathrm{Im}\,\mathrm{tr}((I_{p, q} \otimes_k i J_r) v u^*)$. -/
noncomputable def traceSympForm (p q r : ℕ) (u v : ((Fin p ⊕ Fin q) × (Fin r ⊕ Fin r)) → ℂ) : ℝ :=
    ((hermGram p q ⊗ₖ (Complex.I • skewGram r)) * vecMulVec v (star u)).trace.im
/-- Skew-symmetry $\omega_{V, W}(v, u) = -\omega_{V, W}(u, v)$ of `traceSympForm`. -/
theorem traceSympForm_skew (p q r : ℕ) (u v : ((Fin p ⊕ Fin q) × (Fin r ⊕ Fin r)) → ℂ) :
    traceSympForm p q r v u = -traceSympForm p q r u v := by
  unfold traceSympForm
  let M := hermGram p q ⊗ₖ (Complex.I • skewGram r)
  have hMH : Mᴴ = M := by
    dsimp [M]
    rw [conjTranspose_kronecker, hermGram_conjTranspose, hermitianSkewGram_conjTranspose]
  have hvec : (vecMulVec v (star u))ᴴ = vecMulVec u (star v) := by
    rw [conjTranspose_vecMulVec, star_star]
  have htr : (M * vecMulVec u (star v)).trace = star ((M * vecMulVec v (star u)).trace) := by
    calc (M * vecMulVec u (star v)).trace
        = ((vecMulVec v (star u))ᴴ * Mᴴ).trace := by rw [hvec, hMH, Matrix.trace_mul_comm]
      _ = star ((M * vecMulVec v (star u)).trace) := by
        rw [← conjTranspose_mul, Matrix.trace_conjTranspose]
  change (M * vecMulVec u (star v)).trace.im = -(M * vecMulVec v (star u)).trace.im
  rw [htr, RCLike.star_def, Complex.conj_im]
/-- Alternating property $\omega_{V, W}(u, u) = 0$ of the real trace-symplectic pairing. -/
@[scoped simp] theorem traceSympForm_self_zero (p q r : ℕ) (u : ((Fin p ⊕ Fin q) × (Fin r ⊕ Fin r))
    → ℂ) : traceSympForm p q r u u = 0 := by
  have hskew := traceSympForm_skew p q r u u
  linarith
/-- Preservation of `traceSympForm` under the dual-pair action of $U(p, q) \times U(r, r)$. -/
theorem traceSympForm_preserved {p q r : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} {h :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hg : IsIndefiniteUnitary p q g) (hh : IsSkewUnitary
    r h) (u v : ((Fin p ⊕ Fin q) × (Fin r ⊕ Fin r)) → ℂ) : traceSympForm p q r (dualPairMat g h *ᵥ
    u) (dualPairMat g h *ᵥ v) = traceSympForm p q r u v := by
  unfold traceSympForm dualPairMat
  let A := g ⊗ₖ h
  let M := hermGram p q ⊗ₖ (Complex.I • skewGram r)
  have hAM : Aᴴ * M * A = M := by
    dsimp [A, M]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hg,
      (isSkewUnitary_iff_herm r h).mp hh]
  have houter : vecMulVec (A *ᵥ v) (star (A *ᵥ u)) = A * vecMulVec v (star u) * Aᴴ := by
    ext x y
    simp only [vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, mulVec, dotProduct,
      conjTranspose_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  change (M * vecMulVec (A *ᵥ v) (star (A *ᵥ u))).trace.im =
    (M * vecMulVec v (star u)).trace.im
  rw [houter]
  have htr : (M * (A * vecMulVec v (star u) * Aᴴ)).trace = (M * vecMulVec v (star u)).trace := by
    calc (M * (A * vecMulVec v (star u) * Aᴴ)).trace
        = ((M * (A * vecMulVec v (star u))) * Aᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Aᴴ * (M * (A * vecMulVec v (star u)))).trace := Matrix.trace_mul_comm _ _
      _ = ((Aᴴ * M * A) * vecMulVec v (star u)).trace := by simp only [Matrix.mul_assoc]
      _ = (M * vecMulVec v (star u)).trace := by rw [hAM]
  rw [htr]
/-- Real general-linear embedding $\iota_{V, W} : U(p, q) \times U(r, r) \to
\mathrm{GL}_{\mathbb{R}}(\mathbb{C}^{p \oplus q} \otimes \mathbb{C}^{r \oplus r})$. -/
noncomputable def dualPairGL {p q r : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} {h : Matrix
    (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hg : IsIndefiniteUnitary p q g) (hh : IsSkewUnitary r h) :
    LinearMap.GeneralLinearGroup ℝ (((Fin p ⊕ Fin q) × (Fin r ⊕ Fin r)) → ℂ) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    ({ toFun := (dualPairMat g h).mulVecLin.restrictScalars ℝ
       map_add' := fun x y => Matrix.mulVec_add _ x y
       map_smul' := fun c x => by
         change (dualPairMat g h) *ᵥ ((c : ℂ) • x) = (c : ℂ) • ((dualPairMat g h) *ᵥ x)
         exact Matrix.mulVec_smul _ (c : ℂ) x
       invFun := (dualPairMat (unitaryInv p q g) (skewUnitaryInv r h)).mulVecLin.restrictScalars ℝ
       left_inv := fun x => by
         change (dualPairMat (unitaryInv p q g) (skewUnitaryInv r h)) *ᵥ
           ((dualPairMat g h) *ᵥ x) = x
         rw [Matrix.mulVec_mulVec, ← dualPairMat_mul, hg.unitaryInv_mul, hh.skewInv_mul,
           dualPairMat_one, Matrix.one_mulVec]
       right_inv := fun x => by
         change (dualPairMat g h) *ᵥ
           ((dualPairMat (unitaryInv p q g) (skewUnitaryInv r h)) *ᵥ x) = x
         rw [Matrix.mulVec_mulVec, ← dualPairMat_mul, hg.mul_unitaryInv, hh.mul_skewInv,
           dualPairMat_one, Matrix.one_mulVec] } :
      (((Fin p ⊕ Fin q) × (Fin r ⊕ Fin r)) → ℂ) ≃ₗ[ℝ]
        (((Fin p ⊕ Fin q) × (Fin r ⊕ Fin r)) → ℂ))
/-- Evaluation of `dualPairGL` agrees with left multiplication by `dualPairMat g h`. -/
@[scoped simp] theorem dualPairGL_apply {p q r : ℕ}
    {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ}
    (hg : IsIndefiniteUnitary p q g) (hh : IsSkewUnitary r h)
    (v : ((Fin p ⊕ Fin q) × (Fin r ⊕ Fin r)) → ℂ) :
    (dualPairGL hg hh).1 v = dualPairMat g h *ᵥ v := rfl
/-- Multiplicativity of `dualPairGL` into $\mathrm{GL}_{\mathbb{R}}$. -/
theorem dualPairGL_mul {p q r : ℕ} {g₁ g₂ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} {h₁ h₂ :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hg₁ : IsIndefiniteUnitary p q g₁) (hh₁ :
    IsSkewUnitary r h₁) (hg₂ : IsIndefiniteUnitary p q g₂) (hh₂ : IsSkewUnitary r h₂) : dualPairGL
    (hg₁.mul hg₂) (hh₁.mul hh₂) = dualPairGL hg₁ hh₁ * dualPairGL hg₂ hh₂ := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  change dualPairMat (g₁ * g₂) (h₁ * h₂) *ᵥ v = dualPairMat g₁ h₁ *ᵥ (dualPairMat g₂ h₂ *ᵥ v)
  rw [dualPairMat_mul, Matrix.mulVec_mulVec]
/-- Kudla's Bruhat cell index $j(h) = \mathrm{rank}_{\mathbb{C}}(h_{21})$ on $U(r, r)$. -/
noncomputable def bruhatRank {r : ℕ} (h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : ℕ :=
    h.toBlocks₂₁.rank
/-- The identity matrix lies in the zeroth Bruhat cell $j(1) = 0$. -/
@[scoped simp] theorem bruhatRank_one (r : ℕ) : bruhatRank (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin
    r) ℂ) = 0 := by
  unfold bruhatRank
  have h21 : (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ).toBlocks₂₁ = 0 := by
    rw [← fromBlocks_one]
    rfl
  rw [h21, Matrix.rank_zero]
/-- Every upper-block-triangular matrix has Bruhat rank $0$. -/
@[scoped simp] theorem bruhatRank_fromBlocks_zero {r : ℕ} (a b d : Matrix (Fin r) (Fin r) ℂ) :
    bruhatRank (fromBlocks a b 0 d) = 0 := by
  unfold bruhatRank
  change (0 : Matrix (Fin r) (Fin r) ℂ).rank = 0
  exact Matrix.rank_zero
/-- The longest Weyl element $J_r$ lies in the open big Bruhat cell $j(J_r) = r$. -/
@[scoped simp] theorem bruhatRank_skewGram (r : ℕ) : bruhatRank (skewGram r) = r := by
  unfold bruhatRank skewGram
  change (-1 : Matrix (Fin r) (Fin r) ℂ).rank = r
  have hu : IsUnit (-1 : Matrix (Fin r) (Fin r) ℂ) := isUnit_one.neg
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]
/-- Upper bound $j(h) \le r$ on the Bruhat rank of any $h \in M_{r \oplus r}(\mathbb{C})$. -/
theorem bruhatRank_le {r : ℕ} (h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : bruhatRank h ≤ r
    := by
  unfold bruhatRank
  simpa [Fintype.card_fin] using Matrix.rank_le_card_width h.toBlocks₂₁
/-- Kudla's Bruhat-block determinant identity $\overline{\det h_{21}} \det h = \det h_{21}$ on
$U(r, r)$. -/
theorem conj_det_block21_mul_det {r : ℕ} {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh :
    IsSkewUnitary r h) : star h.toBlocks₂₁.det * h.det = h.toBlocks₂₁.det := by
  let a := h.toBlocks₁₁
  let b := h.toBlocks₁₂
  let c := h.toBlocks₂₁
  let d := h.toBlocks₂₂
  have hh' : fromBlocks aᴴ cᴴ bᴴ dᴴ * fromBlocks 0 1 (-1) 0 * fromBlocks a b c d = fromBlocks 0 1
      (-1) 0 := by
    have hfb : h = fromBlocks a b c d := (fromBlocks_toBlocks h).symm
    have hct : hᴴ = fromBlocks aᴴ cᴴ bᴴ dᴴ := by rw [hfb, fromBlocks_conjTranspose]
    simpa [IsSkewUnitary, skewGram, hct, ← hfb] using hh
  rw [fromBlocks_multiply, fromBlocks_multiply] at hh'
  have h11 : -cᴴ * a + aᴴ * c = 0 := by simpa using congrArg Matrix.toBlocks₁₁ hh'
  have h12 : -cᴴ * b + aᴴ * d = 1 := by simpa using congrArg Matrix.toBlocks₁₂ hh'
  have hmul : fromBlocks cᴴ (-aᴴ) 0 1 * fromBlocks a b c d = fromBlocks 0 (-1) c d := by
    rw [fromBlocks_multiply]
    have eq1 : cᴴ * a + -(aᴴ * c) = 0 := by
      calc cᴴ * a + -(aᴴ * c) = -(-cᴴ * a + aᴴ * c) := by noncomm_ring
        _ = 0 := by rw [h11, neg_zero]
    have eq2 : cᴴ * b + -(aᴴ * d) = -1 := by
      calc cᴴ * b + -(aᴴ * d) = -(-cᴴ * b + aᴴ * d) := by noncomm_ring
        _ = -1 := by rw [h12]
    simp [eq1, eq2]
  have hswap : (fromBlocks (0 : Matrix (Fin r) (Fin r) ℂ) (-1) c d).det = c.det := by
    have hprod2 : skewGram r * fromBlocks (0 : Matrix (Fin r) (Fin r) ℂ) (-1) c d =
        fromBlocks c d 0 1 := by
      unfold skewGram
      rw [fromBlocks_multiply]
      simp
    have hd2 := congrArg Matrix.det hprod2
    rw [det_mul, det_skewGram, one_mul, det_fromBlocks_zero₂₁, det_one, mul_one] at hd2
    exact hd2
  have hd1 := congrArg Matrix.det hmul
  rw [fromBlocks_toBlocks h, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, det_conjTranspose,
    hswap] at hd1
  exact hd1
/-- On the big Bruhat cell ($\det h_{21} \ne 0$) of $U(r, r)$, $\chi_2(\det h_{21}) = \det h$. -/
theorem phaseChar_two_block21_eq_det {r : ℕ} {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh :
    IsSkewUnitary r h) (hc : h.toBlocks₂₁.det ≠ 0) : phaseChar 2 h.toBlocks₂₁.det = h.det := by
  have hpos : 0 < ‖h.toBlocks₂₁.det‖ := norm_pos_iff.mpr hc
  have hn : (‖h.toBlocks₂₁.det‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hstar_ne : star h.toBlocks₂₁.det ≠ 0 := star_ne_zero.mpr hc
  have hconj := conj_det_block21_mul_det hh
  have hmul : star h.toBlocks₂₁.det * h.toBlocks₂₁.det = (‖h.toBlocks₂₁.det‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  unfold phaseChar
  rw [zpow_two, div_mul_div_comm]
  apply mul_left_cancel₀ hstar_ne
  calc star h.toBlocks₂₁.det *
        (h.toBlocks₂₁.det * h.toBlocks₂₁.det /
          ((‖h.toBlocks₂₁.det‖ : ℂ) * (‖h.toBlocks₂₁.det‖ : ℂ)))
      = (star h.toBlocks₂₁.det * h.toBlocks₂₁.det) * h.toBlocks₂₁.det /
          (‖h.toBlocks₂₁.det‖ : ℂ) ^ 2 := by ring
    _ = h.toBlocks₂₁.det := by rw [hmul, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)]
    _ = star h.toBlocks₂₁.det * h.det := hconj.symm
/-- Kudla's real Bruhat determinant invariant $x(h) = \mathrm{Re}(\det h_{21})$ on
$\mathrm{SU}(r, r)$. -/
noncomputable def bruhatInv {r : ℕ} (h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : ℝ :=
    h.toBlocks₂₁.det.re
/-- For $h \in \mathrm{SU}(r, r)$, $\det h_{21}$ is purely real and equals `bruhatInv h`. -/
theorem bruhatInv_im_zero {r : ℕ} {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh :
    IsSkewUnitary r h) (hsu : h.det = 1) : h.toBlocks₂₁.det.im = 0 ∧ (bruhatInv h : ℂ) =
    h.toBlocks₂₁.det := by
  have hconj := conj_det_block21_mul_det hh
  rw [hsu, mul_one, RCLike.star_def] at hconj
  have him : h.toBlocks₂₁.det.im = 0 := Complex.conj_eq_iff_im.mp hconj
  exact ⟨him, Complex.ext rfl him.symm⟩
/-- On the big Bruhat cell of $\mathrm{SU}(r, r)$, $\chi_\kappa(\det h_{21})$ equals
$\omega_{\mathbb{C}/\mathbb{R}}(x(h))^{p + q}$ whenever $\kappa \equiv p + q \pmod 2$. -/
theorem phaseChar_block21_eq_bruhatInv {p q r : ℕ} {κ : ℤ} {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin
    r) ℂ} (hh : IsSkewUnitary r h) (hsu : h.det = 1) (hc : h.toBlocks₂₁.det ≠ 0) (hpar : Even (κ -
    ((p : ℤ) + (q : ℤ)))) : phaseChar κ h.toBlocks₂₁.det = quadNormSign (bruhatInv h) ^ (p + q)
    := by
  obtain ⟨_, hreal⟩ := bruhatInv_im_zero hh hsu
  have hne : bruhatInv h ≠ 0 := fun hz => hc (by rw [← hreal, hz, Complex.ofReal_zero])
  have hpar' : Even (κ - ((p + q : ℕ) : ℤ)) := by simpa [Nat.cast_add] using hpar
  rw [← hreal]
  exact (conjSymplectic_parity_iff κ (p + q)).mpr hpar' (bruhatInv h) hne
/-- Principal unit-circle square-root branch $\sigma(w) = \exp(\tfrac{1}{2} i \arg w)$. -/
noncomputable def unitSqrt (w : ℂ) : ℂ := Complex.exp (((2⁻¹ : ℝ) * Complex.arg w : ℝ) * Complex.I)
/-- Unit modulus $\lVert \sigma(w) \rVert = 1$ for all $w \in \mathbb{C}$. -/
@[scoped simp] theorem norm_unitSqrt (w : ℂ) : ‖unitSqrt w‖ = 1 := Complex.norm_exp_ofReal_mul_I
    ((2⁻¹ : ℝ) * Complex.arg w)
private theorem unitSqrt_ne_zero (w : ℂ) : unitSqrt w ≠ 0 := ne_zero_of_norm_eq_one (norm_unitSqrt
    w)
/-- Square-root identity $\sigma(w)^2 = w$ on the unit circle $\lVert w \rVert = 1$. -/
theorem unitSqrt_sq {w : ℂ} (hw : ‖w‖ = 1) : unitSqrt w ^ 2 = w := by
  unfold unitSqrt
  rw [sq, ← Complex.exp_add]
  have hsum : (((2⁻¹ : ℝ) * Complex.arg w : ℝ) * Complex.I) + (((2⁻¹ : ℝ) * Complex.arg w : ℝ) *
      Complex.I) = (Complex.arg w : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsum]
  have hexp := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at hexp
  exact hexp
/-- Base value $\sigma(1) = 1$. -/
@[scoped simp] theorem unitSqrt_one : unitSqrt 1 = 1 := by
  unfold unitSqrt
  rw [Complex.arg_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
/-- Branch cut value $\sigma(-1) = i$. -/
theorem unitSqrt_neg_one : unitSqrt (-1) = Complex.I := by
  unfold unitSqrt
  rw [Complex.arg_neg_one, inv_mul_eq_div, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]
/-- Canonical $\{\pm 1\}$-valued double-cover $2$-cocycle on $U(1)$. -/
noncomputable def circleCocycle (w₁ w₂ : ℂ) : ℂ := unitSqrt (w₁ * w₂) * (unitSqrt w₁)⁻¹ * (unitSqrt
    w₂)⁻¹
/-- On the unit circle, `circleCocycle` takes values in $\{\pm 1\}$. -/
theorem circleCocycle_sq {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) : circleCocycle w₁ w₂ ^ 2 =
    1 := by
  have hw12 : ‖w₁ * w₂‖ = 1 := by rw [norm_mul, hw₁, hw₂, mul_one]
  unfold circleCocycle
  calc (unitSqrt (w₁ * w₂) * (unitSqrt w₁)⁻¹ * (unitSqrt w₂)⁻¹) ^ 2
      = unitSqrt (w₁ * w₂) ^ 2 * (unitSqrt w₁ ^ 2)⁻¹ * (unitSqrt w₂ ^ 2)⁻¹ := by ring
    _ = (w₁ * w₂) * w₁⁻¹ * w₂⁻¹ := by rw [unitSqrt_sq hw12, unitSqrt_sq hw₁, unitSqrt_sq hw₂]
    _ = 1 := by field_simp [ne_zero_of_norm_eq_one hw₁, ne_zero_of_norm_eq_one hw₂]
/-- Nontriviality $\varepsilon_{U(1)}(-1, -1) = -1$ of the $U(1)$ double-cover cocycle. -/
theorem circleCocycle_neg_one : circleCocycle (-1) (-1) = -1 := by
  unfold circleCocycle
  have hm : (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
  rw [hm, unitSqrt_one, unitSqrt_neg_one, one_mul, inv_I, neg_mul_neg, Complex.I_mul_I]
private theorem circleCocycle_even_unitary {p q : ℕ} (r : ℕ) {g₁ g₂ : Matrix (Fin p ⊕ Fin q) (Fin p
    ⊕
    Fin q) ℂ} (hg₁ : IsIndefiniteUnitary p q g₁) (hg₂ : IsIndefiniteUnitary p q g₂) : circleCocycle
    (phaseChar 1 g₁.det) (phaseChar 1 g₂.det) ^ (2 * r) = 1 := by
  rw [pow_mul, circleCocycle_sq (norm_phaseChar 1 hg₁.det_ne_zero) (norm_phaseChar 1
    hg₂.det_ne_zero), one_pow]
/-- Restricted Lion-Vergne-Rao metaplectic $2$-cocycle $c_V((g_1, h_1), (g_2, h_2))$ on
$U(p, q) \times U(r, r)$ with unitary Landherr sign $(-1)^q$ and Bruhat rank $j(h)$. -/
noncomputable def raoCocycle (p q r : ℕ) (g₁ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (h₁ :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) (g₂ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (h₂ :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : ℂ := circleCocycle (phaseChar 1 g₁.det) (phaseChar
    1 g₂.det) ^ (2 * r) * (landherrSign q : ℂ) ^ bruhatRank (h₁ * h₂) * ((landherrSign q : ℂ) ^
    bruhatRank h₁)⁻¹ * ((landherrSign q : ℂ) ^ bruhatRank h₂)⁻¹ * circleCocycle (phaseChar 1
    h₁.det) (phaseChar 1 h₂.det) ^ (p + q)
/-- The restricted Lion-Vergne-Rao $2$-cocycle takes values in $\{\pm 1\}$. -/
theorem raoCocycle_sq {p q r : ℕ} {g₁ g₂ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} {h₁ h₂ :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hg₁ : IsIndefiniteUnitary p q g₁) (hg₂ :
    IsIndefiniteUnitary p q g₂) (hh₁ : IsSkewUnitary r h₁) (hh₂ : IsSkewUnitary r h₂) : raoCocycle
    p q r g₁ h₁ g₂ h₂ ^ 2 = 1 := by
  have hc := circleCocycle_sq (norm_phaseChar 1 hh₁.det_ne_zero) (norm_phaseChar 1 hh₂.det_ne_zero)
  have hl : ∀ k : ℕ, ((landherrSign q : ℂ) ^ k) ^ 2 = 1 := fun k => by
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_cast
    rw [landherrSign_sq, one_pow]
  unfold raoCocycle
  rw [circleCocycle_even_unitary r hg₁ hg₂, one_mul]
  calc ((landherrSign q : ℂ) ^ bruhatRank (h₁ * h₂) *
        ((landherrSign q : ℂ) ^ bruhatRank h₁)⁻¹ *
        ((landherrSign q : ℂ) ^ bruhatRank h₂)⁻¹ *
        circleCocycle (phaseChar 1 h₁.det) (phaseChar 1 h₂.det) ^ (p + q)) ^ 2
      = ((landherrSign q : ℂ) ^ bruhatRank (h₁ * h₂)) ^ 2 *
        (((landherrSign q : ℂ) ^ bruhatRank h₁) ^ 2)⁻¹ *
        (((landherrSign q : ℂ) ^ bruhatRank h₂) ^ 2)⁻¹ *
        (circleCocycle (phaseChar 1 h₁.det) (phaseChar 1 h₂.det) ^ 2) ^ (p + q) := by ring
    _ = 1 := by simp [hl, hc]
private theorem landherr_pow_ne_zero (q k : ℕ) : (landherrSign q : ℂ) ^ k ≠ 0 := by
  unfold landherrSign
  exact pow_ne_zero k (Int.cast_ne_zero.mpr (pow_ne_zero q (by norm_num)))
/-- Normalization $c_V((1, 1), (g, h)) = 1$ on $U(p, q) \times U(r, r)$. -/
theorem raoCocycle_one_left {p q r : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} {h : Matrix
    (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hg : IsIndefiniteUnitary p q g) (hh : IsSkewUnitary r h) :
    raoCocycle p q r 1 1 g h = 1 := by
  have hsq : unitSqrt (phaseChar 1 h.det) ^ 2 = phaseChar 1 h.det :=
    unitSqrt_sq (norm_phaseChar 1 hh.det_ne_zero)
  have hu : unitSqrt (phaseChar 1 h.det) ≠ 0 := fun h0 =>
    phaseChar_ne_zero 1 hh.det_ne_zero (by rw [← hsq, h0, sq, zero_mul])
  unfold raoCocycle
  rw [circleCocycle_even_unitary r (isIndefiniteUnitary_one p q) hg, one_mul]
  unfold circleCocycle
  rw [Matrix.one_mul, bruhatRank_one, pow_zero, inv_one, mul_one, det_one, phaseChar_apply_one,
    one_mul, unitSqrt_one, inv_one, mul_one, mul_inv_cancel₀ hu, one_pow, mul_one]
  exact mul_inv_cancel₀ (landherr_pow_ne_zero q (bruhatRank h))
/-- Associative $2$-cocycle law on $U(p, q) \times U(r, r)$. -/
theorem raoCocycle_assoc {p q r : ℕ} {g₁ g₂ g₃ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} {h₁ h₂
    h₃ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hg₁ : IsIndefiniteUnitary p q g₁) (hg₂ :
    IsIndefiniteUnitary p q g₂) (hg₃ : IsIndefiniteUnitary p q g₃) (hh₁ : IsSkewUnitary r h₁) (hh₂
    : IsSkewUnitary r h₂) (hh₃ : IsSkewUnitary r h₃) : raoCocycle p q r g₁ h₁ g₂ h₂ * raoCocycle p
    q r (g₁ * g₂) (h₁ * h₂) g₃ h₃ = raoCocycle p q r g₂ h₂ g₃ h₃ * raoCocycle p q r g₁ h₁ (g₂ * g₃)
    (h₂ * h₃) := by
  have hp12 : phaseChar 1 (h₁ * h₂).det = phaseChar 1 h₁.det * phaseChar 1 h₂.det := by
    rw [det_mul]
    exact phaseChar_mul 1 hh₁.det_ne_zero hh₂.det_ne_zero
  have hp23 : phaseChar 1 (h₂ * h₃).det = phaseChar 1 h₂.det * phaseChar 1 h₃.det := by
    rw [det_mul]
    exact phaseChar_mul 1 hh₂.det_ne_zero hh₃.det_ne_zero
  have hcc : (circleCocycle (phaseChar 1 h₁.det) (phaseChar 1 h₂.det) * circleCocycle (phaseChar 1
      (h₁ * h₂).det) (phaseChar 1 h₃.det)) ^ (p + q) = (circleCocycle (phaseChar 1 h₂.det)
      (phaseChar 1 h₃.det) * circleCocycle (phaseChar 1 h₁.det) (phaseChar 1 (h₂ * h₃).det)) ^ (p +
      q) := by
    congr 1
    unfold circleCocycle
    rw [hp12, hp23, mul_assoc (phaseChar 1 h₁.det)]
    field_simp [unitSqrt_ne_zero (phaseChar 1 h₁.det * phaseChar 1 h₂.det),
      unitSqrt_ne_zero (phaseChar 1 h₂.det * phaseChar 1 h₃.det)]
  unfold raoCocycle
  rw [circleCocycle_even_unitary r hg₁ hg₂, circleCocycle_even_unitary r (hg₁.mul hg₂) hg₃,
    circleCocycle_even_unitary r hg₂ hg₃, circleCocycle_even_unitary r hg₁ (hg₂.mul hg₃), one_mul,
    one_mul, one_mul, one_mul, Matrix.mul_assoc h₁ h₂ h₃]
  have l1 := landherr_pow_ne_zero q (bruhatRank h₁)
  have l2 := landherr_pow_ne_zero q (bruhatRank h₂)
  have l3 := landherr_pow_ne_zero q (bruhatRank h₃)
  have l12 := landherr_pow_ne_zero q (bruhatRank (h₁ * h₂))
  have l23 := landherr_pow_ne_zero q (bruhatRank (h₂ * h₃))
  field_simp [l1, l2, l3, l12, l23]
  linear_combination (landherrSign q : ℂ) ^ bruhatRank (h₁ * (h₂ * h₃)) * hcc
/-- **Kudla's archimedean unitary metaplectic splitting** $\beta_{V, \chi_\kappa}(g, h)$ on
$U(p, q) \times U(r, r)$. -/
noncomputable def kudlaSplit (p q r : ℕ) (κ : ℤ) (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (h
    : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : ℂ := g.det ^ r * (landherrSign q : ℂ) ^
    bruhatRank h * (phaseChar 1 h.det * unitSqrt (phaseChar 1 h.det) ^ (κ - 2))
private theorem kudlaSplit_eq_raw {p q r : ℕ} (κ : ℤ) (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh : h.det ≠ 0) : kudlaSplit p q r κ g h =
    g.det ^ r * (landherrSign q : ℂ) ^ bruhatRank h * unitSqrt (phaseChar 1 h.det) ^ κ := by
  have hsq : phaseChar 1 h.det = unitSqrt (phaseChar 1 h.det) ^ (2 : ℤ) := by
    rw [zpow_two, ← sq]
    exact (unitSqrt_sq (norm_phaseChar 1 hh)).symm
  have hpow : phaseChar 1 h.det * unitSqrt (phaseChar 1 h.det) ^ (κ - 2) = unitSqrt (phaseChar 1
      h.det) ^ κ := by
    calc phaseChar 1 h.det * unitSqrt (phaseChar 1 h.det) ^ (κ - 2)
        = unitSqrt (phaseChar 1 h.det) ^ (2 : ℤ) * unitSqrt (phaseChar 1 h.det) ^ (κ - 2) := by
          rw [← hsq]
      _ = unitSqrt (phaseChar 1 h.det) ^ ((2 : ℤ) + (κ - 2)) :=
          (zpow_add₀ (unitSqrt_ne_zero _) 2 (κ - 2)).symm
      _ = unitSqrt (phaseChar 1 h.det) ^ κ := by ring_nf
  unfold kudlaSplit
  rw [hpow]
/-- Unit modulus $\lVert \beta_{V, \chi_\kappa}(g, h) \rVert = 1$ on $U(p, q) \times U(r, r)$. -/
theorem norm_kudlaSplit {p q r : ℕ} (κ : ℤ) {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} {h :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hg : IsIndefiniteUnitary p q g) (hh : IsSkewUnitary
    r h) : ‖kudlaSplit p q r κ g h‖ = 1 := by
  have hl : ‖(landherrSign q : ℂ)‖ = 1 := by
    unfold landherrSign
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  unfold kudlaSplit
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hg.norm_det, one_pow, norm_pow, hl, one_pow,
    norm_phaseChar 1 hh.det_ne_zero, norm_zpow, norm_unitSqrt, one_zpow, mul_one, mul_one]
/-- **Kudla (1994), Theorem 3.1(i)**: under $\kappa \equiv p + q \pmod 2$, $\beta_{V, \chi_\kappa}$
trivializes the restricted Lion-Vergne-Rao $2$-cocycle on $U(p, q) \times U(r, r)$. -/
theorem kudlaSplit_trivializes_cocycle {p q r : ℕ} {κ : ℤ} {g₁ g₂ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕
    Fin q) ℂ} {h₁ h₂ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hg₁ : IsIndefiniteUnitary p q g₁)
    (hg₂ : IsIndefiniteUnitary p q g₂) (hh₁ : IsSkewUnitary r h₁) (hh₂ : IsSkewUnitary r h₂) (hpar
    : Even (κ - ((p : ℤ) + (q : ℤ)))) : raoCocycle p q r g₁ h₁ g₂ h₂ = kudlaSplit p q r κ (g₁ * g₂)
    (h₁ * h₂) * (kudlaSplit p q r κ g₁ h₁)⁻¹ * (kudlaSplit p q r κ g₂ h₂)⁻¹ := by
  rcases hpar with ⟨ℓ, hℓ⟩
  have hexp : κ = ((p + q : ℕ) : ℤ) + (ℓ + ℓ) := by
    push_cast
    omega
  have hp12 : phaseChar 1 (h₁ * h₂).det = phaseChar 1 h₁.det * phaseChar 1 h₂.det := by
    rw [det_mul]
    exact phaseChar_mul 1 hh₁.det_ne_zero hh₂.det_ne_zero
  have hc_sq : circleCocycle (phaseChar 1 h₁.det) (phaseChar 1 h₂.det) ^ 2 = 1 :=
    circleCocycle_sq (norm_phaseChar 1 hh₁.det_ne_zero) (norm_phaseChar 1 hh₂.det_ne_zero)
  have hc_nz : circleCocycle (phaseChar 1 h₁.det) (phaseChar 1 h₂.det) ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hc_sq
    norm_num at hc_sq
  have hpow : circleCocycle (phaseChar 1 h₁.det) (phaseChar 1 h₂.det) ^ κ = circleCocycle
      (phaseChar 1 h₁.det) (phaseChar 1 h₂.det) ^ (p + q) := by
    rw [hexp, zpow_add₀ hc_nz, zpow_natCast, ← two_mul, zpow_mul, zpow_two, ← sq, hc_sq, one_zpow,
      mul_one]
  have hd1 : g₁.det ^ r ≠ 0 := pow_ne_zero r hg₁.det_ne_zero
  have hd2 : g₂.det ^ r ≠ 0 := pow_ne_zero r hg₂.det_ne_zero
  rw [kudlaSplit_eq_raw κ (g₁ * g₂) (hh₁.mul hh₂).det_ne_zero, kudlaSplit_eq_raw κ g₁
    hh₁.det_ne_zero, kudlaSplit_eq_raw κ g₂ hh₂.det_ne_zero]
  unfold raoCocycle
  rw [circleCocycle_even_unitary r hg₁ hg₂, one_mul, det_mul g₁ g₂, mul_pow, hp12, ← hpow]
  unfold circleCocycle
  rw [mul_zpow, mul_zpow, inv_zpow, inv_zpow]
  field_simp [hd1, hd2]
/-- **Kudla (1994), Theorem 3.1(ii)**: shifting $\kappa$ by $2\ell$ twists `kudlaSplit` by
$\chi_\ell(\det h)$. -/
theorem kudlaSplit_shift_char (p q r : ℕ) (κ ℓ : ℤ) (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hh : h.det ≠ 0) : kudlaSplit p q r (κ + 2 * ℓ)
    g h = kudlaSplit p q r κ g h * phaseChar ℓ h.det := by
  have hsq : unitSqrt (phaseChar 1 h.det) ^ (2 : ℤ) = phaseChar 1 h.det := by
    rw [zpow_two, ← sq]
    exact unitSqrt_sq (norm_phaseChar 1 hh)
  have hp : (phaseChar 1 h.det) ^ ℓ = phaseChar ℓ h.det := by
    unfold phaseChar
    rw [zpow_one]
  rw [kudlaSplit_eq_raw (κ + 2 * ℓ) g hh, kudlaSplit_eq_raw κ g hh, zpow_add₀ (unitSqrt_ne_zero _),
    zpow_mul, hsq, hp]
  ring
/-- Canonical block-reindexing equivalence for $(p_1, q_1) \oplus (p_2, q_2)$. -/
def orthogSumEquiv (p₁ q₁ p₂ q₂ : ℕ) : (Fin p₁ ⊕ Fin q₁) ⊕ (Fin p₂ ⊕ Fin q₂) ≃ Fin (p₁ + p₂) ⊕ Fin
    (q₁ + q₂) := (Equiv.sumSumSumComm (Fin p₁) (Fin q₁) (Fin p₂) (Fin q₂)).trans (Equiv.sumCongr
    finSumFinEquiv finSumFinEquiv)
/-- Orthogonal direct-sum embedding $U(p_1, q_1) \times U(p_2, q_2) \to U(p_1 + p_2, q_1 + q_2)$. -/
def orthogSum {p₁ q₁ p₂ q₂ : ℕ} (g₁ : Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin q₁) ℂ) (g₂ : Matrix
    (Fin p₂ ⊕ Fin q₂) (Fin p₂ ⊕ Fin q₂) ℂ) : Matrix (Fin (p₁ + p₂) ⊕ Fin (q₁ + q₂)) (Fin (p₁ + p₂)
    ⊕ Fin (q₁ + q₂)) ℂ := Matrix.reindex (orthogSumEquiv p₁ q₁ p₂ q₂) (orthogSumEquiv p₁ q₁ p₂ q₂)
    (fromBlocks g₁ 0 0 g₂)
/-- Determinant multiplicativity on orthogonal direct sums. -/
@[scoped simp] theorem det_orthogSum {p₁ q₁ p₂ q₂ : ℕ} (g₁ : Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin
    q₁) ℂ) (g₂ : Matrix (Fin p₂ ⊕ Fin q₂) (Fin p₂ ⊕ Fin q₂) ℂ) : (orthogSum g₁ g₂).det = g₁.det *
    g₂.det := by
  unfold orthogSum
  rw [det_reindex_self, det_fromBlocks_zero₂₁]
/-- Orthogonal direct sums preserve indefinite unitary membership. -/
theorem isIndefiniteUnitary_orthogSum {p₁ q₁ p₂ q₂ : ℕ} {g₁ : Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕
    Fin q₁) ℂ} {g₂ : Matrix (Fin p₂ ⊕ Fin q₂) (Fin p₂ ⊕ Fin q₂) ℂ} (hg₁ : IsIndefiniteUnitary p₁ q₁
    g₁) (hg₂ : IsIndefiniteUnitary p₂ q₂ g₂) : IsIndefiniteUnitary (p₁ + p₂) (q₁ + q₂) (orthogSum
    g₁ g₂) := by
  let e := orthogSumEquiv p₁ q₁ p₂ q₂
  have hdiag : ∀ a b : ℕ, hermGram a b =
      diagonal (Sum.elim (fun _ : Fin a => (1 : ℂ)) (fun _ : Fin b => (-1 : ℂ))) := fun a b => by
    unfold hermGram
    ext x y
    rcases x with x | x
    · rcases y with y | y
      · simp [diagonal, Matrix.one_apply]
      · simp
    · rcases y with y | y
      · simp
      · simp only [fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply, diagonal_apply,
          Sum.inr.injEq, Sum.elim_inr]
        split_ifs
        · rfl
        · norm_num
  have hgram : (fromBlocks (hermGram p₁ q₁) 0 0 (hermGram p₂ q₂)).submatrix e.symm e.symm =
      hermGram (p₁ + p₂) (q₁ + q₂) := by
    rw [hdiag p₁ q₁, hdiag p₂ q₂, fromBlocks_diagonal, hdiag (p₁ + p₂) (q₁ + q₂),
      submatrix_diagonal_equiv]
    congr 1
    funext i
    rcases i with i | i
    · rcases h : finSumFinEquiv.symm i with a | b
      · simp [e, orthogSumEquiv, h]
      · simp [e, orthogSumEquiv, h]
    · rcases h : finSumFinEquiv.symm i with a | b
      · simp [e, orthogSumEquiv, h]
      · simp [e, orthogSumEquiv, h]
  unfold IsIndefiniteUnitary orthogSum
  rw [reindex_apply, ← hgram]
  change (fromBlocks g₁ 0 0 g₂)ᴴ.submatrix e.symm e.symm *
      (fromBlocks (hermGram p₁ q₁) 0 0 (hermGram p₂ q₂)).submatrix e.symm e.symm *
      (fromBlocks g₁ 0 0 g₂).submatrix e.symm e.symm =
    (fromBlocks (hermGram p₁ q₁) 0 0 (hermGram p₂ q₂)).submatrix e.symm e.symm
  rw [submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simpa using ⟨hg₁, hg₂⟩
/-- **Kudla (1994), Theorem 3.1(iii)**: orthogonal direct-sum multiplicativity on
$V = V_1 \perp V_2$ with $\kappa = \kappa_1 + \kappa_2$. -/
theorem kudlaSplit_orthogSum {p₁ q₁ p₂ q₂ r : ℕ} (κ₁ κ₂ : ℤ) (g₁ : Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁
    ⊕ Fin q₁) ℂ) (g₂ : Matrix (Fin p₂ ⊕ Fin q₂) (Fin p₂ ⊕ Fin q₂) ℂ) {h : Matrix (Fin r ⊕ Fin r)
    (Fin r ⊕ Fin r) ℂ} (hh : IsSkewUnitary r h) : kudlaSplit (p₁ + p₂) (q₁ + q₂) r (κ₁ + κ₂)
    (orthogSum g₁ g₂) h = kudlaSplit p₁ q₁ r κ₁ g₁ h * kudlaSplit p₂ q₂ r κ₂ g₂ h := by
  have hl : (landherrSign (q₁ + q₂) : ℂ) ^ bruhatRank h = (landherrSign q₁ : ℂ) ^ bruhatRank h *
      (landherrSign q₂ : ℂ) ^ bruhatRank h := by
    rw [landherrSign_add, Int.cast_mul, mul_pow]
  rw [kudlaSplit_eq_raw (κ₁ + κ₂) (orthogSum g₁ g₂) hh.det_ne_zero, kudlaSplit_eq_raw κ₁ g₁
    hh.det_ne_zero, kudlaSplit_eq_raw κ₂ g₂ hh.det_ne_zero, det_orthogSum, mul_pow, hl, zpow_add₀
    (unitSqrt_ne_zero _)]
  ring

/-! ### Section 4: Maximal Compact K-Type Scalar Weight Shift Formula (Proposition 4.3) -/

/-- Positive-definite $(+, +)$ Cayley eigenblock on $M_{r \oplus r}(\mathbb{C})$. -/
noncomputable def cayleyPos {r : ℕ} (h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : Matrix (Fin r)
    (Fin r) ℂ := (2⁻¹ : ℂ) • ((h.toBlocks₁₁ + h.toBlocks₂₂) + Complex.I • (h.toBlocks₂₁ -
    h.toBlocks₁₂))
/-- Negative-definite $(-, -)$ Cayley eigenblock on $M_{r \oplus r}(\mathbb{C})$. -/
noncomputable def cayleyNeg {r : ℕ} (h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : Matrix (Fin r)
    (Fin r) ℂ := (2⁻¹ : ℂ) • ((h.toBlocks₁₁ + h.toBlocks₂₂) - Complex.I • (h.toBlocks₂₁ -
    h.toBlocks₁₂))
/-- `cayleyPos` recovers $u_+$ on `cayleyCompact r u_+ u_-`. -/
@[scoped simp] theorem cayleyPos_cayleyCompact (r : ℕ) (uPos uNeg : Matrix (Fin r) (Fin r) ℂ) :
    cayleyPos (cayleyCompact r uPos uNeg) = uPos := by
  unfold cayleyPos cayleyCompact
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, toBlocks₁₁,
    toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  ring
/-- `cayleyNeg` recovers $u_-$ on `cayleyCompact r u_+ u_-`. -/
@[scoped simp] theorem cayleyNeg_cayleyCompact (r : ℕ) (uPos uNeg : Matrix (Fin r) (Fin r) ℂ) :
    cayleyNeg (cayleyCompact r uPos uNeg) = uNeg := by
  unfold cayleyNeg cayleyCompact
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, toBlocks₁₁,
    toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  ring
/-- Parity implication: $\kappa \equiv p + q \pmod 2 \implies (p - q + \kappa)$ is even. -/
theorem even_pos_sub_neg_add {p q : ℕ} {κ : ℤ} (hpar : Even (κ - ((p : ℤ) + (q : ℤ)))) : Even ((p :
    ℤ) - (q : ℤ) + κ) := by
  rcases hpar with ⟨ℓ, hℓ⟩
  refine ⟨(p : ℤ) + ℓ, ?_⟩
  omega
/-- Parity implication: $\kappa \equiv p + q \pmod 2 \implies (-(p - q) + \kappa)$ is even. -/
theorem even_neg_pos_sub_neg_add {p q : ℕ} {κ : ℤ} (hpar : Even (κ - ((p : ℤ) + (q : ℤ)))) : Even
    (-((p : ℤ) - (q : ℤ)) + κ) := by
  rcases hpar with ⟨ℓ, hℓ⟩
  refine ⟨(q : ℤ) + ℓ, ?_⟩
  omega
/-- Parity implication: $\kappa \equiv p + q \pmod 2 \implies (\kappa - (p - q))$ is even. -/
theorem even_kappa_sub_diff {p q : ℕ} {κ : ℤ} (hpar : Even (κ - ((p : ℤ) + (q : ℤ)))) : Even (κ -
    ((p : ℤ) - (q : ℤ))) := by
  rcases hpar with ⟨ℓ, hℓ⟩
  refine ⟨(q : ℤ) + ℓ, ?_⟩
  omega
/-- Fock-model metaplectic splitting $\Phi_{p, q, \kappa}(h)$ on $U(r, r)$ with integer weights. -/
noncomputable def fockSplit (p q r : ℕ) (κ : ℤ) (h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : ℂ
    := phaseChar (((p : ℤ) - (q : ℤ) + κ) / 2) (cayleyPos h).det * phaseChar ((-((p : ℤ) - (q : ℤ))
    + κ) / 2) (cayleyNeg h).det
/-- Scalar $K_{r, r}$-type character on $U(r) \times U(r)$ from Proposition 4.3. -/
noncomputable def compactCharW (p q r : ℕ) (κ : ℤ) (uPos uNeg : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
    uPos.det ^ (((p : ℤ) - (q : ℤ) + κ) / 2) * uNeg.det ^ ((-((p : ℤ) - (q : ℤ)) + κ) / 2)
/-- Scalar $K_{p, q}$-type character on $U(p) \times U(q)$ twisted by $(\kappa - (p - q)) / 2$. -/
noncomputable def compactCharV (p q r : ℕ) (κ : ℤ) (kPos : Matrix (Fin p) (Fin p) ℂ) (kNeg : Matrix
    (Fin q) (Fin q) ℂ) : ℂ := kPos.det ^ (r : ℤ) * kNeg.det ^ (-(r : ℤ)) * (kPos.det * kNeg.det) ^
    ((κ - ((p : ℤ) - (q : ℤ))) / 2)
/-- Square of `fockSplit` reproduces the untwisted Fock Jacobian ratio times $\chi_\kappa$ under
$\kappa \equiv p + q \pmod 2$. -/
theorem fockSplit_sq_eq {p q r : ℕ} {κ : ℤ} {h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hA :
    (cayleyPos h).det ≠ 0) (hD : (cayleyNeg h).det ≠ 0) (hpar : Even (κ - ((p : ℤ) + (q : ℤ)))) :
    fockSplit p q r κ h ^ 2 = phaseChar ((p : ℤ) - (q : ℤ) + κ) (cayleyPos h).det * phaseChar (-((p
    : ℤ) - (q : ℤ)) + κ) (cayleyNeg h).det := by
  have he1 := Int.two_mul_ediv_two_of_even (even_pos_sub_neg_add hpar)
  have he2 := Int.two_mul_ediv_two_of_even (even_neg_pos_sub_neg_add hpar)
  have hsq1 : phaseChar (((p : ℤ) - (q : ℤ) + κ) / 2) (cayleyPos h).det ^ 2 = phaseChar ((p : ℤ) -
      (q : ℤ) + κ) (cayleyPos h).det := by
    rw [sq, ← phaseChar_add _ _ hA, ← two_mul, he1]
  have hsq2 : phaseChar ((-((p : ℤ) - (q : ℤ)) + κ) / 2) (cayleyNeg h).det ^ 2 = phaseChar (-((p :
      ℤ) - (q : ℤ)) + κ) (cayleyNeg h).det := by
    rw [sq, ← phaseChar_add _ _ hD, ← two_mul, he2]
  unfold fockSplit
  rw [mul_pow, hsq1, hsq2]
/-- **Kudla (1994), Proposition 4.3**: on $K_{r, r} = U(r) \times U(r)$, `fockSplit` acts by
`compactCharW` with exact integer determinant weights. -/
theorem fockSplit_cayleyCompact {p q r : ℕ} {κ : ℤ} {uPos uNeg : Matrix (Fin r) (Fin r) ℂ} (hPos :
    uPos ∈ Matrix.unitaryGroup (Fin r) ℂ) (hNeg : uNeg ∈ Matrix.unitaryGroup (Fin r) ℂ) (hpar :
    Even (κ - ((p : ℤ) + (q : ℤ)))) : fockSplit p q r κ (cayleyCompact r uPos uNeg) = compactCharW
    p q r κ uPos uNeg ∧ compactCharW p q r κ uPos uNeg ^ 2 = uPos.det ^ ((p : ℤ) - (q : ℤ) + κ) *
    uNeg.det ^ (-((p : ℤ) - (q : ℤ)) + κ) := by
  have hn1 : ‖uPos.det‖ = 1 := norm_det_of_unitary hPos
  have hn2 : ‖uNeg.det‖ = 1 := norm_det_of_unitary hNeg
  have heq : fockSplit p q r κ (cayleyCompact r uPos uNeg) = compactCharW p q r κ uPos uNeg := by
    unfold fockSplit compactCharW
    rw [cayleyPos_cayleyCompact, cayleyNeg_cayleyCompact, phaseChar_of_norm_one _ hn1,
      phaseChar_of_norm_one _ hn2]
  refine ⟨heq, ?_⟩
  have he1 := Int.two_mul_ediv_two_of_even (even_pos_sub_neg_add hpar)
  have he2 := Int.two_mul_ediv_two_of_even (even_neg_pos_sub_neg_add hpar)
  unfold compactCharW
  rw [mul_pow, sq, ← zpow_add₀ (ne_zero_of_norm_eq_one hn1), ← two_mul, he1, sq, ← zpow_add₀
    (ne_zero_of_norm_eq_one hn2), ← two_mul, he2]
/-- Group-character multiplicativity of `compactCharW` on $K_{r, r}$. -/
theorem compactCharW_mul {p q r : ℕ} {κ : ℤ} (hePos : Even ((p : ℤ) - (q : ℤ) + κ)) (heNeg : Even
    (-((p : ℤ) - (q : ℤ)) + κ)) (u₁ v₁ u₂ v₂ : Matrix (Fin r) (Fin r) ℂ) : compactCharW p q r κ (u₁
    * u₂) (v₁ * v₂) = compactCharW p q r κ u₁ v₁ * compactCharW p q r κ u₂ v₂ ∧ 2 * (((p : ℤ) - (q
    : ℤ) + κ) / 2) + 2 * ((-((p : ℤ) - (q : ℤ)) + κ) / 2) = 2 * κ := by
  refine ⟨?_, ?_⟩
  · unfold compactCharW
    rw [det_mul, det_mul, mul_zpow, mul_zpow]
    ring
  · rw [Int.two_mul_ediv_two_of_even hePos, Int.two_mul_ediv_two_of_even heNeg]
    ring
/-- Group-character multiplicativity of `compactCharV` on $K_{p, q}$. -/
theorem compactCharV_mul {p q r : ℕ} {κ : ℤ} (heDiff : Even (κ - ((p : ℤ) - (q : ℤ)))) (k₁ k₂ :
    Matrix (Fin p) (Fin p) ℂ) (m₁ m₂ : Matrix (Fin q) (Fin q) ℂ) : compactCharV p q r κ (k₁ * k₂)
    (m₁ * m₂) = compactCharV p q r κ k₁ m₁ * compactCharV p q r κ k₂ m₂ ∧ 2 * ((κ - ((p : ℤ) - (q :
    ℤ))) / 2) = κ - ((p : ℤ) - (q : ℤ)) := by
  refine ⟨?_, Int.two_mul_ediv_two_of_even heDiff⟩
  unfold compactCharV
  rw [det_mul, det_mul, mul_zpow, mul_zpow, show k₁.det * k₂.det * (m₁.det * m₂.det) = (k₁.det *
    m₁.det) * (k₂.det * m₂.det) by ring, mul_zpow]
  ring
/-- **Equal-rank $U(1)$ center compatibility** ($p + q = 2r$, Proposition 4.3): central scalars
$z I_{p \oplus q}$ and $z I_{2r}$ act by the identical scalar $z^{r\kappa}$. -/
theorem kType_center_compat_equal_rank {p q r : ℕ} {κ : ℤ} {z : ℂ} (hrank : p + q = 2 * r) (hz : z
    ≠ 0) (hpar : Even (κ - ((p : ℤ) + (q : ℤ)))) : compactCharV p q r κ (z • 1) (z • 1) = z ^ ((r :
    ℤ) * κ) ∧ compactCharW p q r κ (z • 1) (z • 1) = z ^ ((r : ℤ) * κ) := by
  have hp1 := Int.two_mul_ediv_two_of_even (even_pos_sub_neg_add hpar)
  have hp2 := Int.two_mul_ediv_two_of_even (even_neg_pos_sub_neg_add hpar)
  have hp3 := Int.two_mul_ediv_two_of_even (even_kappa_sub_diff hpar)
  have hhr : (p : ℤ) + (q : ℤ) = 2 * (r : ℤ) := by exact_mod_cast hrank
  constructor
  · unfold compactCharV
    simp only [det_smul, Fintype.card_fin, det_one, mul_one]
    rw [← zpow_natCast z p, ← zpow_natCast z q, ← zpow_add₀ hz, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hz, ← zpow_add₀ hz]
    congr 1
    calc (p : ℤ) * (r : ℤ) + (q : ℤ) * -(r : ℤ) +
          ((p : ℤ) + (q : ℤ)) * ((κ - ((p : ℤ) - (q : ℤ))) / 2)
        = (p : ℤ) * (r : ℤ) - (q : ℤ) * (r : ℤ) +
            (r : ℤ) * (2 * ((κ - ((p : ℤ) - (q : ℤ))) / 2)) := by
          linear_combination ((κ - ((p : ℤ) - (q : ℤ))) / 2) * hhr
      _ = (r : ℤ) * κ := by
          rw [hp3]
          ring
  · unfold compactCharW
    simp only [det_smul, Fintype.card_fin, det_one, mul_one]
    rw [← zpow_natCast z r, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hz]
    congr 1
    have hsum : ((p : ℤ) - (q : ℤ) + κ) / 2 + (-((p : ℤ) - (q : ℤ)) + κ) / 2 = κ := by omega
    rw [← mul_add, hsum]
/-- **Signature-difference character $U(1)$ center compatibility** ($\kappa = p - q$): both central
actions match $z^{r(p - q)}$ identically for arbitrary $(p, q, r)$. -/
theorem kType_center_compat_diff_char (p q r : ℕ) {z : ℂ} (hz : z ≠ 0) :
    compactCharV p q r ((p : ℤ) - (q : ℤ)) (z • 1) (z • 1) =
      z ^ ((r : ℤ) * ((p : ℤ) - (q : ℤ))) ∧
    compactCharW p q r ((p : ℤ) - (q : ℤ)) (z • 1) (z • 1) =
      z ^ ((r : ℤ) * ((p : ℤ) - (q : ℤ))) := by
  have h0 : (0 : ℤ) / 2 = 0 := by norm_num
  have h1 : (((p : ℤ) - (q : ℤ) + ((p : ℤ) - (q : ℤ))) / 2) = (p : ℤ) - (q : ℤ) := by omega
  have h2 : ((-((p : ℤ) - (q : ℤ)) + ((p : ℤ) - (q : ℤ))) / 2) = 0 := by
    rw [neg_add_cancel]
    exact h0
  constructor
  · unfold compactCharV
    simp only [sub_self, h0, zpow_zero, mul_one, det_smul, Fintype.card_fin, det_one]
    rw [← zpow_natCast z p, ← zpow_natCast z q, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hz]
    congr 1
    ring
  · unfold compactCharW
    simp only [h1, h2, zpow_zero, mul_one, det_smul, Fintype.card_fin, det_one]
    rw [← zpow_natCast z r, ← zpow_mul]

/-! ### Section 5: Ground Dual-Pair Configurations and Sharpness Counterexamples -/

/-- Pure-data specification of a unitary dual-pair splitting configuration. -/
structure DualPair where
  /-- Positive Hermitian signature dimension $p$. -/ posDim : ℕ
  /-- Negative Hermitian signature dimension $q$. -/ negDim : ℕ
  /-- Split skew-Hermitian rank $r$ of $U(r, r)$. -/ splitDim : ℕ
  /-- Conjugate-symplectic character exponent $\kappa \in \mathbb{Z}$. -/ charExp : ℤ
  /-- Matrix element $g \in M_{p \oplus q}(\mathbb{C})$. -/
  unitaryElem : Matrix (Fin posDim ⊕ Fin negDim) (Fin posDim ⊕ Fin negDim) ℂ
  /-- Matrix element $h \in M_{r \oplus r}(\mathbb{C})$. -/
  splitElem : Matrix (Fin splitDim ⊕ Fin splitDim) (Fin splitDim ⊕ Fin splitDim) ℂ
/-- Admissibility predicate on `DualPair` reading every field. -/
def IsAdmissiblePair (P : DualPair) : Prop := 2 ≤ min (P.posDim + P.negDim) P.splitDim ∧ Even
    (P.charExp - ((P.posDim : ℤ) + (P.negDim : ℤ))) ∧ IsIndefiniteUnitary P.posDim P.negDim
    P.unitaryElem ∧ IsSkewUnitary P.splitDim P.splitElem
private theorem diag_pow_mem_unitary (n : ℕ) (s : ℂ) (hs : star s * s = 1) (shift : ℕ) : diagonal
    (fun i : Fin n => s ^ (i.val + shift)) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    rw [star_pow, ← mul_pow, hs, one_pow]
  · exact (diagonal_apply_ne _ hij).trans (Matrix.one_apply_ne hij).symm
/-- First closed ground producer: signature $(3, 2)$ ($m = 5$), $r = 4$, and $\kappa = 7$. -/
noncomputable def oddDualPair : DualPair where
  posDim := 3
  negDim := 2
  splitDim := 4
  charExp := 7
  unitaryElem := blockCompact 3 2 (diagonal fun i : Fin 3 => Complex.I ^ (i.val + 1))
    (diagonal fun j : Fin 2 => (-Complex.I) ^ (j.val + 1))
  splitElem := cayleyCompact 4 (diagonal fun i : Fin 4 => Complex.I ^ (i.val + 1))
    (diagonal fun j : Fin 4 => (-Complex.I) ^ (j.val + 2))
/-- Second closed ground producer: signature $(5, 3)$ ($m = 8$), $r = 2$, and $\kappa = -4$. -/
noncomputable def evenDualPair : DualPair where
  posDim := 5
  negDim := 3
  splitDim := 2
  charExp := -4
  unitaryElem := blockCompact 5 3 (diagonal fun i : Fin 5 => (-Complex.I) ^ (i.val + 1))
    (diagonal fun j : Fin 3 => Complex.I ^ (j.val + 2))
  splitElem := skewGram 2 * cayleyCompact 2 (diagonal fun i : Fin 2 => Complex.I ^ (i.val + 1))
    (diagonal fun j : Fin 2 => (-Complex.I) ^ (j.val + 2))
/-- Scoped inhabited instance on `DualPair` backed by `oddDualPair`. -/
noncomputable scoped instance instInhabitedPair : Inhabited DualPair := ⟨oddDualPair⟩
private theorem star_I_mul_self : star Complex.I * Complex.I = 1 := by
  rw [RCLike.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
private theorem star_negI_mul_self : star (-Complex.I) * (-Complex.I) = 1 := by
  rw [star_neg, neg_mul_neg, star_I_mul_self]
/-- Closed ground verification for `oddDualPair`: admissibility and cocycle trivialization. -/
theorem oddDualPair_admissible : IsAdmissiblePair oddDualPair ∧ ‖kudlaSplit oddDualPair.posDim
    oddDualPair.negDim oddDualPair.splitDim oddDualPair.charExp oddDualPair.unitaryElem
    oddDualPair.splitElem‖ = 1 ∧ raoCocycle oddDualPair.posDim oddDualPair.negDim
    oddDualPair.splitDim oddDualPair.unitaryElem oddDualPair.splitElem oddDualPair.unitaryElem
    oddDualPair.splitElem = kudlaSplit oddDualPair.posDim oddDualPair.negDim oddDualPair.splitDim
    oddDualPair.charExp (oddDualPair.unitaryElem * oddDualPair.unitaryElem) (oddDualPair.splitElem
    * oddDualPair.splitElem) * (kudlaSplit oddDualPair.posDim oddDualPair.negDim
    oddDualPair.splitDim oddDualPair.charExp oddDualPair.unitaryElem oddDualPair.splitElem)⁻¹ *
    (kudlaSplit oddDualPair.posDim oddDualPair.negDim oddDualPair.splitDim oddDualPair.charExp
    oddDualPair.unitaryElem oddDualPair.splitElem)⁻¹ := by
  have hg := isIndefiniteUnitary_blockCompact (diag_pow_mem_unitary 3 Complex.I star_I_mul_self 1)
    (diag_pow_mem_unitary 2 (-Complex.I) star_negI_mul_self 1)
  have hh := (isSkewUnitary_cayleyCompact (diag_pow_mem_unitary 4 Complex.I star_I_mul_self 1)
    (diag_pow_mem_unitary 4 (-Complex.I) star_negI_mul_self 2)).1
  have hpar : Even (oddDualPair.charExp - ((oddDualPair.posDim : ℤ) + (oddDualPair.negDim : ℤ))) :=
    ⟨1, rfl⟩
  exact ⟨⟨by decide, hpar, hg, hh⟩, norm_kudlaSplit _ hg hh,
    kudlaSplit_trivializes_cocycle hg hg hh hh hpar⟩
/-- Standalone `IsAdmissiblePair` producer for `oddDualPair`. -/
theorem isAdmissible_oddPair : IsAdmissiblePair oddDualPair := oddDualPair_admissible.1
/-- Closed ground verification for `evenDualPair`: admissibility and cocycle trivialization. -/
theorem evenDualPair_admissible : IsAdmissiblePair evenDualPair ∧ ‖kudlaSplit evenDualPair.posDim
    evenDualPair.negDim evenDualPair.splitDim evenDualPair.charExp evenDualPair.unitaryElem
    evenDualPair.splitElem‖ = 1 ∧ raoCocycle evenDualPair.posDim evenDualPair.negDim
    evenDualPair.splitDim evenDualPair.unitaryElem evenDualPair.splitElem evenDualPair.unitaryElem
    evenDualPair.splitElem = kudlaSplit evenDualPair.posDim evenDualPair.negDim
    evenDualPair.splitDim evenDualPair.charExp (evenDualPair.unitaryElem *
    evenDualPair.unitaryElem) (evenDualPair.splitElem * evenDualPair.splitElem) * (kudlaSplit
    evenDualPair.posDim evenDualPair.negDim evenDualPair.splitDim evenDualPair.charExp
    evenDualPair.unitaryElem evenDualPair.splitElem)⁻¹ * (kudlaSplit evenDualPair.posDim
    evenDualPair.negDim evenDualPair.splitDim evenDualPair.charExp evenDualPair.unitaryElem
    evenDualPair.splitElem)⁻¹ := by
  have hg := isIndefiniteUnitary_blockCompact (diag_pow_mem_unitary 5 (-Complex.I)
    star_negI_mul_self 1) (diag_pow_mem_unitary 3 Complex.I star_I_mul_self 2)
  have hh := (isSkewUnitary_skewGram 2).mul (isSkewUnitary_cayleyCompact (diag_pow_mem_unitary 2
    Complex.I star_I_mul_self 1) (diag_pow_mem_unitary 2 (-Complex.I) star_negI_mul_self 2)).1
  have hpar : Even (evenDualPair.charExp - ((evenDualPair.posDim : ℤ) +
    (evenDualPair.negDim : ℤ))) := ⟨-6, rfl⟩
  exact ⟨⟨by decide, hpar, hg, hh⟩, norm_kudlaSplit _ hg hh,
    kudlaSplit_trivializes_cocycle hg hg hh hh hpar⟩
/-- Standalone `IsAdmissiblePair` producer for `evenDualPair`. -/
theorem isAdmissible_evenPair : IsAdmissiblePair evenDualPair := evenDualPair_admissible.1
/-- Pairwise distinctness of numerical invariants across both ground configurations. -/
theorem dualPairs_distinct_invariants : oddDualPair.posDim ≠ evenDualPair.posDim ∧
    oddDualPair.negDim ≠ evenDualPair.negDim ∧ oddDualPair.splitDim ≠ evenDualPair.splitDim ∧
    oddDualPair.charExp ≠ evenDualPair.charExp := by
  exact ⟨by decide, by decide, by decide, by decide⟩
/-- Opposite unitary Landherr signs across `oddDualPair` and `evenDualPair`. -/
theorem dualPairs_opposite_signs :
    landherrSign oddDualPair.negDim ≠ landherrSign evenDualPair.negDim := by
  unfold oddDualPair evenDualPair landherrSign
  decide
/-- **Sharpness counterexample 1**: at $(p, q) = (2, 1)$ ($m = 3$) and $\kappa = 0 \not\equiv 3
\pmod 2$, the conjugate-symplectic sign condition fails at $x = -1$. -/
theorem sharpness_parity_sign_failure : ¬ Even ((0 : ℤ) - ((2 : ℤ) + (1 : ℤ))) ∧ phaseChar 0 ((-1 :
    ℝ) : ℂ) ≠ quadNormSign (-1 : ℝ) ^ (2 + 1) := by
  refine ⟨by decide, ?_⟩
  rw [phaseChar_zero (by norm_num : ((-1 : ℝ) : ℂ) ≠ 0), quadNormSign_of_neg (by norm_num : (-1 :
    ℝ) < 0)]
  norm_num
/-- **Sharpness counterexample 2**: over $m = 3 \ge 2$ and $r = 2 \ge 2$, dropping parity at
$\kappa = 0$ breaks Theorem 3.1's cocycle splitting on $U(2, 2)$. -/
theorem sharpness_cocycle_split_failure : ∃ h₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ,
    IsSkewUnitary 2 h₀ ∧ raoCocycle 2 1 2 1 h₀ 1 h₀ ≠ kudlaSplit 2 1 2 0 (1 * 1) (h₀ * h₀) *
    (kudlaSplit 2 1 2 0 1 h₀)⁻¹ * (kudlaSplit 2 1 2 0 1 h₀)⁻¹ := by
  let u₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i : Fin 2 => (-1 : ℂ) ^ (i.val + 1)
  let h₀ := cayleyCompact 2 u₀ 1
  have hu₀ : u₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    diag_pow_mem_unitary 2 (-1 : ℂ) (by norm_num) 1
  have hh₀ : IsSkewUnitary 2 h₀ := (isSkewUnitary_cayleyCompact hu₀ (Submonoid.one_mem _)).1
  refine ⟨h₀, hh₀, ?_⟩
  have hdet_h₀ : h₀.det = -1 := by
    dsimp [h₀, u₀]
    rw [det_cayleyCompact, det_diagonal, Fin.prod_univ_two, det_one, mul_one]
    norm_num
  have hp_h₀ : phaseChar 1 h₀.det = -1 := by
    rw [hdet_h₀, phaseChar_of_norm_one 1 (by norm_num), zpow_one]
  intro heq
  rw [kudlaSplit_eq_raw 0 (1 * 1) (hh₀.mul hh₀).det_ne_zero, kudlaSplit_eq_raw 0 1 hh₀.det_ne_zero]
    at heq
  unfold raoCocycle at heq
  rw [circleCocycle_even_unitary 2 (isIndefiniteUnitary_one 2 1) (isIndefiniteUnitary_one 2 1),
    one_mul, Matrix.mul_one, det_one, one_pow, hp_h₀, circleCocycle_neg_one] at heq
  simp only [zpow_zero, one_mul, mul_one] at heq
  have hl_nz : (landherrSign 1 : ℂ) ^ bruhatRank (h₀ * h₀) *
      ((landherrSign 1 : ℂ) ^ bruhatRank h₀)⁻¹ *
      ((landherrSign 1 : ℂ) ^ bruhatRank h₀)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (landherr_pow_ne_zero 1 _)
      (inv_ne_zero (landherr_pow_ne_zero 1 _))) (inv_ne_zero (landherr_pow_ne_zero 1 _))
  have hcontra : (-1 : ℂ) ^ (2 + 1) = 1 :=
    mul_left_cancel₀ hl_nz (by linear_combination heq)
  norm_num at hcontra
/-- **Sharpness counterexample 3**: at $(p, q) = (2, 1)$ ($m = 3 \ge 2$) without an odd shift
($\kappa = 0$), $(p - q) + \kappa = 1$ is odd so no integer weight $w$ satisfies $2w = p - q$. -/
theorem sharpness_weight_nonintegrality : 2 ≤ (2 : ℕ) + 1 ∧ ¬ Even ((2 : ℤ) - (1 : ℤ) + 0) ∧ ∀ w :
    ℤ, 2 * w ≠ (2 : ℤ) - (1 : ℤ) := by
  refine ⟨by decide, by decide, fun w hw => ?_⟩
  omega
/-- **Sharpness counterexample 4**: at $(p, q) = (2, 2)$ ($m = 4 \ge 2$), the unitary Landherr
sign $(-1)^q = +1$ strictly disagrees with the orthogonal Hasse/Witt sign $(-1)^{q(q-1)/2} = -1$. -/
theorem sharpness_landherr_vs_orthog (he : Even ((2 : ℤ) * ((2 : ℤ) - 1))) : landherrSign 2 = 1 ∧
    (-1 : ℂ) ^ (((2 : ℤ) * ((2 : ℤ) - 1)) / 2) = -1 ∧ (landherrSign 2 : ℂ) ≠ (-1 : ℂ) ^ (((2 : ℤ) *
    ((2 : ℤ) - 1)) / 2) := by
  have hdiv : ((2 : ℤ) * ((2 : ℤ) - 1)) / 2 = 1 :=
    mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
      ((Int.two_mul_ediv_two_of_even he).trans (by norm_num))
  rw [hdiv, zpow_one]
  unfold landherrSign
  refine ⟨by decide, by norm_num, ?_⟩
  norm_num

end RepresentationTheory.RealReductive.UnitarySplittingSign
