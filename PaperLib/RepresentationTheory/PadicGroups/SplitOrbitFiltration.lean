module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Split Local Unitary Orbit Filtration and Siegel–Weil Section Surjectivity

At a non-Archimedean place $v$ splitting in a quadratic extension $E_v \simeq F_v \times F_v$ with
residue cardinality $q_v \ge 2$, the quasi-split unitary group $U(m, m)(F_v)$ identifies with
$\mathrm{GL}_{2m}(K)$ ($K = F_v$), its Siegel parabolic $P_m(F_v)$ identifies with the
block-upper-triangular subgroup $P_{m, m}(K)$, and $U(V_n)(F_v) \simeq \mathrm{GL}_n(K)$ acts on
the polarization $M_{n, m}(K) \times M_{m, n}(K)$ via $g \cdot (X, Y) = (g X, Y g^{-1})$.

1. **Siegel $(m, m)$-parabolic group and Levi modulus**: `SplitSiegelBlock`, group instances,
   injective homomorphism `splitSiegelMat`, determinant factorization, and `splitLeviModulus`.
2. **Mackey–Bruhat double-coset filtration and $q$-Grassmannian ratios**: lower-left rank
   `splitBruhatRank`, involutive Weyl representatives `bruhatWeylRep` ($0 \le r \le m$), Big-Cell
   factorization, filtration submodules `bruhatCellStep`, and orbital ratios `bruhatOrbitRatio`.
3. **Split Weil moment pairing and normalizing Euler factors**: `splitMomentMap`, cyclic trace
   pairing `splitTracePair`, `SplitMomentPair`, critical point `splitCriticalExp`, normalizing
   factor `splitNormFactor`, and Gindikin–Karpelevich transition ratio `bruhatTransRatio`.
4. **Kudla–Sweet Theorem 1.3 (stable surjectivity and subcritical socle filtration)**: explicit
   block lifts proving surjectivity of `splitCellEval` ($m \le n$) and `splitSectionEval`
   ($2m \le n$), and exact determinantal rank identification of `splitBruhatSocle` ($1 \le n < 2m$).
5. **Ground verifications and sharpness counterexamples**: non-commuting Siegel blocks over
   $\mathbb{Q}$, moment pairs, $I_2 \notin \mathrm{Im}(\mu)$ at $n = 1 < m = 2$, intermediate
   separation at $n = 3 < 2m = 4$, Bruhat poles at $2s + m - j = 0$, and $q = 1$ Euler vanishing.

## References

* S. S. Kudla and W. J. Sweet Jr. (1997), *Degenerate principal series representations for
  U(n, n)*, Israel J. Math. 98, 253–306, Section 3 and Theorem 1.3.
* R. Gustafson (1981), *The degenerate principal series for Sp(2n)*, Mem. Amer. Math. Soc. 248.
* S. Yamana (2014), *L-functions and theta correspondence for classical groups*, Invent. Math.
  196, 651–732, Proposition 2.4 and Lemma 3.1.
-/

@[expose] public section

noncomputable section

namespace RepresentationTheory.PadicGroups.SplitOrbitFiltration

/-! ### 1. Siegel `(m, m)`-Parabolic Group, Block Embedding, and Levi Modulus -/

/-- Concrete Siegel `(m, m)`-parabolic element over `K` with invertible Levi blocks
`upperLeft, lowerRight ∈ GL_m(K)` and unipotent radical block `upperRight ∈ M_{m, m}(K)`. -/
structure SplitSiegelBlock (m : ℕ) (K : Type*) [Semiring K] where
  /-- Upper-left `m × m` invertible Levi block `A ∈ GL_m(K)`. -/
  upperLeft : Matrix.GeneralLinearGroup (Fin m) K
  /-- Upper-right `m × m` unipotent radical block `B ∈ M_{m, m}(K)`. -/
  upperRight : Matrix (Fin m) (Fin m) K
  /-- Lower-right `m × m` invertible Levi block `D ∈ GL_m(K)`. -/
  lowerRight : Matrix.GeneralLinearGroup (Fin m) K

/-- Componentwise extensionality for `SplitSiegelBlock`. -/
@[scoped ext]
theorem splitSiegelBlock_ext {m : ℕ} {K : Type*} [Semiring K] {P Q : SplitSiegelBlock m K}
    (hA : P.upperLeft = Q.upperLeft) (hB : P.upperRight = Q.upperRight)
    (hD : P.lowerRight = Q.lowerRight) : P = Q := by
  cases P
  cases Q
  subst hA
  subst hB
  subst hD
  rfl

/-- Identity element `I_{2m}` of the Siegel `(m, m)`-parabolic group. -/
scoped instance instOneSiegel {m : ℕ} {K : Type*} [Semiring K] :
    One (SplitSiegelBlock m K) where
  one := ⟨1, 0, 1⟩

/-- Block-upper-triangular multiplication `(A, B, D) * (A', B', D') = (A A', A B' + B D', D D')`. -/
scoped instance instMulSiegel {m : ℕ} {K : Type*} [Semiring K] :
    Mul (SplitSiegelBlock m K) where
  mul P Q := ⟨P.upperLeft * Q.upperLeft,
    P.upperLeft.val * Q.upperRight + P.upperRight * Q.lowerRight.val,
    P.lowerRight * Q.lowerRight⟩

/-- Explicit block-upper-triangular inverse `(A⁻¹, -A⁻¹ B D⁻¹, D⁻¹)` on `SplitSiegelBlock`. -/
scoped instance instInvSiegel {m : ℕ} {K : Type*} [Ring K] :
    Inv (SplitSiegelBlock m K) where
  inv P := ⟨P.upperLeft⁻¹, -(P.upperLeft⁻¹.val * P.upperRight * P.lowerRight⁻¹.val),
    P.lowerRight⁻¹⟩

/-- Group structure on `SplitSiegelBlock m K` induced by block-upper-triangular multiplication. -/
scoped instance instGroupSiegel {m : ℕ} {K : Type*} [Ring K] :
    Group (SplitSiegelBlock m K) where
  mul_assoc P Q R := by
    apply splitSiegelBlock_ext (mul_assoc P.upperLeft Q.upperLeft R.upperLeft) _
      (mul_assoc P.lowerRight Q.lowerRight R.lowerRight)
    change (P.upperLeft.val * Q.upperLeft.val) * R.upperRight +
        (P.upperLeft.val * Q.upperRight + P.upperRight * Q.lowerRight.val) * R.lowerRight.val =
      P.upperLeft.val * (Q.upperLeft.val * R.upperRight + Q.upperRight * R.lowerRight.val) +
        P.upperRight * (Q.lowerRight.val * R.lowerRight.val)
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      add_assoc]
  one_mul P := by
    apply splitSiegelBlock_ext (one_mul P.upperLeft) _ (one_mul P.lowerRight)
    change (1 : Matrix (Fin m) (Fin m) K) * P.upperRight + 0 * P.lowerRight.val = P.upperRight
    rw [Matrix.one_mul, Matrix.zero_mul, add_zero]
  mul_one P := by
    apply splitSiegelBlock_ext (mul_one P.upperLeft) _ (mul_one P.lowerRight)
    change P.upperLeft.val * 0 + P.upperRight * (1 : Matrix (Fin m) (Fin m) K) = P.upperRight
    rw [Matrix.mul_zero, Matrix.mul_one, zero_add]
  inv_mul_cancel P := by
    apply splitSiegelBlock_ext (inv_mul_cancel P.upperLeft) _ (inv_mul_cancel P.lowerRight)
    change P.upperLeft⁻¹.val * P.upperRight +
        -(P.upperLeft⁻¹.val * P.upperRight * P.lowerRight⁻¹.val) * P.lowerRight.val = 0
    rw [Matrix.neg_mul, Matrix.mul_assoc (P.upperLeft⁻¹.val * P.upperRight),
      Units.inv_mul, Matrix.mul_one, add_neg_cancel]

/-- Canonical `(2m) × (2m)` block-upper-triangular matrix `Matrix.fromBlocks A B 0 D`. -/
def splitSiegelMat {m : ℕ} {K : Type*} [Semiring K] (P : SplitSiegelBlock m K) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  Matrix.fromBlocks P.upperLeft.val P.upperRight 0 P.lowerRight.val

/-- The identity of `SplitSiegelBlock` maps to the `(2m) × (2m)` identity matrix. -/
@[scoped simp]
theorem splitSiegelMat_one (m : ℕ) (K : Type*) [Semiring K] :
    splitSiegelMat (1 : SplitSiegelBlock m K) = 1 := by
  change Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) K) 0 0 1 = 1
  exact Matrix.fromBlocks_one

/-- Block realization `splitSiegelMat` preserves Siegel parabolic multiplication. -/
@[scoped simp]
theorem splitSiegelMat_mul {m : ℕ} {K : Type*} [Semiring K] (P Q : SplitSiegelBlock m K) :
    splitSiegelMat (P * Q) = splitSiegelMat P * splitSiegelMat Q := by
  unfold splitSiegelMat
  rw [Matrix.fromBlocks_multiply]
  congr 1
  · change (P.upperLeft * Q.upperLeft).val = P.upperLeft.val * Q.upperLeft.val + P.upperRight * 0
    rw [Matrix.mul_zero, add_zero, Units.val_mul]
  · rw [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  · change (P.lowerRight * Q.lowerRight).val =
        0 * Q.upperRight + P.lowerRight.val * Q.lowerRight.val
    rw [Matrix.zero_mul, zero_add, Units.val_mul]

/-- Two-sided matrix inverse identities for `splitSiegelMat P⁻¹` and `splitSiegelMat P`. -/
theorem splitSiegelMat_inv_cancel {m : ℕ} {K : Type*} [Ring K] (P : SplitSiegelBlock m K) :
    splitSiegelMat P⁻¹ * splitSiegelMat P = 1 ∧ splitSiegelMat P * splitSiegelMat P⁻¹ = 1 := by
  constructor
  · rw [← splitSiegelMat_mul, inv_mul_cancel, splitSiegelMat_one]
  · rw [← splitSiegelMat_mul, mul_inv_cancel, splitSiegelMat_one]

/-- Injectivity of the block-matrix embedding `splitSiegelMat`. -/
theorem splitSiegelMat_injective (m : ℕ) (K : Type*) [Semiring K] :
    Function.Injective (splitSiegelMat (m := m) (K := K)) := by
  intro P Q hPQ
  apply splitSiegelBlock_ext
  · apply Units.ext
    ext i j
    simpa [splitSiegelMat] using congr_fun (congr_fun hPQ (Sum.inl i)) (Sum.inl j)
  · ext i j
    simpa [splitSiegelMat] using congr_fun (congr_fun hPQ (Sum.inl i)) (Sum.inr j)
  · apply Units.ext
    ext i j
    simpa [splitSiegelMat] using congr_fun (congr_fun hPQ (Sum.inr i)) (Sum.inr j)

/-- Determinant of a Siegel parabolic block matrix factors as `det(A) * det(D)`. -/
theorem splitSiegelMat_det {m : ℕ} {K : Type*} [CommRing K] (P : SplitSiegelBlock m K) :
    (splitSiegelMat P).det = P.upperLeft.val.det * P.lowerRight.val.det :=
  Matrix.det_fromBlocks_zero₂₁ P.upperLeft.val P.upperRight P.lowerRight.val

/-- Every Siegel parabolic matrix has invertible determinant in `K`. -/
theorem isUnit_splitSiegelMat_det {m : ℕ} {K : Type*} [CommRing K] (P : SplitSiegelBlock m K) :
    IsUnit (splitSiegelMat P).det := by
  rw [splitSiegelMat_det]
  exact IsUnit.mul ((Matrix.isUnit_iff_isUnit_det _).mp P.upperLeft.isUnit)
    ((Matrix.isUnit_iff_isUnit_det _).mp P.lowerRight.isUnit)

/-- Image characterization of `splitSiegelMat` as block matrices `fromBlocks A B 0 D` with
`IsUnit A.det` and `IsUnit D.det`. -/
theorem mem_range_splitSiegelMat_iff {m : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) :
    M ∈ Set.range (splitSiegelMat (m := m) (K := K)) ↔
      ∃ (A B D : Matrix (Fin m) (Fin m) K),
        IsUnit A.det ∧ IsUnit D.det ∧ M = Matrix.fromBlocks A B 0 D := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P.upperLeft.val, P.upperRight, P.lowerRight.val,
      (Matrix.isUnit_iff_isUnit_det _).mp P.upperLeft.isUnit,
      (Matrix.isUnit_iff_isUnit_det _).mp P.lowerRight.isUnit, rfl⟩
  · rintro ⟨A, B, D, hA, hD, rfl⟩
    exact ⟨⟨Matrix.nonsingInvUnit A hA, B, Matrix.nonsingInvUnit D hD⟩, rfl⟩

/-- Diagonal unit constructor in `GL_m(K)` from a tuple of units `d : Fin m → Kˣ`. -/
def splitDiagUnit {m : ℕ} {K : Type*} [Semiring K] (d : Fin m → Kˣ) :
    Matrix.GeneralLinearGroup (Fin m) K where
  val := Matrix.diagonal (fun i => (d i).val)
  inv := Matrix.diagonal (fun i => (d i).inv)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, show (fun i => (d i).val * (d i).inv) = fun _ => 1 from
      funext (fun i => (d i).val_inv), Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, show (fun i => (d i).inv * (d i).val) = fun _ => 1 from
      funext (fun i => (d i).inv_val), Matrix.diagonal_one]

/-- Determinant of `splitDiagUnit d` equals `∏ i, (d i).val`. -/
theorem splitDiagUnit_det {m : ℕ} {K : Type*} [CommRing K] (d : Fin m → Kˣ) :
    (splitDiagUnit d).val.det = ∏ i : Fin m, (d i).val :=
  Matrix.det_diagonal

/-- Unramified split Siegel Levi character factor `q ^ (-s * vDet)` at residue base `q > 1`. -/
def splitLeviModulus (q s vDet : ℝ) : ℝ := q ^ (-s * vDet)

/-- At zero determinant valuation `vDet = 0`, the Levi modulus equals `1`. -/
@[scoped simp]
theorem splitLeviModulus_zero_val (q s : ℝ) : splitLeviModulus q s 0 = 1 := by
  unfold splitLeviModulus
  rw [mul_zero, Real.rpow_zero]

/-- Strict positivity, valuation multiplicativity, and inversion of `splitLeviModulus` (`1 < q`). -/
theorem splitLeviModulus_laws {q : ℝ} (hq : 1 < q) (s v₁ v₂ : ℝ) :
    0 < splitLeviModulus q s v₁ ∧
      splitLeviModulus q s (v₁ + v₂) = splitLeviModulus q s v₁ * splitLeviModulus q s v₂ ∧
      splitLeviModulus q s (-v₁) = (splitLeviModulus q s v₁)⁻¹ := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  refine ⟨Real.rpow_pos_of_pos hq0 (-s * v₁), ?_, ?_⟩
  · unfold splitLeviModulus
    rw [mul_add, Real.rpow_add hq0]
  · unfold splitLeviModulus
    rw [mul_neg, Real.rpow_neg (le_of_lt hq0)]

/-! ### 2. Mackey–Bruhat Double Cosets, Weyl Involutions, and `q`-Grassmannian Ratios -/

/-- Extraction of the lower-left `m × m` block `C` from a `(2m) × (2m)` block matrix. -/
def splitLowerLeft {m : ℕ} {K : Type*} (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of (fun i j => M (Sum.inr i) (Sum.inl j))

/-- Extracting `splitLowerLeft` from `Matrix.fromBlocks A B C D` recovers `C`. -/
@[scoped simp]
theorem splitLowerLeft_fromBlocks {m : ℕ} {K : Type*} (A B C D : Matrix (Fin m) (Fin m) K) :
    splitLowerLeft (Matrix.fromBlocks A B C D) = C := rfl

/-- Every Siegel parabolic matrix has vanishing lower-left block. -/
@[scoped simp]
theorem splitLowerLeft_siegelMat {m : ℕ} {K : Type*} [Semiring K] (P : SplitSiegelBlock m K) :
    splitLowerLeft (splitSiegelMat P) = 0 := rfl

/-- Under two-sided Siegel parabolic multiplication, `splitLowerLeft` transforms as `D_P C A_Q`. -/
theorem splitLowerLeft_siegel_conj {m : ℕ} {K : Type*} [Semiring K]
    (P Q : SplitSiegelBlock m K) (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) :
    splitLowerLeft (splitSiegelMat P * M * splitSiegelMat Q) =
      P.lowerRight.val * splitLowerLeft M * Q.upperLeft.val := by
  have hM : M = Matrix.fromBlocks
      (Matrix.of (fun i j => M (Sum.inl i) (Sum.inl j)))
      (Matrix.of (fun i j => M (Sum.inl i) (Sum.inr j)))
      (splitLowerLeft M)
      (Matrix.of (fun i j => M (Sum.inr i) (Sum.inr j))) := by
    ext u v
    cases u with
    | inl _ =>
      cases v with
      | inl _ => rfl
      | inr _ => rfl
    | inr _ =>
      cases v with
      | inl _ => rfl
      | inr _ => rfl
  conv_lhs => rw [hM]
  unfold splitSiegelMat
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, splitLowerLeft_fromBlocks,
    Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]

/-- Mackey–Bruhat double-coset rank invariant: the column-space rank of `splitLowerLeft M`. -/
def splitBruhatRank {m : ℕ} {K : Type*} [CommSemiring K]
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) : ℕ :=
  (splitLowerLeft M).rank

/-- Upper bound `splitBruhatRank M ≤ m` over any nontrivial commutative ring. -/
theorem splitBruhatRank_le {m : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) : splitBruhatRank M ≤ m :=
  Matrix.rank_le_width (splitLowerLeft M)

/-- Two-sided Siegel parabolic invariance of `splitBruhatRank` on double cosets of `GL_{2m}(K)`. -/
theorem splitBruhatRank_siegel_inv {m : ℕ} {K : Type*} [CommRing K]
    (P Q : SplitSiegelBlock m K) (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) :
    splitBruhatRank (splitSiegelMat P * M * splitSiegelMat Q) = splitBruhatRank M := by
  unfold splitBruhatRank
  rw [splitLowerLeft_siegel_conj]
  have hQ : IsUnit Q.upperLeft.val.det := (Matrix.isUnit_iff_isUnit_det _).mp Q.upperLeft.isUnit
  have hP : IsUnit P.lowerRight.val.det := (Matrix.isUnit_iff_isUnit_det _).mp P.lowerRight.isUnit
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Q.upperLeft.val _ hQ]
  exact Matrix.rank_mul_eq_right_of_isUnit_det P.lowerRight.val (splitLowerLeft M) hP

/-- Diagonal coordinate projector `J_r` onto the first `r` coordinates of `Fin m`. -/
def splitRankProj (m : ℕ) (K : Type*) [Zero K] [One K] (r : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.diagonal (fun i : Fin m => if i.1 < r then 1 else 0)

/-- Idempotence `J_r * J_r = J_r` of the diagonal rank projector `splitRankProj`. -/
theorem splitRankProj_idem (m : ℕ) (K : Type*) [Semiring K] (r : ℕ) :
    splitRankProj m K r * splitRankProj m K r = splitRankProj m K r := by
  unfold splitRankProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases hi : i.1 < r
  · simp [hi]
  · simp [hi]

/-- Over any nontrivial commutative ring, `splitRankProj m K r` has exact rank `r` for `r ≤ m`. -/
theorem splitRankProj_rank {m r : ℕ} (K : Type*) [CommRing K] [Nontrivial K] (hr : r ≤ m) :
    (splitRankProj m K r).rank = r := by
  unfold Matrix.rank
  let e : LinearMap.range (splitRankProj m K r).mulVecLin ≃ₗ[K] (Fin r → K) :=
    { toFun := fun y j => y.1 (Fin.castLE hr j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w =>
        ⟨fun i => if hi : i.1 < r then w ⟨i.1, hi⟩ else 0,
          ⟨fun i => if hi : i.1 < r then w ⟨i.1, hi⟩ else 0, by
            ext i
            rw [Matrix.mulVecLin_apply, splitRankProj, Matrix.mulVec_diagonal]
            by_cases hi : i.1 < r
            · simp [hi]
            · simp [hi]⟩⟩
      left_inv := fun y => by
        rcases y with ⟨v, x, rfl⟩
        apply Subtype.ext
        ext i
        have hx : (splitRankProj m K r).mulVecLin x i = if i.1 < r then x i else 0 := by
          rw [Matrix.mulVecLin_apply, splitRankProj, Matrix.mulVec_diagonal]
          by_cases hi : i.1 < r
          · simp [hi]
          · simp [hi]
        by_cases hi : i.1 < r
        · simp only [hi, ↓reduceDIte]
          rw [show Fin.castLE hr ⟨i.1, hi⟩ = i from Fin.ext rfl]
        · simp only [hi, ↓reduceDIte]
          rw [hx]
          simp [hi]
      right_inv := fun w => by
        ext j
        have hj : (Fin.castLE hr j).1 < r := j.2
        simp only [hj, ↓reduceDIte]
        rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Involutive Bruhat Weyl representative `w_r = fromBlocks (I - J_r) J_r J_r (I - J_r)`. -/
def bruhatWeylRep (m : ℕ) (K : Type*) [Ring K] (r : ℕ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  Matrix.fromBlocks (1 - splitRankProj m K r) (splitRankProj m K r)
    (splitRankProj m K r) (1 - splitRankProj m K r)

/-- At `r = 0`, `bruhatWeylRep m K 0` is the `(2m) × (2m)` identity matrix. -/
@[scoped simp]
theorem bruhatWeylRep_zero (m : ℕ) (K : Type*) [Ring K] : bruhatWeylRep m K 0 = 1 := by
  have hJ : splitRankProj m K 0 = 0 := by
    unfold splitRankProj
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  unfold bruhatWeylRep
  rw [hJ, sub_zero, Matrix.fromBlocks_one]

/-- At `r = m`, `bruhatWeylRep m K m` is the longest Siegel Weyl swap `fromBlocks 0 1 1 0`. -/
theorem bruhatWeylRep_top (m : ℕ) (K : Type*) [Ring K] :
    bruhatWeylRep m K m = Matrix.fromBlocks 0 1 1 0 := by
  have hJ : splitRankProj m K m = 1 := by
    unfold splitRankProj
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  unfold bruhatWeylRep
  rw [hJ, sub_self]

/-- Every Bruhat Weyl representative `bruhatWeylRep m K r` is an involution (`w_r^2 = 1`). -/
theorem bruhatWeylRep_sq_eq_one (m : ℕ) (K : Type*) [Ring K] (r : ℕ) :
    bruhatWeylRep m K r * bruhatWeylRep m K r = 1 := by
  unfold bruhatWeylRep
  rw [Matrix.fromBlocks_multiply]
  set J := splitRankProj m K r
  have hJJ : J * J = J := splitRankProj_idem m K r
  have h1 : (1 - J) * J = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hJJ, sub_self]
  have h2 : J * (1 - J) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hJJ, sub_self]
  have h3 : (1 - J) * (1 - J) + J * J = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, h2, sub_zero, hJJ, sub_add_cancel]
  rw [h3, show (1 - J) * J + J * (1 - J) = 0 by rw [h1, h2, add_zero],
    show J * (1 - J) + (1 - J) * J = 0 by rw [h2, h1, add_zero],
    show J * J + (1 - J) * (1 - J) = 1 by rw [add_comm, h3], Matrix.fromBlocks_one]

/-- Invertibility of determinant and full ambient rank `2 * m` for `bruhatWeylRep m K r`. -/
theorem bruhatWeylRep_det_and_rank (m : ℕ) (K : Type*) [CommRing K] [Nontrivial K] (r : ℕ) :
    IsUnit (bruhatWeylRep m K r).det ∧ (bruhatWeylRep m K r).rank = 2 * m := by
  constructor
  · refine IsUnit.of_mul_eq_one (bruhatWeylRep m K r).det ?_
    rw [← Matrix.det_mul, bruhatWeylRep_sq_eq_one, Matrix.det_one]
  · have hu : IsUnit (bruhatWeylRep m K r) :=
      IsUnit.of_mul_eq_one (bruhatWeylRep m K r) (bruhatWeylRep_sq_eq_one m K r)
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- The lower-left Bruhat rank of `bruhatWeylRep m K r` equals `r` for every `r ≤ m`. -/
theorem splitBruhatRank_weylRep {m r : ℕ} (K : Type*) [CommRing K] [Nontrivial K] (hr : r ≤ m) :
    splitBruhatRank (bruhatWeylRep m K r) = r :=
  splitRankProj_rank K hr

/-- Distinct Bruhat ranks `r₁, r₂ ≤ m` yield disjoint `P_{m, m}`-double cosets. -/
theorem bruhat_double_coset_disjoint {m r₁ r₂ : ℕ} (K : Type*) [CommRing K] [Nontrivial K]
    (hr₁ : r₁ ≤ m) (hr₂ : r₂ ≤ m) :
    (∃ P Q : SplitSiegelBlock m K,
      splitSiegelMat P * bruhatWeylRep m K r₁ * splitSiegelMat Q = bruhatWeylRep m K r₂) ↔
      r₁ = r₂ := by
  constructor
  · rintro ⟨P, Q, hPQ⟩
    have hrank := congr_arg splitBruhatRank hPQ
    rw [splitBruhatRank_siegel_inv, splitBruhatRank_weylRep K hr₁,
      splitBruhatRank_weylRep K hr₂] at hrank
    exact hrank
  · rintro rfl
    refine ⟨1, 1, ?_⟩
    rw [splitSiegelMat_one, Matrix.one_mul, Matrix.mul_one]

/-- Exact cardinality `m + 1` of the Bruhat double-coset rank index set `{0, ..., m}`. -/
theorem bruhat_orbit_fin_card (m : ℕ) :
    Fintype.card {r : Fin (m + 1) // (r : ℕ) ≤ m} = m + 1 := by
  rw [Fintype.card_congr
    { toFun := fun x => x.1
      invFun := fun r => ⟨r, Nat.le_of_lt_succ r.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }, Fintype.card_fin]

/-- Constructive Big-Cell Bruhat factorization: every invertible `(2m) × (2m)` block matrix
`Matrix.fromBlocks A B C D` with `IsUnit C.det` lies in `P_{m, m} * w_m * P_{m, m}`. -/
theorem bruhat_big_cell_decomp {m : ℕ} {K : Type*} [CommRing K]
    (A B C D : Matrix (Fin m) (Fin m) K)
    (hG : IsUnit (Matrix.fromBlocks A B C D).det) (hC : IsUnit C.det) :
    ∃ P Q : SplitSiegelBlock m K,
      Matrix.fromBlocks A B C D =
        splitSiegelMat P * bruhatWeylRep m K m * splitSiegelMat Q := by
  let B₂ : Matrix (Fin m) (Fin m) K := C⁻¹ * D
  let A₁ : Matrix (Fin m) (Fin m) K := B - A * B₂
  let Qmat : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := Matrix.fromBlocks 1 B₂ 0 1
  have hfac : Matrix.fromBlocks A B C D =
      Matrix.fromBlocks A₁ A 0 C * bruhatWeylRep m K m * Qmat := by
    dsimp [Qmat]
    rw [bruhatWeylRep_top, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    congr 1
    · exact (add_sub_cancel (A * B₂) B).symm
    · symm
      calc
        C * B₂ = (C * C⁻¹) * D := (Matrix.mul_assoc C C⁻¹ D).symm
        _ = 1 * D := by rw [Matrix.mul_nonsing_inv C hC]
        _ = D := Matrix.one_mul D
  have hdet : (Matrix.fromBlocks A B C D).det =
      A₁.det * (C.det * ((bruhatWeylRep m K m).det * Qmat.det)) := by
    conv_lhs => rw [hfac]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, mul_assoc, mul_assoc]
  have hA₁ : IsUnit A₁.det := isUnit_of_mul_isUnit_left (hdet ▸ hG)
  exact ⟨⟨Matrix.nonsingInvUnit A₁ hA₁, A, Matrix.nonsingInvUnit C hC⟩, ⟨1, B₂, 1⟩, hfac⟩

/-- The `r`-th step of the `(m + 1)`-term Bruhat closure filtration on formal sections over
`M_{2m, 2m}(K)`, supported on `{M | splitBruhatRank M ≤ r}`. -/
def bruhatCellStep (m : ℕ) (K : Type*) [CommRing K] (r : ℕ) :
    Submodule K (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K →₀ K) :=
  Finsupp.supported K K {M | splitBruhatRank M ≤ r}

/-- Monotonicity of `bruhatCellStep` under the Bruhat closure order `r ≤ r'`. -/
theorem bruhatCellStep_mono {m r r' : ℕ} (K : Type*) [CommRing K] (hrr : r ≤ r') :
    bruhatCellStep m K r ≤ bruhatCellStep m K r' :=
  Finsupp.supported_mono (fun _ hM => le_trans hM hrr)

/-- Strict growth `bruhatCellStep m K r < bruhatCellStep m K (r + 1)` for `r + 1 ≤ m`. -/
theorem bruhatCellStep_strict_lt {m r : ℕ} (K : Type*) [CommRing K] [Nontrivial K]
    (hr : r + 1 ≤ m) : bruhatCellStep m K r < bruhatCellStep m K (r + 1) := by
  refine lt_of_le_not_ge (bruhatCellStep_mono K (Nat.le_succ r)) (fun hge => ?_)
  have hmem : Finsupp.single (bruhatWeylRep m K (r + 1)) (1 : K) ∈
      bruhatCellStep m K (r + 1) := by
    rw [bruhatCellStep, Finsupp.mem_supported]
    intro M hM
    have hMeq : M = bruhatWeylRep m K (r + 1) := by
      by_contra hne
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hM
      exact hM rfl
    rw [hMeq]
    change splitBruhatRank (bruhatWeylRep m K (r + 1)) ≤ r + 1
    rw [splitBruhatRank_weylRep K hr]
  have hle := (Finsupp.mem_supported K _).mp (hge hmem)
  have hin : bruhatWeylRep m K (r + 1) ∈
      (Finsupp.single (bruhatWeylRep m K (r + 1)) (1 : K)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero
  have hbad : splitBruhatRank (bruhatWeylRep m K (r + 1)) ≤ r := hle hin
  rw [splitBruhatRank_weylRep K hr] at hbad
  omega

/-- Exhaustiveness of the Bruhat filtration at top rank `r = m`: `bruhatCellStep m K m = ⊤`. -/
theorem bruhatCellStep_top (m : ℕ) (K : Type*) [CommRing K] [Nontrivial K] :
    bruhatCellStep m K m = ⊤ := by
  have huniv : {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K | splitBruhatRank M ≤ m} =
      Set.univ := Set.eq_univ_of_forall splitBruhatRank_le
  rw [bruhatCellStep, huniv, Finsupp.supported_univ]

/-- Two-sided Siegel parabolic invariance of every Bruhat filtration step `bruhatCellStep m K r`. -/
theorem bruhatCellStep_siegel_inv {m r : ℕ} {K : Type*} [CommRing K]
    (P Q : SplitSiegelBlock m K) {f : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K →₀ K}
    (hf : f ∈ bruhatCellStep m K r) :
    Finsupp.lmapDomain K K (fun M => splitSiegelMat P * M * splitSiegelMat Q) f ∈
      bruhatCellStep m K r := by
  have hmap : Submodule.map
      (Finsupp.lmapDomain K K (fun M => splitSiegelMat P * M * splitSiegelMat Q))
      (bruhatCellStep m K r) ≤ bruhatCellStep m K r := by
    unfold bruhatCellStep
    rw [Finsupp.lmapDomain_supported]
    apply Finsupp.supported_mono
    rintro _ ⟨M, hM, rfl⟩
    change splitBruhatRank (splitSiegelMat P * M * splitSiegelMat Q) ≤ r
    rw [splitBruhatRank_siegel_inv]
    exact hM
  exact hmap (Submodule.mem_map_of_mem hf)

/-- Adjacent `q`-Grassmannian Bruhat orbital cell ratio
`q^{2r+1} ((q^{m-r} - 1)/(q^{r+1} - 1))^2` for residue cardinality `qv`. -/
def bruhatOrbitRatio (m r qv : ℕ) : ℝ :=
  (qv : ℝ) ^ (2 * r + 1) *
    (((qv : ℝ) ^ ((m : ℝ) - (r : ℝ)) - 1) / ((qv : ℝ) ^ (r + 1) - 1)) ^ 2

/-- Guarded natural-power formula for `bruhatOrbitRatio` whenever `r ≤ m` and `2 ≤ qv`. -/
theorem bruhatOrbitRatio_eq_nat_pow {m r qv : ℕ} (hr : r ≤ m) (hq : 2 ≤ qv) :
    bruhatOrbitRatio m r qv =
      (qv : ℝ) ^ (2 * r + 1) *
        (((qv : ℝ) ^ (m - r) - 1) / ((qv : ℝ) ^ (r + 1) - 1)) ^ 2 := by
  unfold bruhatOrbitRatio
  have : (2 : ℝ) ≤ (qv : ℝ) := Nat.ofNat_le_cast.mpr hq
  rw [(Nat.cast_sub hr).symm, Real.rpow_natCast]

/-- Strict positivity of `bruhatOrbitRatio` across every step `r + 1 ≤ m` for `2 ≤ qv`. -/
theorem bruhatOrbitRatio_pos {m r qv : ℕ} (hr : r + 1 ≤ m) (hq : 2 ≤ qv) :
    0 < bruhatOrbitRatio m r qv := by
  rw [bruhatOrbitRatio_eq_nat_pow (Nat.le_of_succ_le hr) hq]
  have hq2 : (2 : ℝ) ≤ (qv : ℝ) := Nat.ofNat_le_cast.mpr hq
  apply mul_pos (pow_pos (by linarith) (2 * r + 1))
  apply sq_pos_of_pos
  apply div_pos
  · have hpow : (qv : ℝ) ^ 1 ≤ (qv : ℝ) ^ (m - r) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith [pow_one (qv : ℝ)]
  · have hpow : (qv : ℝ) ^ 1 ≤ (qv : ℝ) ^ (r + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.succ_pos r)
    linarith [pow_one (qv : ℝ)]

/-! ### 3. Split Weil Moment Pairing, Critical Exponent, and Normalizing `b`-Factors -/

/-- Concrete split local Weil bilinear moment map `(X, Y) ↦ Y * X` on
`M_{n, m}(K) × M_{m, n}(K)`. -/
def splitMomentMap {n m : ℕ} {K : Type*} [Mul K] [AddCommMonoid K]
    (X : Matrix (Fin n) (Fin m) K) (Y : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin m) K :=
  Y * X

/-- Left-zero vanishing of `splitMomentMap`. -/
@[scoped simp]
theorem splitMomentMap_zero_left {n m : ℕ} {K : Type*} [Semiring K]
    (Y : Matrix (Fin m) (Fin n) K) : splitMomentMap (0 : Matrix (Fin n) (Fin m) K) Y = 0 :=
  Matrix.mul_zero Y

/-- Right-zero vanishing of `splitMomentMap`. -/
@[scoped simp]
theorem splitMomentMap_zero_right {n m : ℕ} {K : Type*} [Semiring K]
    (X : Matrix (Fin n) (Fin m) K) : splitMomentMap X (0 : Matrix (Fin m) (Fin n) K) = 0 :=
  Matrix.zero_mul X

/-- Bilinear additivity of `splitMomentMap` in both matrix arguments. -/
theorem splitMomentMap_bilinear {n m : ℕ} {K : Type*} [Semiring K]
    (X₁ X₂ : Matrix (Fin n) (Fin m) K) (Y₁ Y₂ : Matrix (Fin m) (Fin n) K) :
    splitMomentMap (X₁ + X₂) Y₁ = splitMomentMap X₁ Y₁ + splitMomentMap X₂ Y₁ ∧
      splitMomentMap X₁ (Y₁ + Y₂) = splitMomentMap X₁ Y₁ + splitMomentMap X₁ Y₂ :=
  ⟨Matrix.mul_add Y₁ X₁ X₂, Matrix.add_mul Y₁ Y₂ X₁⟩

/-- Exact `GL_n(K)`-invariance `splitMomentMap (g * X) (Y * g⁻¹) = splitMomentMap X Y` whenever
`IsUnit g.det`. -/
theorem splitMomentMap_gl_inv {n m : ℕ} {K : Type*} [CommRing K]
    (g : Matrix (Fin n) (Fin n) K) (hg : IsUnit g.det)
    (X : Matrix (Fin n) (Fin m) K) (Y : Matrix (Fin m) (Fin n) K) :
    splitMomentMap (g * X) (Y * g⁻¹) = splitMomentMap X Y := by
  unfold splitMomentMap
  calc
    (Y * g⁻¹) * (g * X) = Y * (g⁻¹ * g) * X := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = Y * (1 : Matrix (Fin n) (Fin n) K) * X := by rw [Matrix.nonsing_inv_mul g hg]
    _ = Y * X := by rw [Matrix.mul_one]

/-- Unipotent Fourier trace pairing `tr(B * (Y * X))` on `M_{m, m}(K)`. -/
def splitTracePair {n m : ℕ} {K : Type*} [CommSemiring K] (B : Matrix (Fin m) (Fin m) K)
    (X : Matrix (Fin n) (Fin m) K) (Y : Matrix (Fin m) (Fin n) K) : K :=
  Matrix.trace (B * splitMomentMap X Y)

/-- Dual `GL_n(K)`-invariance and cyclic trace symmetry `tr(X * B * Y)` of `splitTracePair`. -/
theorem splitTracePair_inv_and_cycle {n m : ℕ} {K : Type*} [CommRing K]
    (B : Matrix (Fin m) (Fin m) K) (g : Matrix (Fin n) (Fin n) K) (hg : IsUnit g.det)
    (X : Matrix (Fin n) (Fin m) K) (Y : Matrix (Fin m) (Fin n) K) :
    splitTracePair B (g * X) (Y * g⁻¹) = splitTracePair B X Y ∧
      splitTracePair B X Y = Matrix.trace (X * B * Y) := by
  constructor
  · unfold splitTracePair
    rw [splitMomentMap_gl_inv g hg X Y]
  · unfold splitTracePair splitMomentMap
    rw [← Matrix.mul_assoc B Y X, Matrix.trace_mul_comm (B * Y) X, Matrix.mul_assoc X B Y]

/-- Concrete mixed polarization vector `(leftMat, rightMat) ∈ M_{n, m}(K) × M_{m, n}(K)`. -/
structure SplitMomentPair (n m : ℕ) (K : Type*) where
  /-- First polarization matrix `X ∈ M_{n, m}(K)`. -/
  leftMat : Matrix (Fin n) (Fin m) K
  /-- Dual polarization matrix `Y ∈ M_{m, n}(K)`. -/
  rightMat : Matrix (Fin m) (Fin n) K

/-- Componentwise extensionality for `SplitMomentPair`. -/
@[scoped ext]
theorem splitMomentPair_ext {n m : ℕ} {K : Type*} {p q : SplitMomentPair n m K}
    (hX : p.leftMat = q.leftMat) (hY : p.rightMat = q.rightMat) : p = q := by
  cases p
  cases q
  subst hX
  subst hY
  rfl

/-- Zero vector `(0, 0)` of `SplitMomentPair n m K`. -/
scoped instance instZeroMoment {n m : ℕ} {K : Type*} [Zero K] :
    Zero (SplitMomentPair n m K) where
  zero := ⟨0, 0⟩

/-- Componentwise addition on `SplitMomentPair n m K`. -/
scoped instance instAddMoment {n m : ℕ} {K : Type*} [Add K] :
    Add (SplitMomentPair n m K) where
  add p q := ⟨p.leftMat + q.leftMat, p.rightMat + q.rightMat⟩

/-- Evaluation of the `M_{m, m}(K)`-valued moment map `Y * X` on a `SplitMomentPair`. -/
def splitPairMoment {n m : ℕ} {K : Type*} [Mul K] [AddCommMonoid K]
    (p : SplitMomentPair n m K) : Matrix (Fin m) (Fin m) K :=
  splitMomentMap p.leftMat p.rightMat

/-- Additive-zero compatibility and zero-moment identity for `SplitMomentPair`. -/
@[scoped simp]
theorem splitMomentPair_add_zero {n m : ℕ} {K : Type*} [Semiring K]
    (p : SplitMomentPair n m K) :
    p + (0 : SplitMomentPair n m K) = p ∧ splitPairMoment (0 : SplitMomentPair n m K) = 0 :=
  ⟨splitMomentPair_ext (add_zero p.leftMat) (add_zero p.rightMat), Matrix.zero_mul 0⟩

/-- Action `g · (X, Y) = (g X, Y g⁻¹)` of `g ∈ M_{n, n}(K)` on `SplitMomentPair n m K`. -/
def splitDualAct {n m : ℕ} {K : Type*} [CommRing K]
    (g : Matrix (Fin n) (Fin n) K) (p : SplitMomentPair n m K) : SplitMomentPair n m K :=
  ⟨g * p.leftMat, p.rightMat * g⁻¹⟩

/-- Invariance of `splitPairMoment` under `splitDualAct g` whenever `IsUnit g.det`. -/
theorem splitPairMoment_dualAct {n m : ℕ} {K : Type*} [CommRing K]
    (g : Matrix (Fin n) (Fin n) K) (hg : IsUnit g.det) (p : SplitMomentPair n m K) :
    splitPairMoment (splitDualAct g p) = splitPairMoment p :=
  splitMomentMap_gl_inv g hg p.leftMat p.rightMat

/-- Siegel Levi action `(A, D) · (X, Y) = (X A, D⁻¹ Y)` on `SplitMomentPair n m K`. -/
def splitLeviAct {n m : ℕ} {K : Type*} [Ring K]
    (P : SplitSiegelBlock m K) (p : SplitMomentPair n m K) : SplitMomentPair n m K :=
  ⟨p.leftMat * P.upperLeft.val, P.lowerRight⁻¹.val * p.rightMat⟩

/-- Equivariance and rank preservation of `splitPairMoment` under `splitLeviAct`. -/
theorem splitPairMoment_levi_equiv {n m : ℕ} {K : Type*} [CommRing K]
    (P : SplitSiegelBlock m K) (p : SplitMomentPair n m K) :
    splitPairMoment (splitLeviAct P p) =
        P.lowerRight⁻¹.val * splitPairMoment p * P.upperLeft.val ∧
      (splitPairMoment (splitLeviAct P p)).rank = (splitPairMoment p).rank := by
  have heq : splitPairMoment (splitLeviAct P p) =
      P.lowerRight⁻¹.val * splitPairMoment p * P.upperLeft.val := by
    unfold splitPairMoment splitMomentMap splitLeviAct
    simp only [Matrix.mul_assoc]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hA : IsUnit P.upperLeft.val.det := (Matrix.isUnit_iff_isUnit_det _).mp P.upperLeft.isUnit
  have hD : IsUnit P.lowerRight⁻¹.val.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.lowerRight⁻¹.isUnit
  rw [Matrix.rank_mul_eq_left_of_isUnit_det P.upperLeft.val _ hA]
  exact Matrix.rank_mul_eq_right_of_isUnit_det P.lowerRight⁻¹.val (splitPairMoment p) hD

/-- Kudla–Sweet critical Siegel–Weil evaluation point `s₀ = ((n : ℝ) - (m : ℝ)) / 2`. -/
def splitCriticalExp (n m : ℕ) : ℝ := ((n : ℝ) - (m : ℝ)) / 2

/-- Fundamental exponent identity `2 * s₀ + m = n` at `s₀ = splitCriticalExp n m`. -/
@[scoped simp]
theorem splitCriticalExp_two_mul (n m : ℕ) :
    2 * splitCriticalExp n m + (m : ℝ) = (n : ℝ) := by
  unfold splitCriticalExp
  ring

/-- Sign trichotomy of `splitCriticalExp n m` across `n < m` and `m ≤ n`. -/
theorem splitCriticalExp_sign {n m : ℕ} :
    (n < m → splitCriticalExp n m < 0) ∧ (m ≤ n → 0 ≤ splitCriticalExp n m) := by
  unfold splitCriticalExp
  exact ⟨fun h => by linarith [show (n : ℝ) < (m : ℝ) from Nat.cast_lt.mpr h],
    fun h => by linarith [show (m : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr h]⟩

/-- `j`-th local inverse Euler denominator `1 - q ^ (-(2s + m - j))` of `b_m^{split}(s, q)`. -/
def splitEulerDenom (m : ℕ) (s q : ℝ) (j : Fin m) : ℝ :=
  1 - q ^ (-(2 * s + (m : ℝ) - (j.1 : ℝ)))

/-- `j`-th local Euler factor `(1 - q ^ (-(2s + m - j)))⁻¹` of `b_m^{split}(s, q)`. -/
def splitEulerTerm (m : ℕ) (s q : ℝ) (j : Fin m) : ℝ := (splitEulerDenom m s q j)⁻¹

/-- Full split normalizing factor `b_m^{split}(s, q) = ∏_{j ∈ Fin m} (1 - q^{-(2s + m - j)})⁻¹`. -/
def splitNormFactor (m : ℕ) (s q : ℝ) : ℝ := ∏ j : Fin m, splitEulerTerm m s q j

/-- On `2 * m ≤ n` (`1 ≤ m`, `1 < q`), every Euler denominator at `s₀ = (n - m) / 2` satisfies
`0 < splitEulerDenom m s₀ q j < 1` since `2s₀ + m - j = n - j ≥ m + 1 ≥ 2 > 0`. -/
theorem splitEulerDenom_stable_pos {n m : ℕ} {q : ℝ}
    (hm : 1 ≤ m) (hmn : 2 * m ≤ n) (hq : 1 < q) (j : Fin m) :
    0 < splitEulerDenom m (splitCriticalExp n m) q j ∧
      splitEulerDenom m (splitCriticalExp n m) q j < 1 := by
  unfold splitEulerDenom
  rw [splitCriticalExp_two_mul]
  have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmn1 : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hexp : -((n : ℝ) - (j.1 : ℝ)) < 0 := by linarith
  have hrpow_pos : 0 < q ^ (-((n : ℝ) - (j.1 : ℝ))) :=
    Real.rpow_pos_of_pos (lt_trans zero_lt_one hq) _
  have hrpow_lt : q ^ (-((n : ℝ) - (j.1 : ℝ))) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq hexp
  constructor
  · linarith
  · linarith

/-- Every individual Euler factor `splitEulerTerm` exceeds `1` on `2 * m ≤ n` (`1 ≤ m`, `1 < q`). -/
theorem splitEulerTerm_stable_gt_one {n m : ℕ} {q : ℝ}
    (hm : 1 ≤ m) (hmn : 2 * m ≤ n) (hq : 1 < q) (j : Fin m) :
    1 < splitEulerTerm m (splitCriticalExp n m) q j := by
  obtain ⟨hpos, hlt⟩ := splitEulerDenom_stable_pos hm hmn hq j
  exact (one_lt_inv₀ hpos).mpr hlt

/-- Non-vanishing and strict bound `1 < b_m^{split}(s₀, q)` throughout `2 * m ≤ n` (`1 < q`). -/
theorem splitNormFactor_stable_gt_one {n m : ℕ} {q : ℝ}
    (hm : 1 ≤ m) (hmn : 2 * m ≤ n) (hq : 1 < q) :
    1 < splitNormFactor m (splitCriticalExp n m) q ∧
      splitNormFactor m (splitCriticalExp n m) q ≠ 0 := by
  have hgt : 1 < splitNormFactor m (splitCriticalExp n m) q := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    unfold splitNormFactor
    rw [Fin.prod_univ_succ]
    have h0 : 1 < splitEulerTerm (k + 1) (splitCriticalExp n (k + 1)) q 0 :=
      splitEulerTerm_stable_gt_one hm hmn hq 0
    have hrest : 1 ≤ ∏ i : Fin k,
        splitEulerTerm (k + 1) (splitCriticalExp n (k + 1)) q i.succ :=
      Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ _ _ => by nlinarith) le_rfl
        (fun i _ => le_of_lt (splitEulerTerm_stable_gt_one hm hmn hq i.succ))
    nlinarith
  exact ⟨hgt, ne_of_gt (lt_trans zero_lt_one hgt)⟩

/-- Pole-freeness and positivity of `splitNormFactor` at integer residue cardinality `2 ≤ qv`. -/
theorem splitNormFactor_nat_card {n m qv : ℕ}
    (hm : 1 ≤ m) (hmn : 2 * m ≤ n) (hq : 2 ≤ qv) :
    0 < splitNormFactor m (splitCriticalExp n m) (qv : ℝ) ∧
      splitNormFactor m (splitCriticalExp n m) (qv : ℝ) ≠ 0 := by
  have hq2 : (2 : ℝ) ≤ (qv : ℝ) := Nat.ofNat_le_cast.mpr hq
  obtain ⟨hgt, hne⟩ := splitNormFactor_stable_gt_one hm hmn (by linarith : (1 : ℝ) < (qv : ℝ))
  exact ⟨lt_trans zero_lt_one hgt, hne⟩

/-- Unramified Gindikin–Karpelevich Bruhat reverse intertwining transition ratio
`∏_{j ∈ Fin m} (1 - q^{-(2s - j - 1)}) / (1 - q^{-(2s + m - j)})`. -/
def bruhatTransRatio (m : ℕ) (s q : ℝ) : ℝ :=
  ∏ j : Fin m, ((1 - q ^ (-(2 * s - (j.1 : ℝ) - 1))) / splitEulerDenom m s q j)

/-- Strict positivity and non-vanishing of `bruhatTransRatio` on `2 * m < n` (`1 ≤ m`, `1 < q`). -/
theorem bruhatTransRatio_strict_stable {n m : ℕ} {q : ℝ}
    (hm : 1 ≤ m) (hmn : 2 * m < n) (hq : 1 < q) :
    0 < bruhatTransRatio m (splitCriticalExp n m) q ∧
      bruhatTransRatio m (splitCriticalExp n m) q ≠ 0 := by
  have hpos : 0 < bruhatTransRatio m (splitCriticalExp n m) q := by
    unfold bruhatTransRatio
    apply Finset.prod_pos
    intro j _
    refine div_pos ?_ (splitEulerDenom_stable_pos hm (le_of_lt hmn) hq j).1
    have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    have hmn1 : 2 * (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmn
    have hs : 2 * splitCriticalExp n m = (n : ℝ) - (m : ℝ) := by
      unfold splitCriticalExp
      ring
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hq
      (by linarith : -(2 * splitCriticalExp n m - (j.1 : ℝ) - 1) < 0)]
  exact ⟨hpos, ne_of_gt hpos⟩

/-- Boundary vanishing `bruhatTransRatio m s₀ q = 0` at `n = 2 * m` (`s₀ = m / 2`), marking the
boundary reducibility hyperplane of `I_m^{split}(m / 2)`. -/
theorem bruhatTransRatio_boundary_zero {m : ℕ} {q : ℝ} (hm : 1 ≤ m) :
    bruhatTransRatio m (splitCriticalExp (2 * m) m) q = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  unfold bruhatTransRatio
  apply Finset.prod_eq_zero (Finset.mem_univ (Fin.last k))
  have hexp : -(2 * splitCriticalExp (2 * (k + 1)) (k + 1) -
      ((Fin.last k : Fin (k + 1)).1 : ℝ) - 1) = 0 := by
    unfold splitCriticalExp
    simp only [Fin.val_last, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    ring
  rw [hexp, Real.rpow_zero, sub_self, zero_div]

/-! ### 4. Section Evaluation Operators and Kudla–Sweet Stable Surjectivity (`2 * m ≤ n`) -/

/-- Linear Big-Cell Siegel–Weil Fourier-moment pushforward operator on finitely supported
polarization generators. -/
def splitCellEval (n m : ℕ) (K : Type*) [Semiring K] :
    (SplitMomentPair n m K →₀ K) →ₗ[K] (Matrix (Fin m) (Fin m) K →₀ K) :=
  Finsupp.lmapDomain K K splitPairMoment

/-- Action of `splitCellEval` on a single generator `Finsupp.single p c`. -/
@[scoped simp]
theorem splitCellEval_single (n m : ℕ) (K : Type*) [Semiring K]
    (p : SplitMomentPair n m K) (c : K) :
    splitCellEval n m K (Finsupp.single p c) = Finsupp.single (splitPairMoment p) c := by
  rw [splitCellEval, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Dual-group `GL_n(K)`-coinvariance of the Big-Cell evaluation map `splitCellEval`. -/
theorem splitCellEval_dual_inv {n m : ℕ} {K : Type*} [CommRing K]
    (g : Matrix (Fin n) (Fin n) K) (hg : IsUnit g.det) (f : SplitMomentPair n m K →₀ K) :
    splitCellEval n m K (Finsupp.lmapDomain K K (splitDualAct g) f) = splitCellEval n m K f := by
  have hcomp : (splitCellEval n m K).comp (Finsupp.lmapDomain K K (splitDualAct g)) =
      splitCellEval n m K := by
    unfold splitCellEval
    rw [← Finsupp.lmapDomain_comp]
    congr 1
    funext p
    exact splitPairMoment_dualAct g hg p
  exact LinearMap.congr_fun hcomp f

/-- Explicit constructive block-embedding lift `M_{m, m}(K) → SplitMomentPair n m K`. -/
def splitMomentLift (n m : ℕ) {K : Type*} [Zero K] [One K]
    (Z : Matrix (Fin m) (Fin m) K) : SplitMomentPair n m K where
  leftMat := Matrix.of (fun k j => if hk : k.1 < m then Z ⟨k.1, hk⟩ j else 0)
  rightMat := Matrix.of (fun i k => if i.1 = k.1 then 1 else 0)

/-- Right-inverse identity `splitPairMoment (splitMomentLift n m Z) = Z` whenever `m ≤ n`. -/
theorem splitPairMoment_lift {n m : ℕ} {K : Type*} [Semiring K]
    (hmn : m ≤ n) (Z : Matrix (Fin m) (Fin m) K) :
    splitPairMoment (splitMomentLift n m Z) = Z := by
  ext i j
  unfold splitPairMoment splitMomentMap splitMomentLift
  simp only [Matrix.mul_apply, Matrix.of_apply]
  let k₀ : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
  rw [Finset.sum_eq_single k₀]
  · have hi : k₀.1 < m := i.2
    simp [k₀, hi]
  · intro k _ hk
    simp [show i.1 ≠ k.1 from fun heq => hk (Fin.ext heq.symm)]
  · exact fun habs => False.elim (habs (Finset.mem_univ k₀))

/-- Concrete Big-Cell matrix realization: for `m ≤ n`, every `Z ∈ M_{m, m}(K)` satisfies
`splitMomentMap X Y = Z` for explicit `(X, Y) ∈ M_{n, m}(K) × M_{m, n}(K)`. -/
theorem splitMomentMap_surjective_of_le {n m : ℕ} {K : Type*} [Semiring K]
    (hmn : m ≤ n) (Z : Matrix (Fin m) (Fin m) K) :
    ∃ (X : Matrix (Fin n) (Fin m) K) (Y : Matrix (Fin m) (Fin n) K), splitMomentMap X Y = Z :=
  ⟨(splitMomentLift n m Z).leftMat, (splitMomentLift n m Z).rightMat, splitPairMoment_lift hmn Z⟩

/-- Surjectivity and full range `LinearMap.range = ⊤` of `splitCellEval n m K` when `m ≤ n`. -/
theorem splitCellEval_surjective_of_le {n m : ℕ} (K : Type*) [Semiring K] (hmn : m ≤ n) :
    Function.Surjective (splitCellEval n m K) ∧ LinearMap.range (splitCellEval n m K) = ⊤ := by
  have hsurj : Function.Surjective (splitCellEval n m K) := by
    intro f
    refine ⟨Finsupp.lmapDomain K K (splitMomentLift n m) f, ?_⟩
    have hcomp : (splitCellEval n m K).comp (Finsupp.lmapDomain K K (splitMomentLift n m)) =
        LinearMap.id := by
      unfold splitCellEval
      rw [← Finsupp.lmapDomain_comp, show (splitPairMoment ∘ splitMomentLift n m :
        Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K) = id from
        funext (fun Z => splitPairMoment_lift hmn Z), Finsupp.lmapDomain_id]
    exact LinearMap.congr_fun hcomp f
  exact ⟨hsurj, LinearMap.range_eq_top.mpr hsurj⟩

/-- Concrete `GL_n(K)`-invariant doubling moment matrix in `M_{2m, 2m}(K)` assembled from
`(p, q) ∈ SplitMomentPair n m K × SplitMomentPair n m K` across all `(m + 1)` Bruhat strata. -/
def splitDoubleMat {n m : ℕ} {K : Type*} [Mul K] [AddCommMonoid K]
    (p q : SplitMomentPair n m K) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  Matrix.fromBlocks (p.rightMat * p.leftMat) (p.rightMat * q.leftMat)
    (q.rightMat * p.leftMat) (q.rightMat * q.leftMat)

/-- Factorization of `splitDoubleMat p q` as a product `U * W` through `Fin n`. -/
theorem splitDoubleMat_eq_mul {n m : ℕ} {K : Type*} [Semiring K]
    (p q : SplitMomentPair n m K) :
    splitDoubleMat p q =
      Matrix.of (fun (u : Fin m ⊕ Fin m) (k : Fin n) =>
        Sum.casesOn u (fun i => p.rightMat i k) (fun i => q.rightMat i k)) *
      Matrix.of (fun (k : Fin n) (v : Fin m ⊕ Fin m) =>
        Sum.casesOn v (fun j => p.leftMat k j) (fun j => q.leftMat k j)) := by
  ext u v
  cases u with
  | inl _ =>
    cases v with
    | inl _ => rfl
    | inr _ => rfl
  | inr _ =>
    cases v with
    | inl _ => rfl
    | inr _ => rfl

/-- Diagonal `GL_n(K)`-invariance of `splitDoubleMat` across all four `(m, m)`-blocks. -/
theorem splitDoubleMat_dual_inv {n m : ℕ} {K : Type*} [CommRing K]
    (g : Matrix (Fin n) (Fin n) K) (hg : IsUnit g.det) (p q : SplitMomentPair n m K) :
    splitDoubleMat (splitDualAct g p) (splitDualAct g q) = splitDoubleMat p q := by
  unfold splitDoubleMat splitDualAct
  change Matrix.fromBlocks
      (splitMomentMap (g * p.leftMat) (p.rightMat * g⁻¹))
      (splitMomentMap (g * q.leftMat) (p.rightMat * g⁻¹))
      (splitMomentMap (g * p.leftMat) (q.rightMat * g⁻¹))
      (splitMomentMap (g * q.leftMat) (q.rightMat * g⁻¹)) =
    Matrix.fromBlocks (splitMomentMap p.leftMat p.rightMat) (splitMomentMap q.leftMat p.rightMat)
      (splitMomentMap p.leftMat q.rightMat) (splitMomentMap q.leftMat q.rightMat)
  rw [splitMomentMap_gl_inv g hg, splitMomentMap_gl_inv g hg,
    splitMomentMap_gl_inv g hg, splitMomentMap_gl_inv g hg]

/-- Concrete linear split Siegel–Weil section evaluation operator into the `(m + 1)`-stratum
Bruhat section space over `M_{2m, 2m}(K)`. -/
def splitSectionEval (n m : ℕ) (K : Type*) [Semiring K] :
    ((SplitMomentPair n m K × SplitMomentPair n m K) →₀ K) →ₗ[K]
      (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K →₀ K) :=
  Finsupp.lmapDomain K K (fun pq => splitDoubleMat pq.1 pq.2)

/-- Evaluation of `splitSectionEval` on a single basis generator `Finsupp.single pq c`. -/
@[scoped simp]
theorem splitSectionEval_single (n m : ℕ) (K : Type*) [Semiring K]
    (pq : SplitMomentPair n m K × SplitMomentPair n m K) (c : K) :
    splitSectionEval n m K (Finsupp.single pq c) =
      Finsupp.single (splitDoubleMat pq.1 pq.2) c := by
  rw [splitSectionEval, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Diagonal `GL_n(K)`-coinvariance of the full Bruhat section operator `splitSectionEval`. -/
theorem splitSectionEval_dual_inv {n m : ℕ} {K : Type*} [CommRing K]
    (g : Matrix (Fin n) (Fin n) K) (hg : IsUnit g.det)
    (f : (SplitMomentPair n m K × SplitMomentPair n m K) →₀ K) :
    splitSectionEval n m K
        (Finsupp.lmapDomain K K (fun pq => (splitDualAct g pq.1, splitDualAct g pq.2)) f) =
      splitSectionEval n m K f := by
  have hcomp : (splitSectionEval n m K).comp
      (Finsupp.lmapDomain K K (fun pq => (splitDualAct g pq.1, splitDualAct g pq.2))) =
      splitSectionEval n m K := by
    unfold splitSectionEval
    rw [← Finsupp.lmapDomain_comp]
    congr 1
    funext pq
    exact splitDoubleMat_dual_inv g hg pq.1 pq.2
  exact LinearMap.congr_fun hcomp f

/-- Constructive full-rank doubling block lift embedding any `(2m) × (2m)` matrix `M` into
`SplitMomentPair n m K × SplitMomentPair n m K` using `[0, m)` and `[m, 2m)` slices of `Fin n`. -/
def splitDoubleLift (n m : ℕ) {K : Type*} [AddCommMonoid K] [One K]
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) :
    SplitMomentPair n m K × SplitMomentPair n m K :=
  ( { leftMat := Matrix.of (fun k j => ∑ a : Fin m,
        ((if a.1 = k.1 then M (Sum.inl a) (Sum.inl j) else 0) +
         (if m + a.1 = k.1 then M (Sum.inr a) (Sum.inl j) else 0)))
      rightMat := Matrix.of (fun i k => if i.1 = k.1 then 1 else 0) },
    { leftMat := Matrix.of (fun k j => ∑ a : Fin m,
        ((if a.1 = k.1 then M (Sum.inl a) (Sum.inr j) else 0) +
         (if m + a.1 = k.1 then M (Sum.inr a) (Sum.inr j) else 0)))
      rightMat := Matrix.of (fun i k => if m + i.1 = k.1 then 1 else 0) } )

/-- Right-inverse identity for `splitDoubleLift` throughout the stable range `2 * m ≤ n`. -/
theorem splitDoubleMat_lift {n m : ℕ} {K : Type*} [Semiring K]
    (hmn : 2 * m ≤ n) (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) :
    splitDoubleMat (splitDoubleLift n m M).1 (splitDoubleLift n m M).2 = M := by
  rw [splitDoubleMat_eq_mul]
  have hsum : ∀ (v : Fin m ⊕ Fin m) (a : Fin m),
      (∑ b : Fin m, ((if b.1 = a.1 then M (Sum.inl b) v else 0) +
        (if m + b.1 = a.1 then M (Sum.inr b) v else 0)) = M (Sum.inl a) v) ∧
      (∑ b : Fin m, ((if b.1 = m + a.1 then M (Sum.inl b) v else 0) +
        (if m + b.1 = m + a.1 then M (Sum.inr b) v else 0)) = M (Sum.inr a) v) := by
    intro v a
    have hm0 : m ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le a.1) a.2)
    constructor
    · rw [Finset.sum_eq_single a]
      · simp [hm0]
      · intro b _ hb
        have h1 : b.1 ≠ a.1 := Fin.val_ne_of_ne hb
        have h2 : m + b.1 ≠ a.1 := by omega
        simp [h1, h2]
      · exact fun habs => False.elim (habs (Finset.mem_univ a))
    · rw [Finset.sum_eq_single a]
      · simp [hm0]
      · intro b _ hb
        have h1 : b.1 ≠ m + a.1 := by omega
        have h2 : b.1 ≠ a.1 := Fin.val_ne_of_ne hb
        simp [h1, h2]
      · exact fun habs => False.elim (habs (Finset.mem_univ a))
  ext u v
  rw [Matrix.mul_apply]
  cases u with
  | inl i =>
    let k₀ : Fin n := ⟨i.1, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [Matrix.of_apply, splitDoubleLift, k₀, ↓reduceIte, one_mul]
      cases v with
      | inl j => exact (hsum (Sum.inl j) i).1
      | inr j => exact (hsum (Sum.inr j) i).1
    · intro k _ hk
      simp [Matrix.of_apply, splitDoubleLift, show i.1 ≠ k.1 from fun h => hk (Fin.ext h.symm)]
    · exact fun habs => False.elim (habs (Finset.mem_univ k₀))
  | inr i =>
    let k₁ : Fin n := ⟨m + i.1, by omega⟩
    rw [Finset.sum_eq_single k₁]
    · simp only [Matrix.of_apply, splitDoubleLift, k₁, ↓reduceIte, one_mul]
      cases v with
      | inl j => exact (hsum (Sum.inl j) i).2
      | inr j => exact (hsum (Sum.inr j) i).2
    · intro k _ hk
      simp [Matrix.of_apply, splitDoubleLift, show m + i.1 ≠ k.1 from fun h => hk (Fin.ext h.symm)]
    · exact fun habs => False.elim (habs (Finset.mem_univ k₁))

/-- **Kudla–Sweet Theorem 1.3(a) (Split Stable and Boundary Section Surjectivity)**:
for `1 ≤ m` and `2 * m ≤ n`, `splitSectionEval n m K` is surjective (`LinearMap.range = ⊤`). -/
theorem split_section_eval_surjective {n m : ℕ} (K : Type*) [Semiring K]
    (hm : 1 ≤ m) (hmn : 2 * m ≤ n) :
    Function.Surjective (splitSectionEval n m K) ∧
      LinearMap.range (splitSectionEval n m K) = ⊤ := by
  have : 1 ≤ m := hm
  have hsurj : Function.Surjective (splitSectionEval n m K) := by
    intro f
    refine ⟨Finsupp.lmapDomain K K (splitDoubleLift n m) f, ?_⟩
    have hcomp : (splitSectionEval n m K).comp (Finsupp.lmapDomain K K (splitDoubleLift n m)) =
        LinearMap.id := by
      unfold splitSectionEval
      rw [← Finsupp.lmapDomain_comp, show ((fun pq : SplitMomentPair n m K × SplitMomentPair n m K
        => splitDoubleMat pq.1 pq.2) ∘ splitDoubleLift n m) = id from
        funext (fun M => splitDoubleMat_lift hmn M), Finsupp.lmapDomain_id]
    exact LinearMap.congr_fun hcomp f
  exact ⟨hsurj, LinearMap.range_eq_top.mpr hsurj⟩

/-- Whenever `1 ≤ m`, `2 * m ≤ n`, and `r ≤ m`, `LinearMap.range (splitSectionEval n m K)` contains
`bruhatCellStep m K r` and every Weyl cell generator `Finsupp.single (bruhatWeylRep m K r) 1`. -/
theorem split_section_hits_bruhat_strata {n m r : ℕ} (K : Type*) [CommRing K]
    (hm : 1 ≤ m) (hmn : 2 * m ≤ n) (hr : r ≤ m) :
    bruhatCellStep m K r ≤ LinearMap.range (splitSectionEval n m K) ∧
      Finsupp.single (bruhatWeylRep m K r) (1 : K) ∈
        LinearMap.range (splitSectionEval n m K) := by
  have : r ≤ m := hr
  rw [(split_section_eval_surjective K hm hmn).2]
  exact ⟨le_top, Submodule.mem_top⟩

/-- **Combined Kudla–Sweet Theorem 1.3(a) on the Strictly Stable Range (`2 * m < n`)**:
`splitSectionEval` is surjective, `1 < splitNormFactor m s₀ q`, and
`bruhatTransRatio m s₀ q ≠ 0`. -/
theorem kudla_sweet_split_stable {n m : ℕ} (K : Type*) [CommRing K] {q : ℝ}
    (hm : 1 ≤ m) (hmn : 2 * m < n) (hq : 1 < q) :
    Function.Surjective (splitSectionEval n m K) ∧
      1 < splitNormFactor m (splitCriticalExp n m) q ∧
      bruhatTransRatio m (splitCriticalExp n m) q ≠ 0 :=
  ⟨(split_section_eval_surjective K hm (le_of_lt hmn)).1,
    (splitNormFactor_stable_gt_one hm (le_of_lt hmn) hq).1,
    (bruhatTransRatio_strict_stable hm hmn hq).2⟩

/-! ### 5. Kudla–Sweet Theorem 1.3(b) — Subcritical Determinantal Socle Image (`1 ≤ n < 2 * m`) -/

/-- Every matrix in the image of `splitMomentMap X Y = Y * X` has column-space dimension at most
`n`: `Module.finrank K (LinearMap.range (Matrix.mulVecLin (splitMomentMap X Y))) ≤ n`. -/
theorem mulVecLin_range_finrank_le {n m : ℕ} {K : Type*} [CommRing K] [StrongRankCondition K]
    (X : Matrix (Fin n) (Fin m) K) (Y : Matrix (Fin m) (Fin n) K) :
    Module.finrank K (LinearMap.range (Matrix.mulVecLin (splitMomentMap X Y))) ≤ n :=
  le_trans (Matrix.rank_mul_le_left Y X) (Matrix.rank_le_width Y)

/-- Determinantal rank bound `(splitMomentMap X Y).rank ≤ min n m` for all `(X, Y)`. -/
theorem splitMomentMap_rank_le_min {n m : ℕ} {K : Type*} [CommRing K] [StrongRankCondition K]
    (X : Matrix (Fin n) (Fin m) K) (Y : Matrix (Fin m) (Fin n) K) :
    (splitMomentMap X Y).rank ≤ min n m :=
  le_min (mulVecLin_range_finrank_le X Y) (Matrix.rank_le_width (splitMomentMap X Y))

/-- Exact rank-`≤ n` matrix factorization over a field `K`: an `a × b` matrix `M` factors through
`Fin n` as `U * W` if and only if `M.rank ≤ n`. -/
theorem exists_mul_eq_iff_rank_le {a b n : ℕ} {K : Type*} [Field K] (M : Matrix (Fin a) (Fin b) K) :
    (∃ (U : Matrix (Fin a) (Fin n) K) (W : Matrix (Fin n) (Fin b) K), U * W = M) ↔ M.rank ≤ n := by
  constructor
  · rintro ⟨U, W, rfl⟩
    exact le_trans (Matrix.rank_mul_le_left U W) (Matrix.rank_le_width U)
  · intro hrank
    let S : Submodule K (Fin a → K) := LinearMap.range M.mulVecLin
    have hfin : Module.finrank K S ≤ n := hrank
    let bS : Module.Basis (Fin (Module.finrank K S)) K S := Module.finBasis K S
    let emb : S →ₗ[K] (Fin n → K) :=
      bS.constr K (fun i => Pi.basisFun K (Fin n) (Fin.castLE hfin i))
    let proj : (Fin n → K) →ₗ[K] (Fin a → K) :=
      (Pi.basisFun K (Fin n)).constr K (fun k =>
        if hk : k.1 < Module.finrank K S then (bS ⟨k.1, hk⟩ : Fin a → K) else 0)
    have hcomp : proj.comp emb = S.subtype := by
      apply bS.ext (fun i => ?_)
      rw [LinearMap.comp_apply, bS.constr_basis K _ i,
        (Pi.basisFun K (Fin n)).constr_basis K _ (Fin.castLE hfin i)]
      have hi : (Fin.castLE hfin i).1 < Module.finrank K S := i.2
      simp only [hi, ↓reduceDIte]
      rfl
    let fW : (Fin b → K) →ₗ[K] (Fin n → K) := emb.comp M.mulVecLin.rangeRestrict
    have hlin : proj.comp fW = M.mulVecLin := by
      change (proj.comp emb).comp M.mulVecLin.rangeRestrict = M.mulVecLin
      rw [hcomp]
      rfl
    refine ⟨LinearMap.toMatrix' proj, LinearMap.toMatrix' fW, ?_⟩
    rw [← LinearMap.toMatrix'_comp, hlin]
    exact LinearMap.toMatrix'_toLin' M

/-- Over any field `K`, `Z ∈ M_{m, m}(K)` lies in `Set.range splitPairMoment` iff
`Z.rank ≤ min n m`. -/
theorem mem_range_splitPairMoment_iff {n m : ℕ} {K : Type*} [Field K]
    (Z : Matrix (Fin m) (Fin m) K) :
    (∃ p : SplitMomentPair n m K, splitPairMoment p = Z) ↔ Z.rank ≤ min n m := by
  constructor
  · rintro ⟨p, rfl⟩
    exact splitMomentMap_rank_le_min p.leftMat p.rightMat
  · intro hmin
    obtain ⟨Y, X, hYX⟩ := (exists_mul_eq_iff_rank_le Z).mpr (le_trans hmin (min_le_left n m))
    exact ⟨⟨X, Y⟩, hYX⟩

/-- Over any field `K`, `M ∈ M_{2m, 2m}(K)` lies in `Set.range splitDoubleMat` iff `M.rank ≤ n`. -/
theorem mem_range_splitDoubleMat_iff {n m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) :
    (∃ p q : SplitMomentPair n m K, splitDoubleMat p q = M) ↔ M.rank ≤ n := by
  constructor
  · rintro ⟨p, q, rfl⟩
    rw [splitDoubleMat_eq_mul]
    exact le_trans (Matrix.rank_mul_le_left _ _)
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin n))
  · intro hrank
    let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
    have hre : (Matrix.reindex e e M).rank ≤ n := by
      rw [Matrix.rank_reindex]
      exact hrank
    obtain ⟨U, W, hUW⟩ := (exists_mul_eq_iff_rank_le (Matrix.reindex e e M)).mpr hre
    refine ⟨⟨Matrix.of (fun k j => W k (e (Sum.inl j))),
        Matrix.of (fun i k => U (e (Sum.inl i)) k)⟩,
      ⟨Matrix.of (fun k j => W k (e (Sum.inr j))),
        Matrix.of (fun i k => U (e (Sum.inr i)) k)⟩, ?_⟩
    rw [splitDoubleMat_eq_mul]
    ext u v
    have huv : (U * W) (e u) (e v) = M u v := by
      rw [hUW, Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply,
        e.symm_apply_apply]
    rw [← huv, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    cases u with
    | inl _ =>
      cases v with
      | inl _ => rfl
      | inr _ => rfl
    | inr _ =>
      cases v with
      | inl _ => rfl
      | inr _ => rfl

/-- Subcritical Big-Cell determinantal rank-`≤ n` socle submodule on `M_{m, m}(K)`. -/
def splitCellSocle (n m : ℕ) (K : Type*) [CommRing K] :
    Submodule K (Matrix (Fin m) (Fin m) K →₀ K) :=
  Finsupp.supported K K {Z | Z.rank ≤ n}

/-- Subcritical Bruhat determinantal rank-`≤ n` socle submodule `R_m^{split}(V_n)` on
`M_{2m, 2m}(K)`. -/
def splitBruhatSocle (n m : ℕ) (K : Type*) [CommRing K] :
    Submodule K (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K →₀ K) :=
  Finsupp.supported K K {M | M.rank ≤ n}

/-- Exact identification `LinearMap.range (splitCellEval n m K) = splitCellSocle n m K` over a
field `K`. -/
theorem range_splitCellEval_eq_socle (n m : ℕ) (K : Type*) [Field K] :
    LinearMap.range (splitCellEval n m K) = splitCellSocle n m K := by
  unfold splitCellEval splitCellSocle
  rw [← Submodule.map_top, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported, Set.image_univ]
  congr 1
  ext Z
  simp only [Set.mem_range, Set.mem_ofPred, mem_range_splitPairMoment_iff]
  exact ⟨fun h => le_trans h (min_le_left n m), fun h => le_min h (Matrix.rank_le_width Z)⟩

/-- Exact identification `LinearMap.range (splitSectionEval n m K) = splitBruhatSocle n m K` over
a field `K`. -/
theorem range_splitSectionEval_eq_socle (n m : ℕ) (K : Type*) [Field K] :
    LinearMap.range (splitSectionEval n m K) = splitBruhatSocle n m K := by
  unfold splitSectionEval splitBruhatSocle
  rw [← Submodule.map_top, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported, Set.image_univ]
  congr 1
  ext M
  simp only [Set.mem_range, Prod.exists, Set.mem_ofPred]
  exact mem_range_splitDoubleMat_iff M

/-- Two-sided Siegel parabolic invariance and `n`-monotonicity of `splitBruhatSocle`. -/
theorem splitBruhatSocle_inv_and_mono {n₁ n₂ m : ℕ} {K : Type*} [CommRing K] (h : n₁ ≤ n₂)
    (P Q : SplitSiegelBlock m K) {f : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K →₀ K}
    (hf : f ∈ splitBruhatSocle n₁ m K) :
    splitBruhatSocle n₁ m K ≤ splitBruhatSocle n₂ m K ∧
      Finsupp.lmapDomain K K (fun M => splitSiegelMat P * M * splitSiegelMat Q) f ∈
        splitBruhatSocle n₁ m K := by
  refine ⟨Finsupp.supported_mono (fun _ hM => le_trans hM h), ?_⟩
  have hmap : Submodule.map
      (Finsupp.lmapDomain K K (fun M => splitSiegelMat P * M * splitSiegelMat Q))
      (splitBruhatSocle n₁ m K) ≤ splitBruhatSocle n₁ m K := by
    unfold splitBruhatSocle
    rw [Finsupp.lmapDomain_supported]
    apply Finsupp.supported_mono
    rintro _ ⟨M, hM, rfl⟩
    change (splitSiegelMat P * M * splitSiegelMat Q).rank ≤ n₁
    rw [Matrix.rank_mul_eq_left_of_isUnit_det (splitSiegelMat Q) _ (isUnit_splitSiegelMat_det Q),
      Matrix.rank_mul_eq_right_of_isUnit_det (splitSiegelMat P) M (isUnit_splitSiegelMat_det P)]
    exact hM
  exact hmap (Submodule.mem_map_of_mem hf)

/-- Over any nontrivial commutative ring, `1 : Matrix (Fin m) (Fin m) K` has column-space
dimension `m`. -/
theorem finrank_range_mulVecLin_one (m : ℕ) (K : Type*) [CommRing K] [Nontrivial K] :
    Module.finrank K (LinearMap.range (Matrix.mulVecLin (1 : Matrix (Fin m) (Fin m) K))) = m := by
  change (1 : Matrix (Fin m) (Fin m) K).rank = m
  rw [Matrix.rank_one, Fintype.card_fin]

/-- Explicit non-membership of `1 : Matrix (Fin m) (Fin m) K` in `{Y * X | X Y}` for
`1 ≤ n < m`. -/
theorem one_not_mem_splitMomentMap_subcrit {n m : ℕ} (K : Type*) [CommRing K] [Nontrivial K]
    [StrongRankCondition K] (hn : 1 ≤ n) (hnm : n < m) :
    ¬ ∃ (X : Matrix (Fin n) (Fin m) K) (Y : Matrix (Fin m) (Fin n) K), splitMomentMap X Y = 1 := by
  have : 1 ≤ n := hn
  rintro ⟨X, Y, hXY⟩
  have hle := mulVecLin_range_finrank_le X Y
  rw [hXY, finrank_range_mulVecLin_one m K] at hle
  omega

/-- Strict non-surjectivity of `splitCellEval n m K` and non-membership of `Finsupp.single 1 1`
when `1 ≤ n < m`. -/
theorem not_surjective_splitCellEval_subcrit {n m : ℕ} (K : Type*) [Field K]
    (hn : 1 ≤ n) (hnm : n < m) :
    ¬ Function.Surjective (splitCellEval n m K) ∧
      Finsupp.single (1 : Matrix (Fin m) (Fin m) K) (1 : K) ∉
        LinearMap.range (splitCellEval n m K) := by
  have hnotmem : Finsupp.single (1 : Matrix (Fin m) (Fin m) K) (1 : K) ∉
      LinearMap.range (splitCellEval n m K) := by
    rw [range_splitCellEval_eq_socle, splitCellSocle, Finsupp.mem_supported]
    intro hsub
    have hin : (1 : Matrix (Fin m) (Fin m) K) ∈
        (Finsupp.single (1 : Matrix (Fin m) (Fin m) K) (1 : K)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
      exact one_ne_zero
    have hrank : (1 : Matrix (Fin m) (Fin m) K).rank ≤ n := hsub hin
    rw [Matrix.rank_one, Fintype.card_fin] at hrank
    have : 1 ≤ n := hn
    omega
  exact ⟨fun hsurj => hnotmem (hsurj (Finsupp.single 1 1)), hnotmem⟩

/-- In the subcritical range `1 ≤ n < 2 * m` (`1 ≤ m`), no Weyl cell generator
`Finsupp.single (bruhatWeylRep m K r) 1` (`r ≤ m`) lies in `splitBruhatSocle n m K`. -/
theorem weylRep_not_mem_socle_subcrit {n m r : ℕ} (K : Type*) [Field K]
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hsub : n < 2 * m) (hr : r ≤ m) :
    Finsupp.single (bruhatWeylRep m K r) (1 : K) ∉ splitBruhatSocle n m K := by
  have : 1 ≤ m ∧ 1 ≤ n ∧ r ≤ m := ⟨hm, hn, hr⟩
  rw [splitBruhatSocle, Finsupp.mem_supported]
  intro hle
  have hin : bruhatWeylRep m K r ∈
      (Finsupp.single (bruhatWeylRep m K r) (1 : K)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero
  have hrank : (bruhatWeylRep m K r).rank ≤ n := hle hin
  rw [(bruhatWeylRep_det_and_rank m K r).2] at hrank
  omega

/-- **Kudla–Sweet Theorem 1.3(b) (Split Subcritical Socle Identification and Properness)**:
when `1 ≤ m`, `1 ≤ n`, and `n < 2 * m`, `LinearMap.range (splitSectionEval n m K)` equals the
strictly proper Siegel-invariant socle `splitBruhatSocle n m K`, so `splitSectionEval` is not
surjective. -/
theorem kudla_sweet_split_subcrit {n m : ℕ} (K : Type*) [Field K]
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hsub : n < 2 * m) :
    LinearMap.range (splitSectionEval n m K) = splitBruhatSocle n m K ∧
      splitBruhatSocle n m K < ⊤ ∧
      ¬ Function.Surjective (splitSectionEval n m K) := by
  have hrange := range_splitSectionEval_eq_socle n m K
  have hnotmem := weylRep_not_mem_socle_subcrit K hm hn hsub (le_refl m)
  have hlt : splitBruhatSocle n m K < ⊤ :=
    lt_of_le_not_ge le_top (fun hge => hnotmem (hge Submodule.mem_top))
  refine ⟨hrange, hlt, fun hsurj => ?_⟩
  have htop : LinearMap.range (splitSectionEval n m K) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange] at htop
  exact ne_of_lt hlt htop

/-! ### 6. Closed Ground Verifications and Sharpness Counterexamples -/

/-- First closed ground producer for `SplitSiegelBlock 2 ℚ`: unipotent shear with entry `3`. -/
def splitUnipotentTwo : SplitSiegelBlock 2 ℚ where
  upperLeft := 1
  upperRight := Matrix.of (fun i j : Fin 2 => if i.1 < j.1 then (3 : ℚ) else 1)
  lowerRight := 1

/-- Second closed ground producer for `SplitSiegelBlock 2 ℚ`: Levi-and-shear element `diag(2, 3)`
and `diag(5, 2)`. -/
def splitLeviTwo : SplitSiegelBlock 2 ℚ where
  upperLeft := splitDiagUnit (fun i : Fin 2 =>
    if i.1 = 0 then Units.mk0 (2 : ℚ) (by norm_num) else Units.mk0 (3 : ℚ) (by norm_num))
  upperRight := Matrix.of (fun i j : Fin 2 => ((i.1 + j.1 + 1 : ℕ) : ℚ))
  lowerRight := splitDiagUnit (fun i : Fin 2 =>
    if i.1 = 0 then Units.mk0 (5 : ℚ) (by norm_num) else Units.mk0 (2 : ℚ) (by norm_num))

/-- Ground verification exercising `splitUnipotentTwo`, `splitLeviTwo`, and all three fields of
`SplitSiegelBlock`. -/
theorem splitUnipotentTwo_ne_leviTwo :
    splitUnipotentTwo ≠ splitLeviTwo ∧ splitUnipotentTwo.upperRight 0 1 = 3 ∧
      splitLeviTwo.upperLeft.val 0 0 = 2 ∧ splitLeviTwo.lowerRight.val 0 0 = 5 := by
  refine ⟨fun heq => ?_, by simp [splitUnipotentTwo], rfl, rfl⟩
  have h00 := congr_fun (congr_fun (congr_arg (fun P => P.upperLeft.val) heq) 0) 0
  rw [show splitUnipotentTwo.upperLeft.val 0 0 = 1 from rfl,
    show splitLeviTwo.upperLeft.val 0 0 = 2 from rfl] at h00
  norm_num at h00

/-- Ground verification proving non-commutativity of `SplitSiegelBlock 2 ℚ`, determinant `60`, and
Bruhat rank `0`. -/
theorem splitSiegelTwo_noncomm_det :
    splitUnipotentTwo * splitLeviTwo ≠ splitLeviTwo * splitUnipotentTwo ∧
      (splitSiegelMat splitLeviTwo).det = 60 ∧
      splitBruhatRank (splitSiegelMat (splitUnipotentTwo * splitLeviTwo)) = 0 := by
  refine ⟨fun hcomm => ?_, ?_, ?_⟩
  · have h00 := congr_fun (congr_fun (congr_arg SplitSiegelBlock.upperRight hcomm) 0) 0
    change (splitUnipotentTwo.upperLeft.val * splitLeviTwo.upperRight +
        splitUnipotentTwo.upperRight * splitLeviTwo.lowerRight.val) 0 0 =
      (splitLeviTwo.upperLeft.val * splitUnipotentTwo.upperRight +
        splitLeviTwo.upperRight * splitUnipotentTwo.lowerRight.val) 0 0 at h00
    simp only [splitUnipotentTwo, splitLeviTwo, splitDiagUnit, Units.val_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.diagonal_apply] at h00
    norm_num at h00
  · rw [splitSiegelMat_det, splitLeviTwo, splitDiagUnit_det, splitDiagUnit_det,
      Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num
  · unfold splitBruhatRank
    rw [splitLowerLeft_siegelMat, Matrix.rank_zero]

/-- Boundary-stable `n = 4, m = 2` ground producer for `SplitMomentPair` over `ℚ`. -/
def splitStablePair : SplitMomentPair 4 2 ℚ := splitMomentLift 4 2 (1 : Matrix (Fin 2) (Fin 2) ℚ)

/-- Subcritical `n = 2 < m = 3` ground producer for `SplitMomentPair` over `ℚ`. -/
def splitSubcritPair : SplitMomentPair 2 3 ℚ where
  leftMat := Matrix.of (fun i j => if i.1 = j.1 then 1 else 0)
  rightMat := Matrix.of (fun j i => if j.1 = i.1 then 1 else 0)

/-- Ground verification of `splitStablePair` and its full-rank `2 × 2` moment product `1`. -/
theorem splitStablePair_moment_eq_one :
    splitStablePair.leftMat 0 0 = 1 ∧ splitStablePair.rightMat 0 0 = 1 ∧
      splitPairMoment splitStablePair = 1 ∧ (splitPairMoment splitStablePair).rank = 2 := by
  have hmom : splitPairMoment splitStablePair = 1 :=
    splitPairMoment_lift (by decide : 2 ≤ 4) (1 : Matrix (Fin 2) (Fin 2) ℚ)
  refine ⟨rfl, rfl, hmom, ?_⟩
  rw [hmom, Matrix.rank_one, Fintype.card_fin]

/-- Ground verification of `splitSubcritPair` and its rank-`2` moment image in `M_{3, 3}(ℚ)`. -/
theorem splitSubcritPair_rank_two :
    splitSubcritPair.leftMat 1 1 = 1 ∧ splitSubcritPair.rightMat 1 1 = 1 ∧
      splitPairMoment splitSubcritPair ≠ 1 ∧ (splitPairMoment splitSubcritPair).rank = 2 := by
  have hproj : splitPairMoment splitSubcritPair = splitRankProj 3 ℚ 2 := by
    ext i j
    unfold splitPairMoment splitMomentMap splitSubcritPair splitRankProj
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp
      · simp
      · simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      by_cases hi0 : i.1 = 0
      · simp [hi0, show ¬ (0 = j.1) from hi0 ▸ hne]
      · by_cases hi1 : i.1 = 1
        · simp [hi1, show ¬ (1 = j.1) from hi1 ▸ hne]
        · simp [hi0, hi1]
  have hrank : (splitPairMoment splitSubcritPair).rank = 2 :=
    hproj.symm ▸ splitRankProj_rank ℚ (by decide : 2 ≤ 3)
  refine ⟨rfl, rfl, fun hone => ?_, hrank⟩
  rw [hone, Matrix.rank_one, Fintype.card_fin] at hrank
  omega

/-- Concrete subcritical sharpness at `n = 1 < m = 2` over `ℚ`: `1 ∉ Set.range splitPairMoment` and
neither `splitCellEval 1 2 ℚ` nor `splitSectionEval 1 2 ℚ` is surjective. -/
theorem one_not_mem_moment_one_two_rat :
    (1 : Matrix (Fin 2) (Fin 2) ℚ) ∉ Set.range (splitPairMoment (n := 1) (m := 2) (K := ℚ)) ∧
      ¬ Function.Surjective (splitCellEval 1 2 ℚ) ∧
      ¬ Function.Surjective (splitSectionEval 1 2 ℚ) :=
  ⟨fun ⟨p, hp⟩ => one_not_mem_splitMomentMap_subcrit ℚ (by decide : 1 ≤ 1) (by decide : 1 < 2)
      ⟨p.leftMat, p.rightMat, hp⟩,
    (not_surjective_splitCellEval_subcrit ℚ (by decide : 1 ≤ 1) (by decide : 1 < 2)).1,
    (kudla_sweet_split_subcrit ℚ (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
      (by decide : 1 < 2 * 2)).2.2⟩

/-- Intermediate-range sharpness at `m = 2, n = 3 < 2 * m = 4` vs. boundary `n = 4` over `ℚ`. -/
theorem boundary_separation_three_four_rat :
    Function.Surjective (splitCellEval 3 2 ℚ) ∧ ¬ Function.Surjective (splitSectionEval 3 2 ℚ) ∧
      Function.Surjective (splitSectionEval 4 2 ℚ) :=
  ⟨(splitCellEval_surjective_of_le ℚ (by decide : 2 ≤ 3)).1,
    (kudla_sweet_split_subcrit ℚ (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)
      (by decide : 3 < 2 * 2)).2.2,
    (split_section_eval_surjective ℚ (by decide : 1 ≤ 2) (by decide : 2 * 2 ≤ 4)).1⟩

/-- Bruhat pole sharpness: when `2 * s + m - j = 0`, `splitEulerDenom` and `splitNormFactor`
vanish. -/
theorem splitEulerDenom_eq_zero_at_pole {m : ℕ} {s q : ℝ} (j : Fin m)
    (hpole : 2 * s + (m : ℝ) - (j.1 : ℝ) = 0) :
    splitEulerDenom m s q j = 0 ∧ splitNormFactor m s q = 0 := by
  have hd : splitEulerDenom m s q j = 0 := by
    unfold splitEulerDenom
    rw [hpole, neg_zero, Real.rpow_zero, sub_self]
  refine ⟨hd, Finset.prod_eq_zero (Finset.mem_univ j) ?_⟩
  unfold splitEulerTerm
  rw [hd, inv_zero]

/-- Degenerate residue base `q = 1` sharpness: `splitEulerDenom m s 1 j = 0` for every `j`. -/
theorem splitEulerDenom_q_eq_one_zero (m : ℕ) (s : ℝ) (j : Fin m) :
    splitEulerDenom m s 1 j = 0 := by
  unfold splitEulerDenom
  rw [Real.one_rpow, sub_self]

/-- Closed ground check of Bruhat pole sharpness, `q = 1` vanishing, and orbital ratio `18`. -/
theorem splitEuler_and_orbit_ground :
    splitEulerDenom 2 (splitCriticalExp 0 2) 2 ⟨0, by decide⟩ = 0 ∧
      splitNormFactor 2 (splitCriticalExp 4 2) 1 = 0 ∧ bruhatOrbitRatio 2 0 2 = 18 := by
  have hpole : 2 * splitCriticalExp 0 2 + (2 : ℝ) - ((⟨0, by decide⟩ : Fin 2).1 : ℝ) = 0 := by
    unfold splitCriticalExp
    norm_num
  refine ⟨(splitEulerDenom_eq_zero_at_pole ⟨0, by decide⟩ hpole).1,
    Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) ?_, ?_⟩
  · unfold splitEulerTerm
    rw [splitEulerDenom_q_eq_one_zero, inv_zero]
  · rw [bruhatOrbitRatio_eq_nat_pow (by decide : 0 ≤ 2) (by decide : 2 ≤ 2)]
    norm_num

end RepresentationTheory.PadicGroups.SplitOrbitFiltration
