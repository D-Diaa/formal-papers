module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fock Pluriharmonic Operators and Compact Highest-Weight Pairing for Unitary Dual Pairs

For any real unitary reductive dual pair `(U(p, q), U(r, s))` inside a real symplectic group, the
infinitesimal oscillator representation acts on the polynomial Fock algebra over four matrix blocks
of variables corresponding to the maximal compact subgroups `K = U(p) × U(q)` and
`K' = U(r) × U(s)` (Howe, *J. Amer. Math. Soc.* **2** (1989), §3, and Paul, *J. Funct. Anal.*
**159** (1998), Theorem 1.4 and §2).

1. **Four-block Fock variables, bi-commutant actions, and Gram invariants**:
   `FockIdx`, `zPlusPlus`, `zPlusMinus`, `zMinusPlus`, `zMinusMinus`, `FockBlockMat`, covariant
   and contragredient actions `leftAct` and `rightAct`, bi-commutant associativity
   `leftAct_rightAct_comm`, invariant Gram matrices `gramPlus`, `gramMinus`, `dualGramLeft`,
   `dualGramRight`, and seesaw-symmetric scalar bi-invariant `biGramTrace`.
2. **Contracted second-order harmonic differential operators**:
   genuine `MvPolynomial.pderiv` contractions `laplacianPlus`, `laplacianMinus`,
   `dualLaplacianLeft`, `dualLaplacianRight`, pairwise operator commutativity, joint harmonic
   submodule `jointHarmonicSubmod` and predicate `IsJointHarmonic`, derivation stability
   `isJointHarmonic_pderiv`, harmonicity of powers and `2 × 2` minors `detTwoPlus`, and
   characteristic-zero non-vanishing `(p : R) ≠ 0` on `traceQuadPlus`.
3. **Paul's Theorem 1.4 highest-weight pairing and metaplectic determinant shifts**:
   dominant `Antitone` splices `spliceWeight`, partition quadruples `HarmonicYoungQuad`, explicit
   `(K, K')` weight pairs `muWeightPair` and `nuWeightPair`, unique partner determination (`∃!`) in
   `paul_partner_existsUnique`, seesaw involution `swapQuad`, and metaplectic shifts
   `shiftedMuPlus`, `shiftedMuMinus`, `shiftedNuPlus`, `shiftedNuMinus` with parity integrality
   criterion `shiftedMuPlus_int_iff`.
4. **Witt tower first occurrence, harmonic degree minimality, ground instances, and obstructions**:
   exact Witt-tower threshold `firstOccStep` (`witt_occurrence_iff`), monotonicity, minimality,
   stable-range bound `p + q`, exact `L¹` degree conservation `mu_natAbs_eq_nu_natAbs`, strict
   radial degree gap `harmonicDeg_lt_radialBoost`, closed rational ground producers, and sharp
   rank, trace-Laplacian, support-overlap, reversal, and odd-rank parity obstructions.
-/

@[expose] public section

namespace RepresentationTheory.WeilRepresentation.FockHarmonicPairing

/-! ### 1. Four-Block Fock Variable Index and Coordinate Monomials -/

/-- Four-block variable index `(p × r) ⊔ (p × s) ⊔ (q × r) ⊔ (q × s)` for `(U(p,q), U(r,s))`. -/
def FockIdx (p q r s : ℕ) : Type :=
  ((Fin p × Fin r) ⊕ (Fin p × Fin s)) ⊕ ((Fin q × Fin r) ⊕ (Fin q × Fin s))

/-- Decidable equality on `FockIdx p q r s`. -/
scoped instance instFockDecidable (p q r s : ℕ) : DecidableEq (FockIdx p q r s) := by
  unfold FockIdx
  infer_instance
/-- Finite enumeration of `FockIdx p q r s`. -/
scoped instance instFockFintype (p q r s : ℕ) : Fintype (FockIdx p q r s) := by
  unfold FockIdx
  infer_instance
/-- Total number of Fock polynomial variables equals `(p + q) * (r + s)`. -/
theorem fockIdx_card (p q r s : ℕ) :
    Fintype.card (FockIdx p q r s) = (p + q) * (r + s) := by
  change Fintype.card (((Fin p × Fin r) ⊕ (Fin p × Fin s)) ⊕
    ((Fin q × Fin r) ⊕ (Fin q × Fin s))) = (p + q) * (r + s)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring
/-- Variable index `(i, a)` in the upper-left `(+, +)` block `Fin p × Fin r`. -/
def idxPlusPlus {p q r s : ℕ} (i : Fin p) (a : Fin r) : FockIdx p q r s := Sum.inl (Sum.inl (i, a))
/-- Variable index `(i, b)` in the upper-right `(+, -)` block `Fin p × Fin s`. -/
def idxPlusMinus {p q r s : ℕ} (i : Fin p) (b : Fin s) : FockIdx p q r s := Sum.inl (Sum.inr (i, b))
/-- Variable index `(j, a)` in the lower-left `(-, +)` block `Fin q × Fin r`. -/
def idxMinusPlus {p q r s : ℕ} (j : Fin q) (a : Fin r) : FockIdx p q r s := Sum.inr (Sum.inl (j, a))
/-- Variable index `(j, b)` in the lower-right `(-, -)` block `Fin q × Fin s`. -/
def idxMinusMinus {p q r s : ℕ} (j : Fin q) (b : Fin s) : FockIdx p q r s :=
  Sum.inr (Sum.inr (j, b))
/-- Injectivity of the `(+, +)` block index constructor on `Fin p × Fin r`. -/
theorem idxPlusPlus_injective (p q r s : ℕ) :
    Function.Injective (fun x : Fin p × Fin r => idxPlusPlus (q := q) (s := s) x.1 x.2) := by
  rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hxy
  exact Sum.inl.inj (Sum.inl.inj hxy)
/-- Injectivity of the `(+, -)` block index constructor on `Fin p × Fin s`. -/
theorem idxPlusMinus_injective (p q r s : ℕ) :
    Function.Injective (fun x : Fin p × Fin s => idxPlusMinus (q := q) (r := r) x.1 x.2) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hxy
  exact Sum.inr.inj (Sum.inl.inj hxy)
/-- Injectivity of the `(-, +)` block index constructor on `Fin q × Fin r`. -/
theorem idxMinusPlus_injective (p q r s : ℕ) :
    Function.Injective (fun x : Fin q × Fin r => idxMinusPlus (p := p) (s := s) x.1 x.2) := by
  rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ hxy
  exact Sum.inl.inj (Sum.inr.inj hxy)
/-- Injectivity of the `(-, -)` block index constructor on `Fin q × Fin s`. -/
theorem idxMinusMinus_injective (p q r s : ℕ) :
    Function.Injective (fun x : Fin q × Fin s => idxMinusMinus (p := p) (r := r) x.1 x.2) := by
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ hxy
  exact Sum.inr.inj (Sum.inr.inj hxy)
private theorem idxPlusPlus_ne_pm {p q r s : ℕ} (i₁ i₂ : Fin p) (a : Fin r) (b : Fin s) :
    idxPlusPlus (q := q) (s := s) i₁ a ≠ idxPlusMinus i₂ b :=
  fun h => Sum.inl_ne_inr (Sum.inl.inj h)
private theorem idxPlusPlus_ne_mp {p q r s : ℕ} (i : Fin p) (j : Fin q) (a₁ a₂ : Fin r) :
    idxPlusPlus (s := s) i a₁ ≠ idxMinusPlus j a₂ := fun h => nomatch h
private theorem idxMinusMinus_ne_pm {p q r s : ℕ} (j : Fin q) (i : Fin p) (b₁ b₂ : Fin s) :
    idxMinusMinus (r := r) j b₁ ≠ idxPlusMinus i b₂ := fun h => nomatch h
private theorem idxMinusMinus_ne_mp {p q r s : ℕ} (j₁ j₂ : Fin q) (b : Fin s) (a : Fin r) :
    idxMinusMinus (p := p) j₁ b ≠ idxMinusPlus j₂ a :=
  fun h => Sum.inr_ne_inl (Sum.inr.inj h)
/-- Coordinate generator `z_{+,+}(i, a)` in the Fock polynomial algebra. -/
noncomputable def zPlusPlus (p q r s : ℕ) (R : Type*) [CommSemiring R]
    (i : Fin p) (a : Fin r) : MvPolynomial (FockIdx p q r s) R := MvPolynomial.X (idxPlusPlus i a)
/-- Coordinate generator `z_{+,-}(i, b)` in the Fock polynomial algebra. -/
noncomputable def zPlusMinus (p q r s : ℕ) (R : Type*) [CommSemiring R]
    (i : Fin p) (b : Fin s) : MvPolynomial (FockIdx p q r s) R := MvPolynomial.X (idxPlusMinus i b)
/-- Coordinate generator `z_{-,+}(j, a)` in the Fock polynomial algebra. -/
noncomputable def zMinusPlus (p q r s : ℕ) (R : Type*) [CommSemiring R]
    (j : Fin q) (a : Fin r) : MvPolynomial (FockIdx p q r s) R := MvPolynomial.X (idxMinusPlus j a)
/-- Coordinate generator `z_{-,-}(j, b)` in the Fock polynomial algebra. -/
noncomputable def zMinusMinus (p q r s : ℕ) (R : Type*) [CommSemiring R]
    (j : Fin q) (b : Fin s) : MvPolynomial (FockIdx p q r s) R := MvPolynomial.X (idxMinusMinus j b)

/-! ### 2. Concrete Four-Block Matrix Space, Bi-Commutant Actions, and Gram Pairings -/
/-- Four-block Fock matrix configuration `(Z_{+,+}, Z_{+,-}, Z_{-,+}, Z_{-,-})` over `R`. -/
structure FockBlockMat (p q r s : ℕ) (R : Type*) where
  /-- Upper-left `p × r` block `Z_{+,+}`. -/
  zpp : Matrix (Fin p) (Fin r) R
  /-- Upper-right `p × s` block `Z_{+,-}`. -/
  zpm : Matrix (Fin p) (Fin s) R
  /-- Lower-left `q × r` block `Z_{-,+}`. -/
  zmp : Matrix (Fin q) (Fin r) R
  /-- Lower-right `q × s` block `Z_{-,-}`. -/
  zmm : Matrix (Fin q) (Fin s) R
/-- Extensionality of four-block Fock matrix configurations across all four blocks. -/
@[scoped ext]
theorem FockBlockMat.ext {p q r s : ℕ} {R : Type*} {M N : FockBlockMat p q r s R}
    (hpp : M.zpp = N.zpp) (hpm : M.zpm = N.zpm)
    (hmp : M.zmp = N.zmp) (hmm : M.zmm = N.zmm) : M = N := by
  cases M
  cases N
  congr
/-- Unpacks `FockBlockMat p q r s R` into `M_{p,r}(R) × M_{p,s}(R) × M_{q,r}(R) × M_{q,s}(R)`. -/
def toBlockProd {p q r s : ℕ} {R : Type*} (M : FockBlockMat p q r s R) :
    Matrix (Fin p) (Fin r) R × Matrix (Fin p) (Fin s) R ×
      Matrix (Fin q) (Fin r) R × Matrix (Fin q) (Fin s) R :=
  (M.zpp, M.zpm, M.zmp, M.zmm)
/-- Packs an explicit four-fold matrix product into `FockBlockMat p q r s R`. -/
def ofBlockProd {p q r s : ℕ} {R : Type*}
    (T : Matrix (Fin p) (Fin r) R × Matrix (Fin p) (Fin s) R ×
      Matrix (Fin q) (Fin r) R × Matrix (Fin q) (Fin s) R) : FockBlockMat p q r s R :=
  ⟨T.1, T.2.1, T.2.2.1, T.2.2.2⟩
/-- Packing after unpacking recovers any four-block Fock matrix configuration. -/
@[scoped simp]
theorem ofBlockProd_toBlockProd {p q r s : ℕ} {R : Type*} (M : FockBlockMat p q r s R) :
    ofBlockProd (toBlockProd M) = M := by
  cases M
  rfl
/-- Unpacking after packing recovers any four-fold matrix product element. -/
@[scoped simp]
theorem toBlockProd_ofBlockProd {p q r s : ℕ} {R : Type*}
    (T : Matrix (Fin p) (Fin r) R × Matrix (Fin p) (Fin s) R ×
      Matrix (Fin q) (Fin r) R × Matrix (Fin q) (Fin s) R) :
    toBlockProd (ofBlockProd T) = T := by
  rcases T with ⟨A, B, C, D⟩
  rfl
/-- Left `GL_p(R) × GL_q(R)` action on `FockBlockMat p q r s R`. -/
def leftAct {p q r s : ℕ} {R : Type*} [CommRing R]
    (u : Matrix.GeneralLinearGroup (Fin p) R × Matrix.GeneralLinearGroup (Fin q) R)
    (M : FockBlockMat p q r s R) : FockBlockMat p q r s R where
  zpp := u.1.val * M.zpp
  zpm := (u.1⁻¹).val.transpose * M.zpm
  zmp := (u.2⁻¹).val.transpose * M.zmp
  zmm := u.2.val * M.zmm
/-- Right `GL_r(R) × GL_s(R)` action on `FockBlockMat p q r s R`. -/
def rightAct {p q r s : ℕ} {R : Type*} [CommRing R] (M : FockBlockMat p q r s R)
    (v : Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R) :
    FockBlockMat p q r s R where
  zpp := M.zpp * v.1.val
  zpm := M.zpm * (v.2⁻¹).val.transpose
  zmp := M.zmp * (v.1⁻¹).val.transpose
  zmm := M.zmm * v.2.val
/-- Identity law for the left `GL_p(R) × GL_q(R)` action on `FockBlockMat`. -/
@[scoped simp]
theorem leftAct_one {p q r s : ℕ} {R : Type*} [CommRing R]
    (M : FockBlockMat p q r s R) : leftAct 1 M = M :=
  FockBlockMat.ext (by simp [leftAct]) (by simp [leftAct]) (by simp [leftAct]) (by simp [leftAct])
/-- Covariant group action law `leftAct (u₁ * u₂) M = leftAct u₁ (leftAct u₂ M)`. -/
theorem leftAct_mul {p q r s : ℕ} {R : Type*} [CommRing R]
    (u₁ u₂ : Matrix.GeneralLinearGroup (Fin p) R × Matrix.GeneralLinearGroup (Fin q) R)
    (M : FockBlockMat p q r s R) : leftAct (u₁ * u₂) M = leftAct u₁ (leftAct u₂ M) :=
  FockBlockMat.ext (by simp [leftAct, Units.val_mul, Matrix.mul_assoc])
    (by simp [leftAct, mul_inv_rev, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc])
    (by simp [leftAct, mul_inv_rev, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc])
    (by simp [leftAct, Units.val_mul, Matrix.mul_assoc])
/-- Identity law for the right `GL_r(R) × GL_s(R)` action on `FockBlockMat`. -/
@[scoped simp]
theorem rightAct_one {p q r s : ℕ} {R : Type*} [CommRing R]
    (M : FockBlockMat p q r s R) : rightAct M 1 = M :=
  FockBlockMat.ext (by simp [rightAct]) (by simp [rightAct])
    (by simp [rightAct]) (by simp [rightAct])
/-- Right group action law `rightAct M (v₁ * v₂) = rightAct (rightAct M v₁) v₂`. -/
theorem rightAct_mul {p q r s : ℕ} {R : Type*} [CommRing R] (M : FockBlockMat p q r s R)
    (v₁ v₂ : Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R) :
    rightAct M (v₁ * v₂) = rightAct (rightAct M v₁) v₂ :=
  FockBlockMat.ext (by simp [rightAct, Units.val_mul, Matrix.mul_assoc])
    (by simp [rightAct, mul_inv_rev, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc])
    (by simp [rightAct, mul_inv_rev, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc])
    (by simp [rightAct, Units.val_mul, Matrix.mul_assoc])
/-- Bi-commutant associativity between `leftAct` and `rightAct` on `FockBlockMat`. -/
theorem leftAct_rightAct_comm {p q r s : ℕ} {R : Type*} [CommRing R]
    (u : Matrix.GeneralLinearGroup (Fin p) R × Matrix.GeneralLinearGroup (Fin q) R)
    (M : FockBlockMat p q r s R)
    (v : Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R) :
    leftAct u (rightAct M v) = rightAct (leftAct u M) v :=
  FockBlockMat.ext (by simp [leftAct, rightAct, Matrix.mul_assoc])
    (by simp [leftAct, rightAct, Matrix.mul_assoc])
    (by simp [leftAct, rightAct, Matrix.mul_assoc])
    (by simp [leftAct, rightAct, Matrix.mul_assoc])
/-- Positive `K`-invariant `r × s` Gram contraction `Z_{+,+}ᵀ * Z_{+,-}`. -/
def gramPlus {p q r s : ℕ} {R : Type*} [CommRing R]
    (M : FockBlockMat p q r s R) : Matrix (Fin r) (Fin s) R := M.zpp.transpose * M.zpm
/-- Negative `K`-invariant `r × s` Gram contraction `Z_{-,+}ᵀ * Z_{-,-}`. -/
def gramMinus {p q r s : ℕ} {R : Type*} [CommRing R]
    (M : FockBlockMat p q r s R) : Matrix (Fin r) (Fin s) R := M.zmp.transpose * M.zmm
/-- Left `K'`-invariant `p × q` Gram contraction `Z_{+,+} * Z_{-,+}ᵀ`. -/
def dualGramLeft {p q r s : ℕ} {R : Type*} [CommRing R]
    (M : FockBlockMat p q r s R) : Matrix (Fin p) (Fin q) R := M.zpp * M.zmp.transpose
/-- Right `K'`-invariant `p × q` Gram contraction `Z_{+,-} * Z_{-,-}ᵀ`. -/
def dualGramRight {p q r s : ℕ} {R : Type*} [CommRing R]
    (M : FockBlockMat p q r s R) : Matrix (Fin p) (Fin q) R := M.zpm * M.zmm.transpose
/-- Bi-invariant scalar trace contraction `tr((Z_{+,+}ᵀ Z_{+,-}) (Z_{-,+}ᵀ Z_{-,-})ᵀ)`. -/
def biGramTrace {p q r s : ℕ} {R : Type*} [CommRing R] (M : FockBlockMat p q r s R) : R :=
  Matrix.trace (gramPlus M * (gramMinus M).transpose)
/-- Exact invariance of `gramPlus` under the left `GL_p(R) × GL_q(R)` action. -/
@[scoped simp]
theorem gramPlus_leftAct {p q r s : ℕ} {R : Type*} [CommRing R]
    (u : Matrix.GeneralLinearGroup (Fin p) R × Matrix.GeneralLinearGroup (Fin q) R)
    (M : FockBlockMat p q r s R) : gramPlus (leftAct u M) = gramPlus M := by
  unfold gramPlus leftAct
  dsimp only
  have hinv := Units.inv_mul u.1
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc u.1.val.transpose,
    ← Matrix.transpose_mul, hinv, Matrix.transpose_one, Matrix.one_mul]
/-- Exact invariance of `gramMinus` under the left `GL_p(R) × GL_q(R)` action. -/
@[scoped simp]
theorem gramMinus_leftAct {p q r s : ℕ} {R : Type*} [CommRing R]
    (u : Matrix.GeneralLinearGroup (Fin p) R × Matrix.GeneralLinearGroup (Fin q) R)
    (M : FockBlockMat p q r s R) : gramMinus (leftAct u M) = gramMinus M := by
  unfold gramMinus leftAct
  dsimp only
  have hinv := Units.inv_mul u.2
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ u.2.val, hinv, Matrix.one_mul]
/-- Exact invariance of `dualGramLeft` under the right `GL_r(R) × GL_s(R)` action. -/
@[scoped simp]
theorem dualGramLeft_rightAct {p q r s : ℕ} {R : Type*} [CommRing R] (M : FockBlockMat p q r s R)
    (v : Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R) :
    dualGramLeft (rightAct M v) = dualGramLeft M := by
  unfold dualGramLeft rightAct
  dsimp only
  have hmul := Units.mul_inv v.1
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc v.1.val, hmul, Matrix.one_mul]
/-- Exact invariance of `dualGramRight` under the right `GL_r(R) × GL_s(R)` action. -/
@[scoped simp]
theorem dualGramRight_rightAct {p q r s : ℕ} {R : Type*} [CommRing R] (M : FockBlockMat p q r s R)
    (v : Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R) :
    dualGramRight (rightAct M v) = dualGramRight M := by
  unfold dualGramRight rightAct
  dsimp only
  have hmul := Units.mul_inv v.2
  rw [Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ v.2.val.transpose, ← Matrix.transpose_mul, hmul,
    Matrix.transpose_one, Matrix.one_mul]
/-- Seesaw trace duality between `(gramPlus, gramMinus)` and `(dualGramLeft, dualGramRight)`. -/
theorem biGramTrace_eq_dual {p q r s : ℕ} {R : Type*} [CommRing R] (M : FockBlockMat p q r s R) :
    biGramTrace M = Matrix.trace ((dualGramLeft M).transpose * dualGramRight M) := by
  unfold biGramTrace gramPlus gramMinus dualGramLeft dualGramRight
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc
    Matrix.trace ((M.zpp.transpose * M.zpm) * (M.zmm.transpose * M.zmp))
        = Matrix.trace (M.zpp.transpose * (M.zpm * M.zmm.transpose * M.zmp)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((M.zpm * M.zmm.transpose * M.zmp) * M.zpp.transpose) := by
          rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((M.zpm * M.zmm.transpose) * (M.zmp * M.zpp.transpose)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((M.zmp * M.zpp.transpose) * (M.zpm * M.zmm.transpose)) := by
          rw [Matrix.trace_mul_comm]
/-- Joint `(GL_p × GL_q, GL_r × GL_s)` bi-invariance of `biGramTrace`. -/
theorem biGramTrace_biInvariant {p q r s : ℕ} {R : Type*} [CommRing R]
    (u : Matrix.GeneralLinearGroup (Fin p) R × Matrix.GeneralLinearGroup (Fin q) R)
    (M : FockBlockMat p q r s R)
    (v : Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R) :
    biGramTrace (rightAct (leftAct u M) v) = biGramTrace M := by
  rw [biGramTrace_eq_dual, dualGramLeft_rightAct, dualGramRight_rightAct, ← biGramTrace_eq_dual]
  unfold biGramTrace
  rw [gramPlus_leftAct, gramMinus_leftAct]

/-! ### 3. Contracted Pluriharmonic and Joint `(K, K')`-Harmonic Differential Operators -/
/-- Second-order contracted partial differential operator `∑_{x} ∂_{u(x)} ∘ ∂_{v(x)}`. -/
noncomputable def contractOp {σ : Type*} (R : Type*) {ι : Type*} [CommRing R] [Fintype ι]
    (u v : ι → σ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ∑ x : ι, (MvPolynomial.pderiv (R := R) (u x)).toLinearMap.comp
    (MvPolynomial.pderiv (R := R) (v x)).toLinearMap
/-- Any contracted second-order partial differential operator annihilates constants. -/
theorem contractOp_one {σ : Type*} (R : Type*) {ι : Type*} [CommRing R] [Fintype ι]
    (u v : ι → σ) : contractOp R u v (1 : MvPolynomial σ R) = 0 := by
  simp [contractOp]
/-- Contracted `U(p)`-invariant operator `∑_{i=0}^{p-1} ∂_{z_{+,+}(i,a)} ∘ ∂_{z_{+,-}(i,b)}`. -/
noncomputable def laplacianPlus (p q r s : ℕ) (R : Type*) [CommRing R] (a : Fin r) (b : Fin s) :
    MvPolynomial (FockIdx p q r s) R →ₗ[R] MvPolynomial (FockIdx p q r s) R :=
  contractOp R (fun i : Fin p => idxPlusPlus i a) (fun i : Fin p => idxPlusMinus i b)

/-- Contracted `U(q)`-invariant operator `∑_{j=0}^{q-1} ∂_{z_{-,+}(j,a)} ∘ ∂_{z_{-,-}(j,b)}`. -/
noncomputable def laplacianMinus (p q r s : ℕ) (R : Type*) [CommRing R] (a : Fin r) (b : Fin s) :
    MvPolynomial (FockIdx p q r s) R →ₗ[R] MvPolynomial (FockIdx p q r s) R :=
  contractOp R (fun j : Fin q => idxMinusPlus j a) (fun j : Fin q => idxMinusMinus j b)

/-- Contracted `U(r)`-invariant operator `∑_{a=0}^{r-1} ∂_{z_{+,+}(i,a)} ∘ ∂_{z_{-,+}(j,a)}`. -/
noncomputable def dualLaplacianLeft (p q r s : ℕ) (R : Type*) [CommRing R] (i : Fin p) (j : Fin q) :
    MvPolynomial (FockIdx p q r s) R →ₗ[R] MvPolynomial (FockIdx p q r s) R :=
  contractOp R (fun a : Fin r => idxPlusPlus i a) (fun a : Fin r => idxMinusPlus j a)

/-- Contracted `U(s)`-invariant operator `∑_{b=0}^{s-1} ∂_{z_{+,-}(i,b)} ∘ ∂_{z_{-,-}(j,b)}`. -/
noncomputable def dualLaplacianRight (p q r s : ℕ) (R : Type*) [CommRing R]
    (i : Fin p) (j : Fin q) :
    MvPolynomial (FockIdx p q r s) R →ₗ[R] MvPolynomial (FockIdx p q r s) R :=
  contractOp R (fun b : Fin s => idxPlusMinus i b) (fun b : Fin s => idxMinusMinus j b)
private theorem contractOp_comm {σ R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (u₁ v₁ : ι → σ) (u₂ v₂ : κ → σ) :
    contractOp R u₁ v₁ ∘ₗ contractOp R u₂ v₂ = contractOp R u₂ v₂ ∘ₗ contractOp R u₁ v₁ := by
  apply LinearMap.ext
  intro P
  unfold contractOp
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Derivation.coeFn_coe]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [MvPolynomial.pderiv_comm (v₁ x) (u₂ y), MvPolynomial.pderiv_comm (u₁ x) (u₂ y),
    MvPolynomial.pderiv_comm (v₁ x) (v₂ y), MvPolynomial.pderiv_comm (u₁ x) (v₂ y)]

/-- Any two `U(p)`-harmonic contractions `laplacianPlus` commute on Fock polynomials. -/
theorem laplacianPlus_comm (p q r s : ℕ) (R : Type*) [CommRing R] (a₁ a₂ : Fin r) (b₁ b₂ : Fin s) :
    laplacianPlus p q r s R a₁ b₁ ∘ₗ laplacianPlus p q r s R a₂ b₂ =
      laplacianPlus p q r s R a₂ b₂ ∘ₗ laplacianPlus p q r s R a₁ b₁ :=
  contractOp_comm _ _ _ _

/-- Every `laplacianPlus` contraction commutes with every `laplacianMinus` contraction. -/
theorem laplacianPlus_comm_minus (p q r s : ℕ) (R : Type*) [CommRing R]
    (a₁ a₂ : Fin r) (b₁ b₂ : Fin s) :
    laplacianPlus p q r s R a₁ b₁ ∘ₗ laplacianMinus p q r s R a₂ b₂ =
      laplacianMinus p q r s R a₂ b₂ ∘ₗ laplacianPlus p q r s R a₁ b₁ :=
  contractOp_comm _ _ _ _

/-- Every `laplacianPlus` contraction commutes with every `dualLaplacianLeft` contraction. -/
theorem laplacianPlus_comm_dual (p q r s : ℕ) (R : Type*) [CommRing R]
    (a : Fin r) (b : Fin s) (i : Fin p) (j : Fin q) :
    laplacianPlus p q r s R a b ∘ₗ dualLaplacianLeft p q r s R i j =
      dualLaplacianLeft p q r s R i j ∘ₗ laplacianPlus p q r s R a b :=
  contractOp_comm _ _ _ _

/-- Every `dualLaplacianLeft` contraction commutes with every `dualLaplacianRight` contraction. -/
theorem dualLaplacian_comm (p q r s : ℕ) (R : Type*) [CommRing R] (i₁ i₂ : Fin p) (j₁ j₂ : Fin q) :
    dualLaplacianLeft p q r s R i₁ j₁ ∘ₗ dualLaplacianRight p q r s R i₂ j₂ =
      dualLaplacianRight p q r s R i₂ j₂ ∘ₗ dualLaplacianLeft p q r s R i₁ j₁ :=
  contractOp_comm _ _ _ _

/-- Submodule of jointly `(K, K')`-harmonic Fock polynomials annihilated by all four families. -/
noncomputable def jointHarmonicSubmod (p q r s : ℕ) (R : Type*) [CommRing R] :
    Submodule R (MvPolynomial (FockIdx p q r s) R) :=
  (⨅ (a : Fin r) (b : Fin s), LinearMap.ker (laplacianPlus p q r s R a b)) ⊓
    (⨅ (a : Fin r) (b : Fin s), LinearMap.ker (laplacianMinus p q r s R a b)) ⊓
    ((⨅ (i : Fin p) (j : Fin q), LinearMap.ker (dualLaplacianLeft p q r s R i j)) ⊓
      (⨅ (i : Fin p) (j : Fin q), LinearMap.ker (dualLaplacianRight p q r s R i j)))

/-- Predicate characterizing Fock polynomials annihilated by all `(K, K')`-harmonic contractions. -/
def IsJointHarmonic {p q r s : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (FockIdx p q r s) R) : Prop :=
  (∀ a b, laplacianPlus p q r s R a b P = 0) ∧
    (∀ a b, laplacianMinus p q r s R a b P = 0) ∧
    (∀ i j, dualLaplacianLeft p q r s R i j P = 0) ∧
    (∀ i j, dualLaplacianRight p q r s R i j P = 0)

/-- Membership in `jointHarmonicSubmod` is equivalent to `IsJointHarmonic`. -/
theorem mem_jointHarmonicSubmod_iff {p q r s : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (FockIdx p q r s) R) :
    P ∈ jointHarmonicSubmod p q r s R ↔ IsJointHarmonic P := by
  unfold jointHarmonicSubmod IsJointHarmonic
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  tauto
private theorem contractOp_pderiv_comm {σ R ι : Type*} [CommRing R] [Fintype ι]
    (u v : ι → σ) (w : σ) (P : MvPolynomial σ R) :
    contractOp R u v (MvPolynomial.pderiv w P) = MvPolynomial.pderiv w (contractOp R u v P) := by
  unfold contractOp
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [MvPolynomial.pderiv_comm (v x) w, MvPolynomial.pderiv_comm (u x) w]

/-- Stability of the joint harmonic space under every first-order partial derivative `pderiv w`. -/
theorem isJointHarmonic_pderiv {p q r s : ℕ} {R : Type*} [CommRing R]
    (w : FockIdx p q r s) {P : MvPolynomial (FockIdx p q r s) R}
    (hP : IsJointHarmonic P) : IsJointHarmonic (MvPolynomial.pderiv w P) := by
  rcases hP with ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨fun a b => ?_, fun a b => ?_, fun i j => ?_, fun i j => ?_⟩
  · unfold laplacianPlus
    rw [contractOp_pderiv_comm, ← laplacianPlus, h₁ a b, map_zero]
  · unfold laplacianMinus
    rw [contractOp_pderiv_comm, ← laplacianMinus, h₂ a b, map_zero]
  · unfold dualLaplacianLeft
    rw [contractOp_pderiv_comm, ← dualLaplacianLeft, h₃ i j, map_zero]
  · unfold dualLaplacianRight
    rw [contractOp_pderiv_comm, ← dualLaplacianRight, h₄ i j, map_zero]
private theorem pderiv_X_pow_of_ne {σ R : Type*} [CommRing R] {x y : σ} (hne : x ≠ y) (d : ℕ) :
    MvPolynomial.pderiv y ((MvPolynomial.X x : MvPolynomial σ R) ^ d) = 0 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, MvPolynomial.pderiv_mul, ih, zero_mul, zero_add,
      MvPolynomial.pderiv_X_of_ne hne, mul_zero]
private theorem isJointHarmonic_of_offDiag_zero {p q r s : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (FockIdx p q r s) R}
    (hpm : ∀ (i : Fin p) (b : Fin s), MvPolynomial.pderiv (idxPlusMinus i b) P = 0)
    (hmp : ∀ (j : Fin q) (a : Fin r), MvPolynomial.pderiv (idxMinusPlus j a) P = 0) :
    IsJointHarmonic P := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [laplacianPlus, contractOp, LinearMap.sum_apply, LinearMap.comp_apply,
      Derivation.coeFn_coe]
    exact Finset.sum_eq_zero (fun i _ => by rw [hpm i b, map_zero])
  · simp only [laplacianMinus, contractOp, LinearMap.sum_apply, LinearMap.comp_apply,
      Derivation.coeFn_coe]
    exact Finset.sum_eq_zero (fun j _ => by rw [MvPolynomial.pderiv_comm, hmp j a, map_zero])
  · simp only [dualLaplacianLeft, contractOp, LinearMap.sum_apply, LinearMap.comp_apply,
      Derivation.coeFn_coe]
    exact Finset.sum_eq_zero (fun a _ => by rw [hmp j a, map_zero])
  · simp only [dualLaplacianRight, contractOp, LinearMap.sum_apply, LinearMap.comp_apply,
      Derivation.coeFn_coe]
    exact Finset.sum_eq_zero (fun b _ => by rw [MvPolynomial.pderiv_comm, hpm i b, map_zero])

/-- Pure holomorphic `(+, +)` block powers `z_{+,+}(i₀, a₀)^d` lie in `ker laplacianPlus`. -/
theorem zPlusPlus_pow_mem_ker (p q r s : ℕ) (R : Type*) [CommRing R]
    (i₀ : Fin p) (a₀ a : Fin r) (b : Fin s) (d : ℕ) :
    zPlusPlus p q r s R i₀ a₀ ^ d ∈ LinearMap.ker (laplacianPlus p q r s R a b) :=
  (isJointHarmonic_of_offDiag_zero
    (fun i b' => pderiv_X_pow_of_ne (idxPlusPlus_ne_pm i₀ i a₀ b') d)
    (fun j a' => pderiv_X_pow_of_ne (idxPlusPlus_ne_mp i₀ j a₀ a') d)).1 a b

/-- Every pure `(+, +)` block power `z_{+,+}(i₀, a₀)^d` is jointly `(K, K')`-harmonic. -/
theorem isJointHarmonic_zPlusPow (p q r s : ℕ) (R : Type*) [CommRing R]
    (i₀ : Fin p) (a₀ : Fin r) (d : ℕ) : IsJointHarmonic (zPlusPlus p q r s R i₀ a₀ ^ d) :=
  isJointHarmonic_of_offDiag_zero
    (fun i b => pderiv_X_pow_of_ne (idxPlusPlus_ne_pm i₀ i a₀ b) d)
    (fun j a => pderiv_X_pow_of_ne (idxPlusPlus_ne_mp i₀ j a₀ a) d)

/-- Every pure `(-, -)` block power `z_{-,-}(j₀, b₀)^d` is jointly `(K, K')`-harmonic. -/
theorem isJointHarmonic_zMinusPow (p q r s : ℕ) (R : Type*) [CommRing R]
    (j₀ : Fin q) (b₀ : Fin s) (d : ℕ) : IsJointHarmonic (zMinusMinus p q r s R j₀ b₀ ^ d) :=
  isJointHarmonic_of_offDiag_zero
    (fun i b => pderiv_X_pow_of_ne (idxMinusMinus_ne_pm j₀ i b₀ b) d)
    (fun j a => pderiv_X_pow_of_ne (idxMinusMinus_ne_mp j₀ j b₀ a) d)

/-- Every `(-, +)` generator `z_{-,+}(j₀, a₀)` lies in the kernel of `laplacianPlus`. -/
theorem zMinusPlus_mem_ker_plus (p q r s : ℕ) (R : Type*) [CommRing R]
    (j₀ : Fin q) (a₀ a : Fin r) (b : Fin s) :
    zMinusPlus p q r s R j₀ a₀ ∈ LinearMap.ker (laplacianPlus p q r s R a b) := by
  simp only [LinearMap.mem_ker, laplacianPlus, contractOp, zMinusPlus, LinearMap.sum_apply,
    LinearMap.comp_apply, Derivation.coeFn_coe]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hne : idxMinusPlus (p := p) (s := s) j₀ a₀ ≠ idxPlusMinus i b := fun h => nomatch h
  rw [MvPolynomial.pderiv_X_of_ne hne, map_zero]
/-- Every `(+, -)` generator `z_{+,-}(i₀, b₀)` lies in the kernel of `laplacianMinus`. -/
theorem zPlusMinus_mem_ker_minus (p q r s : ℕ) (R : Type*) [CommRing R]
    (i₀ : Fin p) (b₀ : Fin s) (a : Fin r) (b : Fin s) :
    zPlusMinus p q r s R i₀ b₀ ∈ LinearMap.ker (laplacianMinus p q r s R a b) := by
  simp only [LinearMap.mem_ker, laplacianMinus, contractOp, zPlusMinus, LinearMap.sum_apply,
    LinearMap.comp_apply, Derivation.coeFn_coe]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have hne : idxPlusMinus (q := q) (r := r) i₀ b₀ ≠ idxMinusMinus j b := fun h => nomatch h
  rw [MvPolynomial.pderiv_X_of_ne hne, map_zero]

/-- Holomorphic `2 × 2` minor `z_{+,+}(i₁,a₁) z_{+,+}(i₂,a₂) - z_{+,+}(i₁,a₂) z_{+,+}(i₂,a₁)`. -/
noncomputable def detTwoPlus (p q r s : ℕ) (R : Type*) [CommRing R]
    (i₁ i₂ : Fin p) (a₁ a₂ : Fin r) : MvPolynomial (FockIdx p q r s) R :=
  zPlusPlus p q r s R i₁ a₁ * zPlusPlus p q r s R i₂ a₂ -
    zPlusPlus p q r s R i₁ a₂ * zPlusPlus p q r s R i₂ a₁

/-- Every `2 × 2` minor `detTwoPlus` inside the `(+, +)` block is jointly `(K, K')`-harmonic. -/
theorem isJointHarmonic_detTwoPlus (p q r s : ℕ) (R : Type*) [CommRing R]
    (i₁ i₂ : Fin p) (a₁ a₂ : Fin r) : IsJointHarmonic (detTwoPlus p q r s R i₁ i₂ a₁ a₂) := by
  have hprod : ∀ x₁ x₂ y₁ y₂,
      IsJointHarmonic (zPlusPlus p q r s R x₁ y₁ * zPlusPlus p q r s R x₂ y₂) := by
    intro x₁ x₂ y₁ y₂
    refine isJointHarmonic_of_offDiag_zero (fun i b => ?_) (fun j a => ?_)
    · unfold zPlusPlus
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (idxPlusPlus_ne_pm x₁ i y₁ b),
        MvPolynomial.pderiv_X_of_ne (idxPlusPlus_ne_pm x₂ i y₂ b), zero_mul, mul_zero, add_zero]
    · unfold zPlusPlus
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (idxPlusPlus_ne_mp x₁ j y₁ a),
        MvPolynomial.pderiv_X_of_ne (idxPlusPlus_ne_mp x₂ j y₂ a), zero_mul, mul_zero, add_zero]
  rw [← mem_jointHarmonicSubmod_iff]
  exact Submodule.sub_mem _
    ((mem_jointHarmonicSubmod_iff _).mpr (hprod i₁ i₂ a₁ a₂))
    ((mem_jointHarmonicSubmod_iff _).mpr (hprod i₁ i₂ a₂ a₁))

/-- Mixed `U(p)`-invariant trace quadratic `∑_{i=0}^{p-1} z_{+,+}(i,a) * z_{+,-}(i,b)`. -/
noncomputable def traceQuadPlus (p q r s : ℕ) (R : Type*) [CommRing R]
    (a : Fin r) (b : Fin s) : MvPolynomial (FockIdx p q r s) R :=
  ∑ i : Fin p, zPlusPlus p q r s R i a * zPlusMinus p q r s R i b

/-- Applying `laplacianPlus a b` to `traceQuadPlus a b` yields the constant `(p : R)`. -/
@[scoped simp]
theorem laplacianPlus_traceQuadPlus (p q r s : ℕ) (R : Type*) [CommRing R] (a : Fin r) (b : Fin s) :
    laplacianPlus p q r s R a b (traceQuadPlus p q r s R a b) = MvPolynomial.C (p : R) := by
  unfold laplacianPlus contractOp traceQuadPlus zPlusPlus zPlusMinus
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  have hinner : ∀ i : Fin p,
      MvPolynomial.pderiv (R := R) (idxPlusPlus i a)
        (MvPolynomial.pderiv (R := R) (idxPlusMinus i b)
          (∑ i₀ : Fin p,
            (MvPolynomial.X (idxPlusPlus i₀ a) : MvPolynomial (FockIdx p q r s) R) *
              MvPolynomial.X (idxPlusMinus i₀ b))) = 1 := by
    intro i
    rw [map_sum]
    have hsum : (∑ i₀ : Fin p, MvPolynomial.pderiv (R := R) (idxPlusMinus i b)
        ((MvPolynomial.X (idxPlusPlus i₀ a) : MvPolynomial (FockIdx p q r s) R) *
          MvPolynomial.X (idxPlusMinus i₀ b))) = MvPolynomial.X (idxPlusPlus i a) := by
      rw [Finset.sum_eq_single i]
      · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (idxPlusPlus_ne_pm i i a b),
          MvPolynomial.pderiv_X_self, zero_mul, mul_one, zero_add]
      · intro i₀ _ hne
        have hpm_ne : idxPlusMinus (q := q) (r := r) i₀ b ≠ idxPlusMinus i b :=
          fun heq => hne (congrArg Prod.fst (Sum.inr.inj (Sum.inl.inj heq)))
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (idxPlusPlus_ne_pm i₀ i a b),
          MvPolynomial.pderiv_X_of_ne hpm_ne, zero_mul, mul_zero, add_zero]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    rw [hsum, MvPolynomial.pderiv_X_self]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, map_natCast]

/-- In characteristic zero for `1 ≤ p`, `laplacianPlus a b (traceQuadPlus a b) ≠ 0`. -/
theorem laplacianPlus_traceQuad_ne_zero (p q r s : ℕ) (R : Type*) [CommRing R] [CharZero R]
    (hp : 1 ≤ p) (a : Fin r) (b : Fin s) :
    laplacianPlus p q r s R a b (traceQuadPlus p q r s R a b) ≠ 0 := by
  rw [laplacianPlus_traceQuadPlus]
  intro hzero
  have hp_zero : (p : R) = 0 := by simpa using congrArg MvPolynomial.constantCoeff hzero
  have hp_nat : p = 0 := Nat.cast_eq_zero.mp hp_zero
  omega

/-! ### 4. Dominant `U(n)` Highest Weights and Paul's Theorem 1.4 `(K, K')` Pairing -/

/-- Embeds a top partition index `i : Fin k` into `Fin m` when `k ≤ m`. -/
def topFin {m k : ℕ} (hk : k ≤ m) (i : Fin k) : Fin m := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

/-- Embeds a bottom reversed partition index `j : Fin k` into `Fin m` when `k ≤ m`. -/
def botFin {m k : ℕ} (hk : k ≤ m) (j : Fin k) : Fin m :=
  ⟨if j.val + 1 ≤ m then m - (j.val + 1) else 0, by
    have hj : j.val < k := j.isLt
    split_ifs with hle
    · omega
    · omega⟩
private theorem botFin_val_add {m k : ℕ} (hk : k ≤ m) (j : Fin k) :
    (botFin hk j).val + (j.val + 1) = m := by
  have hj_lt : j.val < k := j.isLt
  have hj : j.val + 1 ≤ m := by omega
  change (if j.val + 1 ≤ m then m - (j.val + 1) else 0) + (j.val + 1) = m
  simp only [hj, ↓reduceIte]
  omega

/-- Nonnegative top-index weight contribution placing `posPart` on `0 .. kPos - 1`. -/
def topWeight {m kPos : ℕ} (posPart : Fin kPos → ℕ) (idx : Fin m) : ℤ :=
  if hTop : idx.val < kPos then (posPart ⟨idx.val, hTop⟩ : ℤ) else 0

/-- Nonpositive bottom-index weight contribution placing `-negPart` reversed at the bottom. -/
def botWeight {m kNeg : ℕ} (negPart : Fin kNeg → ℕ) (idx : Fin m) : ℤ :=
  if idx.val + 1 ≤ m then
    if hBot : m - (idx.val + 1) < kNeg then -(negPart ⟨m - (idx.val + 1), hBot⟩ : ℤ) else 0
  else 0
/-- Every coordinate of `topWeight` is nonnegative in `ℤ`. -/
theorem topWeight_nonneg {m kPos : ℕ} (posPart : Fin kPos → ℕ) (idx : Fin m) :
    0 ≤ topWeight posPart idx := by
  unfold topWeight
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl
/-- Every coordinate of `botWeight` is nonpositive in `ℤ`. -/
theorem botWeight_nonpos {m kNeg : ℕ} (negPart : Fin kNeg → ℕ) (idx : Fin m) :
    botWeight negPart idx ≤ 0 := by
  unfold botWeight
  split_ifs
  · omega
  · exact le_rfl
  · exact le_rfl

/-- Torus highest-weight splice `topWeight + botWeight` on `U(m)`. -/
def spliceWeight {m kPos kNeg : ℕ} (posPart : Fin kPos → ℕ) (negPart : Fin kNeg → ℕ)
    (idx : Fin m) : ℤ := topWeight posPart idx + botWeight negPart idx

/-- Under `kPos + kNeg ≤ m`, evaluating `spliceWeight` at `topFin _ i` yields `+(posPart i : ℤ)`. -/
@[scoped simp]
theorem spliceWeight_topFin {m kPos kNeg : ℕ} (hm : kPos + kNeg ≤ m)
    (posPart : Fin kPos → ℕ) (negPart : Fin kNeg → ℕ) (i : Fin kPos) :
    spliceWeight posPart negPart (topFin (by omega : kPos ≤ m) i) = (posPart i : ℤ) := by
  unfold spliceWeight topWeight botWeight topFin
  have hi : i.val < kPos := i.isLt
  have hle : i.val + 1 ≤ m := by omega
  have hnot : ¬ (m - (i.val + 1) < kNeg) := by omega
  simp [hi, hle, hnot]

/-- Under `kPos + kNeg ≤ m`, evaluating `spliceWeight` at `botFin _ j` yields `-(negPart j : ℤ)`. -/
@[scoped simp]
theorem spliceWeight_botFin {m kPos kNeg : ℕ} (hm : kPos + kNeg ≤ m)
    (posPart : Fin kPos → ℕ) (negPart : Fin kNeg → ℕ) (j : Fin kNeg) :
    spliceWeight posPart negPart (botFin (by omega : kNeg ≤ m) j) = -(negPart j : ℤ) := by
  have hj_lt : j.val < kNeg := j.isLt
  have hb := botFin_val_add (by omega : kNeg ≤ m) j
  unfold spliceWeight topWeight botWeight
  have hnot : ¬ ((botFin (by omega : kNeg ≤ m) j).val < kPos) := by omega
  have hle : (botFin (by omega : kNeg ≤ m) j).val + 1 ≤ m := by omega
  have hrev : m - ((botFin (by omega : kNeg ≤ m) j).val + 1) = j.val := by omega
  simp [hnot, hle, hrev, hj_lt]

/-- Between the top `kPos` and bottom `kNeg` indices, `spliceWeight` vanishes. -/
theorem spliceWeight_mid {m kPos kNeg : ℕ}
    (posPart : Fin kPos → ℕ) (negPart : Fin kNeg → ℕ) (idx : Fin m)
    (hLow : kPos ≤ idx.val) (hHigh : idx.val + kNeg < m) :
    spliceWeight posPart negPart idx = 0 := by
  unfold spliceWeight topWeight botWeight
  have hnotTop : ¬ (idx.val < kPos) := by omega
  have hle : idx.val + 1 ≤ m := idx.isLt
  have hnotBot : ¬ (m - (idx.val + 1) < kNeg) := by omega
  simp [hnotTop, hle, hnotBot]
private theorem antitone_topWeight {m kPos : ℕ} {posPart : Fin kPos → ℕ}
    (hPos : Antitone posPart) : Antitone (topWeight (m := m) posPart) := by
  intro x y hxy
  have hval : x.val ≤ y.val := hxy
  unfold topWeight
  split_ifs with hy hx hx
  · exact Int.ofNat_le.mpr (hPos (hval : (⟨x.val, hx⟩ : Fin kPos) ≤ ⟨y.val, hy⟩))
  · omega
  · exact Nat.cast_nonneg _
  · exact le_rfl
private theorem antitone_botWeight {m kNeg : ℕ} {negPart : Fin kNeg → ℕ}
    (hNeg : Antitone negPart) : Antitone (botWeight (m := m) negPart) := by
  intro x y hxy
  have hval : x.val ≤ y.val := hxy
  have hy_le : y.val + 1 ≤ m := y.isLt
  have hx_le : x.val + 1 ≤ m := x.isLt
  unfold botWeight
  simp only [hy_le, hx_le, ↓reduceIte]
  split_ifs with hy hx hx
  · have hrev : (⟨m - (y.val + 1), hy⟩ : Fin kNeg) ≤ ⟨m - (x.val + 1), hx⟩ := by
      change m - (y.val + 1) ≤ m - (x.val + 1)
      omega
    have hpart := hNeg hrev
    omega
  · omega
  · omega
  · exact le_rfl

/-- Dominance: `Antitone` partitions `posPart` and `negPart` yield `Antitone` `spliceWeight`. -/
theorem antitone_spliceWeight {m kPos kNeg : ℕ}
    {posPart : Fin kPos → ℕ} {negPart : Fin kNeg → ℕ}
    (hPos : Antitone posPart) (hNeg : Antitone negPart) :
    Antitone (spliceWeight (m := m) posPart negPart) :=
  (antitone_topWeight hPos).add (antitone_botWeight hNeg)
private theorem sum_natAbs_topWeight {m kPos : ℕ} (hm : kPos ≤ m) (posPart : Fin kPos → ℕ) :
    (∑ idx : Fin m, (topWeight (m := m) posPart idx).natAbs) = ∑ i : Fin kPos, posPart i := by
  classical
  rw [← Finset.sum_subset (Finset.filter_subset (fun idx : Fin m => idx.val < kPos) Finset.univ)]
  · symm
    refine Finset.sum_bij (fun (i : Fin kPos) _ => topFin hm i) ?_ ?_ ?_ ?_
    · exact fun i _ => by simp [topFin, i.isLt]
    · exact fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val (n := m)) heq)
    · intro idx hmem
      rw [Finset.mem_filter] at hmem
      exact ⟨⟨idx.val, hmem.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · exact fun i _ => by simp [topWeight, topFin, i.isLt]
  · intro idx _ hnot
    rw [Finset.mem_filter] at hnot
    have hge : ¬ (idx.val < kPos) := fun hlt => hnot ⟨Finset.mem_univ _, hlt⟩
    simp [topWeight, hge]
private theorem sum_natAbs_botWeight {m kNeg : ℕ} (hm : kNeg ≤ m) (negPart : Fin kNeg → ℕ) :
    (∑ idx : Fin m, (botWeight (m := m) negPart idx).natAbs) = ∑ j : Fin kNeg, negPart j := by
  classical
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun idx : Fin m => m ≤ idx.val + kNeg) Finset.univ)]
  · symm
    refine Finset.sum_bij (fun (j : Fin kNeg) _ => botFin hm j) ?_ ?_ ?_ ?_
    · intro j _
      have hj_lt : j.val < kNeg := j.isLt
      have hb := botFin_val_add hm j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro j₁ _ j₂ _ heq
      have hb₁ := botFin_val_add hm j₁
      have hb₂ := botFin_val_add hm j₂
      have hv : (botFin hm j₁).val = (botFin hm j₂).val := congrArg Fin.val heq
      apply Fin.ext
      omega
    · intro idx hmem
      rw [Finset.mem_filter] at hmem
      have hidx : idx.val + 1 ≤ m := idx.isLt
      have hlt : m - (idx.val + 1) < kNeg := by omega
      refine ⟨⟨m - (idx.val + 1), hlt⟩, Finset.mem_univ _, ?_⟩
      have hb := botFin_val_add hm ⟨m - (idx.val + 1), hlt⟩
      dsimp only at hb
      apply Fin.ext
      omega
    · intro j _
      have hj_lt : j.val < kNeg := j.isLt
      have hb := botFin_val_add hm j
      have hle : (botFin hm j).val + 1 ≤ m := by omega
      have hrev : m - ((botFin hm j).val + 1) = j.val := by omega
      simp [botWeight, hle, hrev, hj_lt]
  · intro idx _ hnot
    rw [Finset.mem_filter] at hnot
    have hlt : ¬ (m ≤ idx.val + kNeg) := fun hle => hnot ⟨Finset.mem_univ _, hle⟩
    have hidx : idx.val + 1 ≤ m := idx.isLt
    have hnbot : ¬ (m - (idx.val + 1) < kNeg) := by omega
    simp [botWeight, hidx, hnbot]

/-- Under `kPos + kNeg ≤ m`, the `L¹` norm of `spliceWeight` equals `∑ posPart + ∑ negPart`. -/
theorem sum_natAbs_spliceWeight {m kPos kNeg : ℕ} (hm : kPos + kNeg ≤ m)
    (posPart : Fin kPos → ℕ) (negPart : Fin kNeg → ℕ) :
    (∑ idx : Fin m, (spliceWeight (m := m) posPart negPart idx).natAbs) =
      (∑ i : Fin kPos, posPart i) + (∑ j : Fin kNeg, negPart j) := by
  have hpt : ∀ idx : Fin m, (spliceWeight (m := m) posPart negPart idx).natAbs =
      (topWeight posPart idx).natAbs + (botWeight negPart idx).natAbs := by
    intro idx
    unfold spliceWeight
    by_cases htop : idx.val < kPos
    · have hle : idx.val + 1 ≤ m := idx.isLt
      have hnbot : ¬ (m - (idx.val + 1) < kNeg) := by omega
      have hb0 : botWeight negPart idx = 0 := by simp [botWeight, hle, hnbot]
      rw [hb0, add_zero, Int.natAbs_zero, add_zero]
    · have ht0 : topWeight posPart idx = 0 := by simp [topWeight, htop]
      rw [ht0, zero_add, Int.natAbs_zero, zero_add]
  simp only [hpt, Finset.sum_add_distrib]
  rw [sum_natAbs_topWeight (by omega : kPos ≤ m), sum_natAbs_botWeight (by omega : kNeg ≤ m)]
private theorem sum_int_spliceWeight {m kPos kNeg : ℕ} (hm₁ : kPos ≤ m) (hm₂ : kNeg ≤ m)
    (posPart : Fin kPos → ℕ) (negPart : Fin kNeg → ℕ) :
    (∑ idx : Fin m, spliceWeight (m := m) posPart negPart idx) =
      (∑ i : Fin kPos, (posPart i : ℤ)) - (∑ j : Fin kNeg, (negPart j : ℤ)) := by
  have ht : (∑ idx : Fin m, topWeight posPart idx) =
      ∑ idx : Fin m, ((topWeight posPart idx).natAbs : ℤ) :=
    Finset.sum_congr rfl (fun idx _ => (Int.ofNat_natAbs_of_nonneg (topWeight_nonneg _ idx)).symm)
  have hb : (∑ idx : Fin m, botWeight negPart idx) =
      ∑ idx : Fin m, -((botWeight negPart idx).natAbs : ℤ) :=
    Finset.sum_congr rfl (fun idx _ => by
      have h := Int.ofNat_natAbs_of_nonpos (botWeight_nonpos negPart idx)
      omega)
  unfold spliceWeight
  rw [Finset.sum_add_distrib, ht, hb, Finset.sum_neg_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_natAbs_topWeight hm₁, sum_natAbs_botWeight hm₂]
  push_cast
  ring

/-- Four-partition quadruple `(α, β, γ, δ)` indexing joint `(K, K')` highest weights. -/
structure HarmonicYoungQuad (k₁ k₂ k₃ k₄ : ℕ) where
  /-- Holomorphic `(+, +)` partition `α` of length `k₁`. -/
  alpha : Fin k₁ → ℕ
  /-- Mixed `(+, -)` contragredient partition `β` of length `k₂`. -/
  beta : Fin k₂ → ℕ
  /-- Mixed `(-, +)` contragredient partition `γ` of length `k₃`. -/
  gamma : Fin k₃ → ℕ
  /-- Holomorphic `(-, -)` partition `δ` of length `k₄`. -/
  delta : Fin k₄ → ℕ

/-- Extensionality for four-partition quadruples `HarmonicYoungQuad`. -/
@[scoped ext]
theorem HarmonicYoungQuad.ext {k₁ k₂ k₃ k₄ : ℕ} {Y Y' : HarmonicYoungQuad k₁ k₂ k₃ k₄}
    (ha : Y.alpha = Y'.alpha) (hb : Y.beta = Y'.beta)
    (hg : Y.gamma = Y'.gamma) (hd : Y.delta = Y'.delta) : Y = Y' := by
  cases Y
  cases Y'
  congr

/-- Weakly decreasing (`Antitone`) partition condition on all four Young components of `Y`. -/
def IsAntitoneQuad {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : Prop :=
  Antitone Y.alpha ∧ Antitone Y.beta ∧ Antitone Y.gamma ∧ Antitone Y.delta

/-- Strict positivity (`≥ 1`) of all active row lengths `(k₁, k₂, k₃, k₄)` in `Y`. -/
def IsPosQuad {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : Prop :=
  (∀ i, 1 ≤ Y.alpha i) ∧ (∀ i, 1 ≤ Y.beta i) ∧ (∀ i, 1 ≤ Y.gamma i) ∧ (∀ i, 1 ≤ Y.delta i)

/-- Strict Young-diagram condition combining `IsAntitoneQuad` and `IsPosQuad`. -/
def IsStrictQuad {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : Prop :=
  IsAntitoneQuad Y ∧ IsPosQuad Y

/-- Disjoint support rank inequalities on `(U(p, q), U(r, s))` for `(k₁, k₂, k₃, k₄)`. -/
def IsRankAdmissible (p q r s k₁ k₂ k₃ k₄ : ℕ) : Prop :=
  k₁ + k₂ ≤ p ∧ k₃ + k₄ ≤ q ∧ k₁ + k₃ ≤ r ∧ k₂ + k₄ ≤ s

/-- Paul's disjoint-support admissibility condition for `(U(p, q), U(r, s))` (Paul 1998). -/
def IsAdmissibleQuad (p q r s : ℕ) {k₁ k₂ k₃ k₄ : ℕ}
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : Prop :=
  IsStrictQuad Y ∧ IsRankAdmissible p q r s k₁ k₂ k₃ k₄

/-- Highest-weight vector pair `(wtPlus, wtMinus)` for a compact unitary group `U(m) × U(n)`. -/
structure CompactWeightPair (m n : ℕ) where
  /-- Highest weight `Fin m → ℤ` on `U(m)`. -/
  wtPlus : Fin m → ℤ
  /-- Highest weight `Fin n → ℤ` on `U(n)`. -/
  wtMinus : Fin n → ℤ

/-- Extensionality for compact highest-weight pairs `CompactWeightPair m n`. -/
@[scoped ext]
theorem CompactWeightPair.ext {m n : ℕ} {w₁ w₂ : CompactWeightPair m n}
    (hp : w₁.wtPlus = w₂.wtPlus) (hm : w₁.wtMinus = w₂.wtMinus) : w₁ = w₂ := by
  cases w₁
  cases w₂
  congr

/-- Dominance predicate on `CompactWeightPair m n`: both `wtPlus` and `wtMinus` are `Antitone`. -/
def IsDominantPair {m n : ℕ} (w : CompactWeightPair m n) : Prop :=
  Antitone w.wtPlus ∧ Antitone w.wtMinus

/-- Polynomial `U(p)` highest weight `μ⁺` placing `α` at top and `-β` reversed at bottom. -/
def muPlus (p : ℕ) {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : Fin p → ℤ :=
  spliceWeight Y.alpha Y.beta

/-- Polynomial `U(q)` highest weight `μ⁻` placing `δ` at top and `-γ` reversed at bottom. -/
def muMinus (q : ℕ) {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : Fin q → ℤ :=
  spliceWeight Y.delta Y.gamma

/-- Polynomial `K = U(p) × U(q)` highest-weight pair `(μ⁺, μ⁻)` associated to `Y`. -/
def muWeightPair (p q : ℕ) {k₁ k₂ k₃ k₄ : ℕ}
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : CompactWeightPair p q := ⟨muPlus p Y, muMinus q Y⟩

/-- Paired polynomial `U(r)` highest weight `ν⁺` placing `α` at top and `-γ` reversed at bottom. -/
def nuPlus (r : ℕ) {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : Fin r → ℤ :=
  spliceWeight Y.alpha Y.gamma

/-- Paired polynomial `U(s)` highest weight `ν⁻` placing `δ` at top and `-β` reversed at bottom. -/
def nuMinus (s : ℕ) {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : Fin s → ℤ :=
  spliceWeight Y.delta Y.beta

/-- Paired polynomial `K' = U(r) × U(s)` highest-weight pair `(ν⁺, ν⁻)` associated to `Y`. -/
def nuWeightPair (r s : ℕ) {k₁ k₂ k₃ k₄ : ℕ}
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : CompactWeightPair r s := ⟨nuPlus r Y, nuMinus s Y⟩

/-- Every `Antitone` quadruple `Y` yields a dominant `U(p) × U(q)` highest-weight pair. -/
theorem dominant_muWeightPair (p q : ℕ) {k₁ k₂ k₃ k₄ : ℕ}
    {Y : HarmonicYoungQuad k₁ k₂ k₃ k₄} (hY : IsAntitoneQuad Y) :
    IsDominantPair (muWeightPair p q Y) :=
  ⟨antitone_spliceWeight hY.1 hY.2.1, antitone_spliceWeight hY.2.2.2 hY.2.2.1⟩

/-- Every `Antitone` quadruple `Y` yields a dominant `U(r) × U(s)` highest-weight pair. -/
theorem dominant_nuWeightPair (r s : ℕ) {k₁ k₂ k₃ k₄ : ℕ}
    {Y : HarmonicYoungQuad k₁ k₂ k₃ k₄} (hY : IsAntitoneQuad Y) :
    IsDominantPair (nuWeightPair r s Y) :=
  ⟨antitone_spliceWeight hY.1 hY.2.2.1, antitone_spliceWeight hY.2.2.2 hY.2.1⟩

/-- Seesaw involution swapping `β ↔ γ` under `(U(p, q), U(r, s)) ↔ (U(r, s), U(p, q))`. -/
def swapQuad {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) :
    HarmonicYoungQuad k₁ k₃ k₂ k₄ := ⟨Y.alpha, Y.gamma, Y.beta, Y.delta⟩

/-- Applying `swapQuad` twice is the identity on `HarmonicYoungQuad`. -/
@[scoped simp]
theorem swapQuad_swapQuad {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) :
    swapQuad (swapQuad Y) = Y := by
  cases Y
  rfl

/-- Seesaw interchange: `muWeightPair` of `swapQuad Y` equals `nuWeightPair` of `Y`. -/
@[scoped simp]
theorem muWeightPair_swapQuad (r s : ℕ) {k₁ k₂ k₃ k₄ : ℕ}
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : muWeightPair r s (swapQuad Y) = nuWeightPair r s Y := rfl

/-- Seesaw interchange: `nuWeightPair` of `swapQuad Y` equals `muWeightPair` of `Y`. -/
@[scoped simp]
theorem nuWeightPair_swapQuad (p q : ℕ) {k₁ k₂ k₃ k₄ : ℕ}
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : nuWeightPair p q (swapQuad Y) = muWeightPair p q Y := rfl

/-- Admissibility is preserved symmetrically under swapping `(p, q) ↔ (r, s)` and `swapQuad`. -/
theorem isAdmissibleQuad_swapQuad_iff (p q r s : ℕ) {k₁ k₂ k₃ k₄ : ℕ}
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) :
    IsAdmissibleQuad r s p q (swapQuad Y) ↔ IsAdmissibleQuad p q r s Y := by
  unfold IsAdmissibleQuad IsRankAdmissible IsStrictQuad IsAntitoneQuad IsPosQuad swapQuad
  dsimp only
  tauto

/-- Paul's joint harmonic `(K, K')`-pairing relation between `wK` and `wDual`. -/
def IsPaulPaired (p q r s : ℕ) (wK : CompactWeightPair p q)
    (wDual : CompactWeightPair r s) : Prop :=
  ∃ (k₁ k₂ k₃ k₄ : ℕ) (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄),
    IsAdmissibleQuad p q r s Y ∧ wK = muWeightPair p q Y ∧ wDual = nuWeightPair r s Y

/-- Every admissible Young quadruple `Y` produces a Paul-paired highest-weight correspondence. -/
theorem isPaulPaired_of_admissible {p q r s k₁ k₂ k₃ k₄ : ℕ}
    {Y : HarmonicYoungQuad k₁ k₂ k₃ k₄} (hAdm : IsAdmissibleQuad p q r s Y) :
    IsPaulPaired p q r s (muWeightPair p q Y) (nuWeightPair r s Y) :=
  ⟨k₁, k₂, k₃, k₄, Y, hAdm, rfl, rfl⟩

/-- Seesaw symmetry of Paul's joint harmonic `(K, K')` highest-weight correspondence. -/
theorem isPaulPaired_symm_iff (p q r s : ℕ)
    (wK : CompactWeightPair p q) (wDual : CompactWeightPair r s) :
    IsPaulPaired r s p q wDual wK ↔ IsPaulPaired p q r s wK wDual := by
  constructor
  · rintro ⟨k₁, k₂, k₃, k₄, Y, hAdm, rfl, rfl⟩
    refine ⟨k₁, k₃, k₂, k₄, swapQuad Y, (isAdmissibleQuad_swapQuad_iff p q r s _).mp ?_, rfl, rfl⟩
    simpa using hAdm
  · rintro ⟨k₁, k₂, k₃, k₄, Y, hAdm, rfl, rfl⟩
    exact ⟨k₁, k₃, k₂, k₄, swapQuad Y, (isAdmissibleQuad_swapQuad_iff p q r s Y).mpr hAdm, rfl, rfl⟩
private theorem top_len_le_of_splice_eq {m kPos kNeg kPos' kNeg' : ℕ} (hm' : kPos' + kNeg' ≤ m)
    {posPart : Fin kPos → ℕ} {negPart : Fin kNeg → ℕ}
    {posPart' : Fin kPos' → ℕ} {negPart' : Fin kNeg' → ℕ} (hPos' : ∀ i, 1 ≤ posPart' i)
    (hEq : spliceWeight (m := m) posPart negPart = spliceWeight (m := m) posPart' negPart') :
    kPos' ≤ kPos := by
  by_contra hnot
  have hlt : kPos < kPos' := by omega
  let idx : Fin m := topFin (by omega : kPos' ≤ m) ⟨kPos, hlt⟩
  have hv1 : spliceWeight posPart negPart idx ≤ 0 := by
    have ht0 : topWeight posPart idx = 0 := by simp [topWeight, idx, topFin]
    have hb_le := botWeight_nonpos negPart idx
    unfold spliceWeight
    linarith
  have hv2 : 1 ≤ spliceWeight posPart' negPart' idx := by
    rw [spliceWeight_topFin hm']
    exact Int.ofNat_le.mpr (hPos' ⟨kPos, hlt⟩)
  have heval := congrFun hEq idx
  linarith
private theorem bot_len_le_of_splice_eq {m kPos kNeg kPos' kNeg' : ℕ} (hm' : kPos' + kNeg' ≤ m)
    {posPart : Fin kPos → ℕ} {negPart : Fin kNeg → ℕ}
    {posPart' : Fin kPos' → ℕ} {negPart' : Fin kNeg' → ℕ} (hNeg' : ∀ j, 1 ≤ negPart' j)
    (hEq : spliceWeight (m := m) posPart negPart = spliceWeight (m := m) posPart' negPart') :
    kNeg' ≤ kNeg := by
  by_contra hnot
  have hlt : kNeg < kNeg' := by omega
  let idx : Fin m := botFin (by omega : kNeg' ≤ m) ⟨kNeg, hlt⟩
  have hb_add : idx.val + (kNeg + 1) = m := botFin_val_add (by omega : kNeg' ≤ m) ⟨kNeg, hlt⟩
  have hv2 : spliceWeight posPart' negPart' idx ≤ -1 := by
    rw [spliceWeight_botFin hm']
    have h1 := hNeg' ⟨kNeg, hlt⟩
    omega
  have hv1 : 0 ≤ spliceWeight posPart negPart idx := by
    have hle : idx.val + 1 ≤ m := idx.isLt
    have hnb : ¬ (m - (idx.val + 1) < kNeg) := by omega
    have hb0 : botWeight negPart idx = 0 := by simp [botWeight, hle, hnb]
    have ht_ge := topWeight_nonneg posPart idx
    unfold spliceWeight
    linarith
  have heval := congrFun hEq idx
  linarith
private theorem spliceWeight_rigidity {m kPos kNeg kPos' kNeg' : ℕ}
    (hm : kPos + kNeg ≤ m) (hm' : kPos' + kNeg' ≤ m)
    {posPart : Fin kPos → ℕ} {negPart : Fin kNeg → ℕ}
    {posPart' : Fin kPos' → ℕ} {negPart' : Fin kNeg' → ℕ}
    (hPos : ∀ i, 1 ≤ posPart i) (hNeg : ∀ j, 1 ≤ negPart j)
    (hPos' : ∀ i, 1 ≤ posPart' i) (hNeg' : ∀ j, 1 ≤ negPart' j)
    (hEq : spliceWeight (m := m) posPart negPart = spliceWeight (m := m) posPart' negPart') :
    kPos = kPos' ∧ kNeg = kNeg' ∧
      (∀ (n : ℕ) (h : n < kPos) (h' : n < kPos'), posPart ⟨n, h⟩ = posPart' ⟨n, h'⟩) ∧
      (∀ (n : ℕ) (h : n < kNeg) (h' : n < kNeg'), negPart ⟨n, h⟩ = negPart' ⟨n, h'⟩) := by
  refine ⟨le_antisymm (top_len_le_of_splice_eq hm hPos hEq.symm)
      (top_len_le_of_splice_eq hm' hPos' hEq),
    le_antisymm (bot_len_le_of_splice_eq hm hNeg hEq.symm)
      (bot_len_le_of_splice_eq hm' hNeg' hEq), ?_, ?_⟩
  · intro n h h'
    have h1 := spliceWeight_topFin hm posPart negPart ⟨n, h⟩
    have h2 := spliceWeight_topFin hm' posPart' negPart' ⟨n, h'⟩
    have hfin : topFin (by omega : kPos ≤ m) ⟨n, h⟩ =
        topFin (by omega : kPos' ≤ m) ⟨n, h'⟩ := Fin.ext rfl
    have heval := congrFun hEq (topFin (by omega : kPos ≤ m) ⟨n, h⟩)
    rw [hfin] at heval
    exact Int.ofNat.inj (h1.symm.trans (heval.trans h2))
  · intro n h h'
    have h1 := spliceWeight_botFin hm posPart negPart ⟨n, h⟩
    have h2 := spliceWeight_botFin hm' posPart' negPart' ⟨n, h'⟩
    have hfin : botFin (by omega : kNeg ≤ m) ⟨n, h⟩ = botFin (by omega : kNeg' ≤ m) ⟨n, h'⟩ := by
      have hb₁ : (botFin (by omega : kNeg ≤ m) ⟨n, h⟩).val + (n + 1) = m :=
        botFin_val_add (by omega : kNeg ≤ m) ⟨n, h⟩
      have hb₂ : (botFin (by omega : kNeg' ≤ m) ⟨n, h'⟩).val + (n + 1) = m :=
        botFin_val_add (by omega : kNeg' ≤ m) ⟨n, h'⟩
      apply Fin.ext
      omega
    have heval := congrFun hEq (botFin (by omega : kNeg ≤ m) ⟨n, h⟩)
    rw [hfin] at heval
    have hneg : -(negPart ⟨n, h⟩ : ℤ) = -(negPart' ⟨n, h'⟩ : ℤ) := h1.symm.trans (heval.trans h2)
    omega
private theorem spliceWeight_congr {m kPos kNeg kPos' kNeg' : ℕ}
    {posPart : Fin kPos → ℕ} {negPart : Fin kNeg → ℕ}
    {posPart' : Fin kPos' → ℕ} {negPart' : Fin kNeg' → ℕ}
    (hkPos : kPos = kPos') (hkNeg : kNeg = kNeg')
    (hPosEq : ∀ (n : ℕ) (h : n < kPos) (h' : n < kPos'), posPart ⟨n, h⟩ = posPart' ⟨n, h'⟩)
    (hNegEq : ∀ (n : ℕ) (h : n < kNeg) (h' : n < kNeg'), negPart ⟨n, h⟩ = negPart' ⟨n, h'⟩) :
    spliceWeight (m := m) posPart' negPart' = spliceWeight (m := m) posPart negPart := by
  ext idx
  unfold spliceWeight topWeight botWeight
  congr 1
  · split_ifs with ha' ha ha
    · exact congrArg Int.ofNat (hPosEq idx.val ha ha').symm
    · omega
    · omega
    · rfl
  · have hle : idx.val + 1 ≤ m := idx.isLt
    simp only [hle, ↓reduceIte]
    split_ifs with hb' hb hb
    · exact congrArg Neg.neg (congrArg Int.ofNat (hNegEq (m - (idx.val + 1)) hb hb').symm)
    · omega
    · omega
    · rfl

/-- Howe-Paul multiplicity-one theorem: every admissible `U(p) × U(q)` harmonic highest weight
`muWeightPair p q Y` determines a unique partner `wDual` under `IsPaulPaired`. -/
theorem paul_partner_existsUnique {p q r s k₁ k₂ k₃ k₄ : ℕ}
    {Y : HarmonicYoungQuad k₁ k₂ k₃ k₄} (hAdm : IsAdmissibleQuad p q r s Y) :
    ∃! wDual : CompactWeightPair r s, IsPaulPaired p q r s (muWeightPair p q Y) wDual := by
  refine ⟨nuWeightPair r s Y, isPaulPaired_of_admissible hAdm, ?_⟩
  rintro wDual' ⟨k₁', k₂', k₃', k₄', Y', hAdm', hMu, rfl⟩
  rcases hAdm with ⟨⟨_, hPos⟩, hp, hq, _, _⟩
  rcases hAdm' with ⟨⟨_, hPos'⟩, hp', hq', _, _⟩
  have hRigP := spliceWeight_rigidity hp hp' hPos.1 hPos.2.1 hPos'.1 hPos'.2.1
    (congrArg CompactWeightPair.wtPlus hMu)
  have hRigQ := spliceWeight_rigidity (by omega : k₄ + k₃ ≤ q) (by omega : k₄' + k₃' ≤ q)
    hPos.2.2.2 hPos.2.2.1 hPos'.2.2.2 hPos'.2.2.1 (congrArg CompactWeightPair.wtMinus hMu)
  exact CompactWeightPair.ext (spliceWeight_congr hRigP.1 hRigQ.2.1 hRigP.2.2.1 hRigQ.2.2.2)
    (spliceWeight_congr hRigQ.1 hRigP.2.1 hRigQ.2.2.1 hRigP.2.2.2)

/-- Rational metaplectic determinant half-shift `((a : F) - (b : F)) / 2` in characteristic zero. -/
def metaShift (a b : ℕ) (F : Type*) [Field F] [CharZero F] : F :=
  ((a : F) - (b : F)) * ↑((Units.mk0 (2 : F) two_ne_zero)⁻¹)

/-- Skew-symmetry `metaShift a b F + metaShift b a F = 0` in any characteristic-zero field. -/
@[scoped simp]
theorem metaShift_add_symm (a b : ℕ) (F : Type*) [Field F] [CharZero F] :
    metaShift a b F + metaShift b a F = 0 := by
  unfold metaShift
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  ring

/-- Metaplectic-shifted `U(p)` highest weight `μ⁺_i + (r - s) / 2` in `[Field F] [CharZero F]`. -/
def shiftedMuPlus (p r s : ℕ) (F : Type*) [Field F] [CharZero F] {k₁ k₂ k₃ k₄ : ℕ}
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) (i : Fin p) : F := (muPlus p Y i : F) + metaShift r s F

/-- Metaplectic-shifted `U(q)` highest weight `μ⁻_j + (s - r) / 2` in `[Field F] [CharZero F]`. -/
def shiftedMuMinus (q r s : ℕ) (F : Type*) [Field F] [CharZero F] {k₁ k₂ k₃ k₄ : ℕ}
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) (j : Fin q) : F := (muMinus q Y j : F) + metaShift s r F

/-- Dual metaplectic-shifted `U(r)` highest weight `ν⁺_a + (q - p) / 2` in characteristic zero. -/
def shiftedNuPlus (p q r : ℕ) (F : Type*) [Field F] [CharZero F] {k₁ k₂ k₃ k₄ : ℕ}
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) (a : Fin r) : F := (nuPlus r Y a : F) + metaShift q p F

/-- Dual metaplectic-shifted `U(s)` highest weight `ν⁻_b + (p - q) / 2` in characteristic zero. -/
def shiftedNuMinus (p q s : ℕ) (F : Type*) [Field F] [CharZero F] {k₁ k₂ k₃ k₄ : ℕ}
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) (b : Fin s) : F := (nuMinus s Y b : F) + metaShift p q F

/-- Seesaw covariance of metaplectic-shifted weights under `(p, q) ↔ (r, s)` and `swapQuad`. -/
theorem shiftedWeights_swapQuad (p q r s : ℕ) (F : Type*) [Field F] [CharZero F]
    {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) (a : Fin r) (b : Fin s) :
    shiftedMuPlus r q p F (swapQuad Y) a = shiftedNuPlus p q r F Y a ∧
      shiftedMuMinus s q p F (swapQuad Y) b = shiftedNuMinus p q s F Y b := ⟨rfl, rfl⟩

/-- Over any characteristic-zero field `F`, `shiftedMuPlus p r s F Y i` lies in `ℤ` if and only if
`r - s` is even (splitting criterion of the metaplectic `det^{1/2}` cover). -/
theorem shiftedMuPlus_int_iff (p r s : ℕ) (F : Type*) [Field F] [CharZero F]
    {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) (i : Fin p) :
    (∃ m : ℤ, (m : F) = shiftedMuPlus p r s F Y i) ↔ Even ((r : ℤ) - (s : ℤ)) := by
  unfold shiftedMuPlus metaShift
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  have h2ne : (2 : F) ≠ 0 := two_ne_zero
  constructor
  · rintro ⟨m, hm⟩
    have hmul : (2 : F) * (m : F) = (2 : F) * (muPlus p Y i : F) + ((r : F) - (s : F)) := by
      calc
        (2 : F) * (m : F) =
            (2 : F) * ((muPlus p Y i : F) + ((r : F) - (s : F)) * (2 : F)⁻¹) :=
          congrArg (HMul.hMul (2 : F)) hm
        _ = (2 : F) * (muPlus p Y i : F) + ((r : F) - (s : F)) * ((2 : F) * (2 : F)⁻¹) := by ring
        _ = (2 : F) * (muPlus p Y i : F) + ((r : F) - (s : F)) := by
          rw [mul_inv_cancel₀ h2ne, mul_one]
    have h2 : ((2 * m : ℤ) : F) = ((2 * muPlus p Y i + ((r : ℤ) - (s : ℤ)) : ℤ) : F) := by
      push_cast
      exact hmul
    have hint : 2 * m = 2 * muPlus p Y i + ((r : ℤ) - (s : ℤ)) := Int.cast_injective h2
    exact ⟨m - muPlus p Y i, by linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨muPlus p Y i + k, ?_⟩
    have hrk : ((r : F) - (s : F)) = 2 * (k : F) := by
      exact_mod_cast (by linarith : (r : ℤ) - (s : ℤ) = 2 * k)
    rw [hrk]
    calc
      ((muPlus p Y i + k : ℤ) : F) = (muPlus p Y i : F) + (k : F) * ((2 : F) * (2 : F)⁻¹) := by
        rw [mul_inv_cancel₀ h2ne, mul_one]
        push_cast
        ring
      _ = (muPlus p Y i : F) + 2 * (k : F) * (2 : F)⁻¹ := by ring

/-- Polynomial central torus charge conservation between `U(p) × U(q)` and `U(r) × U(s)`. -/
theorem centralCharge_mu_eq_nu {p q r s k₁ k₂ k₃ k₄ : ℕ}
    (hp₁ : k₁ ≤ p) (hp₂ : k₂ ≤ p) (hq₃ : k₃ ≤ q) (hq₄ : k₄ ≤ q)
    (hr₁ : k₁ ≤ r) (hr₃ : k₃ ≤ r) (hs₂ : k₂ ≤ s) (hs₄ : k₄ ≤ s)
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) :
    (∑ i : Fin p, muPlus p Y i) + (∑ j : Fin q, muMinus q Y j) =
      (∑ a : Fin r, nuPlus r Y a) + (∑ b : Fin s, nuMinus s Y b) := by
  unfold muPlus muMinus nuPlus nuMinus
  rw [sum_int_spliceWeight hp₁ hp₂, sum_int_spliceWeight hq₄ hq₃,
    sum_int_spliceWeight hr₁ hr₃, sum_int_spliceWeight hs₄ hs₂]
  ring

/-! ### 5. Witt Tower First Occurrence and Harmonic Degree Minimality -/

/-- Guarded excess `max(target - base, 0)` needed for `base + t` to reach `target`. -/
def excessNeeded (target base : ℕ) : ℕ := if base ≤ target then target - base else 0
private theorem excessNeeded_le_iff (target base t : ℕ) :
    excessNeeded target base ≤ t ↔ target ≤ base + t := by
  unfold excessNeeded
  split_ifs
  · omega
  · omega
/-- Adding `excessNeeded target base` to `base` always reaches at least `target`. -/
theorem excessNeeded_add_ge (target base : ℕ) :
    target ≤ base + excessNeeded target base :=
  (excessNeeded_le_iff target base (excessNeeded target base)).mp le_rfl

/-- First-occurrence step `max((k₁ + k₃) - r₀, (k₂ + k₄) - s₀)` in the Witt tower `(r₀+t, s₀+t)`. -/
def firstOccStep (r₀ s₀ k₁ k₂ k₃ k₄ : ℕ) : ℕ :=
  max (excessNeeded (k₁ + k₃) r₀) (excessNeeded (k₂ + k₄) s₀)

/-- Predicate asserting admissibility of `Y` for `(U(p, q), U(r₀ + t, s₀ + t))` at Witt step `t`. -/
def OccursAtStep (p q r₀ s₀ t : ℕ) {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : Prop :=
  IsAdmissibleQuad p q (r₀ + t) (s₀ + t) Y

/-- Exact Witt-tower rank threshold: `k₁+k₃ ≤ r₀+t ∧ k₂+k₄ ≤ s₀+t ↔ firstOccStep ≤ t`. -/
theorem witt_occurrence_iff (r₀ s₀ k₁ k₂ k₃ k₄ t : ℕ) :
    (k₁ + k₃ ≤ r₀ + t ∧ k₂ + k₄ ≤ s₀ + t) ↔ firstOccStep r₀ s₀ k₁ k₂ k₃ k₄ ≤ t := by
  unfold firstOccStep
  rw [max_le_iff, excessNeeded_le_iff, excessNeeded_le_iff]

/-- For any strict `U(p) × U(q)`-admissible `Y`, `OccursAtStep` iff `firstOccStep ≤ t`. -/
theorem occursAtStep_iff_le {p q r₀ s₀ t k₁ k₂ k₃ k₄ : ℕ} {Y : HarmonicYoungQuad k₁ k₂ k₃ k₄}
    (hStrict : IsStrictQuad Y) (hp : k₁ + k₂ ≤ p) (hq : k₃ + k₄ ≤ q) :
    OccursAtStep p q r₀ s₀ t Y ↔ firstOccStep r₀ s₀ k₁ k₂ k₃ k₄ ≤ t := by
  unfold OccursAtStep IsAdmissibleQuad IsRankAdmissible
  rw [← witt_occurrence_iff]
  tauto

/-- Every strict `U(p) × U(q)`-admissible `Y` occurs at `t = firstOccStep r₀ s₀ k₁ k₂ k₃ k₄`. -/
theorem occursAtStep_at_firstOccStep {p q r₀ s₀ k₁ k₂ k₃ k₄ : ℕ}
    {Y : HarmonicYoungQuad k₁ k₂ k₃ k₄}
    (hStrict : IsStrictQuad Y) (hp : k₁ + k₂ ≤ p) (hq : k₃ + k₄ ≤ q) :
    OccursAtStep p q r₀ s₀ (firstOccStep r₀ s₀ k₁ k₂ k₃ k₄) Y :=
  (occursAtStep_iff_le hStrict hp hq).mpr le_rfl

/-- Persistence and monotonicity of theta occurrence along the Witt tower `(r₀ + t, s₀ + t)`. -/
theorem occursAtStep_mono {p q r₀ s₀ t₁ t₂ k₁ k₂ k₃ k₄ : ℕ} {Y : HarmonicYoungQuad k₁ k₂ k₃ k₄}
    (ht : t₁ ≤ t₂) (hOcc : OccursAtStep p q r₀ s₀ t₁ Y) : OccursAtStep p q r₀ s₀ t₂ Y := by
  rcases hOcc with ⟨hStrict, hp, hq, hr, hs⟩
  exact ⟨hStrict, hp, hq, by omega, by omega⟩

/-- Minimality of `firstOccStep`: strictly below `firstOccStep`, `Y` does not occur. -/
theorem firstOccStep_minimal {p q r₀ s₀ t k₁ k₂ k₃ k₄ : ℕ} {Y : HarmonicYoungQuad k₁ k₂ k₃ k₄}
    (hlt : t < firstOccStep r₀ s₀ k₁ k₂ k₃ k₄) : ¬ OccursAtStep p q r₀ s₀ t Y := by
  rintro ⟨_, _, _, hr, hs⟩
  have hle := (witt_occurrence_iff r₀ s₀ k₁ k₂ k₃ k₄ t).mp ⟨hr, hs⟩
  omega

/-- Stable-range bound: every `U(p) × U(q)`-admissible quadruple has `firstOccStep ≤ p + q`. -/
theorem firstOccStep_le_rank_sum {p q r₀ s₀ k₁ k₂ k₃ k₄ : ℕ}
    (hp : k₁ + k₂ ≤ p) (hq : k₃ + k₄ ≤ q) : firstOccStep r₀ s₀ k₁ k₂ k₃ k₄ ≤ p + q := by
  unfold firstOccStep
  rw [max_le_iff, excessNeeded_le_iff, excessNeeded_le_iff]
  omega

/-- Total harmonic polynomial degree `∑ α + ∑ β + ∑ γ + ∑ δ` of `Y`. -/
def harmonicDeg {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) : ℕ :=
  (∑ i, Y.alpha i) + (∑ i, Y.beta i) + (∑ i, Y.gamma i) + (∑ i, Y.delta i)

/-- Polynomial degree `harmonicDeg Y + 2 * d` of a `K`-type multiplied by `d` trace quadratics. -/
def radialBoostDeg {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) (d : ℕ) : ℕ :=
  harmonicDeg Y + 2 * d

/-- Under `U(p) × U(q)` admissibility, the `L¹` norm of `(μ⁺, μ⁻)` equals `harmonicDeg Y`. -/
theorem harmonicDeg_eq_mu_natAbs {p q k₁ k₂ k₃ k₄ : ℕ}
    (hp : k₁ + k₂ ≤ p) (hq : k₃ + k₄ ≤ q) (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) :
    (∑ i : Fin p, (muPlus p Y i).natAbs) + (∑ j : Fin q, (muMinus q Y j).natAbs) =
      harmonicDeg Y := by
  have h1 := sum_natAbs_spliceWeight hp Y.alpha Y.beta
  have h2 := sum_natAbs_spliceWeight (by omega : k₄ + k₃ ≤ q) Y.delta Y.gamma
  unfold muPlus muMinus harmonicDeg
  rw [h1, h2]
  omega

/-- Under `U(r) × U(s)` admissibility, the `L¹` norm of `(ν⁺, ν⁻)` equals `harmonicDeg Y`. -/
theorem harmonicDeg_eq_nu_natAbs {r s k₁ k₂ k₃ k₄ : ℕ}
    (hr : k₁ + k₃ ≤ r) (hs : k₂ + k₄ ≤ s) (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) :
    (∑ a : Fin r, (nuPlus r Y a).natAbs) + (∑ b : Fin s, (nuMinus s Y b).natAbs) =
      harmonicDeg Y := by
  have h1 := sum_natAbs_spliceWeight hr Y.alpha Y.gamma
  have h2 := sum_natAbs_spliceWeight (by omega : k₄ + k₂ ≤ s) Y.delta Y.beta
  unfold nuPlus nuMinus harmonicDeg
  rw [h1, h2]
  omega

/-- Exact `(K, K')` `L¹` highest-weight degree conservation in Fock harmonics. -/
theorem mu_natAbs_eq_nu_natAbs {p q r s k₁ k₂ k₃ k₄ : ℕ}
    (hp : k₁ + k₂ ≤ p) (hq : k₃ + k₄ ≤ q) (hr : k₁ + k₃ ≤ r) (hs : k₂ + k₄ ≤ s)
    (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄) :
    (∑ i : Fin p, (muPlus p Y i).natAbs) + (∑ j : Fin q, (muMinus q Y j).natAbs) =
      (∑ a : Fin r, (nuPlus r Y a).natAbs) + (∑ b : Fin s, (nuMinus s Y b).natAbs) := by
  rw [harmonicDeg_eq_mu_natAbs hp hq, harmonicDeg_eq_nu_natAbs hr hs]

/-- Strict harmonic-degree minimality against nonzero radial trace powers (`1 ≤ d`). -/
theorem harmonicDeg_lt_radialBoost {k₁ k₂ k₃ k₄ : ℕ} (Y : HarmonicYoungQuad k₁ k₂ k₃ k₄)
    {d : ℕ} (hd : 1 ≤ d) : harmonicDeg Y < radialBoostDeg Y d := by
  unfold radialBoostDeg
  omega

/-! ### 6. Closed Ground Producers and Sharpness / Obstruction Theorems -/

/-- Closed rational `4`-block Fock matrix configuration at `(p, q, r, s) = (2, 2, 2, 2)`. -/
def fockMatSplit : FockBlockMat 2 2 2 2 ℚ where
  zpp := Matrix.of ![![1, 2], ![0, 3]]
  zpm := Matrix.of ![![2, -1], ![1, 4]]
  zmp := Matrix.of ![![3, 0], ![-2, 1]]
  zmm := Matrix.of ![![1, 1], ![2, -3]]

/-- Field-by-field and Gram-invariant verification for `fockMatSplit` at `(2, 2, 2, 2)`. -/
theorem fockMatSplit_fields :
    fockMatSplit.zpp 0 1 = 2 ∧ fockMatSplit.zpm 1 1 = 4 ∧
      fockMatSplit.zmp 1 0 = -2 ∧ biGramTrace fockMatSplit = -27 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  norm_num [biGramTrace, gramPlus, gramMinus, fockMatSplit, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- Closed rational `4`-block Fock matrix configuration at `(p, q, r, s) = (3, 2, 3, 2)`. -/
def fockMatRect : FockBlockMat 3 2 3 2 ℚ where
  zpp := Matrix.of ![![1, 0, 2], ![-1, 3, 0], ![2, 1, 1]]
  zpm := Matrix.of ![![2, 1], ![0, -2], ![1, 3]]
  zmp := Matrix.of ![![1, 2, -1], ![0, 1, 2]]
  zmm := Matrix.of ![![3, -1], ![1, 2]]

/-- Field-by-field and Gram-invariant verification for `fockMatRect` at `(3, 2, 3, 2)`. -/
theorem fockMatRect_fields :
    fockMatRect.zpp 1 1 = 3 ∧ fockMatRect.zmp 0 2 = -1 ∧
      fockMatRect.zmm 0 0 = 3 ∧ biGramTrace fockMatRect = 30 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  norm_num [biGramTrace, gramPlus, gramMinus, fockMatRect, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_three]

/-- Closed strictly positive `4`-partition quadruple at support lengths `(2, 2, 2, 2)`. -/
def youngQuadEven : HarmonicYoungQuad 2 2 2 2 := ⟨![3, 1], ![2, 1], ![4, 2], ![2, 1]⟩

/-- Explicit field values and total harmonic degree `16` for `youngQuadEven`. -/
theorem youngQuadEven_fields :
    youngQuadEven.alpha = ![3, 1] ∧ youngQuadEven.beta = ![2, 1] ∧
      youngQuadEven.gamma = ![4, 2] ∧ harmonicDeg youngQuadEven = 16 :=
  ⟨rfl, rfl, rfl, by decide⟩

/-- Unconditional `IsAntitoneQuad` producer on `youngQuadEven`. -/
theorem isAntitoneQuad_even : IsAntitoneQuad youngQuadEven := by
  unfold IsAntitoneQuad Antitone youngQuadEven
  decide

/-- Unconditional `IsPosQuad` producer on `youngQuadEven`. -/
theorem isPosQuad_even : IsPosQuad youngQuadEven := by
  unfold IsPosQuad youngQuadEven
  decide

/-- Unconditional `IsStrictQuad` producer on `youngQuadEven`. -/
theorem isStrictQuad_even : IsStrictQuad youngQuadEven := ⟨isAntitoneQuad_even, isPosQuad_even⟩

/-- Unconditional `IsRankAdmissible` producer at `(4, 4, 4, 4)` and `(2, 2, 2, 2)`. -/
theorem isRankAdmissible_even : IsRankAdmissible 4 4 4 4 2 2 2 2 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Unconditional `IsAdmissibleQuad` producer for `(U(4, 4), U(4, 4))` on `youngQuadEven`. -/
theorem isAdmissibleQuad_even : IsAdmissibleQuad 4 4 4 4 youngQuadEven :=
  ⟨isStrictQuad_even, isRankAdmissible_even⟩

/-- Closed asymmetric `4`-partition quadruple at support lengths `(2, 2, 3, 2)`. -/
def youngQuadAsym : HarmonicYoungQuad 2 2 3 2 := ⟨![4, 2], ![3, 1], ![5, 3, 1], ![2, 2]⟩

/-- Explicit field values and total harmonic degree `23` for `youngQuadAsym`. -/
theorem youngQuadAsym_fields :
    youngQuadAsym.beta = ![3, 1] ∧ youngQuadAsym.gamma = ![5, 3, 1] ∧
      youngQuadAsym.delta = ![2, 2] ∧ harmonicDeg youngQuadAsym = 23 :=
  ⟨rfl, rfl, rfl, by decide⟩

/-- Unconditional `IsAdmissibleQuad` producer for `(U(4, 5), U(5, 4))` on `youngQuadAsym`. -/
theorem isAdmissibleQuad_asym : IsAdmissibleQuad 4 5 5 4 youngQuadAsym := by
  have hAnti : IsAntitoneQuad youngQuadAsym := by
    unfold IsAntitoneQuad Antitone youngQuadAsym
    decide
  have hPos : IsPosQuad youngQuadAsym := by
    unfold IsPosQuad youngQuadAsym
    decide
  exact ⟨⟨hAnti, hPos⟩, ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Unconditional Witt-tower occurrence producer for `youngQuadAsym` at `(2, 2)` and `t = 3`. -/
theorem occursAtStep_asym : OccursAtStep 4 5 2 2 3 youngQuadAsym := by
  rcases isAdmissibleQuad_asym with ⟨hStrict, hp, hq, hr, hs⟩
  exact ⟨hStrict, ⟨hp, hq, by omega, by omega⟩⟩

/-- Closed `U(4) × U(4)` dominant highest-weight pair associated to `youngQuadEven`. -/
def weightPairEven : CompactWeightPair 4 4 := muWeightPair 4 4 youngQuadEven

/-- Explicit coordinate vectors `(3, 1, -1, -2)` and `(2, 1, -2, -4)` for `weightPairEven`. -/
theorem weightPairEven_fields :
    weightPairEven.wtPlus = ![3, 1, -1, -2] ∧ weightPairEven.wtMinus = ![2, 1, -2, -4] :=
  ⟨List.ofFn_inj.mp (by decide), List.ofFn_inj.mp (by decide)⟩

/-- Unconditional `IsDominantPair` producer on `weightPairEven`. -/
theorem isDominantPair_even : IsDominantPair weightPairEven :=
  dominant_muWeightPair 4 4 isAntitoneQuad_even

/-- Unconditional `IsPaulPaired` producer at `(4, 4, 4, 4)` on `weightPairEven`. -/
theorem isPaulPaired_even :
    IsPaulPaired 4 4 4 4 weightPairEven (nuWeightPair 4 4 youngQuadEven) :=
  isPaulPaired_of_admissible isAdmissibleQuad_even

/-- Closed paired `U(5) × U(4)` dominant highest-weight pair associated to `youngQuadAsym`. -/
def weightPairAsym : CompactWeightPair 5 4 := nuWeightPair 5 4 youngQuadAsym

/-- Explicit coordinate vectors `(4, 2, -1, -3, -5)` and `(2, 2, -1, -3)` for `weightPairAsym`. -/
theorem weightPairAsym_fields :
    weightPairAsym.wtPlus = ![4, 2, -1, -3, -5] ∧ weightPairAsym.wtMinus = ![2, 2, -1, -3] :=
  ⟨List.ofFn_inj.mp (by decide), List.ofFn_inj.mp (by decide)⟩
/-- Unconditional `IsDominantPair` producer on `weightPairAsym`. -/
theorem isDominantPair_asym : IsDominantPair weightPairAsym :=
  dominant_nuWeightPair 5 4 isAdmissibleQuad_asym.1.1

/-- Sharpness 1 (general rank obstruction): for `r < k₁ + k₃`, no `U(r) × U(s)` weight pairs
with `muWeightPair p q Y`. -/
theorem not_isPaulPaired_of_rank_lt {p q r s k₁ k₂ k₃ k₄ : ℕ}
    {Y : HarmonicYoungQuad k₁ k₂ k₃ k₄}
    (hStrict : IsStrictQuad Y) (hp : k₁ + k₂ ≤ p) (hq : k₃ + k₄ ≤ q) (hr : r < k₁ + k₃) :
    ¬ ∃ wDual : CompactWeightPair r s, IsPaulPaired p q r s (muWeightPair p q Y) wDual := by
  rintro ⟨wDual, k₁', k₂', k₃', k₄', Y', hAdm', hMu, _⟩
  rcases hStrict with ⟨_, hPos⟩
  rcases hAdm' with ⟨⟨_, hPos'⟩, hp', hq', hr', _⟩
  have hRigP := spliceWeight_rigidity hp hp' hPos.1 hPos.2.1 hPos'.1 hPos'.2.1
    (congrArg CompactWeightPair.wtPlus hMu)
  have hRigQ := spliceWeight_rigidity (by omega : k₄ + k₃ ≤ q) (by omega : k₄' + k₃' ≤ q)
    hPos.2.2.2 hPos.2.2.1 hPos'.2.2.2 hPos'.2.2.1 (congrArg CompactWeightPair.wtMinus hMu)
  have hk₁ : k₁ = k₁' := hRigP.1
  have hk₃ : k₃ = k₃' := hRigQ.2.1
  omega

/-- Concrete rank-obstruction witness: `weightPairEven` admits no theta lift to `U(3, 4)`. -/
theorem obstruction_rank_small :
    ¬ ∃ wDual : CompactWeightPair 3 4, IsPaulPaired 4 4 3 4 weightPairEven wDual :=
  not_isPaulPaired_of_rank_lt isStrictQuad_even (by decide) (by decide) (by decide)

/-- Sharpness 2 (non-harmonic trace quadratic): `traceQuadPlus 2 2 2 2 ℚ 0 0` is not harmonic. -/
theorem obstruction_trace_not_harmonic :
    laplacianPlus 2 2 2 2 ℚ 0 0 (traceQuadPlus 2 2 2 2 ℚ 0 0) = MvPolynomial.C (2 : ℚ) ∧
      ¬ IsJointHarmonic (traceQuadPlus 2 2 2 2 ℚ 0 0) :=
  ⟨laplacianPlus_traceQuadPlus 2 2 2 2 ℚ 0 0,
    fun hHarm => laplacianPlus_traceQuad_ne_zero 2 2 2 2 ℚ (by decide) 0 0 (hHarm.1 0 0)⟩

/-- Sharpness 3 (support-overlap degree collapse): when `m < kPos + kNeg`, strictly positive
partitions undergo cancellation so the `L¹` norm drops strictly below `∑ posPart + ∑ negPart`. -/
theorem sum_natAbs_lt_of_overlap {m kPos kNeg : ℕ}
    (hm₁ : kPos ≤ m) (hm₂ : kNeg ≤ m) (hover : m < kPos + kNeg)
    {posPart : Fin kPos → ℕ} {negPart : Fin kNeg → ℕ}
    (hPos : ∀ i, 1 ≤ posPart i) (hNeg : ∀ j, 1 ≤ negPart j) :
    (∑ idx : Fin m, (spliceWeight (m := m) posPart negPart idx).natAbs) <
      (∑ i : Fin kPos, posPart i) + (∑ j : Fin kNeg, negPart j) := by
  rw [← sum_natAbs_topWeight hm₁, ← sum_natAbs_botWeight hm₂, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun idx _ => Int.natAbs_add_le _ _) ?_
  have hkpos_ge : 1 ≤ kPos := by omega
  let kPred : ℕ := if 1 ≤ kPos then kPos - 1 else 0
  have hkPred : kPred + 1 = kPos := by
    change (if 1 ≤ kPos then kPos - 1 else 0) + 1 = kPos
    simp only [hkpos_ge, ↓reduceIte]
    omega
  let i₀ : Fin kPos := ⟨kPred, by omega⟩
  let idx₀ : Fin m := topFin hm₁ i₀
  refine ⟨idx₀, Finset.mem_univ idx₀, ?_⟩
  have hi₀_val : idx₀.val = kPred := rfl
  have hlt_top : idx₀.val < kPos := i₀.isLt
  have htop_pos : 1 ≤ topWeight posPart idx₀ := by
    unfold topWeight
    simp only [hlt_top, ↓reduceDIte]
    exact Int.ofNat_le.mpr (hPos i₀)
  have hbot_neg : botWeight negPart idx₀ ≤ -1 := by
    unfold botWeight
    have hle : idx₀.val + 1 ≤ m := idx₀.isLt
    have hlt : m - (idx₀.val + 1) < kNeg := by omega
    simp only [hle, ↓reduceIte, hlt, ↓reduceDIte]
    have h1 := hNeg ⟨m - (idx₀.val + 1), hlt⟩
    omega
  unfold spliceWeight
  omega

/-- Concrete overlap obstruction at `p = 3, k₁ = 2, k₂ = 2`: `L¹` norm `5 < 9`. -/
theorem obstruction_overlap_deg_lt :
    (∑ idx : Fin 3, (spliceWeight (m := 3) ![3, 2] ![3, 1] idx).natAbs) < 9 := by
  have hlt := sum_natAbs_lt_of_overlap (m := 3) (kPos := 2) (kNeg := 2)
    (by decide) (by decide) (by decide) (posPart := ![3, 2]) (negPart := ![3, 1])
    (by decide) (by decide)
  have hsum : (∑ i : Fin 2, (![3, 2] : Fin 2 → ℕ) i) +
      (∑ j : Fin 2, (![3, 1] : Fin 2 → ℕ) j) = 9 := by decide
  omega

/-- Sharpness 4 (bottom-reversal necessity): unreversed `![3, 1, -2, -1]` fails `Antitone`. -/
theorem obstruction_unreversed_antitone : ¬ Antitone (![3, 1, -2, -1] : Fin 4 → ℤ) := by
  intro hAnti
  have hbad := hAnti (by decide : (2 : Fin 4) ≤ (3 : Fin 4))
  norm_num at hbad

/-- Sharpness 5 (odd-rank non-integrality): at `(4, 4, 3, 2)`, `shiftedMuPlus` over `ℚ` is `∉ ℤ`. -/
theorem obstruction_odd_nonintegral :
    ¬ ∃ m : ℤ, (m : ℚ) = shiftedMuPlus 4 3 2 ℚ youngQuadEven 0 := by
  rw [shiftedMuPlus_int_iff]
  decide

end RepresentationTheory.WeilRepresentation.FockHarmonicPairing
