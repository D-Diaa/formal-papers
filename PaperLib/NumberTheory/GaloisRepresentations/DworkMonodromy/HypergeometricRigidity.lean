module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Beukers–Heckman–Katz Hypergeometric Rigidity for Dwork Monodromy Triples
This module develops the linear-algebraic and representation-theoretic theory of the rank
$d = N - 1$ Dwork hypergeometric monodromy triple $(A_0, M_1, A_\infty)$ under standard Lean
axioms: companion matrices, the conifold pseudoreflection dichotomy, Beukers–Heckman absolute
irreducibility over arbitrary fields with $N \ne 0$, Schur endomorphism rigidity, existence,
uniqueness, and $(-1)^N$ parity of the invariant bilinear form, explicit $N = 3, 4, 5$ witnesses,
and characteristic-$p \mid N$ reducibility counterexamples.

## References
* F. Beukers and G. Heckman, Invent. Math. **95** (1989), 325–354.
* N. M. Katz, *Exponential Sums and Differential Equations*, Princeton Univ. Press, 1990.
* M. Harris, N. Shepherd-Barron, and R. Taylor, Ann. of Math. (2) **171** (2010), 779–813.

## Main declarations
* `companionPoly`, `companionMat`, `charpoly_companionMat`, `det_companionMat`,
  `minpoly_companionMat`, `dworkPolyInfty`, `dworkPolyZero`, `dworkMatInfty`,
  `charpoly_dworkMatInfty`, `dworkMatZero`, `charpoly_dworkMatZero`, `dworkMatOne`,
  `finrank_range_dworkMatOne_sub_one`, `dwork_irreducible_subspace`,
  `eq_smul_one_of_commute_dwork`, `IsDworkInvariantForm`, `exists_dworkInvariantForm`,
  `dworkGramThree`, `dworkGramFour`, `dworkGramFive`, `dwork_reducible_of_natCast_eq_zero`.
-/

@[expose] public section
namespace NumberTheory.GaloisRepresentations.HypergeometricRigidity
open Matrix Polynomial
open scoped Matrix

/-! ### 1. Companion matrices and the Dwork hypergeometric monodromy triple -/
section CompanionRing
variable {R : Type*} [CommRing R]
/-- The monic polynomial $X^d + \sum_{j=0}^{d-1} c_j X^j$ associated with `c : Fin d → R`. -/
noncomputable def companionPoly {d : ℕ} (c : Fin d → R) : R[X] := X ^ d + ∑ j : Fin d, C (c j) * X ^
    (j : ℕ)

@[simp] theorem companionPoly_zero (c : Fin 0 → R) : companionPoly c = 1 := by simp [companionPoly]

private lemma coeff_companionPoly_lt {d : ℕ} (c : Fin d → R) (j : Fin d) : (companionPoly c).coeff
    (j : ℕ) = c j := by
  rw [companionPoly, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [Nat.ne_of_lt j.isLt, ↓reduceIte, zero_add, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero]
  exact Finset.sum_eq_single j (fun b _ hbj ↦ by simp [show (j : ℕ) ≠ (b : ℕ) from fun h ↦ hbj
    (Fin.ext h.symm)]) (fun hj ↦ absurd (Finset.mem_univ j) hj) |>.trans (by simp)

private lemma coeff_companionPoly_self {d : ℕ} (c : Fin d → R) : (companionPoly c).coeff d = 1 := by
  rw [companionPoly, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [↓reduceIte]
  suffices ∑ x : Fin d, (C (c x) * X ^ (x : ℕ)).coeff d = 0 by rw [this, add_zero]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [coeff_C_mul, coeff_X_pow, (Nat.ne_of_lt j.isLt).symm]

private lemma coeff_companionPoly_gt {d k : ℕ} (c : Fin d → R) (hk : d < k) : (companionPoly
    c).coeff k = 0 := by
  rw [companionPoly, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [ne_of_gt hk, ↓reduceIte, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ by
    simp [coeff_C_mul, coeff_X_pow, ne_of_gt (lt_trans j.isLt hk)]

private lemma companionPoly_coeff_eq_of_monic {d : ℕ} {P : R[X]} (hP : P.Monic) (hdeg : P.natDegree
    = d) : companionPoly (fun j : Fin d ↦ P.coeff (j : ℕ)) = P := by
  ext k
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · exact coeff_companionPoly_lt (fun j : Fin d ↦ P.coeff (j : ℕ)) ⟨k, hlt⟩
  · rw [coeff_companionPoly_self, ← hdeg, ← leadingCoeff, hP.leadingCoeff]
  · rw [coeff_companionPoly_gt _ hgt, coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]

/-- The $d \times d$ companion matrix of `companionPoly c`. -/
def companionMat {d : ℕ} (c : Fin d → R) : Matrix (Fin d) (Fin d) R := Matrix.of fun i j ↦ if (j :
    ℕ) + 1 < d then (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) else -c i

@[simp] theorem companionMat_apply_lt {d : ℕ} (c : Fin d → R) {i j : Fin d} (hj : (j : ℕ) + 1 < d) :
    companionMat c i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by simp [companionMat, hj]

@[simp] theorem companionMat_apply_last {d : ℕ} (c : Fin d → R) (i : Fin d) {j : Fin d} (hj : (j :
    ℕ) + 1 = d) : companionMat c i j = -c i := by
  simp [companionMat, show ¬ ((j : ℕ) + 1 < d) by omega]

private lemma companionMat_single_lt {d : ℕ} (c : Fin d → R) {j : Fin d} (hj : (j : ℕ) + 1 < d) :
    companionMat c *ᵥ Pi.single j 1 = Pi.single ⟨(j : ℕ) + 1, hj⟩ 1 := by
  ext i
  rw [mulVec_single_one, col_apply, companionMat_apply_lt c hj]
  by_cases hi : (i : ℕ) = (j : ℕ) + 1
  · simp [show i = ⟨(j : ℕ) + 1, hj⟩ from Fin.ext hi]
  · simp [hi, Pi.single_eq_of_ne (fun h : i = ⟨(j : ℕ) + 1, hj⟩ ↦ hi (congrArg Fin.val h))]

private lemma companionMat_single_last {d : ℕ} (c : Fin d → R) {j : Fin d} (hj : (j : ℕ) + 1 = d) :
    companionMat c *ᵥ Pi.single j 1 = -c := by
  ext i
  rw [mulVec_single_one, col_apply, companionMat_apply_last c i hj, Pi.neg_apply]

private lemma aeval_mulVec_single_zero {d : ℕ} (c : Fin d → R) (hd : 0 < d) {P : R[X]} (hP :
    P.natDegree < d) : (aeval (companionMat c) P) *ᵥ Pi.single ⟨0, hd⟩ 1 = fun i : Fin d ↦ P.coeff
    (i : ℕ) := by
  have hpow : ∀ {k : ℕ} (hk : k < d), (companionMat c ^ k) *ᵥ Pi.single ⟨0, hd⟩ 1 = Pi.single ⟨k,
      hk⟩ 1 := by
    intro k
    induction k with
    | zero => exact fun _ ↦ by rw [pow_zero, one_mulVec]
    | succ k ih =>
      exact fun hk ↦ by
        rw [pow_succ', ← mulVec_mulVec, ih (Nat.lt_of_succ_lt hk), companionMat_single_lt c hk]
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' hP, ← Fin.sum_univ_eq_sum_range]
  rw [map_sum]
  ext i
  rw [sum_mulVec, Finset.sum_apply]
  have hterm : ∀ j : Fin d, ((aeval (companionMat c) (C (P.coeff (j : ℕ)) * X ^ (j : ℕ))) *ᵥ
      Pi.single ⟨0, hd⟩ 1) i = (P.coeff (j : ℕ) • (Pi.single j (1 : R) : Fin d → R)) i := fun j ↦ by
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul, one_mul,
      smul_mulVec, hpow j.isLt]
  simp only [hterm, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_single i (fun _ _ hji ↦ by rw [Pi.single_eq_of_ne hji.symm, mul_zero]) (fun hi
    ↦ absurd (Finset.mem_univ i) hi) |>.trans (by simp)

private lemma charmatrix_submatrix_succ {m : ℕ} (c : Fin (m + 2) → R) : (charmatrix (companionMat
    c)).submatrix Fin.succ Fin.succ = charmatrix (companionMat (c ∘ Fin.succ)) := by
  ext i j
  rw [submatrix_apply]
  have hentry : companionMat c i.succ j.succ = companionMat (c ∘ Fin.succ) i j := by
    simp [companionMat, Fin.val_succ]
  by_cases hij : i = j
  · subst hij
    rw [charmatrix_apply_eq, charmatrix_apply_eq, hentry]
  · rw [charmatrix_apply_ne _ _ _ (fun h ↦ hij (Fin.succ_inj.mp h)), charmatrix_apply_ne _ _ _ hij,
      hentry]

private lemma det_charmatrix_minor_one {m : ℕ} (c : Fin (m + 2) → R) : ((charmatrix (companionMat
    c)).submatrix (1 : Fin (m + 2)).succAbove Fin.succ).det = C (c 0) := by
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X] := (charmatrix (companionMat c)).submatrix (1 :
    Fin (m + 2)).succAbove Fin.succ
  change N.det = C (c 0)
  rw [det_succ_row_zero, Finset.sum_eq_single (Fin.last m)]
  · have hentry : N 0 (Fin.last m) = C (c 0) := by
      change charmatrix (companionMat c) 0 (Fin.last m).succ = C (c 0)
      rw [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero _).symm, companionMat_apply_last c 0 (by rw
        [Fin.val_succ, Fin.val_last]), map_neg, neg_neg]
    let L : Matrix (Fin m) (Fin m) R[X] := N.submatrix Fin.succ (Fin.last m).succAbove
    have hLentry : ∀ r s : Fin m, (s : ℕ) ≤ (r : ℕ) → L r s = if r = s then -1 else 0 := fun r s _ ↦
        by
        change charmatrix (companionMat c) ((1 : Fin (m + 2)).succAbove r.succ) ((Fin.last
          m).succAbove s).succ = _
        have hsucc1 : (1 : Fin (m + 2)).succAbove r.succ = r.succ.succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))
        have hslt : (s.castSucc.succ : ℕ) + 1 < m + 2 := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          omega
        rw [hsucc1, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last s),
          charmatrix_apply_ne _ _ _ (fun h ↦ by
            have hv := congrArg Fin.val h
            simp only [Fin.val_succ, Fin.val_castSucc] at hv
            omega), companionMat_apply_lt c hslt]
        by_cases heq : r = s
        · subst heq
          simp [Fin.val_succ, Fin.val_castSucc]
        · simp [Fin.val_succ, Fin.val_castSucc, heq, show (r : ℕ) ≠ (s : ℕ) from fun h ↦ heq
            (Fin.ext h)]
    have htri : L.IsUpperTriangular := fun r s hrs ↦ by
      rw [hLentry r s (le_of_lt hrs)]
      simp [ne_of_gt (show s < r from hrs)]
    have hLdet : L.det = (-1 : R[X]) ^ m := by
      rw [det_of_isUpperTriangular htri]
      simp [fun r : Fin m ↦ hLentry r r le_rfl]
    change (-1 : R[X]) ^ (Fin.last m : ℕ) * N 0 (Fin.last m) * L.det = C (c 0)
    rw [Fin.val_last, hentry, hLdet, mul_comm ((-1 : R[X]) ^ m) (C (c 0)), mul_assoc, ← pow_add, ←
      two_mul, even_two_mul m |>.neg_one_pow, mul_one]
  · intro j _ hjlast
    have hjlt : (j : ℕ) < m := lt_of_le_of_ne (Fin.le_last j) (fun h ↦ hjlast (Fin.ext h))
    have hjslt : (j.succ : ℕ) + 1 < m + 2 := by
      simpa [Fin.val_succ] using Nat.add_lt_add_right (Nat.add_lt_add_right hjlt 1) 1
    have hentry0 : N 0 j = 0 := by
      change charmatrix (companionMat c) 0 j.succ = 0
      rw [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero j).symm, companionMat_apply_lt c hjslt]
      simp
    rw [hentry0, mul_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The characteristic polynomial of `companionMat c` equals `companionPoly c`. -/
theorem charpoly_companionMat {d : ℕ} (c : Fin d → R) : (companionMat c).charpoly = companionPoly c
    := by
  induction d with
  | zero => rw [charpoly_isEmpty, companionPoly_zero]
  | succ d ih =>
    cases d with
    | zero =>
      rw [charpoly, det_fin_one, charmatrix_apply_eq, companionMat_apply_last c 0 rfl, map_neg,
        sub_neg_eq_add, companionPoly, pow_one, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one]
    | succ m =>
      rw [charpoly, det_succ_column_zero]
      have hsum2 : (∑ i : Fin (m + 2), (-1 : R[X]) ^ (i : ℕ) * charmatrix (companionMat c) i 0 *
          ((charmatrix (companionMat c)).submatrix i.succAbove Fin.succ).det) = X * (companionMat (c
          ∘ Fin.succ)).charpoly + C (c 0) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h00 : charmatrix (companionMat c) 0 0 = X := by
          rw [charmatrix_apply_eq, companionMat_apply_lt c (by simp)]
          simp
        have h10 : charmatrix (companionMat c) (Fin.succ 0) 0 = -1 := by
          rw [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero 0), companionMat_apply_lt c (by simp)]
          simp
        have hrest : ∑ i : Fin m, (-1 : R[X]) ^ (i.succ.succ : ℕ) * charmatrix (companionMat c)
            i.succ.succ 0 * ((charmatrix (companionMat c)).submatrix i.succ.succ.succAbove
            Fin.succ).det = 0 := Finset.sum_eq_zero fun i _ ↦ by
            rw [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero _), companionMat_apply_lt c (by simp)]
            simp [Fin.val_succ]
        rw [Fin.val_zero, pow_zero, one_mul, h00, Fin.succAbove_zero, charmatrix_submatrix_succ, ←
          charpoly, show ((Fin.succ 0 : Fin (m + 2)) : ℕ) = 1 from rfl, pow_one, h10, show (Fin.succ
          0 : Fin (m + 2)) = 1 from rfl, det_charmatrix_minor_one, hrest, add_zero]
        ring
      rw [hsum2, ih (c ∘ Fin.succ), companionPoly, companionPoly]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Function.comp_apply, mul_add,
        Finset.mul_sum]
      have hshift : ∀ x : Fin (m + 1), X * (C (c x.succ) * X ^ (x : ℕ)) = C (c x.succ) * X ^ ((x :
          ℕ) + 1) := fun x ↦ by
        linear_combination C (c x.succ) * (pow_succ' (X : R[X]) (x : ℕ)).symm
      rw [Finset.sum_congr rfl fun x _ ↦ hshift x, pow_succ']
      ring

/-- Cayley–Hamilton identity on `companionMat c`. -/
theorem aeval_companionMat_companionPoly {d : ℕ} (c : Fin d → R) : aeval (companionMat c)
    (companionPoly c) = 0 := charpoly_companionMat c ▸ aeval_self_charpoly (companionMat c)

/-- Determinant of a nonempty companion matrix: $\det(\mathrm{companionMat}(c)) = (-1)^d c_0$. -/
theorem det_companionMat {d : ℕ} [NeZero d] (c : Fin d → R) : (companionMat c).det = (-1) ^ d * c 0
    := by
  rw [det_eq_sign_charpoly_coeff, Fintype.card_fin, charpoly_companionMat, (Fin.val_zero d).symm,
    coeff_companionPoly_lt]

/-- The Dwork polynomial at infinity $P_\infty(X) = \sum_{k=0}^{N-1} X^k$. -/
noncomputable def dworkPolyInfty (N : ℕ) : R[X] := ∑ k ∈ Finset.range N, X ^ k

/-- The Dwork polynomial at zero $P_0(X) = (X - 1)^{N-1}$. -/
noncomputable def dworkPolyZero (N : ℕ) : R[X] := (X - 1) ^ (N - 1)
end CompanionRing
private lemma natDegree_companionPoly {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (c : Fin d →
    R) : (companionPoly c).natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ ↦ coeff_companionPoly_gt c) (coeff_companionPoly_self
    c ▸ one_ne_zero)

private lemma monic_companionPoly {R : Type*} [CommRing R] {d : ℕ} (c : Fin d → R) : (companionPoly
    c).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, natDegree_companionPoly, coeff_companionPoly_self]

/-- Over a field and for $d \ge 1$, `minpoly K (companionMat c) = companionPoly c`. -/
theorem minpoly_companionMat {K : Type*} [Field K] {d : ℕ} [NeZero d] (c : Fin d → K) : minpoly K
    (companionMat c) = companionPoly c := by
  symm
  refine minpoly.unique K (companionMat c) (monic_companionPoly c) (aeval_companionMat_companionPoly
    c) fun q hqmonic hq0 ↦ ?_
  rw [degree_eq_natDegree (monic_companionPoly c).ne_zero, degree_eq_natDegree hqmonic.ne_zero,
    natDegree_companionPoly, Nat.cast_le]
  by_contra hlt
  push Not at hlt
  have hvec := aeval_mulVec_single_zero c (NeZero.pos d) hlt
  rw [hq0, zero_mulVec] at hvec
  exact hqmonic.leadingCoeff.trans_ne one_ne_zero (by simpa using (congrFun hvec ⟨_, hlt⟩).symm)

/-- The local monodromy companion matrix $A_\infty$ at infinity of rank $N - 1$. -/
def dworkMatInfty (N : ℕ) (R : Type*) [CommRing R] : Matrix (Fin (N - 1)) (Fin (N - 1)) R :=
    companionMat (fun _ : Fin (N - 1) ↦ (1 : R))

/-- The characteristic polynomial of `dworkMatInfty N R` equals `dworkPolyInfty N`. -/
theorem charpoly_dworkMatInfty {R : Type*} [CommRing R] {N : ℕ} (hN : 1 ≤ N) :
    (dworkMatInfty N R).charpoly = dworkPolyInfty N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [dworkMatInfty, charpoly_companionMat, Nat.add_sub_cancel, dworkPolyInfty,
    Finset.sum_range_succ, add_comm, companionPoly, ← Fin.sum_univ_eq_sum_range (fun k ↦ (X : R[X])
    ^ k) d]
  simp

/-- Determinant of `dworkMatInfty N R`: $\det A_\infty = (-1)^{N-1}$. -/
theorem det_dworkMatInfty (N : ℕ) (R : Type*) [CommRing R] : (dworkMatInfty N R).det = (-1 : R) ^ (N
    - 1) := by
  rcases Nat.lt_or_ge N 2 with hlt | hN
  · have : IsEmpty (Fin (N - 1)) := (show N - 1 = 0 by omega) ▸ inferInstance
    rw [det_isEmpty, show N - 1 = 0 by omega, pow_zero]
  · have hpos : NeZero (N - 1) := ⟨by omega⟩
    rw [dworkMatInfty, det_companionMat, mul_one]

/-- The determinant of `dworkMatInfty N R` is always a unit in `R`. -/
theorem isUnit_det_dworkMatInfty (N : ℕ) (R : Type*) [CommRing R] : IsUnit (dworkMatInfty N R).det
    := det_dworkMatInfty N R ▸ IsUnit.pow _ isUnit_one.neg

/-- Quasi-unipotence at infinity: $A_\infty^N = 1$ over any commutative ring. -/
theorem dworkMatInfty_pow_self (N : ℕ) (R : Type*) [CommRing R] : dworkMatInfty N R ^ N = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact pow_zero _
  · have hch : aeval (dworkMatInfty N R) (dworkPolyInfty N (R := R)) = 0 :=
      charpoly_dworkMatInfty (R := R) hN ▸ aeval_self_charpoly _
    have hmul : aeval (dworkMatInfty N R) ((X - 1) * dworkPolyInfty N (R := R)) = 0 := by
      rw [map_mul, hch, mul_zero]
    rwa [dworkPolyInfty, mul_comm, geom_sum_mul, map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at
      hmul

/-- The maximally unipotent local monodromy companion matrix $A_0$ at zero of rank $N - 1$. -/
def dworkMatZero (N : ℕ) (R : Type*) [CommRing R] : Matrix (Fin (N - 1)) (Fin (N - 1)) R :=
    companionMat (fun j : Fin (N - 1) ↦ (-1 : R) ^ (N - 1 - (j : ℕ)) * ((N - 1).choose (j : ℕ) : R))

private lemma monic_deg_X_sub_one_pow {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) : ((X - 1 :
    R[X]) ^ k).Monic ∧ ((X - 1 : R[X]) ^ k).natDegree = k := by
  rw [← C_1]
  exact ⟨(monic_X_sub_C (1 : R)).pow k, by rw [(monic_X_sub_C (1 : R)).natDegree_pow,
    natDegree_X_sub_C, mul_one]⟩

/-- The characteristic polynomial of `dworkMatZero N R` equals `dworkPolyZero N`. -/
theorem charpoly_dworkMatZero (N : ℕ) (R : Type*) [CommRing R] :
    (dworkMatZero N R).charpoly = dworkPolyZero N := by
  nontriviality R
  obtain ⟨hmonic, hdeg⟩ := monic_deg_X_sub_one_pow (R := R) (N - 1)
  rw [dworkMatZero, charpoly_companionMat, dworkPolyZero, ← companionPoly_coeff_eq_of_monic hmonic
    hdeg]
  congr 1
  ext j
  rw [show (X - 1 : R[X]) = X + C (-1 : R) by simp [sub_eq_add_neg], coeff_X_add_C_pow]

private lemma sum_dworkZero_coeffs {R : Type*} [CommRing R] {N : ℕ} (hN : 2 ≤ N) : (∑ i : Fin (N -
    1), (-1 : R) ^ (N - 1 - (i : ℕ)) * ((N - 1).choose (i : ℕ) : R)) = -1 := by
  have heval := congrArg (eval (1 : R)) (charpoly_dworkMatZero N R)
  rw [dworkMatZero, charpoly_companionMat, companionPoly, eval_add, eval_pow, eval_X, one_pow,
    eval_finsetSum, dworkPolyZero, eval_pow, eval_sub, eval_X, eval_one, sub_self, zero_pow (by
    omega)] at heval
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at heval
  linear_combination heval

/-- Determinant of `dworkMatZero N R`: $\det A_0 = 1$. -/
theorem det_dworkMatZero (N : ℕ) (R : Type*) [CommRing R] : (dworkMatZero N R).det = 1 := by
  rcases Nat.lt_or_ge N 2 with hlt | hN
  · have : IsEmpty (Fin (N - 1)) := (show N - 1 = 0 by omega) ▸ inferInstance
    exact det_isEmpty
  · have hpos : NeZero (N - 1) := ⟨by omega⟩
    rw [dworkMatZero, det_companionMat]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, ← pow_add,
      ← two_mul, even_two_mul (N - 1) |>.neg_one_pow]

/-- The determinant of `dworkMatZero N R` is always a unit in `R`. -/
theorem isUnit_det_dworkMatZero (N : ℕ) (R : Type*) [CommRing R] : IsUnit (dworkMatZero N R).det :=
    det_dworkMatZero N R ▸ isUnit_one

/-- Unipotence of `dworkMatZero N R`: $(A_0 - 1)^{N-1} = 0$. -/
theorem dworkMatZero_sub_one_pow_eq_zero (N : ℕ) (R : Type*) [CommRing R] : (dworkMatZero N R - 1) ^
    (N - 1) = 0 := by
  simpa [charpoly_dworkMatZero, dworkPolyZero] using aeval_self_charpoly (dworkMatZero N R)

/-- Maximal unipotence of `dworkMatZero N R`: $(A_0 - 1)^{N-2} \ne 0$ when $R$ is nontrivial. -/
theorem dworkMatZero_sub_one_pow_pred_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {N : ℕ} (hN :
    2 ≤ N) : (dworkMatZero N R - 1) ^ (N - 2) ≠ 0 := by
  let P : R[X] := (X - 1) ^ (N - 2)
  obtain ⟨hPmonic, hPdeg⟩ := monic_deg_X_sub_one_pow (R := R) (N - 2)
  intro hzero
  have hvec := aeval_mulVec_single_zero (fun j : Fin (N - 1) ↦ (-1 : R) ^ (N - 1 - (j : ℕ)) * ((N -
    1).choose (j : ℕ) : R)) (by omega) (P := P) (hPdeg ▸ show N - 2 < N - 1 by omega)
  have haeval : aeval (dworkMatZero N R) P = (dworkMatZero N R - 1) ^ (N - 2) := by simp [P]
  rw [← dworkMatZero, haeval, hzero, zero_mulVec] at hvec
  have h1 := congrFun hvec ⟨N - 2, by omega⟩
  change (0 : R) = P.coeff (N - 2) at h1
  rw [← (show P.natDegree = N - 2 from hPdeg), ← leadingCoeff, (show P.Monic from
    hPmonic).leadingCoeff] at h1
  exact zero_ne_one h1

/-- `dworkMatInfty N R` packaged as an element of $\mathrm{GL}_{N-1}(R)$. -/
noncomputable def dworkMatInftyUnit (N : ℕ) (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup
    (Fin (N - 1)) R := ((dworkMatInfty N R).isUnit_iff_isUnit_det.mpr (isUnit_det_dworkMatInfty N
    R)).unit

/-- `dworkMatZero N R` packaged as an element of $\mathrm{GL}_{N-1}(R)$. -/
noncomputable def dworkMatZeroUnit (N : ℕ) (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin
    (N - 1)) R := ((dworkMatZero N R).isUnit_iff_isUnit_det.mpr (isUnit_det_dworkMatZero N R)).unit

/-- The conifold monodromy element $M_1 = A_\infty^{-1} A_0 \in \mathrm{GL}_{N-1}(R)$. -/
noncomputable def dworkMatOneUnit (N : ℕ) (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin
    (N - 1)) R := (dworkMatInftyUnit N R)⁻¹ * dworkMatZeroUnit N R

/-- The conifold monodromy matrix $M_1 = A_\infty^{-1} A_0 \in M_{N-1}(R)$. -/
noncomputable def dworkMatOne (N : ℕ) (R : Type*) [CommRing R] : Matrix (Fin (N - 1)) (Fin (N - 1))
    R := ((dworkMatInftyUnit N R)⁻¹ * dworkMatZeroUnit N R : Matrix.GeneralLinearGroup (Fin (N - 1))
    R)

private lemma dworkMatOne_eq_inv_mul (N : ℕ) (R : Type*) [CommRing R] : dworkMatOne N R =
    (dworkMatInfty N R)⁻¹ * dworkMatZero N R := by
  rw [dworkMatOne, Units.val_mul, Matrix.coe_units_inv, dworkMatInftyUnit, dworkMatZeroUnit,
    IsUnit.unit_spec, IsUnit.unit_spec]

/-- Fundamental monodromy relation $A_\infty M_1 = A_0$. -/
theorem dworkMatInfty_mul_dworkMatOne (N : ℕ) (R : Type*) [CommRing R] : dworkMatInfty N R *
    dworkMatOne N R = dworkMatZero N R := by
  rw [dworkMatOne_eq_inv_mul, mul_nonsing_inv_cancel_left _ _ (isUnit_det_dworkMatInfty N R)]

/-- Determinant of the conifold monodromy matrix: $\det M_1 = (-1)^{N-1}$. -/
theorem det_dworkMatOne (N : ℕ) (R : Type*) [CommRing R] : (dworkMatOne N R).det = (-1 : R) ^ (N -
    1) := by
  have hprod := congrArg Matrix.det (dworkMatInfty_mul_dworkMatOne N R)
  rw [det_mul, det_dworkMatInfty, det_dworkMatZero] at hprod
  calc
    (dworkMatOne N R).det =
        (-1 : R) ^ (N - 1) * ((-1 : R) ^ (N - 1) * (dworkMatOne N R).det) := by
      rw [← mul_assoc, ← pow_add, ← two_mul, even_two_mul (N - 1) |>.neg_one_pow, one_mul]
    _ = (-1 : R) ^ (N - 1) := by rw [hprod, mul_one]

/-! ### 2. Exact conifold pseudoreflection dichotomy -/
private lemma val_add_one_lt_of_ne {N : ℕ} (hN : 2 ≤ N) {j : Fin (N - 1)} (hj : j ≠ ⟨N - 2, by
    omega⟩) : (j : ℕ) + 1 < N - 1 := by
  have hne : (j : ℕ) ≠ N - 2 := fun h ↦ hj (Fin.ext h)
  have hjle := j.isLt
  omega
section ConifoldRing
variable {R : Type*} [CommRing R]
private lemma mulVec_eq_last_smul {N : ℕ} (hN : 2 ≤ N) {M : Matrix (Fin (N - 1)) (Fin (N - 1)) R}
    (hlt : ∀ {j : Fin (N - 1)}, (j : ℕ) + 1 < N - 1 → M *ᵥ Pi.single j 1 = 0) (x : Fin (N - 1) → R)
    : M *ᵥ x = x ⟨N - 2, by omega⟩ • (M *ᵥ Pi.single ⟨N - 2, by omega⟩ 1) := by
  let last : Fin (N - 1) := ⟨N - 2, by omega⟩
  conv_lhs =>
    rw [show x = ∑ j : Fin (N - 1), x j • Pi.single j 1 by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]]
  rw [mulVec_sum]
  exact Finset.sum_eq_single last (fun j _ hj ↦ by rw [mulVec_smul, hlt (val_add_one_lt_of_ne hN
    hj), smul_zero]) (fun hmem ↦ absurd (Finset.mem_univ last) hmem) |>.trans (mulVec_smul _ _ _)

/-- `dworkMatZero N R` and `dworkMatInfty N R` agree on their first $N - 2$ columns. -/
theorem dworkMatZero_sub_infty_single_lt {N : ℕ} {j : Fin (N - 1)} (hj : (j : ℕ) + 1 < N - 1) :
    (dworkMatZero N R - dworkMatInfty N R) *ᵥ Pi.single j 1 = 0 := by
  rw [sub_mulVec, dworkMatZero, dworkMatInfty, companionMat_single_lt _ hj, companionMat_single_lt _
    hj, sub_self]

/-- The sum of the entries of the final column of $A_0 - A_\infty$ equals $(N : R)$. -/
theorem sum_dworkMatZero_sub_dworkMatInfty_last {N : ℕ} (hN : 2 ≤ N) : (∑ i : Fin (N - 1),
    ((dworkMatZero N R - dworkMatInfty N R) *ᵥ Pi.single ⟨N - 2, by omega⟩ 1) i) = (N : R) := by
  have hlast : ((⟨N - 2, by omega⟩ : Fin (N - 1)) : ℕ) + 1 = N - 1 := show N - 2 + 1 = N - 1 by
    omega
  rw [sub_mulVec, dworkMatZero, dworkMatInfty, companionMat_single_last _ hlast,
    companionMat_single_last _ hlast]
  simp only [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_dworkZero_coeffs hN, neg_neg,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_one, ←
    Nat.cast_add, show 1 + (N - 1) = N by omega]

private lemma diff_last_ne_zero {N : ℕ} (hN : 2 ≤ N) (hN0 : (N : R) ≠ 0) : (dworkMatZero N R -
    dworkMatInfty N R) *ᵥ Pi.single ⟨N - 2, by omega⟩ 1 ≠ 0 := fun hz ↦ hN0 (by simpa [hz] using
    (sum_dworkMatZero_sub_dworkMatInfty_last (R := R) hN).symm)

private lemma matOne_single_lt {N : ℕ} {j : Fin (N - 1)} (hj : (j : ℕ) + 1 < N - 1) : dworkMatOne N
    R *ᵥ Pi.single j 1 = Pi.single j 1 := by
  have hsub := dworkMatZero_sub_infty_single_lt (R := R) hj
  rw [sub_mulVec, sub_eq_zero] at hsub
  rw [dworkMatOne_eq_inv_mul, ← mulVec_mulVec, hsub, mulVec_mulVec, nonsing_inv_mul _
    (isUnit_det_dworkMatInfty N R), one_mulVec]

private lemma matOne_sub_single_lt {N : ℕ} {j : Fin (N - 1)} (hj : (j : ℕ) + 1 < N - 1) :
    (dworkMatOne N R - 1) *ᵥ Pi.single j 1 = 0 := by
  rw [sub_mulVec, matOne_single_lt hj, one_mulVec, sub_self]

private lemma matOne_sub_last_ne_zero {N : ℕ} (hN : 2 ≤ N) (hN0 : (N : R) ≠ 0) : (dworkMatOne N R -
    1) *ᵥ Pi.single ⟨N - 2, by omega⟩ 1 ≠ 0 := by
  intro hzero
  have himg : dworkMatInfty N R *ᵥ ((dworkMatOne N R - 1) *ᵥ Pi.single ⟨N - 2, by omega⟩ 1) =
      (dworkMatZero N R - dworkMatInfty N R) *ᵥ Pi.single ⟨N - 2, by omega⟩ 1 := by
    rw [mulVec_mulVec, mul_sub, dworkMatInfty_mul_dworkMatOne, mul_one]
  rw [hzero, mulVec_zero] at himg
  exact diff_last_ne_zero hN hN0 himg.symm

private lemma matOne_sub_last_last {N : ℕ} (hN : 2 ≤ N) : (dworkMatOne N R - 1) ⟨N - 2, by omega⟩ ⟨N
    - 2, by omega⟩ = (-1 : R) ^ (N - 1) - 1 := by
  let last : Fin (N - 1) := ⟨N - 2, by omega⟩
  have htri : (dworkMatOne N R).IsUpperTriangular := fun i j hij ↦ by
    have hji : (j : ℕ) < (i : ℕ) := hij
    have hile := i.isLt
    have hcol := congrFun (matOne_single_lt (R := R) (j := j) (by omega)) i
    rwa [mulVec_single_one, col_apply, Pi.single_eq_of_ne (ne_of_gt (show j < i from hij))] at hcol
  have hdet := det_dworkMatOne N R
  rw [det_of_isUpperTriangular htri, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    at hdet
  have hprod1 : ∏ i ∈ Finset.univ.erase last, dworkMatOne N R i i = 1 := Finset.prod_eq_one fun i hi
      ↦ by
      have hcol := congrFun (matOne_single_lt (R := R) (val_add_one_lt_of_ne hN
        (Finset.ne_of_mem_erase hi))) i
      rwa [mulVec_single_one, col_apply, Pi.single_eq_same] at hcol
  rw [hprod1, mul_one] at hdet
  change dworkMatOne N R last last - (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) R) last last = _
  rw [hdet, one_apply_eq]

/-- Trace of `dworkMatOne N R - 1` for $N \ge 2$: $\mathrm{tr}(M_1 - 1) = (-1)^{N-1} - 1$. -/
theorem trace_dworkMatOne_sub_one {N : ℕ} (hN : 2 ≤ N) : (dworkMatOne N R - 1).trace = (-1 : R) ^ (N
    - 1) - 1 := by
  let last : Fin (N - 1) := ⟨N - 2, by omega⟩
  rw [trace, Finset.sum_eq_single last]
  · rw [diag_apply, matOne_sub_last_last hN]
  · intro i _ hilast
    have hcol := congrFun (matOne_sub_single_lt (R := R) (val_add_one_lt_of_ne hN hilast)) i
    rw [mulVec_single_one, col_apply, Pi.zero_apply] at hcol
    simpa [diag_apply] using hcol
  · exact fun hmem ↦ absurd (Finset.mem_univ last) hmem

/-- Universal quadratic relation $(M_1 - 1)^2 = ((-1)^{N-1} - 1) \cdot (M_1 - 1)$. -/
theorem dworkMatOne_sub_one_sq {N : ℕ} (hN : 2 ≤ N) : (dworkMatOne N R - 1) ^ 2 = ((-1 : R) ^ (N -
    1) - 1) • (dworkMatOne N R - 1) := by
  let last : Fin (N - 1) := ⟨N - 2, by omega⟩
  have h1 := mulVec_eq_last_smul (R := R) hN matOne_sub_single_lt
  have hulast : ((dworkMatOne N R - 1) *ᵥ Pi.single last 1) last = (-1 : R) ^ (N - 1) - 1 := by
    rw [mulVec_single_one, col_apply, matOne_sub_last_last hN]
  ext i j
  have hcol : ∀ M : Matrix (Fin (N - 1)) (Fin (N - 1)) R, M i j = (M *ᵥ Pi.single j 1) i := fun M ↦
    by rw [mulVec_single_one, col_apply]
  rw [hcol ((dworkMatOne N R - 1) ^ 2), hcol (((-1 : R) ^ (N - 1) - 1) • (dworkMatOne N R - 1)), sq,
    ← mulVec_mulVec, h1 (Pi.single j 1), mulVec_smul, h1 ((dworkMatOne N R - 1) *ᵥ Pi.single last
    1), hulast, smul_mulVec, h1 (Pi.single j 1), smul_smul, smul_smul, mul_comm]

/-- Odd-$N$ conifold transvection: when $N$ is odd, $\det M_1 = 1$. -/
theorem det_dworkMatOne_of_odd {N : ℕ} (hodd : Odd N) : (dworkMatOne N R).det = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  rw [det_dworkMatOne, Nat.add_sub_cancel, even_two_mul k |>.neg_one_pow]

/-- Odd-$N$ conifold transvection: when $N \ge 2$ is odd, $(M_1 - 1)^2 = 0$. -/
theorem dworkMatOne_sub_one_sq_eq_zero_of_odd {N : ℕ} (hN : 2 ≤ N) (hodd : Odd N) : (dworkMatOne N R
    - 1) ^ 2 = 0 := by
  obtain ⟨k, _⟩ := hodd
  rw [dworkMatOne_sub_one_sq hN, Even.neg_one_pow ⟨k, by omega⟩, sub_self, zero_smul]

/-- Even-$N$ conifold reflection: when $N \ge 2$ is even, $\det M_1 = -1$. -/
theorem det_dworkMatOne_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N) : (dworkMatOne N R).det = -1
    := by
  obtain ⟨k, _⟩ := heven
  rw [det_dworkMatOne, Odd.neg_one_pow ⟨k - 1, by omega⟩]

/-- Even-$N$ conifold involution: when $N \ge 2$ is even, $M_1^2 = 1$. -/
theorem dworkMatOne_sq_eq_one_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N) : dworkMatOne N R ^ 2 =
    1 := by
  obtain ⟨k, _⟩ := heven
  have hsq := dworkMatOne_sub_one_sq (R := R) hN
  rw [Odd.neg_one_pow ⟨k - 1, by omega⟩] at hsq
  ext i j
  have hent := congrFun (congrFun hsq i) j
  simp only [sq, sub_mul, mul_sub, one_mul, mul_one, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at hent ⊢
  linear_combination hent
end ConifoldRing
section ConifoldField
variable {K : Type*} [Field K]
private lemma finrank_range_eq_one {N : ℕ} (hN : 2 ≤ N) {M : Matrix (Fin (N - 1)) (Fin (N - 1)) K}
    (hlt : ∀ {j : Fin (N - 1)}, (j : ℕ) + 1 < N - 1 → M *ᵥ Pi.single j 1 = 0) (hne : M *ᵥ Pi.single
    ⟨N - 2, by omega⟩ 1 ≠ 0) : Module.finrank K (LinearMap.range (Matrix.toLin' M)) = 1 := by
  let v := M *ᵥ Pi.single ⟨N - 2, by omega⟩ 1
  have hspan : LinearMap.range (Matrix.toLin' M) = Submodule.span K {v} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem v _).mpr ⟨Pi.single ⟨N - 2, by
      omega⟩ 1, rfl⟩)
    rintro y ⟨x, rfl⟩
    rw [Matrix.toLin'_apply, mulVec_eq_last_smul hN hlt x]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  rw [hspan, finrank_span_singleton hne]

/-- Over any field $K$ with $(N : K) \ne 0$ and $N \ge 2$, $\mathrm{im}(A_0 - A_\infty)$ has
dimension $1$. -/
theorem finrank_range_dworkMatZero_sub_dworkMatInfty {N : ℕ} (hN : 2 ≤ N) (hN0 : (N : K) ≠ 0) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (dworkMatZero N K - dworkMatInfty N K))) = 1 :=
    finrank_range_eq_one hN dworkMatZero_sub_infty_single_lt (diff_last_ne_zero hN hN0)

/-- Over any field $K$ with $(N : K) \ne 0$ and $N \ge 2$, $\dim_K \mathrm{im}(M_1 - 1) = 1$. -/
theorem finrank_range_dworkMatOne_sub_one {N : ℕ} (hN : 2 ≤ N) (hN0 : (N : K) ≠ 0) : Module.finrank
    K (LinearMap.range (Matrix.toLin' (dworkMatOne N K - 1))) = 1 := finrank_range_eq_one hN
    matOne_sub_single_lt (matOne_sub_last_ne_zero hN hN0)
end ConifoldField

/-! ### 3. Beukers–Heckman absolute irreducibility, Schur rigidity, and pairing parity -/
section InvariantFormRing
variable {R : Type*} [CommRing R]
/-- Predicate that $B \in M_{N-1}(R)$ is a bilinear form invariant under $A_0$ and $A_\infty$. -/
def IsDworkInvariantForm (N : ℕ) (B : Matrix (Fin (N - 1)) (Fin (N - 1)) R) : Prop := (dworkMatZero
    N R)ᵀ * B * dworkMatZero N R = B ∧ (dworkMatInfty N R)ᵀ * B * dworkMatInfty N R = B

@[simp] theorem isDworkInvariantForm_iff {N : ℕ} {B : Matrix (Fin (N - 1)) (Fin (N - 1)) R} :
    IsDworkInvariantForm N B ↔ (dworkMatZero N R)ᵀ * B * dworkMatZero N R = B ∧ (dworkMatInfty N R)ᵀ
    * B * dworkMatInfty N R = B := Iff.rfl

/-- Equivalence of $(A_0, A_\infty)$-invariance and $(M_1, A_\infty)$-invariance of $B$. -/
theorem isDworkInvariantForm_iff_one_infty {N : ℕ} {B : Matrix (Fin (N - 1)) (Fin (N - 1)) R} :
    IsDworkInvariantForm N B ↔ (dworkMatOne N R)ᵀ * B * dworkMatOne N R = B ∧ (dworkMatInfty N R)ᵀ *
    B * dworkMatInfty N R = B := by
  refine ⟨fun hB ↦ ⟨?_, hB.2⟩, fun ⟨h1, hInf⟩ ↦ ⟨?_, hInf⟩⟩
  · calc
      (dworkMatOne N R)ᵀ * B * dworkMatOne N R =
          (dworkMatInfty N R * dworkMatOne N R)ᵀ * B *
            (dworkMatInfty N R * dworkMatOne N R) := by
        conv_lhs => rw [← hB.2]
        simp [transpose_mul, Matrix.mul_assoc]
      _ = B := by rw [dworkMatInfty_mul_dworkMatOne, hB.1]
  · rw [← dworkMatInfty_mul_dworkMatOne]
    calc
      (dworkMatInfty N R * dworkMatOne N R)ᵀ * B * (dworkMatInfty N R * dworkMatOne N R) =
          (dworkMatOne N R)ᵀ * ((dworkMatInfty N R)ᵀ * B * dworkMatInfty N R) *
            dworkMatOne N R := by simp [transpose_mul, Matrix.mul_assoc]
      _ = B := by rw [hInf, h1]

private lemma IsDworkInvariantForm.transpose {N : ℕ} {B : Matrix (Fin (N - 1)) (Fin (N - 1)) R}
    (hB : IsDworkInvariantForm N B) : IsDworkInvariantForm N Bᵀ :=
  ⟨by simpa [transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hB.1,
    by simpa [transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hB.2⟩

private lemma conj_apply_dotProduct {d : ℕ} (C G : Matrix (Fin d) (Fin d) R) (i j : Fin d) : (Cᵀ * G
    * C) i j = dotProduct (C *ᵥ Pi.single i 1) (G *ᵥ (C *ᵥ Pi.single j 1)) := by
  calc
    (Cᵀ * G * C) i j = dotProduct (Pi.single i 1) ((Cᵀ * G * C) *ᵥ Pi.single j 1) := by
      rw [single_dotProduct, one_mul, mulVec_single_one, col_apply]
    _ = dotProduct (C *ᵥ Pi.single i 1) (G *ᵥ (C *ᵥ Pi.single j 1)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]

private lemma infty_single_lt {N : ℕ} {j : Fin (N - 1)} (hj : (j : ℕ) + 1 < N - 1) : dworkMatInfty N
    R *ᵥ Pi.single j 1 = Pi.single ⟨(j : ℕ) + 1, hj⟩ 1 := companionMat_single_lt _ hj

private lemma infty_single_last {N : ℕ} {j : Fin (N - 1)} (hj : (j : ℕ) + 1 = N - 1) : dworkMatInfty
    N R *ᵥ Pi.single j 1 = -(fun _ ↦ 1) := companionMat_single_last _ hj

private lemma infty_sum_pow {N : ℕ} (hN : 1 ≤ N) : dworkMatInfty N R ^ (N - 1) + ∑ k : Fin (N - 1),
    dworkMatInfty N R ^ (k : ℕ) = 0 := by
  have hch : aeval (dworkMatInfty N R) (dworkPolyInfty N (R := R)) = 0 := charpoly_dworkMatInfty (R
    := R) hN ▸ aeval_self_charpoly _
  rw [dworkPolyInfty, congrArg Finset.range (show N = (N - 1) + 1 by omega), Finset.sum_range_succ,
    add_comm, ← Fin.sum_univ_eq_sum_range, map_add, map_sum] at hch
  simpa only [map_pow, aeval_X] using hch

private lemma infty_mulVec_pos {N : ℕ} (hN : 2 ≤ N) (v : Fin (N - 1) → R) {i : Fin (N - 1)} (hi : 0
    < (i : ℕ)) : (dworkMatInfty N R *ᵥ v) i = v ⟨(i : ℕ) - 1, by omega⟩ - v ⟨N - 2, by omega⟩ := by
  let last : Fin (N - 1) := ⟨N - 2, by omega⟩
  let prev : Fin (N - 1) := ⟨(i : ℕ) - 1, by omega⟩
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ last), dworkMatInfty,
    companionMat_apply_last _ i (show N - 2 + 1 = N - 1 by omega), neg_one_mul]
  have hprev_mem : prev ∈ Finset.univ.erase last := Finset.mem_erase.mpr ⟨fun h ↦ by
      have hv : (i : ℕ) - 1 = N - 2 := congrArg Fin.val h
      omega, Finset.mem_univ _⟩
  rw [Finset.sum_eq_single prev]
  · have hip : (i : ℕ) = (prev : ℕ) + 1 := show (i : ℕ) = (i : ℕ) - 1 + 1 by omega
    rw [companionMat_apply_lt _ (show (i : ℕ) - 1 + 1 < N - 1 by omega)]
    dsimp [last, prev]
    simp [hip, sub_eq_add_neg, add_comm]
  · intro j hj hjprev
    have hine : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hjprev (Fin.ext (show (j : ℕ) = (i : ℕ) - 1 by
      omega))
    simp [companionMat_apply_lt _ (val_add_one_lt_of_ne hN (Finset.ne_of_mem_erase hj)), hine]
  · exact fun hmem ↦ absurd hprev_mem hmem

private lemma infty_pow_u_last {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ N - 1) :
    ((dworkMatInfty N R ^ k) *ᵥ ((dworkMatOne N R - 1) *ᵥ Pi.single ⟨N - 2, by omega⟩ 1)) ⟨N - 2, by
    omega⟩ = (-1 : R) ^ (k - 1) * (N.choose k : R) := by
  let last : Fin (N - 1) := ⟨N - 2, by omega⟩
  have hlast_eq : (last : ℕ) + 1 = N - 1 := show N - 2 + 1 = N - 1 by omega
  let w := (dworkMatZero N R - dworkMatInfty N R) *ᵥ Pi.single last 1
  have hw_val : ∀ r : Fin (N - 1), w r = 1 - (-1 : R) ^ (N - 1 - (r : ℕ)) * ((N - 1).choose (r : ℕ)
      : R) := fun r ↦ by
    change ((dworkMatZero N R - dworkMatInfty N R) *ᵥ Pi.single last 1) r = _
    rw [sub_mulVec, dworkMatZero, dworkMatInfty, companionMat_single_last _ hlast_eq,
      companionMat_single_last _ hlast_eq]
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  have hshift : ∀ m : ℕ, m ≤ N - 2 → ∀ i : Fin (N - 1), m ≤ (i : ℕ) → ((dworkMatInfty N R ^ m) *ᵥ w)
      i = w ⟨(i : ℕ) - m, by omega⟩ - if h0 : m = 0 then 0 else w ⟨N - 1 - m, by omega⟩ := fun m ↦
      by
    induction m with
    | zero => exact fun _ _ _ ↦ by simp
    | succ m ih =>
      intro hm i hmi
      rw [pow_succ', ← mulVec_mulVec, infty_mulVec_pos hN _ (by omega), ih (by omega) ⟨(i : ℕ) - 1,
        by omega⟩ (show m ≤ (i : ℕ) - 1 by omega), ih (by omega) last (show m ≤ N - 2 by omega)]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, show (⟨(i : ℕ) - 1 - m, by omega⟩ : Fin (N - 1)) =
        ⟨(i : ℕ) - (m + 1), by omega⟩ from Fin.ext (show (i : ℕ) - 1 - m = (i : ℕ) - (m + 1) by
        omega), show (⟨(last : ℕ) - m, by omega⟩ : Fin (N - 1)) = ⟨N - 1 - (m + 1), by omega⟩ from
        Fin.ext (show N - 2 - m = N - 1 - (m + 1) by omega)]
      ring
  have hk_eq : k = (k - 1) + 1 := by omega
  have hAu : dworkMatInfty N R *ᵥ ((dworkMatOne N R - 1) *ᵥ Pi.single last 1) = w := by
    rw [mulVec_mulVec, mul_sub, dworkMatInfty_mul_dworkMatOne, mul_one]
  rw [hk_eq, pow_succ, ← mulVec_mulVec, hAu, ← hk_eq, hshift (k - 1) (by omega) last (show k - 1 ≤ N
    - 2 by omega)]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp only [Nat.sub_self, ↓reduceDIte, sub_zero, pow_zero, one_mul, Nat.choose_one_right]
    rw [show (⟨(last : ℕ) - 0, by omega⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ from rfl, hw_val]
    simp only [show N - 1 - (N - 2) = 1 by omega, pow_one, neg_one_mul, sub_neg_eq_add]
    rw [show (N - 1).choose (N - 2) = N - 1 by
        rw [show N - 2 = (N - 1) - 1 by omega, Nat.choose_symm (by omega), Nat.choose_one_right],
      ← Nat.cast_one, ← Nat.cast_add, show 1 + (N - 1) = N by omega]
  · simp only [show k - 1 ≠ 0 by omega, ↓reduceDIte]
    rw [show (⟨(last : ℕ) - (k - 1), by omega⟩ : Fin (N - 1)) = ⟨N - 1 - k, by omega⟩ from Fin.ext
      (show N - 2 - (k - 1) = N - 1 - k by omega), show (⟨N - 1 - (k - 1), by omega⟩ : Fin (N - 1))
      = ⟨N - k, by omega⟩ from Fin.ext (show N - 1 - (k - 1) = N - k by omega), hw_val, hw_val]
    simp only [show N - 1 - (N - 1 - k) = k by omega, show N - 1 - (N - k) = k - 1 by omega]
    have hch2 : (N - 1).choose (N - k) = (N - 1).choose (k - 1) := by
      rw [show N - k = (N - 1) - (k - 1) by omega, Nat.choose_symm (by omega)]
    have hpascal : (((N - 1).choose (k - 1) : R) + ((N - 1).choose k : R)) = (N.choose k : R) := by
      have hp : ((N - 1) + 1).choose ((k - 1) + 1) = (N - 1).choose (k - 1) + (N - 1).choose ((k -
        1) + 1) := Nat.choose_succ_succ (N - 1) (k - 1)
      rw [show N - 1 + 1 = N by omega, show k - 1 + 1 = k by omega] at hp
      rw [← Nat.cast_add, hp]
    have hpow : (-1 : R) ^ k = -((-1 : R) ^ (k - 1)) := by
      conv_lhs => rw [hk_eq, pow_succ, mul_neg_one]
    rw [Nat.choose_symm hkd, hch2, hpow, ← hpascal]
    ring
end InvariantFormRing
section FieldRigidity
variable {K : Type*} [Field K]
/-- Over any field $K$ in which $(N : K) \ne 0$, `dworkPolyZero N` and `dworkPolyInfty N` are
coprime in $K[X]$. -/
theorem isCoprime_dworkPolyZero_dworkPolyInfty {N : ℕ} (hN0 : (N : K) ≠ 0) : IsCoprime
    (dworkPolyZero N (R := K)) (dworkPolyInfty N (R := K)) := by
  obtain ⟨Q, hQ⟩ : X - C (1 : K) ∣ dworkPolyInfty N (R := K) - C ((dworkPolyInfty N (R := K)).eval
    1) := dvd_iff_isRoot.mpr (by simp)
  have he : (dworkPolyInfty N (R := K)).eval 1 = (N : K) := by simp [dworkPolyInfty, eval_finsetSum]
  rw [map_one, he] at hQ
  refine (show IsCoprime (X - 1 : K[X]) (dworkPolyInfty N (R := K)) from ?_).pow_left
  refine ⟨-C (N : K)⁻¹ * Q, C (N : K)⁻¹, ?_⟩
  rw [sub_eq_iff_eq_add.mp hQ, show -C (N : K)⁻¹ * Q * (X - 1) + C (N : K)⁻¹ * ((X - 1) * Q + C (N :
    K)) = C (N : K)⁻¹ * C (N : K) by ring, ← map_mul, inv_mul_cancel₀ hN0, map_one]

private lemma eq_bot_of_coprime {d : ℕ} {M0 MInf : Matrix (Fin d) (Fin d) K} {P0 PInf : K[X]} (hch0
    : aeval M0 P0 = 0) (hchInf : aeval MInf PInf = 0) (hcop : IsCoprime P0 PInf) {W : Submodule K
    (Fin d → K)} (hW0 : ∀ w ∈ W, M0 *ᵥ w ∈ W) (hagree : ∀ w ∈ W, M0 *ᵥ w = MInf *ᵥ w) : W = ⊥ := by
  have hpow : ∀ (k : ℕ) {w : Fin d → K}, w ∈ W → (M0 ^ k) *ᵥ w ∈ W ∧ (M0 ^ k) *ᵥ w = (MInf ^ k) *ᵥ w
      := fun k ↦ by
    induction k with
    | zero =>
      intro w hw
      simp [hw]
    | succ k ih =>
      intro w hw
      obtain ⟨hmem, heq⟩ := ih hw
      rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, ← heq]
      exact ⟨hW0 _ hmem, hagree _ hmem⟩
  have haeval : ∀ (Q : K[X]) {w : Fin d → K}, w ∈ W → (aeval M0 Q) *ᵥ w ∈ W ∧ (aeval M0 Q) *ᵥ w =
      (aeval MInf Q) *ᵥ w := fun Q ↦ by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      intro w hw
      rw [map_add, map_add, add_mulVec, add_mulVec]
      exact ⟨W.add_mem (ihp hw).1 (ihq hw).1, congrArg₂ (· + ·) (ihp hw).2 (ihq hw).2⟩
    | monomial n a =>
      intro w hw
      rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_mul_assoc, one_mul, smul_mulVec, smul_mulVec]
      exact ⟨W.smul_mem a (hpow n hw).1, congrArg (a • ·) (hpow n hw).2⟩
  obtain ⟨A, B, hAB⟩ := hcop
  refine eq_bot_iff.mpr fun w hw ↦ ?_
  have hid := congrArg (fun M : Matrix (Fin d) (Fin d) K ↦ M *ᵥ w) (congrArg (aeval M0) hAB)
  simp only [map_add, map_mul, map_one, add_mulVec, one_mulVec] at hid
  rw [hch0, mul_zero, zero_mulVec, zero_add, ← map_mul, mul_comm B PInf, map_mul, ← mulVec_mulVec,
    (haeval PInf (haeval B hw).1).2, hchInf, zero_mulVec] at hid
  exact hid.symm

private def dotOrtho {d : ℕ} (U : Submodule K (Fin d → K)) : Submodule K (Fin d → K) where
  carrier := {y : Fin d → K | ∀ u ∈ U, dotProduct y u = 0}
  add_mem' ha hb u hu := by rw [add_dotProduct, ha u hu, hb u hu, add_zero]
  zero_mem' u _ := zero_dotProduct u
  smul_mem' c y hy u hu := by rw [smul_dotProduct, hy u hu, smul_eq_mul, mul_zero]

private lemma eq_top_of_dotOrtho {d : ℕ} {U : Submodule K (Fin d → K)} (hbot : dotOrtho U = ⊥) : U =
    ⊤ := by
  refine Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr fun φ hφ ↦ ?_)
  let y : Fin d → K := fun i ↦ φ (Pi.single i 1)
  have hyφ : ∀ x : Fin d → K, dotProduct y x = φ x := fun x ↦ by
    conv_rhs =>
      rw [show x = ∑ i : Fin d, x i • Pi.single i 1 by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hy : y ∈ dotOrtho U := fun u hu ↦ (hyφ u).trans ((Submodule.mem_dualAnnihilator φ).mp hφ u
    hu)
  rw [hbot, Submodule.mem_bot] at hy
  exact LinearMap.ext fun x ↦ by rw [← hyφ x, hy, zero_dotProduct, LinearMap.zero_apply]

/-- **Beukers–Heckman Absolute Irreducibility**: over any field $K$ with $(N : K) \ne 0$ and
$N \ge 2$, every $(A_0, A_\infty)$-invariant subspace of $K^{N-1}$ is $\bot$ or $\top$. -/
theorem dwork_irreducible_subspace {N : ℕ} (hN : 2 ≤ N) (hN0 : (N : K) ≠ 0) (U : Submodule K (Fin (N
    - 1) → K)) (hU0 : ∀ u ∈ U, Matrix.toLin' (dworkMatZero N K) u ∈ U) (hUInf : ∀ u ∈ U,
    Matrix.toLin' (dworkMatInfty N K) u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  have hN1 : 1 ≤ N := by omega
  have hcop := isCoprime_dworkPolyZero_dworkPolyInfty hN0
  have hch0 : aeval (dworkMatZero N K) (dworkPolyZero N (R := K)) = 0 := charpoly_dworkMatZero N K ▸
    aeval_self_charpoly _
  have hchInf : aeval (dworkMatInfty N K) (dworkPolyInfty N (R := K)) = 0 := charpoly_dworkMatInfty
    (R := K) hN1 ▸ aeval_self_charpoly _
  by_cases hdiff : ∀ u ∈ U, (dworkMatZero N K - dworkMatInfty N K) *ᵥ u = 0
  · exact Or.inl <| eq_bot_of_coprime hch0 hchInf hcop hU0 fun u hu ↦ sub_eq_zero.mp (by rw [←
      sub_mulVec, hdiff u hu])
  · right
    push Not at hdiff
    obtain ⟨u₀, hu₀U, hu₀ne⟩ := hdiff
    let last : Fin (N - 1) := ⟨N - 2, by omega⟩
    let col := (dworkMatZero N K - dworkMatInfty N K) *ᵥ Pi.single last 1
    have hsmul : u₀ last • col = (dworkMatZero N K - dworkMatInfty N K) *ᵥ u₀ :=
      (mulVec_eq_last_smul hN dworkMatZero_sub_infty_single_lt u₀).symm
    have hscalar_ne : u₀ last ≠ 0 := fun hz ↦ hu₀ne (by rw [← hsmul, hz, zero_smul])
    have hdiff_mem : (dworkMatZero N K - dworkMatInfty N K) *ᵥ u₀ ∈ U := by
      rw [sub_mulVec]
      exact U.sub_mem (hU0 u₀ hu₀U) (hUInf u₀ hu₀U)
    have hcol_mem : col ∈ U := by
      have h1 := U.smul_mem (u₀ last)⁻¹ hdiff_mem
      rwa [← hsmul, inv_smul_smul₀ hscalar_ne] at h1
    have hch0T : aeval (dworkMatZero N K)ᵀ (dworkPolyZero N (R := K)) = 0 := by
      rw [← charpoly_dworkMatZero, ← charpoly_transpose]
      exact aeval_self_charpoly _
    have hchInfT : aeval (dworkMatInfty N K)ᵀ (dworkPolyInfty N (R := K)) = 0 := by
      rw [← charpoly_dworkMatInfty hN1, ← charpoly_transpose]
      exact aeval_self_charpoly _
    have hortho0 : ∀ y ∈ dotOrtho U, (dworkMatZero N K)ᵀ *ᵥ y ∈ dotOrtho U := fun y hy u hu ↦ by
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      exact hy _ (hU0 u hu)
    have hortho_agree : ∀ y ∈ dotOrtho U, (dworkMatZero N K)ᵀ *ᵥ y = (dworkMatInfty N K)ᵀ *ᵥ y :=
        fun y hy ↦ by
      ext i
      have hdot : dotProduct (((dworkMatZero N K)ᵀ - (dworkMatInfty N K)ᵀ) *ᵥ y) (Pi.single i 1) = 0
          := by
        rw [← transpose_sub, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm,
          mulVec_eq_last_smul hN dworkMatZero_sub_infty_single_lt]
        exact hy _ (U.smul_mem _ hcol_mem)
      rw [dotProduct_single_one, sub_mulVec, Pi.sub_apply] at hdot
      exact sub_eq_zero.mp hdot
    exact eq_top_of_dotOrtho (eq_bot_of_coprime hch0T hchInfT hcop hortho0 hortho_agree)

/-- Equivalent irreducibility criterion in terms of $(M_1, A_\infty)$. -/
theorem dwork_irreducible_one_infty {N : ℕ} (hN : 2 ≤ N) (hN0 : (N : K) ≠ 0) (U : Submodule K (Fin
    (N - 1) → K)) (hU1 : ∀ u ∈ U, Matrix.toLin' (dworkMatOne N K) u ∈ U) (hUInf : ∀ u ∈ U,
    Matrix.toLin' (dworkMatInfty N K) u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  refine dwork_irreducible_subspace hN hN0 U (fun u hu ↦ ?_) hUInf
  rw [Matrix.toLin'_apply, ← dworkMatInfty_mul_dworkMatOne, ← mulVec_mulVec]
  exact hUInf _ (hU1 u hu)

/-- **Schur Endomorphism Rigidity**: over any field $K$ with $(N : K) \ne 0$ and $N \ge 2$, every
matrix commuting with both $A_0$ and $A_\infty$ is a $K$-scalar multiple of $1$. -/
theorem eq_smul_one_of_commute_dwork {N : ℕ} (hN : 2 ≤ N) (hN0 : (N : K) ≠ 0) (T : Matrix (Fin (N -
    1)) (Fin (N - 1)) K) (hT0 : T * dworkMatZero N K = dworkMatZero N K * T) (hTInf : T *
    dworkMatInfty N K = dworkMatInfty N K * T) : ∃ c : K, T = c • 1 := by
  let last : Fin (N - 1) := ⟨N - 2, by omega⟩
  let col := (dworkMatZero N K - dworkMatInfty N K) *ᵥ Pi.single last 1
  have hTdiff : T * (dworkMatZero N K - dworkMatInfty N K) = (dworkMatZero N K - dworkMatInfty N K)
    * T := by rw [mul_sub, sub_mul, hT0, hTInf]
  let c : K := (T *ᵥ Pi.single last 1) last
  have hTeig : T *ᵥ col = c • col := by
    change T *ᵥ ((dworkMatZero N K - dworkMatInfty N K) *ᵥ Pi.single last 1) = c • col
    rw [mulVec_mulVec, hTdiff, ← mulVec_mulVec, mulVec_eq_last_smul hN
      dworkMatZero_sub_infty_single_lt]
  let U := LinearMap.ker (Matrix.toLin' (T - c • 1))
  have hcolU : col ∈ U := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, sub_mulVec, smul_mulVec, one_mulVec, hTeig,
      sub_self]
  have hUne : U ≠ ⊥ := fun hbot ↦ diff_last_ne_zero hN hN0 <| by
    rwa [hbot, Submodule.mem_bot] at hcolU
  have hU_inv : ∀ A : Matrix (Fin (N - 1)) (Fin (N - 1)) K, T * A = A * T → ∀ u ∈ U, Matrix.toLin' A
      u ∈ U := fun A hTA u hu ↦ by
    change (T - c • 1) *ᵥ u = 0 at hu
    change (T - c • 1) *ᵥ (A *ᵥ u) = 0
    have hcomm : (T - c • 1) * A = A * (T - c • 1) := by
      rw [sub_mul, mul_sub, hTA, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hu, mulVec_zero]
  have hUtop : U = ⊤ := (dwork_irreducible_subspace hN hN0 U (hU_inv _ hT0) (hU_inv _
    hTInf)).resolve_left hUne
  exact ⟨c, sub_eq_zero.mp ((Matrix.toLin'.map_eq_zero_iff).mp (LinearMap.ker_eq_top.mp hUtop))⟩

/-- **Nondegeneracy of Invariant Bilinear Forms**: over a field $K$ with $(N : K) \ne 0$ and
$N \ge 2$, every nonzero $(A_0, A_\infty)$-invariant matrix $B$ has unit determinant. -/
theorem IsDworkInvariantForm.isUnit_det {N : ℕ} (hN : 2 ≤ N) (hN0 : (N : K) ≠ 0) {B : Matrix (Fin (N
    - 1)) (Fin (N - 1)) K} (hB : IsDworkInvariantForm N B) (hBne : B ≠ 0) : IsUnit B.det := by
  let U := LinearMap.ker (Matrix.toLin' B)
  have hU_inv : ∀ A : Matrix (Fin (N - 1)) (Fin (N - 1)) K, IsUnit A.det → Aᵀ * B * A = B → ∀ u ∈ U,
      Matrix.toLin' A u ∈ U := fun A hAdet hAB u hu ↦ by
    change B *ᵥ u = 0 at hu
    change B *ᵥ (A *ᵥ u) = 0
    have hcancel := congrArg (Aᵀ⁻¹ *ᵥ ·) (show Aᵀ *ᵥ (B *ᵥ (A *ᵥ u)) = 0 by rw [mulVec_mulVec,
      mulVec_mulVec, hAB, hu])
    rwa [mulVec_zero, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_transpose A hAdet), one_mulVec]
      at hcancel
  have hUtop : U ≠ ⊤ := fun htop ↦ hBne ((Matrix.toLin'.map_eq_zero_iff).mp (LinearMap.ker_eq_top.mp
    htop))
  have hUbot : U = ⊥ := (dwork_irreducible_subspace hN hN0 U (hU_inv _ (isUnit_det_dworkMatZero N K)
    hB.1) (hU_inv _ (isUnit_det_dworkMatInfty N K) hB.2)).resolve_right hUtop
  exact B.isUnit_iff_isUnit_det.mp (mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hUbot))

/-- **Uniqueness up to $K^\times$ Scalar**: any two nonzero $(A_0, A_\infty)$-invariant bilinear
forms differ by a unit scalar in $K^\times$. -/
theorem IsDworkInvariantForm.exists_units_smul_eq {N : ℕ} (hN : 2 ≤ N) (hN0 : (N : K) ≠ 0) {B₁ B₂ :
    Matrix (Fin (N - 1)) (Fin (N - 1)) K} (hB₁ : IsDworkInvariantForm N B₁) (hB₁ne : B₁ ≠ 0) (hB₂ :
    IsDworkInvariantForm N B₂) (hB₂ne : B₂ ≠ 0) : ∃ u : Kˣ, B₂ = (u : K) • B₁ := by
  have hdet₁ : IsUnit B₁.det := hB₁.isUnit_det hN hN0 hB₁ne
  let T : Matrix (Fin (N - 1)) (Fin (N - 1)) K := B₁⁻¹ * B₂
  have hcomm_of : ∀ A : Matrix (Fin (N - 1)) (Fin (N - 1)) K, IsUnit A.det → Aᵀ * B₁ * A = B₁ → Aᵀ *
      B₂ * A = B₂ → T * A = A * T := fun A hAdet h1 h2 ↦ by
    have hlhs : Aᵀ * B₁ * (T * A) = B₂ := by
      calc
        Aᵀ * B₁ * (B₁⁻¹ * B₂ * A) = Aᵀ * (B₁ * B₁⁻¹ * B₂) * A := by simp [Matrix.mul_assoc]
        _ = B₂ := by rw [mul_nonsing_inv _ hdet₁, one_mul, h2]
    have hrhs : Aᵀ * B₁ * (A * T) = B₂ := by
      calc
        Aᵀ * B₁ * (A * (B₁⁻¹ * B₂)) = (Aᵀ * B₁ * A) * B₁⁻¹ * B₂ := by simp [Matrix.mul_assoc]
        _ = B₂ := by rw [h1, mul_nonsing_inv _ hdet₁, one_mul]
    have hATdet : IsUnit (Aᵀ * B₁).det := det_mul Aᵀ B₁ ▸ (isUnit_det_transpose A hAdet).mul hdet₁
    simpa [← Matrix.mul_assoc, nonsing_inv_mul _ hATdet] using congrArg ((Aᵀ * B₁)⁻¹ * ·)
      (hlhs.trans hrhs.symm)
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute_dwork hN hN0 T (hcomm_of _ (isUnit_det_dworkMatZero N K)
    hB₁.1 hB₂.1) (hcomm_of _ (isUnit_det_dworkMatInfty N K) hB₁.2 hB₂.2)
  have hB₂eq : B₂ = c • B₁ := by
    rw [← mul_nonsing_inv_cancel_left B₁ B₂ hdet₁, show B₁ * (B₁⁻¹ * B₂) = B₁ * T from rfl, hc,
      mul_smul_comm, mul_one]
  exact ⟨Units.mk0 c (fun hc0 ↦ hB₂ne (by simpa [hc0] using hB₂eq)), hB₂eq⟩

/-- **Exact Parity $(-1)^N$ of the Invariant Bilinear Form**: over any field $K$ with
$(N : K) \ne 0$ and $N \ge 2$, every invariant form satisfies $B^{\mathsf{T}} = (-1)^N B$. -/
theorem IsDworkInvariantForm.transpose_eq_neg_one_pow_smul {N : ℕ} (hN : 2 ≤ N) (hN0 : (N : K) ≠ 0)
    {B : Matrix (Fin (N - 1)) (Fin (N - 1)) K} (hB : IsDworkInvariantForm N B) : Bᵀ = (-1 : K) ^ N •
    B := by
  by_cases hBne : B = 0
  · simp [hBne]
  have hBdet : IsUnit B.det := hB.isUnit_det hN hN0 hBne
  obtain ⟨εu, hBT⟩ := hB.exists_units_smul_eq hN hN0 hBne hB.transpose
    (fun h ↦ hBne (by simpa using congrArg Matrix.transpose h))
  let last : Fin (N - 1) := ⟨N - 2, by omega⟩
  let R₁ : Matrix (Fin (N - 1)) (Fin (N - 1)) K := dworkMatOne N K - 1
  let u : Fin (N - 1) → K := R₁ *ᵥ Pi.single last 1
  have hulast : u last = (-1 : K) ^ (N - 1) - 1 := by
    change (R₁ *ᵥ Pi.single last 1) last = (-1 : K) ^ (N - 1) - 1
    rw [mulVec_single_one, col_apply]
    exact matOne_sub_last_last hN
  have hpert : ∀ x y : Fin (N - 1) → K, dotProduct x (B *ᵥ (R₁ *ᵥ y)) + dotProduct (R₁ *ᵥ x) (B *ᵥ
      y) + dotProduct (R₁ *ᵥ x) (B *ᵥ (R₁ *ᵥ y)) = 0 := fun x y ↦ by
    have hM : dworkMatOne N K = 1 + R₁ := (add_sub_cancel 1 (dworkMatOne N K)).symm
    have hinv : dotProduct (dworkMatOne N K *ᵥ x) (B *ᵥ (dworkMatOne N K *ᵥ y)) = dotProduct x (B *ᵥ
        y) := by
      rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        (isDworkInvariantForm_iff_one_infty.mp hB).1]
    rw [hM, add_mulVec, one_mulVec, add_mulVec, one_mulVec, mulVec_add, add_dotProduct,
      dotProduct_add, dotProduct_add] at hinv
    linear_combination hinv
  let α : K := (B *ᵥ u) last
  have hBu : B *ᵥ u = α • Pi.single last 1 := by
    ext j
    by_cases hj : j = last
    · simp [hj, α]
    · have hp := hpert (Pi.single j 1) (Pi.single last 1)
      rw [matOne_sub_single_lt (val_add_one_lt_of_ne hN hj), zero_dotProduct, zero_dotProduct,
        add_zero, add_zero, single_dotProduct, one_mul] at hp
      change (B *ᵥ u) j = (α • Pi.single last 1) j
      rw [hp, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
  have hα_ne : α ≠ 0 := fun hα0 ↦ matOne_sub_last_ne_zero hN hN0 <| (mulVec_injective_iff_isUnit.mpr
      (B.isUnit_iff_isUnit_det.mpr hBdet)) <| by
      rw [hBu, hα0, zero_smul, mulVec_zero]
  have hp_last := hpert (Pi.single last 1) (Pi.single last 1)
  change dotProduct (Pi.single last 1) (B *ᵥ u) + dotProduct u (B *ᵥ Pi.single last 1) + dotProduct
    u (B *ᵥ u) = 0 at hp_last
  have ht2 : dotProduct u (B *ᵥ Pi.single last 1) = (εu : K) * α := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hBT, smul_mulVec, dotProduct_single_one,
      Pi.smul_apply, smul_eq_mul]
  rw [single_dotProduct, one_mul, ht2,
    show dotProduct u (B *ᵥ u) = α * ((-1 : K) ^ (N - 1) - 1) by
      rw [hBu, dotProduct_smul, dotProduct_single_one, smul_eq_mul, hulast]] at hp_last
  have hsum0 : (εu : K) + (-1 : K) ^ (N - 1) = 0 := (mul_eq_zero.mp (show α * ((εu : K) + (-1 : K) ^
      (N - 1)) = 0 by
      linear_combination hp_last)).resolve_left hα_ne
  have hNpow : (-1 : K) ^ N = -((-1 : K) ^ (N - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N), pow_succ, mul_neg_one]
  have hε : (εu : K) = (-1 : K) ^ N := by
    rw [hNpow]
    linear_combination hsum0
  rw [hBT, hε]

/-- Skew-symmetry (symplectic parity) of Dwork invariant forms for odd $N$. -/
theorem IsDworkInvariantForm.transpose_eq_neg_of_odd {N : ℕ} (hN : 2 ≤ N) (hodd : Odd N) (hN0 : (N :
    K) ≠ 0) {B : Matrix (Fin (N - 1)) (Fin (N - 1)) K} (hB : IsDworkInvariantForm N B) : Bᵀ = -B :=
    by
  rw [hB.transpose_eq_neg_one_pow_smul hN hN0, hodd.neg_one_pow, neg_one_smul]

/-- Symmetry (orthogonal parity) of Dwork invariant forms for even $N$. -/
theorem IsDworkInvariantForm.transpose_eq_self_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N) (hN0 :
    (N : K) ≠ 0) {B : Matrix (Fin (N - 1)) (Fin (N - 1)) K} (hB : IsDworkInvariantForm N B) : Bᵀ = B
    := by rw [hB.transpose_eq_neg_one_pow_smul hN hN0, heven.neg_one_pow, one_smul]

private noncomputable def cycGram (N : ℕ) (hN : 2 ≤ N) : Matrix (Fin (N - 1)) (Fin (N - 1)) K :=
    Matrix.of fun i j ↦ (((dworkMatInfty N K ^ (N - (i : ℕ) + (j : ℕ))) *ᵥ ((dworkMatOne N K - 1) *ᵥ
    Pi.single ⟨N - 2, by omega⟩ 1)) ⟨N - 2, by omega⟩)

private noncomputable def cycPert (N : ℕ) (hN : 2 ≤ N) : Matrix (Fin (N - 1)) (Fin (N - 1)) K := 1 +
    Matrix.of fun (i j : Fin (N - 1)) ↦ if (i : ℕ) = 0 then cycGram N hN ⟨0, by omega⟩ j else 0

private lemma cycGram_row_zero {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) : cycGram (K := K) N hN ⟨0, by
    omega⟩ j =
      (((dworkMatInfty N K ^ (j : ℕ)) *ᵥ
        ((dworkMatOne N K - 1) *ᵥ Pi.single ⟨N - 2, by omega⟩ 1)) ⟨N - 2, by omega⟩) := by
  change (((dworkMatInfty N K ^ (N - 0 + (j : ℕ))) *ᵥ _) _) = _
  rw [Nat.sub_zero, pow_add, dworkMatInfty_pow_self N K, one_mul]

private lemma cycPert_single {N : ℕ} (hN : 2 ≤ N) (s : Fin (N - 1)) : cycPert (K := K) N hN *ᵥ
    Pi.single s 1 =
      Pi.single s 1 +
        cycGram (K := K) N hN ⟨0, by omega⟩ s • Pi.single ⟨0, by omega⟩ 1 := by
  ext r
  change ((1 + Matrix.of fun (i j : Fin (N - 1)) ↦ if (i : ℕ) = 0 then cycGram (K := K) N hN ⟨0, by
    omega⟩ j else 0) *ᵥ Pi.single s 1) r = _
  rw [add_mulVec, one_mulVec, mulVec_single_one]
  change (Pi.single s (1 : K) : Fin (N - 1) → K) r + (if (r : ℕ) = 0 then cycGram (K := K) N hN ⟨0,
    by omega⟩ s else 0) = (Pi.single s (1 : K) : Fin (N - 1) → K) r + cycGram (K := K) N hN ⟨0, by
    omega⟩ s * (Pi.single ⟨0, by omega⟩ (1 : K) : Fin (N - 1) → K) r
  by_cases hr0 : (r : ℕ) = 0
  · simp [show r = ⟨0, by omega⟩ from Fin.ext hr0]
  · simp [hr0, Pi.single_eq_of_ne (fun h : r = ⟨0, by omega⟩ ↦ hr0 (congrArg Fin.val h))]

private lemma cycGram_conj_infty {N : ℕ} (hN : 2 ≤ N) : (dworkMatInfty N K)ᵀ * cycGram (K := K) N hN
    * dworkMatInfty N K =
      cycGram (K := K) N hN := by
  let last : Fin (N - 1) := ⟨N - 2, by omega⟩
  let u : Fin (N - 1) → K := (dworkMatOne N K - 1) *ᵥ Pi.single last 1
  have hsum_rev : ∑ i : Fin (N - 1), dworkMatInfty N K ^ (N - (i : ℕ)) = -dworkMatInfty N K := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ dworkMatInfty N K ^ (N - i)) (N - 1), congrArg
      Finset.range (show N - 1 = (N - 2) + 1 by omega), Finset.sum_range_succ', Nat.sub_zero,
      dworkMatInfty_pow_self N K]
    have href : ∑ k ∈ Finset.range (N - 2), dworkMatInfty N K ^ (N - (k + 1)) = ∑ m ∈ Finset.range
        (N - 2), dworkMatInfty N K ^ (m + 2) := (Finset.sum_congr rfl fun k hk ↦ congrArg
        (dworkMatInfty N K ^ ·) <| by
        have := Finset.mem_range.mp hk
        omega).trans (Finset.sum_range_reflect (fun m ↦ dworkMatInfty N K ^ (m + 2)) (N - 2))
    have hsplit0 : ∑ m ∈ Finset.range N, dworkMatInfty N K ^ m = 0 := by
      have h1 := infty_sum_pow (R := K) (by omega : 1 ≤ N)
      rwa [Fin.sum_univ_eq_sum_range, add_comm, ← Finset.sum_range_succ, ← congrArg Finset.range
        (show N = (N - 1) + 1 by omega)] at h1
    rw [congrArg Finset.range (show N = (N - 2) + 1 + 1 by omega), Finset.sum_range_succ',
      Finset.sum_range_succ', pow_zero, zero_add, pow_one] at hsplit0
    rw [href]
    exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc, add_comm, add_left_comm] using hsplit0)
  have hGA_right : ∀ i s : Fin (N - 1), (cycGram (K := K) N hN * dworkMatInfty N K) i s =
      (((dworkMatInfty N K ^ (N - (i : ℕ) + ((s : ℕ) + 1))) *ᵥ u) last) := fun i s ↦ by
    rw [show (cycGram (K := K) N hN * dworkMatInfty N K) i s =
      (cycGram (K := K) N hN *ᵥ (dworkMatInfty N K *ᵥ Pi.single s 1)) i by
      rw [mulVec_mulVec, mulVec_single_one, col_apply]]
    by_cases hs : (s : ℕ) + 1 < N - 1
    · rw [infty_single_lt hs, mulVec_single_one, col_apply]
      rfl
    · have hseq : (s : ℕ) + 1 = N - 1 := Nat.le_antisymm s.isLt (le_of_not_gt hs)
      rw [infty_single_last hseq, mulVec_neg, Pi.neg_apply, mulVec, dotProduct]
      simp only [mul_one]
      have hsumG : (∑ j : Fin (N - 1), cycGram (K := K) N hN i j) =
          ((((dworkMatInfty N K ^ (N - (i : ℕ))) *
            ∑ j : Fin (N - 1), dworkMatInfty N K ^ (j : ℕ)) *ᵥ u) last) := by
        rw [Finset.mul_sum, sum_mulVec, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          change (((dworkMatInfty N K ^ (N - (i : ℕ) + (j : ℕ))) *ᵥ u) last) = _
          rw [pow_add]
      rw [hsumG, eq_neg_of_add_eq_zero_right (infty_sum_pow (R := K) (by omega)), mul_neg,
        neg_mulVec, Pi.neg_apply, neg_neg, ← pow_add, hseq]
  ext r s
  rw [conj_apply_dotProduct, mulVec_mulVec, mulVec_single_one (cycGram (K := K) N hN * dworkMatInfty
    N K) s]
  change dotProduct (dworkMatInfty N K *ᵥ Pi.single r 1) (fun i ↦ (cycGram (K := K) N hN *
    dworkMatInfty N K) i s) = (((dworkMatInfty N K ^ (N - (r : ℕ) + (s : ℕ))) *ᵥ u) last)
  simp only [hGA_right]
  by_cases hr : (r : ℕ) + 1 < N - 1
  · rw [infty_single_lt hr, single_dotProduct, one_mul]
    exact congrArg (fun m ↦ ((dworkMatInfty N K ^ m *ᵥ u) last)) (show N - ((r : ℕ) + 1) + ((s : ℕ)
      + 1) = N - (r : ℕ) + (s : ℕ) by omega)
  · have hreq : (r : ℕ) + 1 = N - 1 := Nat.le_antisymm r.isLt (le_of_not_gt hr)
    rw [infty_single_last hreq, neg_dotProduct, dotProduct]
    simp only [one_mul]
    have hsumL : (∑ i : Fin (N - 1), (((dworkMatInfty N K ^ (N - (i : ℕ) + ((s : ℕ) + 1))) *ᵥ u)
        last)) = ((((∑ i : Fin (N - 1), dworkMatInfty N K ^ (N - (i : ℕ))) * dworkMatInfty N K ^ ((s
        : ℕ) + 1)) *ᵥ u) last) := by
      rw [Finset.sum_mul, sum_mulVec, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]
    rw [hsumL, hsum_rev, neg_mul, neg_mulVec, Pi.neg_apply, neg_neg, ← pow_succ']
    exact congrArg (fun m ↦ ((dworkMatInfty N K ^ m *ᵥ u) last)) (by omega)

private lemma cycGram_conj_pert {N : ℕ} (hN : 2 ≤ N) : (cycPert (K := K) N hN)ᵀ * cycGram (K := K) N
    hN *
        cycPert (K := K) N hN =
      cycGram (K := K) N hN := by
  have hd : 0 < N - 1 := by omega
  let last : Fin (N - 1) := ⟨N - 2, by omega⟩
  let u : Fin (N - 1) → K := (dworkMatOne N K - 1) *ᵥ Pi.single last 1
  have hul : u last = (-1 : K) ^ (N - 1) - 1 := by
    change ((dworkMatOne N K - 1) *ᵥ Pi.single last 1) last = _
    rw [mulVec_single_one, col_apply, matOne_sub_last_last hN]
  have hNpow : (-1 : K) ^ N = -((-1 : K) ^ (N - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N), pow_succ, mul_neg_one]
  have hsq1 : ((-1 : K) ^ (N - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, even_two_mul (N - 1) |>.neg_one_pow]
  have hGi0 : ∀ i : Fin (N - 1), cycGram (K := K) N hN i ⟨0, hd⟩ = (-1 : K) ^ N * cycGram (K := K) N
      hN ⟨0, hd⟩ i := fun i ↦ by
    rw [cycGram_row_zero hN i]
    change (((dworkMatInfty N K ^ (N - (i : ℕ) + 0)) *ᵥ u) last) = (-1 : K) ^ N * (((dworkMatInfty N
      K ^ (i : ℕ)) *ᵥ u) last)
    rw [Nat.add_zero]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · rw [hi0, Nat.sub_zero, dworkMatInfty_pow_self N K, pow_zero, one_mulVec, hul, hNpow]
      linear_combination hsq1
    · have hle := i.isLt
      rw [infty_pow_u_last hN (by omega) (by omega), infty_pow_u_last hN hipos (by omega),
        Nat.choose_symm (by omega)]
      have hpow : (-1 : K) ^ (N - (i : ℕ) - 1) = (-1 : K) ^ N * (-1 : K) ^ ((i : ℕ) - 1) := by
        calc
          (-1 : K) ^ (N - (i : ℕ) - 1) =
              (-1 : K) ^ (N - (i : ℕ) - 1) * (-1 : K) ^ (2 * (i : ℕ)) := by
            rw [even_two_mul (i : ℕ) |>.neg_one_pow, mul_one]
          _ = (-1 : K) ^ (N + ((i : ℕ) - 1)) := by
            rw [← pow_add]
            exact congrArg ((-1 : K) ^ ·) (by omega)
          _ = (-1 : K) ^ N * (-1 : K) ^ ((i : ℕ) - 1) := pow_add _ _ _
      rw [hpow, mul_assoc]
  ext i j
  rw [conj_apply_dotProduct, cycPert_single hN i, cycPert_single hN j, mulVec_add, mulVec_smul,
    add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [single_dotProduct, one_mul, mulVec_single_one, col_apply, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  have hG00 : cycGram (K := K) N hN ⟨0, hd⟩ ⟨0, hd⟩ = (-1 : K) ^ (N - 1) - 1 := by
    rw [cycGram_row_zero hN ⟨0, hd⟩, pow_zero, one_mulVec]
    exact hul
  rw [hGi0 i, hG00, hNpow]
  ring

/-- **Universal Existence of the Dwork Invariant Bilinear Pairing**: over every field $K$ with
$(N : K) \ne 0$ and $N \ge 2$, there exists a nondegenerate $(A_0, A_\infty)$-invariant bilinear
form $B \in M_{N-1}(K)$ satisfying $\det B \in K^\times$ and $B^{\mathsf{T}} = (-1)^N B$. -/
theorem exists_dworkInvariantForm {N : ℕ} (hN : 2 ≤ N) (hN0 : (N : K) ≠ 0) : ∃ B : Matrix (Fin (N -
    1)) (Fin (N - 1)) K, IsDworkInvariantForm N B ∧ IsUnit B.det ∧ Bᵀ = (-1 : K) ^ N • B := by
  have hd : 0 < N - 1 := by omega
  let last : Fin (N - 1) := ⟨N - 2, by omega⟩
  let A := dworkMatInfty N K
  let u : Fin (N - 1) → K := (dworkMatOne N K - 1) *ᵥ Pi.single last 1
  let P : Matrix (Fin (N - 1)) (Fin (N - 1)) K := Matrix.of fun i j ↦ ((A ^ (j : ℕ)) *ᵥ u) i
  have hPcol : ∀ j : Fin (N - 1), P *ᵥ Pi.single j 1 = (A ^ (j : ℕ)) *ᵥ u := fun j ↦ by
    ext i
    rw [mulVec_single_one, col_apply]
    rfl
  have hcol : ∀ M : Matrix (Fin (N - 1)) (Fin (N - 1)) K, ∀ i j, M i j = (M *ᵥ Pi.single j 1) i :=
    fun M i j ↦ by rw [mulVec_single_one, col_apply]
  have hPAInf : A * P = P * A := by
    ext i j
    rw [hcol (A * P), hcol (P * A), ← mulVec_mulVec, ← mulVec_mulVec, hPcol j]
    by_cases hj : (j : ℕ) + 1 < N - 1
    · rw [infty_single_lt hj, hPcol ⟨(j : ℕ) + 1, hj⟩, pow_succ', ← mulVec_mulVec]
    · have hjeq : (j : ℕ) + 1 = N - 1 := Nat.le_antisymm j.isLt (le_of_not_gt hj)
      rw [infty_single_last hjeq]
      have hneg : P *ᵥ (-(fun _ : Fin (N - 1) ↦ (1 : K))) = -∑ k : Fin (N - 1), (A ^ (k : ℕ)) *ᵥ u
          := by
        rw [show (-(fun _ : Fin (N - 1) ↦ (1 : K))) = -∑ k : Fin (N - 1), Pi.single k (1 : K) by
          ext r
          simp [Finset.sum_apply, Pi.single_apply], mulVec_neg, mulVec_sum]
        simp [hPcol]
      have hch_u := congrArg (· *ᵥ u) (infty_sum_pow (R := K) (by omega))
      rw [add_mulVec, sum_mulVec, zero_mulVec] at hch_u
      rw [hneg, mulVec_mulVec, ← pow_succ', hjeq, eq_neg_of_add_eq_zero_left hch_u]
  have hPdet : IsUnit P.det := by
    let U := LinearMap.range (Matrix.toLin' P)
    have huU : u ∈ U := ⟨Pi.single ⟨0, hd⟩ 1, by simpa using hPcol ⟨0, hd⟩⟩
    have hUne : U ≠ ⊥ := fun hbot ↦ matOne_sub_last_ne_zero hN hN0 <| by
      rwa [hbot, Submodule.mem_bot] at huU
    have hUInf : ∀ x ∈ U, Matrix.toLin' A x ∈ U := by
      rintro _ ⟨v, rfl⟩
      exact ⟨A *ᵥ v, by simp [Matrix.toLin'_apply, mulVec_mulVec, hPAInf]⟩
    have hU1 : ∀ x ∈ U, Matrix.toLin' (dworkMatOne N K) x ∈ U := fun x hx ↦ by
      rw [Matrix.toLin'_apply, show dworkMatOne N K *ᵥ x = x + (dworkMatOne N K - 1) *ᵥ x by
        rw [sub_mulVec, one_mulVec, add_sub_cancel], mulVec_eq_last_smul hN matOne_sub_single_lt x]
      exact U.add_mem hx (U.smul_mem (x last) huU)
    have hUtop : U = ⊤ := (dwork_irreducible_one_infty hN hN0 U hU1 hUInf).resolve_left hUne
    exact P.isUnit_iff_isUnit_det.mp (mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp
      hUtop))
  let G := cycGram (K := K) N hN
  have hGne : G ≠ 0 := fun hG0 ↦ by
    rcases eq_or_lt_of_le hN with rfl | hN3
    · have h00 := (cycGram_row_zero (K := K) hN ⟨0, hd⟩).symm.trans
        (congrFun (congrFun hG0 ⟨0, hd⟩) ⟨0, hd⟩)
      rw [pow_zero, one_mulVec, mulVec_single_one, col_apply, matOne_sub_last_last (by decide),
        Matrix.zero_apply] at h00
      exact (by simpa using hN0 : (2 : K) ≠ 0) (by linear_combination -h00)
    · have h01 := (cycGram_row_zero (K := K) hN ⟨1, by omega⟩).symm.trans
        (congrFun (congrFun hG0 ⟨0, hd⟩) ⟨1, by omega⟩)
      rw [infty_pow_u_last hN le_rfl (by omega), Matrix.zero_apply] at h01
      exact hN0 (by simpa using h01)
  have hPM₁ : dworkMatOne N K * P = P * cycPert (K := K) N hN := by
    ext i j
    rw [hcol (dworkMatOne N K * P), hcol (P * _), ← mulVec_mulVec, ← mulVec_mulVec, hPcol j,
      cycPert_single hN j, mulVec_add, mulVec_smul, hPcol j, hPcol ⟨0, hd⟩,
      pow_zero, one_mulVec, show dworkMatOne N K *ᵥ ((A ^ (j : ℕ)) *ᵥ u) =
        (A ^ (j : ℕ)) *ᵥ u + (dworkMatOne N K - 1) *ᵥ ((A ^ (j : ℕ)) *ᵥ u) by
        rw [sub_mulVec, one_mulVec, add_sub_cancel], mulVec_eq_last_smul hN matOne_sub_single_lt,
      cycGram_row_zero hN j]
  let B : Matrix (Fin (N - 1)) (Fin (N - 1)) K := (P⁻¹)ᵀ * G * P⁻¹
  have hBne : B ≠ 0 := fun hB0 ↦ hGne <| by
    calc
      G = (P⁻¹ * P)ᵀ * G * (P⁻¹ * P) := by
        rw [nonsing_inv_mul _ hPdet, transpose_one, one_mul, mul_one]
      _ = Pᵀ * B * P := by simp [B, transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hB0, mul_zero, zero_mul]
  have hBinv : IsDworkInvariantForm N B := by
    rw [isDworkInvariantForm_iff_one_infty]
    have hconj : ∀ M C : Matrix (Fin (N - 1)) (Fin (N - 1)) K, M * P = P * C → Cᵀ * G * C = G → Mᵀ *
        B * M = B := fun M C hMP hCG ↦ by
      have hPMinv : P⁻¹ * M = C * P⁻¹ := by
        calc
          P⁻¹ * M = P⁻¹ * (M * P) * P⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hPdet, mul_one]
          _ = C * P⁻¹ := by rw [hMP, ← Matrix.mul_assoc P⁻¹ P C, nonsing_inv_mul _ hPdet, one_mul]
      calc
        Mᵀ * ((P⁻¹)ᵀ * G * P⁻¹) * M = (P⁻¹ * M)ᵀ * G * (P⁻¹ * M) := by
          simp [transpose_mul, Matrix.mul_assoc]
        _ = (P⁻¹)ᵀ * (Cᵀ * G * C) * P⁻¹ := by
          rw [hPMinv]
          simp [transpose_mul, Matrix.mul_assoc]
        _ = (P⁻¹)ᵀ * G * P⁻¹ := by rw [hCG]
    exact ⟨hconj _ _ hPM₁ (cycGram_conj_pert hN), hconj _ _ hPAInf (cycGram_conj_infty hN)⟩
  exact ⟨B, hBinv, hBinv.isUnit_det hN hN0 hBne, hBinv.transpose_eq_neg_one_pow_smul hN hN0⟩
end FieldRigidity

/-! ### 4. Concrete $N = 3, 4, 5$ witnesses and characteristic-$p \mid N$ sharpness -/
private lemma dworkMatOne_eq_of_mul {R : Type*} [CommRing R] {N : ℕ} {M : Matrix (Fin (N - 1)) (Fin
    (N - 1)) R} (hmul : dworkMatInfty N R * M = dworkMatZero N R) : dworkMatOne N R = M := by
  rw [dworkMatOne_eq_inv_mul, ← hmul, nonsing_inv_mul_cancel_left _ _ (isUnit_det_dworkMatInfty N
    R)]

private lemma invForm_pair {R : Type*} [CommRing R] (d : ℕ) {A₀ Aᵢ B : Matrix (Fin d) (Fin d) R} (h
    : (∀ i j : Fin d, (A₀ᵀ * B * A₀) i j = B i j) ∧ ∀ i j : Fin d, (Aᵢᵀ * B * Aᵢ) i j = B i j) : A₀ᵀ
    * B * A₀ = B ∧ Aᵢᵀ * B * Aᵢ = B := ⟨Matrix.ext h.1, Matrix.ext h.2⟩

/-- Explicit $2 \times 2$ matrix of `dworkMatInfty 3 R`. -/
theorem dworkMatInfty_three (R : Type*) [CommRing R] : dworkMatInfty 3 R = Matrix.of ![![0, -1],
    ![1, -1]] := by simp [funext_iff, Fin.forall_fin_succ, dworkMatInfty, companionMat]

/-- Explicit $2 \times 2$ matrix of `dworkMatZero 3 R`. -/
theorem dworkMatZero_three (R : Type*) [CommRing R] : dworkMatZero 3 R = Matrix.of ![![0, -1], ![1,
    2]] := by norm_num [funext_iff, Fin.forall_fin_succ, dworkMatZero, companionMat]

/-- Explicit $2 \times 2$ unipotent transvection matrix of `dworkMatOne 3 R`. -/
theorem dworkMatOne_three (R : Type*) [CommRing R] : dworkMatOne 3 R = Matrix.of ![![1, 3], ![0, 1]]
    := by
  refine dworkMatOne_eq_of_mul ?_
  norm_num [← Matrix.ext_iff, Fin.forall_fin_succ, dworkMatInfty_three, dworkMatZero_three,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- Canonical $2 \times 2$ symplectic Gram matrix for the $N = 3$ Dwork monodromy triple. -/
def dworkGramThree (R : Type*) [CommRing R] : Matrix (Fin (3 - 1)) (Fin (3 - 1)) R := Matrix.of
    ![![0, 1], ![-1, 0]]

/-- `dworkGramThree R` is invariant under both `dworkMatZero 3 R` and `dworkMatInfty 3 R`. -/
theorem isDworkInvariantForm_dworkGramThree (R : Type*) [CommRing R] : IsDworkInvariantForm 3
    (dworkGramThree R) := by
  rw [isDworkInvariantForm_iff, dworkMatZero_three, dworkMatInfty_three, dworkGramThree]
  exact invForm_pair 2 (by norm_num [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_two])

/-- Explicit $3 \times 3$ matrix of `dworkMatInfty 4 R`. -/
theorem dworkMatInfty_four (R : Type*) [CommRing R] : dworkMatInfty 4 R = Matrix.of ![![0, 0, -1],
    ![1, 0, -1], ![0, 1, -1]] := by
  simp [funext_iff, Fin.forall_fin_succ, dworkMatInfty, companionMat]

/-- Explicit $3 \times 3$ matrix of `dworkMatZero 4 R`. -/
theorem dworkMatZero_four (R : Type*) [CommRing R] : dworkMatZero 4 R = Matrix.of ![![0, 0, 1], ![1,
    0, -3], ![0, 1, 3]] := by
  norm_num [funext_iff, Fin.forall_fin_succ, dworkMatZero, companionMat]

/-- Explicit $3 \times 3$ involution reflection matrix of `dworkMatOne 4 R`. -/
theorem dworkMatOne_four (R : Type*) [CommRing R] : dworkMatOne 4 R = Matrix.of ![![1, 0, -4], ![0,
    1, 2], ![0, 0, -1]] := by
  refine dworkMatOne_eq_of_mul ?_
  norm_num [← Matrix.ext_iff, Fin.forall_fin_succ, dworkMatInfty_four, dworkMatZero_four,
    Matrix.mul_apply, Fin.sum_univ_three]

/-- Symmetric integral Gram matrix for the $N = 4$ Dwork monodromy triple. -/
def dworkGramFour (R : Type*) [CommRing R] : Matrix (Fin (4 - 1)) (Fin (4 - 1)) R := Matrix.of
    ![![3, 1, -5], ![1, 3, 1], ![-5, 1, 3]]

/-- `dworkGramFour R` is invariant under both `dworkMatZero 4 R` and `dworkMatInfty 4 R`. -/
theorem isDworkInvariantForm_dworkGramFour (R : Type*) [CommRing R] : IsDworkInvariantForm 4
    (dworkGramFour R) := by
  rw [isDworkInvariantForm_iff, dworkMatZero_four, dworkMatInfty_four, dworkGramFour]
  exact invForm_pair 3 (by norm_num [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three])

/-- Explicit $4 \times 4$ matrix of `dworkMatInfty 5 R`. -/
theorem dworkMatInfty_five (R : Type*) [CommRing R] : dworkMatInfty 5 R = Matrix.of ![![0, 0, 0,
    -1], ![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1]] := by
  simp [funext_iff, Fin.forall_fin_succ, dworkMatInfty, companionMat]

/-- Explicit $4 \times 4$ matrix of `dworkMatZero 5 R`. -/
theorem dworkMatZero_five (R : Type*) [CommRing R] : dworkMatZero 5 R = Matrix.of ![![0, 0, 0, -1],
    ![1, 0, 0, 4], ![0, 1, 0, -6], ![0, 0, 1, 4]] := by
  norm_num [funext_iff, Fin.forall_fin_succ, dworkMatZero, companionMat, show Nat.choose 4 2 =
    6 by decide]

/-- Explicit $4 \times 4$ conifold symplectic transvection matrix of `dworkMatOne 5 R`. -/
theorem dworkMatOne_five (R : Type*) [CommRing R] : dworkMatOne 5 R = Matrix.of ![![1, 0, 0, 5],
    ![0, 1, 0, -5], ![0, 0, 1, 5], ![0, 0, 0, 1]] := by
  refine dworkMatOne_eq_of_mul ?_
  norm_num [← Matrix.ext_iff, Fin.forall_fin_succ, dworkMatInfty_five, dworkMatZero_five,
    Matrix.mul_apply, Fin.sum_univ_four]

/-- Unimodular $4 \times 4$ symplectic Gram matrix for the $N = 5$ quintic mirror monodromy. -/
def dworkGramFive (R : Type*) [CommRing R] : Matrix (Fin (5 - 1)) (Fin (5 - 1)) R := Matrix.of
    ![![0, 1, 1, -1], ![-1, 0, 1, 1], ![-1, -1, 0, 1], ![1, -1, -1, 0]]

/-- `dworkGramFive R` is invariant under both `dworkMatZero 5 R` and `dworkMatInfty 5 R`. -/
theorem isDworkInvariantForm_dworkGramFive (R : Type*) [CommRing R] : IsDworkInvariantForm 5
    (dworkGramFive R) := by
  rw [isDworkInvariantForm_iff, dworkMatZero_five, dworkMatInfty_five, dworkGramFive]
  exact invForm_pair 4 (by norm_num [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_four])

private lemma ones_vecMul_companionMat {R : Type*} [CommRing R] {d : ℕ} {c : Fin d → R} (hsum : ∑ i
    : Fin d, c i = -1) : (fun _ : Fin d ↦ (1 : R)) ᵥ* companionMat c = fun _ ↦ 1 := by
  ext j
  rw [vecMul, dotProduct]
  simp only [one_mul]
  by_cases hj : (j : ℕ) + 1 < d
  · have hcol := companionMat_single_lt c hj
    rw [Finset.sum_congr rfl fun i _ ↦ by
      simpa [mulVec_single_one, col_apply] using congrFun hcol i, Fintype.sum_pi_single']
  · have hjeq : (j : ℕ) + 1 = d := Nat.le_antisymm j.isLt (le_of_not_gt hj)
    rw [Finset.sum_congr rfl fun i _ ↦ companionMat_apply_last c i hjeq, Finset.sum_neg_distrib,
      hsum, neg_neg]

/-- For $N \ge 2$, $(1, \dots, 1)$ is a left eigenvector of `dworkMatZero N R` of eigenvalue $1$. -/
theorem ones_vecMul_dworkMatZero {R : Type*} [CommRing R] {N : ℕ} (hN : 2 ≤ N) : (fun _ : Fin (N -
    1) ↦ (1 : R)) ᵥ* dworkMatZero N R = fun _ ↦ 1 := ones_vecMul_companionMat (sum_dworkZero_coeffs
    hN)

/-- When $(N : R) = 0$ and $N \ge 2$, $(1, \dots, 1)$ is a left eigenvector of `dworkMatInfty N R`
with eigenvalue $1$. -/
theorem ones_vecMul_dworkMatInfty_of_natCast_eq_zero {R : Type*} [CommRing R] {N : ℕ} (hN : 2 ≤ N)
    (hN0 : (N : R) = 0) : (fun _ : Fin (N - 1) ↦ (1 : R)) ᵥ* dworkMatInfty N R = fun _ ↦ 1 := by
  refine ones_vecMul_companionMat ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by
    omega : 1 ≤ N), Nat.cast_one, hN0, zero_sub]

/-- The augmentation hyperplane $\{u \in R^{N-1} \mid \sum_{i=0}^{N-2} u_i = 0\}$. -/
def dworkAugmentationHyperplane (N : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Fin (N - 1) → R) where
  carrier := {u : Fin (N - 1) → R | ∑ i : Fin (N - 1), u i = 0}
  add_mem' {a b} (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) := by simp [Finset.sum_add_distrib, ha, hb]
  zero_mem' := by simp
  smul_mem' c {u} (hu : ∑ i, u i = 0) := by simp [← Finset.mul_sum, hu]

private lemma mem_augHyperplane_iff {R : Type*} [CommRing R] {N : ℕ} {u : Fin (N - 1) → R} : u ∈
    dworkAugmentationHyperplane N R ↔ ∑ i : Fin (N - 1), u i = 0 := Iff.rfl

/-- **Sharpness Counterexample (`(N : R) = 0` Reducibility)**: over any nontrivial commutative ring
in which $(N : R) = 0$ and for every $N \ge 3$, `dworkAugmentationHyperplane N R` is a proper,
nonzero submodule invariant under both `toLin' (dworkMatZero N R)` and
`toLin' (dworkMatInfty N R)`. -/
theorem dwork_reducible_of_natCast_eq_zero {R : Type*} [CommRing R] [Nontrivial R] {N : ℕ} (hN : 3 ≤
    N) (hN0 : (N : R) = 0) : dworkAugmentationHyperplane N R ≠ ⊥ ∧ dworkAugmentationHyperplane N R ≠
    ⊤ ∧ (∀ u ∈ dworkAugmentationHyperplane N R, Matrix.toLin' (dworkMatZero N R) u ∈
    dworkAugmentationHyperplane N R) ∧ (∀ u ∈ dworkAugmentationHyperplane N R, Matrix.toLin'
    (dworkMatInfty N R) u ∈ dworkAugmentationHyperplane N R) := by
  let i0 : Fin (N - 1) := ⟨0, by omega⟩
  let i1 : Fin (N - 1) := ⟨1, by omega⟩
  have hpres : ∀ M : Matrix (Fin (N - 1)) (Fin (N - 1)) R, ((fun _ : Fin (N - 1) ↦ (1 : R)) ᵥ* M =
      fun _ ↦ 1) → ∀ u ∈ dworkAugmentationHyperplane N R, Matrix.toLin' M u ∈
      dworkAugmentationHyperplane N R := fun M hM u hu ↦ by
    rw [mem_augHyperplane_iff] at hu ⊢
    rw [Matrix.toLin'_apply, show (∑ i : Fin (N - 1), (M *ᵥ u) i) = dotProduct (fun _ : Fin (N - 1)
      ↦ (1 : R)) (M *ᵥ u) by simp [dotProduct], dotProduct_mulVec, hM]
    simpa [dotProduct] using hu
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_, hpres _ (ones_vecMul_dworkMatZero (by omega)), hpres _
    (ones_vecMul_dworkMatInfty_of_natCast_eq_zero (by omega) hN0)⟩
  · let w : Fin (N - 1) → R := Pi.single i0 1 - Pi.single i1 1
    have hw_mem : w ∈ dworkAugmentationHyperplane N R := by
      simp [mem_augHyperplane_iff, w, Finset.sum_sub_distrib]
    rw [hbot, Submodule.mem_bot] at hw_mem
    have hw0 := congrFun hw_mem i0
    simp [w, Pi.single_eq_of_ne (fun h : i0 = i1 ↦ Nat.zero_ne_one (congrArg Fin.val h))] at hw0
  · have he0 : (Pi.single i0 (1 : R) : Fin (N - 1) → R) ∈ dworkAugmentationHyperplane N R :=
      htop.symm ▸ Submodule.mem_top
    rw [mem_augHyperplane_iff, Fintype.sum_pi_single'] at he0
    exact one_ne_zero he0

/-- **Residual Characteristic-$p \mid N$ Reducibility**: for every prime $p \mid N$ ($N \ge 3$),
the mod-$p$ Dwork monodromy representation on $(\mathbb{Z}/p\mathbb{Z})^{N-1}$ admits the proper
nonzero invariant subspace `dworkAugmentationHyperplane N (ZMod p)`. -/
theorem dwork_reducible_zmod_of_dvd {p N : ℕ} [Fact p.Prime] (hN : 3 ≤ N) (hpN : p ∣ N) :
    dworkAugmentationHyperplane N (ZMod p) ≠ ⊥ ∧ dworkAugmentationHyperplane N (ZMod p) ≠ ⊤ ∧ (∀ u ∈
    dworkAugmentationHyperplane N (ZMod p), Matrix.toLin' (dworkMatZero N (ZMod p)) u ∈
    dworkAugmentationHyperplane N (ZMod p)) ∧ (∀ u ∈ dworkAugmentationHyperplane N (ZMod p),
    Matrix.toLin' (dworkMatInfty N (ZMod p)) u ∈ dworkAugmentationHyperplane N (ZMod p)) :=
    dwork_reducible_of_natCast_eq_zero hN ((ZMod.natCast_eq_zero_iff N p).mpr hpN)

/-- Concrete unconditional $N = 3$, $K = \mathbb{Z}/3\mathbb{Z}$ reducibility witness. -/
theorem dwork_reducible_three_zmod_three : dworkAugmentationHyperplane 3 (ZMod 3) ≠ ⊥ ∧
    dworkAugmentationHyperplane 3 (ZMod 3) ≠ ⊤ ∧ (∀ u ∈ dworkAugmentationHyperplane 3 (ZMod 3),
    Matrix.toLin' (dworkMatZero 3 (ZMod 3)) u ∈ dworkAugmentationHyperplane 3 (ZMod 3)) ∧ (∀ u ∈
    dworkAugmentationHyperplane 3 (ZMod 3), Matrix.toLin' (dworkMatInfty 3 (ZMod 3)) u ∈
    dworkAugmentationHyperplane 3 (ZMod 3)) := dwork_reducible_of_natCast_eq_zero (by decide) (by
    decide)

/-- Concrete sharpness of Schur endomorphism rigidity at $N = 3$, $K = \mathbb{Z}/3\mathbb{Z}$:
`dworkMatInfty 3 (ZMod 3)` commutes with both `dworkMatZero 3 (ZMod 3)` and
`dworkMatInfty 3 (ZMod 3)` yet is not scalar. -/
theorem dwork_nonscalar_commutant_three_zmod_three : dworkMatInfty 3 (ZMod 3) * dworkMatZero 3 (ZMod
    3) = dworkMatZero 3 (ZMod 3) * dworkMatInfty 3 (ZMod 3) ∧ dworkMatInfty 3 (ZMod 3) *
    dworkMatInfty 3 (ZMod 3) = dworkMatInfty 3 (ZMod 3) * dworkMatInfty 3 (ZMod 3) ∧ ¬ ∃ c : ZMod 3,
    dworkMatInfty 3 (ZMod 3) = c • 1 := by
  have heq : dworkMatZero 3 (ZMod 3) = dworkMatInfty 3 (ZMod 3) := by
    rw [dworkMatZero_three, dworkMatInfty_three]
    decide
  refine ⟨by rw [heq], rfl, ?_⟩
  rintro ⟨c, hc⟩
  have h10 := congrFun (congrFun hc 1) 0
  norm_num [dworkMatInfty_three] at h10

end NumberTheory.GaloisRepresentations.HypergeometricRigidity
