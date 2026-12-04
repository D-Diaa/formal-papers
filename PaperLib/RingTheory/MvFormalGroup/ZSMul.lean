module

public import PaperLib.RingTheory.MvFormalGroup.Hom

/-!
# Multiplication-by-`k` Series and Endomorphism Rings of Multivariate Formal Groups

This module develops natural-number and integer multiplication series `[n]_F` and `[k]_F`, the
abelian group structure on `MvFormalGroupHom F G` for commutative `G`, the associative unital
endomorphism ring `MvFormalGroupHom F F` for commutative `F`, the Jacobian ring homomorphism
`jacobianRingHom`, and explicit formulas for `[k]` on coordinate transports `transport f`,
building on `PaperLib.RingTheory.MvFormalGroup.Hom`.

## Main declarations

- `MvFormalGroup.nsmulSeries`, `MvFormalGroup.zsmulSeries`: natural-number and integer
  multiplication power series tuples `[n]_F` and `[k]_F` (`k : ℤ`), with
  `originJacobian_nsmulSeries`, `originJacobian_zsmulSeries`, `nsmulSeries_add`, `zsmulSeries_add`,
  `nsmulSeries_mul`, `zsmulSeries_mul`, `map_nsmulSeries`, `map_zsmulSeries`,
  `MvFormalGroupHom.substComp_nsmulSeries`, `nsmulSeries_transport`, and `zsmulSeries_transport`.
- `MvFormalGroupHom.instAddCommGroup`, `MvFormalGroupHom.instRing`,
  `MvFormalGroupHom.jacobianRingHom`, `MvFormalGroupHom.nsmulHom`, `MvFormalGroupHom.zsmulHom`:
  abelian group structure on `MvFormalGroupHom F G`, associative unital endomorphism ring
  `MvFormalGroupHom F F`, Jacobian ring homomorphism `F.jacobianRingHom`, and integer scalar
  endomorphisms `[n]_F` and `[k]_F`.
-/

public section

open MvPowerSeries

namespace MvFormalGroup

/-! ### Multiplication-by-`k` series and endomorphism rings -/

section ZSMulAndEnd

variable {σ τ R S : Type*} [CommRing R] [CommRing S] [DecidableEq σ] [DecidableEq τ]

/-- The multiplication-by-`n` power series tuple `[n]_F : σ → MvPowerSeries σ R` for `n : ℕ`,
defined recursively by `[0]_F = 0` and `[n + 1]_F = F(X, [n]_F(X))`. -/
noncomputable def nsmulSeries (F : MvFormalGroup σ R) : ℕ → (σ → MvPowerSeries σ R)
  | 0 => 0
  | n + 1 => F.evalPair X (F.nsmulSeries n)

@[simp] theorem nsmulSeries_zero (F : MvFormalGroup σ R) : F.nsmulSeries 0 = 0 := by rfl

theorem nsmulSeries_succ (F : MvFormalGroup σ R) (n : ℕ) :
    F.nsmulSeries (n + 1) = F.evalPair X (F.nsmulSeries n) := by rfl

@[simp] theorem nsmulSeries_one [Finite σ] (F : MvFormalGroup σ R) : F.nsmulSeries 1 = X := by
  rw [nsmulSeries_succ, nsmulSeries_zero, F.evalPair_zero_right]

/-- Every component of `F.nsmulSeries n` has zero constant coefficient. -/
@[simp] theorem constantCoeff_nsmulSeries [Finite σ] (F : MvFormalGroup σ R) (n : ℕ) (i : σ) :
    constantCoeff (F.nsmulSeries n i) = 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih => exact F.constantCoeff_evalPair (fun _ ↦ constantCoeff_X _) ih i

/-- The origin Jacobian matrix of `F.nsmulSeries n` is `(n : R) • 1`. -/
@[simp] theorem originJacobian_nsmulSeries [Finite σ] (F : MvFormalGroup σ R) (n : ℕ) :
    originJacobian (F.nsmulSeries n) = (n : R) • (1 : Matrix σ σ R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nsmulSeries_succ, F.originJacobian_evalPair (fun _ ↦ constantCoeff_X _)
      (F.constantCoeff_nsmulSeries n), originJacobian_X, ih, Nat.cast_succ, add_smul, one_smul,
      add_comm]

private theorem evalPair_X_nsmulSeries_comm [Finite σ] (F : MvFormalGroup σ R) (n : ℕ) :
    F.evalPair (F.nsmulSeries n) X = F.evalPair X (F.nsmulSeries n) := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  induction n with
  | zero => rw [nsmulSeries_zero, F.evalPair_zero_left, F.evalPair_zero_right]
  | succ n ih =>
    have hn₀ := F.constantCoeff_nsmulSeries n
    rw [nsmulSeries_succ]
    calc
      F.evalPair (F.evalPair X (F.nsmulSeries n)) X =
          F.evalPair X (F.evalPair (F.nsmulSeries n) X) := F.evalPair_assoc hX₀ hn₀ hX₀
      _ = F.evalPair X (F.evalPair X (F.nsmulSeries n)) := by rw [ih]

/-- Addition law `F([m]_F, [n]_F) = [m + n]_F` for natural-number multiplication series. -/
theorem nsmulSeries_add [Finite σ] (F : MvFormalGroup σ R) (m n : ℕ) :
    F.evalPair (F.nsmulSeries m) (F.nsmulSeries n) = F.nsmulSeries (m + n) := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  induction n with
  | zero => rw [nsmulSeries_zero, F.evalPair_zero_right' (F.constantCoeff_nsmulSeries m), add_zero]
  | succ n ih =>
    have hm₀ := F.constantCoeff_nsmulSeries m
    have hn₀ := F.constantCoeff_nsmulSeries n
    rw [Nat.add_succ]
    calc
      F.evalPair (F.nsmulSeries m) (F.nsmulSeries (n + 1)) =
          F.evalPair (F.nsmulSeries m) (F.evalPair (F.nsmulSeries n) X) := by
        rw [nsmulSeries_succ, F.evalPair_X_nsmulSeries_comm n]
      _ = F.evalPair (F.evalPair (F.nsmulSeries m) (F.nsmulSeries n)) X :=
        (F.evalPair_assoc hm₀ hn₀ hX₀).symm
      _ = F.evalPair (F.nsmulSeries (m + n)) X := by rw [ih]
      _ = F.nsmulSeries (m + n + 1) := by
        rw [F.evalPair_X_nsmulSeries_comm (m + n), ← nsmulSeries_succ]

private theorem evalPair_nsmulSeries_comm [Finite σ] (F : MvFormalGroup σ R) (m n : ℕ) :
    F.evalPair (F.nsmulSeries m) (F.nsmulSeries n) =
      F.evalPair (F.nsmulSeries n) (F.nsmulSeries m) := by
  rw [F.nsmulSeries_add m n, F.nsmulSeries_add n m, add_comm]

/-- Composition law `[m]_F ∘_subst [n]_F = [m * n]_F` for natural-number multiplication series. -/
theorem nsmulSeries_mul [Finite σ] (F : MvFormalGroup σ R) (m n : ℕ) :
    substComp (F.nsmulSeries m) (F.nsmulSeries n) = F.nsmulSeries (m * n) := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  induction m with
  | zero =>
    rw [nsmulSeries_zero, zero_mul, nsmulSeries_zero]
    funext i
    rw [substComp_apply, Pi.zero_apply,
      ← substAlgHom_apply (hasSubst_of_constantCoeff_zero (F.constantCoeff_nsmulSeries n)),
      map_zero]
  | succ m ih =>
    rw [nsmulSeries_succ, F.substComp_evalPair hX₀ (F.constantCoeff_nsmulSeries m)
      (F.constantCoeff_nsmulSeries n), X_substComp (F.constantCoeff_nsmulSeries n), ih,
      F.nsmulSeries_add n (m * n), Nat.succ_mul, add_comm n (m * n)]

/-- Base change commutes with `nsmulSeries`: `map φ ([n]_F) = [n]_{map φ F}`. -/
@[simp] theorem map_nsmulSeries [Finite σ] (φ : R →+* S) (F : MvFormalGroup σ R) (n : ℕ) (i : σ) :
    MvPowerSeries.map φ (F.nsmulSeries n i) = (F.map φ).nsmulSeries n i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [nsmulSeries_succ, nsmulSeries_succ,
      F.map_evalPair φ (fun _ ↦ constantCoeff_X _) (F.constantCoeff_nsmulSeries n) i]
    have hX : (fun j : σ ↦ MvPowerSeries.map φ (X j : MvPowerSeries σ R)) = X :=
      funext fun j ↦ map_X φ j
    have hn : (fun j : σ ↦ MvPowerSeries.map φ (F.nsmulSeries n j)) =
        (F.map φ).nsmulSeries n := funext ih
    rw [hX, hn]

/-- A homomorphism `f : F → G` commutes with `nsmulSeries`: `f ∘_subst [n]_F = [n]_G ∘_subst f`. -/
theorem MvFormalGroupHom.substComp_nsmulSeries [Finite σ] [Finite τ]
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} (f : MvFormalGroupHom F G) (n : ℕ) :
    substComp f.toSeries (F.nsmulSeries n) = substComp (G.nsmulSeries n) f.toSeries := by
  have hX₀ : ∀ j : σ, constantCoeff (X j : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  have hXτ₀ : ∀ j : τ, constantCoeff (X j : MvPowerSeries τ R) = 0 := fun _ ↦ constantCoeff_X _
  induction n with
  | zero =>
    rw [nsmulSeries_zero, nsmulSeries_zero]
    funext i
    rw [substComp_apply, substComp_apply, Pi.zero_apply,
      subst_zero_of_constantCoeff_zero (f.zero_constantCoeff i),
      ← substAlgHom_apply (hasSubst_of_constantCoeff_zero f.zero_constantCoeff), map_zero]
  | succ n ih =>
    rw [nsmulSeries_succ, nsmulSeries_succ, f.map_evalPair hX₀ (F.constantCoeff_nsmulSeries n),
      substComp_X_right, ih, G.substComp_evalPair hXτ₀ (G.constantCoeff_nsmulSeries n)
        f.zero_constantCoeff, X_substComp f.zero_constantCoeff]

/-- The multiplication-by-`k` power series tuple `[k]_F : σ → MvPowerSeries σ R` for `k : ℤ`. -/
noncomputable def zsmulSeries [Fintype σ] (F : MvFormalGroup σ R) : ℤ → (σ → MvPowerSeries σ R)
  | Int.ofNat n => F.nsmulSeries n
  | Int.negSucc n => substComp F.invSeries (F.nsmulSeries (n + 1))

@[simp] theorem zsmulSeries_ofNat [Fintype σ] (F : MvFormalGroup σ R) (n : ℕ) :
    F.zsmulSeries n = F.nsmulSeries n := by rfl

@[simp] theorem zsmulSeries_negSucc [Fintype σ] (F : MvFormalGroup σ R) (n : ℕ) :
    F.zsmulSeries (Int.negSucc n) = substComp F.invSeries (F.nsmulSeries (n + 1)) := by rfl

@[simp] theorem zsmulSeries_zero [Fintype σ] (F : MvFormalGroup σ R) : F.zsmulSeries 0 = 0 := by
  rfl

@[simp] theorem zsmulSeries_one [Fintype σ] (F : MvFormalGroup σ R) : F.zsmulSeries 1 = X :=
  F.nsmulSeries_one

@[simp] theorem zsmulSeries_neg_one [Fintype σ] (F : MvFormalGroup σ R) :
    F.zsmulSeries (-1) = F.invSeries := by
  change substComp F.invSeries (F.nsmulSeries 1) = F.invSeries
  rw [F.nsmulSeries_one, substComp_X_right]

private theorem substComp_invSeries_nsmulSeries [Fintype σ] (F : MvFormalGroup σ R) (n : ℕ) :
    substComp F.invSeries (F.nsmulSeries n) = substComp (F.nsmulSeries n) F.invSeries := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  have hi₀ := F.constantCoeff_invSeries
  induction n with
  | zero =>
    rw [nsmulSeries_zero]
    funext i
    rw [substComp_apply, substComp_apply, Pi.zero_apply,
      subst_zero_of_constantCoeff_zero (hi₀ i),
      ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hi₀), map_zero]
  | succ n ih =>
    have hni₀ := F.constantCoeff_nsmulSeries n
    have hinv_ni₀ : ∀ i, constantCoeff (substComp F.invSeries (F.nsmulSeries n) i) = 0 :=
      fun i ↦ by rw [constantCoeff_substComp _ hni₀, hi₀]
    have h1 : F.evalPair (substComp F.invSeries (F.nsmulSeries (n + 1)))
        (F.nsmulSeries (n + 1)) = 0 := F.evalPair_invSeries_left' (F.constantCoeff_nsmulSeries _)
    have h2 : F.evalPair (F.nsmulSeries (n + 1))
        (substComp (F.nsmulSeries (n + 1)) F.invSeries) = 0 := by
      have hsub_n : F.evalPair (F.nsmulSeries n) (substComp F.invSeries (F.nsmulSeries n)) = 0 :=
        F.evalPair_invSeries_right' hni₀
      have hLHS : F.evalPair (F.nsmulSeries n) X = F.nsmulSeries (n + 1) := by
        rw [F.evalPair_X_nsmulSeries_comm n, ← nsmulSeries_succ]
      have hRHS : substComp (F.nsmulSeries (n + 1)) F.invSeries =
          F.evalPair F.invSeries (substComp F.invSeries (F.nsmulSeries n)) := by
        rw [nsmulSeries_succ, F.substComp_evalPair hX₀ hni₀ hi₀, X_substComp hi₀, ← ih]
      rw [hRHS, ← hLHS, F.evalPair_assoc hni₀ hX₀ (F.constantCoeff_evalPair hi₀ hinv_ni₀),
        ← F.evalPair_assoc hX₀ hi₀ hinv_ni₀, F.evalPair_invSeries_right,
        F.evalPair_zero_left' hinv_ni₀, hsub_n]
    calc
      substComp F.invSeries (F.nsmulSeries (n + 1)) =
          F.evalPair (substComp F.invSeries (F.nsmulSeries (n + 1))) 0 :=
        (F.evalPair_zero_right' (fun i ↦ by
          rw [constantCoeff_substComp _ (F.constantCoeff_nsmulSeries _), hi₀])).symm
      _ = F.evalPair (substComp F.invSeries (F.nsmulSeries (n + 1)))
            (F.evalPair (F.nsmulSeries (n + 1))
              (substComp (F.nsmulSeries (n + 1)) F.invSeries)) := by rw [h2]
      _ = F.evalPair (F.evalPair (substComp F.invSeries (F.nsmulSeries (n + 1)))
            (F.nsmulSeries (n + 1)))
            (substComp (F.nsmulSeries (n + 1)) F.invSeries) :=
        (F.evalPair_assoc (fun i ↦ by
            rw [constantCoeff_substComp _ (F.constantCoeff_nsmulSeries _), hi₀])
          (F.constantCoeff_nsmulSeries _) (fun i ↦ by
            rw [constantCoeff_substComp _ hi₀, F.constantCoeff_nsmulSeries])).symm
      _ = F.evalPair 0 (substComp (F.nsmulSeries (n + 1)) F.invSeries) := by rw [h1]
      _ = substComp (F.nsmulSeries (n + 1)) F.invSeries :=
        F.evalPair_zero_left' (fun i ↦ by
          rw [constantCoeff_substComp _ hi₀, F.constantCoeff_nsmulSeries])

theorem zsmulSeries_neg [Fintype σ] (F : MvFormalGroup σ R) (k : ℤ) :
    F.zsmulSeries (-k) = substComp F.invSeries (F.zsmulSeries k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change F.nsmulSeries 0 = substComp F.invSeries 0
      rw [nsmulSeries_zero]
      funext i
      rw [substComp_apply, Pi.zero_apply,
        subst_zero_of_constantCoeff_zero (F.constantCoeff_invSeries i)]
    | succ n => rfl
  | negSucc n =>
    rw [Int.neg_negSucc, zsmulSeries_negSucc, zsmulSeries_ofNat,
      ← substComp_assoc F.invSeries F.constantCoeff_invSeries (F.constantCoeff_nsmulSeries (n + 1)),
      F.substComp_invSeries_invSeries, X_substComp (F.constantCoeff_nsmulSeries (n + 1))]

/-- Every component of `F.zsmulSeries k` has zero constant coefficient. -/
@[simp] theorem constantCoeff_zsmulSeries [Fintype σ] (F : MvFormalGroup σ R) (k : ℤ) (i : σ) :
    constantCoeff (F.zsmulSeries k i) = 0 := by
  cases k with
  | ofNat n => exact F.constantCoeff_nsmulSeries n i
  | negSucc n =>
    rw [zsmulSeries_negSucc, constantCoeff_substComp _ (F.constantCoeff_nsmulSeries _),
      F.constantCoeff_invSeries]

/-- The origin Jacobian matrix of `F.zsmulSeries k` is `(k : R) • 1`. -/
@[simp] theorem originJacobian_zsmulSeries [Fintype σ] (F : MvFormalGroup σ R) (k : ℤ) :
    originJacobian (F.zsmulSeries k) = (k : R) • (1 : Matrix σ σ R) := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    rw [zsmulSeries_negSucc, originJacobian_substComp _ (F.constantCoeff_nsmulSeries _),
      F.originJacobian_invSeries, F.originJacobian_nsmulSeries]
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Int.cast_negSucc]
    split_ifs with hij
    · subst hij; ring
    · simp

/-- Addition law `F([k]_F, [ℓ]_F) = [k + ℓ]_F` for integer multiplication series. -/
theorem zsmulSeries_add [Fintype σ] (F : MvFormalGroup σ R) (k l : ℤ) :
    F.evalPair (F.zsmulSeries k) (F.zsmulSeries l) = F.zsmulSeries (k + l) := by
  have helper : ∀ m n : ℕ,
      F.evalPair (F.nsmulSeries m) (substComp F.invSeries (F.nsmulSeries n)) =
        F.zsmulSeries ((m : ℤ) - (n : ℤ)) := by
    intro m n
    have hm₀ := F.constantCoeff_nsmulSeries m
    have hn₀ := F.constantCoeff_nsmulSeries n
    have hinv_n₀ : ∀ i, constantCoeff (substComp F.invSeries (F.nsmulSeries n) i) = 0 :=
      fun i ↦ by rw [constantCoeff_substComp _ hn₀, F.constantCoeff_invSeries]
    rcases le_or_gt n m with hnm | hmn
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hnm
      have hsub : (m : ℤ) - (n : ℤ) = (r : ℤ) := by omega
      rw [hsub, zsmulSeries_ofNat, hr, add_comm n r, ← F.nsmulSeries_add r n,
        F.evalPair_assoc (F.constantCoeff_nsmulSeries r) hn₀ hinv_n₀,
        F.evalPair_invSeries_right' hn₀, F.evalPair_zero_right' (F.constantCoeff_nsmulSeries r)]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hmn
      have hr' : n = m + (r + 1) := by omega
      have hsub : (m : ℤ) - (n : ℤ) = Int.negSucc r := by omega
      rw [hsub, zsmulSeries_negSucc, hr', ← F.nsmulSeries_add m (r + 1)]
      have hanti : substComp F.invSeries (F.evalPair (F.nsmulSeries m) (F.nsmulSeries (r + 1))) =
          F.evalPair (substComp F.invSeries (F.nsmulSeries m))
            (substComp F.invSeries (F.nsmulSeries (r + 1))) := by
        have hsum0 : F.evalPair (F.evalPair (F.nsmulSeries (r + 1)) (F.nsmulSeries m))
            (F.evalPair (substComp F.invSeries (F.nsmulSeries m))
              (substComp F.invSeries (F.nsmulSeries (r + 1)))) = 0 := by
          rw [F.evalPair_assoc (F.constantCoeff_nsmulSeries _) hm₀
              (F.constantCoeff_evalPair (fun i ↦ by rw [constantCoeff_substComp _ hm₀,
                F.constantCoeff_invSeries]) (fun i ↦ by rw [constantCoeff_substComp _
                (F.constantCoeff_nsmulSeries _), F.constantCoeff_invSeries])),
            ← F.evalPair_assoc hm₀ (fun i ↦ by rw [constantCoeff_substComp _ hm₀,
              F.constantCoeff_invSeries]) (fun i ↦ by rw [constantCoeff_substComp _
              (F.constantCoeff_nsmulSeries _), F.constantCoeff_invSeries]),
            F.evalPair_invSeries_right' hm₀,
            F.evalPair_zero_left' (fun i ↦ by rw [constantCoeff_substComp _
              (F.constantCoeff_nsmulSeries _), F.constantCoeff_invSeries]),
            F.evalPair_invSeries_right' (F.constantCoeff_nsmulSeries _)]
        have hLHS0 : F.evalPair (substComp F.invSeries (F.evalPair (F.nsmulSeries m)
            (F.nsmulSeries (r + 1))))
            (F.evalPair (F.nsmulSeries (r + 1)) (F.nsmulSeries m)) = 0 := by
          rw [F.evalPair_nsmulSeries_comm (r + 1) m]
          exact F.evalPair_invSeries_left' (F.constantCoeff_evalPair hm₀
            (F.constantCoeff_nsmulSeries _))
        have hprod₀ := F.constantCoeff_evalPair hm₀ (F.constantCoeff_nsmulSeries (r + 1))
        calc
          substComp F.invSeries (F.evalPair (F.nsmulSeries m) (F.nsmulSeries (r + 1))) =
              F.evalPair (substComp F.invSeries
                (F.evalPair (F.nsmulSeries m) (F.nsmulSeries (r + 1)))) 0 :=
            (F.evalPair_zero_right' (fun i ↦ by
              rw [constantCoeff_substComp _ hprod₀, F.constantCoeff_invSeries])).symm
          _ = F.evalPair (substComp F.invSeries
                  (F.evalPair (F.nsmulSeries m) (F.nsmulSeries (r + 1))))
                (F.evalPair (F.evalPair (F.nsmulSeries (r + 1)) (F.nsmulSeries m))
                  (F.evalPair (substComp F.invSeries (F.nsmulSeries m))
                    (substComp F.invSeries (F.nsmulSeries (r + 1))))) := by rw [hsum0]
          _ = F.evalPair (F.evalPair (substComp F.invSeries
                  (F.evalPair (F.nsmulSeries m) (F.nsmulSeries (r + 1))))
                (F.evalPair (F.nsmulSeries (r + 1)) (F.nsmulSeries m)))
                (F.evalPair (substComp F.invSeries (F.nsmulSeries m))
                  (substComp F.invSeries (F.nsmulSeries (r + 1)))) :=
            (F.evalPair_assoc (fun i ↦ by rw [constantCoeff_substComp _ hprod₀,
                F.constantCoeff_invSeries])
              (F.constantCoeff_evalPair (F.constantCoeff_nsmulSeries _) hm₀)
              (F.constantCoeff_evalPair (fun i ↦ by rw [constantCoeff_substComp _ hm₀,
                F.constantCoeff_invSeries]) (fun i ↦ by rw [constantCoeff_substComp _
                (F.constantCoeff_nsmulSeries _), F.constantCoeff_invSeries]))).symm
          _ = F.evalPair 0 (F.evalPair (substComp F.invSeries (F.nsmulSeries m))
                (substComp F.invSeries (F.nsmulSeries (r + 1)))) := by rw [hLHS0]
          _ = F.evalPair (substComp F.invSeries (F.nsmulSeries m))
                (substComp F.invSeries (F.nsmulSeries (r + 1))) :=
            F.evalPair_zero_left' (F.constantCoeff_evalPair (fun i ↦ by
              rw [constantCoeff_substComp _ hm₀, F.constantCoeff_invSeries]) (fun i ↦ by
              rw [constantCoeff_substComp _ (F.constantCoeff_nsmulSeries _),
                F.constantCoeff_invSeries]))
      rw [hanti, ← F.evalPair_assoc hm₀ (fun i ↦ by rw [constantCoeff_substComp _ hm₀,
          F.constantCoeff_invSeries]) (fun i ↦ by rw [constantCoeff_substComp _
          (F.constantCoeff_nsmulSeries _), F.constantCoeff_invSeries]),
        F.evalPair_invSeries_right' hm₀, F.evalPair_zero_left' (fun i ↦ by
          rw [constantCoeff_substComp _ (F.constantCoeff_nsmulSeries _),
            F.constantCoeff_invSeries])]
  have comm_helper : ∀ m n : ℕ,
      F.evalPair (substComp F.invSeries (F.nsmulSeries n)) (F.nsmulSeries m) =
        F.evalPair (F.nsmulSeries m) (substComp F.invSeries (F.nsmulSeries n)) := by
    intro m n
    have hm₀ := F.constantCoeff_nsmulSeries m
    have hn₀ := F.constantCoeff_nsmulSeries n
    have hinv_n₀ : ∀ i, constantCoeff (substComp F.invSeries (F.nsmulSeries n) i) = 0 :=
      fun i ↦ by rw [constantCoeff_substComp _ hn₀, F.constantCoeff_invSeries]
    calc
      F.evalPair (substComp F.invSeries (F.nsmulSeries n)) (F.nsmulSeries m) =
          F.evalPair (F.evalPair (substComp F.invSeries (F.nsmulSeries n)) (F.nsmulSeries m))
            (F.evalPair (F.nsmulSeries n) (substComp F.invSeries (F.nsmulSeries n))) := by
        rw [F.evalPair_invSeries_right' hn₀,
          F.evalPair_zero_right' (F.constantCoeff_evalPair hinv_n₀ hm₀)]
      _ = F.evalPair (substComp F.invSeries (F.nsmulSeries n))
            (F.evalPair (F.nsmulSeries m) (F.evalPair (F.nsmulSeries n)
              (substComp F.invSeries (F.nsmulSeries n)))) :=
        F.evalPair_assoc hinv_n₀ hm₀ (F.constantCoeff_evalPair hn₀ hinv_n₀)
      _ = F.evalPair (substComp F.invSeries (F.nsmulSeries n))
            (F.evalPair (F.evalPair (F.nsmulSeries n) (F.nsmulSeries m))
              (substComp F.invSeries (F.nsmulSeries n))) := by
        rw [← F.evalPair_assoc hm₀ hn₀ hinv_n₀, F.evalPair_nsmulSeries_comm m n]
      _ = F.evalPair (F.evalPair (substComp F.invSeries (F.nsmulSeries n)) (F.nsmulSeries n))
            (F.evalPair (F.nsmulSeries m) (substComp F.invSeries (F.nsmulSeries n))) := by
        rw [F.evalPair_assoc hn₀ hm₀ hinv_n₀, ← F.evalPair_assoc hinv_n₀ hn₀
          (F.constantCoeff_evalPair hm₀ hinv_n₀)]
      _ = F.evalPair (F.nsmulSeries m) (substComp F.invSeries (F.nsmulSeries n)) := by
        rw [F.evalPair_invSeries_left' hn₀,
          F.evalPair_zero_left' (F.constantCoeff_evalPair hm₀ hinv_n₀)]
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n =>
      change F.evalPair (F.nsmulSeries m) (F.nsmulSeries n) = F.zsmulSeries (Int.ofNat (m + n))
      rw [F.nsmulSeries_add m n]; rfl
    | negSucc n =>
      change F.evalPair (F.nsmulSeries m) (substComp F.invSeries (F.nsmulSeries (n + 1))) =
        F.zsmulSeries (Int.ofNat m + Int.negSucc n)
      have hsub : Int.ofNat m + Int.negSucc n = (m : ℤ) - ((n + 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [hsub]; exact helper m (n + 1)
  | negSucc m =>
    cases l with
    | ofNat n =>
      change F.evalPair (substComp F.invSeries (F.nsmulSeries (m + 1))) (F.nsmulSeries n) =
        F.zsmulSeries (Int.negSucc m + Int.ofNat n)
      have hsub : Int.negSucc m + Int.ofNat n = (n : ℤ) - ((m + 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [comm_helper n (m + 1), hsub]; exact helper n (m + 1)
    | negSucc n =>
      have hm₀ := F.constantCoeff_nsmulSeries (m + 1)
      have hn₀ := F.constantCoeff_nsmulSeries (n + 1)
      have hsum₀ := F.constantCoeff_evalPair hn₀ hm₀
      have h1 : F.evalPair (F.evalPair (F.nsmulSeries (n + 1)) (F.nsmulSeries (m + 1)))
          (F.evalPair (substComp F.invSeries (F.nsmulSeries (m + 1)))
            (substComp F.invSeries (F.nsmulSeries (n + 1)))) = 0 := by
        rw [F.evalPair_assoc hn₀ hm₀ (F.constantCoeff_evalPair
            (fun i ↦ by rw [constantCoeff_substComp _ hm₀, F.constantCoeff_invSeries])
            (fun i ↦ by rw [constantCoeff_substComp _ hn₀, F.constantCoeff_invSeries])),
          ← F.evalPair_assoc hm₀ (fun i ↦ by rw [constantCoeff_substComp _ hm₀,
            F.constantCoeff_invSeries]) (fun i ↦ by rw [constantCoeff_substComp _ hn₀,
            F.constantCoeff_invSeries]),
          F.evalPair_invSeries_right' hm₀,
          F.evalPair_zero_left' (fun i ↦ by rw [constantCoeff_substComp _ hn₀,
            F.constantCoeff_invSeries]),
          F.evalPair_invSeries_right' hn₀]
      have h2 := F.evalPair_invSeries_left' hsum₀
      rw [F.evalPair_nsmulSeries_comm (n + 1) (m + 1), F.nsmulSeries_add] at h1
      rw [F.evalPair_nsmulSeries_comm (n + 1) (m + 1), F.nsmulSeries_add] at h2
      have heq : F.evalPair (substComp F.invSeries (F.nsmulSeries (m + 1)))
            (substComp F.invSeries (F.nsmulSeries (n + 1))) =
          substComp F.invSeries (F.nsmulSeries ((m + 1) + (n + 1))) := by
        calc
          _ = F.evalPair 0 (F.evalPair (substComp F.invSeries (F.nsmulSeries (m + 1)))
                (substComp F.invSeries (F.nsmulSeries (n + 1)))) :=
            (F.evalPair_zero_left' (F.constantCoeff_evalPair (fun i ↦ by
              rw [constantCoeff_substComp _ hm₀, F.constantCoeff_invSeries]) (fun i ↦ by
              rw [constantCoeff_substComp _ hn₀, F.constantCoeff_invSeries]))).symm
          _ = F.evalPair (F.evalPair (substComp F.invSeries (F.nsmulSeries ((m + 1) + (n + 1))))
                (F.nsmulSeries ((m + 1) + (n + 1))))
                (F.evalPair (substComp F.invSeries (F.nsmulSeries (m + 1)))
                  (substComp F.invSeries (F.nsmulSeries (n + 1)))) := by rw [h2]
          _ = F.evalPair (substComp F.invSeries (F.nsmulSeries ((m + 1) + (n + 1))))
                (F.evalPair (F.nsmulSeries ((m + 1) + (n + 1)))
                  (F.evalPair (substComp F.invSeries (F.nsmulSeries (m + 1)))
                    (substComp F.invSeries (F.nsmulSeries (n + 1))))) :=
            F.evalPair_assoc (fun i ↦ by rw [constantCoeff_substComp _
                (F.constantCoeff_nsmulSeries _), F.constantCoeff_invSeries])
              (F.constantCoeff_nsmulSeries _)
              (F.constantCoeff_evalPair (fun i ↦ by rw [constantCoeff_substComp _ hm₀,
                F.constantCoeff_invSeries]) (fun i ↦ by rw [constantCoeff_substComp _ hn₀,
                F.constantCoeff_invSeries]))
          _ = F.evalPair (substComp F.invSeries (F.nsmulSeries ((m + 1) + (n + 1)))) 0 := by
            rw [h1]
          _ = substComp F.invSeries (F.nsmulSeries ((m + 1) + (n + 1))) :=
            F.evalPair_zero_right' (fun i ↦ by rw [constantCoeff_substComp _
              (F.constantCoeff_nsmulSeries _), F.constantCoeff_invSeries])
      rw [zsmulSeries_negSucc, zsmulSeries_negSucc, heq,
        show Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) by
          simp only [Int.negSucc_eq]; omega,
        zsmulSeries_negSucc, show m + 1 + (n + 1) = m + n + 1 + 1 by omega]

/-- Composition law `[k]_F ∘_subst [ℓ]_F = [k * ℓ]_F` for integer multiplication series. -/
theorem zsmulSeries_mul [Fintype σ] (F : MvFormalGroup σ R) (k l : ℤ) :
    substComp (F.zsmulSeries k) (F.zsmulSeries l) = F.zsmulSeries (k * l) := by
  have hl₀ := F.constantCoeff_zsmulSeries l
  have helper_nat : ∀ m : ℕ, substComp (F.nsmulSeries m) (F.zsmulSeries l) =
      F.zsmulSeries ((m : ℤ) * l) := by
    intro m
    induction m with
    | zero =>
      rw [nsmulSeries_zero, Int.natCast_zero, zero_mul, zsmulSeries_zero]
      funext i
      rw [substComp_apply, Pi.zero_apply,
        ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hl₀), map_zero]
    | succ m ih =>
      have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
      rw [nsmulSeries_succ, F.substComp_evalPair hX₀ (F.constantCoeff_nsmulSeries m) hl₀,
        X_substComp hl₀, ih, F.zsmulSeries_add, Int.natCast_succ, add_mul, one_mul, add_comm]
  cases k with
  | ofNat m => exact helper_nat m
  | negSucc m =>
    rw [zsmulSeries_negSucc,
      substComp_assoc F.invSeries (F.constantCoeff_nsmulSeries (m + 1)) hl₀,
      helper_nat (m + 1), ← F.zsmulSeries_neg, Int.negSucc_eq, neg_mul]
    congr 1

/-- Base change commutes with `zsmulSeries`: `map φ ([k]_F) = [k]_{map φ F}`. -/
@[simp] theorem map_zsmulSeries [Fintype σ] (φ : R →+* S) (F : MvFormalGroup σ R) (k : ℤ)
    (i : σ) : MvPowerSeries.map φ (F.zsmulSeries k i) = (F.map φ).zsmulSeries k i := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    rw [zsmulSeries_negSucc, zsmulSeries_negSucc, substComp_apply, substComp_apply,
      map_subst (hasSubst_of_constantCoeff_zero (F.constantCoeff_nsmulSeries (n + 1)))]
    simp

/-- Multiplication-by-`n` on coordinate transport `transport f hf₀ hdet`:
`[n]_{F_f} = f⁻¹ ∘_subst (n • f)`. -/
theorem nsmulSeries_transport [Fintype σ] (f : σ → MvPowerSeries σ R)
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) (n : ℕ) :
    (transport f hf₀ hdet).nsmulSeries n =
      substComp (formalCoordInv f) (fun i ↦ (n : R) • f i) := by
  have hg₀ := constantCoeff_formalCoordInv hf₀ hdet
  have hfg := substComp_formalCoordInv_right hf₀ hdet
  induction n with
  | zero =>
    rw [nsmulSeries_zero]
    funext i
    rw [Pi.zero_apply, show (fun j : σ ↦ ((0 : ℕ) : R) • f j) = 0 by funext j; simp,
      substComp_apply, subst_zero_of_constantCoeff_zero (hg₀ i)]
  | succ n ih =>
    have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
    have hn₀ : ∀ i, constantCoeff ((n : R) • f i) = 0 := fun i ↦ by
      rw [constantCoeff_smul, hf₀, smul_zero]
    rw [nsmulSeries_succ, ih, transport_evalPair f hf₀ hdet hX₀ (fun i ↦ by
      rw [constantCoeff_substComp _ hn₀, hg₀])]
    congr 1; funext i
    have h1 := congrFun (substComp_assoc f hg₀ hn₀) i
    rw [hfg, X_substComp hn₀] at h1
    change substComp f X i + substComp f (substComp (formalCoordInv f) fun i ↦ (n : R) • f i) i =
      ((n + 1 : ℕ) : R) • f i
    rw [substComp_X_right, h1.symm, Nat.cast_succ, add_smul, one_smul, add_comm]

/-- Multiplication-by-`k` on coordinate transport `transport f hf₀ hdet`:
`[k]_{F_f} = f⁻¹ ∘_subst (k • f)`. -/
theorem zsmulSeries_transport [Fintype σ] (f : σ → MvPowerSeries σ R)
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) (k : ℤ) :
    (transport f hf₀ hdet).zsmulSeries k =
      substComp (formalCoordInv f) (fun i ↦ (k : R) • f i) := by
  have hg₀ := constantCoeff_formalCoordInv hf₀ hdet
  have hfg := substComp_formalCoordInv_right hf₀ hdet
  cases k with
  | ofNat n =>
    simpa [Int.cast_natCast] using nsmulSeries_transport f hf₀ hdet n
  | negSucc n =>
    have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
    have hnf₀ : ∀ j, constantCoeff ((-f) j) = 0 := fun j ↦ by
      rw [Pi.neg_apply, map_neg, hf₀, neg_zero]
    have hinv_t : (transport f hf₀ hdet).invSeries = substComp (formalCoordInv f) (-f) := by
      symm
      refine (transport f hf₀ hdet).eq_invSeries_of_evalPair_right (fun i ↦ by
        rw [constantCoeff_substComp (formalCoordInv f) hnf₀, hg₀]) ?_
      rw [transport_evalPair f hf₀ hdet hX₀ (fun i ↦ by rw [constantCoeff_substComp _ hnf₀, hg₀]),
        ← substComp_assoc f hg₀ hnf₀, hfg, X_substComp hnf₀]
      funext i
      rw [substComp_X_right, add_neg_cancel, substComp_apply,
        Pi.zero_apply, subst_zero_of_constantCoeff_zero (hg₀ i)]
    have hn_t := nsmulSeries_transport f hf₀ hdet (n + 1)
    have hm₀ : ∀ j, constantCoeff (((n + 1 : ℕ) : R) • f j) = 0 := fun j ↦ by
      rw [constantCoeff_smul, hf₀, smul_zero]
    have hmn₀ : ∀ j, constantCoeff (substComp (formalCoordInv f)
        (fun i ↦ ((n + 1 : ℕ) : R) • f i) j) = 0 := fun j ↦ by
      rw [constantCoeff_substComp _ hm₀, hg₀]
    rw [zsmulSeries_negSucc, hn_t, hinv_t, substComp_assoc (formalCoordInv f) hnf₀ hmn₀]
    congr 1; funext i
    rw [substComp_apply, Pi.neg_apply, ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hmn₀),
      map_neg, substAlgHom_apply, ← substComp_apply f, ← substComp_assoc f hg₀ hm₀, hfg,
      X_substComp hm₀, Int.cast_negSucc, neg_smul, Nat.cast_add, Nat.cast_one]

namespace MvFormalGroupHom

section AddCommGroupHom

variable [Finite σ] [Finite τ]

/-- Pointwise formal group addition `(f + g)(X) = G(f(X), g(X))` on homomorphisms `F → G` into a
commutative formal group law `G`. -/
noncomputable def add {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} [G.IsComm]
    (f g : MvFormalGroupHom F G) : MvFormalGroupHom F G where
  toSeries := G.evalPair f.toSeries g.toSeries
  zero_constantCoeff := G.constantCoeff_evalPair f.zero_constantCoeff g.zero_constantCoeff
  map_law := by
    let xL : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inl j)
    let xR : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inr j)
    have hL : ∀ j, constantCoeff (xL j) = 0 := fun _ ↦ constantCoeff_X _
    have hR : ∀ j, constantCoeff (xR j) = 0 := fun _ ↦ constantCoeff_X _
    have hfL : ∀ i, constantCoeff (substComp f.toSeries xL i) = 0 := fun i ↦ by
      rw [constantCoeff_substComp _ hL, f.zero_constantCoeff]
    have hfR : ∀ i, constantCoeff (substComp f.toSeries xR i) = 0 := fun i ↦ by
      rw [constantCoeff_substComp _ hR, f.zero_constantCoeff]
    have hgL : ∀ i, constantCoeff (substComp g.toSeries xL i) = 0 := fun i ↦ by
      rw [constantCoeff_substComp _ hL, g.zero_constantCoeff]
    have hgR : ∀ i, constantCoeff (substComp g.toSeries xR i) = 0 := fun i ↦ by
      rw [constantCoeff_substComp _ hR, g.zero_constantCoeff]
    rw [G.substComp_evalPair f.zero_constantCoeff g.zero_constantCoeff
      (fun _ ↦ F.zero_constantCoeff _)]
    have hf_law : substComp f.toSeries F.toSeries =
        G.evalPair (substComp f.toSeries xL) (substComp f.toSeries xR) := by
      have h := f.map_law
      rwa [show (fun i ↦ subst xL (f.toSeries i)) = substComp f.toSeries xL from
          funext fun i ↦ (substComp_apply _ _ i).symm,
        show (fun i ↦ subst xR (f.toSeries i)) = substComp f.toSeries xR from
          funext fun i ↦ (substComp_apply _ _ i).symm] at h
    have hg_law : substComp g.toSeries F.toSeries =
        G.evalPair (substComp g.toSeries xL) (substComp g.toSeries xR) := by
      have h := g.map_law
      rwa [show (fun i ↦ subst xL (g.toSeries i)) = substComp g.toSeries xL from
          funext fun i ↦ (substComp_apply _ _ i).symm,
        show (fun i ↦ subst xR (g.toSeries i)) = substComp g.toSeries xR from
          funext fun i ↦ (substComp_apply _ _ i).symm] at h
    rw [hf_law, hg_law]
    have hmid : G.evalPair (substComp f.toSeries xR) (substComp g.toSeries xL) =
        G.evalPair (substComp g.toSeries xL) (substComp f.toSeries xR) :=
      G.evalPair_comm hgL hfR
    rw [G.evalPair_assoc hfL hfR (G.constantCoeff_evalPair hgL hgR),
      ← G.evalPair_assoc hfR hgL hgR, hmid, G.evalPair_assoc hgL hfR hgR,
      ← G.evalPair_assoc hfL hgL (G.constantCoeff_evalPair hfR hgR),
      ← G.substComp_evalPair f.zero_constantCoeff g.zero_constantCoeff hL,
      ← G.substComp_evalPair f.zero_constantCoeff g.zero_constantCoeff hR]
    congr 1 <;> funext i <;> rw [substComp_apply]

end AddCommGroupHom

section AddCommGroupFintype

variable [Finite σ] [Fintype τ]

/-- Pointwise formal group negation `(-f)(X) = i_G(f(X))` on homomorphisms `F → G` into a
commutative formal group law `G`. -/
noncomputable def neg {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} [G.IsComm]
    (f : MvFormalGroupHom F G) : MvFormalGroupHom F G where
  toSeries := substComp G.invSeries f.toSeries
  zero_constantCoeff i := by
    rw [constantCoeff_substComp _ f.zero_constantCoeff, G.constantCoeff_invSeries]
  map_law := by
    let xL : τ → MvPowerSeries (τ ⊕ τ) R := fun j ↦ X (Sum.inl j)
    let xR : τ → MvPowerSeries (τ ⊕ τ) R := fun j ↦ X (Sum.inr j)
    have hXinl : ∀ j : τ, constantCoeff (xL j) = 0 := fun _ ↦ constantCoeff_X _
    have hXinr : ∀ j : τ, constantCoeff (xR j) = 0 := fun _ ↦ constantCoeff_X _
    let yL : τ → MvPowerSeries (τ ⊕ τ) R := substComp G.invSeries xL
    let yR : τ → MvPowerSeries (τ ⊕ τ) R := substComp G.invSeries xR
    have hyL : ∀ j, constantCoeff (yL j) = 0 := fun j ↦ by
      rw [constantCoeff_substComp _ hXinl, G.constantCoeff_invSeries]
    have hyR : ∀ j, constantCoeff (yR j) = 0 := fun j ↦ by
      rw [constantCoeff_substComp _ hXinr, G.constantCoeff_invSeries]
    have h0 : G.evalPair (G.evalPair xL xR) (G.evalPair yL yR) = 0 := by
      have hcommYR : G.evalPair xR yL = G.evalPair yL xR := G.evalPair_comm hyL hXinr
      rw [G.evalPair_assoc hXinl hXinr (G.constantCoeff_evalPair hyL hyR),
        ← G.evalPair_assoc hXinr hyL hyR, hcommYR,
        G.evalPair_assoc hyL hXinr hyR, G.evalPair_invSeries_right' hXinr,
        G.evalPair_zero_right' hyL, G.evalPair_invSeries_right' hXinl]
    have hinvG₀ := G.constantCoeff_invSeries
    have hG₀ := G.zero_constantCoeff
    have hcomm_inv : substComp G.invSeries G.toSeries = G.evalPair yL yR := by
      calc
        substComp G.invSeries G.toSeries = G.evalPair (substComp G.invSeries G.toSeries) 0 :=
          (G.evalPair_zero_right' (fun i ↦ by
            rw [constantCoeff_substComp _ hG₀, hinvG₀])).symm
        _ = G.evalPair (substComp G.invSeries G.toSeries)
              (G.evalPair G.toSeries (G.evalPair yL yR)) := by
          rw [← G.evalPair_X_inl_X_inr]; conv_rhs => rw [h0]
        _ = G.evalPair (G.evalPair (substComp G.invSeries G.toSeries) G.toSeries)
              (G.evalPair yL yR) :=
          (G.evalPair_assoc (fun i ↦ by rw [constantCoeff_substComp _ hG₀, hinvG₀])
            hG₀ (G.constantCoeff_evalPair hyL hyR)).symm
        _ = G.evalPair 0 (G.evalPair yL yR) := by rw [G.evalPair_invSeries_left' hG₀]
        _ = G.evalPair yL yR := G.evalPair_zero_left' (G.constantCoeff_evalPair hyL hyR)
    let hinv_hom : MvFormalGroupHom G G :=
      { toSeries := G.invSeries
        zero_constantCoeff := G.constantCoeff_invSeries
        map_law := by
          rw [hcomm_inv]
          dsimp only [yL, yR, xL, xR]
          congr 1 <;> funext i <;> rw [substComp_apply] }
    have hl := (hinv_hom.comp f).map_law
    rwa [comp_toSeries] at hl

/-- For commutative `G`, `MvFormalGroupHom F G` forms an abelian group under pointwise
`G.evalPair`. -/
noncomputable instance instAddCommGroup {F : MvFormalGroup σ R}
    {G : MvFormalGroup τ R} [G.IsComm] : AddCommGroup (MvFormalGroupHom F G) where
  add := add
  zero := zero F G
  neg := neg
  add_assoc f g h := by
    ext i d
    exact congrArg (coeff d) (congrFun (G.evalPair_assoc f.zero_constantCoeff g.zero_constantCoeff
      h.zero_constantCoeff) i)
  zero_add f := by
    ext i d
    change coeff d (G.evalPair (zero F G).toSeries f.toSeries i) = coeff d (f.toSeries i)
    rw [zero_toSeries, G.evalPair_zero_left' f.zero_constantCoeff]
  add_zero f := by
    ext i d
    change coeff d (G.evalPair f.toSeries (zero F G).toSeries i) = coeff d (f.toSeries i)
    rw [zero_toSeries, G.evalPair_zero_right' f.zero_constantCoeff]
  add_comm f g := by
    ext i d
    exact congrArg (coeff d)
      (congrFun (G.evalPair_comm g.zero_constantCoeff f.zero_constantCoeff) i)
  neg_add_cancel f := by
    ext i d
    change coeff d (G.evalPair (substComp G.invSeries f.toSeries) f.toSeries i) =
      coeff d ((zero F G).toSeries i)
    rw [zero_toSeries, G.evalPair_invSeries_left' f.zero_constantCoeff]
  nsmul := @nsmulRec _ ⟨zero F G⟩ ⟨add⟩
  zsmul := @zsmulRec _ ⟨zero F G⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec _ ⟨zero F G⟩ ⟨add⟩)

@[simp] theorem add_toSeries {F : MvFormalGroup σ R} {G : MvFormalGroup τ R}
    [G.IsComm] (f g : MvFormalGroupHom F G) :
    (f + g).toSeries = G.evalPair f.toSeries g.toSeries := by rfl

@[simp] theorem neg_toSeries {F : MvFormalGroup σ R} {G : MvFormalGroup τ R}
    [G.IsComm] (f : MvFormalGroupHom F G) :
    (-f).toSeries = substComp G.invSeries f.toSeries := by rfl

@[simp] theorem zero_eq_zero (F : MvFormalGroup σ R) (G : MvFormalGroup τ R)
    [G.IsComm] : (0 : MvFormalGroupHom F G) = zero F G := by rfl

end AddCommGroupFintype

section EndRing

variable [Fintype σ]

/-- For a commutative formal group law `F`, `MvFormalGroupHom F F` is an associative unital ring
under pointwise `F.evalPair` addition and formal composition `comp`. -/
noncomputable instance instRing (F : MvFormalGroup σ R) [F.IsComm] :
    Ring (MvFormalGroupHom F F) where
  mul := comp
  one := id F
  mul_assoc := comp_assoc
  one_mul := id_comp
  mul_one := comp_id
  left_distrib h f g := by
    ext i d
    change coeff d ((h.comp (f + g)).toSeries i) =
      coeff d ((h.comp f + h.comp g).toSeries i)
    rw [comp_toSeries, add_toSeries, add_toSeries, comp_toSeries, comp_toSeries,
      h.map_evalPair f.zero_constantCoeff g.zero_constantCoeff]
  right_distrib f g h := by
    ext i d
    change coeff d (((f + g).comp h).toSeries i) =
      coeff d ((f.comp h + g.comp h).toSeries i)
    rw [comp_toSeries, add_toSeries, add_toSeries, comp_toSeries, comp_toSeries,
      F.substComp_evalPair f.zero_constantCoeff g.zero_constantCoeff h.zero_constantCoeff]
  zero_mul f := by
    ext i d
    change coeff d (((zero F F).comp f).toSeries i) = coeff d ((zero F F).toSeries i)
    rw [comp_toSeries, zero_toSeries, substComp_apply, Pi.zero_apply,
      ← substAlgHom_apply (hasSubst_of_constantCoeff_zero f.zero_constantCoeff), map_zero]
  mul_zero f := by
    ext i d
    change coeff d ((f.comp (zero F F)).toSeries i) = coeff d ((zero F F).toSeries i)
    rw [comp_toSeries, zero_toSeries, substComp_apply, Pi.zero_apply,
      subst_zero_of_constantCoeff_zero (f.zero_constantCoeff i)]

/-- The origin Jacobian ring homomorphism `MvFormalGroupHom F F →+* Matrix σ σ R` for a
commutative formal group law `F`. -/
noncomputable def jacobianRingHom (F : MvFormalGroup σ R) [F.IsComm] :
    MvFormalGroupHom F F →+* Matrix σ σ R where
  toFun f := f.jacobian
  map_one' := jacobian_id F
  map_mul' g f := jacobian_comp g f
  map_zero' := by rw [zero_eq_zero, jacobian_zero]
  map_add' f g := by
    rw [jacobian_def, add_toSeries,
      F.originJacobian_evalPair f.zero_constantCoeff g.zero_constantCoeff,
      ← jacobian_def, ← jacobian_def]

@[simp] theorem jacobianRingHom_apply (F : MvFormalGroup σ R) [F.IsComm]
    (f : MvFormalGroupHom F F) : jacobianRingHom F f = f.jacobian := by rfl

/-- Natural-number scalar multiplication as an endomorphism `[n]_F : F → F` of a commutative
formal group law `F`. -/
noncomputable def nsmulHom (F : MvFormalGroup σ R) [F.IsComm] (n : ℕ) :
    MvFormalGroupHom F F :=
  n • (1 : MvFormalGroupHom F F)

@[simp] theorem nsmulHom_toSeries (F : MvFormalGroup σ R) [F.IsComm] (n : ℕ) :
    (nsmulHom F n).toSeries = F.nsmulSeries n := by
  induction n with
  | zero =>
    rw [nsmulHom, zero_smul, zero_eq_zero, zero_toSeries, nsmulSeries_zero]
  | succ n ih =>
    rw [nsmulHom, succ_nsmul', add_toSeries, ← nsmulHom, ih]
    change F.evalPair (id F).toSeries (F.nsmulSeries n) = F.nsmulSeries (n + 1)
    rw [id_toSeries, nsmulSeries_succ]

/-- Integer scalar multiplication as an endomorphism `[k]_F : F → F` of a commutative formal
group law `F`. -/
noncomputable def zsmulHom (F : MvFormalGroup σ R) [F.IsComm] (k : ℤ) :
    MvFormalGroupHom F F :=
  k • (1 : MvFormalGroupHom F F)

@[simp] theorem zsmulHom_toSeries (F : MvFormalGroup σ R) [F.IsComm] (k : ℤ) :
    (zsmulHom F k).toSeries = F.zsmulSeries k := by
  cases k with
  | ofNat n =>
    rw [zsmulHom, Int.ofNat_eq_natCast, natCast_zsmul]
    exact nsmulHom_toSeries F n
  | negSucc n =>
    rw [zsmulHom, negSucc_zsmul, neg_toSeries, zsmulSeries_negSucc]
    congr 1
    exact nsmulHom_toSeries F (n + 1)

end EndRing

end MvFormalGroupHom

end ZSMulAndEnd

end MvFormalGroup
