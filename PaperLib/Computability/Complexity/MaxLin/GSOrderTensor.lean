module

public import PaperLib.Computability.Complexity.MaxLin.GSOrderSpec

/-!
# Multiplication-Tensor Specification of the GS Initial Order

This module proves `gsBuildInitTensor_spec`: for any level-`m` second Garcia–Stichtenoth tower
`IsGSTower E Q m x` (`4 ≤ Q`, `|E| = Q ^ 2`) and truncation length `L > Q ^ (2 * m + 4)`,
`gsInitBasis h` is an `E[X]`-order basis whose multiplication tensor matches
`gsBuildInitTensor E L Q m`, has entry degree `≤ Q ^ (2 * m + 2)`, and has discriminant dividing
`(X ^ Q + X) ^ M` for some `M`.

## Main results

* `PaperLib.Computability.gsBuildInitTensor_spec`: inductive exactness, degree bounds, and
  discriminant divisibility for `gsBuildInitState` and `gsBuildInitTensor`.

## References

* Arnaldo Garcia and Henning Stichtenoth, *On the asymptotic behaviour of some towers of function
  fields over finite fields*, J. Number Theory 61 (1996), no. 2, 248–273,
  `doi:10.1006/jnth.1996.0147`.
* Ken W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar, *A
  low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
-/

public section

open Polynomial Matrix TauCeti PaperLib.FieldTheory PaperLib.PowerSeries PaperLib.RingTheory
open scoped IntermediateField BigOperators

namespace PaperLib.Computability

section InitialOrderSpec

private noncomputable def gsStepT1 {E : Type*} [CommRing E] {Q m : ℕ}
    (T₀ : Fin (Q ^ m) → Fin (Q ^ m) → Fin (Q ^ m) → E[X])
    (g₀ : Fin (Q ^ m) → E[X]) :
    Fin (Q ^ (m + 1)) → Fin (Q ^ (m + 1)) → Fin (Q ^ (m + 1)) → E[X] :=
  let hDm1 : Q * Q ^ m = Q ^ (m + 1) := (pow_succ' Q m).symm
  fun i j k =>
    gsStepTensor (Q := Q) T₀ (gsDenomP E Q m) g₀ (i.cast hDm1.symm) (j.cast hDm1.symm)
      (k.cast hDm1.symm)

private noncomputable def gsStepG1 {E : Type*} [CommRing E] {Q m : ℕ} (hDpos : 0 < Q ^ m)
    (h₀_c : Fin (Q ^ m) → E[X]) : Fin (Q ^ (m + 1)) → E[X] := fun k =>
  let qk := k.val / Q ^ m
  let γ : Fin (Q ^ m) := ⟨k.val % Q ^ m, Nat.mod_lt _ hDpos⟩
  if qk = 1 ∧ γ.val = 0 then gsDenomP E Q m * gsDenomE E Q m
  else if qk = 2 then -(h₀_c γ)
  else 0

private noncomputable def gsStepW1 {E : Type*} [CommRing E] {Q m : ℕ} (hDpos : 0 < Q ^ m)
    (h₀_c : Fin (Q ^ m) → E[X]) : Fin (Q ^ (m + 1)) → E[X] := fun k =>
  let qk := k.val / Q ^ m
  let γ : Fin (Q ^ m) := ⟨k.val % Q ^ m, Nat.mod_lt _ hDpos⟩
  if qk = Q - 1 then h₀_c γ
  else if qk = 0 then gsDenomP E Q m ^ (Q - 1) * h₀_c γ
  else 0

private noncomputable def gsStepMulT {E : Type*} [CommRing E] {D : ℕ}
    (T : Fin D → Fin D → Fin D → E[X]) (a b : Fin D → E[X]) : Fin D → E[X] :=
  fun k => ∑ i : Fin D, ∑ j : Fin D, a i * b j * T i j k

private noncomputable def gsStepPowT {E : Type*} [CommRing E] {D : ℕ}
    (T : Fin D → Fin D → Fin D → E[X]) (w : Fin D → E[X]) : ℕ → Fin D → E[X]
  | 0 => w
  | 1 => w
  | r + 1 => gsStepMulT T w (gsStepPowT T w r)

private noncomputable def gsStepH1 {E : Type*} [CommRing E] {Q m : ℕ} (hDpos : 0 < Q ^ m)
    (T₀ : Fin (Q ^ m) → Fin (Q ^ m) → Fin (Q ^ m) → E[X])
    (g₀ h₀_c : Fin (Q ^ m) → E[X]) : Fin (Q ^ (m + 1)) → E[X] :=
  let p := gsDenomP E Q m
  let e := gsDenomE E Q m
  let T₁ := gsStepT1 T₀ g₀
  let w₁ := gsStepW1 hDpos h₀_c
  fun k => (p ^ (Q - 1) * e) ^ (Q - 1) * w₁ k + gsStepPowT T₁ w₁ Q k

private theorem gsStep_arith_Q3 {Q : ℕ} (hQ : 4 ≤ Q) : (Q - 1) + Q * Q + 2 * Q ≤ Q ^ 3 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hQ
  have hsub : 4 + t - 1 = 3 + t := by omega
  rw [hsub]; nlinarith

private theorem gsStep_arith_Q4a {Q : ℕ} (hQ : 4 ≤ Q) : (Q - 1) * 2 + 1 + Q ^ 2 ≤ Q ^ 4 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hQ
  have hsub : 4 + t - 1 = 3 + t := by omega
  have h2 : (4 + t) ^ 2 = 16 + 8 * t + t ^ 2 := by ring
  have h4 : (4 + t) ^ 4 = ((4 + t) ^ 2) ^ 2 := by ring
  rw [hsub]; nlinarith

private theorem gsStep_arith_Q4b {Q : ℕ} (hQ : 4 ≤ Q) :
    Q * (1 + Q ^ 2) + (Q - 1) * Q ^ 2 ≤ Q ^ 4 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hQ
  have hsub : 4 + t - 1 = 3 + t := by omega
  have h2 : (4 + t) ^ 2 = 16 + 8 * t + t ^ 2 := by ring
  have h3 : (4 + t) ^ 3 = (4 + t) * (4 + t) ^ 2 := by ring
  have h4 : (4 + t) ^ 4 = (4 + t) * (4 + t) ^ 3 := by ring
  rw [hsub]; nlinarith

private theorem gsStep_deg_bounds {E : Type*} [Field E] {Q m : ℕ} (hQ : 4 ≤ Q)
    (hDpos : 0 < Q ^ m)
    {T₀ : Fin (Q ^ m) → Fin (Q ^ m) → Fin (Q ^ m) → E[X]}
    {g₀ h₀_c : Fin (Q ^ m) → E[X]}
    (hdegT₀ : ∀ i j k : Fin (Q ^ m), (T₀ i j k).natDegree ≤ Q ^ (2 * m + 2))
    (hdegg₀ : ∀ i : Fin (Q ^ m), (g₀ i).natDegree ≤ Q ^ (2 * m + 3))
    (hdegh₀ : ∀ i : Fin (Q ^ m), (h₀_c i).natDegree ≤ Q ^ (2 * m + 4)) :
    (∀ i j k : Fin (Q ^ (m + 1)), (gsStepT1 T₀ g₀ i j k).natDegree ≤ Q ^ (2 * (m + 1) + 2)) ∧
    (∀ k : Fin (Q ^ (m + 1)), (gsStepG1 hDpos h₀_c k).natDegree ≤ Q ^ (2 * (m + 1) + 3)) ∧
    (∀ k : Fin (Q ^ (m + 1)), (gsStepW1 hDpos h₀_c k).natDegree ≤
      Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ k : Fin (Q ^ (m + 1)),
      (gsStepPowT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c) r k).natDegree ≤
        r * (Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) + (r - 1) * Q ^ (2 * (m + 1) + 2)) ∧
    (∀ k : Fin (Q ^ (m + 1)),
      (gsStepH1 hDpos T₀ g₀ h₀_c k).natDegree ≤ Q ^ (2 * (m + 1) + 4)) := by
  let p := gsDenomP E Q m
  let e := gsDenomE E Q m
  obtain ⟨hdp, hde⟩ := natDegree_gsDenom_le (E := E) (Q := Q) (by omega) m
  have hdpQ : (p ^ (Q - 1)).natDegree ≤ Q ^ (2 * m + 2) :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hdp).trans
      (by
        rw [show Q ^ (2 * m + 2) = Q * Q ^ (2 * m + 1) from pow_succ' Q (2 * m + 1)]
        exact Nat.mul_le_mul_right _ (Nat.sub_le Q 1)))
  have hdegT₁ : ∀ i j k : Fin (Q ^ (m + 1)),
      (gsStepT1 T₀ g₀ i j k).natDegree ≤ Q ^ (2 * (m + 1) + 2) := by
    intro i j k
    dsimp only [gsStepT1]
    rw [gsStepTensor_apply_of_pos hDpos]
    dsimp only
    split_ifs
    · exact (hdegT₀ _ _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    · simp
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_neg]
      have h2 := hdegT₀ ⟨i.val % Q ^ m, Nat.mod_lt _ hDpos⟩ ⟨j.val % Q ^ m, Nat.mod_lt _ hDpos⟩
        ⟨k.val % Q ^ m, Nat.mod_lt _ hDpos⟩
      have hpow4 : Q ^ (2 * (m + 1) + 2) = Q ^ 2 * Q ^ (2 * m + 2) := by
        rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, pow_add]; ring
      have hQ2 : 2 ≤ Q ^ 2 := by nlinarith
      calc (p ^ (Q - 1)).natDegree + _ ≤ Q ^ (2 * m + 2) + Q ^ (2 * m + 2) := Nat.add_le_add hdpQ h2
        _ = 2 * Q ^ (2 * m + 2) := by ring
        _ ≤ Q ^ 2 * Q ^ (2 * m + 2) := Nat.mul_le_mul_right _ hQ2
        _ = Q ^ (2 * (m + 1) + 2) := hpow4.symm
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (p ^ (Q - 1)).natDegree ≤ (Q - 1) * Q ^ (2 * m + 1) :=
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdp)
      have hsum_deg : (∑ δ : Fin (Q ^ m), ∑ η : Fin (Q ^ m),
          g₀ δ * T₀ ⟨i.val % Q ^ m, Nat.mod_lt _ hDpos⟩ ⟨j.val % Q ^ m, Nat.mod_lt _ hDpos⟩ η *
            T₀ δ η ⟨k.val % Q ^ m, Nat.mod_lt _ hDpos⟩).natDegree ≤
          Q ^ (2 * m + 3) + 2 * Q ^ (2 * m + 2) := by
        set α : Fin (Q ^ m) := ⟨i.val % Q ^ m, Nat.mod_lt _ hDpos⟩
        set β : Fin (Q ^ m) := ⟨j.val % Q ^ m, Nat.mod_lt _ hDpos⟩
        set γ : Fin (Q ^ m) := ⟨k.val % Q ^ m, Nat.mod_lt _ hDpos⟩
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun δ _ =>
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun η _ => ?_
        have h1' := Polynomial.natDegree_mul_le (p := g₀ δ * T₀ α β η) (q := T₀ δ η γ)
        have h2' := Polynomial.natDegree_mul_le (p := g₀ δ) (q := T₀ α β η)
        have := hdegg₀ δ
        have := hdegT₀ α β η
        have := hdegT₀ δ η γ
        omega
      have hpow2 : Q ^ (2 * m + 2) = Q * Q ^ (2 * m + 1) := by rw [pow_succ']
      have hpow3 : Q ^ (2 * m + 3) = Q * Q * Q ^ (2 * m + 1) := by
        rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega, pow_add]; ring
      have hpow4 : Q ^ (2 * (m + 1) + 2) = Q ^ 3 * Q ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 2 = (2 * m + 1) + 3 by omega, pow_add]; ring
      calc _ ≤ (Q - 1) * Q ^ (2 * m + 1) + (Q ^ (2 * m + 3) + 2 * Q ^ (2 * m + 2)) :=
            Nat.add_le_add h1 hsum_deg
        _ = ((Q - 1) + Q * Q + 2 * Q) * Q ^ (2 * m + 1) := by rw [hpow3, hpow2]; ring
        _ ≤ Q ^ 3 * Q ^ (2 * m + 1) := Nat.mul_le_mul_right _ (gsStep_arith_Q3 hQ)
        _ = Q ^ (2 * (m + 1) + 2) := hpow4.symm
    · simp
  have hdegg₁ : ∀ k : Fin (Q ^ (m + 1)), (gsStepG1 hDpos h₀_c k).natDegree ≤
    Q ^ (2 * (m + 1) + 3) :=
    by
    intro k; dsimp only [gsStepG1]
    split_ifs
    · refine Polynomial.natDegree_mul_le.trans ?_
      have hpow : Q ^ (2 * (m + 1) + 3) = Q ^ 3 * Q ^ (2 * m + 2) := by
        rw [show 2 * (m + 1) + 3 = (2 * m + 2) + 3 by omega, pow_add]; ring
      have h1 : Q ^ (2 * m + 1) ≤ Q ^ (2 * m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hQ3 : 2 ≤ Q ^ 3 := le_trans (by omega : 2 ≤ Q) (le_self_pow₀ (by omega) (by omega))
      calc p.natDegree + e.natDegree ≤ Q ^ (2 * m + 1) + Q ^ (2 * m + 2) := Nat.add_le_add hdp hde
        _ ≤ 2 * Q ^ (2 * m + 2) := by omega
        _ ≤ Q ^ 3 * Q ^ (2 * m + 2) := Nat.mul_le_mul_right _ hQ3
        _ = Q ^ (2 * (m + 1) + 3) := hpow.symm
    · rw [Polynomial.natDegree_neg]
      exact (hdegh₀ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    · simp
  have hdegw₁ : ∀ k : Fin (Q ^ (m + 1)),
      (gsStepW1 hDpos h₀_c k).natDegree ≤ Q ^ (2 * m + 2) + Q ^ (2 * m + 4) := by
    intro k; dsimp only [gsStepW1]
    split_ifs
    · exact (hdegh₀ _).trans (Nat.le_add_left _ _)
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdpQ (hdegh₀ _))
    · simp
  have hdeg_powT₁ : ∀ r : ℕ, 1 ≤ r → ∀ k : Fin (Q ^ (m + 1)),
      (gsStepPowT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c) r k).natDegree ≤
        r * (Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) + (r - 1) * Q ^ (2 * (m + 1) + 2) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        intro k
        simpa [gsStepPowT] using hdegw₁ k
      | succ r =>
        intro k
        have hih := ih (by omega)
        change (gsStepMulT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c)
          (gsStepPowT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c) (r + 1)) k).natDegree ≤ _
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        have h1 := Polynomial.natDegree_mul_le
          (p := gsStepW1 hDpos h₀_c i * gsStepPowT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c) (r + 1) j)
          (q := gsStepT1 T₀ g₀ i j k)
        have h2 := Polynomial.natDegree_mul_le
          (p := gsStepW1 hDpos h₀_c i)
          (q := gsStepPowT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c) (r + 1) j)
        have hw := hdegw₁ i
        have hp' := hih j
        have hT := hdegT₁ i j k
        have heq : (r + 1 + 1) * (Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) +
            (r + 1) * Q ^ (2 * (m + 1) + 2) =
            (Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) +
              ((r + 1) * (Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) +
                r * Q ^ (2 * (m + 1) + 2)) + Q ^ (2 * (m + 1) + 2) := by ring
        simp only [Nat.add_sub_cancel] at hp' ⊢
        omega
  have hdegh₁ : ∀ k : Fin (Q ^ (m + 1)),
      (gsStepH1 hDpos T₀ g₀ h₀_c k).natDegree ≤ Q ^ (2 * (m + 1) + 4) := by
    intro k
    have hpow4 : Q ^ (2 * m + 4) = Q ^ 2 * Q ^ (2 * m + 2) := by
      rw [show 2 * m + 4 = (2 * m + 2) + 2 by omega, pow_add]; ring
    have hpow4' : Q ^ (2 * (m + 1) + 2) = Q ^ 2 * Q ^ (2 * m + 2) := by
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, pow_add]; ring
    have hpow6 : Q ^ (2 * (m + 1) + 4) = Q ^ 4 * Q ^ (2 * m + 2) := by
      rw [show 2 * (m + 1) + 4 = (2 * m + 2) + 4 by omega, pow_add]; ring
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      have hc1 : ((p ^ (Q - 1) * e) ^ (Q - 1)).natDegree ≤
          (Q - 1) * (Q ^ (2 * m + 2) + Q ^ (2 * m + 2)) :=
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
          (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdpQ hde)))
      have hw := hdegw₁ k
      calc _ ≤ (Q - 1) * (Q ^ (2 * m + 2) + Q ^ (2 * m + 2)) +
            (Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) := Nat.add_le_add hc1 hw
        _ = ((Q - 1) * 2 + 1 + Q ^ 2) * Q ^ (2 * m + 2) := by rw [hpow4]; ring
        _ ≤ Q ^ 4 * Q ^ (2 * m + 2) := Nat.mul_le_mul_right _ (gsStep_arith_Q4a hQ)
        _ = Q ^ (2 * (m + 1) + 4) := hpow6.symm
    · refine (hdeg_powT₁ Q (by omega) k).trans ?_
      calc _ = (Q * (1 + Q ^ 2) + (Q - 1) * Q ^ 2) * Q ^ (2 * m + 2) := by
            rw [hpow4, hpow4']; ring
        _ ≤ Q ^ 4 * Q ^ (2 * m + 2) := Nat.mul_le_mul_right _ (gsStep_arith_Q4b hQ)
        _ = Q ^ (2 * (m + 1) + 4) := hpow6.symm
  exact ⟨hdegT₁, hdegg₁, hdegw₁, hdeg_powT₁, hdegh₁⟩

private theorem gsBuildInitTensor_spec_zero {E K : Type*} [Field E] [Fintype E] [Field K]
    [Algebra E K] {Q L : ℕ} (hQ : 4 ≤ Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin 1 → K} (h : IsGSTower E Q 0 x) (hL : Q ^ (2 * 0 + 4) < L) :
    let _ := gsRatFuncAlgebra h
    let _ := gsPolyAlgebra h
    let D := Q ^ 0
    let st := gsBuildInitState E L Q 0
    ∃ (T : Fin D → Fin D → Fin D → E[X]) (g h_c : Fin D → E[X]),
      IsOrderBasis (E := E) (gsInitBasis h) T ∧
      (∃ M : ℕ, discPoly T ∣ (X ^ Q + X) ^ M) ∧
      (∀ i j k : Fin D, (T i j k).natDegree ≤ Q ^ (2 * 0 + 2)) ∧
      (∀ i : Fin D, (g i).natDegree ≤ Q ^ (2 * 0 + 3)) ∧
      (∀ i : Fin D, (h_c i).natDegree ≤ Q ^ (2 * 0 + 4)) ∧
      (∑ i : Fin D, algebraMap E[X] K (g i) * gsInitBasis h i =
        algebraMap E[X] K (gsDenomP E Q 0) *
          (x (Fin.last 0) ^ Q / (x (Fin.last 0) ^ (Q - 1) + 1))) ∧
      (∑ i : Fin D, algebraMap E[X] K (h_c i) * gsInitBasis h i =
        algebraMap E[X] K (gsDenomE E Q 0) *
          ((x (Fin.last 0) ^ (Q - 1) + 1) / x (Fin.last 0) ^ Q)) ∧
      (st.1.length = D ∧ ∀ i j k : Fin D,
        listToPoly (((st.1.getD i.val []).getD j.val []).getD k.val []) = T i j k) ∧
      (st.2.1.length = D ∧ ∀ i : Fin D, listToPoly (st.2.1.getD i.val []) = g i) ∧
      (st.2.2.length = D ∧ ∀ i : Fin D, listToPoly (st.2.2.getD i.val []) = h_c i) := by
  let _ := gsRatFuncAlgebra h
  let _ := gsPolyAlgebra h
  have ⟨_, _, _⟩ := gsIsScalarTower_poly_ratFunc h
  have ⟨hfd, hfin, _⟩ := gsTower_finiteDimensional_and_separable (by omega) hcard h
  have hQ1 : 1 < Q := by omega
  have hL4 : Q ^ 4 < L := by simpa using hL
  have hQL : Q < L := lt_of_le_of_lt (le_self_pow₀ (by omega) (by omega)) hL4
  let T0 : Fin (Q ^ 0) → Fin (Q ^ 0) → Fin (Q ^ 0) → E[X] := fun _ _ _ => 1
  let g0 : Fin (Q ^ 0) → E[X] := fun _ => X ^ Q
  let h0 : Fin (Q ^ 0) → E[X] := fun _ => X ^ (Q - 1) + 1
  have hv0 : gsInitBasis h = fun _ => (1 : K) := funext (gsInitBasis_zero h)
  have hli0 : LinearIndependent (RatFunc E) (gsInitBasis h) := by
    rw [hv0]
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have hsum : (∑ j : Fin (Q ^ 0), c j • (1 : K)) = algebraMap (RatFunc E) K (c 0) := by
      change (∑ j : Fin 1, c j • (1 : K)) = _
      rw [Fin.sum_univ_one, Algebra.smul_def, mul_one]; rfl
    rw [hsum] at hc
    have hc0 : c 0 = 0 := (algebraMap (RatFunc E) K).injective (hc.trans (map_zero _).symm)
    have hi0 : i = 0 := Fin.ext (by
      have hlt : i.val < 1 := by simpa [pow_zero] using i.isLt
      simp only [Fin.val_zero]
      omega)
    rwa [hi0]
  have hsp0 : Submodule.span (RatFunc E) (Set.range (gsInitBasis h)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli0, Fintype.card_fin, hfin, pow_zero]
  have hbas0 : IsOrderBasis (E := E) (gsInitBasis h) T0 :=
    ⟨hli0, hsp0, fun _ => by rw [hv0]; exact one_mem _, fun _ _ => by
      rw [hv0]
      change (1 : K) * 1 = ∑ k : Fin 1, algebraMap E[X] K 1 * 1
      rw [Fin.sum_univ_one, map_one, one_mul],
      by rw [hv0]; exact Submodule.subset_span ⟨0, rfl⟩⟩
  have hdisc0 : discPoly T0 = 1 := by
    rw [discPoly_eq_det]
    change (Matrix.of (gramPoly (D := 1) T0)).det = 1
    simp [gramPoly_eq_sum, tracePoly_eq_sum, T0]
  have halgX : algebraMap E[X] K X = x 0 := by
    rw [gsPolyAlgebra_algebraMap h X, gsPolyAlgHom_X h]
  refine ⟨T0, g0, h0, hbas0, ⟨0, by rw [hdisc0, pow_zero]⟩,
    fun _ _ _ => by simp [T0],
    fun _ => by
      simp only [g0, Polynomial.natDegree_X_pow]
      exact le_self_pow₀ (by omega) (by omega),
    fun _ => by
      simp only [h0]
      have h1 : (X ^ (Q - 1) + (1 : E[X])).natDegree ≤ Q - 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      have h2 : Q ≤ Q ^ 4 := le_self_pow₀ (by omega) (by omega)
      have h3 : Q ^ (2 * 0 + 4) = Q ^ 4 := rfl
      omega,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv0]
    change (∑ i : Fin 1, algebraMap E[X] K (g0 i) * 1) = _
    rw [Fin.sum_univ_one, mul_one, gsDenomP_zero]
    dsimp only [g0]
    have hs0 : x 0 ^ (Q - 1) + 1 ≠ 0 := h.s_ne_zero hQ1 0
    rw [show Fin.last 0 = 0 from rfl, map_add, map_pow, map_pow, map_one, halgX,
      mul_div_cancel₀ _ hs0]
  · rw [hv0]
    change (∑ i : Fin 1, algebraMap E[X] K (h0 i) * 1) = _
    rw [Fin.sum_univ_one, mul_one, gsDenomE_zero]
    dsimp only [h0]
    have hx0 : x 0 ^ Q ≠ 0 := pow_ne_zero Q (h.coord_ne_zero hQ1 0)
    rw [show Fin.last 0 = 0 from rfl, map_add, map_pow, map_pow, map_one, halgX,
      mul_div_cancel₀ _ hx0]
  · refine ⟨rfl, fun i j k => ?_⟩
    have hi : i.val = 0 := by have hlt : i.val < 1 := by simpa [pow_zero] using i.isLt
                              omega
    have hj : j.val = 0 := by have hlt : j.val < 1 := by simpa [pow_zero] using j.isLt
                              omega
    have hk : k.val = 0 := by have hlt : k.val < 1 := by simpa [pow_zero] using k.isLt
                              omega
    rw [hi, hj, hk]
    ext d
    rw [coeff_listToPoly, show (((gsBuildInitState E L Q 0).1.getD 0 []).getD 0 []).getD 0 [] =
        psOne L from rfl, getD_psOne]
    simp only [T0, Polynomial.coeff_one]
    by_cases hd0 : d = 0
    · subst hd0; simp [show 0 < L by omega]
    · simp [hd0]
  · refine ⟨rfl, fun i => ?_⟩
    have hi : i.val = 0 := by have hlt : i.val < 1 := by simpa [pow_zero] using i.isLt
                              omega
    rw [hi]
    exact listToPoly_polyMonomial hQL
  · refine ⟨rfl, fun i => ?_⟩
    have hi : i.val = 0 := by have hlt : i.val < 1 := by simpa [pow_zero] using i.isLt
                              omega
    rw [hi]
    ext d
    dsimp only [h0]
    rw [coeff_listToPoly, show (gsBuildInitState E L Q 0).2.2.getD 0 [] =
        polyAdd L (polyMonomial E L (Q - 1)) (psOne L) from rfl, getD_polyAdd,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases hd : d < L
    · rw [ite_eq_left hd, getD_psOne, getD_polyMonomial, ite_eq_left hd, ite_eq_left hd]
    · rw [ite_eq_right hd]
      have h1 : d ≠ Q - 1 := by omega
      have h2 : d ≠ 0 := by omega
      simp [h1, h2]

private theorem gsInitBasis_at_zero {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q : ℕ} (hQ : 0 < Q) :
    ∀ {m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x),
      gsInitBasis h ⟨0, pow_pos hQ m⟩ = 1
  | 0, _, h => gsInitBasis_zero h _
  | m + 1, _, h => by
    rw [gsInitBasis_succ hQ h]
    have hih := gsInitBasis_at_zero hQ
      (h.isGSTower_prefix ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)
    simp only [Nat.zero_div, pow_zero, one_mul, Nat.zero_mod]
    rw [hih, map_one]

private theorem getD_map_range {α : Type*} (n k : ℕ) (f : ℕ → α) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem gsInitStep_alg_eqs {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} (hQ : 4 ≤ Q) (hDpos : 0 < Q ^ m)
    {x : Fin (m + 2) → K} (h : IsGSTower E Q (m + 1) x)
    {T₀ : Fin (Q ^ m) → Fin (Q ^ m) → Fin (Q ^ m) → E[X]}
    {g₀ h₀_c : Fin (Q ^ m) → E[X]}
    (hbas₁ : let _ := gsRatFuncAlgebra h; let _ := gsPolyAlgebra h
      IsOrderBasis (E := E) (gsInitBasis h) (gsStepT1 T₀ g₀))
    (hh₀_eq : let km : Fin (m + 2) := ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
      let h₀ := h.isGSTower_prefix km
      let _ := gsPolyAlgebra h₀
      ∑ i : Fin (Q ^ m), algebraMap E[X] (h.level km) (h₀_c i) * gsInitBasis h₀ i =
        algebraMap E[X] (h.level km) (gsDenomE E Q m) *
          (((h.prefixCoord km) (Fin.last m) ^ (Q - 1) + 1) / (h.prefixCoord km) (Fin.last m) ^ Q))
    (htow_poly : let km : Fin (m + 2) := ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
      let _ := gsPolyAlgebra h
      let _ := gsPolyAlgebra (h.isGSTower_prefix km)
      IsScalarTower E[X] (h.level km) K) :
    let _ := gsPolyAlgebra h
    (∑ k : Fin (Q ^ (m + 1)), algebraMap E[X] K (gsStepG1 hDpos h₀_c k) * gsInitBasis h k =
      algebraMap E[X] K (gsDenomP E Q (m + 1)) *
        (x (Fin.last (m + 1)) ^ Q / (x (Fin.last (m + 1)) ^ (Q - 1) + 1))) ∧
    (∑ k : Fin (Q ^ (m + 1)), algebraMap E[X] K (gsStepH1 hDpos T₀ g₀ h₀_c k) * gsInitBasis h k =
      algebraMap E[X] K (gsDenomE E Q (m + 1)) *
        ((x (Fin.last (m + 1)) ^ (Q - 1) + 1) / x (Fin.last (m + 1)) ^ Q)) := by
  let _ := gsRatFuncAlgebra h
  let _ := gsPolyAlgebra h
  have hQ1 : 1 < Q := by omega
  let km : Fin (m + 2) := ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
  let K₀ := h.level km
  let x₀ : Fin (m + 1) → K₀ := h.prefixCoord km
  have h₀ : IsGSTower E Q m x₀ := h.isGSTower_prefix km
  let _ : Algebra E[X] K₀ := gsPolyAlgebra h₀
  let p := gsDenomP E Q m
  let e := gsDenomE E Q m
  let u : K := algebraMap E[X] K p * x (Fin.last (m + 1))
  have hxm1_ne : x (Fin.last (m + 1)) ≠ 0 := h.coord_ne_zero hQ1 (Fin.last (m + 1))
  have hsm1_ne : x (Fin.last (m + 1)) ^ (Q - 1) + 1 ≠ 0 := h.s_ne_zero hQ1 (Fin.last (m + 1))
  have hxm_ne : x (Fin.last m).castSucc ≠ 0 := h.coord_ne_zero hQ1 (Fin.last m).castSucc
  have hsm_ne : x (Fin.last m).castSucc ^ (Q - 1) + 1 ≠ 0 := h.s_ne_zero hQ1 (Fin.last m).castSucc
  have hstep_m : x (Fin.last (m + 1)) ^ Q + x (Fin.last (m + 1)) =
      x (Fin.last m).castSucc ^ Q / (x (Fin.last m).castSucc ^ (Q - 1) + 1) := by
    simpa [Fin.succ_last] using h.equation (Fin.last m)
  let γ_m : K := x (Fin.last m).castSucc ^ Q / (x (Fin.last m).castSucc ^ (Q - 1) + 1)
  have hγ_ne : γ_m ≠ 0 := div_ne_zero (pow_ne_zero Q hxm_ne) hsm_ne
  have hh₀K : ∑ γ : Fin (Q ^ m), algebraMap E[X] K (h₀_c γ) * algebraMap K₀ K (gsInitBasis h₀ γ) =
      algebraMap E[X] K e * γ_m⁻¹ := by
    have h1 := congrArg (algebraMap K₀ K) hh₀_eq
    rw [map_sum, map_mul, map_div₀, map_add, map_pow, map_pow, map_one,
      ← IsScalarTower.algebraMap_apply E[X] K₀ K] at h1
    rw [show γ_m⁻¹ = (x (Fin.last m).castSucc ^ (Q - 1) + 1) / x (Fin.last m).castSucc ^ Q by
      simp [γ_m, inv_div]]
    calc ∑ γ : Fin (Q ^ m), algebraMap E[X] K (h₀_c γ) * algebraMap K₀ K (gsInitBasis h₀ γ)
        = ∑ γ : Fin (Q ^ m),
            algebraMap K₀ K (algebraMap E[X] K₀ (h₀_c γ) * gsInitBasis h₀ γ) :=
          Finset.sum_congr rfl fun γ _ => by
            rw [map_mul, ← IsScalarTower.algebraMap_apply E[X] K₀ K]
      _ = _ := h1
  let eQ : Fin (Q ^ (m + 1)) ≃ Fin Q × Fin (Q ^ m) :=
    { toFun := fun k => (⟨k.val / Q ^ m, Nat.div_lt_of_lt_mul (by
          rw [mul_comm]; simpa [pow_succ'] using k.isLt)⟩,
        ⟨k.val % Q ^ m, Nat.mod_lt _ hDpos⟩)
      invFun := fun qγ => ⟨qγ.1.val * Q ^ m + qγ.2.val, by
        have h1 := qγ.1.isLt; have h2 := qγ.2.isLt
        calc qγ.1.val * Q ^ m + qγ.2.val < (qγ.1.val + 1) * Q ^ m := by nlinarith
          _ ≤ Q * Q ^ m := Nat.mul_le_mul_right _ h1
          _ = Q ^ (m + 1) := (pow_succ' Q m).symm⟩
      left_inv := fun k => Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])
      right_inv := fun ⟨q, γ⟩ => by
        ext
        · dsimp; rw [mul_comm q.val, Nat.mul_add_div hDpos, Nat.div_eq_of_lt γ.isLt, add_zero]
        · dsimp; rw [mul_comm q.val, Nat.mul_add_mod, Nat.mod_eq_of_lt γ.isLt] }
  have hv_eQ : ∀ q : Fin Q, ∀ γ : Fin (Q ^ m),
      gsInitBasis h (eQ.symm (q, γ)) = u ^ q.val * algebraMap K₀ K (gsInitBasis h₀ γ) := by
    intro q γ
    have h1 := gsInitBasis_succ (by omega : 0 < Q) h (eQ.symm (q, γ))
    dsimp only at h1
    have hdiv : (eQ.symm (q, γ)).val / Q ^ m = q.val :=
      congrArg Fin.val (congrArg Prod.fst (eQ.apply_symm_apply (q, γ)))
    have hmod : (⟨(eQ.symm (q, γ)).val % Q ^ m, Nat.mod_lt _ hDpos⟩ : Fin (Q ^ m)) = γ :=
      congrArg Prod.snd (eQ.apply_symm_apply (q, γ))
    rw [h1, hdiv, hmod, show aeval (x 0) p = algebraMap E[X] K p by
      rw [gsPolyAlgebra_algebraMap h p, gsPolyAlgHom_eq_aeval h p]]
  have hv_zero_base : gsInitBasis h₀ ⟨0, hDpos⟩ = 1 := gsInitBasis_at_zero (by omega) h₀
  have hQ1_eq : Q = (Q - 1) + 1 := by omega
  have hxQ : x (Fin.last (m + 1)) ^ Q = x (Fin.last (m + 1)) ^ (Q - 1) * x (Fin.last (m + 1)) := by
    rw [← pow_succ, ← hQ1_eq]
  have hg₁_eq : ∑ k : Fin (Q ^ (m + 1)), algebraMap E[X] K (gsStepG1 hDpos h₀_c k) *
      gsInitBasis h k =
      algebraMap E[X] K (gsDenomP E Q (m + 1)) *
        (x (Fin.last (m + 1)) ^ Q / (x (Fin.last (m + 1)) ^ (Q - 1) + 1)) := by
    have hsum : ∑ k : Fin (Q ^ (m + 1)), algebraMap E[X] K (gsStepG1 hDpos h₀_c k) *
        gsInitBasis h k =
        algebraMap E[X] K (p * e) * u -
          u ^ 2 * ∑ γ : Fin (Q ^ m), algebraMap E[X] K (h₀_c γ) *
            algebraMap K₀ K (gsInitBasis h₀ γ) := by
      rw [← Fintype.sum_equiv eQ.symm (fun qγ =>
        algebraMap E[X] K (gsStepG1 hDpos h₀_c (eQ.symm qγ)) * gsInitBasis h (eQ.symm qγ)) _
        (fun _ => rfl), Fintype.sum_prod_type]
      have hq_val : ∀ q : Fin Q, ∑ γ : Fin (Q ^ m),
          algebraMap E[X] K (gsStepG1 hDpos h₀_c (eQ.symm (q, γ))) *
            gsInitBasis h (eQ.symm (q, γ)) =
          if q.val = 1 then algebraMap E[X] K (p * e) * u
          else if q.val = 2 then -(u ^ 2 * ∑ γ : Fin (Q ^ m),
            algebraMap E[X] K (h₀_c γ) * algebraMap K₀ K (gsInitBasis h₀ γ))
          else 0 := by
        intro q
        have hg1_at : ∀ γ : Fin (Q ^ m), gsStepG1 hDpos h₀_c (eQ.symm (q, γ)) =
            if q.val = 1 ∧ γ.val = 0 then p * e else if q.val = 2 then -(h₀_c γ) else 0 := by
          intro γ
          have hdiv : (eQ.symm (q, γ)).val / Q ^ m = q.val :=
            congrArg Fin.val (congrArg Prod.fst (eQ.apply_symm_apply (q, γ)))
          have hmod : (⟨(eQ.symm (q, γ)).val % Q ^ m, Nat.mod_lt _ hDpos⟩ : Fin (Q ^ m)) = γ :=
            congrArg Prod.snd (eQ.apply_symm_apply (q, γ))
          have hmod_val : (eQ.symm (q, γ)).val % Q ^ m = γ.val := congrArg Fin.val hmod
          simp only [gsStepG1, hdiv, hmod_val, p, e]
        by_cases hq1 : q.val = 1
        · rw [ite_eq_left hq1, Finset.sum_eq_single (⟨0, hDpos⟩ : Fin (Q ^ m))]
          · rw [hg1_at, ite_eq_left ⟨hq1, rfl⟩, hv_eQ, hq1, pow_one, hv_zero_base, map_one,
              mul_one]
          · intro γ _ hne
            have hne0 : γ.val ≠ 0 := fun h0 => hne (Fin.ext h0)
            rw [hg1_at, ite_eq_right (by omega), ite_eq_right (by omega), map_zero, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · by_cases hq2 : q.val = 2
          · rw [ite_eq_right hq1, ite_eq_left hq2, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [hg1_at, ite_eq_right (by omega), ite_eq_left hq2, hv_eQ, hq2, map_neg]; ring
          · rw [ite_eq_right hq1, ite_eq_right hq2]
            refine Finset.sum_eq_zero fun γ _ => ?_
            rw [hg1_at, ite_eq_right (by omega), ite_eq_right hq2, map_zero, zero_mul]
      simp_rw [hq_val]
      have h12 : (⟨1, by omega⟩ : Fin Q) ≠ ⟨2, by omega⟩ := by
        intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega
      rw [← Finset.sum_subset (show ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin Q)) ⊆ Finset.univ
          from Finset.subset_univ _), Finset.sum_pair h12]
      · simp [sub_eq_add_neg]
      · intro q _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have h1 : q.val ≠ 1 := fun h => hnot.1 (Fin.ext h)
        have h2 : q.val ≠ 2 := fun h => hnot.2 (Fin.ext h)
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [hsum, hh₀K, gsDenomP_succ]
    simp only [map_mul, map_pow]
    have hγ_next : x (Fin.last (m + 1)) ^ Q / (x (Fin.last (m + 1)) ^ (Q - 1) + 1) =
        x (Fin.last (m + 1)) - x (Fin.last (m + 1)) ^ 2 * γ_m⁻¹ := by
      field_simp [hsm1_ne, hγ_ne]
      linear_combination (γ_m - x (Fin.last (m + 1))) * hxQ + x (Fin.last (m + 1)) * hstep_m
    rw [hγ_next]
    dsimp only [u, p, e]
    ring
  have hw₁_eq : ∑ k : Fin (Q ^ (m + 1)), algebraMap E[X] K (gsStepW1 hDpos h₀_c k) *
      gsInitBasis h k =
      algebraMap E[X] K (p ^ (Q - 1) * e) * (x (Fin.last (m + 1)))⁻¹ := by
    have hsum : ∑ k : Fin (Q ^ (m + 1)), algebraMap E[X] K (gsStepW1 hDpos h₀_c k) *
        gsInitBasis h k =
        (u ^ (Q - 1) + algebraMap E[X] K (p ^ (Q - 1))) *
          ∑ γ : Fin (Q ^ m), algebraMap E[X] K (h₀_c γ) *
            algebraMap K₀ K (gsInitBasis h₀ γ) := by
      rw [← Fintype.sum_equiv eQ.symm (fun qγ =>
        algebraMap E[X] K (gsStepW1 hDpos h₀_c (eQ.symm qγ)) * gsInitBasis h (eQ.symm qγ)) _
        (fun _ => rfl), Fintype.sum_prod_type]
      have hq_val : ∀ q : Fin Q, ∑ γ : Fin (Q ^ m),
          algebraMap E[X] K (gsStepW1 hDpos h₀_c (eQ.symm (q, γ))) *
            gsInitBasis h (eQ.symm (q, γ)) =
          if q.val = Q - 1 then u ^ (Q - 1) * ∑ γ : Fin (Q ^ m),
            algebraMap E[X] K (h₀_c γ) * algebraMap K₀ K (gsInitBasis h₀ γ)
          else if q.val = 0 then algebraMap E[X] K (p ^ (Q - 1)) * ∑ γ : Fin (Q ^ m),
            algebraMap E[X] K (h₀_c γ) * algebraMap K₀ K (gsInitBasis h₀ γ)
          else 0 := by
        intro q
        have hw1_at : ∀ γ : Fin (Q ^ m), gsStepW1 hDpos h₀_c (eQ.symm (q, γ)) =
            if q.val = Q - 1 then h₀_c γ else if q.val = 0 then p ^ (Q - 1) * h₀_c γ else 0 := by
          intro γ
          have hdiv : (eQ.symm (q, γ)).val / Q ^ m = q.val :=
            congrArg Fin.val (congrArg Prod.fst (eQ.apply_symm_apply (q, γ)))
          have hmod : (⟨(eQ.symm (q, γ)).val % Q ^ m, Nat.mod_lt _ hDpos⟩ : Fin (Q ^ m)) = γ :=
            congrArg Prod.snd (eQ.apply_symm_apply (q, γ))
          simp only [gsStepW1, hdiv, hmod, p]
        by_cases hqQ : q.val = Q - 1
        · rw [ite_eq_left hqQ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [hw1_at, ite_eq_left hqQ, hv_eQ, hqQ]; ring
        · by_cases hq0 : q.val = 0
          · rw [ite_eq_right hqQ, ite_eq_left hq0, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [hw1_at, ite_eq_right hqQ, ite_eq_left hq0, hv_eQ, hq0, pow_zero, one_mul,
              map_mul]; ring
          · rw [ite_eq_right hqQ, ite_eq_right hq0]
            refine Finset.sum_eq_zero fun γ _ => ?_
            rw [hw1_at, ite_eq_right hqQ, ite_eq_right hq0, map_zero, zero_mul]
      simp_rw [hq_val]
      have hne_Q0 : (⟨Q - 1, by omega⟩ : Fin Q) ≠ ⟨0, by omega⟩ := by
        intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega
      rw [← Finset.sum_subset (show ({⟨Q - 1, by omega⟩, ⟨0, by omega⟩} : Finset (Fin Q)) ⊆
          Finset.univ from Finset.subset_univ _), Finset.sum_pair hne_Q0]
      · simp [add_mul, show 0 ≠ Q - 1 by omega]
      · intro q _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have h1 : q.val ≠ Q - 1 := fun h => hnot.1 (Fin.ext h)
        have h2 : q.val ≠ 0 := fun h => hnot.2 (Fin.ext h)
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [hsum, hh₀K, map_mul]
    have hxinv : (x (Fin.last (m + 1)))⁻¹ = (x (Fin.last (m + 1)) ^ (Q - 1) + 1) * γ_m⁻¹ := by
      field_simp [hxm1_ne, hγ_ne]
      rw [mul_add, mul_one, mul_comm (x _), ← hxQ]
      exact hstep_m.symm
    rw [hxinv]
    dsimp only [u]
    rw [mul_pow, map_pow]
    ring
  have hpowT₁_eval : ∀ r : ℕ, 1 ≤ r →
      ∑ k : Fin (Q ^ (m + 1)),
          algebraMap E[X] K (gsStepPowT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c) r k) *
            gsInitBasis h k =
        (∑ k : Fin (Q ^ (m +
          1)), algebraMap E[X] K (gsStepW1 hDpos h₀_c k) * gsInitBasis h k) ^ r :=
    by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => simp [gsStepPowT]
      | succ r =>
        have hih := ih (by omega)
        conv_rhs => rw [pow_succ']
        rw [← hih]
        exact (mul_sum_poly hbas₁ (gsStepW1 hDpos h₀_c)
          (gsStepPowT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c) (r + 1))).symm
  have hh₁_eq : ∑ k : Fin (Q ^ (m + 1)), algebraMap E[X] K (gsStepH1 hDpos T₀ g₀ h₀_c k) *
      gsInitBasis h k =
      algebraMap E[X] K (gsDenomE E Q (m + 1)) *
        ((x (Fin.last (m + 1)) ^ (Q - 1) + 1) / x (Fin.last (m + 1)) ^ Q) := by
    simp only [gsStepH1, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum, hpowT₁_eval Q (by omega), hw₁_eq, gsDenomE_succ]
    have hpe1 : algebraMap E[X] K ((p ^ (Q - 1) * e) ^ (Q - 1)) *
        (algebraMap E[X] K (p ^ (Q - 1)) * algebraMap E[X] K e) =
        algebraMap E[X] K ((p ^ (Q - 1) * e) ^ Q) := by
      rw [← map_mul, ← map_mul, ← pow_succ, ← hQ1_eq]
    have hpe2 : (algebraMap E[X] K (p ^ (Q - 1)) * algebraMap E[X] K e) ^ Q =
        algebraMap E[X] K ((p ^ (Q - 1) * e) ^ Q) := by
      rw [← map_mul, ← map_pow]
    have hγinv : (x (Fin.last (m + 1)) ^ (Q - 1) + 1) / x (Fin.last (m + 1)) ^ Q =
        (x (Fin.last (m + 1)))⁻¹ + ((x (Fin.last (m + 1)))⁻¹) ^ Q := by
      rw [inv_pow]
      field_simp [hxm1_ne]
      rw [hxQ]; ring
    rw [hγinv, mul_add]
    dsimp only [p, e] at hpe1 hpe2 ⊢
    rw [← mul_assoc (algebraMap E[X] K (gsDenomP E Q m ^ (Q - 1))),
      ← mul_assoc (algebraMap E[X] K ((gsDenomP E Q m ^ (Q - 1) * gsDenomE E Q m) ^ (Q - 1))),
      hpe1]
    congr 1
    rw [mul_pow, hpe2]
  exact ⟨hg₁_eq, hh₁_eq⟩

private theorem gsInitStep_list_eqs {E : Type*} [Field E] {Q m L : ℕ} (hQ : 4 ≤ Q)
    (hDpos : 0 < Q ^ m) (hL : Q ^ (2 * (m + 1) + 4) < L)
    {T₀ : Fin (Q ^ m) → Fin (Q ^ m) → Fin (Q ^ m) → E[X]}
    {g₀ h₀_c : Fin (Q ^ m) → E[X]}
    (hdegT₀ : ∀ i j k : Fin (Q ^ m), (T₀ i j k).natDegree ≤ Q ^ (2 * m + 2))
    (hdegg₀ : ∀ i : Fin (Q ^ m), (g₀ i).natDegree ≤ Q ^ (2 * m + 3))
    (hdegh₀ : ∀ i : Fin (Q ^ m), (h₀_c i).natDegree ≤ Q ^ (2 * m + 4))
    (hTL₀_len : (gsBuildInitState E L Q m).1.length = Q ^ m)
    (hTL₀_eq : ∀ i j k : Fin (Q ^ m),
      listToPoly ((((gsBuildInitState E L Q m).1.getD i.val []).getD j.val []).getD k.val []) =
        T₀ i j k)
    (hgL₀_eq : ∀ i : Fin (Q ^ m),
      listToPoly ((gsBuildInitState E L Q m).2.1.getD i.val []) = g₀ i)
    (hhL₀_eq : ∀ i : Fin (Q ^ m),
      listToPoly ((gsBuildInitState E L Q m).2.2.getD i.val []) = h₀_c i) :
    ((gsBuildInitState E L Q (m + 1)).1.length = Q ^ (m + 1) ∧
      ∀ i j k : Fin (Q ^ (m + 1)),
        listToPoly ((((gsBuildInitState E L Q (m + 1)).1.getD i.val []).getD j.val []).getD
          k.val []) = gsStepT1 T₀ g₀ i j k) ∧
    ((gsBuildInitState E L Q (m + 1)).2.1.length = Q ^ (m + 1) ∧
      ∀ k : Fin (Q ^ (m + 1)),
        listToPoly ((gsBuildInitState E L Q (m + 1)).2.1.getD k.val []) = gsStepG1 hDpos h₀_c k) ∧
    ((gsBuildInitState E L Q (m + 1)).2.2.length = Q ^ (m + 1) ∧
      ∀ k : Fin (Q ^ (m + 1)),
        listToPoly ((gsBuildInitState E L Q (m + 1)).2.2.getD k.val []) =
          gsStepH1 hDpos T₀ g₀ h₀_c k) := by
  let p := gsDenomP E Q m
  let e := gsDenomE E Q m
  obtain ⟨hdp, hde⟩ := natDegree_gsDenom_le (E := E) (Q := Q) (by omega) m
  have hde' : e.natDegree ≤ Q ^ (2 * m + 2) := hde
  have hQ4_ge2 : 2 ≤ Q ^ 4 := le_trans (by omega : 2 ≤ Q) (le_self_pow₀ (by omega) (by omega))
  have hdpQ : (p ^ (Q - 1)).natDegree ≤ Q ^ (2 * m + 2) :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hdp).trans
      (by
        rw [show Q ^ (2 * m + 2) = Q * Q ^ (2 * m + 1) from pow_succ' Q (2 * m + 1)]
        exact Nat.mul_le_mul_right _ (Nat.sub_le Q 1)))
  obtain ⟨hdegT₁, _, hdegw₁, hdeg_powT₁, _⟩ :=
    gsStep_deg_bounds hQ hDpos hdegT₀ hdegg₀ hdegh₀
  have hL_prev : Q ^ (2 * m + 4) < L :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hL
  have hL_den : Q ^ (2 * m + 2) < L :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hL
  obtain ⟨_, hden⟩ := gsDenomList_spec (E := E) (Q := Q) (by omega) m hL_den
  obtain ⟨_, _, hpL_eq, heL_eq⟩ := hden m le_rfl
  set peL := (gsDenomList E L Q m).getD m ([], [])
  set prevSt := gsBuildInitState E L Q m
  have hst_eq : gsBuildInitState E L Q (m + 1) =
      gsInitOrderStep L Q peL.1 peL.2 prevSt.1 prevSt.2.1 prevSt.2.2 := rfl
  have hD_len : prevSt.1.length = Q ^ m := hTL₀_len
  have hD'_eq : Q * prevSt.1.length = Q ^ (m + 1) := by rw [hD_len, pow_succ']
  have hrep0 : listToPoly (List.replicate L (0 : E)) = 0 := by
    ext d; rw [coeff_listToPoly]; simp [List.getD_eq_getElem?_getD]
  have hpow4 : Q ^ (2 * m + 4) = Q ^ 2 * Q ^ (2 * m + 2) := by
    rw [show 2 * m + 4 = (2 * m + 2) + 2 by omega, pow_add]; ring
  have hpow4' : Q ^ (2 * (m + 1) + 2) = Q ^ 2 * Q ^ (2 * m + 2) := by
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, pow_add]; ring
  have hpow6 : Q ^ (2 * (m + 1) + 4) = Q ^ 4 * Q ^ (2 * m + 2) := by
    rw [show 2 * (m + 1) + 4 = (2 * m + 2) + 4 by omega, pow_add]; ring
  have haL_eq : listToPoly (polyPowTrunc L peL.1 (Q - 1)) = p ^ (Q - 1) := by
    rw [listToPoly_polyPowTrunc_of_lt (Q - 1), hpL_eq]
    · intro d hd; rw [hpL_eq]
      exact natDegree_lt_imp_coeff_eq_zero (lt_of_le_of_lt hdpQ hL_den) d hd
    · intro r hr d hd; rw [hpL_eq]
      have h1 : (p ^ r).natDegree ≤ Q ^ (2 * m + 2) :=
        Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_right _ hr).trans
          ((Nat.mul_le_mul_left _ hdp).trans
            (by
              rw [show Q ^ (2 * m + 2) = Q * Q ^ (2 * m + 1) from pow_succ' Q (2 * m + 1)]
              exact Nat.mul_le_mul_right _ (Nat.sub_le Q 1))))
      exact natDegree_lt_imp_coeff_eq_zero (lt_of_le_of_lt h1 hL_den) d hd
  have hnegA_eq : listToPoly (polySub L (List.replicate L 0) (polyPowTrunc L peL.1 (Q - 1))) =
      -(p ^ (Q - 1)) := by
    ext d
    rw [coeff_listToPoly, getD_polySub, Polynomial.coeff_neg, ← haL_eq, coeff_listToPoly]
    by_cases hd : d < L
    · rw [ite_eq_left hd]; simp [List.getD_eq_getElem?_getD, hd]
    · rw [ite_eq_right hd]
      have h0 : (polyPowTrunc L peL.1 (Q - 1)).getD d 0 = 0 := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [length_polyPowTrunc]; omega), Option.getD_none]
      rw [h0, neg_zero]
  have hgMulT_eq : ∀ α β γ : Fin (Q ^ m),
      listToPoly ((algMul L prevSt.1 prevSt.2.1 ((prevSt.1.getD α.val []).getD β.val [])).getD
        γ.val []) =
      ∑ δ : Fin (Q ^ m), ∑ η : Fin (Q ^ m), g₀ δ * T₀ α β η * T₀ δ η γ := by
    intro α β γ
    have h3 : Q ^ (2 * m + 3) = Q * Q ^ (2 * m + 2) := by rw [pow_succ']
    have hpos : 0 < Q ^ (2 * m + 2) := pow_pos (by omega) _
    have hspec := algMul_spec (L := L) hTL₀_len hTL₀_eq hgL₀_eq (fun η => hTL₀_eq α β η)
      (fun δ η => by
        refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := hdegg₀ δ; have := hdegT₀ α β η
        have h1 : Q ^ (2 * m + 3) + Q ^ (2 * m + 2) ≤ Q ^ (2 * m + 4) := by
          rw [h3, hpow4]; nlinarith
        omega)
      (fun δ η γ' => by
        refine Polynomial.natDegree_mul_le.trans_lt ?_
        have h1 := Polynomial.natDegree_mul_le (p := g₀ δ) (q := T₀ α β η)
        have := hdegg₀ δ; have := hdegT₀ α β η; have := hdegT₀ δ η γ'
        have hle : Q ^ (2 * m + 3) + 2 * Q ^ (2 * m + 2) ≤ Q ^ (2 * (m + 1) + 2) := by
          rw [h3, hpow4']; nlinarith
        have hlt : Q ^ (2 * (m + 1) + 2) < L :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hL
        omega)
    exact (hspec.2 γ).2
  have hTL₁_spec : (gsBuildInitState E L Q (m + 1)).1.length = Q ^ (m + 1) ∧
      ∀ i j k : Fin (Q ^ (m + 1)),
        listToPoly ((((gsBuildInitState E L Q (m + 1)).1.getD i.val []).getD j.val []).getD
          k.val []) = gsStepT1 T₀ g₀ i j k := by
    rw [hst_eq, gsInitOrderStep_fst, hD_len]
    refine ⟨by simp [← pow_succ'], fun i j k => ?_⟩
    have hi : i.val < Q * Q ^ m := by rw [← pow_succ']; exact i.isLt
    have hj : j.val < Q * Q ^ m := by rw [← pow_succ']; exact j.isLt
    have hk : k.val < Q * Q ^ m := by rw [← pow_succ']; exact k.isLt
    rw [getD_map_range _ _ _ _ hi, getD_map_range _ _ _ _ hj, getD_map_range _ _ _ _ hk]
    dsimp only [gsStepT1]
    rw [gsStepTensor_apply_of_pos hDpos]
    simp only [Fin.val_cast]
    set α : Fin (Q ^ m) := ⟨i.val % Q ^ m, Nat.mod_lt _ hDpos⟩
    set β : Fin (Q ^ m) := ⟨j.val % Q ^ m, Nat.mod_lt _ hDpos⟩
    set γ : Fin (Q ^ m) := ⟨k.val % Q ^ m, Nat.mod_lt _ hDpos⟩
    split_ifs with hlt hq1 hq2 hq3
    · exact hTL₀_eq α β γ
    · exact hrep0
    · rw [listToPoly_polyMulTrunc_of_lt, hnegA_eq, hTL₀_eq α β γ]
      intro d hd; rw [hnegA_eq, hTL₀_eq α β γ]
      refine natDegree_lt_imp_coeff_eq_zero ?_ d hd
      refine (Polynomial.natDegree_mul_le.trans ?_).trans_lt hL
      rw [Polynomial.natDegree_neg]
      have h2 := hdegT₀ α β γ
      calc (p ^ (Q - 1)).natDegree + (T₀ α β γ).natDegree ≤ 2 * Q ^ (2 * m + 2) := by omega
        _ ≤ Q ^ 4 * Q ^ (2 * m + 2) := Nat.mul_le_mul_right _ hQ4_ge2
        _ = Q ^ (2 * (m + 1) + 4) := hpow6.symm
    · rw [getD_map_range _ _ _ _ α.isLt, getD_map_range _ _ _ _ β.isLt]
      rw [listToPoly_polyMulTrunc_of_lt, haL_eq, hgMulT_eq α β γ]
      intro d hd; rw [haL_eq, hgMulT_eq α β γ]
      have hT_this := hdegT₁ i j k
      dsimp only [gsStepT1] at hT_this
      rw [gsStepTensor_apply_of_pos hDpos] at hT_this
      simp only [Fin.val_cast, ite_eq_right hlt, ite_eq_right hq2, ite_eq_left hq3] at hT_this
      have hltL : Q ^ (2 * (m + 1) + 2) < L :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hL
      exact natDegree_lt_imp_coeff_eq_zero (lt_of_le_of_lt hT_this hltL) d hd
    · exact hrep0
  have hgL₁_spec : (gsBuildInitState E L Q (m + 1)).2.1.length = Q ^ (m + 1) ∧
      ∀ k : Fin (Q ^ (m + 1)),
        listToPoly ((gsBuildInitState E L Q (m + 1)).2.1.getD k.val []) = gsStepG1 hDpos h₀_c k :=
    by
    rw [hst_eq, gsInitOrderStep_snd_fst, hD_len]
    refine ⟨by simp [← pow_succ'], fun k => ?_⟩
    have hk : k.val < Q * Q ^ m := by rw [← pow_succ']; exact k.isLt
    rw [getD_map_range _ _ _ _ hk]
    dsimp only [gsStepG1]
    set γ : Fin (Q ^ m) := ⟨k.val % Q ^ m, Nat.mod_lt _ hDpos⟩
    split_ifs
    · rw [listToPoly_polyMulTrunc_of_lt, hpL_eq, heL_eq]
      intro d hd; rw [hpL_eq, heL_eq]
      refine natDegree_lt_imp_coeff_eq_zero ?_ d hd
      have h1 : (gsDenomP E Q m * gsDenomE E Q m).natDegree ≤ Q ^ (2 * m + 1) + Q ^ (2 * m + 2) :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdp hde)
      have hle1 : Q ^ (2 * m + 1) ≤ Q ^ (2 * m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : Q ^ (2 * m + 1) + Q ^ (2 * m + 2) ≤ Q ^ (2 * (m + 1) + 4) := by
        calc Q ^ (2 * m + 1) + Q ^ (2 * m + 2) ≤ 2 * Q ^ (2 * m + 2) := by omega
          _ ≤ Q ^ 4 * Q ^ (2 * m + 2) := Nat.mul_le_mul_right _ hQ4_ge2
          _ = Q ^ (2 * (m + 1) + 4) := hpow6.symm
      omega
    · ext d
      rw [coeff_listToPoly, getD_polySub, Polynomial.coeff_neg, ← hhL₀_eq γ, coeff_listToPoly]
      by_cases hd : d < L
      · rw [ite_eq_left hd]; simp [List.getD_eq_getElem?_getD, hd]; rfl
      · rw [ite_eq_right hd]
        have h0 : (h₀_c γ).coeff d = 0 :=
          natDegree_lt_imp_coeff_eq_zero (lt_of_le_of_lt (hdegh₀ γ) hL_prev) d
            (Nat.le_of_not_lt hd)
        rw [← hhL₀_eq γ, coeff_listToPoly] at h0
        rw [h0, neg_zero]
    · exact hrep0
  have hhL₁_spec : (gsBuildInitState E L Q (m + 1)).2.2.length = Q ^ (m + 1) ∧
      ∀ k : Fin (Q ^ (m + 1)),
        listToPoly ((gsBuildInitState E L Q (m + 1)).2.2.getD k.val []) =
          gsStepH1 hDpos T₀ g₀ h₀_c k := by
    set TL₁ := (gsBuildInitState E L Q (m + 1)).1
    set wL : List (List E) := (List.range (Q * prevSt.1.length)).map fun k =>
      let qk := k / prevSt.1.length; let γ := k % prevSt.1.length
      if qk = Q - 1 then prevSt.2.2.getD γ []
      else if qk = 0 then polyMulTrunc L (polyPowTrunc L peL.1 (Q - 1)) (prevSt.2.2.getD γ [])
      else List.replicate L 0
    have hwL_eq : ∀ k : Fin (Q ^ (m + 1)), listToPoly (wL.getD k.val []) = gsStepW1 hDpos h₀_c k :=
      by
      intro k
      have hk : k.val < Q * Q ^ m := by rw [← pow_succ']; exact k.isLt
      dsimp only [wL]
      rw [hD_len, getD_map_range _ _ _ _ hk]
      dsimp only [gsStepW1]
      set γ : Fin (Q ^ m) := ⟨k.val % Q ^ m, Nat.mod_lt _ hDpos⟩
      split_ifs
      · exact hhL₀_eq γ
      · rw [listToPoly_polyMulTrunc_of_lt, haL_eq, hhL₀_eq γ]
        intro d hd; rw [haL_eq, hhL₀_eq γ]
        refine natDegree_lt_imp_coeff_eq_zero ?_ d hd
        have h2 := hdegh₀ γ
        have hQ4 : 1 + Q ^ 2 ≤ Q ^ 4 := by
          have := gsStep_arith_Q4a hQ; omega
        have h3 : Q ^ (2 * m + 2) + Q ^ (2 * m + 4) < L := by
          refine lt_of_le_of_lt ?_ hL
          calc Q ^ (2 * m + 2) + Q ^ (2 * m + 4)
              = (1 + Q ^ 2) * Q ^ (2 * m + 2) := by rw [hpow4]; ring
            _ ≤ Q ^ 4 * Q ^ (2 * m + 2) := Nat.mul_le_mul_right _ hQ4
            _ = Q ^ (2 * (m + 1) + 4) := hpow6.symm
        exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdpQ h2)).trans_lt h3
      · exact hrep0
    have hpowL_eq : ∀ r : ℕ, 1 ≤ r → r ≤ Q →
        ∀ k : Fin (Q ^ (m + 1)), listToPoly ((algPowPos L TL₁ wL r).getD k.val []) =
          gsStepPowT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c) r k := by
      intro r hr hrQ
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => exact hwL_eq
        | succ r =>
          have hih := ih (by omega) (by omega)
          intro k
          have hspec := algMul_spec (L := L) hTL₁_spec.1 hTL₁_spec.2 hwL_eq hih
            (fun i j => by
              refine Polynomial.natDegree_mul_le.trans_lt ?_
              have hw := hdegw₁ i
              have hp' := hdeg_powT₁ (r + 1) (by omega) j
              simp only [Nat.add_sub_cancel] at hp'
              have hle1 : (r + 2) * (1 + Q ^ 2) + r * Q ^ 2 ≤
                  Q * (1 + Q ^ 2) + (Q - 1) * Q ^ 2 := by
                have h1 : r + 2 ≤ Q := hrQ
                have h2 : r ≤ Q - 1 := by omega
                exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
              have hbound : (Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) +
                  ((r + 1) * (Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) +
                    r * Q ^ (2 * (m + 1) + 2)) ≤ Q ^ (2 * (m + 1) + 4) := by
                calc _ = ((r + 2) * (1 + Q ^ 2) + r * Q ^ 2) * Q ^ (2 * m + 2) := by
                      rw [hpow4, hpow4']; ring
                  _ ≤ Q ^ 4 * Q ^ (2 * m + 2) :=
                      Nat.mul_le_mul_right _ (hle1.trans (gsStep_arith_Q4b hQ))
                  _ = Q ^ (2 * (m + 1) + 4) := hpow6.symm
              omega)
            (fun i j k' => by
              refine Polynomial.natDegree_mul_le.trans_lt ?_
              have h1 := Polynomial.natDegree_mul_le
                (p := gsStepW1 hDpos h₀_c i)
                (q := gsStepPowT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c) (r + 1) j)
              have hw := hdegw₁ i
              have hp' := hdeg_powT₁ (r + 1) (by omega) j
              simp only [Nat.add_sub_cancel] at hp'
              have hT := hdegT₁ i j k'
              have hle1 : (r + 2) * (1 + Q ^ 2) + (r + 1) * Q ^ 2 ≤
                  Q * (1 + Q ^ 2) + (Q - 1) * Q ^ 2 := by
                have h1' : r + 2 ≤ Q := hrQ
                have h2' : r + 1 ≤ Q - 1 := by omega
                exact Nat.add_le_add (Nat.mul_le_mul_right _ h1') (Nat.mul_le_mul_right _ h2')
              have hbound : (Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) +
                  ((r + 1) * (Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) +
                    r * Q ^ (2 * (m + 1) + 2)) + Q ^ (2 * (m + 1) + 2) ≤
                  Q ^ (2 * (m + 1) + 4) := by
                calc _ = ((r + 2) * (1 + Q ^ 2) + (r + 1) * Q ^ 2) * Q ^ (2 * m + 2) := by
                      rw [hpow4, hpow4']; ring
                  _ ≤ Q ^ 4 * Q ^ (2 * m + 2) :=
                      Nat.mul_le_mul_right _ (hle1.trans (gsStep_arith_Q4b hQ))
                  _ = Q ^ (2 * (m + 1) + 4) := hpow6.symm
              omega)
          exact (hspec.2 k).2
    have hcoeffW_eq : listToPoly (polyPowTrunc L
        (polyMulTrunc L (polyPowTrunc L peL.1 (Q - 1)) peL.2) (Q - 1)) =
        (p ^ (Q - 1) * e) ^ (Q - 1) := by
      have hpe_deg : (p ^ (Q - 1) * e).natDegree ≤ 2 * Q ^ (2 * m + 2) :=
        Polynomial.natDegree_mul_le.trans (by
          have := Nat.add_le_add hdpQ hde'; omega)
      have hpe_base : listToPoly (polyMulTrunc L (polyPowTrunc L peL.1 (Q - 1)) peL.2) =
          p ^ (Q - 1) * e := by
        rw [listToPoly_polyMulTrunc_of_lt, haL_eq, heL_eq]
        intro d hd; rw [haL_eq, heL_eq]
        refine natDegree_lt_imp_coeff_eq_zero ?_ d hd
        have h2 : 2 * Q ^ (2 * m + 2) < L := by
          refine lt_of_le_of_lt ?_ hL
          calc 2 * Q ^ (2 * m + 2) ≤ Q ^ 4 * Q ^ (2 * m + 2) := Nat.mul_le_mul_right _ hQ4_ge2
            _ = Q ^ (2 * (m + 1) + 4) := hpow6.symm
        exact lt_of_le_of_lt hpe_deg h2
      have hbound_pow : ∀ r : ℕ, r ≤ Q - 1 → ((p ^ (Q - 1) * e) ^ r).natDegree < L := fun r hr => by
        have h2 : ((p ^ (Q - 1) * e) ^ r).natDegree ≤ (Q - 1) * (2 * Q ^ (2 * m + 2)) :=
          Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_right _ hr).trans
            (Nat.mul_le_mul_left _ hpe_deg))
        refine lt_of_le_of_lt h2 (lt_of_le_of_lt ?_ hL)
        have hQ4 : (Q - 1) * 2 ≤ Q ^ 4 := by
          have := gsStep_arith_Q4a hQ; omega
        calc (Q - 1) * (2 * Q ^ (2 * m + 2)) = ((Q - 1) * 2) * Q ^ (2 * m + 2) := by ring
          _ ≤ Q ^ 4 * Q ^ (2 * m + 2) := Nat.mul_le_mul_right _ hQ4
          _ = Q ^ (2 * (m + 1) + 4) := hpow6.symm
      rw [listToPoly_polyPowTrunc_of_lt (Q - 1), hpe_base]
      · intro d hd; rw [hpe_base]
        exact natDegree_lt_imp_coeff_eq_zero (hbound_pow (Q - 1) le_rfl) d hd
      · intro r hr d hd; rw [hpe_base]
        exact natDegree_lt_imp_coeff_eq_zero (hbound_pow r hr) d hd
    refine ⟨by rw [hst_eq, length_gsInitOrderStep_snd_snd, hD'_eq], fun k => ?_⟩
    have hk : k.val < Q * prevSt.1.length := by rw [hD'_eq]; exact k.isLt
    have hget_h : (gsBuildInitState E L Q (m + 1)).2.2.getD k.val [] =
        polyAdd L (polyMulTrunc L
          (polyPowTrunc L (polyMulTrunc L (polyPowTrunc L peL.1 (Q - 1)) peL.2) (Q - 1))
          (wL.getD k.val [])) ((algPowPos L TL₁ wL Q).getD k.val []) := by
      change ((List.range (Q * prevSt.1.length)).map fun k' =>
        polyAdd L (polyMulTrunc L
          (polyPowTrunc L (polyMulTrunc L (polyPowTrunc L peL.1 (Q - 1)) peL.2) (Q - 1))
          (wL.getD k' [])) ((algPowPos L TL₁ wL Q).getD k' [])).getD k.val [] = _
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hget_h]
    have hterm1 : listToPoly (polyMulTrunc L
        (polyPowTrunc L (polyMulTrunc L (polyPowTrunc L peL.1 (Q - 1)) peL.2) (Q - 1))
        (wL.getD k.val [])) = (p ^ (Q - 1) * e) ^ (Q - 1) * gsStepW1 hDpos h₀_c k := by
      rw [listToPoly_polyMulTrunc_of_lt, hcoeffW_eq, hwL_eq k]
      intro d hd; rw [hcoeffW_eq, hwL_eq k]
      refine natDegree_lt_imp_coeff_eq_zero ?_ d hd
      have hc1 : ((p ^ (Q - 1) * e) ^ (Q - 1)).natDegree ≤ (Q - 1) * (2 * Q ^ (2 * m + 2)) :=
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
          (Polynomial.natDegree_mul_le.trans (by
            have := Nat.add_le_add hdpQ hde'; omega)))
      have hw := hdegw₁ k
      have hlt : ((p ^ (Q - 1) * e) ^ (Q - 1) * gsStepW1 hDpos h₀_c k).natDegree ≤
          Q ^ (2 * (m + 1) + 4) := by
        refine Polynomial.natDegree_mul_le.trans ?_
        calc _ ≤ (Q - 1) * (2 * Q ^ (2 * m + 2)) + (Q ^ (2 * m + 2) + Q ^ (2 * m + 4)) :=
              Nat.add_le_add hc1 hw
          _ = ((Q - 1) * 2 + 1 + Q ^ 2) * Q ^ (2 * m + 2) := by rw [hpow4]; ring
          _ ≤ Q ^ 4 * Q ^ (2 * m + 2) := Nat.mul_le_mul_right _ (gsStep_arith_Q4a hQ)
          _ = Q ^ (2 * (m + 1) + 4) := hpow6.symm
      omega
    have hterm2 : listToPoly ((algPowPos L TL₁ wL Q).getD k.val []) =
        gsStepPowT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c) Q k :=
      hpowL_eq Q (by omega) le_rfl k
    ext d
    rw [coeff_listToPoly, getD_polyAdd, gsStepH1, Polynomial.coeff_add, ← hterm1, ← hterm2,
      coeff_listToPoly, coeff_listToPoly]
    by_cases hd : d < L
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]
      have h1 : (polyMulTrunc L (polyPowTrunc L
          (polyMulTrunc L (polyPowTrunc L peL.1 (Q - 1)) peL.2) (Q - 1))
          (wL.getD k.val [])).getD d 0 = 0 := by
        rw [getD_polyMulTrunc, ite_eq_right hd]
      have h2 : ((algPowPos L TL₁ wL Q).getD k.val []).getD d 0 = 0 := by
        have hdegQ : (gsStepPowT (gsStepT1 T₀ g₀) (gsStepW1 hDpos h₀_c) Q k).natDegree < L := by
          refine lt_of_le_of_lt (hdeg_powT₁ Q (by omega) k) (lt_of_le_of_lt ?_ hL)
          calc _ = (Q * (1 + Q ^ 2) + (Q - 1) * Q ^ 2) * Q ^ (2 * m + 2) := by
                rw [hpow4, hpow4']; ring
            _ ≤ Q ^ 4 * Q ^ (2 * m + 2) := Nat.mul_le_mul_right _ (gsStep_arith_Q4b hQ)
            _ = Q ^ (2 * (m + 1) + 4) := hpow6.symm
        have := natDegree_lt_imp_coeff_eq_zero hdegQ d (Nat.le_of_not_lt hd)
        rwa [← hterm2, coeff_listToPoly] at this
      rw [h1, h2, add_zero]
  exact ⟨hTL₁_spec, hgL₁_spec, hhL₁_spec⟩

/-- **Full specification of `gsBuildInitTensor`:** for any level-`m` tower `IsGSTower E Q m x`
(`4 ≤ Q`, `|E| = Q ^ 2`) and truncation length `L > Q ^ (2 * m + 4)`, `gsInitBasis h` is an
`E[X]`-order basis with multiplication tensor `T` matching `gsBuildInitTensor E L Q m`, degree
bound `deg(T i j k) ≤ Q ^ (2 * m + 2)`, and discriminant dividing `(X ^ Q + X) ^ M`. -/
theorem gsBuildInitTensor_spec {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]
    {Q : ℕ} (hQ : 4 ≤ Q) (hcard : Fintype.card E = Q ^ 2) :
    ∀ {m L : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x),
      Q ^ (2 * m + 4) < L →
      let _ := gsRatFuncAlgebra h
      let _ := gsPolyAlgebra h
      let D := Q ^ m
      let st := gsBuildInitState E L Q m
      ∃ (T : Fin D → Fin D → Fin D → E[X]) (g h_c : Fin D → E[X]),
        IsOrderBasis (E := E) (gsInitBasis h) T ∧
        (∃ M : ℕ, discPoly T ∣ (X ^ Q + X) ^ M) ∧
        (∀ i j k : Fin D, (T i j k).natDegree ≤ Q ^ (2 * m + 2)) ∧
        (∀ i : Fin D, (g i).natDegree ≤ Q ^ (2 * m + 3)) ∧
        (∀ i : Fin D, (h_c i).natDegree ≤ Q ^ (2 * m + 4)) ∧
        (∑ i : Fin D, algebraMap E[X] K (g i) * gsInitBasis h i =
          algebraMap E[X] K (gsDenomP E Q m) *
            (x (Fin.last m) ^ Q / (x (Fin.last m) ^ (Q - 1) + 1))) ∧
        (∑ i : Fin D, algebraMap E[X] K (h_c i) * gsInitBasis h i =
          algebraMap E[X] K (gsDenomE E Q m) *
            ((x (Fin.last m) ^ (Q - 1) + 1) / x (Fin.last m) ^ Q)) ∧
        (st.1.length = D ∧ ∀ i j k : Fin D,
          listToPoly (((st.1.getD i.val []).getD j.val []).getD k.val []) = T i j k) ∧
        (st.2.1.length = D ∧ ∀ i : Fin D, listToPoly (st.2.1.getD i.val []) = g i) ∧
        (st.2.2.length = D ∧ ∀ i : Fin D, listToPoly (st.2.2.getD i.val []) = h_c i)
  | 0, L, x, h, hL => gsBuildInitTensor_spec_zero hQ hcard h hL
  | m + 1, L, x, h, hL => by
    let _ := gsRatFuncAlgebra h
    let _ := gsPolyAlgebra h
    have ⟨_, _, _⟩ := gsIsScalarTower_poly_ratFunc h
    have hQ1 : 1 < Q := by omega
    let km : Fin (m + 2) := ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
    let K₀ := h.level km
    let x₀ : Fin (m + 1) → K₀ := h.prefixCoord km
    have h₀ : IsGSTower E Q m x₀ := h.isGSTower_prefix km
    let _ : Algebra (RatFunc E) K₀ := gsRatFuncAlgebra h₀
    let _ : Algebra E[X] K₀ := gsPolyAlgebra h₀
    have ⟨_, _, _⟩ := gsIsScalarTower_poly_ratFunc h₀
    have htow_rf : IsScalarTower (RatFunc E) K₀ K := IsScalarTower.of_algebraMap_eq fun r => by
      rw [gsRatFuncAlgebra_algebraMap h r, gsRatFuncAlgebra_algebraMap h₀ r]
      have hcomp : K₀.val.comp (gsRatFuncAlgHom h₀) = gsRatFuncAlgHom h := by
        apply AlgHom.toRingHom_injective
        apply IsLocalization.ringHom_ext (nonZeroDivisors E[X])
        apply Polynomial.ringHom_ext
        · intro c
          change ((gsRatFuncAlgHom h₀ (algebraMap E (RatFunc E) c) : K₀) : K) =
            gsRatFuncAlgHom h (algebraMap E (RatFunc E) c)
          rw [AlgHom.commutes, AlgHom.commutes]; rfl
        · change ((gsRatFuncAlgHom h₀ (algebraMap E[X] (RatFunc E) X) : K₀) : K) =
            gsRatFuncAlgHom h (algebraMap E[X] (RatFunc E) X)
          rw [RatFunc.algebraMap_X, gsRatFuncAlgHom_X, gsRatFuncAlgHom_X]; rfl
      exact (congrArg (fun f => f r) hcomp).symm
    have htow_poly : IsScalarTower E[X] K₀ K := IsScalarTower.of_algebraMap_eq fun p => by
      rw [IsScalarTower.algebraMap_apply E[X] (RatFunc E) K,
        IsScalarTower.algebraMap_apply E[X] (RatFunc E) K₀,
        ← IsScalarTower.algebraMap_apply (RatFunc E) K₀ K]
    have hL_prev : Q ^ (2 * m + 4) < L :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hL
    obtain ⟨T₀, g₀, h₀_c, hbas₀, ⟨M₀, hM₀⟩, hdegT₀, hdegg₀, hdegh₀, hg₀_eq, hh₀_eq,
      ⟨hTL₀_len, hTL₀_eq⟩, ⟨_, hgL₀_eq⟩, ⟨_, hhL₀_eq⟩⟩ :=
      gsBuildInitTensor_spec hQ hcard h₀ hL_prev
    have ⟨hfdK, hfinK, _⟩ := gsTower_finiteDimensional_and_separable hQ1 hcard h
    have ⟨hfd₀, hfin₀, _⟩ := gsTower_finiteDimensional_and_separable hQ1 hcard h₀
    have hfd_step : FiniteDimensional K₀ K :=
      Module.Finite.of_restrictScalars_finite (RatFunc E) K₀ K
    have hfin_step : Module.finrank K₀ K = Q := by
      have hmul := Module.finrank_mul_finrank (RatFunc E) K₀ K
      rw [hfin₀, hfinK, pow_succ] at hmul
      exact mul_left_cancel₀ (pow_ne_zero m (by omega)) hmul
    let p : E[X] := gsDenomP E Q m
    let u : K := algebraMap E[X] K p * x (Fin.last (m + 1))
    have hp_ne : algebraMap E[X] K p ≠ 0 := by
      rw [gsPolyAlgebra_algebraMap h p, gsPolyAlgHom_eq_aeval h p]
      intro h0
      exact h.transcendental_zero ⟨p, (gsDenom_monic (E := E) (Q := Q) hQ1 m).1.ne_zero, h0⟩
    have hu_gen : K₀⟮u⟯ = ⊤ := by
      have hgen_x : K₀⟮x (Fin.last (m + 1))⟯ = ⊤ := h.adjoin_last_over_prev
      have hp_K₀ : algebraMap E[X] K p ∈ K₀⟮u⟯ := by
        rw [IsScalarTower.algebraMap_apply E[X] K₀ K]
        exact IntermediateField.algebraMap_mem _ _
      have hx_mem : x (Fin.last (m + 1)) ∈ K₀⟮u⟯ := by
        have : x (Fin.last (m + 1)) = (algebraMap E[X] K p)⁻¹ * u := by
          dsimp only [u]; rw [inv_mul_cancel_left₀ hp_ne]
        rw [this]
        exact mul_mem (inv_mem hp_K₀) (IntermediateField.mem_adjoin_simple_self K₀ u)
      rw [eq_top_iff, ← hgen_x, IntermediateField.adjoin_simple_le_iff]
      exact hx_mem
    have hu_eq : u ^ Q + algebraMap E[X] K (p ^ (Q - 1)) * u =
        algebraMap E[X] K (p ^ (Q - 1)) *
          ∑ δ : Fin (Q ^ m), algebraMap E[X] K (g₀ δ) * algebraMap K₀ K (gsInitBasis h₀ δ) := by
      have hg₀K : ∑ δ : Fin (Q ^ m), algebraMap E[X] K (g₀ δ) * algebraMap K₀ K (gsInitBasis h₀ δ) =
          algebraMap E[X] K p * (x (Fin.last m).castSucc ^ Q /
            (x (Fin.last m).castSucc ^ (Q - 1) + 1)) := by
        have h1 := congrArg (algebraMap K₀ K) hg₀_eq
        rw [map_sum, map_mul, map_div₀, map_add, map_pow, map_pow, map_one,
          ← IsScalarTower.algebraMap_apply E[X] K₀ K] at h1
        calc ∑ δ : Fin (Q ^ m), algebraMap E[X] K (g₀ δ) * algebraMap K₀ K (gsInitBasis h₀ δ)
            = ∑ δ : Fin (Q ^ m),
                algebraMap K₀ K (algebraMap E[X] K₀ (g₀ δ) * gsInitBasis h₀ δ) :=
              Finset.sum_congr rfl fun δ _ => by
                rw [map_mul, ← IsScalarTower.algebraMap_apply E[X] K₀ K]
          _ = _ := h1
      rw [hg₀K]
      have hstep := h.equation (Fin.last m)
      have hQ1_eq : Q = (Q - 1) + 1 := by omega
      have hpQ : algebraMap E[X] K p ^ Q =
          algebraMap E[X] K (p ^ (Q - 1)) * algebraMap E[X] K p := by
        rw [map_pow, ← pow_succ, ← hQ1_eq]
      calc u ^ Q + algebraMap E[X] K (p ^ (Q - 1)) * u
          = algebraMap E[X] K p ^ Q * x (Fin.last (m + 1)) ^ Q +
              algebraMap E[X] K p ^ Q * x (Fin.last (m + 1)) := by
            dsimp only [u]; rw [mul_pow, ← mul_assoc, ← hpQ]
        _ = algebraMap E[X] K p ^ Q * (x (Fin.last (m + 1)) ^ Q + x (Fin.last (m + 1))) := by ring
        _ = algebraMap E[X] K p ^ Q *
              (x (Fin.last m).castSucc ^ Q / (x (Fin.last m).castSucc ^ (Q - 1) + 1)) := by
            simpa [Fin.succ_last] using congrArg (algebraMap E[X] K p ^ Q * ·) hstep
        _ = algebraMap E[X] K (p ^ (Q - 1)) * (algebraMap E[X] K p *
              (x (Fin.last m).castSucc ^ Q / (x (Fin.last m).castSucc ^ (Q - 1) + 1))) := by
            rw [hpQ, mul_assoc]
    have hDpos : 0 < Q ^ m := pow_pos (by omega) m
    obtain ⟨hbas₁_raw, ⟨ε, hε, hdisc₁⟩⟩ :=
      gsOneStep_orderBasis hQ1 hcard hDpos hbas₀ hfin_step hu_gen hu_eq
    have hDm1 : Q * Q ^ m = Q ^ (m + 1) := (pow_succ' Q m).symm
    have hv_match : ∀ idx : Fin (Q * Q ^ m),
        u ^ (idx.val / Q ^ m) * algebraMap K₀ K (gsInitBasis h₀ ⟨idx.val % Q ^ m,
          Nat.mod_lt _ hDpos⟩) =
          gsInitBasis h (idx.cast hDm1) := fun idx => by
      have h1 := gsInitBasis_succ (by omega : 0 < Q) h (idx.cast hDm1)
      dsimp only at h1
      rw [h1, show aeval (x 0) p = algebraMap E[X] K p by
        rw [gsPolyAlgebra_algebraMap h p, gsPolyAlgHom_eq_aeval h p]]
      simp only [Fin.val_cast]; rfl
    have hbas₁ : IsOrderBasis (E := E) (gsInitBasis h) (gsStepT1 T₀ g₀) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hli := hbas₁_raw.linearIndependent
        refine (linearIndependent_equiv (finCongr hDm1)).mp ?_
        convert hli using 1
        funext idx; exact (hv_match idx).symm
      · have hsp := hbas₁_raw.span_eq_top
        convert hsp using 2
        ext z
        simp only [Set.mem_range]
        exact ⟨fun ⟨t, ht⟩ => ⟨t.cast hDm1.symm, by rw [hv_match]; simpa using ht⟩,
          fun ⟨idx, hidx⟩ => ⟨idx.cast hDm1, by rw [← hv_match]; exact hidx⟩⟩
      · intro t
        have := hbas₁_raw.mem_integralClosure (t.cast hDm1.symm)
        rwa [hv_match] at this
      · intro i j
        have hm := hbas₁_raw.mul_eq (i.cast hDm1.symm) (j.cast hDm1.symm)
        rw [hv_match, hv_match] at hm
        have hi_cast : (i.cast hDm1.symm).cast hDm1 = i := Fin.ext rfl
        have hj_cast : (j.cast hDm1.symm).cast hDm1 = j := Fin.ext rfl
        rw [hi_cast, hj_cast] at hm
        rw [hm]
        exact Fintype.sum_equiv (finCongr hDm1) _ _ fun k => by
          rw [hv_match]; rfl
      · have h1 := hbas₁_raw.one_mem_span
        convert h1 using 2
        ext z
        simp only [Set.mem_range]
        exact ⟨fun ⟨t, ht⟩ => ⟨t.cast hDm1.symm, by rw [hv_match]; simpa using ht⟩,
          fun ⟨idx, hidx⟩ => ⟨idx.cast hDm1, by rw [← hv_match]; exact hidx⟩⟩
    have hdisc_eq : discPoly (gsStepT1 T₀ g₀) = discPoly (gsStepTensor (Q := Q) T₀ p g₀) := by
      rw [discPoly_eq_det, discPoly_eq_det]
      let eCast := finCongr hDm1.symm
      have hmat : Matrix.of (gramPoly (gsStepT1 T₀ g₀)) =
          Matrix.reindex eCast.symm eCast.symm
            (Matrix.of (gramPoly (gsStepTensor (Q := Q) T₀ p g₀))) := by
        apply Matrix.ext; intro i j
        simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, gramPoly_eq_sum,
          tracePoly_eq_sum, gsStepT1, eCast]
        refine Fintype.sum_equiv (finCongr hDm1.symm) _ _ fun k => ?_
        congr 1
        refine Fintype.sum_equiv (finCongr hDm1.symm) _ _ fun l => rfl
      rw [hmat, Matrix.det_reindex_self]
    obtain ⟨Mp, hMp⟩ := (gsDenom_dvd_pow_X_pow_Q_add_X (E := E) hQ1 m).1
    have hdisc_dvd : ∃ M : ℕ, discPoly (gsStepT1 T₀ g₀) ∣ (X ^ Q + X) ^ M := by
      refine ⟨(Q - 1) * (Q * Q ^ m) * Mp + Q * M₀, ?_⟩
      rw [hdisc_eq, hdisc₁, pow_add]
      have hε_unit : IsUnit ((ε : ℤ) : E[X]) := by
        rcases hε with rfl | rfl
        · simp
        · rw [Int.cast_neg, Int.cast_one]; exact isUnit_one.neg
      rw [mul_assoc, hε_unit.mul_left_dvd]
      exact mul_dvd_mul
        (by
          conv_rhs => rw [mul_comm _ Mp, pow_mul]
          exact pow_dvd_pow_of_dvd hMp _)
        (by
          conv_rhs => rw [mul_comm Q M₀, pow_mul]
          exact pow_dvd_pow_of_dvd hM₀ Q)
    obtain ⟨hdegT₁, hdegg₁, _, _, hdegh₁⟩ :=
      gsStep_deg_bounds hQ hDpos hdegT₀ hdegg₀ hdegh₀
    obtain ⟨hg₁_eq, hh₁_eq⟩ := gsInitStep_alg_eqs hQ hDpos h hbas₁ hh₀_eq htow_poly
    obtain ⟨hTL₁_spec, hgL₁_spec, hhL₁_spec⟩ :=
      gsInitStep_list_eqs hQ hDpos hL hdegT₀ hdegg₀ hdegh₀ hTL₀_len hTL₀_eq hgL₀_eq hhL₀_eq
    exact ⟨gsStepT1 T₀ g₀, gsStepG1 hDpos h₀_c, gsStepH1 hDpos T₀ g₀ h₀_c, hbas₁, hdisc_dvd,
      hdegT₁, hdegg₁, hdegh₁, hg₁_eq, hh₁_eq, hTL₁_spec, hgL₁_spec, hhL₁_spec⟩

end InitialOrderSpec

end PaperLib.Computability
