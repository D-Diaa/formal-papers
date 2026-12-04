module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskTower

/-!
# Tower Basis Expansions, Case-1 Refutation, and Carry-Over Arithmetic

This module provides:
1. `eq_zero_of_sum_C_mul_eq_zero`, `exists_expand_of_natDegree_basis`, `exists_tower_expansion`,
   and `tower_expansion_unique`: unique expansion in mixed-radix tower bases.
2. `false_of_not_C_rho_Z`: refutes positive `Y`-degree of `ρ(Z_t)` in any `DiskTower`.
3. `exists_carry_expansion`, `exists_monomProd_mul_carry`, and `exists_prod_Z_add_expansion`:
   generic carry-over arithmetic and `ψ`-tracked product expansion over a base ring.
-/

open scoped Polynomial

namespace Polynomial.PlaneFibration

/-! ### 7. Unique Polynomial Expansion in Monomial-Tower Bases -/

/-- If `B 0, ..., B (N - 1)` have `natDegree = d` and unit leading coefficient, they are
`R`-linearly independent in `R[X]`. -/
public theorem eq_zero_of_sum_C_mul_eq_zero {R : Type*} [CommRing R]
    {B : ℕ → R[X]} {N : ℕ}
    (hB : ∀ d < N, (B d).natDegree = d ∧ IsUnit (B d).leadingCoeff)
    {a : ℕ → R} (hsum : ∑ d ∈ Finset.range N, Polynomial.C (a d) * B d = 0) :
    ∀ d < N, a d = 0 := by
  induction N with
  | zero => intro d hd; omega
  | succ M ih =>
    have hcoeffM : (∑ d ∈ Finset.range (M + 1), Polynomial.C (a d) * B d).coeff M = 0 := by
      rw [hsum, Polynomial.coeff_zero]
    rw [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff] at hcoeffM
    have hlt : ∀ d ∈ Finset.range M, (Polynomial.C (a d) * B d).coeff M = 0 := fun d hd ↦ by
      have hdM : d < M := Finset.mem_range.mp hd
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (by rw [(hB d (Nat.lt_succ_of_lt hdM)).1]; exact hdM)
    rw [Finset.sum_eq_zero hlt, zero_add, Polynomial.coeff_C_mul] at hcoeffM
    have hBM := hB M (Nat.lt_succ_self M)
    have hlcM : (B M).coeff M = (B M).leadingCoeff :=
      (congrArg (B M).coeff hBM.1.symm).trans Polynomial.coeff_natDegree
    rw [hlcM] at hcoeffM
    obtain ⟨u, hu⟩ := hBM.2
    have haM : a M = 0 := by
      have h1 : a M * (u : R) = 0 := by rwa [hu]
      calc a M = a M * (u : R) * (u⁻¹ : Rˣ) := by simp [mul_assoc]
        _ = 0 := by rw [h1, zero_mul]
    rw [Finset.sum_range_succ, haM, map_zero, zero_mul, add_zero] at hsum
    intro d hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
    · exact ih (fun i hi ↦ hB i (Nat.lt_succ_of_lt hi)) hsum d hlt
    · exact haM

/-- Any polynomial `q ∈ R[X]` with vanishing coefficients in degree `≥ N` expands as an
`R`-linear combination of `B 0, ..., B (N - 1)`. -/
public theorem exists_expand_of_natDegree_basis {R : Type*} [CommRing R]
    {B : ℕ → R[X]} {N : ℕ}
    (hB : ∀ d < N, (B d).natDegree = d ∧ IsUnit (B d).leadingCoeff)
    (q : R[X]) (hq : ∀ j ≥ N, q.coeff j = 0) :
    ∃ a : ℕ → R, q = ∑ d ∈ Finset.range N, Polynomial.C (a d) * B d := by
  induction N generalizing q with
  | zero =>
    refine ⟨fun _ ↦ 0, ?_⟩
    ext j
    simp [hq j (Nat.zero_le j)]
  | succ M ih =>
    have hBM := hB M (Nat.lt_succ_self M)
    obtain ⟨u, hu⟩ := hBM.2
    let cM : R := q.coeff M * (u⁻¹ : Rˣ)
    let q' : R[X] := q - Polynomial.C cM * B M
    have hq' : ∀ j ≥ M, q'.coeff j = 0 := by
      intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hj with rfl | hgt
      · have hlc : (B M).coeff M = (u : R) := by
          have h1 : (B M).coeff (B M).natDegree = (u : R) := hu.symm
          rwa [hBM.1] at h1
        rw [hlc]
        simp [cM, mul_assoc]
      · have hq0 := hq j (Nat.succ_le_of_lt hgt)
        have hB0 : (B M).coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hBM.1]; exact hgt)
        rw [hq0, hB0, mul_zero, sub_zero]
    obtain ⟨a', ha'⟩ := ih (fun d hd ↦ hB d (Nat.lt_succ_of_lt hd)) q' hq'
    refine ⟨fun d ↦ if d = M then cM else a' d, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hcongr : ∑ d ∈ Finset.range M,
        Polynomial.C (if d = M then cM else a' d) * B d =
        ∑ d ∈ Finset.range M, Polynomial.C (a' d) * B d :=
      Finset.sum_congr rfl fun d hd ↦ by simp [ne_of_lt (Finset.mem_range.mp hd)]
    rw [hcongr, ← ha']
    exact (sub_add_cancel q (Polynomial.C cM * B M)).symm

private theorem natDegree_and_isUnit_leadingCoeff_mul {R : Type*} [CommRing R] [Nontrivial R]
    {p q : R[X]} (hp : IsUnit p.leadingCoeff) (hq : IsUnit q.leadingCoeff) :
    (p * q).natDegree = p.natDegree + q.natDegree ∧ IsUnit (p * q).leadingCoeff := by
  have hne : p.leadingCoeff * q.leadingCoeff ≠ 0 := (hp.mul hq).ne_zero
  exact ⟨Polynomial.natDegree_mul' hne,
    by rw [Polynomial.leadingCoeff_mul' hne]; exact hp.mul hq⟩

private theorem natDegree_and_isUnit_leadingCoeff_pow {R : Type*} [CommRing R] [Nontrivial R]
    {p : R[X]} (hp : IsUnit p.leadingCoeff) (k : ℕ) :
    (p ^ k).natDegree = k * p.natDegree ∧ IsUnit (p ^ k).leadingCoeff := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    obtain ⟨hd, hu⟩ := natDegree_and_isUnit_leadingCoeff_mul ih.2 hp
    exact ⟨by rw [hd, ih.1]; ring, hu⟩

private theorem natDegree_and_isUnit_leadingCoeff_monomProd {R : Type*} [CommRing R]
    [Nontrivial R] {e : ℕ → ℕ} {P : ℕ → R[X]} {t : ℕ} (he : ∀ i < t, 0 < e i)
    (hP : ∀ i < t, (P i).natDegree = towerDeg e i ∧ IsUnit (P i).leadingCoeff)
    {n : ℕ} (hn : n < towerDeg e t) :
    (monomProd e P t n).natDegree = n ∧ IsUnit (monomProd e P t n).leadingCoeff := by
  have hprod : ∀ s : Finset ℕ, (∀ i ∈ s, i < t) →
      (∏ i ∈ s, (P i) ^ towerDigit e i n).natDegree =
        ∑ i ∈ s, towerDigit e i n * towerDeg e i ∧
      IsUnit (∏ i ∈ s, (P i) ^ towerDigit e i n).leadingCoeff := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      have ha_lt : a < t := hs a (Finset.mem_insert_self a s)
      obtain ⟨hPaD, hPaU⟩ := hP a ha_lt
      obtain ⟨hPowD, hPowU⟩ := natDegree_and_isUnit_leadingCoeff_pow hPaU (towerDigit e a n)
      obtain ⟨hsD, hsU⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      obtain ⟨hMD, hMU⟩ := natDegree_and_isUnit_leadingCoeff_mul hPowU hsU
      exact ⟨by rw [hMD, hPowD, hPaD, hsD], hMU⟩
  obtain ⟨hD, hU⟩ := hprod (Finset.range t) fun i hi ↦ Finset.mem_range.mp hi
  exact ⟨by rw [monomProd_eq, hD, sum_towerDigit_mul_towerDeg he hn], hU⟩

private theorem towerBasis_props {R : Type*} [CommRing R] [Nontrivial R]
    {e : ℕ → ℕ} {P : ℕ → R[X]} {t : ℕ} (he : ∀ i < t, 0 < e i)
    (hP : ∀ i ≤ t, (P i).natDegree = towerDeg e i ∧ IsUnit (P i).leadingCoeff) (d : ℕ) :
    (monomProd e P t (d % towerDeg e t) * (P t) ^ (d / towerDeg e t)).natDegree = d ∧
      IsUnit (monomProd e P t (d % towerDeg e t) * (P t) ^ (d / towerDeg e t)).leadingCoeff := by
  have hDt_pos : 0 < towerDeg e t := towerDeg_pos he
  obtain ⟨hMD, hMU⟩ := natDegree_and_isUnit_leadingCoeff_monomProd he
    (fun i hi ↦ hP i (le_of_lt hi)) (Nat.mod_lt d hDt_pos)
  obtain ⟨hPtD, hPtU⟩ := hP t le_rfl
  obtain ⟨hPowD, hPowU⟩ := natDegree_and_isUnit_leadingCoeff_pow hPtU (d / towerDeg e t)
  obtain ⟨hD, hU⟩ := natDegree_and_isUnit_leadingCoeff_mul hMU hPowU
  refine ⟨?_, hU⟩
  rw [hD, hMD, hPowD, hPtD, mul_comm, Nat.mod_add_div]

/-- Any polynomial `q ∈ R[X]` with vanishing coefficients in degree `≥ M * D_t` expands in the
tower monomial basis `monomProd e P t n * (P t) ^ k` (`k < M`, `n < D_t`). -/
public theorem exists_tower_expansion {R : Type*} [CommRing R] [Nontrivial R]
    {e : ℕ → ℕ} {P : ℕ → R[X]} {t M : ℕ} (he : ∀ i < t, 0 < e i)
    (hP : ∀ i ≤ t, (P i).natDegree = towerDeg e i ∧ IsUnit (P i).leadingCoeff)
    (q : R[X]) (hq : ∀ j ≥ M * towerDeg e t, q.coeff j = 0) :
    ∃ u : ℕ → ℕ → R, q = ∑ k ∈ Finset.range M, ∑ n ∈ Finset.range (towerDeg e t),
      Polynomial.C (u k n) * monomProd e P t n * (P t) ^ k := by
  have hDt_pos : 0 < towerDeg e t := towerDeg_pos he
  let B : ℕ → R[X] := fun d ↦
    monomProd e P t (d % towerDeg e t) * (P t) ^ (d / towerDeg e t)
  obtain ⟨a, ha⟩ := exists_expand_of_natDegree_basis (B := B) (N := M * towerDeg e t)
    (fun d _ ↦ towerBasis_props he hP d) q hq
  refine ⟨fun k n ↦ a (n + k * towerDeg e t), ?_⟩
  rw [ha, DvrPlaneRing.sum_range_mul_eq]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_lt : n < towerDeg e t := Finset.mem_range.mp hn
  have hmod : (n + k * towerDeg e t) % towerDeg e t = n := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn_lt]
  have hdiv : (n + k * towerDeg e t) / towerDeg e t = k := by
    rw [Nat.add_mul_div_right _ _ hDt_pos, Nat.div_eq_of_lt hn_lt, zero_add]
  simp only [B, hmod, hdiv, mul_assoc]

/-- Uniqueness of the tower monomial basis expansion in `R[X]`. -/
public theorem tower_expansion_unique {R : Type*} [CommRing R] [Nontrivial R]
    {e : ℕ → ℕ} {P : ℕ → R[X]} {t M : ℕ} (he : ∀ i < t, 0 < e i)
    (hP : ∀ i ≤ t, (P i).natDegree = towerDeg e i ∧ IsUnit (P i).leadingCoeff)
    {u : ℕ → ℕ → R}
    (hsum : ∑ k ∈ Finset.range M, ∑ n ∈ Finset.range (towerDeg e t),
      Polynomial.C (u k n) * monomProd e P t n * (P t) ^ k = 0) :
    ∀ k < M, ∀ n < towerDeg e t, u k n = 0 := by
  have hDt_pos : 0 < towerDeg e t := towerDeg_pos he
  let B : ℕ → R[X] := fun d ↦
    monomProd e P t (d % towerDeg e t) * (P t) ^ (d / towerDeg e t)
  let a : ℕ → R := fun d ↦ u (d / towerDeg e t) (d % towerDeg e t)
  have ha_sum : ∑ d ∈ Finset.range (M * towerDeg e t), Polynomial.C (a d) * B d = 0 := by
    rw [DvrPlaneRing.sum_range_mul_eq, ← hsum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_lt : n < towerDeg e t := Finset.mem_range.mp hn
    have hmod : (n + k * towerDeg e t) % towerDeg e t = n := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn_lt]
    have hdiv : (n + k * towerDeg e t) / towerDeg e t = k := by
      rw [Nat.add_mul_div_right _ _ hDt_pos, Nat.div_eq_of_lt hn_lt, zero_add]
    simp only [a, B, hmod, hdiv, mul_assoc]
  have ha0 := eq_zero_of_sum_C_mul_eq_zero (B := B) (N := M * towerDeg e t)
    (fun d _ ↦ towerBasis_props he hP d) ha_sum
  intro k hk n hn
  have hlt : n + k * towerDeg e t < M * towerDeg e t := by
    have hk1 : k + 1 ≤ M := hk
    calc n + k * towerDeg e t
        < towerDeg e t + k * towerDeg e t := Nat.add_lt_add_right hn _
      _ = (k + 1) * towerDeg e t := by ring
      _ ≤ M * towerDeg e t := Nat.mul_le_mul_right _ hk1
  have h0 := ha0 (n + k * towerDeg e t) hlt
  have hmod : (n + k * towerDeg e t) % towerDeg e t = n := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
  have hdiv : (n + k * towerDeg e t) / towerDeg e t = k := by
    rw [Nat.add_mul_div_right _ _ hDt_pos, Nat.div_eq_of_lt hn, zero_add]
  simpa only [a, hmod, hdiv] using h0

/-! ### 8. Case 1 Refutation: `ρ(Z_t)` Cannot Have Positive `Y`-Degree -/

private theorem exists_pow_π_mul_eq_map_V {V K : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] {π : V} (hπ : Irreducible π) (p : K[X]) :
    ∃ s : ℕ, ∃ v : V[X],
      Polynomial.C (algebraMap V K (π ^ s)) * p = v.map (algebraMap V K) := by
  have hclear_K : ∀ x : K, ∃ m : ℕ, ∃ v : V,
      algebraMap V K (π ^ m) * x = algebraMap V K v := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := V) x
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero hb) hπ
    refine ⟨m, a * (u⁻¹ : Vˣ), ?_⟩
    have hu0 : algebraMap V K (u : V) ≠ 0 :=
      fun h ↦ u.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
    have hπm0 : algebraMap V K (π ^ m) ≠ 0 :=
      fun h ↦ pow_ne_zero m hπ.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
    rw [map_mul, map_mul, mul_div_assoc', div_eq_iff (mul_ne_zero hu0 hπm0)]
    have hu_inv : algebraMap V K (u⁻¹ : Vˣ) * algebraMap V K (u : V) = 1 := by
      rw [← map_mul]; simp
    calc algebraMap V K (π ^ m) * algebraMap V K a
        = algebraMap V K a * (algebraMap V K (u⁻¹ : Vˣ) * algebraMap V K (u : V)) *
            algebraMap V K (π ^ m) := by rw [hu_inv, mul_one, mul_comm]
      _ = algebraMap V K a * algebraMap V K (u⁻¹ : Vˣ) *
            (algebraMap V K (u : V) * algebraMap V K (π ^ m)) := by ring
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨m₁, q₁, hq₁⟩ := h₁
    obtain ⟨m₂, q₂, hq₂⟩ := h₂
    refine ⟨m₁ + m₂, Polynomial.C (π ^ m₂) * q₁ + Polynomial.C (π ^ m₁) * q₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, ← hq₁, ← hq₂, mul_add]
    have h1 : Polynomial.C (algebraMap V K (π ^ (m₁ + m₂))) =
        Polynomial.C (algebraMap V K (π ^ m₂)) * Polynomial.C (algebraMap V K (π ^ m₁)) := by
      rw [← map_mul, ← map_mul, ← pow_add, add_comm]
    rw [h1]; ring
  | monomial n c =>
    obtain ⟨m, v, hv⟩ := hclear_K c
    refine ⟨m, Polynomial.monomial n v, ?_⟩
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, hv]

/-- **Case 1 refutation**: in any `DiskTower D`, `ρ(Z_t)` must have `Y`-degree `0` (i.e. lie in
`C(κ[X])`). Otherwise, expanding a lift `W ∈ D.A` of `C T.w` in the tower basis and reducing
modulo `π` forces either `T.w ∈ C_t` (contradicting `T.hw_not_mem`) or a smaller denominator
exponent (contradicting minimality). -/
public theorem false_of_not_C_rho_Z {V K κ : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] [Field κ] [CharZero κ]
    {D : DvrPlaneRing V K κ} (T : DiskTower D)
    (hdeg : 0 < (D.ρ ⟨T.Z T.t, T.hZ_mem T.t le_rfl⟩).natDegree) : False := by
  classical
  let Dt : ℕ := towerDeg T.e T.t
  have het : ∀ i < T.t, 0 < T.e i := fun i hi ↦ T.he_pos hi
  have hDt_pos : 0 < Dt := towerDeg_pos het
  obtain ⟨W, hW_ρ⟩ := D.hρ_surj (Polynomial.C T.w)
  let M : ℕ := W.1.natDegree / Dt + 1
  have hM_bound : ∀ j ≥ M * Dt, W.1.coeff j = 0 := fun j hj ↦ by
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hlt : W.1.natDegree < M * Dt := by
      have := Nat.lt_div_mul_add hDt_pos (a := W.1.natDegree)
      dsimp only [M]; nlinarith
    exact lt_of_lt_of_le hlt hj
  have hZ_props : ∀ i ≤ T.t, (T.Z i).natDegree = towerDeg T.e i ∧
      IsUnit (T.Z i).leadingCoeff := fun i hi ↦ by
    refine ⟨T.Z_natDegree hi, ?_⟩
    rw [T.Z_leadingCoeff hi, map_pow]
    exact Polynomial.isUnit_C.mpr (IsUnit.inv (IsUnit.pow _ (Ne.isUnit D.πK_ne_zero)))
  obtain ⟨u, hW_exp⟩ := exists_tower_expansion het hZ_props W.1 hM_bound
  let P_clear : ℕ → Prop := fun s ↦ ∀ k < M, ∀ n < Dt, ∃ v : V[X],
    Polynomial.C (algebraMap V K (D.π ^ s)) * u k n = v.map (algebraMap V K)
  have hex_clear : ∃ s, P_clear s := by
    let sFn : ℕ × ℕ → ℕ := fun p ↦
      Classical.choose (exists_pow_π_mul_eq_map_V D.hπ (u p.1 p.2))
    let vFn : ℕ × ℕ → V[X] := fun p ↦
      Classical.choose (Classical.choose_spec (exists_pow_π_mul_eq_map_V D.hπ (u p.1 p.2)))
    have hvFn : ∀ p, Polynomial.C (algebraMap V K (D.π ^ sFn p)) * u p.1 p.2 =
        (vFn p).map (algebraMap V K) :=
      fun p ↦ Classical.choose_spec
        (Classical.choose_spec (exists_pow_π_mul_eq_map_V D.hπ (u p.1 p.2)))
    let S : ℕ := (Finset.range M ×ˢ Finset.range Dt).sup sFn
    refine ⟨S, fun k hk n hn ↦ ?_⟩
    have hle : sFn (k, n) ≤ S :=
      Finset.le_sup (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hn⟩)
    refine ⟨Polynomial.C (D.π ^ (S - sFn (k, n))) * vFn (k, n), ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_C, ← hvFn (k, n), ← mul_assoc, ← map_mul,
      ← map_mul,
      ← pow_add, Nat.sub_add_cancel hle]
  let s : ℕ := Nat.find hex_clear
  have hs : P_clear s := Nat.find_spec hex_clear
  have hmin : ∀ s' < s, ¬ P_clear s' := fun s' hs' ↦ Nat.find_min hex_clear hs'
  let v : ℕ → ℕ → V[X] := fun k n ↦
    if h : k < M ∧ n < Dt then Classical.choose (hs k h.1 n h.2) else 0
  have hv : ∀ k < M, ∀ n < Dt, Polynomial.C (algebraMap V K (D.π ^ s)) * u k n =
      (v k n).map (algebraMap V K) := fun k hk n hn ↦ by
    have hcond : k < M ∧ n < Dt := ⟨hk, hn⟩
    simp only [v, hcond]
    exact Classical.choose_spec (hs k hk n hn)
  have hmonom_ρ : ∀ n, ∃ hmem : monomProd T.e T.Z T.t n ∈ D.A,
      D.ρ ⟨monomProd T.e T.Z T.t n, hmem⟩ = Polynomial.C (monomProd T.e T.z T.t n) :=
    fun n ↦ DiskTower.ρ_monomProd_eq (fun i hi ↦ T.hZ_mem i (le_of_lt hi))
      (fun i hi ↦ T.hρZ i hi) n
  have hA_eq : (⟨D.embedVX (Polynomial.C (D.π ^ s)), D.embedVX_mem _⟩ : D.A) * W =
      ∑ k ∈ Finset.range M, ∑ n ∈ Finset.range Dt,
        ⟨D.embedVX (v k n), D.embedVX_mem _⟩ *
          ⟨monomProd T.e T.Z T.t n, (hmonom_ρ n).1⟩ *
          ⟨T.Z T.t, T.hZ_mem T.t le_rfl⟩ ^ k := by
    apply Subtype.ext
    rw [← Subalgebra.val_apply D.A, ← Subalgebra.val_apply D.A]
    simp only [map_mul, map_sum, map_pow, Subalgebra.val_apply, D.embedVX_apply]
    conv_lhs => rw [hW_exp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_pow, Polynomial.map_C,
      hv k (Finset.mem_range.mp hk) n (Finset.mem_range.mp hn)]
  let H : κ[X][X] := D.ρ ⟨T.Z T.t, T.hZ_mem T.t le_rfl⟩
  let b : ℕ → κ[X] := fun k ↦
    ∑ n ∈ Finset.range Dt, ((v k n).map D.res).comp D.f * monomProd T.e T.z T.t n
  let P : κ[X][X] := ∑ k ∈ Finset.range M, Polynomial.C (b k) * Polynomial.X ^ k
  have hρ_eq : Polynomial.C (Polynomial.C (D.res (D.π ^ s))) * Polynomial.C T.w = P.comp H := by
    have h1 := congrArg D.ρ hA_eq
    rw [map_mul, D.ρ_embedVX, Polynomial.map_C, Polynomial.C_comp, hW_ρ] at h1
    rw [h1, map_sum]
    have hP_comp : P.comp H = ∑ k ∈ Finset.range M, Polynomial.C (b k) * H ^ k := by
      simp only [P, Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [hP_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum]
    have hb_C : Polynomial.C (b k) = ∑ n ∈ Finset.range Dt,
        Polynomial.C (((v k n).map D.res).comp D.f) * Polynomial.C (monomProd T.e T.z T.t n) := by
      simp only [b, map_sum, map_mul]
    rw [hb_C, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, map_mul, map_pow, D.ρ_embedVX, (hmonom_ρ n).2]
  have hP_coeff : ∀ k < M, P.coeff k = b k := fun k hk ↦ by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk'; exact (hk' (Finset.mem_range.mpr hk)).elim
  rcases Nat.eq_zero_or_pos s with hs0 | hspos
  · rw [hs0, pow_zero, map_one, map_one, map_one, one_mul] at hρ_eq
    have hP_deg0 : P.natDegree = 0 := by
      have h1 : (P.comp H).natDegree = 0 := by rw [← hρ_eq, Polynomial.natDegree_C]
      rw [Polynomial.natDegree_comp] at h1
      rcases Nat.mul_eq_zero.mp h1 with hP0 | hH0
      · exact hP0
      · exact absurd hH0 (Nat.ne_of_gt hdeg)
    have hP_eqC : P = Polynomial.C (b 0) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hP_deg0, hP_coeff 0 (Nat.succ_pos _)]
    rw [hP_eqC, Polynomial.C_comp] at hρ_eq
    have hw_eq : T.w = b 0 := Polynomial.C_injective hρ_eq
    have hb0_mem : b 0 ∈ D.towerSubalg T.z T.t :=
      Subalgebra.sum_mem _ fun n _ ↦ mul_mem (D.mem_towerSubalg_of_comp_f T.z T.t _)
        (Subalgebra.prod_mem _ fun i hi ↦
          pow_mem (D.mem_towerSubalg_of_lt T.z (Finset.mem_range.mp hi)) _)
    exact T.hw_not_mem (hw_eq ▸ hb0_mem)
  · let s' := s - 1
    have hs_eq : s = s' + 1 := by omega
    rw [hs_eq, map_pow, D.res_π, zero_pow (Nat.succ_ne_zero s'), map_zero, map_zero,
      zero_mul] at hρ_eq
    have hP0 : P = 0 := by
      by_contra hPne
      by_cases hd0 : P.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.C_comp] at hρ_eq
        have hc0 : P.coeff 0 = 0 := Polynomial.C_injective (by simpa using hρ_eq.symm)
        exact hPne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc0, map_zero])
      · have h1 : (P.comp H).natDegree = 0 := by rw [← hρ_eq, Polynomial.natDegree_zero]
        rw [Polynomial.natDegree_comp] at h1
        have : 0 < P.natDegree * H.natDegree := Nat.mul_pos (Nat.pos_of_ne_zero hd0) hdeg
        omega
    obtain ⟨bt, hbt⟩ := T.towerField_basis T.t le_rfl
    have hres_zero : ∀ k < M, ∀ n < Dt, (v k n).map D.res = 0 := by
      intro k hk n hn
      have hbk : b k = 0 := by rw [← hP_coeff k hk, hP0, Polynomial.coeff_zero]
      have hcomb : ∑ m : Fin Dt, D.ι ((v k m.1).map D.res) • bt m = 0 := by
        apply Subtype.ext
        have hcoe : ((∑ m : Fin Dt, D.ι ((v k m.1).map D.res) • bt m :
            D.towerField T.z T.t) : RatFunc κ) =
            ∑ m : Fin Dt, (D.ι ((v k m.1).map D.res) : RatFunc κ) * (bt m : RatFunc κ) := by
          simp [Algebra.smul_def]
        rw [hcoe]
        have hsum_eq : ∑ m : Fin Dt, (D.ι ((v k m.1).map D.res) : RatFunc κ) *
            (bt m : RatFunc κ) = algebraMap κ[X] (RatFunc κ) (b k) := by
          simp only [b, map_sum, map_mul, D.ι_val, hbt]
          rw [Fin.sum_univ_eq_sum_range (fun m ↦ algebraMap κ[X] (RatFunc κ)
            (((v k m).map D.res).comp D.f) *
            algebraMap κ[X] (RatFunc κ) (monomProd T.e T.z T.t m))]
        rw [hsum_eq, hbk, map_zero]; rfl
      have hli := Fintype.linearIndependent_iff.mp bt.linearIndependent _ hcomb ⟨n, hn⟩
      exact D.ι_injective (hli.trans (map_zero D.ι).symm)
    have hclear_pred : P_clear s' := by
      intro k hk n hn
      have hv_div : ∀ j, D.π ∣ (v k n).coeff j := fun j ↦ by
        have hcj : D.res ((v k n).coeff j) = 0 := by
          rw [← Polynomial.coeff_map, hres_zero k hk n hn, Polynomial.coeff_zero]
        have hmem : (v k n).coeff j ∈ Ideal.span {D.π} := by
          rw [← D.hker]; exact hcj
        exact Ideal.mem_span_singleton.mp hmem
      let q : V[X] := ∑ j ∈ (v k n).support,
        Polynomial.monomial j (Classical.choose (hv_div j))
      have hv_eq : v k n = Polynomial.C D.π * q := by
        ext j
        rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
        by_cases hj : j ∈ (v k n).support
        · rw [Finset.sum_eq_single j]
          · rw [Polynomial.coeff_monomial_same]; exact Classical.choose_spec (hv_div j)
          · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
          · intro h'; exact (h' hj).elim
        · rw [Polynomial.notMem_support_iff.mp hj]
          have h0 : ∀ i ∈ (v k n).support,
              (Polynomial.monomial i (Classical.choose (hv_div i))).coeff j = 0 := fun i hi ↦ by
            simp [Polynomial.coeff_monomial, show i ≠ j from fun h ↦ hj (h ▸ hi)]
          rw [Finset.sum_eq_zero h0, mul_zero]
      refine ⟨q, ?_⟩
      have hmul := hv k hk n hn
      rw [hv_eq, Polynomial.map_mul, Polynomial.map_C, hs_eq, pow_succ', map_mul, map_mul,
        mul_assoc] at hmul
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr D.πK_ne_zero) hmul
    exact hmin s' (by omega) hclear_pred

/-! ### 9. Generic Carry-Over and Product Expansion Over a Base Ring -/

private theorem prod_pow_split {S : Type*} [CommRing S] (Z : ℕ → S) {t j : ℕ} (hj : j < t)
    {exp : ℕ → ℕ} {e : ℕ → ℕ} (hle : e j ≤ exp j) :
    ∏ i ∈ Finset.range t, (Z i) ^ (exp i) =
      (Z j) ^ (e j) * ∏ i ∈ Finset.range t, (Z i) ^ (if i = j then exp i - e j else exp i) := by
  have hj_mem : j ∈ Finset.range t := Finset.mem_range.mpr hj
  rw [← Finset.mul_prod_erase _ _ hj_mem]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ hj_mem]
  simp only [↓reduceIte]
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]

private theorem prod_pow_add_one {S : Type*} [CommRing S] (Z : ℕ → S) {t k : ℕ} (hk : k < t)
    (exp : ℕ → ℕ) :
    Z k * ∏ i ∈ Finset.range t, (Z i) ^ (exp i) =
      ∏ i ∈ Finset.range t, (Z i) ^ (if i = k then exp i + 1 else exp i) := by
  have hk_mem : k ∈ Finset.range t := Finset.mem_range.mpr hk
  rw [← Finset.mul_prod_erase _ _ hk_mem]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ hk_mem]
  simp only [↓reduceIte]
  rw [← mul_assoc, pow_succ']
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]

private theorem monomProd_mul_prod_pow {S : Type*} [CommRing S] (e : ℕ → ℕ) (Z : ℕ → S)
    {t k : ℕ} (hk : k ≤ t) (exp : ℕ → ℕ) (m : ℕ) :
    monomProd e Z k m * ∏ i ∈ Finset.range t, (Z i) ^ (exp i) =
      ∏ i ∈ Finset.range t,
        (Z i) ^ (exp i + if i < k then towerDigit e i m else 0) := by
  have hmon : monomProd e Z k m =
      ∏ i ∈ Finset.range t, (Z i) ^ (if i < k then towerDigit e i m else 0) := by
    rw [monomProd_eq, ← Finset.prod_subset (Finset.range_mono hk)]
    · refine Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
    · intro i _ hi
      have hge : ¬ i < k := fun h ↦ hi (Finset.mem_range.mpr h)
      simp [hge]
  rw [hmon, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ by rw [add_comm, pow_add]

/-- **Generic carry-over expansion**: given tower relations in `S` over `ι : R →+* S` with
uniformizer `πR ∈ R` killed by `ψ : R →+* L`, every monomial `∏ (Z i)^(exp i)` expands as
a linear combination of `monomProd e Z t n` (`n < D_t`) over `R` PLUS `πR` times higher powers of
`Z t` (with `k < W(exp) / D_t`), such that the constant-in-`Z_t` coefficients `a0` simultaneously
match the exact reduction for every `zL : ℕ → L` satisfying the mod-`πR` relations. -/
public theorem exists_carry_expansion {R S L : Type*} [CommRing R] [CommRing S] [CommRing L]
    (ι : R →+* S) (ψ : R →+* L) (πR : R) (hψπ : ψ πR = 0)
    {t : ℕ} {e r : ℕ → ℕ} (he : ∀ j < t, 2 ≤ e j)
    (hr : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ r j)
    (Z : ℕ → S) (cR : ℕ → ℕ → R)
    (hrel : ∀ j < t, ι (πR ^ r (j + 1)) * Z (j + 1) = (Z j) ^ (e j) +
      ∑ n ∈ Finset.range (towerDeg e (j + 1)), ι (cR j n) * monomProd e Z (j + 1) n)
    (exp : ℕ → ℕ) :
    ∃ (a0 : ℕ → R) (b : ℕ → ℕ → R),
      ∏ i ∈ Finset.range t, (Z i) ^ (exp i) =
        (∑ n ∈ Finset.range (towerDeg e t), ι (a0 n) * monomProd e Z t n) +
        ι πR * ∑ k ∈ Finset.range
            ((∑ i ∈ Finset.range t, exp i * towerDeg e i) / towerDeg e t),
          ∑ n ∈ Finset.range (towerDeg e t),
            ι (b k n) * monomProd e Z t n * (Z t) ^ (k + 1) ∧
      ∀ zL : ℕ → L,
        (∀ j < t, (zL j) ^ (e j) + ∑ n ∈ Finset.range (towerDeg e (j + 1)),
          ψ (cR j n) * monomProd e zL (j + 1) n = 0) →
        ∏ i ∈ Finset.range t, (zL i) ^ (exp i) =
          ∑ n ∈ Finset.range (towerDeg e t), ψ (a0 n) * monomProd e zL t n := by
  classical
  let Dt : ℕ := towerDeg e t
  have het : ∀ i < t, 0 < e i := fun i hi ↦ lt_of_lt_of_le (by omega) (he i hi)
  have hDt_pos : 0 < Dt := towerDeg_pos het
  let W : (ℕ → ℕ) → ℕ := fun f ↦ ∑ i ∈ Finset.range t, f i * towerDeg e i
  let Ssum : (ℕ → ℕ) → ℕ := fun f ↦ ∑ i ∈ Finset.range t, f i
  let B : ℕ := (∑ i ∈ Finset.range t, e i) + 1
  let μ : (ℕ → ℕ) → ℕ := fun f ↦ B * W f + Ssum f
  have hmain : ∀ N : ℕ, ∀ f : ℕ → ℕ, μ f = N →
      ∃ (a0 : ℕ → R) (b : ℕ → ℕ → R),
        ∏ i ∈ Finset.range t, (Z i) ^ (f i) =
          (∑ n ∈ Finset.range Dt, ι (a0 n) * monomProd e Z t n) +
          ι πR * ∑ k ∈ Finset.range (W f / Dt), ∑ n ∈ Finset.range Dt,
            ι (b k n) * monomProd e Z t n * (Z t) ^ (k + 1) ∧
        ∀ zL : ℕ → L,
          (∀ j < t, (zL j) ^ (e j) + ∑ n ∈ Finset.range (towerDeg e (j + 1)),
            ψ (cR j n) * monomProd e zL (j + 1) n = 0) →
          ∏ i ∈ Finset.range t, (zL i) ^ (f i) =
            ∑ n ∈ Finset.range Dt, ψ (a0 n) * monomProd e zL t n := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro f hfμ
      by_cases hred : ∀ j < t, f j < e j
      · obtain ⟨hWlt, hdig⟩ := towerDigit_of_sum hred
        have hWdiv : W f / Dt = 0 := Nat.div_eq_of_lt hWlt
        have hmonZ : monomProd e Z t (W f) = ∏ i ∈ Finset.range t, (Z i) ^ (f i) := by
          rw [monomProd_eq]
          exact Finset.prod_congr rfl fun i hi ↦ by rw [hdig i (Finset.mem_range.mp hi)]
        refine ⟨fun n ↦ if n = W f then 1 else 0, fun _ _ ↦ 0, ?_, ?_⟩
        · rw [hWdiv, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
            Finset.sum_eq_single (W f)]
          · simp [hmonZ]
          · intro n _ hne; simp [hne]
          · intro h'; exact (h' (Finset.mem_range.mpr hWlt)).elim
        · intro zL _
          have hmonL : monomProd e zL t (W f) = ∏ i ∈ Finset.range t, (zL i) ^ (f i) := by
            rw [monomProd_eq]
            exact Finset.prod_congr rfl fun i hi ↦ by rw [hdig i (Finset.mem_range.mp hi)]
          rw [Finset.sum_eq_single (W f)]
          · simp [hmonL]
          · intro n _ hne; simp [hne]
          · intro h'; exact (h' (Finset.mem_range.mpr hWlt)).elim
      · push Not at hred
        obtain ⟨j, hjt, hge⟩ := hred
        let fBase : ℕ → ℕ := fun i ↦ if i = j then f i - e j else f i
        have hW_split : W f = W fBase + towerDeg e (j + 1) := by
          have hj_mem : j ∈ Finset.range t := Finset.mem_range.mpr hjt
          simp only [W, ← Finset.add_sum_erase _ _ hj_mem, fBase, ↓reduceIte, towerDeg_succ]
          have hsum_er : ∑ i ∈ (Finset.range t).erase j, f i * towerDeg e i =
              ∑ i ∈ (Finset.range t).erase j,
                (if i = j then f i - e j else f i) * towerDeg e i :=
            Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
          rw [hsum_er]
          have hmul_sub : (f j - e j) * towerDeg e j + e j * towerDeg e j =
              f j * towerDeg e j := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hge]
          omega
        have hS_split : Ssum f = Ssum fBase + e j := by
          have hj_mem : j ∈ Finset.range t := Finset.mem_range.mpr hjt
          simp only [Ssum, ← Finset.add_sum_erase _ _ hj_mem, fBase, ↓reduceIte]
          have hsum_er : ∑ i ∈ (Finset.range t).erase j, f i =
              ∑ i ∈ (Finset.range t).erase j, (if i = j then f i - e j else f i) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
          rw [hsum_er]; omega
        have hr1 : 1 ≤ r (j + 1) := hr (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hjt
        -- Part 1: Carry term `ι (πR ^ r (j + 1)) * Z (j + 1) * ∏ (Z i)^(fBase i)`
        have hcarry : ∃ (a0C : ℕ → R) (bC : ℕ → ℕ → R),
            ι (πR ^ r (j + 1)) * Z (j + 1) * ∏ i ∈ Finset.range t, (Z i) ^ (fBase i) =
              (∑ n ∈ Finset.range Dt, ι (a0C n) * monomProd e Z t n) +
              ι πR * ∑ k ∈ Finset.range (W f / Dt), ∑ n ∈ Finset.range Dt,
                ι (bC k n) * monomProd e Z t n * (Z t) ^ (k + 1) ∧
            ∀ n, ψ (a0C n) = 0 := by
          by_cases hj1 : j + 1 < t
          · let fCarry : ℕ → ℕ := fun i ↦ if i = j + 1 then fBase i + 1 else fBase i
            have hW_C : W fCarry = W f := by
              have hj1_mem : j + 1 ∈ Finset.range t := Finset.mem_range.mpr hj1
              rw [hW_split]
              simp only [W, ← Finset.add_sum_erase _ _ hj1_mem, fCarry, ↓reduceIte]
              have hsum_er : ∑ i ∈ (Finset.range t).erase (j + 1),
                  (if i = j + 1 then fBase i + 1 else fBase i) * towerDeg e i =
                  ∑ i ∈ (Finset.range t).erase (j + 1), fBase i * towerDeg e i :=
                Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
              rw [hsum_er, Nat.add_mul, one_mul]; omega
            have hS_C : Ssum fCarry = Ssum fBase + 1 := by
              have hj1_mem : j + 1 ∈ Finset.range t := Finset.mem_range.mpr hj1
              simp only [Ssum, ← Finset.add_sum_erase _ _ hj1_mem, fCarry, ↓reduceIte]
              have hsum_er : ∑ i ∈ (Finset.range t).erase (j + 1),
                  (if i = j + 1 then fBase i + 1 else fBase i) =
                  ∑ i ∈ (Finset.range t).erase (j + 1), fBase i :=
                Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
              rw [hsum_er]; omega
            have hμ_C : μ fCarry < N := by
              have he2 : 2 ≤ e j := he j hjt
              rw [← hfμ]; simp only [μ, hW_C, hS_C, hS_split]; omega
            obtain ⟨a0', b', hEq', _⟩ := ih (μ fCarry) hμ_C fCarry rfl
            refine ⟨fun n ↦ πR ^ r (j + 1) * a0' n,
              fun k n ↦ πR ^ r (j + 1) * b' k n, ?_, ?_⟩
            · rw [mul_assoc, prod_pow_add_one Z hj1 fBase, hEq', hW_C, mul_add, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun n _ ↦ by rw [map_mul, mul_assoc]
              · rw [mul_left_comm, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ ↦ by rw [map_mul]; ring
            · intro n
              rw [map_mul, map_pow, hψπ, zero_pow (by omega), zero_mul]
          · have hjt_eq : j + 1 = t := by omega
            have hμ_B : μ fBase < N := by
              have hposD : 0 < towerDeg e (j + 1) := by rw [hjt_eq]; exact hDt_pos
              have he2 : 2 ≤ e j := he j hjt
              rw [← hfμ]; simp only [μ, hW_split, hS_split]; nlinarith
            obtain ⟨a0B, bB, hEqB, _⟩ := ih (μ fBase) hμ_B fBase rfl
            have hW_div : W f / Dt = W fBase / Dt + 1 := by
              rw [hW_split, hjt_eq, Nat.add_div_right _ hDt_pos]
            refine ⟨fun _ ↦ 0,
              fun k n ↦ if k = 0 then πR ^ (r t - 1) * a0B n else πR ^ r t * bB (k - 1) n,
              ?_, fun _ ↦ map_zero ψ⟩
            have hπ_split : πR ^ r t = πR * πR ^ (r t - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (hjt_eq ▸ hr1)]
            rw [hjt_eq, hEqB, hW_div, Finset.sum_range_succ']
            have h0sum : ∑ n ∈ Finset.range Dt, ι (0 : R) * monomProd e Z t n = 0 := by simp
            rw [h0sum, zero_add]
            have hterm0 : ∑ n ∈ Finset.range Dt,
                ι (if (0 : ℕ) = 0 then πR ^ (r t - 1) * a0B n else πR ^ r t * bB (0 - 1) n) *
                  monomProd e Z t n * (Z t) ^ (0 + 1) =
                ∑ n ∈ Finset.range Dt,
                  ι (πR ^ (r t - 1) * a0B n) * monomProd e Z t n * Z t := by
              refine Finset.sum_congr rfl fun n _ ↦ by simp
            have htermS : ∑ k ∈ Finset.range (W fBase / Dt), ∑ n ∈ Finset.range Dt,
                ι (if k + 1 = 0 then πR ^ (r t - 1) * a0B n else
                    πR ^ r t * bB (k + 1 - 1) n) *
                  monomProd e Z t n * (Z t) ^ (k + 1 + 1) =
                ∑ k ∈ Finset.range (W fBase / Dt), ∑ n ∈ Finset.range Dt,
                  ι (πR ^ r t * bB k n) * monomProd e Z t n * (Z t) ^ (k + 2) := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ by simp
            rw [hterm0, htermS]
            conv_rhs => rw [add_comm]
            rw [mul_add, mul_add]
            congr 1
            · rw [hπ_split, map_mul, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ ↦ by rw [map_mul]; ring
            · calc ι (πR ^ r t) * Z t * (ι πR * ∑ k ∈ Finset.range (W fBase / Dt),
                    ∑ n ∈ Finset.range Dt, ι (bB k n) * monomProd e Z t n * (Z t) ^ (k + 1))
                  = ι πR * (ι (πR ^ r t) * Z t * ∑ k ∈ Finset.range (W fBase / Dt),
                      ∑ n ∈ Finset.range Dt,
                        ι (bB k n) * monomProd e Z t n * (Z t) ^ (k + 1)) := by ring
                _ = ι πR * ∑ k ∈ Finset.range (W fBase / Dt),
                      ι (πR ^ r t) * Z t * ∑ n ∈ Finset.range Dt,
                        ι (bB k n) * monomProd e Z t n * (Z t) ^ (k + 1) := by
                    rw [Finset.mul_sum]
                _ = ι πR * ∑ k ∈ Finset.range (W fBase / Dt), ∑ n ∈ Finset.range Dt,
                      ι (πR ^ r t * bB k n) * monomProd e Z t n * (Z t) ^ (k + 2) := by
                    congr 1
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun n _ ↦ by
                      rw [map_mul, pow_succ (Z t) (k + 1)]; ring
        obtain ⟨a0C, bC, hEqC, hψC⟩ := hcarry
        -- Part 2: Subtraction sum over `m < D_{j+1}`
        let fSub : ℕ → ℕ → ℕ := fun m i ↦
          fBase i + if i < j + 1 then towerDigit e i m else 0
        have hSub_spec : ∀ m < towerDeg e (j + 1),
            W (fSub m) = W fBase + m ∧ W (fSub m) < W f ∧ μ (fSub m) < N := by
          intro m hm
          have hW_m : W (fSub m) = W fBase + m := by
            have hadd : W (fSub m) = W fBase +
                ∑ i ∈ Finset.range t, (if i < j + 1 then towerDigit e i m else 0) *
                  towerDeg e i := by
              simp only [W, fSub, Nat.add_mul, Finset.sum_add_distrib]
            have hsum_j : ∑ i ∈ Finset.range t,
                (if i < j + 1 then towerDigit e i m else 0) * towerDeg e i =
                ∑ i ∈ Finset.range (j + 1), towerDigit e i m * towerDeg e i := by
              rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hjt))]
              · refine Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
              · intro i _ hi
                have hge' : ¬ i < j + 1 := fun h ↦ hi (Finset.mem_range.mpr h)
                simp [hge']
            rw [hadd, hsum_j, sum_towerDigit_mul_towerDeg
              (fun i hi ↦ het i (lt_of_lt_of_le hi hjt)) hm]
          have hW_lt : W (fSub m) < W f := by rw [hW_m, hW_split]; omega
          have hS_lt : Ssum (fSub m) < Ssum fBase + B := by
            have hadd : Ssum (fSub m) = Ssum fBase +
                ∑ i ∈ Finset.range t, (if i < j + 1 then towerDigit e i m else 0) := by
              simp only [Ssum, fSub, Finset.sum_add_distrib]
            have hle_sum : ∑ i ∈ Finset.range t, (if i < j + 1 then towerDigit e i m else 0) ≤
                ∑ i ∈ Finset.range t, e i := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              split_ifs
              · exact le_of_lt (towerDigit_lt (het i (Finset.mem_range.mp hi)) m)
              · exact Nat.zero_le _
            rw [hadd]; dsimp only [B]; omega
          have hμ_lt : μ (fSub m) < N := by
            rw [← hfμ]; simp only [μ]
            have hW1 : W (fSub m) + 1 ≤ W f := hW_lt
            have hS1 : Ssum fBase ≤ Ssum f := by omega
            nlinarith
          exact ⟨hW_m, hW_lt, hμ_lt⟩
        have hSub_ih : ∀ m < towerDeg e (j + 1),
            ∃ (a0S : ℕ → R) (bS : ℕ → ℕ → R),
              ∏ i ∈ Finset.range t, (Z i) ^ (fSub m i) =
                (∑ n ∈ Finset.range Dt, ι (a0S n) * monomProd e Z t n) +
                ι πR * ∑ k ∈ Finset.range (W (fSub m) / Dt), ∑ n ∈ Finset.range Dt,
                  ι (bS k n) * monomProd e Z t n * (Z t) ^ (k + 1) ∧
              ∀ zL : ℕ → L,
                (∀ j' < t, (zL j') ^ (e j') + ∑ n ∈ Finset.range (towerDeg e (j' + 1)),
                  ψ (cR j' n) * monomProd e zL (j' + 1) n = 0) →
                ∏ i ∈ Finset.range t, (zL i) ^ (fSub m i) =
                  ∑ n ∈ Finset.range Dt, ψ (a0S n) * monomProd e zL t n :=
          fun m hm ↦ ih (μ (fSub m)) (hSub_spec m hm).2.2 (fSub m) rfl
        let a0S : ℕ → ℕ → R := fun m ↦
          if hm : m < towerDeg e (j + 1) then Classical.choose (hSub_ih m hm) else fun _ ↦ 0
        let bS : ℕ → ℕ → ℕ → R := fun m ↦
          if hm : m < towerDeg e (j + 1) then
            Classical.choose (Classical.choose_spec (hSub_ih m hm))
          else fun _ _ ↦ 0
        have hSub_eqZ : ∀ m < towerDeg e (j + 1),
            ∏ i ∈ Finset.range t, (Z i) ^ (fSub m i) =
              (∑ n ∈ Finset.range Dt, ι (a0S m n) * monomProd e Z t n) +
              ι πR * ∑ k ∈ Finset.range (W f / Dt), ∑ n ∈ Finset.range Dt,
                ι (if k < W (fSub m) / Dt then bS m k n else 0) *
                  monomProd e Z t n * (Z t) ^ (k + 1) := fun m hm ↦ by
          have hspec := Classical.choose_spec (Classical.choose_spec (hSub_ih m hm))
          have hdiv_le : W (fSub m) / Dt ≤ W f / Dt :=
            Nat.div_le_div_right (le_of_lt (hSub_spec m hm).2.1)
          have hpad : ∑ k ∈ Finset.range (W f / Dt), ∑ n ∈ Finset.range Dt,
              ι (if k < W (fSub m) / Dt then bS m k n else 0) *
                monomProd e Z t n * (Z t) ^ (k + 1) =
              ∑ k ∈ Finset.range (W (fSub m) / Dt), ∑ n ∈ Finset.range Dt,
                ι (bS m k n) * monomProd e Z t n * (Z t) ^ (k + 1) := by
            rw [← Finset.sum_subset (Finset.range_mono hdiv_le)]
            · refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun n _ ↦ by
                simp [Finset.mem_range.mp hk]
            · intro k _ hk
              have hge' : ¬ k < W (fSub m) / Dt := fun h ↦ hk (Finset.mem_range.mpr h)
              simp [hge']
          rw [hpad]
          simpa only [a0S, bS, hm, ↓reduceDIte] using hspec.1
        have hSub_eqL : ∀ m < towerDeg e (j + 1), ∀ zL : ℕ → L,
            (∀ j' < t, (zL j') ^ (e j') + ∑ n ∈ Finset.range (towerDeg e (j' + 1)),
              ψ (cR j' n) * monomProd e zL (j' + 1) n = 0) →
            ∏ i ∈ Finset.range t, (zL i) ^ (fSub m i) =
              ∑ n ∈ Finset.range Dt, ψ (a0S m n) * monomProd e zL t n := fun m hm zL hzL ↦ by
          have hspec := Classical.choose_spec (Classical.choose_spec (hSub_ih m hm))
          simpa only [a0S, hm, ↓reduceDIte] using hspec.2 zL hzL
        refine ⟨fun n ↦ a0C n - ∑ m ∈ Finset.range (towerDeg e (j + 1)), cR j m * a0S m n,
          fun k n ↦ bC k n - ∑ m ∈ Finset.range (towerDeg e (j + 1)),
            cR j m * (if k < W (fSub m) / Dt then bS m k n else 0), ?_, ?_⟩
        · have hZpow : (Z j) ^ (e j) = ι (πR ^ r (j + 1)) * Z (j + 1) -
              ∑ m ∈ Finset.range (towerDeg e (j + 1)),
                ι (cR j m) * monomProd e Z (j + 1) m :=
            eq_sub_of_add_eq (hrel j hjt).symm
          rw [prod_pow_split Z hjt hge, hZpow, sub_mul, Finset.sum_mul, hEqC]
          have hsub_tot : ∑ m ∈ Finset.range (towerDeg e (j + 1)),
              ι (cR j m) * monomProd e Z (j + 1) m *
                ∏ i ∈ Finset.range t, (Z i) ^ (fBase i) =
              (∑ n ∈ Finset.range Dt,
                ι (∑ m ∈ Finset.range (towerDeg e (j + 1)), cR j m * a0S m n) *
                  monomProd e Z t n) +
              ι πR * ∑ k ∈ Finset.range (W f / Dt), ∑ n ∈ Finset.range Dt,
                ι (∑ m ∈ Finset.range (towerDeg e (j + 1)),
                  cR j m * (if k < W (fSub m) / Dt then bS m k n else 0)) *
                  monomProd e Z t n * (Z t) ^ (k + 1) := by
            have h1 : ∀ m ∈ Finset.range (towerDeg e (j + 1)),
                ι (cR j m) * monomProd e Z (j + 1) m *
                  ∏ i ∈ Finset.range t, (Z i) ^ (fBase i) =
                (∑ n ∈ Finset.range Dt, ι (cR j m * a0S m n) * monomProd e Z t n) +
                ι πR * ∑ k ∈ Finset.range (W f / Dt), ∑ n ∈ Finset.range Dt,
                  ι (cR j m * (if k < W (fSub m) / Dt then bS m k n else 0)) *
                    monomProd e Z t n * (Z t) ^ (k + 1) := fun m hm ↦ by
              rw [mul_assoc, monomProd_mul_prod_pow e Z (Nat.succ_le_of_lt hjt) fBase m,
                hSub_eqZ m (Finset.mem_range.mp hm), mul_add, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun n _ ↦ by rw [map_mul, mul_assoc]
              · rw [mul_left_comm, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ ↦ by rw [map_mul]; ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ ↦ by rw [map_sum, Finset.sum_mul]
            · congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ ↦ by
                rw [map_sum, Finset.sum_mul, Finset.sum_mul]
          rw [hsub_tot]
          have hsub_A : (∑ n ∈ Finset.range Dt, ι (a0C n) * monomProd e Z t n) -
              (∑ n ∈ Finset.range Dt,
                ι (∑ m ∈ Finset.range (towerDeg e (j + 1)), cR j m * a0S m n) *
                  monomProd e Z t n) =
              ∑ n ∈ Finset.range Dt,
                ι (a0C n - ∑ m ∈ Finset.range (towerDeg e (j + 1)), cR j m * a0S m n) *
                  monomProd e Z t n := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun n _ ↦ by rw [map_sub, sub_mul]
          have hsub_B : (∑ k ∈ Finset.range (W f / Dt), ∑ n ∈ Finset.range Dt,
                ι (bC k n) * monomProd e Z t n * (Z t) ^ (k + 1)) -
              (∑ k ∈ Finset.range (W f / Dt), ∑ n ∈ Finset.range Dt,
                ι (∑ m ∈ Finset.range (towerDeg e (j + 1)),
                  cR j m * (if k < W (fSub m) / Dt then bS m k n else 0)) *
                  monomProd e Z t n * (Z t) ^ (k + 1)) =
              ∑ k ∈ Finset.range (W f / Dt), ∑ n ∈ Finset.range Dt,
                ι (bC k n - ∑ m ∈ Finset.range (towerDeg e (j + 1)),
                  cR j m * (if k < W (fSub m) / Dt then bS m k n else 0)) *
                  monomProd e Z t n * (Z t) ^ (k + 1) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun n _ ↦ by rw [map_sub]; ring
          rw [← hsub_A, ← hsub_B]; ring
        · intro zL hzL
          have hzL_pow : (zL j) ^ (e j) =
              - ∑ m ∈ Finset.range (towerDeg e (j + 1)),
                ψ (cR j m) * monomProd e zL (j + 1) m :=
            eq_neg_of_add_eq_zero_left (hzL j hjt)
          rw [prod_pow_split zL hjt hge, hzL_pow, neg_mul, Finset.sum_mul]
          have hRHS : ∑ n ∈ Finset.range Dt,
              ψ (a0C n - ∑ m ∈ Finset.range (towerDeg e (j + 1)), cR j m * a0S m n) *
                monomProd e zL t n =
              - ∑ m ∈ Finset.range (towerDeg e (j + 1)),
                ψ (cR j m) * (∑ n ∈ Finset.range Dt, ψ (a0S m n) * monomProd e zL t n) := by
            have h1 : ∀ n ∈ Finset.range Dt,
                ψ (a0C n - ∑ m ∈ Finset.range (towerDeg e (j + 1)), cR j m * a0S m n) *
                  monomProd e zL t n =
                - ∑ m ∈ Finset.range (towerDeg e (j + 1)),
                  ψ (cR j m) * (ψ (a0S m n) * monomProd e zL t n) := fun n _ ↦ by
              rw [map_sub, hψC n, zero_sub, neg_mul, map_sum, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, mul_assoc]
            rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]
          rw [hRHS]
          congr 1
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [← hSub_eqL m (Finset.mem_range.mp hm) zL hzL, mul_assoc,
            monomProd_mul_prod_pow e zL (Nat.succ_le_of_lt hjt) fBase m]
  exact hmain (μ exp) exp rfl

/-- Specialization of `exists_carry_expansion` to the product of two basis monomials
`monomProd e Z t n₁ * monomProd e Z t n₂` (`n₁, n₂ < D_t`); the carry is linear in `Z t`. -/
public theorem exists_monomProd_mul_carry {R S L : Type*} [CommRing R] [CommRing S] [CommRing L]
    (ι : R →+* S) (ψ : R →+* L) (πR : R) (hψπ : ψ πR = 0)
    {t : ℕ} {e r : ℕ → ℕ} (he : ∀ j < t, 2 ≤ e j)
    (hr : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ r j)
    (Z : ℕ → S) (cR : ℕ → ℕ → R)
    (hrel : ∀ j < t, ι (πR ^ r (j + 1)) * Z (j + 1) = (Z j) ^ (e j) +
      ∑ n ∈ Finset.range (towerDeg e (j + 1)), ι (cR j n) * monomProd e Z (j + 1) n)
    {n₁ n₂ : ℕ} (hn₁ : n₁ < towerDeg e t) (hn₂ : n₂ < towerDeg e t) :
    ∃ (a0 b0 : ℕ → R),
      monomProd e Z t n₁ * monomProd e Z t n₂ =
        (∑ l ∈ Finset.range (towerDeg e t), ι (a0 l) * monomProd e Z t l) +
        ι πR * (∑ l ∈ Finset.range (towerDeg e t), ι (b0 l) * monomProd e Z t l) * Z t ∧
      ∀ zL : ℕ → L,
        (∀ j < t, (zL j) ^ (e j) + ∑ n ∈ Finset.range (towerDeg e (j + 1)),
          ψ (cR j n) * monomProd e zL (j + 1) n = 0) →
        monomProd e zL t n₁ * monomProd e zL t n₂ =
          ∑ l ∈ Finset.range (towerDeg e t), ψ (a0 l) * monomProd e zL t l := by
  let exp : ℕ → ℕ := fun i ↦ towerDigit e i n₁ + towerDigit e i n₂
  have het : ∀ i < t, 0 < e i := fun i hi ↦ lt_of_lt_of_le (by omega) (he i hi)
  have hDt_pos : 0 < towerDeg e t := towerDeg_pos het
  have hW : ∑ i ∈ Finset.range t, exp i * towerDeg e i = n₁ + n₂ := by
    simp only [exp, Nat.add_mul, Finset.sum_add_distrib,
      sum_towerDigit_mul_towerDeg het hn₁, sum_towerDigit_mul_towerDeg het hn₂]
  have hdiv_le : (∑ i ∈ Finset.range t, exp i * towerDeg e i) / towerDeg e t ≤ 1 := by
    rw [hW]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hDt_pos).mpr (by omega))
  obtain ⟨a0, b, hEqZ, hEqL⟩ := exists_carry_expansion ι ψ πR hψπ he hr Z cR hrel exp
  have hprodZ : monomProd e Z t n₁ * monomProd e Z t n₂ =
      ∏ i ∈ Finset.range t, (Z i) ^ (exp i) := by
    simp only [monomProd_eq, ← Finset.prod_mul_distrib, exp, pow_add]
  have hprodL : ∀ zL : ℕ → L, monomProd e zL t n₁ * monomProd e zL t n₂ =
      ∏ i ∈ Finset.range t, (zL i) ^ (exp i) := fun zL ↦ by
    simp only [monomProd_eq, ← Finset.prod_mul_distrib, exp, pow_add]
  have hdiv_cases : (∑ i ∈ Finset.range t, exp i * towerDeg e i) / towerDeg e t = 0 ∨
      (∑ i ∈ Finset.range t, exp i * towerDeg e i) / towerDeg e t = 1 := by
    generalize (∑ i ∈ Finset.range t, exp i * towerDeg e i) / towerDeg e t = k at hdiv_le ⊢
    omega
  rcases hdiv_cases with h0 | h1
  · refine ⟨a0, fun _ ↦ 0, ?_, fun zL hzL ↦ (hprodL zL).trans (hEqL zL hzL)⟩
    rw [hprodZ, hEqZ, h0]; simp
  · refine ⟨a0, b 0, ?_, fun zL hzL ↦ (hprodL zL).trans (hEqL zL hzL)⟩
    rw [hprodZ, hEqZ, h1, Finset.sum_range_one, mul_assoc, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun l _ ↦ by simp [pow_one]

/-- **Product expansion in `Z_t` with `ψ`-tracking**: any product of `m` factors
`Z_t + ∑_{n < D_t} ι (d j n) * monomProd e Z t n` with `d j n ∈ R` expands in the tower basis
`monomProd e Z t n * (Z t) ^ k` (`k < m`) with coefficients `c k n ∈ R`, and for every
`zL : ℕ → L` satisfying the mod-`πR` relations, the corresponding monic polynomial in `L[X]`
factors into the matching linear factors. -/
public theorem exists_prod_Z_add_expansion {R S L : Type*} [CommRing R] [CommRing S] [CommRing L]
    (ι : R →+* S) (ψ : R →+* L) (πR : R) (hψπ : ψ πR = 0)
    {t : ℕ} {e r : ℕ → ℕ} (he : ∀ j < t, 2 ≤ e j)
    (hr : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ r j)
    (Z : ℕ → S) (cR : ℕ → ℕ → R)
    (hrel : ∀ j < t, ι (πR ^ r (j + 1)) * Z (j + 1) = (Z j) ^ (e j) +
      ∑ n ∈ Finset.range (towerDeg e (j + 1)), ι (cR j n) * monomProd e Z (j + 1) n)
    (d : ℕ → ℕ → R) (m : ℕ) :
    ∃ c : ℕ → ℕ → R,
      ∏ j ∈ Finset.range m,
          (Z t + ∑ n ∈ Finset.range (towerDeg e t), ι (d j n) * monomProd e Z t n) =
        (Z t) ^ m + ∑ k ∈ Finset.range m, ∑ n ∈ Finset.range (towerDeg e t),
          ι (c k n) * monomProd e Z t n * (Z t) ^ k ∧
      ∀ zL : ℕ → L,
        (∀ j < t, (zL j) ^ (e j) + ∑ n ∈ Finset.range (towerDeg e (j + 1)),
          ψ (cR j n) * monomProd e zL (j + 1) n = 0) →
        Polynomial.X ^ m + ∑ k ∈ Finset.range m,
          Polynomial.C (∑ n ∈ Finset.range (towerDeg e t),
            ψ (c k n) * monomProd e zL t n) * Polynomial.X ^ k =
        ∏ j ∈ Finset.range m, (Polynomial.X +
          Polynomial.C (∑ n ∈ Finset.range (towerDeg e t),
            ψ (d j n) * monomProd e zL t n)) := by
  classical
  let Dt : ℕ := towerDeg e t
  let A : ℕ → ℕ → ℕ → R := fun n₁ n₂ ↦
    if h : n₁ < Dt ∧ n₂ < Dt then
      Classical.choose (exists_monomProd_mul_carry ι ψ πR hψπ he hr Z cR hrel h.1 h.2)
    else fun _ ↦ 0
  let B : ℕ → ℕ → ℕ → R := fun n₁ n₂ ↦
    if h : n₁ < Dt ∧ n₂ < Dt then
      Classical.choose (Classical.choose_spec
        (exists_monomProd_mul_carry ι ψ πR hψπ he hr Z cR hrel h.1 h.2))
    else fun _ ↦ 0
  have hAB_Z : ∀ n₁ < Dt, ∀ n₂ < Dt,
      monomProd e Z t n₁ * monomProd e Z t n₂ =
        (∑ l ∈ Finset.range Dt, ι (A n₁ n₂ l) * monomProd e Z t l) +
        ι πR * (∑ l ∈ Finset.range Dt, ι (B n₁ n₂ l) * monomProd e Z t l) * Z t :=
    fun n₁ h₁ n₂ h₂ ↦ by
      have hspec := Classical.choose_spec (Classical.choose_spec
        (exists_monomProd_mul_carry ι ψ πR hψπ he hr Z cR hrel h₁ h₂))
      simp only [A, B, h₁, h₂, and_self, ↓reduceDIte]
      exact hspec.1
  have hAB_L : ∀ n₁ < Dt, ∀ n₂ < Dt, ∀ zL : ℕ → L,
      (∀ j < t, (zL j) ^ (e j) + ∑ n ∈ Finset.range (towerDeg e (j + 1)),
        ψ (cR j n) * monomProd e zL (j + 1) n = 0) →
      monomProd e zL t n₁ * monomProd e zL t n₂ =
        ∑ l ∈ Finset.range Dt, ψ (A n₁ n₂ l) * monomProd e zL t l :=
    fun n₁ h₁ n₂ h₂ zL hzL ↦ by
      have hspec := Classical.choose_spec (Classical.choose_spec
        (exists_monomProd_mul_carry ι ψ πR hψπ he hr Z cR hrel h₁ h₂))
      simp only [A, h₁, h₂, and_self, ↓reduceDIte]
      exact hspec.2 zL hzL
  induction m with
  | zero => exact ⟨fun _ _ ↦ 0, by simp, fun _ _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨c, hEqZ, hEqL⟩ := ih
    let Em : S := ∑ n' ∈ Finset.range Dt, ι (d m n') * monomProd e Z t n'
    let c' : ℕ → ℕ → R := fun k l ↦
      (if k = m then d m l else 0) +
      (if 1 ≤ k then c (k - 1) l else 0) +
      (if k < m then ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
        c k n * d m n' * A n n' l else 0) +
      (if 1 ≤ k then πR * ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
        c (k - 1) n * d m n' * B n n' l else 0)
    refine ⟨c', ?_, ?_⟩
    · rw [Finset.prod_range_succ, hEqZ]
      have hLHS : ((Z t) ^ m + ∑ k ∈ Finset.range m, ∑ n ∈ Finset.range Dt,
            ι (c k n) * monomProd e Z t n * (Z t) ^ k) * (Z t + Em) =
          (Z t) ^ (m + 1) +
          (∑ l ∈ Finset.range Dt, ι (d m l) * monomProd e Z t l * (Z t) ^ m) +
          (∑ k ∈ Finset.range m, ∑ l ∈ Finset.range Dt,
            ι (c k l) * monomProd e Z t l * (Z t) ^ (k + 1)) +
          (∑ k ∈ Finset.range m, ∑ l ∈ Finset.range Dt,
            ι (∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
              c k n * d m n' * A n n' l) * monomProd e Z t l * (Z t) ^ k) +
          (∑ k ∈ Finset.range m, ∑ l ∈ Finset.range Dt,
            ι (πR * ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
              c k n * d m n' * B n n' l) * monomProd e Z t l * (Z t) ^ (k + 1)) := by
        have h1 : (Z t) ^ m * Em =
            ∑ l ∈ Finset.range Dt, ι (d m l) * monomProd e Z t l * (Z t) ^ m := by
          rw [mul_comm, Finset.sum_mul]
        have h2 : (∑ k ∈ Finset.range m, ∑ n ∈ Finset.range Dt,
              ι (c k n) * monomProd e Z t n * (Z t) ^ k) * Z t =
            ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range Dt,
              ι (c k l) * monomProd e Z t l * (Z t) ^ (k + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ]; ring
        have h3 : (∑ k ∈ Finset.range m, ∑ n ∈ Finset.range Dt,
              ι (c k n) * monomProd e Z t n * (Z t) ^ k) * Em =
            (∑ k ∈ Finset.range m, ∑ l ∈ Finset.range Dt,
              ι (∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
                c k n * d m n' * A n n' l) * monomProd e Z t l * (Z t) ^ k) +
            (∑ k ∈ Finset.range m, ∑ l ∈ Finset.range Dt,
              ι (πR * ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
                c k n * d m n' * B n n' l) * monomProd e Z t l * (Z t) ^ (k + 1)) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hstep : (∑ n ∈ Finset.range Dt,
                ι (c k n) * monomProd e Z t n * (Z t) ^ k) * Em =
              ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
                ((∑ l ∈ Finset.range Dt,
                  ι (c k n * d m n' * A n n' l) * monomProd e Z t l * (Z t) ^ k) +
                 (∑ l ∈ Finset.range Dt,
                  ι (πR * (c k n * d m n' * B n n' l)) *
                    monomProd e Z t l * (Z t) ^ (k + 1))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n' hn' ↦ ?_
            have hmul : ι (c k n) * monomProd e Z t n * (Z t) ^ k *
                (ι (d m n') * monomProd e Z t n') =
                ι (c k n * d m n') * (monomProd e Z t n * monomProd e Z t n') * (Z t) ^ k := by
              rw [map_mul]; ring
            rw [hmul, hAB_Z n (Finset.mem_range.mp hn) n' (Finset.mem_range.mp hn'),
              mul_add, add_mul]
            congr 1
            · rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ ↦ by simp only [map_mul]; ring
            · simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ ↦ by
                simp only [map_mul, pow_succ]; ring
          rw [hstep]
          simp only [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext n'; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_comm]
            simp only [map_sum, Finset.sum_mul]
          · rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext n'; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
        rw [add_mul, mul_add, mul_add, ← pow_succ, h1, h2, h3]; ring
      have hsplit : ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range Dt,
          ι (c' k l) * monomProd e Z t l * (Z t) ^ k =
          (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range Dt,
            ι (if k = m then d m l else 0) * monomProd e Z t l * (Z t) ^ k) +
          (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range Dt,
            ι (if 1 ≤ k then c (k - 1) l else 0) * monomProd e Z t l * (Z t) ^ k) +
          (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range Dt,
            ι (if k < m then ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
              c k n * d m n' * A n n' l else 0) * monomProd e Z t l * (Z t) ^ k) +
          (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range Dt,
            ι (if 1 ≤ k then πR * ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
              c (k - 1) n * d m n' * B n n' l else 0) * monomProd e Z t l * (Z t) ^ k) := by
        simp only [c', map_add, add_mul, Finset.sum_add_distrib]
      have hP1 : ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range Dt,
          ι (if k = m then d m l else 0) * monomProd e Z t l * (Z t) ^ k =
          ∑ l ∈ Finset.range Dt, ι (d m l) * monomProd e Z t l * (Z t) ^ m := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [hkm]
        · intro hm'; exact (hm' (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
      have hP2 : ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range Dt,
          ι (if 1 ≤ k then c (k - 1) l else 0) * monomProd e Z t l * (Z t) ^ k =
          ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range Dt,
            ι (c k l) * monomProd e Z t l * (Z t) ^ (k + 1) := by
        rw [Finset.sum_range_succ']; simp
      have hP3 : ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range Dt,
          ι (if k < m then ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
            c k n * d m n' * A n n' l else 0) * monomProd e Z t l * (Z t) ^ k =
          ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range Dt,
            ι (∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
              c k n * d m n' * A n n' l) * monomProd e Z t l * (Z t) ^ k := by
        rw [Finset.sum_range_succ]
        have hzero : ∑ l ∈ Finset.range Dt,
            ι (if m < m then ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
              c m n * d m n' * A n n' l else 0) * monomProd e Z t l * (Z t) ^ m = 0 := by simp
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l _ ↦ by
          simp [Finset.mem_range.mp hk]
      have hP4 : ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range Dt,
          ι (if 1 ≤ k then πR * ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
            c (k - 1) n * d m n' * B n n' l else 0) * monomProd e Z t l * (Z t) ^ k =
          ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range Dt,
            ι (πR * ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
              c k n * d m n' * B n n' l) * monomProd e Z t l * (Z t) ^ (k + 1) := by
        rw [Finset.sum_range_succ']; simp
      rw [hLHS, hsplit, hP1, hP2, hP3, hP4]
      ring
    · intro zL hzL
      let γ : ℕ → L := fun k ↦ ∑ n ∈ Finset.range Dt, ψ (c k n) * monomProd e zL t n
      let δ : L := ∑ n ∈ Finset.range Dt, ψ (d m n) * monomProd e zL t n
      have hprod_γδ : ∀ k, ∑ l ∈ Finset.range Dt,
          ψ (∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
            c k n * d m n' * A n n' l) * monomProd e zL t l = γ k * δ := fun k ↦ by
        dsimp only [γ, δ]
        rw [Finset.sum_mul]
        conv_rhs =>
          arg 2; ext n; rw [Finset.mul_sum]
        have hrew : ∀ n ∈ Finset.range Dt, ∀ n' ∈ Finset.range Dt,
            ψ (c k n) * monomProd e zL t n * (ψ (d m n') * monomProd e zL t n') =
            ∑ l ∈ Finset.range Dt,
              ψ (c k n * d m n' * A n n' l) * monomProd e zL t l := fun n hn n' hn' ↦ by
          have h1 : ψ (c k n) * monomProd e zL t n * (ψ (d m n') * monomProd e zL t n') =
              ψ (c k n * d m n') * (monomProd e zL t n * monomProd e zL t n') := by
            rw [map_mul]; ring
          rw [h1, hAB_L n (Finset.mem_range.mp hn) n' (Finset.mem_range.mp hn') zL hzL,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by simp only [map_mul]; ring
        symm
        calc ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
              ψ (c k n) * monomProd e zL t n * (ψ (d m n') * monomProd e zL t n')
            = ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt, ∑ l ∈ Finset.range Dt,
                ψ (c k n * d m n' * A n n' l) * monomProd e zL t l :=
              Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun n' hn' ↦
                hrew n hn n' hn'
          _ = ∑ l ∈ Finset.range Dt,
                ψ (∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
                  c k n * d m n' * A n n' l) * monomProd e zL t l := by
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext n'; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_comm]
              simp only [map_sum, Finset.sum_mul]
      have hc'_sum : ∀ k, ∑ l ∈ Finset.range Dt, ψ (c' k l) * monomProd e zL t l =
          (if k = m then δ else 0) + (if 1 ≤ k then γ (k - 1) else 0) +
          (if k < m then γ k * δ else 0) := fun k ↦ by
        have h1 : ∀ l ∈ Finset.range Dt, ψ (c' k l) =
            (if k = m then ψ (d m l) else 0) + (if 1 ≤ k then ψ (c (k - 1) l) else 0) +
            (if k < m then ψ (∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
              c k n * d m n' * A n n' l) else 0) := fun l _ ↦ by
          simp only [c', map_add]
          have h4 : ψ (if 1 ≤ k then πR * ∑ n ∈ Finset.range Dt, ∑ n' ∈ Finset.range Dt,
              c (k - 1) n * d m n' * B n n' l else 0) = 0 := by
            split_ifs <;> simp [hψπ]
          rw [h4, add_zero]
          congr 1
          · congr 1
            · split_ifs <;> simp
            · split_ifs <;> simp
          · split_ifs <;> simp
        rw [Finset.sum_congr rfl fun l hl ↦ by rw [h1 l hl, add_mul, add_mul]]
        simp only [Finset.sum_add_distrib]
        congr 1
        · congr 1
          · split_ifs <;> simp [δ]
          · split_ifs <;> simp [γ]
        · split_ifs
          · exact hprod_γδ k
          · simp
      rw [Finset.prod_range_succ, ← hEqL zL hzL]
      have hLHS_L : ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (∑ l ∈ Finset.range Dt, ψ (c' k l) * monomProd e zL t l) *
            Polynomial.X ^ k =
          Polynomial.C δ * Polynomial.X ^ m +
          (∑ k ∈ Finset.range m, Polynomial.C (γ k) * Polynomial.X ^ (k + 1)) +
          (∑ k ∈ Finset.range m, Polynomial.C (γ k * δ) * Polynomial.X ^ k) := by
        simp only [hc'_sum, map_add, add_mul, Finset.sum_add_distrib]
        have hL1 : ∑ k ∈ Finset.range (m + 1),
            Polynomial.C (if k = m then δ else 0) * Polynomial.X ^ k =
            Polynomial.C δ * Polynomial.X ^ m := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro k _ hkm; simp [hkm]
          · intro hm'; exact (hm' (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
        have hL2 : ∑ k ∈ Finset.range (m + 1),
            Polynomial.C (if 1 ≤ k then γ (k - 1) else 0) * Polynomial.X ^ k =
            ∑ k ∈ Finset.range m, Polynomial.C (γ k) * Polynomial.X ^ (k + 1) := by
          rw [Finset.sum_range_succ']; simp
        have hL3 : ∑ k ∈ Finset.range (m + 1),
            Polynomial.C (if k < m then γ k * δ else 0) * Polynomial.X ^ k =
            ∑ k ∈ Finset.range m, Polynomial.C (γ k * δ) * Polynomial.X ^ k := by
          rw [Finset.sum_range_succ]; simp only [lt_self_iff_false, ↓reduceIte, map_zero,
            zero_mul, add_zero]
          refine Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
        rw [hL1, hL2, hL3]
      rw [hLHS_L]
      change Polynomial.X ^ (m + 1) + _ =
        (Polynomial.X ^ m + ∑ k ∈ Finset.range m, Polynomial.C (γ k) * Polynomial.X ^ k) *
          (Polynomial.X + Polynomial.C δ)
      have hR1 : (∑ k ∈ Finset.range m, Polynomial.C (γ k) * Polynomial.X ^ k) * Polynomial.X =
          ∑ k ∈ Finset.range m, Polynomial.C (γ k) * Polynomial.X ^ (k + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      have hR2 : (∑ k ∈ Finset.range m, Polynomial.C (γ k) * Polynomial.X ^ k) *
          Polynomial.C δ =
          ∑ k ∈ Finset.range m, Polynomial.C (γ k * δ) * Polynomial.X ^ k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
      rw [add_mul, mul_add, mul_add, ← pow_succ, hR1, hR2]; ring

end Polynomial.PlaneFibration

