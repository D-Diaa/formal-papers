module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskTower
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sathaye Disk Tower Construction and Base Tower

This module provides:
1. `mem_towerSubalg_of_mem_towerField_succ`: intersection stability `C_{t+1} ∩ K_t = C_t`.
2. `exists_next_Z_of_tower`: bounded `π`-division and `C_{t+1}`-subtraction loop.
3. `exists_baseDiskTower`: constructs the initial height-1 `DiskTower`.
-/

open scoped Polynomial

namespace Polynomial.PlaneFibration

namespace DiskTower

variable {V K κ : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K] [Field κ] [CharZero κ]

/-- **Tower intersection stability (`C_{t+1} ∩ K_t = C_t`)**: if `z_t` satisfies a monic equation
of degree `e_t = deg minpoly(K_t, z_t)` over `C_t`, then any element of `C_{t+1}` lying in `K_t`
already lies in `C_t`. -/
public theorem mem_towerSubalg_of_mem_towerField_succ (D : DvrPlaneRing V K κ)
    {e : ℕ → ℕ} {z : ℕ → κ[X]} (t : ℕ) (he : ∀ i ≤ t, 0 < e i)
    (hspan_t : ∀ h ∈ D.towerSubalg z t, ∃ a : ℕ → κ[X],
      h = ∑ n ∈ Finset.range (towerDeg e t), (a n).comp D.f * monomProd e z t n)
    (hmonic : ∃ b : ℕ → κ[X], (z t) ^ (e t) =
      ∑ n ∈ Finset.range (towerDeg e (t + 1)), (b n).comp D.f * monomProd e z (t + 1) n)
    (hmin_deg : (minpoly (D.towerField z t) (algebraMap κ[X] (RatFunc κ) (z t))).natDegree = e t)
    {h : κ[X]} (hh_sub : h ∈ D.towerSubalg z (t + 1))
    (hh_fld : algebraMap κ[X] (RatFunc κ) h ∈ D.towerField z t) :
    h ∈ D.towerSubalg z t := by
  have het : ∀ i < t, 0 < e i := fun i hi ↦ he i (le_of_lt hi)
  obtain ⟨a, ha⟩ := D.towerSubalg_succ_span t he hspan_t hmonic h hh_sub
  let c : ℕ → κ[X] := fun k ↦
    ∑ m ∈ Finset.range (towerDeg e t),
      (a (m + k * towerDeg e t)).comp D.f * monomProd e z t m
  have hc_mem : ∀ k, c k ∈ D.towerSubalg z t := fun k ↦
    Subalgebra.sum_mem _ fun m _ ↦ mul_mem (D.mem_towerSubalg_of_comp_f z t _)
      (Subalgebra.prod_mem _ fun i hi ↦
        pow_mem (D.mem_towerSubalg_of_lt z (Finset.mem_range.mp hi)) _)
  have hh_eq : h = ∑ k ∈ Finset.range (e t), c k * (z t) ^ k := by
    rw [ha, towerDeg_succ, DvrPlaneRing.sum_range_mul_eq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [monomProd_succ_add_mul z het (Finset.mem_range.mp hm) (Finset.mem_range.mp hk), mul_assoc]
  let Et := D.towerField z t
  let α : RatFunc κ := algebraMap κ[X] (RatFunc κ) (z t)
  obtain ⟨hfd_K0, _, _⟩ := charpoly_multMatrix_field D.f D.hf
  have hα_int_K0 : IsIntegral D.K0 α :=
    @Algebra.IsIntegral.isIntegral D.K0 (RatFunc κ) _ _ _
      (@Algebra.IsIntegral.of_finite D.K0 (RatFunc κ) _ _ _ hfd_K0) α
  have hα_int : IsIntegral Et α := hα_int_K0.tower_top
  let pb := IntermediateField.adjoin.powerBasis hα_int
  have hpb_dim : pb.dim = e t := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin_deg]
  have hpb_li : LinearIndependent Et (fun k : Fin (e t) ↦ α ^ k.1) := by
    have h1 := pb.basis.linearIndependent
    have h2 := LinearIndependent.map' h1
      ((IntermediateField.adjoin Et ({α} : Set (RatFunc κ))).val.toLinearMap)
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have h3 := h2.comp (finCongr hpb_dim.symm) (finCongr hpb_dim.symm).injective
    convert h3 using 1
    ext k
    simp [PowerBasis.coe_basis, pb]
  let d : Fin (e t) → Et := fun k ↦
    ⟨algebraMap κ[X] (RatFunc κ) (c k.1), D.towerSubalg_mem_towerField z t (hc_mem k.1)⟩ -
      if k.1 = 0 then ⟨algebraMap κ[X] (RatFunc κ) h, hh_fld⟩ else 0
  have hd_sum : ∑ k : Fin (e t), d k • (α ^ k.1) = 0 := by
    have h1 : ∑ k : Fin (e t), (d k : RatFunc κ) * α ^ k.1 =
        (∑ k ∈ Finset.range (e t), algebraMap κ[X] (RatFunc κ) (c k) * α ^ k) -
          algebraMap κ[X] (RatFunc κ) h := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hsplit : ∑ k : Fin (e t), (d k : RatFunc κ) * α ^ k.1 =
          ∑ k : Fin (e t), (algebraMap κ[X] (RatFunc κ) (c k.1) * α ^ k.1 -
            if k.1 = 0 then algebraMap κ[X] (RatFunc κ) h * α ^ k.1 else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k.1 = 0 <;> simp [d, hk]
      rw [hsplit, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨0, he t le_rfl⟩]
      · simp
      · intro k _ hk
        have hk0 : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
        simp [hk0]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    simp only [Algebra.smul_def]
    change ∑ k : Fin (e t), (d k : RatFunc κ) * α ^ k.1 = 0
    rw [h1]
    have hmap := congrArg (algebraMap κ[X] (RatFunc κ)) hh_eq
    rw [map_sum] at hmap
    have hmap' : algebraMap κ[X] (RatFunc κ) h =
        ∑ k ∈ Finset.range (e t), algebraMap κ[X] (RatFunc κ) (c k) * α ^ k := by
      rw [hmap]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_pow]
    rw [hmap', sub_self]
  have hd0 : d ⟨0, he t le_rfl⟩ = 0 :=
    Fintype.linearIndependent_iff.mp hpb_li d hd_sum ⟨0, he t le_rfl⟩
  have hval0 : algebraMap κ[X] (RatFunc κ) (c 0) - algebraMap κ[X] (RatFunc κ) h = 0 := by
    have := congrArg Subtype.val hd0
    simpa [d] using this
  have hEq : c 0 = h := IsFractionRing.injective κ[X] (RatFunc κ) (sub_eq_zero.mp hval0)
  rw [← hEq]
  exact hc_mem 0

end DiskTower

/-! ### 5. Bounded `π`-Division and `C_{t+1}`-Subtraction Loop -/

private theorem iterate_derivative_eq_C_factorial_mul_coeff {R : Type*} [CommRing R]
    (p : R[X]) {m : ℕ} (hm : p.natDegree ≤ m) :
    Polynomial.derivative^[m] p = Polynomial.C ((m.factorial : R) * p.coeff m) := by
  ext k
  rw [Polynomial.coeff_iterate_derivative]
  cases k with
  | zero =>
    simp [Nat.descFactorial_self, nsmul_eq_mul]
  | succ k =>
    rw [Polynomial.coeff_C_succ]
    have hgt : p.natDegree < k + 1 + m := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, smul_zero]

private theorem iterate_derivative_mem_A {V K κ : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] [Field κ] [CharZero κ]
    (D : DvrPlaneRing V K κ) (k : ℕ) {a : K[X][X]} (ha : a ∈ D.A) :
    Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ (k * D.N)))) *
      (Polynomial.derivative^[k] a) ∈ D.A := by
  induction k with
  | zero => simp [ha]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := D.hderiv _ ih
    have hder : (Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ (k * D.N)))) *
        Polynomial.derivative^[k] a).derivative =
        Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ (k * D.N)))) *
          (Polynomial.derivative^[k] a).derivative := by
      rw [Polynomial.derivative_C_mul]
    rw [hder, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← pow_add] at hstep
    have hexp : D.N + k * D.N = (k + 1) * D.N := by ring
    rwa [hexp] at hstep

private theorem degree_C_mul_lt_of_natDegree_lt {R : Type*} [CommRing R]
    (a : R) {P : R[X]} {d : ℕ} (hd : P.natDegree < d) :
    (Polynomial.C a * P).degree < (d : WithBot ℕ) := by
  by_cases h0 : Polynomial.C a * P = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree h0]
    exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le a P) hd)

/-- **Bounded `π`-division and `C_{t+1}`-subtraction loop**: given tower data up to level `t`
with a monic degree-`e t` relation for `z t` over `C_t` (lifted to `c₀ : ℕ → V[X]`), finds
`r_{t+1} ≥ 1`, `Z_{t+1} ∈ A`, and coefficients `c : ℕ → V[X]` realizing the tower relation
`π^{r_{t+1}} Z_{t+1} = Z_t^{e_t} + ∑_{n < D_{t+1}} c_n(X) monomProd(Z, n)` such that the
reduction `ρ(Z_{t+1})` is not of the form `C h` with `h ∈ C_{t+1}`. -/
public theorem exists_next_Z_of_tower {V K κ : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] [Field κ] [CharZero κ]
    (D : DvrPlaneRing V K κ) (t : ℕ)
    {e r : ℕ → ℕ} {z : ℕ → κ[X]} {Z : ℕ → K[X][X]}
    (he : ∀ i ≤ t, 0 < e i)
    (hZ_mem : ∀ i ≤ t, Z i ∈ D.A)
    (hρZ : ∀ i (hi : i ≤ t), D.ρ ⟨Z i, hZ_mem i hi⟩ = Polynomial.C (z i))
    (hQ : ∀ i ≤ t, ∃ Qi : V[X][X], Qi.Monic ∧ Qi.natDegree = towerDeg e i ∧
      Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ towerExp e r i))) * Z i =
        D.embedV Qi)
    (hspan_t : ∀ h ∈ D.towerSubalg z t, ∃ a : ℕ → κ[X],
      h = ∑ n ∈ Finset.range (towerDeg e t), (a n).comp D.f * monomProd e z t n)
    (c₀ : ℕ → V[X])
    (hc₀ : (z t) ^ (e t) + ∑ n ∈ Finset.range (towerDeg e (t + 1)),
      ((c₀ n).map D.res).comp D.f * monomProd e z (t + 1) n = 0) :
    ∃ (r_next : ℕ) (Z_next : K[X][X]) (c_next : ℕ → V[X]),
      1 ≤ r_next ∧ Z_next ∈ D.A ∧
      Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ r_next))) * Z_next =
        (Z t) ^ (e t) + ∑ n ∈ Finset.range (towerDeg e (t + 1)),
          D.embedVX (c_next n) * monomProd e Z (t + 1) n ∧
      ∀ (hZ : Z_next ∈ D.A) (h : κ[X]),
        D.ρ ⟨Z_next, hZ⟩ = Polynomial.C h → h ∉ D.towerSubalg z (t + 1) := by
  classical
  let D1 := towerDeg e (t + 1)
  have he_lt : ∀ i < t + 1, 0 < e i := fun i hi ↦ he i (Nat.lt_succ_iff.mp hi)
  have hZ_lt : ∀ i < t + 1, Z i ∈ D.A := fun i hi ↦ hZ_mem i (Nat.lt_succ_iff.mp hi)
  have hρ_lt : ∀ i (hi : i < t + 1), D.ρ ⟨Z i, hZ_lt i hi⟩ = Polynomial.C (z i) :=
    fun i hi ↦ hρZ i (Nat.lt_succ_iff.mp hi)
  let Qfn : ℕ → V[X][X] := fun i ↦ if hi : i ≤ t then Classical.choose (hQ i hi) else 0
  have hQfn : ∀ i ≤ t, (Qfn i).Monic ∧ (Qfn i).natDegree = towerDeg e i ∧
      Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ towerExp e r i))) * Z i =
        D.embedV (Qfn i) := fun i hi ↦ by
    simpa [Qfn, hi] using Classical.choose_spec (hQ i hi)
  have hZ_eq : ∀ i ≤ t,
      Z i = Polynomial.C (Polynomial.C ((algebraMap V K (D.π ^ towerExp e r i))⁻¹)) *
        D.embedV (Qfn i) := fun i hi ↦ by
    have hc : algebraMap V K (D.π ^ towerExp e r i) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero
    rw [← (hQfn i hi).2.2, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc,
      map_one, map_one, one_mul]
  have hZ_deg : ∀ i ≤ t, (Z i).natDegree = towerDeg e i := fun i hi ↦ by
    have hc : algebraMap V K (D.π ^ towerExp e r i) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero
    rw [hZ_eq i hi, Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hc))]
    change ((Qfn i).map _).natDegree = towerDeg e i
    rw [(hQfn i hi).1.natDegree_map, (hQfn i hi).2.1]
  have hZ_lc : ∀ i ≤ t, (Z i).leadingCoeff =
      Polynomial.C ((algebraMap V K (D.π ^ towerExp e r i))⁻¹) := fun i hi ↦ by
    have hM : (D.embedV (Qfn i)).Monic := (hQfn i hi).1.map _
    rw [hZ_eq i hi, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hM.leadingCoeff, mul_one]
  -- Helper: `D.ρ` applied to `∑ n ∈ s, D.embedVX (c n) * monomProd e Z (t + 1) n`
  have hsum_ρ : ∀ (c : ℕ → V[X]) (s : Finset ℕ),
      ∃ hm : (∑ n ∈ s, D.embedVX (c n) * monomProd e Z (t + 1) n) ∈ D.A,
        D.ρ ⟨∑ n ∈ s, D.embedVX (c n) * monomProd e Z (t + 1) n, hm⟩ =
          Polynomial.C (∑ n ∈ s, ((c n).map D.res).comp D.f * monomProd e z (t + 1) n) := by
    intro c s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨zero_mem D.A, ?_⟩
      change D.ρ 0 = Polynomial.C 0
      rw [map_zero, map_zero]
    | insert a s ha ih =>
      obtain ⟨hms, hρs⟩ := ih
      obtain ⟨hmm, hρm⟩ := DiskTower.ρ_monomProd_eq hZ_lt hρ_lt a
      have hma : D.embedVX (c a) * monomProd e Z (t + 1) a ∈ D.A :=
        mul_mem (D.embedVX_mem _) hmm
      refine ⟨by rw [Finset.sum_insert ha]; exact add_mem hma hms, ?_⟩
      have hEq : (⟨∑ n ∈ insert a s, D.embedVX (c n) * monomProd e Z (t + 1) n, by
          rw [Finset.sum_insert ha]; exact add_mem hma hms⟩ : D.A) =
          ⟨D.embedVX (c a), D.embedVX_mem _⟩ * ⟨monomProd e Z (t + 1) a, hmm⟩ +
            ⟨∑ n ∈ s, D.embedVX (c n) * monomProd e Z (t + 1) n, hms⟩ := by
        apply Subtype.ext; simp [Finset.sum_insert ha]
      rw [hEq, map_add, map_mul, D.ρ_embedVX, hρm, hρs, ← map_mul, ← map_add,
        Finset.sum_insert ha]
  -- Predicate `P s`: existence of `L ∈ A` and `c` with `π^s L = Z_t^{e_t} + ∑ c_n monomProd`
  let P : ℕ → Prop := fun s ↦ ∃ (L : K[X][X]) (c : ℕ → V[X]), L ∈ D.A ∧
    Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ s))) * L =
      (Z t) ^ (e t) + ∑ n ∈ Finset.range D1, D.embedVX (c n) * monomProd e Z (t + 1) n
  -- Step 1: `P 1` holds from `c₀`
  have hP1 : P 1 := by
    obtain ⟨hsm, hρs⟩ := hsum_ρ c₀ (Finset.range D1)
    let RHS : K[X][X] := (Z t) ^ (e t) +
      ∑ n ∈ Finset.range D1, D.embedVX (c₀ n) * monomProd e Z (t + 1) n
    have hRHS_mem : RHS ∈ D.A := add_mem (pow_mem (hZ_mem t le_rfl) _) hsm
    have hRHS_ρ : D.ρ ⟨RHS, hRHS_mem⟩ = 0 := by
      have hsub : (⟨RHS, hRHS_mem⟩ : D.A) =
          (⟨Z t, hZ_mem t le_rfl⟩ : D.A) ^ (e t) +
            ⟨∑ n ∈ Finset.range D1, D.embedVX (c₀ n) * monomProd e Z (t + 1) n, hsm⟩ :=
        Subtype.ext rfl
      rw [hsub, map_add, map_pow, hρZ t le_rfl, hρs, ← map_pow, ← map_add, hc₀, map_zero]
    have hker : (⟨RHS, hRHS_mem⟩ : D.A) ∈ Ideal.span {algebraMap V D.A D.π} := by
      rw [← D.hρ_ker]; exact hRHS_ρ
    obtain ⟨L, hL⟩ := Ideal.mem_span_singleton.mp hker
    refine ⟨L.1, c₀, L.2, ?_⟩
    have hval := congrArg Subtype.val hL
    rw [pow_one]
    exact hval.symm
  -- Step 2: Upper bound `P s → s ≤ D1 * D.N`
  have hP_bound : ∀ s, P s → s ≤ D1 * D.N := by
    rintro s ⟨L, c, hL_mem, hL_eq⟩
    by_contra hgt
    replace hgt : D1 * D.N < s := Nat.lt_of_not_le hgt
    -- Leading term of `RHS`
    have hZt_pow_deg : ((Z t) ^ (e t)).natDegree = D1 := by
      rw [Polynomial.natDegree_pow' (by
        rw [hZ_lc t le_rfl, ← map_pow]
        have hc : algebraMap V K (D.π ^ towerExp e r t) ≠ 0 := by
          rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero
        exact Polynomial.C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hc))),
        hZ_deg t le_rfl]
      exact (towerDeg_succ e t).symm
    have hZt_pow_lc : ((Z t) ^ (e t)).leadingCoeff =
        Polynomial.C ((algebraMap V K (D.π ^ (e t * towerExp e r t)))⁻¹) := by
      rw [Polynomial.leadingCoeff_pow' (by
        rw [hZ_lc t le_rfl, ← map_pow]
        have hc : algebraMap V K (D.π ^ towerExp e r t) ≠ 0 := by
          rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero
        exact Polynomial.C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hc))),
        hZ_lc t le_rfl, ← map_pow, inv_pow, ← map_pow, ← pow_mul,
        mul_comm (towerExp e r t)]
    have hZt_pow_ne : (Z t) ^ (e t) ≠ 0 := by
      intro h0
      have := hZt_pow_lc
      rw [h0, Polynomial.leadingCoeff_zero] at this
      have hc : algebraMap V K (D.π ^ (e t * towerExp e r t)) ≠ 0 := by
        rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero
      exact (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) this.symm
    have hrest_lt : (∑ n ∈ Finset.range D1,
        D.embedVX (c n) * monomProd e Z (t + 1) n).degree < ((Z t) ^ (e t)).degree := by
      rw [Polynomial.degree_eq_natDegree hZt_pow_ne, hZt_pow_deg]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro n hn
      have hnlt : n < D1 := Finset.mem_range.mp hn
      obtain ⟨hQM, hQD⟩ := DiskTower.monic_and_natDegree_monomProd he_lt
        (fun i hi ↦ ⟨(hQfn i (Nat.lt_succ_iff.mp hi)).1,
          (hQfn i (Nat.lt_succ_iff.mp hi)).2.1⟩) hnlt
      have hprod_eq : monomProd e Z (t + 1) n =
          Polynomial.C (Polynomial.C ((algebraMap V K
            (D.π ^ ∑ i ∈ Finset.range (t + 1), towerDigit e i n * towerExp e r i))⁻¹)) *
            D.embedV (monomProd e Qfn (t + 1) n) := by
        rw [monomProd_eq, map_monomProd, monomProd_eq]
        have h1 : ∀ i ∈ Finset.range (t + 1), (Z i) ^ towerDigit e i n =
            Polynomial.C (Polynomial.C
              ((algebraMap V K (D.π ^ (towerDigit e i n * towerExp e r i)))⁻¹)) *
              (D.embedV (Qfn i)) ^ towerDigit e i n := by
          intro i hi
          rw [hZ_eq i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_pow, ← map_pow,
            ← map_pow, inv_pow, ← map_pow, ← pow_mul, mul_comm (towerExp e r i)]
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
        congr 1
        rw [← map_prod, ← map_prod]
        congr 2
        rw [Finset.prod_inv_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
      rw [hprod_eq, ← mul_assoc]
      have hC_eq : D.embedVX (c n) * Polynomial.C (Polynomial.C ((algebraMap V K
          (D.π ^ ∑ i ∈ Finset.range (t + 1), towerDigit e i n * towerExp e r i))⁻¹)) =
          Polynomial.C ((c n).map (algebraMap V K) * Polynomial.C ((algebraMap V K
            (D.π ^ ∑ i ∈ Finset.range (t + 1), towerDigit e i n * towerExp e r i))⁻¹)) := by
        rw [D.embedVX_apply, ← map_mul]
      rw [hC_eq]
      have hdeg_map : (D.embedV (monomProd e Qfn (t + 1) n)).natDegree = n := by
        change ((monomProd e Qfn (t + 1) n).map _).natDegree = n
        rw [hQM.natDegree_map, hQD]
      exact degree_C_mul_lt_of_natDegree_lt _ (by rw [hdeg_map]; exact hnlt)
    have hRHS_deg : ((Z t) ^ (e t) + ∑ n ∈ Finset.range D1,
        D.embedVX (c n) * monomProd e Z (t + 1) n).natDegree = D1 := by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hrest_lt, hZt_pow_deg]
    have hRHS_lc : ((Z t) ^ (e t) + ∑ n ∈ Finset.range D1,
        D.embedVX (c n) * monomProd e Z (t + 1) n).leadingCoeff =
        Polynomial.C ((algebraMap V K (D.π ^ (e t * towerExp e r t)))⁻¹) := by
      rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hrest_lt, hZt_pow_lc]
    have hπs0 : algebraMap V K (D.π ^ s) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero
    have hL_deg : L.natDegree = D1 := by
      have h1 := congrArg Polynomial.natDegree hL_eq
      rw [Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.mpr hπs0), hRHS_deg] at h1
      exact h1
    have hL_coeff : L.coeff D1 =
        Polynomial.C ((algebraMap V K (D.π ^ (e t * towerExp e r t + s)))⁻¹) := by
      have h1 := congrArg Polynomial.leadingCoeff hL_eq
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hRHS_lc] at h1
      have hL_lc : L.leadingCoeff = L.coeff D1 := by rw [Polynomial.leadingCoeff, hL_deg]
      rw [hL_lc] at h1
      calc L.coeff D1
          = Polynomial.C ((algebraMap V K (D.π ^ s))⁻¹) *
              (Polynomial.C (algebraMap V K (D.π ^ s)) * L.coeff D1) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hπs0, map_one, one_mul]
        _ = Polynomial.C ((algebraMap V K (D.π ^ s))⁻¹) *
              Polynomial.C ((algebraMap V K (D.π ^ (e t * towerExp e r t)))⁻¹) := by rw [h1]
        _ = Polynomial.C ((algebraMap V K (D.π ^ (e t * towerExp e r t + s)))⁻¹) := by
            rw [← map_mul, ← mul_inv, ← map_mul, ← pow_add, add_comm]
    have hW_mem := iterate_derivative_mem_A D D1 hL_mem
    rw [iterate_derivative_eq_C_factorial_mul_coeff L (le_of_eq hL_deg), hL_coeff] at hW_mem
    set M := e t * towerExp e r t + s
    have hM_gt : D1 * D.N < M := by omega
    let m := M - D1 * D.N
    have hm_pos : 0 < m := by omega
    have hW_eq : (algebraMap V D.A (D.π ^ m)) *
        ⟨Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ (D1 * D.N)))) *
          Polynomial.C ((D1.factorial : K[X]) *
            Polynomial.C ((algebraMap V K (D.π ^ M))⁻¹)), hW_mem⟩ =
        algebraMap V D.A (D1.factorial : V) := by
      apply Subtype.ext
      change Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ m))) *
          (Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ (D1 * D.N)))) *
            Polynomial.C ((D1.factorial : K[X]) *
              Polynomial.C ((algebraMap V K (D.π ^ M))⁻¹))) =
        Polynomial.C (Polynomial.C (algebraMap V K (D1.factorial : V)))
      have hM_ne : algebraMap V K (D.π ^ M) ≠ 0 := by
        rw [map_pow]; exact pow_ne_zero _ D.πK_ne_zero
      have hpow_eq : m + D1 * D.N = M := Nat.sub_add_cancel (le_of_lt hM_gt)
      have hnat : (D1.factorial : K[X]) = Polynomial.C (algebraMap V K (D1.factorial : V)) := by
        simp
      rw [hnat]
      simp only [← Polynomial.C_mul]
      congr 2
      rw [← mul_assoc, ← map_mul, ← pow_add, hpow_eq, mul_left_comm, mul_inv_cancel₀ hM_ne,
        mul_one]
    have hρ_eq := congrArg D.ρ hW_eq
    rw [map_mul, D.hρ_alg, D.hρ_alg, map_pow, D.res_π, zero_pow (Nat.ne_of_gt hm_pos),
      map_zero, map_zero, zero_mul, map_natCast] at hρ_eq
    have hfac_zero : (D1.factorial : κ) = 0 :=
      Polynomial.C_injective (Polynomial.C_injective (by simpa using hρ_eq.symm))
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero D1)) hfac_zero
  -- Step 3: Take maximal `s` with `P s` via `Nat.find`
  have hex_not : ∃ k : ℕ, ¬ P (k + 1) :=
    ⟨D1 * D.N, fun h ↦ by have := hP_bound (D1 * D.N + 1) h; omega⟩
  let s := Nat.find hex_not
  have hs_not : ¬ P (s + 1) := Nat.find_spec hex_not
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs_not
    exact hs_not hP1
  have hs_P : P s := by
    have hlt : s - 1 < s := by omega
    have hnn := Nat.find_min hex_not hlt
    have heq : s - 1 + 1 = s := by omega
    rw [heq] at hnn
    exact not_not.mp hnn
  obtain ⟨L, c, hL_mem, hL_eq⟩ := hs_P
  refine ⟨s, L, c, hs_pos, hL_mem, hL_eq, ?_⟩
  intro hL' h hρL hh_mem
  apply hs_not
  have hmonic_z : ∃ b : ℕ → κ[X], (z t) ^ (e t) =
      ∑ n ∈ Finset.range (towerDeg e (t + 1)), (b n).comp D.f * monomProd e z (t + 1) n := by
    refine ⟨fun n ↦ (-c₀ n).map D.res, ?_⟩
    calc (z t) ^ (e t)
        = -(∑ n ∈ Finset.range (towerDeg e (t + 1)),
            ((c₀ n).map D.res).comp D.f * monomProd e z (t + 1) n) :=
          eq_neg_of_add_eq_zero_left hc₀
      _ = ∑ n ∈ Finset.range (towerDeg e (t + 1)),
            ((-c₀ n).map D.res).comp D.f * monomProd e z (t + 1) n := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Polynomial.map_neg, Polynomial.neg_comp, neg_mul]
  obtain ⟨a, ha⟩ := D.towerSubalg_succ_span t he hspan_t hmonic_z h hh_mem
  let b : ℕ → V[X] := fun n ↦
    Classical.choose (Polynomial.map_surjective D.res D.hres_surj (a n))
  have hb : ∀ n, (b n).map D.res = a n := fun n ↦
    Classical.choose_spec (Polynomial.map_surjective D.res D.hres_surj (a n))
  obtain ⟨hbm, hρb⟩ := hsum_ρ b (Finset.range D1)
  let L' : K[X][X] := L - ∑ n ∈ Finset.range D1, D.embedVX (b n) * monomProd e Z (t + 1) n
  have hL'_mem : L' ∈ D.A := sub_mem hL_mem hbm
  have hL'_ρ : D.ρ ⟨L', hL'_mem⟩ = 0 := by
    have hsub : (⟨L', hL'_mem⟩ : D.A) =
        ⟨L, hL'⟩ -
          ⟨∑ n ∈ Finset.range D1, D.embedVX (b n) * monomProd e Z (t + 1) n, hbm⟩ :=
      Subtype.ext rfl
    rw [hsub, map_sub, hρL, hρb, ← map_sub]
    have hsum_eq : ∑ n ∈ Finset.range D1, ((b n).map D.res).comp D.f * monomProd e z (t + 1) n =
        h := by
      rw [ha]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [hb n]
    rw [hsum_eq, sub_self, map_zero]
  have hker : (⟨L', hL'_mem⟩ : D.A) ∈ Ideal.span {algebraMap V D.A D.π} := by
    rw [← D.hρ_ker]; exact hL'_ρ
  obtain ⟨L₁, hL₁⟩ := Ideal.mem_span_singleton.mp hker
  refine ⟨L₁.1, fun n ↦ c n - Polynomial.C (D.π ^ s) * b n, L₁.2, ?_⟩
  have hL₁_val : Polynomial.C (Polynomial.C (algebraMap V K D.π)) * L₁.1 = L' := by
    have := congrArg Subtype.val hL₁
    simpa using this.symm
  calc Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ (s + 1)))) * L₁.1
      = Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ s))) *
          (Polynomial.C (Polynomial.C (algebraMap V K D.π)) * L₁.1) := by
        rw [pow_succ, map_mul, map_mul, map_mul, mul_assoc]
    _ = Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ s))) * L -
          ∑ n ∈ Finset.range D1, Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ s))) *
            (D.embedVX (b n) * monomProd e Z (t + 1) n) := by
        rw [hL₁_val, mul_sub, Finset.mul_sum]
    _ = (Z t) ^ (e t) + ∑ n ∈ Finset.range D1,
          D.embedVX (c n - Polynomial.C (D.π ^ s) * b n) * monomProd e Z (t + 1) n := by
        rw [hL_eq, add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_sub, map_mul, D.embedVX_C, sub_mul, mul_assoc]

/-! ### 6. Base Height-1 Disk Tower Construction -/

private theorem not_mem_K0_of_not_dvd {V K κ : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] [Field κ] [CharZero κ]
    (D : DvrPlaneRing V K κ) (hnd1 : ¬ D.f.natDegree ∣ D.g.natDegree) :
    algebraMap κ[X] (RatFunc κ) D.g ∉ D.K0 := by
  classical
  let S : IntermediateField κ (RatFunc κ) :=
    { carrier := {x : RatFunc κ | ∃ a b : κ[X], b ≠ 0 ∧
        x * algebraMap κ[X] (RatFunc κ) (b.comp D.f) = algebraMap κ[X] (RatFunc κ) (a.comp D.f)}
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        rw [Polynomial.mul_comp, Polynomial.mul_comp, map_mul, map_mul]
        calc x * y * (algebraMap κ[X] (RatFunc κ) (b₁.comp D.f) *
              algebraMap κ[X] (RatFunc κ) (b₂.comp D.f))
            = (x * algebraMap κ[X] (RatFunc κ) (b₁.comp D.f)) *
              (y * algebraMap κ[X] (RatFunc κ) (b₂.comp D.f)) := by ring
          _ = _ := by rw [h₁, h₂]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp,
          map_add, map_mul, map_mul, map_mul]
        calc (x + y) * (algebraMap κ[X] (RatFunc κ) (b₁.comp D.f) *
              algebraMap κ[X] (RatFunc κ) (b₂.comp D.f))
            = (x * algebraMap κ[X] (RatFunc κ) (b₁.comp D.f)) *
                algebraMap κ[X] (RatFunc κ) (b₂.comp D.f) +
              (y * algebraMap κ[X] (RatFunc κ) (b₂.comp D.f)) *
                algebraMap κ[X] (RatFunc κ) (b₁.comp D.f) := by ring
          _ = _ := by rw [h₁, h₂]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro x ⟨a, b, hb, hx⟩
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero]; exact ⟨0, 1, one_ne_zero, by simp⟩
        · have ha0 : a ≠ 0 := by
            intro ha
            rw [ha, Polynomial.zero_comp, map_zero] at hx
            rcases mul_eq_zero.mp hx with h | h
            · exact hx0 h
            · have hb_comp : b.comp D.f = 0 :=
                IsFractionRing.injective κ[X] (RatFunc κ) (by simpa using h)
              exact hb (D.ι_injective (Subtype.ext (by rw [D.ι_val]; simpa using hb_comp)))
          refine ⟨b, a, ha0, ?_⟩
          rw [← hx, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
      algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, 1, one_ne_zero, by
        simp [IsScalarTower.algebraMap_apply κ κ[X] (RatFunc κ)]⟩ }
  have hle : D.K0 ≤ S := by
    rw [D.K0_eq_adjoin, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  intro hg_mem
  obtain ⟨a, b, hb, hab⟩ := hle hg_mem
  have hpoly : D.g * b.comp D.f = a.comp D.f := by
    apply IsFractionRing.injective κ[X] (RatFunc κ)
    simpa [map_mul] using hab
  set d := EuclideanDomain.gcd a b
  have hd0 : d ≠ 0 := fun h ↦ hb (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  obtain ⟨a', ha'⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := EuclideanDomain.gcd_dvd_right a b
  have hd_comp_ne : d.comp D.f ≠ 0 := fun h ↦
    hd0 (D.ι_injective (Subtype.ext (by rw [D.ι_val]; simpa using h)))
  have hpoly' : D.g * b'.comp D.f = a'.comp D.f := by
    apply mul_left_cancel₀ hd_comp_ne
    calc d.comp D.f * (D.g * b'.comp D.f)
        = D.g * (d * b').comp D.f := by rw [Polynomial.mul_comp]; ring
      _ = D.g * b.comp D.f := by rw [← hb']
      _ = a.comp D.f := hpoly
      _ = (d * a').comp D.f := by rw [ha']
      _ = d.comp D.f * a'.comp D.f := Polynomial.mul_comp d a' D.f
  have hbez : EuclideanDomain.gcdA a b * a' + EuclideanDomain.gcdB a b * b' = 1 := by
    apply mul_left_cancel₀ hd0
    calc d * (EuclideanDomain.gcdA a b * a' + EuclideanDomain.gcdB a b * b')
        = (d * a') * EuclideanDomain.gcdA a b + (d * b') * EuclideanDomain.gcdB a b := by ring
      _ = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [← ha', ← hb']
      _ = d := (EuclideanDomain.gcd_eq_gcd_ab a b).symm
      _ = d * 1 := (mul_one d).symm
  have hbez_f := congrArg (fun p : κ[X] ↦ p.comp D.f) hbez
  rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.one_comp,
    ← hpoly'] at hbez_f
  have hunit : IsUnit (b'.comp D.f) :=
    isUnit_iff_exists_inv.mpr
      ⟨(EuclideanDomain.gcdA a b).comp D.f * D.g + (EuclideanDomain.gcdB a b).comp D.f,
        by linear_combination hbez_f⟩
  have hdeg_bf : (b'.comp D.f).natDegree = 0 := by
    obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.mp hunit
    rw [← hu, Polynomial.natDegree_C]
  rw [Polynomial.natDegree_comp] at hdeg_bf
  have hb'_deg : b'.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp hdeg_bf with h | h
    · exact h
    · have := D.hf; omega
  have hb'_ne : b' ≠ 0 := fun h ↦ by rw [h, mul_zero] at hb'; exact hb hb'
  set c := b'.coeff 0
  have hb'_eq : b' = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hb'_deg
  have hc0 : c ≠ 0 := fun h ↦ hb'_ne (by rw [hb'_eq, h, map_zero])
  have hg_comp : D.g = (Polynomial.C c⁻¹ * a').comp D.f := by
    rw [Polynomial.mul_comp, Polynomial.C_comp, ← hpoly', hb'_eq, Polynomial.C_comp,
      ← mul_assoc, mul_comm (Polynomial.C c⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ hc0,
      map_one, mul_one]
  apply hnd1
  rw [hg_comp, Polynomial.natDegree_comp]
  exact dvd_mul_left _ _

/-- **Base height-1 disk tower**: from `D : DvrPlaneRing V K κ` with incomparable degrees
`deg f ∤ deg g` and `deg g ∤ deg f`, constructs an initial `DiskTower D` of height `1`. -/
public theorem exists_baseDiskTower {V K κ : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] [Field κ] [CharZero κ]
    (D : DvrPlaneRing V K κ)
    (hnd1 : ¬ D.f.natDegree ∣ D.g.natDegree) (hnd2 : ¬ D.g.natDegree ∣ D.f.natDegree) :
    Nonempty (DiskTower D) := by
  classical
  let gRat : RatFunc κ := algebraMap κ[X] (RatFunc κ) D.g
  obtain ⟨hfd_K0, hfin_K0, hchar⟩ := charpoly_multMatrix_field D.f D.hf
  have hg_int : IsIntegral D.K0 gRat :=
    @Algebra.IsIntegral.isIntegral D.K0 (RatFunc κ) _ _ _
      (@Algebra.IsIntegral.of_finite D.K0 (RatFunc κ) _ _ _ hfd_K0) gRat
  let M₀ : (D.K0)[X] := minpoly D.K0 gRat
  let e₀ : ℕ := M₀.natDegree
  have he₀_pos : 0 < e₀ := minpoly.natDegree_pos hg_int
  have he₀_ge : 2 ≤ e₀ := by
    by_contra hlt
    have he1 : e₀ = 1 := by omega
    have hM_eq : M₀ = Polynomial.X + Polynomial.C (M₀.coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k =>
        cases k with
        | zero =>
          have hlc : M₀.coeff 1 = 1 := by
            have h1 : M₀.coeff M₀.natDegree = 1 := (minpoly.monic hg_int).leadingCoeff
            rwa [show M₀.natDegree = 1 from he1] at h1
          simp [hlc]
        | succ k =>
          have hgt : M₀.natDegree < k + 2 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X]
    have haev := minpoly.aeval D.K0 gRat
    rw [show minpoly D.K0 gRat = M₀ from rfl, hM_eq, map_add, Polynomial.aeval_X,
      Polynomial.aeval_C] at haev
    have hg_eq : gRat = algebraMap D.K0 (RatFunc κ) (-M₀.coeff 0) := by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left haev
    exact not_mem_K0_of_not_dvd D hnd1 (by change gRat ∈ D.K0; rw [hg_eq]; exact (-M₀.coeff 0).2)
  -- Lift `M₀` into `κ[X][X]` via `charpoly_multMatrix_field` + `exists_monic_lift_of_pow_eq`
  have hbij := bijective_polyBasisEval_field D.f D.hf
  let col : Fin D.f.natDegree → Fin D.f.natDegree → κ[X] := fun j ↦
    Classical.choose (hbij.2 (D.g * Polynomial.X ^ j.1))
  have hcol : ∀ j : Fin D.f.natDegree,
      D.g * Polynomial.X ^ j.1 = polyBasisEval D.f (col j) := fun j ↦
    (Classical.choose_spec (hbij.2 (D.g * Polynomial.X ^ j.1))).symm
  let N₀ : Matrix (Fin D.f.natDegree) (Fin D.f.natDegree) κ[X] := fun i j ↦ col j i
  let Eg := IntermediateField.adjoin D.K0 ({gRat} : Set (RatFunc κ))
  have hpow : (N₀.charpoly).map D.ι = M₀ ^ Module.finrank Eg (RatFunc κ) :=
    hchar D.g N₀ hcol
  let d := Module.finrank Eg (RatFunc κ)
  have hd_pos : 0 < d := by
    have hmul : Module.finrank D.K0 Eg * d = D.f.natDegree :=
      (Module.finrank_mul_finrank D.K0 Eg (RatFunc κ)).trans hfin_K0
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hmul
    have := D.hf; omega
  have hd_unit : IsUnit (d : κ[X]) := by
    have hne : (d : κ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    simpa using (IsUnit.mk0 (d : κ) hne).map Polynomial.C
  obtain ⟨P₀, hP₀_monic, hP₀_map⟩ :=
    exists_monic_lift_of_pow_eq D.ι D.ι_injective hd_pos hd_unit
      (Matrix.charpoly_monic N₀) (minpoly.monic hg_int) hpow
  have hP₀_deg : P₀.natDegree = e₀ := by
    rw [← Polynomial.natDegree_map_eq_of_injective D.ι_injective P₀, hP₀_map]
  have hP₀_rel : D.g ^ e₀ +
      ∑ n ∈ Finset.range e₀, (P₀.coeff n).comp D.f * D.g ^ n = 0 := by
    have haev := minpoly.aeval D.K0 gRat
    rw [← hP₀_map] at haev
    rw [Polynomial.as_sum_range_C_mul_X_pow P₀, hP₀_deg, Finset.sum_range_succ,
      Polynomial.map_add, Polynomial.map_sum] at haev
    have hlc : P₀.coeff e₀ = 1 := by
      have := hP₀_monic.leadingCoeff; rwa [Polynomial.leadingCoeff, hP₀_deg] at this
    rw [hlc, map_one, one_mul, Polynomial.map_pow, Polynomial.map_X, map_add, map_pow,
      Polynomial.aeval_X, map_sum] at haev
    apply IsFractionRing.injective κ[X] (RatFunc κ)
    rw [map_add, map_pow, map_sum, map_zero, add_comm]
    rw [← haev]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl
  let c₀ : ℕ → V[X] := fun n ↦
    Classical.choose (Polynomial.map_surjective D.res D.hres_surj (P₀.coeff n))
  have hc₀_map : ∀ n, (c₀ n).map D.res = P₀.coeff n := fun n ↦
    Classical.choose_spec (Polynomial.map_surjective D.res D.hres_surj (P₀.coeff n))
  let eFn : ℕ → ℕ := fun _ ↦ e₀
  let rFn0 : ℕ → ℕ := fun _ ↦ 0
  let zFn : ℕ → κ[X] := fun _ ↦ D.g
  let ZFn0 : ℕ → K[X][X] := fun _ ↦ Polynomial.X
  have hD1_eq : towerDeg eFn 1 = e₀ := by
    rw [towerDeg_succ, towerDeg_zero, mul_one]
  have hc₀_rel : (zFn 0) ^ (eFn 0) + ∑ n ∈ Finset.range (towerDeg eFn 1),
      ((c₀ n).map D.res).comp D.f * monomProd eFn zFn 1 n = 0 := by
    rw [hD1_eq]
    convert hP₀_rel using 2
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hlt : n < e₀ := Finset.mem_range.mp hn
    rw [hc₀_map n, monomProd_eq, Finset.prod_range_one, towerDigit_eq, towerDeg_zero,
      Nat.div_one, Nat.mod_eq_of_lt hlt]
  have hspan0 : ∀ h ∈ D.towerSubalg zFn 0, ∃ a : ℕ → κ[X],
      h = ∑ n ∈ Finset.range (towerDeg eFn 0), (a n).comp D.f * monomProd eFn zFn 0 n := by
    intro h hh
    obtain ⟨a, rfl⟩ := (DiskTower.mem_towerSubalg_zero_iff D zFn h).mp hh
    exact ⟨fun _ ↦ a, by rw [towerDeg_zero, Finset.sum_range_one, monomProd_eq]; simp⟩
  obtain ⟨r₁, Z₁, c₁, hr₁_pos, hZ₁_mem, hZ₁_rel, hZ₁_not⟩ :=
    exists_next_Z_of_tower D 0 (e := eFn) (r := rFn0) (z := zFn) (Z := ZFn0)
      (fun i hi ↦ by simp [eFn, he₀_pos])
      (fun i hi ↦ by simp [ZFn0, D.hY])
      (fun i hi ↦ by simp [ZFn0, zFn, D.hρY])
      (fun i hi ↦ ⟨Polynomial.X, Polynomial.monic_X, by
        have hi0 : i = 0 := Nat.le_zero.mp hi
        subst hi0; rw [towerDeg_zero, Polynomial.natDegree_X], by
        have hi0 : i = 0 := Nat.le_zero.mp hi
        subst hi0; rw [towerExp_zero]; simp [ZFn0, D.embedV_apply]⟩)
      hspan0 c₀ hc₀_rel
  -- Obtain `w ∈ κ(f, g) \ κ[f, g]` from `exists_poly_in_ratFuncAdjoin_not_in_adjoin`
  obtain ⟨w, hw_fld, hw_sub⟩ :=
    exists_poly_in_ratFuncAdjoin_not_in_adjoin D.hf D.hg hnd1 hnd2
  have hsub1_eq : D.towerSubalg zFn 1 = Algebra.adjoin κ ({D.f, D.g} : Set κ[X]) := by
    simp [zFn]
  have hfld1_mem : algebraMap κ[X] (RatFunc κ) w ∈ D.towerField zFn 1 := by
    let E : IntermediateField κ (RatFunc κ) := (D.towerField zFn 1).restrictScalars κ
    have hle : IntermediateField.adjoin κ
        ({algebraMap κ[X] (RatFunc κ) D.f,
          algebraMap κ[X] (RatFunc κ) D.g} : Set (RatFunc κ)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact IntermediateField.algebraMap_mem (D.towerField zFn 1)
          ⟨algebraMap κ[X] (RatFunc κ) D.f, IntermediateField.subset_adjoin κ _ rfl⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact D.mem_towerField_of_lt zFn Nat.zero_lt_one
    exact hle hw_fld
  have hmin0 : (minpoly (D.towerField zFn 0) gRat).natDegree = e₀ := by
    have hbot : D.towerField zFn 0 = ⊥ := D.towerField_zero zFn
    have hmem_bot : ∀ y : D.towerField zFn 0,
        y.1 ∈ (⊥ : IntermediateField D.K0 (RatFunc κ)) :=
      fun y ↦ by rw [← hbot]; exact y.2
    let eBot : D.K0 ≃+* D.towerField zFn 0 :=
      { toFun := algebraMap D.K0 (D.towerField zFn 0)
        invFun := fun y ↦ (IntermediateField.botEquiv D.K0 (RatFunc κ)) ⟨y.1, hmem_bot y⟩
        left_inv := fun c ↦ by
          have h1 : (⟨(algebraMap D.K0 (D.towerField zFn 0) c : RatFunc κ),
              hmem_bot (algebraMap D.K0 (D.towerField zFn 0) c)⟩ :
              (⊥ : IntermediateField D.K0 (RatFunc κ))) = algebraMap D.K0 _ c :=
            Subtype.ext rfl
          dsimp only
          rw [h1, AlgEquiv.commutes]
          rfl
        right_inv := fun y ↦ by
          apply Subtype.ext
          obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hmem_bot y)
          change ((IntermediateField.botEquiv D.K0 (RatFunc κ) ⟨y.1, hmem_bot y⟩ : D.K0) :
            RatFunc κ) = y.1
          have : (⟨y.1, hmem_bot y⟩ : (⊥ : IntermediateField D.K0 (RatFunc κ))) =
              algebraMap D.K0 _ c := Subtype.ext hc.symm
          rw [this, AlgEquiv.commutes]
          exact hc
        map_mul' := map_mul _
        map_add' := map_add _ }
    have hmap_irr : Irreducible (M₀.map (eBot : D.K0 →+* D.towerField zFn 0)) := by
      let ePoly := Polynomial.mapEquiv eBot
      have hM_eq : ePoly M₀ = M₀.map (eBot : D.K0 →+* D.towerField zFn 0) :=
        Polynomial.mapEquiv_apply eBot M₀
      have hM_irr : Irreducible M₀ := minpoly.irreducible hg_int
      refine ⟨fun hu ↦ hM_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
      · rw [← ePoly.symm_apply_apply M₀, hM_eq]
        exact hu.map ePoly.symm.toRingHom
      · have h1 : M₀ = ePoly.symm a * ePoly.symm b := by
          rw [← ePoly.symm_apply_apply M₀, hM_eq, hab, map_mul]
        rcases hM_irr.isUnit_or_isUnit h1 with ha | hb
        · left; rw [← ePoly.apply_symm_apply a]; exact ha.map ePoly.toRingHom
        · right; rw [← ePoly.apply_symm_apply b]; exact hb.map ePoly.toRingHom
    have hmap_eq : minpoly (D.towerField zFn 0) gRat =
        M₀.map (eBot : D.K0 →+* D.towerField zFn 0) := by
      refine (minpoly.eq_of_irreducible_of_monic hmap_irr ?_
        ((minpoly.monic hg_int).map _)).symm
      have haev := minpoly.aeval D.K0 gRat
      rw [show minpoly D.K0 gRat = M₀ from rfl] at haev
      have hring : (eBot : D.K0 →+* D.towerField zFn 0) =
          algebraMap D.K0 (D.towerField zFn 0) := rfl
      rw [hring, Polynomial.aeval_map_algebraMap]
      exact haev
    have hinj : Function.Injective (eBot : D.K0 →+* D.towerField zFn 0) := eBot.injective
    rw [hmap_eq, Polynomial.natDegree_map_eq_of_injective hinj]
  refine ⟨{
    t := 1
    ht := le_rfl
    e := eFn
    r := fun j ↦ if j = 1 then r₁ else 0
    z := zFn
    Z := fun j ↦ if j = 0 then Polynomial.X else Z₁
    hZ_mem := fun j _ ↦ by by_cases hj : j = 0 <;> simp [hj, D.hY, hZ₁_mem]
    c := fun _ n ↦ c₁ n
    he_ge := fun j _ ↦ by simp [eFn, he₀_ge]
    hr_pos := fun j h1 h2 ↦ by
      have hj1 : j = 1 := by omega
      simp [hj1, hr₁_pos]
    hZ0 := rfl
    hz0 := rfl
    hρZ := fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using D.hρY
    hrel := fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [ZFn0, monomProd_eq] using hZ₁_rel
    hmin_deg := fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      exact hmin0
    hρZt_not_mem := fun h hρ ↦ hZ₁_not hZ₁_mem h (by simpa using hρ)
    w := w
    hw_mem := hfld1_mem
    hw_not_mem := by rwa [hsub1_eq] }⟩

end Polynomial.PlaneFibration
