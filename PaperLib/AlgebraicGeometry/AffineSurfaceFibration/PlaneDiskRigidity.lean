module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskSpectrum
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskBase
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskCarry

/-!
# Sathaye Degree-Divisibility Rigidity Over a DVR

This module completes the Sathaye disk-tower argument over a discrete valuation ring `V` with
characteristic-zero residue field `κ`:

1. `exists_higher_diskTower`: given any `T : DiskTower D`, combines `false_of_not_C_rho_Z`
   (ruling out positive `Y`-degree in `ρ(Z_t)`), `exists_monic_poly_towerSubalg_eq_minpoly_pow`
   (spectral descent to `C_t[X]`), `exists_monic_lift_of_pow_eq` (approximate-root extraction of
   `minpoly K_t z_t` into `C_t[X]`), `exists_next_Z_of_tower` (bounded `π`-division and
   `C_{t+1}`-subtraction), and `mem_towerSubalg_of_mem_towerField_succ` (`C_{t+1} ∩ K_t = C_t`)
   to construct a taller `DiskTower D` with strictly smaller quotient `deg f / D_t`.
2. `not_nonempty_diskTower`: rules out the existence of any `DiskTower D` by strong induction on
   `deg f / D_t`.
3. `dvd_or_dvd_of_dvr_plane_subalgebra`: combining `not_nonempty_diskTower` with
   `exists_baseDiskTower`, proves that for every `D : DvrPlaneRing V K κ`, either
   `D.f.natDegree ∣ D.g.natDegree` or `D.g.natDegree ∣ D.f.natDegree`.
-/

namespace Polynomial.PlaneFibration

open scoped Polynomial

section Rigidity

variable {V K κ : Type*}
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K]
  [Field κ] [CharZero κ]

private theorem minpoly_natDegree_congr_intermediateField {F L : Type*} [Field F] [Field L]
    [Algebra F L] {E₁ E₂ : IntermediateField F L} (hE : E₁ = E₂) (x : L) :
    (minpoly E₁ x).natDegree = (minpoly E₂ x).natDegree := by
  subst hE; rfl

/-- Given any `DiskTower D`, constructs a strictly taller `DiskTower D` whose tower degree
index `deg f / D_t` strictly decreases. -/
private theorem exists_higher_diskTower (D : DvrPlaneRing V K κ) (T : DiskTower D) :
    ∃ T' : DiskTower D,
      D.f.natDegree / towerDeg T'.e T'.t < D.f.natDegree / towerDeg T.e T.t := by
  classical
  -- Step 1: Rule out positive `Y`-degree in `ρ(Z_t)` via `false_of_not_C_rho_Z`
  have hdeg0 : (D.ρ ⟨T.Z T.t, T.hZ_mem T.t le_rfl⟩).natDegree = 0 := by
    by_contra hne
    exact false_of_not_C_rho_Z T (Nat.pos_of_ne_zero hne)
  let z_t : κ[X] := (D.ρ ⟨T.Z T.t, T.hZ_mem T.t le_rfl⟩).coeff 0
  have hρZt : D.ρ ⟨T.Z T.t, T.hZ_mem T.t le_rfl⟩ = Polynomial.C z_t :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  -- Step 2: Spectral descent to `Φ ∈ Ct[X]` and `q`-th root extraction of `minpoly Kt ztRat`
  let Kt := D.towerField T.z T.t
  let Ct := D.towerSubalg T.z T.t
  let ztRat : RatFunc κ := algebraMap κ[X] (RatFunc κ) z_t
  let φ_sub : Ct →+* Kt :=
    { toFun := fun a ↦ ⟨algebraMap κ[X] (RatFunc κ) a.1,
        D.towerSubalg_mem_towerField T.z T.t a.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  obtain ⟨Φ, q, hq_pos, hΦ_monic, hz_int, hpow⟩ :=
    exists_monic_poly_towerSubalg_eq_minpoly_pow D T hρZt
  have hφ_sub_inj : Function.Injective φ_sub := fun a b hab ↦
    Subtype.ext (IsFractionRing.injective κ[X] (RatFunc κ) (congrArg Subtype.val hab))
  have hq_unit : IsUnit (q : Ct) := by
    have hq_κ : (q : κ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
    have h1 : IsUnit (algebraMap κ Ct (q : κ)) := (Ne.isUnit hq_κ).map (algebraMap κ Ct)
    simpa [map_natCast] using h1
  obtain ⟨M₀, hM₀_monic, hM₀_map⟩ :=
    exists_monic_lift_of_pow_eq φ_sub hφ_sub_inj hq_pos hq_unit hΦ_monic
      (minpoly.monic hz_int) hpow
  let e_next : ℕ := (minpoly Kt ztRat).natDegree
  have he_next_pos : 0 < e_next := minpoly.natDegree_pos hz_int
  have hM₀_deg : M₀.natDegree = e_next := by
    rw [← Polynomial.natDegree_map_eq_of_injective hφ_sub_inj M₀, hM₀_map]
  -- Step 3: Rule out `e_next = 1` using `z_t ∉ C_t`
  have he_next_ge : 2 ≤ e_next := by
    by_contra hlt
    have he1 : e_next = 1 := by omega
    have hM₀_eq : M₀ = Polynomial.X + Polynomial.C (M₀.coeff 0) := by
      refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ ?_
      cases k with
      | zero => simp
      | succ k =>
        cases k with
        | zero =>
          have hlc : M₀.coeff 1 = 1 := by
            have h1 : M₀.coeff M₀.natDegree = 1 := hM₀_monic.leadingCoeff
            rwa [show M₀.natDegree = 1 from hM₀_deg.trans he1] at h1
          simp [hlc]
        | succ k =>
          have hgt : M₀.natDegree < k + 2 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X]
    have haev := minpoly.aeval Kt ztRat
    rw [← hM₀_map, hM₀_eq, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    have hsum0 : algebraMap κ[X] (RatFunc κ) (z_t + (M₀.coeff 0).1) = 0 := by
      rw [map_add]; exact haev
    have hz_eq : z_t = -(M₀.coeff 0).1 :=
      eq_neg_of_add_eq_zero_left (IsFractionRing.injective κ[X] (RatFunc κ)
        (hsum0.trans (map_zero _).symm))
    exact T.hρZt_not_mem z_t hρZt (hz_eq ▸ neg_mem (M₀.coeff 0).2)
  -- Step 4: Express the monic relation for `z_t` in `κ[X]` and lift coefficients to `V[X]`
  have hrel_M₀ :
      z_t ^ e_next + ∑ k ∈ Finset.range e_next, (M₀.coeff k).1 * z_t ^ k = 0 := by
    have hM₀_sum : M₀ = Polynomial.X ^ e_next +
        ∑ k ∈ Finset.range e_next, Polynomial.C (M₀.coeff k) * Polynomial.X ^ k := by
      have h1 := M₀.as_sum_range_C_mul_X_pow
      rw [hM₀_deg, Finset.sum_range_succ, add_comm] at h1
      have hlc : M₀.coeff e_next = 1 := by rw [← hM₀_deg]; exact hM₀_monic.leadingCoeff
      simpa [hlc] using h1
    have haev := minpoly.aeval Kt ztRat
    rw [← hM₀_map, hM₀_sum, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, map_add, map_pow, Polynomial.aeval_X, map_sum] at haev
    have hterm : ∀ k ∈ Finset.range e_next,
        Polynomial.aeval ztRat ((Polynomial.C (M₀.coeff k) * Polynomial.X ^ k).map φ_sub) =
          algebraMap κ[X] (RatFunc κ) ((M₀.coeff k).1 * z_t ^ k) := fun k _ ↦ by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, map_pow]
      rfl
    have hsum0 : algebraMap κ[X] (RatFunc κ)
        (z_t ^ e_next + ∑ k ∈ Finset.range e_next, (M₀.coeff k).1 * z_t ^ k) = 0 := by
      rw [map_add, map_pow, map_sum]
      rw [Finset.sum_congr rfl hterm] at haev
      exact haev
    exact IsFractionRing.injective κ[X] (RatFunc κ) (hsum0.trans (map_zero _).symm)
  let Dt : ℕ := towerDeg T.e T.t
  have hDt_pos : 0 < Dt := towerDeg_pos fun i hi ↦ T.he_pos hi
  let aCoeff : ℕ → ℕ → κ[X] := fun k ↦
    Classical.choose (T.towerSubalg_span T.t le_rfl (M₀.coeff k).1 (M₀.coeff k).2)
  have haCoeff : ∀ k, (M₀.coeff k).1 =
      ∑ m ∈ Finset.range Dt, (aCoeff k m).comp D.f * monomProd T.e T.z T.t m := fun k ↦
    Classical.choose_spec (T.towerSubalg_span T.t le_rfl (M₀.coeff k).1 (M₀.coeff k).2)
  let vCoeff : ℕ → ℕ → V[X] := fun k m ↦
    Classical.choose (Polynomial.map_surjective D.res D.hres_surj (aCoeff k m))
  have hvCoeff : ∀ k m, (vCoeff k m).map D.res = aCoeff k m := fun k m ↦
    Classical.choose_spec (Polynomial.map_surjective D.res D.hres_surj (aCoeff k m))
  let e' : ℕ → ℕ := fun i ↦ if i = T.t then e_next else T.e i
  let z' : ℕ → κ[X] := fun i ↦ if i = T.t then z_t else T.z i
  have he'_lt : ∀ i < T.t, e' i = T.e i := fun i hi ↦ by simp [e', Nat.ne_of_lt hi]
  have hz'_lt : ∀ i < T.t, z' i = T.z i := fun i hi ↦ by simp [z', Nat.ne_of_lt hi]
  have he'_le : ∀ i ≤ T.t, 0 < e' i := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simp [e', he_next_pos]
    · rw [he'_lt i hlt]; exact T.he_pos hlt
  have hDt_eq : towerDeg e' T.t = Dt := towerDeg_congr he'_lt
  have hsub_eq : D.towerSubalg z' T.t = D.towerSubalg T.z T.t := D.towerSubalg_congr hz'_lt
  have hfld_eq : D.towerField z' T.t = D.towerField T.z T.t := D.towerField_congr hz'_lt
  let c₀ : ℕ → V[X] := fun n ↦ vCoeff (n / Dt) (n % Dt)
  have hc₀_sum : ∑ n ∈ Finset.range (towerDeg e' (T.t + 1)),
      ((c₀ n).map D.res).comp D.f * monomProd e' z' (T.t + 1) n =
      ∑ k ∈ Finset.range e_next, (M₀.coeff k).1 * z_t ^ k := by
    have hdeg_succ : towerDeg e' (T.t + 1) = e_next * Dt := by
      rw [towerDeg_succ, hDt_eq]; simp [e']
    rw [hdeg_succ, DvrPlaneRing.sum_range_mul_eq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < e_next := Finset.mem_range.mp hk
    rw [haCoeff k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < Dt := Finset.mem_range.mp hm
    have hdiv : (m + k * Dt) / Dt = k := by
      rw [Nat.add_mul_div_right _ _ hDt_pos, Nat.div_eq_of_lt hm_lt, zero_add]
    have hmod : (m + k * Dt) % Dt = m := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm_lt]
    have hm_lt' : m < towerDeg e' T.t := hDt_eq.symm ▸ hm_lt
    have hk_lt' : k < e' T.t := by simp [e', hk_lt]
    have hmp := monomProd_succ_add_mul z' (fun i hi ↦ he'_le i (le_of_lt hi)) hm_lt' hk_lt'
    rw [hDt_eq] at hmp
    rw [hmp, monomProd_congr he'_lt hz'_lt m]
    dsimp only [c₀]
    rw [hdiv, hmod, hvCoeff k m, mul_assoc]
    simp [z']
  have hc₀ : (z' T.t) ^ (e' T.t) + ∑ n ∈ Finset.range (towerDeg e' (T.t + 1)),
      ((c₀ n).map D.res).comp D.f * monomProd e' z' (T.t + 1) n = 0 := by
    rw [hc₀_sum]; simpa [z', e'] using hrel_M₀
  -- Step 5: Invoke `exists_next_Z_of_tower` to obtain `r_next, Z_next, c_next`
  have hρZ_le : ∀ i (hi : i ≤ T.t), D.ρ ⟨T.Z i, T.hZ_mem i hi⟩ = Polynomial.C (z' i) := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simpa [z'] using hρZt
    · rw [hz'_lt i hlt]; exact T.hρZ i hlt
  have hQ_le : ∀ i ≤ T.t, ∃ Qi : V[X][X], Qi.Monic ∧ Qi.natDegree = towerDeg e' i ∧
      Polynomial.C (Polynomial.C (algebraMap V K (D.π ^ towerExp e' T.r i))) * T.Z i =
        D.embedV Qi := fun i hi ↦ by
    refine ⟨T.Q i, T.Q_monic hi, ?_, ?_⟩
    · rw [T.Q_natDegree hi, towerDeg_congr fun j hj ↦ (he'_lt j (lt_of_lt_of_le hj hi)).symm]
    · rw [towerExp_congr (fun j hj ↦ he'_lt j (lt_of_lt_of_le hj hi)) (fun _ _ _ ↦ rfl)]
      exact T.embedV_Q hi
  have hspan_t' : ∀ h ∈ D.towerSubalg z' T.t, ∃ a : ℕ → κ[X],
      h = ∑ n ∈ Finset.range (towerDeg e' T.t), (a n).comp D.f * monomProd e' z' T.t n := by
    intro h hh
    obtain ⟨a, ha⟩ := T.towerSubalg_span T.t le_rfl h (hsub_eq ▸ hh)
    refine ⟨a, ?_⟩
    rw [ha, hDt_eq]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [monomProd_congr he'_lt hz'_lt n]
  obtain ⟨r_next, Z_next, c_next, hr_next, hZ_next_mem, hZ_next_rel, hZ_next_not⟩ :=
    exists_next_Z_of_tower D T.t he'_le T.hZ_mem hρZ_le hQ_le hspan_t' c₀ hc₀
  -- Step 6: Verify `minpoly` degree at `T.t` and witness stability `T.w ∉ C_{t+1}`
  have hmin_deg_t :
      (minpoly (D.towerField z' T.t) (algebraMap κ[X] (RatFunc κ) (z' T.t))).natDegree =
        e' T.t := by
    have h1 := minpoly_natDegree_congr_intermediateField hfld_eq ztRat
    simpa [z', e', e_next, ztRat, Kt] using h1
  have hmonic_t' : ∃ b : ℕ → κ[X], (z' T.t) ^ (e' T.t) =
      ∑ n ∈ Finset.range (towerDeg e' (T.t + 1)),
        (b n).comp D.f * monomProd e' z' (T.t + 1) n := by
    refine ⟨fun n ↦ -((c₀ n).map D.res), ?_⟩
    have hneg := eq_neg_of_add_eq_zero_left hc₀
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.neg_comp, neg_mul]
  have hw_not_mem' : T.w ∉ D.towerSubalg z' (T.t + 1) := fun hw_sub ↦
    T.hw_not_mem (hsub_eq ▸ DiskTower.mem_towerSubalg_of_mem_towerField_succ D T.t he'_le hspan_t'
      hmonic_t' hmin_deg_t hw_sub (hfld_eq.symm ▸ T.hw_mem))
  have hw_mem' : algebraMap κ[X] (RatFunc κ) T.w ∈ D.towerField z' (T.t + 1) :=
    D.towerField_mono z' (Nat.le_succ T.t) (hfld_eq.symm ▸ T.hw_mem)
  -- Step 7: Assemble the height-`(T.t + 1)` tower `T'` and prove strict index decrease
  let r' : ℕ → ℕ := fun j ↦ if j = T.t + 1 then r_next else T.r j
  let Z' : ℕ → K[X][X] := fun j ↦ if j = T.t + 1 then Z_next else T.Z j
  let c' : ℕ → ℕ → V[X] := fun j n ↦ if j = T.t then c_next n else T.c j n
  have hZ'_mem : ∀ j ≤ T.t + 1, Z' j ∈ D.A := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simp [Z', hZ_next_mem]
    · have hj_le : j ≤ T.t := Nat.lt_succ_iff.mp hlt
      simp [Z', Nat.ne_of_lt hlt, T.hZ_mem j hj_le]
  let T' : DiskTower D :=
    { t := T.t + 1
      ht := by omega
      e := e'
      r := r'
      z := z'
      Z := Z'
      hZ_mem := hZ'_mem
      c := c'
      he_ge := fun j hj ↦ by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · simp [e', he_next_ge]
        · rw [he'_lt j hlt]; exact T.he_ge j hlt
      hr_pos := fun j h1 h2 ↦ by
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · simp [r', hr_next]
        · simp [r', Nat.ne_of_lt hlt, T.hr_pos j h1 (Nat.lt_succ_iff.mp hlt)]
      hZ0 := by simp [Z', T.hZ0]
      hz0 := by
        have h0_ne : (0 : ℕ) ≠ T.t := by have := T.ht; omega
        simp [z', h0_ne, T.hz0]
      hρZ := fun j hj ↦ by
        have hj_le : j ≤ T.t := Nat.lt_succ_iff.mp hj
        have hEq : (⟨Z' j, hZ'_mem j (le_of_lt hj)⟩ : D.A) = ⟨T.Z j, T.hZ_mem j hj_le⟩ :=
          Subtype.ext (by simp [Z', Nat.ne_of_lt hj])
        rw [hEq]
        exact hρZ_le j hj_le
      hrel := fun j hj ↦ by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · have hZ'_lt : ∀ i < T.t + 1, Z' i = T.Z i := fun i hi ↦ by simp [Z', Nat.ne_of_lt hi]
          have h1 : r' (T.t + 1) = r_next := by simp [r']
          have h2 : Z' (T.t + 1) = Z_next := by simp [Z']
          have h3 : Z' T.t = T.Z T.t := by simp [Z']
          have h4 : ∀ n, c' T.t n = c_next n := fun _ ↦ by simp [c']
          rw [h1, h2, h3]
          simpa [h4, monomProd_congr (fun _ _ ↦ rfl) hZ'_lt] using hZ_next_rel
        · have hj_ne : j ≠ T.t + 1 := by omega
          have h1 : r' (j + 1) = T.r (j + 1) := by simp [r', Nat.ne_of_lt hlt]
          have h2 : Z' (j + 1) = T.Z (j + 1) := by simp [Z', Nat.ne_of_lt hlt]
          have h3 : Z' j = T.Z j := by simp [Z', hj_ne]
          have h4 : e' j = T.e j := he'_lt j hlt
          have h5 : ∀ n, c' j n = T.c j n := fun _ ↦ by simp [c', Nat.ne_of_lt hlt]
          have hdeg_j : towerDeg e' (j + 1) = towerDeg T.e (j + 1) :=
            towerDeg_congr fun i hi ↦ he'_lt i (lt_of_lt_of_le hi (Nat.succ_le_of_lt hlt))
          have hmon_j : ∀ n, monomProd e' Z' (j + 1) n = monomProd T.e T.Z (j + 1) n := fun n ↦
            monomProd_congr
              (fun i hi ↦ he'_lt i (lt_of_lt_of_le hi (Nat.succ_le_of_lt hlt)))
              (fun i hi ↦ by simp [Z', show i ≠ T.t + 1 by omega]) n
          rw [h1, h2, h3, h4, hdeg_j]
          simpa [h5, hmon_j] using T.hrel j hlt
      hmin_deg := fun j hj ↦ by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · exact hmin_deg_t
        · have hfld_j : D.towerField z' j = D.towerField T.z j :=
            D.towerField_congr fun i hi ↦ hz'_lt i (lt_trans hi hlt)
          rw [hz'_lt j hlt, he'_lt j hlt,
            minpoly_natDegree_congr_intermediateField hfld_j _]
          exact T.hmin_deg j hlt
      hρZt_not_mem := fun h hρ ↦ by
        have hEq : (⟨Z' (T.t + 1), hZ'_mem (T.t + 1) le_rfl⟩ : D.A) =
            ⟨Z_next, hZ_next_mem⟩ := Subtype.ext (by simp [Z'])
        rw [hEq] at hρ
        exact hZ_next_not hZ_next_mem h hρ
      w := T.w
      hw_mem := hw_mem'
      hw_not_mem := hw_not_mem' }
  refine ⟨T', ?_⟩
  have hDt'_eq : towerDeg T'.e T'.t = Dt * e_next := by
    change towerDeg e' (T.t + 1) = Dt * e_next
    rw [towerDeg_succ, hDt_eq, mul_comm]; simp [e']
  have hq_pos' : 0 < D.f.natDegree / Dt :=
    Nat.div_pos (Nat.le_of_dvd (by have := D.hf; omega) (T.towerDeg_dvd_natDegree_f le_rfl)) hDt_pos
  rw [hDt'_eq, ← Nat.div_div_eq_div_mul]
  exact Nat.div_lt_self hq_pos' (by omega)

/-- No `DiskTower D` can exist over any `DvrPlaneRing V K κ`, by well-founded descent on
`D.f.natDegree / towerDeg T.e T.t`. -/
private theorem not_nonempty_diskTower (D : DvrPlaneRing V K κ) : ¬ Nonempty (DiskTower D) := by
  rintro ⟨T⟩
  suffices h : ∀ n : ℕ, ∀ T : DiskTower D, D.f.natDegree / towerDeg T.e T.t = n → False from
    h _ T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hT
    obtain ⟨T', hlt⟩ := exists_higher_diskTower D T
    exact ih _ (hT ▸ hlt) T' rfl

/-- **Sathaye DVR Degree-Divisibility Rigidity**: for any `DvrPlaneRing V K κ` over a DVR `V`
with characteristic-zero residue field `κ`, either `deg f ∣ deg g` or `deg g ∣ deg f`. -/
public theorem dvd_or_dvd_of_dvr_plane_subalgebra (D : DvrPlaneRing V K κ) :
    D.f.natDegree ∣ D.g.natDegree ∨ D.g.natDegree ∣ D.f.natDegree := by
  by_contra hnot
  push Not at hnot
  exact not_nonempty_diskTower D (exists_baseDiskTower D hnot.1 hnot.2)

end Rigidity

end Polynomial.PlaneFibration
