module

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima

import Mathlib.Data.ZMod.Basic
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Henk's Successive-Minima Lattice-Point Bound

Upper bounds on the number of lattice points in a `0`-symmetric convex body in terms of its
successive minima (Henk's theorem):

1. Weak bound (`dim ≥ 1`): `|(L : Set E) ∩ K| ≤ 2^(n - 1) * ∏ i, ⌊2 / λ_i(L, K) + 1⌋₊`.
2. Strict bound (`dim ≥ 2`): `|(L : Set E) ∩ K| < 2^(n - 1) * ∏ i, ⌊2 / λ_i(L, K) + 1⌋₊`.
3. Euclidean ball specialization (`dim ≥ 2`, `R > 0`):
   `|(L : Set _) ∩ closedBall 0 R| < 2^(n - 1) * ∏ i, ⌊2 * R / λ_i(L, B_n) + 1⌋₊`.
4. Sharpness witness at `dim = 1` (`ℤ ∩ [-1, 1]`): both sides equal `3`.

## Main declarations

- `ZLattice.card_inter_le_two_pow_mul_prod_floor_successiveMin`
- `ZLattice.card_inter_lt_two_pow_mul_prod_floor_successiveMin`
- `ZLattice.card_inter_closedBall_lt_two_pow_mul_prod_floor_successiveMin`
- `ZLattice.card_inter_euclideanUnitBall_one_eq`
-/

public section

open Filter MeasureTheory Metric Set Submodule
open scoped ENNReal Pointwise Topology

namespace ZLattice

private noncomputable def downwardRevSeq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℕ → ℕ
  | 0 => Nat.floor (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + 1)
  | k + 1 =>
    if _ : k + 1 < n then
      Nat.floor (x ⟨n - 1 - (k + 1), by omega⟩ / (downwardRevSeq hn x k : ℝ) + 1) *
        downwardRevSeq hn x k
    else 1

private theorem one_le_downwardRevSeq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (k : ℕ) : 1 ≤ downwardRevSeq hn x k := by
  induction k with
  | zero =>
    rw [downwardRevSeq, Nat.succ_le_iff, Nat.floor_pos]
    linarith [hx ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
  | succ k ih =>
    rw [downwardRevSeq]; split_ifs
    · have hfl : 1 ≤ Nat.floor
          (x ⟨n - 1 - (k + 1), by omega⟩ / (downwardRevSeq hn x k : ℝ) + 1) := by
        rw [Nat.succ_le_iff, Nat.floor_pos]
        linarith [div_nonneg (hx ⟨n - 1 - (k + 1), by omega⟩).le
          (Nat.cast_nonneg (downwardRevSeq hn x k))]
      exact Nat.succ_le_of_lt (Nat.mul_pos hfl ih)
    · exact le_rfl

private theorem lt_downwardRevSeq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {k : ℕ} (hk : k < n) :
    x ⟨n - 1 - k, by omega⟩ < (downwardRevSeq hn x k : ℝ) := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero, downwardRevSeq]
    have hlt := Nat.lt_floor_add_one (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    rwa [Nat.floor_add_one (hx _).le, Nat.cast_add, Nat.cast_one]
  | succ k _ =>
    rw [downwardRevSeq]; split_ifs; push_cast
    have hM : (0 : ℝ) < downwardRevSeq hn x k :=
      Nat.cast_pos.mpr (one_le_downwardRevSeq hn hx k)
    have hq : 0 ≤ x ⟨n - 1 - (k + 1), by omega⟩ / downwardRevSeq hn x k :=
      div_nonneg (hx _).le hM.le
    have hlt : x ⟨n - 1 - (k + 1), by omega⟩ / downwardRevSeq hn x k <
        Nat.floor (x ⟨n - 1 - (k + 1), by omega⟩ / downwardRevSeq hn x k + 1) := by
      rw [Nat.floor_add_one hq, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    calc x ⟨n - 1 - (k + 1), by omega⟩
        = (x ⟨n - 1 - (k + 1), by omega⟩ / downwardRevSeq hn x k) *
            downwardRevSeq hn x k := (div_mul_cancel₀ _ hM.ne').symm
      _ < _ := mul_lt_mul_of_pos_right hlt hM

private theorem downwardRevSeq_dvd_of_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : k₂ < n) :
    downwardRevSeq hn x k₁ ∣ downwardRevSeq hn x k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => simp
  | succ d ih =>
    refine Nat.dvd_trans (ih (by omega)) ?_
    rw [← Nat.add_assoc, downwardRevSeq]
    split_ifs
    · exact dvd_mul_left _ _
    · exfalso; omega

private theorem downwardRevSeq_lt_two_mul_floor {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hx_anti : Antitone x) {k : ℕ} (hk : k < n) :
    downwardRevSeq hn x k < 2 * Nat.floor (x ⟨n - 1 - k, by omega⟩ + 1) := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero, downwardRevSeq]
    have h1 : 1 ≤ Nat.floor (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + 1) :=
      Nat.floor_pos.mpr (by linarith [hx ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩])
    omega
  | succ k ih =>
    have ihk := ih (by omega)
    have hfl_mono : Nat.floor (x ⟨n - 1 - k, by omega⟩ + 1) ≤
        Nat.floor (x ⟨n - 1 - (k + 1), by omega⟩ + 1) :=
      Nat.floor_mono (by linarith [hx_anti (Fin.mk_le_mk.mpr (by omega) :
        (⟨n - 1 - (k + 1), by omega⟩ : Fin n) ≤ ⟨n - 1 - k, by omega⟩)])
    rw [downwardRevSeq]; split_ifs
    set y := x ⟨n - 1 - (k + 1), by omega⟩
    set M := downwardRevSeq hn x k
    have hy : 0 < y := hx _
    have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr (one_le_downwardRevSeq hn hx k)
    rcases lt_or_ge y M with hlt | hle
    · have hfl1 : Nat.floor (y / M + 1) = 1 := by
        rw [Nat.floor_add_one (div_nonneg hy.le hMR.le), Nat.add_eq_right, Nat.floor_eq_zero]
        exact (div_lt_one hMR).mpr hlt
      rw [hfl1, one_mul]; omega
    · refine Nat.cast_lt (α := ℝ).mp ?_; push_cast
      have hlt_y : y < Nat.floor (y + 1) := by
        rw [Nat.floor_add_one hy.le, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one y
      rw [Nat.floor_add_one (div_nonneg hy.le hMR.le), Nat.cast_add, Nat.cast_one]
      calc ((Nat.floor (y / M) : ℝ) + 1) * M
          ≤ (y / M + 1) * M := by gcongr; exact Nat.floor_le (div_nonneg hy.le hMR.le)
        _ = y + M := by field_simp [hMR.ne']
        _ ≤ y + y := by linarith
        _ < 2 * (Nat.floor (y + 1) : ℝ) := by linarith

private noncomputable def downwardMod {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) : ℕ :=
  downwardRevSeq hn x (n - 1 - i)

private theorem one_le_downwardMod {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (i : Fin n) : 1 ≤ downwardMod hn x i :=
  one_le_downwardRevSeq hn hx _

private theorem lt_downwardMod {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (i : Fin n) : x i < (downwardMod hn x i : ℝ) := by
  have h := lt_downwardRevSeq hn hx (k := n - 1 - i) (by omega)
  rwa [show (⟨n - 1 - (n - 1 - i), by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at h

private theorem downwardMod_dvd_of_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {i j : Fin n} (hij : i ≤ j) : downwardMod hn x j ∣ downwardMod hn x i :=
  downwardRevSeq_dvd_of_le hn x (by omega) (by omega)

private theorem downwardMod_last {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    downwardMod hn x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      Nat.floor (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + 1) := by
  simp [downwardMod, downwardRevSeq]

private theorem downwardMod_lt_two_mul_floor {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hx_anti : Antitone x) (i : Fin n) :
    downwardMod hn x i < 2 * Nat.floor (x i + 1) := by
  have h := downwardRevSeq_lt_two_mul_floor hn hx hx_anti (k := n - 1 - i) (by omega)
  rwa [show (⟨n - 1 - (n - 1 - i), by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at h

private theorem nat_prod_lt_prod_of_pos {ι : Type*} (s : Finset ι)
    {f g : ι → ℕ} (hf_pos : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hlt : f i₀ < g i₀) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  rw [← Finset.mul_prod_erase s f hi₀, ← Finset.mul_prod_erase s g hi₀]
  have hpos : 0 < ∏ i ∈ s.erase i₀, f i :=
    Finset.prod_pos fun i hi ↦ hf_pos i (Finset.mem_of_mem_erase hi)
  have hle : ∏ i ∈ s.erase i₀, f i ≤ ∏ i ∈ s.erase i₀, g i :=
    Finset.prod_le_prod fun i hi ↦ hfg i (Finset.mem_of_mem_erase hi)
  exact (Nat.mul_le_mul_left _ hle).trans_lt (Nat.mul_lt_mul_of_pos_right hlt (hpos.trans_le hle))

private theorem prod_two_mul_floor_erase {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    Nat.floor (x j + 1) * ∏ i ∈ Finset.univ.erase j, (2 * Nat.floor (x i + 1)) =
      2 ^ (n - 1) * ∏ i : Fin n, Nat.floor (x i + 1) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun i ↦ Nat.floor (x i + 1)) (Finset.mem_univ j)
  rw [mul_left_comm, hsplit]

private theorem ncard_inter_le_prod_downwardMod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hKs : ∀ x ∈ K, -x ∈ K) (hE : 1 ≤ Module.finrank ℝ E) :
    ((L : Set E) ∩ (K : Set E)).ncard ≤
      ∏ i : Fin (Module.finrank ℝ E),
        downwardMod hE (fun i ↦ 2 / successiveMin L K i) i := by
  classical
  set n := Module.finrank ℝ E
  obtain ⟨b, hb⟩ := exists_basis_mem_flag_of_gauge_lt_successiveMin L hK
  let x : Fin n → ℝ := fun i ↦ 2 / successiveMin L K i
  have hx : ∀ i, 0 < x i := fun i ↦ div_pos zero_lt_two (successiveMin_pos L hK i)
  let m : Fin n → ℕ := downwardMod hE x
  let φ : E → Π i : Fin n, ZMod (m i) := fun v i ↦
    if hv : v ∈ L then ((b.equivFun ⟨v, hv⟩ i : ℤ) : ZMod (m i)) else 0
  have hinj : Set.InjOn φ ((L : Set E) ∩ (K : Set E)) := by
    rintro u ⟨huL, huK⟩ v ⟨hvL, hvK⟩ huv
    by_contra hne
    set d : L := ⟨u, huL⟩ - ⟨v, hvL⟩
    have hd0 : d ≠ 0 := fun hd ↦ hne (sub_eq_zero.mp (congrArg Subtype.val hd))
    have hcoeff0 : b.equivFun d ≠ 0 := fun h ↦ hd0 (b.equivFun.injective (by simpa using h))
    set S_nz : Finset (Fin n) := Finset.univ.filter fun i ↦ b.equivFun d i ≠ 0
    have hS_ne : S_nz.Nonempty := by
      by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      exact hcoeff0 (funext fun i ↦ by_contra fun hnz ↦
        Finset.notMem_empty i (h_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩))
    set j : Fin n := S_nz.max' hS_ne
    have hj_nz : b.equivFun d j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hS_ne)).2
    have hgt0 : ∀ i : Fin n, j < i → b.equivFun d i = 0 := fun i hij ↦ by_contra fun hnz ↦
      (Finset.le_max' S_nz i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩)).not_gt hij
    have hdvd : ∀ i : Fin n, (m j : ℤ) ∣ b.equivFun d i := fun i ↦ by
      rcases le_or_gt i j with hij | hij
      · have hφu : φ u i = ((b.equivFun ⟨u, huL⟩ i : ℤ) : ZMod (m i)) := dite_eq_left huL
        have hφv : φ v i = ((b.equivFun ⟨v, hvL⟩ i : ℤ) : ZMod (m i)) := dite_eq_left hvL
        have hmi_dvd : (m i : ℤ) ∣ b.equivFun d i := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,
            show b.equivFun d i = b.equivFun ⟨u, huL⟩ i - b.equivFun ⟨v, hvL⟩ i by simp [d],
            Int.cast_sub, sub_eq_zero, ← hφu, ← hφv, huv]
        exact (Int.natCast_dvd_natCast.mpr (downwardMod_dvd_of_le hE x hij)).trans hmi_dvd
      · rw [hgt0 i hij]; exact dvd_zero _
    let w : L := b.equivFun.symm (fun i ↦ b.equivFun d i / (m j : ℤ))
    have hw_smul : (m j : ℤ) • w = d := b.equivFun.injective <| by
      ext i; simp only [map_zsmul, Pi.smul_apply, smul_eq_mul, w, LinearEquiv.apply_symm_apply]
      exact Int.mul_ediv_cancel' (hdvd i)
    have hm_posR : (0 : ℝ) < (m j : ℝ) := Nat.cast_pos.mpr (one_le_downwardMod hE hx j)
    have hwE : (w : E) = ((m j : ℝ)⁻¹) • (u - v) := by
      have h1 : (m j : ℝ) • (w : E) = u - v := by
        have hval' : (m j : ℕ) • (w : E) = u - v := by
          simpa [d] using congrArg (Subtype.val : L → E) hw_smul
        rwa [← Nat.cast_smul_eq_nsmul ℝ] at hval'
      rw [← h1, smul_smul, inv_mul_cancel₀ hm_posR.ne', one_smul]
    have hgauge_uv : gauge (K : Set E) (u - v) ≤ 2 := by
      calc gauge (K : Set E) (u - v) = gauge (K : Set E) (u + -v) := by rw [sub_eq_add_neg]
        _ ≤ gauge (K : Set E) u + gauge (K : Set E) (-v) :=
            gauge_add_le K.convex (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hK)) u (-v)
        _ ≤ 1 + 1 := add_le_add (gauge_le_one_of_mem huK) (gauge_le_one_of_mem (hKs v hvK))
        _ = 2 := by norm_num
    have hgauge_w : gauge (K : Set E) (w : E) < successiveMin L K j := by
      rw [hwE, gauge_smul_of_nonneg (inv_nonneg.mpr hm_posR.le), smul_eq_mul, ← div_eq_inv_mul]
      refine (div_le_div_of_nonneg_right hgauge_uv hm_posR.le).trans_lt ?_
      rw [div_lt_iff₀ hm_posR]
      have hlt := lt_downwardMod hE hx j
      rw [div_lt_iff₀ (successiveMin_pos L hK j)] at hlt
      simpa [x, m, mul_comm] using hlt
    have hw_repr0 : (b.ofZLatticeBasis ℝ L).repr (w : E) j = 0 :=
      (b.ofZLatticeBasis ℝ L).mem_flag_iff_repr_eq_zero.mp (hb j (w : E) w.2 hgauge_w) j le_rfl
    have hw_coord0 : b.equivFun w j = 0 := Int.cast_eq_zero (α := ℝ).mp <| by
      simpa [Module.Basis.ofZLatticeBasis_repr_apply, Module.Basis.equivFun_apply] using hw_repr0
    have h1 := congrFun (congrArg b.equivFun hw_smul) j
    simp only [map_zsmul, Pi.smul_apply, smul_eq_mul, hw_coord0, mul_zero] at h1
    exact hj_nz h1.symm
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨Nat.ne_of_gt (one_le_downwardMod hE hx i)⟩
  simpa [Set.ncard_univ, Nat.card_pi, ZMod.card, m] using
    Set.ncard_le_ncard_of_injOn φ (fun _ _ ↦ Set.mem_univ _) hinj Set.finite_univ

/-- **Henk's lattice-point bound (weak inequality, `dim ≥ 1`)**: for any full discrete lattice
`L` in a real normed space `E` of dimension `n ≥ 1` and any `0`-symmetric convex body `K` with
`0 ∈ interior K`, the number of lattice points in `K` satisfies
`|(L : Set E) ∩ K| ≤ 2 ^ (n - 1) * ∏ i, ⌊2 / λ_i(L, K) + 1⌋₊`. -/
theorem card_inter_le_two_pow_mul_prod_floor_successiveMin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hKs : ∀ x ∈ K, -x ∈ K) (hE : 1 ≤ Module.finrank ℝ E) :
    ((L : Set E) ∩ (K : Set E)).ncard ≤
      2 ^ (Module.finrank ℝ E - 1) *
        ∏ i : Fin (Module.finrank ℝ E), Nat.floor (2 / successiveMin L K i + 1) := by
  set n := Module.finrank ℝ E
  let x : Fin n → ℝ := fun i ↦ 2 / successiveMin L K i
  have hx : ∀ i, 0 < x i := fun i ↦ div_pos zero_lt_two (successiveMin_pos L hK i)
  have hx_anti : Antitone x := fun i j hij ↦
    div_le_div_of_nonneg_left zero_le_two (successiveMin_pos L hK i)
      (monotone_successiveMin L hK hij)
  refine (ncard_inter_le_prod_downwardMod L hK hKs hE).trans ?_
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt hE zero_lt_one⟩
  rw [← Finset.mul_prod_erase Finset.univ (downwardMod hE x) (Finset.mem_univ j_last),
    downwardMod_last hE x, ← prod_two_mul_floor_erase x j_last]
  exact Nat.mul_le_mul_left _ (Finset.prod_le_prod fun i _ ↦
    (downwardMod_lt_two_mul_floor hE hx hx_anti i).le)

/-- **Henk's lattice-point bound (strict inequality, `dim ≥ 2`)**: for any full discrete
lattice `L` in a real normed space `E` of dimension `n ≥ 2` and any `0`-symmetric convex body `K`
with `0 ∈ interior K`,
`|(L : Set E) ∩ K| < 2 ^ (n - 1) * ∏ i, ⌊2 / λ_i(L, K) + 1⌋₊`. -/
theorem card_inter_lt_two_pow_mul_prod_floor_successiveMin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hKs : ∀ x ∈ K, -x ∈ K) (hE : 2 ≤ Module.finrank ℝ E) :
    ((L : Set E) ∩ (K : Set E)).ncard <
      2 ^ (Module.finrank ℝ E - 1) *
        ∏ i : Fin (Module.finrank ℝ E), Nat.floor (2 / successiveMin L K i + 1) := by
  set n := Module.finrank ℝ E
  have hn : 0 < n := by omega
  let x : Fin n → ℝ := fun i ↦ 2 / successiveMin L K i
  have hx : ∀ i, 0 < x i := fun i ↦ div_pos zero_lt_two (successiveMin_pos L hK i)
  have hx_anti : Antitone x := fun i j hij ↦
    div_le_div_of_nonneg_left zero_le_two (successiveMin_pos L hK i)
      (monotone_successiveMin L hK hij)
  refine lt_of_le_of_lt (ncard_inter_le_prod_downwardMod L hK hKs (by omega : 1 ≤ n)) ?_
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let j_zero : Fin n := ⟨0, hn⟩
  have hj0_mem : j_zero ∈ Finset.univ.erase j_last :=
    Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j_zero, j_last] at this; omega,
        Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ (downwardMod hn x) (Finset.mem_univ j_last),
    downwardMod_last hn x, ← prod_two_mul_floor_erase x j_last]
  exact Nat.mul_lt_mul_of_pos_left (nat_prod_lt_prod_of_pos _
    (fun i _ ↦ one_le_downwardMod hn hx i)
    (fun i _ ↦ (downwardMod_lt_two_mul_floor hn hx hx_anti i).le)
    hj0_mem (downwardMod_lt_two_mul_floor hn hx hx_anti j_zero))
    (Nat.floor_pos.mpr (by linarith [hx j_last]))

/-- **Euclidean ball specialization of Henk's bound**: for any full discrete lattice `L` in
`EuclideanSpace ℝ (Fin n)` with `2 ≤ n` and any radius `R > 0`,
`|(L : Set _) ∩ closedBall 0 R| < 2 ^ (n - 1) * ∏ i, ⌊2 * R / λ_i(L, B_n) + 1⌋₊`. -/
theorem card_inter_closedBall_lt_two_pow_mul_prod_floor_successiveMin
    {n : ℕ} (hn : 2 ≤ n) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] {R : ℝ} (hR : 0 < R) :
    ((L : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R).ncard <
      2 ^ (n - 1) *
        ∏ i, Nat.floor (2 * R / successiveMin L (ConvexBody.euclideanUnitBall n) i + 1) := by
  let B := ConvexBody.euclideanUnitBall n
  let K : ConvexBody (EuclideanSpace ℝ (Fin n)) := R • B
  have hK_coe : (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall 0 R := by
    ext x
    simp only [K, B, ConvexBody.coe_smul, Set.mem_smul_set, ConvexBody.coe_euclideanUnitBall,
      Metric.mem_closedBall, dist_zero_right]
    refine ⟨?_, fun hx ↦ ⟨R⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩⟩
    · rintro ⟨y, hy, rfl⟩; rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_le_of_le_one_right hR.le hy
    · rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul, div_le_one hR]
  have hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) :=
    hK_coe ▸ mem_interior.mpr ⟨Metric.ball 0 R, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self hR⟩
  have hKs : ∀ x ∈ K, -x ∈ K := fun x hx ↦ by
    change x ∈ (K : Set _) at hx; change -x ∈ (K : Set _)
    rw [hK_coe, Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rwa [norm_neg]
  have hlt := card_inter_lt_two_pow_mul_prod_floor_successiveMin L hK0 hKs
    (by simpa [finrank_euclideanSpace_fin] using hn)
  rw [hK_coe] at hlt
  rw [show 2 ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) = 2 ^ (n - 1) by
    rw [finrank_euclideanSpace_fin]] at hlt
  refine hlt.trans_eq ?_
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [successiveMin_smul L B hR i, div_div_eq_mul_div]

/-- **Sharpness of Henk's bound at `n = 1`**: for `L = ℤ ⊆ ℝ` realized as the standard
1-dimensional lattice `(1 : Matrix (Fin 1) (Fin 1) ℝ).euclideanColLattice` and `K` the unit ball
`[-1, 1]`, both `|(L : Set _) ∩ K|` and `2 ^ (1 - 1) * ∏ i, ⌊2 / λ_i + 1⌋₊` equal `3`, so the
strict inequality `<` fails in dimension `1`. -/
theorem card_inter_euclideanUnitBall_one_eq :
    let L := (1 : Matrix (Fin 1) (Fin 1) ℝ).euclideanColLattice
    let K := ConvexBody.euclideanUnitBall 1
    ((L : Set (EuclideanSpace ℝ (Fin 1))) ∩ (K : Set (EuclideanSpace ℝ (Fin 1)))).ncard = 3 ∧
      2 ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1) *
        ∏ i, Nat.floor (2 / successiveMin L K i + 1) = 3 := by
  intro L K
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0 := by simp
  have hdisc : DiscreteTopology L := Matrix.discreteTopology_euclideanColLattice h1
  have hlat : IsZLattice ℝ L := Matrix.isZLattice_euclideanColLattice h1
  have hlam := Matrix.successiveMin_zero_euclideanColLattice_one zero_lt_one
  have hrhs : 2 ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1) *
      ∏ i, Nat.floor (2 / successiveMin L K i + 1) = 3 := by
    rw [show 2 ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1) = 1 by
      rw [finrank_euclideanSpace_fin, Nat.sub_self, pow_zero], one_mul]
    let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) :=
      ⟨0, by rw [finrank_euclideanSpace_fin]; exact zero_lt_one⟩
    have hprod :
        ∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))),
          Nat.floor (2 / successiveMin L K i + 1) =
          Nat.floor (2 / successiveMin L K i₀ + 1) := by
      refine Finset.prod_eq_single i₀ ?_ ?_
      · intro i _ hi
        exfalso; apply hi; ext
        have hlt : (i : ℕ) < 1 := i.isLt.trans_eq finrank_euclideanSpace_fin
        dsimp [i₀]; omega
      · simp
    rw [hprod, hlam]
    norm_num
  refine ⟨?_, hrhs⟩
  let v : ℤ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 fun _ ↦ (k : ℝ)
  have hv_inj : Function.Injective v := fun a b hab ↦
    Int.cast_injective (congrFun (congrArg WithLp.ofLp hab) 0)
  have hset : (L : Set (EuclideanSpace ℝ (Fin 1))) ∩ (K : Set (EuclideanSpace ℝ (Fin 1))) =
      v '' ({-1, 0, 1} : Set ℤ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, v]
    constructor
    · rintro ⟨hxL, hxK⟩
      change x ∈ L at hxL; change x ∈ K at hxK
      rw [Matrix.mem_euclideanColLattice_iff] at hxL
      rw [ConvexBody.mem_euclideanUnitBall] at hxK
      rcases hxL with ⟨z, rfl⟩
      rw [EuclideanSpace.norm_eq] at hxK
      have hxK' : |(z 0 : ℝ)| ≤ 1 := by simpa [Real.sqrt_sq_eq_abs] using hxK
      have hz0 : z 0 = -1 ∨ z 0 = 0 ∨ z 0 = 1 := by
        have hI : |z 0| ≤ 1 := by exact_mod_cast hxK'
        rcases abs_le.mp hI with ⟨hlo, hhi⟩; omega
      exact ⟨z 0, hz0, by ext i; rw [Fin.eq_zero i]; simp⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, ?_⟩
      · change _ ∈ L; rw [Matrix.mem_euclideanColLattice_iff]
        exact ⟨fun _ ↦ k, by ext i; rw [Fin.eq_zero i]; simp [Matrix.mulVec, dotProduct]⟩
      · change _ ∈ K; rw [ConvexBody.mem_euclideanUnitBall, EuclideanSpace.norm_eq]
        have hkabs : |(k : ℝ)| ≤ 1 := by rcases hk with rfl | rfl | rfl <;> norm_num
        simpa [Real.norm_eq_abs] using hkabs
  rw [hset, Set.ncard_image_of_injective _ hv_inj,
    show ({-1, 0, 1} : Set ℤ) = ↑({-1, 0, 1} : Finset ℤ) by simp, Set.ncard_coe_finset]
  decide

end ZLattice
