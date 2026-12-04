module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.QuadraticForm.Real

import PaperLib.LinearAlgebra.QuadraticForm.CompactComparison
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Lorentzian Positive Cones and Locally Finite Hyperplane Arrangements

Linear-algebraic and topological theory for Lorentzian (`sigPos q = 1`) real quadratic forms,
their positive cones, and locally finite orthogonal hyperplane arrangements:

1. **Lorentzian positive cones** (`QuadraticForm.lorentzPositiveCone`): negative definiteness on
   `h₀^\perp \ {0}`, closure/frontier formulas, reverse Cauchy–Schwarz, light-cone pairing
   positivity, openness, convexity, connectedness, positive scaling, and basepoint invariance.
2. **Local finiteness & boundary ray avoidance**: compact sublevels of `PosDef` forms, local and
   compact finiteness of `{a^\perp | a ∈ A}` on `lorentzPositiveCone q h₀` for closed discrete
   bounded-below `A`, and segment avoidance at `u ∉ H₀` (`A ⊆ H₀`).
3. **Chambers, open boundary patches & subspace avoidance** (`QuadraticForm.hyperplaneComplement`,
   `QuadraticForm.IsChamber`): half-space characterization, convexity, openness, unique chamber
   closure, open boundary patches, and Baire avoidance of countably many proper submodules.
4. **Signature `(1, 2)` Minkowski examples** (`QuadraticForm.minkowskiForm12`): concrete examples
   and sharpness counterexamples when `-c ≤ q a` or `A ⊆ H₀` is omitted.
-/

@[expose] public section

open Set QuadraticMap
open scoped Pointwise

namespace QuadraticForm

/-! ### 1. Lorentzian positive cone and orthogonal splitting along a timelike basepoint -/

section ConeDefs

variable {R H : Type*} [CommRing R] [LinearOrder R] [AddCommGroup H] [Module R H]

/-- The **Lorentzian positive cone** `{x : H | 0 < q x ∧ 0 < q.polarBilin h₀ x}` of `q` at `h₀`. -/
def lorentzPositiveCone (q : _root_.QuadraticForm R H) (h₀ : H) : Set H :=
  {x : H | 0 < q x ∧ 0 < q.polarBilin h₀ x}

/-- Unfolding lemma for `lorentzPositiveCone`. -/
theorem lorentzPositiveCone_def (q : _root_.QuadraticForm R H) (h₀ : H) :
    lorentzPositiveCone q h₀ = {x : H | 0 < q x ∧ 0 < q.polarBilin h₀ x} := rfl

/-- Membership characterization for `lorentzPositiveCone`. -/
@[simp, grind =]
theorem mem_lorentzPositiveCone_iff {q : _root_.QuadraticForm R H} {h₀ x : H} :
    x ∈ lorentzPositiveCone q h₀ ↔ 0 < q x ∧ 0 < q.polarBilin h₀ x := Iff.rfl

variable [IsStrictOrderedRing R]

/-- A timelike basepoint `h₀` (`0 < q h₀`) belongs to its own positive cone. -/
theorem mem_lorentzPositiveCone_self {q : _root_.QuadraticForm R H} {h₀ : H} (hh₀ : 0 < q h₀) :
    h₀ ∈ lorentzPositiveCone q h₀ :=
  ⟨hh₀, by rw [q.polarBilin_apply_apply, polar_self, two_nsmul]; exact add_pos hh₀ hh₀⟩

private theorem smul_mem_cone {q : _root_.QuadraticForm R H} {h₀ x : H} {c : R}
    (hc : 0 < c) (hx : x ∈ lorentzPositiveCone q h₀) : c • x ∈ lorentzPositiveCone q h₀ :=
  ⟨by rw [QuadraticMap.map_smul, smul_eq_mul]; exact mul_pos (mul_pos hc hc) hx.1,
    by rw [map_smul, smul_eq_mul]; exact mul_pos hc hx.2⟩

/-- Rescaling the basepoint by a positive scalar leaves `lorentzPositiveCone` unchanged. -/
@[simp]
theorem lorentzPositiveCone_smul (q : _root_.QuadraticForm R H) (h₀ : H) {c : R} (hc : 0 < c) :
    lorentzPositiveCone q (c • h₀) = lorentzPositiveCone q h₀ := by
  ext x; simp [mem_lorentzPositiveCone_iff, mul_pos_iff_of_pos_left hc]

end ConeDefs

section ScalingAndSplitting

/-- Pointwise scaling of `lorentzPositiveCone q h₀` by a positive scalar `c` fixes the cone. -/
theorem smul_lorentzPositiveCone {K H : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup H] [Module K H] (q : _root_.QuadraticForm K H) (h₀ : H) {c : K} (hc : 0 < c) :
    c • lorentzPositiveCone q h₀ = lorentzPositiveCone q h₀ := by
  ext x; refine ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ smul_mem_cone hc hy, fun hx ↦
    ⟨c⁻¹ • x, smul_mem_cone (inv_pos.mpr hc) hx, by
      dsimp only; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩⟩

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

private theorem polarBilin_sub_proj_eq_zero {q : _root_.QuadraticForm ℝ H} {h₀ : H}
    (hh₀ : q h₀ ≠ 0) (x : H) :
    q.polarBilin h₀ (x - (q.polarBilin h₀ x / (2 * q h₀)) • h₀) = 0 := by
  rw [map_sub, map_smul, smul_eq_mul, q.polarBilin_apply_apply h₀ h₀, polar_self, two_nsmul,
    ← two_mul, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hh₀), sub_self]

private theorem polarBilin_add_ortho {q : _root_.QuadraticForm ℝ H} {h₀ v w : H}
    (hv : q.polarBilin h₀ v = 0) (hw : q.polarBilin h₀ w = 0) (s t : ℝ) :
    q.polarBilin (s • h₀ + v) (t • h₀ + w) = 2 * s * t * q h₀ + q.polarBilin v w := by
  have hvh₀ : q.polarBilin v h₀ = 0 := by
    rw [q.polarBilin_apply_apply, polar_comm, ← q.polarBilin_apply_apply, hv]
  have hh₀h₀ : q.polarBilin h₀ h₀ = 2 * q h₀ := by
    rw [q.polarBilin_apply_apply, polar_self, two_nsmul]; ring
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hw, hvh₀, hh₀h₀]; ring

private theorem apply_add_ortho {q : _root_.QuadraticForm ℝ H} {h₀ v : H}
    (hv : q.polarBilin h₀ v = 0) (s : ℝ) : q (s • h₀ + v) = s ^ 2 * q h₀ + q v := by
  rw [QuadraticMap.map_add q, QuadraticMap.map_smul, ← q.polarBilin_apply_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hv]; ring

private theorem polarBilin_nondegenerate {q : _root_.QuadraticForm ℝ H} (hq : q.Nondegenerate) :
    LinearMap.BilinForm.Nondegenerate q.polarBilin := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact QuadraticMap.nondegenerate_polar_iff.mpr hq

variable [FiniteDimensional ℝ H]

/-- If `sigPos q = 1` and `0 < q h₀`, then `q` is nonpositive on `{w | q.polarBilin h₀ w = 0}`. -/
theorem apply_nonpos_of_polarBilin_eq_zero {q : _root_.QuadraticForm ℝ H} (hsig : sigPos q = 1)
    {h₀ : H} (hh₀ : 0 < q h₀) {w : H} (hw : q.polarBilin h₀ w = 0) : q w ≤ 0 := by
  by_contra hpos
  let v : Fin 2 → H := ![h₀, w]
  have hortho : q.polarBilin.IsOrthoᵢ v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hw
    · change q.polarBilin w h₀ = 0
      rw [q.polarBilin_apply_apply, polar_comm, ← q.polarBilin_apply_apply, hw]
    · exact (hij rfl).elim
  have hvpos : ∀ i : Fin 2, 0 < q (v i) := fun i ↦ by
    fin_cases i <;> [exact hh₀; exact not_le.mp hpos]
  have hcard := QuadraticForm.card_le_sigPos_of_isOrthoᵢ hortho hvpos
  rw [Fintype.card_fin, hsig] at hcard; omega

private theorem abs_polarBilin_le_of_ortho {q : _root_.QuadraticForm ℝ H} (hsig : sigPos q = 1)
    {h₀ : H} (hh₀ : 0 < q h₀) {v w : H} (hv : q.polarBilin h₀ v = 0)
    (hw : q.polarBilin h₀ w = 0) :
    |q.polarBilin v w| ≤ 2 * Real.sqrt (-q v) * Real.sqrt (-q w) := by
  let W : Submodule ℝ H := LinearMap.ker (q.polarBilin h₀)
  have hnn : ∀ u : W, 0 ≤ ((-q).restrict W) u := fun u ↦
    neg_nonneg.mpr (apply_nonpos_of_polarBilin_eq_zero hsig hh₀ u.2)
  have hcs := QuadraticForm.abs_polar_le_two_mul_sqrt_mul_sqrt hnn ⟨v, hv⟩ ⟨w, hw⟩
  have hpol : QuadraticMap.polar ((-q).restrict W) ⟨v, hv⟩ ⟨w, hw⟩ = -q.polarBilin v w := by
    simp only [QuadraticMap.polar, QuadraticMap.restrict_apply, neg_apply, Submodule.coe_add,
      q.polarBilin_apply_apply]; ring
  rwa [hpol, abs_neg] at hcs

/-- **Negative definiteness on `h₀^\perp \ {0}`.** For nondegenerate `q` with `sigPos q = 1` and
`0 < q h₀`, every nonzero `w` with `q.polarBilin h₀ w = 0` satisfies `q w < 0`. -/
theorem apply_lt_zero_of_ne_zero_of_polarBilin_eq_zero {q : _root_.QuadraticForm ℝ H}
    (hq : q.Nondegenerate) (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀) {w : H}
    (hw_ne : w ≠ 0) (hw : q.polarBilin h₀ w = 0) : q w < 0 := by
  refine lt_of_le_of_ne (apply_nonpos_of_polarBilin_eq_zero hsig hh₀ hw) fun hqw ↦ hw_ne ?_
  refine (polarBilin_nondegenerate hq).1 w fun x ↦ ?_
  let s : ℝ := q.polarBilin h₀ x / (2 * q h₀)
  have hu : q.polarBilin h₀ (x - s • h₀) = 0 := polarBilin_sub_proj_eq_zero hh₀.ne' x
  have hwu : q.polarBilin w (x - s • h₀) = 0 := by
    have habs := abs_polarBilin_le_of_ortho hsig hh₀ hw hu
    rwa [hqw, neg_zero, Real.sqrt_zero, mul_zero, zero_mul, abs_nonpos_iff] at habs
  have hwh₀ : q.polarBilin w h₀ = 0 := by
    rw [q.polarBilin_apply_apply, polar_comm, ← q.polarBilin_apply_apply, hw]
  rw [show x = s • h₀ + (x - s • h₀) by abel, map_add, map_smul, smul_eq_mul, hwh₀, hwu]; ring

end ScalingAndSplitting

/-! ### 2. Topological closure, frontier, reverse Cauchy–Schwarz, and convexity -/

section ConeTopology

private theorem exists_pos_smul_mem_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x w : E) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ x + δ • w ∈ Metric.ball x r ∧ x - δ • w ∈ Metric.ball x r := by
  let δ : ℝ := r / (2 * (‖w‖ + 1)); have hδ : 0 < δ := div_pos hr (by positivity)
  have hpos : 0 < ‖w‖ + 1 := by positivity
  have hnorm : ‖δ • w‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    calc δ * ‖w‖ ≤ δ * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (lt_add_one ‖w‖).le hδ.le
      _ = r / 2 := by dsimp [δ]; field_simp [hpos.ne']
      _ < r := half_lt_self hr
  exact ⟨δ, hδ, by simpa [Metric.mem_ball, dist_eq_norm] using hnorm,
    by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hnorm⟩

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

private theorem continuous_polarBilin_right (q : _root_.QuadraticForm ℝ H) (x : H) :
    Continuous (fun y : H ↦ q.polarBilin x y) := by
  rw [show (fun y : H ↦ q.polarBilin x y) = fun y ↦ q (x + y) - q x - q y by
    ext y; rw [q.polarBilin_apply_apply, polar]]
  have := q.continuous; fun_prop

/-- The Lorentzian positive cone `lorentzPositiveCone q h₀` is open in `H`. -/
theorem isOpen_lorentzPositiveCone (q : _root_.QuadraticForm ℝ H) (h₀ : H) :
    IsOpen (lorentzPositiveCone q h₀) :=
  (isOpen_lt continuous_const q.continuous).inter
    (isOpen_lt continuous_const (continuous_polarBilin_right q h₀))

/-- Topological closure of `lorentzPositiveCone q h₀` when `0 < q h₀`. -/
theorem closure_lorentzPositiveCone_eq {q : _root_.QuadraticForm ℝ H} {h₀ : H} (hh₀ : 0 < q h₀) :
    closure (lorentzPositiveCone q h₀) = {x : H | 0 ≤ q x ∧ 0 ≤ q.polarBilin h₀ x} := by
  refine Subset.antisymm (closure_minimal (fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
    ((isClosed_le continuous_const q.continuous).inter
      (isClosed_le continuous_const (continuous_polarBilin_right q h₀)))) fun x ⟨hqx, hpx⟩ ↦ ?_
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball, _⟩ := exists_pos_smul_mem_ball x h₀ hε
  refine ⟨x + δ • h₀, ⟨?_, ?_⟩, by rwa [Metric.mem_ball, dist_comm] at hball⟩
  · rw [QuadraticMap.map_add q, QuadraticMap.map_smul, polar_smul_right, polar_comm,
      ← q.polarBilin_apply_apply]; simp only [smul_eq_mul]
    linarith [mul_nonneg hδ.le hpx, mul_pos (mul_pos hδ hδ) hh₀]
  · rw [map_add, map_smul, smul_eq_mul, q.polarBilin_apply_apply h₀ h₀, polar_self, two_nsmul]
    linarith [mul_pos hδ hh₀]

/-- Membership characterization for `closure (lorentzPositiveCone q h₀)`. -/
theorem mem_closure_lorentzPositiveCone_iff {q : _root_.QuadraticForm ℝ H} {h₀ : H}
    (hh₀ : 0 < q h₀) {x : H} :
    x ∈ closure (lorentzPositiveCone q h₀) ↔ 0 ≤ q x ∧ 0 ≤ q.polarBilin h₀ x := by
  rw [closure_lorentzPositiveCone_eq hh₀, mem_ofPred_eq]

/-- Characterization of `frontier (lorentzPositiveCone q h₀)` when `sigPos q = 1` and `0 < q h₀`. -/
theorem mem_frontier_lorentzPositiveCone_iff {q : _root_.QuadraticForm ℝ H} (hsig : sigPos q = 1)
    {h₀ : H} (hh₀ : 0 < q h₀) {x : H} :
    x ∈ frontier (lorentzPositiveCone q h₀) ↔ q x = 0 ∧ 0 ≤ q.polarBilin h₀ x := by
  rw [frontier, (isOpen_lorentzPositiveCone q h₀).interior_eq, mem_sdiff,
    mem_closure_lorentzPositiveCone_iff hh₀, mem_lorentzPositiveCone_iff]
  refine ⟨fun ⟨⟨hqx, hpx⟩, hnot⟩ ↦ ⟨?_, hpx⟩, fun ⟨hq0, hpx⟩ ↦ ⟨⟨hq0.ge, hpx⟩, fun h ↦ h.1.ne' hq0⟩⟩
  by_contra hne
  have hqx_pos : 0 < q x := lt_of_le_of_ne hqx (Ne.symm hne)
  have hpx_ne : q.polarBilin h₀ x ≠ 0 := fun hp0 ↦
    (apply_nonpos_of_polarBilin_eq_zero hsig hh₀ hp0).not_gt hqx_pos
  exact hnot ⟨hqx_pos, lt_of_le_of_ne hpx (Ne.symm hpx_ne)⟩

/-- On a nondegenerate Lorentzian space, `frontier (lorentzPositiveCone q h₀) \ {0}` consists of
isotropic vectors pairing strictly positively with `h₀`. -/
theorem mem_frontier_lorentzPositiveCone_diff_zero_iff {q : _root_.QuadraticForm ℝ H}
    (hq : q.Nondegenerate) (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀) {x : H} :
    x ∈ frontier (lorentzPositiveCone q h₀) \ {0} ↔ q x = 0 ∧ 0 < q.polarBilin h₀ x := by
  rw [mem_sdiff, mem_frontier_lorentzPositiveCone_iff hsig hh₀, mem_singleton_iff]
  refine ⟨fun ⟨⟨hq0, hpx⟩, hx0⟩ ↦ ⟨hq0, lt_of_le_of_ne hpx fun hp0 ↦
    (apply_lt_zero_of_ne_zero_of_polarBilin_eq_zero hq hsig hh₀ hx0 hp0.symm).ne hq0⟩,
    fun ⟨hq0, hpx⟩ ↦ ⟨⟨hq0, hpx.le⟩, fun h0 ↦ by simp [h0] at hpx⟩⟩

private theorem ortho_cone_decomp {q : _root_.QuadraticForm ℝ H} (hsig : sigPos q = 1)
    {h₀ : H} (hh₀ : 0 < q h₀) {x y : H} (hpx : 0 ≤ q.polarBilin h₀ x)
    (hpy : 0 ≤ q.polarBilin h₀ y) :
    ∃ A B a b : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ a ∧ 0 ≤ b ∧
      (0 < q.polarBilin h₀ x → 0 < A) ∧ (0 < q.polarBilin h₀ y → 0 < B) ∧
      q x = A ^ 2 - a ^ 2 ∧ q y = B ^ 2 - b ^ 2 ∧ 2 * (A * B - a * b) ≤ q.polarBilin x y := by
  let s := q.polarBilin h₀ x / (2 * q h₀); let t := q.polarBilin h₀ y / (2 * q h₀)
  let A := s * Real.sqrt (q h₀); let B := t * Real.sqrt (q h₀)
  let a := Real.sqrt (-q (x - s • h₀)); let b := Real.sqrt (-q (y - t • h₀))
  have hv : q.polarBilin h₀ (x - s • h₀) = 0 := polarBilin_sub_proj_eq_zero hh₀.ne' x
  have hw : q.polarBilin h₀ (y - t • h₀) = 0 := polarBilin_sub_proj_eq_zero hh₀.ne' y
  have hqv_nn := neg_nonneg.mpr (apply_nonpos_of_polarBilin_eq_zero hsig hh₀ hv)
  have hqw_nn := neg_nonneg.mpr (apply_nonpos_of_polarBilin_eq_zero hsig hh₀ hw)
  have hqx : q x = A ^ 2 - a ^ 2 := by
    conv_lhs => rw [show x = s • h₀ + (x - s • h₀) by abel]
    rw [apply_add_ortho hv, mul_pow, Real.sq_sqrt hh₀.le, Real.sq_sqrt hqv_nn]; ring
  have hqy : q y = B ^ 2 - b ^ 2 := by
    conv_lhs => rw [show y = t • h₀ + (y - t • h₀) by abel]
    rw [apply_add_ortho hw, mul_pow, Real.sq_sqrt hh₀.le, Real.sq_sqrt hqw_nn]; ring
  have hpol : q.polarBilin x y = 2 * s * t * q h₀ + q.polarBilin (x - s • h₀) (y - t • h₀) := by
    conv_lhs => rw [show x = s • h₀ + (x - s • h₀) by abel, show y = t • h₀ + (y - t • h₀) by abel]
    exact polarBilin_add_ortho hv hw s t
  have hAB : A * B = s * t * q h₀ := by
    dsimp [A, B]; rw [mul_mul_mul_comm, Real.mul_self_sqrt hh₀.le]
  exact ⟨A, B, a, b, mul_nonneg (div_nonneg hpx (by positivity)) (Real.sqrt_nonneg _),
    mul_nonneg (div_nonneg hpy (by positivity)) (Real.sqrt_nonneg _),
    Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    fun hx ↦ mul_pos (div_pos hx (by positivity)) (Real.sqrt_pos.mpr hh₀),
    fun hy ↦ mul_pos (div_pos hy (by positivity)) (Real.sqrt_pos.mpr hh₀), hqx, hqy,
    by linarith [neg_le_of_abs_le (abs_polarBilin_le_of_ortho hsig hh₀ hv hw)]⟩

private theorem closed_cone_ineq {q : _root_.QuadraticForm ℝ H} (hsig : sigPos q = 1)
    {h₀ : H} (hh₀ : 0 < q h₀) {x y : H} (hx : x ∈ closure (lorentzPositiveCone q h₀))
    (hy : y ∈ closure (lorentzPositiveCone q h₀)) :
    0 ≤ q.polarBilin x y ∧ 4 * q x * q y ≤ (q.polarBilin x y) ^ 2 := by
  rw [mem_closure_lorentzPositiveCone_iff hh₀] at hx hy
  obtain ⟨A, B, a, b, hA_nn, hB_nn, _, hb_nn, _, _, hqx, hqy, hlow⟩ :=
    ortho_cone_decomp hsig hh₀ hx.2 hy.2
  have hab_le : a * b ≤ A * B := mul_le_mul (le_of_sq_le_sq (by linarith : a ^ 2 ≤ A ^ 2) hA_nn)
    (le_of_sq_le_sq (by linarith : b ^ 2 ≤ B ^ 2) hB_nn) hb_nn hA_nn
  have hsq_le : (2 * (A * B - a * b)) ^ 2 ≤ (q.polarBilin x y) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlow 2
  exact ⟨by linarith, by rw [hqx, hqy]; nlinarith [sq_nonneg (A * b - a * B)]⟩

/-- **Nonnegativity of polar pairing on the closed positive cone.** -/
theorem polarBilin_nonneg_of_mem_closure {q : _root_.QuadraticForm ℝ H} (hsig : sigPos q = 1)
    {h₀ : H} (hh₀ : 0 < q h₀) {x y : H} (hx : x ∈ closure (lorentzPositiveCone q h₀))
    (hy : y ∈ closure (lorentzPositiveCone q h₀)) : 0 ≤ q.polarBilin x y :=
  (closed_cone_ineq hsig hh₀ hx hy).1

/-- **Reverse Cauchy–Schwarz inequality on the closed positive cone.** -/
theorem four_mul_le_sq_polarBilin_of_mem_closure {q : _root_.QuadraticForm ℝ H}
    (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀) {x y : H}
    (hx : x ∈ closure (lorentzPositiveCone q h₀)) (hy : y ∈ closure (lorentzPositiveCone q h₀)) :
    4 * q x * q y ≤ (q.polarBilin x y) ^ 2 :=
  (closed_cone_ineq hsig hh₀ hx hy).2

/-- Any two vectors in `lorentzPositiveCone q h₀` have strictly positive polar pairing. -/
theorem polarBilin_pos_of_mem_lorentzPositiveCone {q : _root_.QuadraticForm ℝ H}
    (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀) {x y : H}
    (hx : x ∈ lorentzPositiveCone q h₀) (hy : y ∈ lorentzPositiveCone q h₀) :
    0 < q.polarBilin x y := by
  obtain ⟨hnn, hrcs⟩ := closed_cone_ineq hsig hh₀ (subset_closure hx) (subset_closure hy)
  have hpos_sq : 0 < (q.polarBilin x y) ^ 2 := lt_of_lt_of_le (by positivity [hx.1, hy.1]) hrcs
  exact lt_of_le_of_ne hnn fun h0 ↦ by simp [← h0] at hpos_sq

/-- **Strict light-cone pairing inequality** for `x ∈ lorentzPositiveCone q h₀` and nonzero `y` in
`closure (lorentzPositiveCone q h₀)`. -/
theorem polarBilin_pos_of_mem_lorentzPositiveCone_of_mem_closure {q : _root_.QuadraticForm ℝ H}
    (hq : q.Nondegenerate) (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀) {x y : H}
    (hx : x ∈ lorentzPositiveCone q h₀) (hy : y ∈ closure (lorentzPositiveCone q h₀) \ {0}) :
    0 < q.polarBilin x y := by
  rcases hy with ⟨hy_cl, hy_ne⟩
  rw [mem_singleton_iff] at hy_ne; rw [mem_closure_lorentzPositiveCone_iff hh₀] at hy_cl
  obtain ⟨A, B, a, b, hA_nn, hB_nn, ha_nn, _, _, hB_pos, hqx, hqy, hlow⟩ :=
    ortho_cone_decomp hsig hh₀ hx.2.le hy_cl.2
  have hpy_pos : 0 < q.polarBilin h₀ y := lt_of_le_of_ne hy_cl.2 fun hp0 ↦
    (apply_lt_zero_of_ne_zero_of_polarBilin_eq_zero hq hsig hh₀ hy_ne hp0.symm).not_ge hy_cl.1
  have ha_lt : a < A := by
    by_contra hge; linarith [hx.1, hqx, pow_le_pow_left₀ hA_nn (not_lt.mp hge) 2]
  have hb_le : b ≤ B := le_of_sq_le_sq (by linarith : b ^ 2 ≤ B ^ 2) hB_nn
  linarith [lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb_le ha_nn)
    (mul_lt_mul_of_pos_right ha_lt (hB_pos hpy_pos))]

/-- The Lorentzian positive cone `lorentzPositiveCone q h₀` is convex. -/
theorem convex_lorentzPositiveCone {q : _root_.QuadraticForm ℝ H} (hsig : sigPos q = 1)
    {h₀ : H} (hh₀ : 0 < q h₀) : Convex ℝ (lorentzPositiveCone q h₀) := by
  intro x hx y hy a b ha hb hab
  have hxy : 0 < q.polarBilin x y := polarBilin_pos_of_mem_lorentzPositiveCone hsig hh₀ hx hy
  refine ⟨?_, ?_⟩
  · rw [QuadraticMap.map_add q, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left,
      polar_smul_right, ← q.polarBilin_apply_apply]; simp only [smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; linarith [hy.1]
    · linarith [mul_pos (mul_pos ha_pos ha_pos) hx.1, mul_nonneg (mul_self_nonneg b) hy.1.le,
        mul_nonneg ha (mul_nonneg hb hxy.le)]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; linarith [hy.2]
    · linarith [mul_pos ha_pos hx.2, mul_nonneg hb hy.2.le]

/-- The Lorentzian positive cone `lorentzPositiveCone q h₀` is connected. -/
theorem isConnected_lorentzPositiveCone {q : _root_.QuadraticForm ℝ H} (hsig : sigPos q = 1)
    {h₀ : H} (hh₀ : 0 < q h₀) : IsConnected (lorentzPositiveCone q h₀) :=
  (convex_lorentzPositiveCone hsig hh₀).isConnected ⟨h₀, mem_lorentzPositiveCone_self hh₀⟩

/-- **Basepoint invariance:** any `h₁ ∈ lorentzPositiveCone q h₀` defines the same cone. -/
theorem lorentzPositiveCone_eq_of_mem {q : _root_.QuadraticForm ℝ H} (hsig : sigPos q = 1)
    {h₀ h₁ : H} (hh₀ : 0 < q h₀) (hh₁ : h₁ ∈ lorentzPositiveCone q h₀) :
    lorentzPositiveCone q h₁ = lorentzPositiveCone q h₀ := by
  have hh₀_in_h₁ : h₀ ∈ lorentzPositiveCone q h₁ := ⟨hh₀, by
    rw [q.polarBilin_apply_apply, polar_comm, ← q.polarBilin_apply_apply]; exact hh₁.2⟩
  ext x
  exact ⟨fun hx ↦ ⟨hx.1, polarBilin_pos_of_mem_lorentzPositiveCone hsig hh₁.1 hh₀_in_h₁ hx⟩,
    fun hx ↦ ⟨hx.1, polarBilin_pos_of_mem_lorentzPositiveCone hsig hh₀ hh₁ hx⟩⟩

end ConeTopology

/-! ### 3. Local finiteness of bounded-below orthogonal hyperplanes and segment avoidance -/

section LocalFiniteness

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Every sublevel set `{x : H | P x ≤ R}` of a positive-definite real quadratic form is compact. -/
theorem _root_.QuadraticMap.PosDef.isCompact_sublevel {P : _root_.QuadraticForm ℝ H}
    (hP : P.PosDef) (R : ℝ) : IsCompact {x : H | P x ≤ R} := by
  by_cases hsub : Subsingleton H
  · have := hsub; exact (Set.toFinite _).isCompact
  · have _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    obtain ⟨u₁, hu₁, hmin⟩ := (isCompact_sphere (0 : H) 1).exists_isMinOn
      ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
      P.continuous.continuousOn
    have hm_pos : 0 < P u₁ := hP u₁ fun h0 ↦ by simp [h0] at hu₁
    refine (isCompact_closedBall (0 : H) (Real.sqrt (max R 0 / P u₁))).of_isClosed_subset
      (isClosed_le P.continuous continuous_const) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · simp only [hx0, norm_zero]; positivity
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1 : P u₁ ≤ P (‖x‖⁻¹ • x) := hmin (by simp [norm_smul, inv_mul_cancel₀ hnx.ne'])
      have h2 : P x = ‖x‖ ^ 2 * P (‖x‖⁻¹ • x) := by
        conv_lhs => rw [show x = ‖x‖ • (‖x‖⁻¹ • x) by simp [smul_smul, mul_inv_cancel₀ hnx.ne']]
        rw [QuadraticMap.map_smul, smul_eq_mul, _root_.sq]
      exact le_of_sq_le_sq
        (by rw [Real.sq_sqrt (div_nonneg (le_max_right R 0) hm_pos.le), le_div_iff₀ hm_pos]
            exact (by nlinarith : ‖x‖ ^ 2 * P u₁ ≤ P x).trans (hx.trans (le_max_left R 0)))
        (Real.sqrt_nonneg _)

/-- **Local finiteness at positive-norm vectors.** -/
theorem exists_open_nhds_finite_orthogonal_of_pos {q : _root_.QuadraticForm ℝ H}
    (hq : q.Nondegenerate) (hsig : sigPos q = 1) {A : Set H} (hA_cl : IsClosed A)
    (hA_disc : DiscreteTopology A) {c : ℝ} (hA_bdd : ∀ a ∈ A, -c ≤ q a) {x : H} (hx : 0 < q x) :
    ∃ U : Set H, IsOpen U ∧ x ∈ U ∧
      {a ∈ A | (U ∩ {y : H | q.polarBilin a y = 0}).Nonempty}.Finite := by
  let r : ℝ := Real.sqrt (q x); let h : H := r⁻¹ • x
  have hh : q h = 1 := QuadraticMap.map_inv_sqrt_smul_eq_one hx
  have hh_pos : 0 < q h := by simp [hh]
  have hsub0 : ∀ z : H, q.polarBilin h (z - (q.polarBilin h z / 2) • h) = 0 := fun z ↦ by
    have h0 := polarBilin_sub_proj_eq_zero hh_pos.ne' z; rwa [hh, mul_one] at h0
  have hq_decomp : ∀ z : H, q z = (q.polarBilin h z / 2) ^ 2 +
      q (z - (q.polarBilin h z / 2) • h) := fun z ↦ by
    set s := q.polarBilin h z / 2
    conv_lhs => rw [show z = s • h + (z - s • h) by abel]
    have h1 := apply_add_ortho (hsub0 z) s; rwa [hh, mul_one] at h1
  let P : _root_.QuadraticForm ℝ H := (2 : ℝ)⁻¹ • (QuadraticMap.sq.comp (q.polarBilin h)) - q
  have hP_eq : ∀ z : H, P z = (q.polarBilin h z / 2) ^ 2 - q (z - (q.polarBilin h z / 2) • h) :=
    fun z ↦ by
      simp only [P, sub_apply, smul_apply, comp_apply, sq_apply, smul_eq_mul, hq_decomp z]
      change 2⁻¹ * (q.polarBilin h z * q.polarBilin h z) - _ = _; ring
  have hP_posDef : P.PosDef := fun z hz ↦ by
    rw [hP_eq z]; set s := q.polarBilin h z / 2
    have hqv_le := apply_nonpos_of_polarBilin_eq_zero hsig hh_pos (hsub0 z)
    by_cases hs0 : s = 0
    · have hv_ne : z - s • h ≠ 0 := by simpa [hs0] using hz
      linarith [apply_lt_zero_of_ne_zero_of_polarBilin_eq_zero hq hsig hh_pos hv_ne (hsub0 z),
        show s ^ 2 = 0 by simp [hs0]]
    · linarith [sq_pos_of_ne_zero hs0]
  let f₁ : H → ℝ := fun y ↦ q.polarBilin h y / 2; let f₂ : H → ℝ := fun y ↦ -(q (y - f₁ y • h))
  have hf₁_cont : Continuous f₁ := (continuous_polarBilin_right q h).div_const 2
  have hf₂_cont : Continuous f₂ :=
    (q.continuous.comp (continuous_id.sub (hf₁_cont.smul continuous_const))).neg
  let U₀ : Set H := {y : H | (1 / 2 : ℝ) < f₁ y ∧ f₂ y < 1 / 8}
  have hU₀_open : IsOpen U₀ :=
    (isOpen_lt continuous_const hf₁_cont).inter (isOpen_lt hf₂_cont continuous_const)
  have hh_mem : h ∈ U₀ := by
    have hph : f₁ h = 1 := by
      dsimp [f₁]; rw [q.polarBilin_apply_apply, polar_self, two_nsmul, hh]; norm_num
    change (1 / 2 : ℝ) < f₁ h ∧ f₂ h < 1 / 8; simp [f₂, hph]; norm_num
  have hAK_fin : (A ∩ {z | P z ≤ 3 * c}).Finite :=
    ((hP_posDef.isCompact_sublevel (3 * c)).inter_left hA_cl).finite
      ((isDiscrete_iff_discreteTopology.mpr hA_disc).mono inter_subset_left)
  refine ⟨(fun z : H ↦ r⁻¹ • z) ⁻¹' U₀, hU₀_open.preimage (continuous_const_smul r⁻¹), hh_mem,
    hAK_fin.subset ?_⟩
  rintro a ⟨haA, z, hzU, hza⟩; refine ⟨haA, ?_⟩; change P a ≤ 3 * c
  let y : H := r⁻¹ • z
  have hay : q.polarBilin a y = 0 := by
    dsimp [y]; rw [map_smul, smul_eq_mul, show q.polarBilin a z = 0 from hza, mul_zero]
  set s := q.polarBilin h a / 2; set v := a - s • h; set t := f₁ y; set w := y - t • h
  have hpol : 2 * s * t + q.polarBilin v w = 0 := by
    have h1 := polarBilin_add_ortho (hsub0 a) (hsub0 y) s t
    rw [show s • h + v = a by simp [v], show t • h + w = y by simp [w], hay, hh, mul_one] at h1
    exact h1.symm
  have hcs := abs_polarBilin_le_of_ortho hsig hh_pos (hsub0 a) (hsub0 y)
  have hqv_nn : 0 ≤ -q v :=
    neg_nonneg.mpr (apply_nonpos_of_polarBilin_eq_zero hsig hh_pos (hsub0 a))
  have hqw_nn : 0 ≤ -q w :=
    neg_nonneg.mpr (apply_nonpos_of_polarBilin_eq_zero hsig hh_pos (hsub0 y))
  have hsq_bound : 4 * s ^ 2 * t ^ 2 ≤ 4 * (-q v) * (-q w) := by
    have habs : |2 * s * t| ≤ 2 * Real.sqrt (-q v) * Real.sqrt (-q w) := by
      rwa [show 2 * s * t = -q.polarBilin v w by linarith, abs_neg]
    have hpow := sq_abs (2 * s * t) ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hrhs : (2 * Real.sqrt (-q v) * Real.sqrt (-q w)) ^ 2 = 4 * (-q v) * (-q w) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hqv_nn, Real.sq_sqrt hqw_nn]; ring
    nlinarith
  have ht2 : (1 / 4 : ℝ) < t ^ 2 := by nlinarith [show (1 / 2 : ℝ) < t from hzU.1]
  have hs2_le : s ^ 2 ≤ (-q v) / 2 := by nlinarith [sq_nonneg s, (hzU.2 : -q w < 1 / 8)]
  have hqa_ge : -c ≤ s ^ 2 + q v := (hq_decomp a) ▸ hA_bdd a haA
  rw [hP_eq a]; change s ^ 2 - q v ≤ 3 * c; linarith

/-- **Local finiteness on `lorentzPositiveCone q h₀`.** -/
theorem exists_open_subset_lorentzPositiveCone_finite_orthogonal {q : _root_.QuadraticForm ℝ H}
    (hq : q.Nondegenerate) (hsig : sigPos q = 1) {h₀ : H} {A : Set H} (hA_cl : IsClosed A)
    (hA_disc : DiscreteTopology A) {c : ℝ} (hA_bdd : ∀ a ∈ A, -c ≤ q a) {x : H}
    (hx : x ∈ lorentzPositiveCone q h₀) :
    ∃ U : Set H, IsOpen U ∧ x ∈ U ∧ U ⊆ lorentzPositiveCone q h₀ ∧
      {a ∈ A | (U ∩ {y : H | q.polarBilin a y = 0}).Nonempty}.Finite := by
  obtain ⟨U₀, hU₀_open, hxU₀, hfin⟩ :=
    exists_open_nhds_finite_orthogonal_of_pos hq hsig hA_cl hA_disc hA_bdd hx.1
  exact ⟨U₀ ∩ lorentzPositiveCone q h₀, hU₀_open.inter (isOpen_lorentzPositiveCone q h₀),
    ⟨hxU₀, hx⟩, inter_subset_right, hfin.subset fun a ⟨ha, y, ⟨hyU₀, _⟩, hya⟩ ↦ ⟨ha, y, hyU₀, hya⟩⟩

/-- **Compact finiteness on `lorentzPositiveCone q h₀`.** -/
theorem finite_orthogonal_inter_of_isCompact {q : _root_.QuadraticForm ℝ H} (hq : q.Nondegenerate)
    (hsig : sigPos q = 1) {h₀ : H} {A : Set H} (hA_cl : IsClosed A) (hA_disc : DiscreteTopology A)
    {c : ℝ} (hA_bdd : ∀ a ∈ A, -c ≤ q a) {K : Set H} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ lorentzPositiveCone q h₀) :
    {a ∈ A | (K ∩ {y : H | q.polarBilin a y = 0}).Nonempty}.Finite := by
  have hloc : ∀ x : K, ∃ U : Set H, IsOpen U ∧ (x : H) ∈ U ∧
      {a ∈ A | (U ∩ {y : H | q.polarBilin a y = 0}).Nonempty}.Finite := fun x ↦ by
    obtain ⟨U, hUo, hxU, _, hf⟩ := exists_open_subset_lorentzPositiveCone_finite_orthogonal hq hsig
      hA_cl hA_disc hA_bdd (hK_sub x.2)
    exact ⟨U, hUo, hxU, hf⟩
  choose U hU_open hxU hU_fin using hloc
  obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover U hU_open fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩
  refine (F.finite_toSet.biUnion fun i _ ↦ hU_fin i).subset fun a ⟨ha, y, hyK, hya⟩ ↦ ?_
  obtain ⟨i, hiF, hyU⟩ := mem_iUnion₂.mp (hF hyK)
  exact mem_biUnion hiF ⟨ha, y, hyU, hya⟩

/-- **Local finiteness at non-subspace isotropic boundary points.** -/
theorem exists_open_nhds_finite_orthogonal_of_mem_compl_submodule {q : _root_.QuadraticForm ℝ H}
    (hq : q.Nondegenerate) (hsig : sigPos q = 1) {A : Set H} (hA_cl : IsClosed A)
    (hA_disc : DiscreteTopology A) {c : ℝ} (hA_bdd : ∀ a ∈ A, -c ≤ q a) (H₀ : Submodule ℝ H)
    (hAH₀ : A ⊆ H₀) {u : H} (huH₀ : u ∉ H₀) (hqu : q u = 0) :
    ∃ U : Set H, IsOpen U ∧ u ∈ U ∧
      {a ∈ A | (U ∩ {y : H | q.polarBilin a y = 0}).Nonempty}.Finite := by
  have hortho := LinearMap.BilinForm.orthogonal_orthogonal (polarBilin_nondegenerate hq)
    q.isSymm_polarBilin.isRefl H₀
  have hu_not : u ∉ LinearMap.BilinForm.orthogonal q.polarBilin
      (LinearMap.BilinForm.orthogonal q.polarBilin H₀) := hortho.symm ▸ huH₀
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hu_not; push Not at hu_not
  obtain ⟨z, hz_mem, hzu⟩ := hu_not
  let α : ℝ := q.polarBilin u z; let M : ℝ := |q z| + 1; let t : ℝ := α / (2 * M)
  have huz : α ≠ 0 := by
    dsimp [α]; rwa [q.polarBilin_apply_apply, polar_comm, ← q.polarBilin_apply_apply]
  have hM : 0 < M := by positivity
  have hqh_pos : 0 < q (u + t • z) := by
    rw [QuadraticMap.map_add q, QuadraticMap.map_smul, polar_smul_right,
      ← q.polarBilin_apply_apply, hqu]; simp only [smul_eq_mul]
    change 0 < 0 + t * t * q z + t * α
    have h1 : t * α = 2 * (α ^ 2 / (4 * M)) := by dsimp [t]; field_simp [hM.ne']; ring
    have h2 : -(t * t * q z) ≤ α ^ 2 / (4 * M) := (neg_le_abs _).trans <| by
      rw [abs_mul, abs_of_nonneg (mul_self_nonneg t)]
      calc (t * t) * |q z| ≤ (t * t) * M :=
            mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (mul_self_nonneg t)
        _ = α ^ 2 / (4 * M) := by dsimp [t]; field_simp [hM.ne']; ring
    linarith [div_pos (sq_pos_of_ne_zero huz) (show (0 : ℝ) < 4 * M by positivity)]
  obtain ⟨U', hU'_open, hhU', hfin⟩ :=
    exists_open_nhds_finite_orthogonal_of_pos hq hsig hA_cl hA_disc hA_bdd hqh_pos
  refine ⟨(fun y : H ↦ y + t • z) ⁻¹' U',
    hU'_open.preimage (continuous_id.add continuous_const), hhU', hfin.subset ?_⟩
  rintro a ⟨haA, y, hyU, hya⟩; refine ⟨haA, y + t • z, hyU, ?_⟩
  have haz : q.polarBilin a z = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hz_mem a (hAH₀ haA)
  change q.polarBilin a (y + t • z) = 0
  rw [map_add, map_smul, smul_eq_mul, show q.polarBilin a y = 0 from hya, haz, mul_zero, add_zero]

/-- Interior points (`0 ≤ t < 1`) of a segment from `x ∈ lorentzPositiveCone q h₀` to
`u ∈ frontier (lorentzPositiveCone q h₀) \ {0}` lie in `lorentzPositiveCone q h₀`. -/
theorem segment_open_mem_lorentzPositiveCone {q : _root_.QuadraticForm ℝ H} (hq : q.Nondegenerate)
    (hsig : sigPos q = 1) {h₀ x u : H} (hh₀ : 0 < q h₀) (hx : x ∈ lorentzPositiveCone q h₀)
    (hu : u ∈ frontier (lorentzPositiveCone q h₀) \ {0}) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • x + t • u ∈ lorentzPositiveCone q h₀ := by
  have hu_iff := (mem_frontier_lorentzPositiveCone_diff_zero_iff hq hsig hh₀).mp hu
  have hxu := polarBilin_pos_of_mem_lorentzPositiveCone_of_mem_closure hq hsig hh₀ hx ⟨hu.1.1, hu.2⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  refine ⟨?_, ?_⟩
  · rw [QuadraticMap.map_add q, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left,
      polar_smul_right, ← q.polarBilin_apply_apply, hu_iff.1]; simp only [smul_eq_mul]
    linarith [mul_pos (mul_pos h1t h1t) hx.1, mul_nonneg h1t.le (mul_nonneg ht0 hxu.le)]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_pos h1t hx.2, mul_nonneg ht0 hu_iff.2.le]

/-- **Segment finiteness at non-subspace boundary points.** -/
theorem finite_orthogonal_inter_segment {q : _root_.QuadraticForm ℝ H} (hq : q.Nondegenerate)
    (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀) {A : Set H} (hA_cl : IsClosed A)
    (hA_disc : DiscreteTopology A) {c : ℝ} (hA_bdd : ∀ a ∈ A, -c ≤ q a) (H₀ : Submodule ℝ H)
    (hAH₀ : A ⊆ H₀) {x u : H} (hx : x ∈ lorentzPositiveCone q h₀)
    (hu : u ∈ frontier (lorentzPositiveCone q h₀) \ {0}) (huH₀ : u ∉ H₀) :
    {a ∈ A | (segment ℝ x u ∩ {y : H | q.polarBilin a y = 0}).Nonempty}.Finite := by
  obtain ⟨U, hU_open, huU, hU_fin⟩ := exists_open_nhds_finite_orthogonal_of_mem_compl_submodule
    hq hsig hA_cl hA_disc hA_bdd H₀ hAH₀ huH₀
    ((mem_frontier_lorentzPositiveCone_diff_zero_iff hq hsig hh₀).mp hu).1
  let γ : ℝ → H := fun t ↦ (1 - t) • x + t • u; have hγ_cont : Continuous γ := by fun_prop
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp (hU_open.preimage hγ_cont) 1
    (by simpa [γ] using huU)
  let t₁ : ℝ := max (1 / 2) (1 - δ / 2); have ht₁_lt : t₁ < 1 := max_lt (by norm_num) (by linarith)
  have hK_sub : γ '' Icc (0 : ℝ) t₁ ⊆ lorentzPositiveCone q h₀ := by
    rintro _ ⟨t, ⟨ht0, htt₁⟩, rfl⟩
    exact segment_open_mem_lorentzPositiveCone hq hsig hh₀ hx hu ht0 (lt_of_le_of_lt htt₁ ht₁_lt)
  refine ((finite_orthogonal_inter_of_isCompact hq hsig hA_cl hA_disc hA_bdd
    (isCompact_Icc.image hγ_cont) hK_sub).union hU_fin).subset ?_
  rintro a ⟨ha, y, ⟨hy_seg, hya⟩⟩
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := segment_eq_image ℝ x u ▸ hy_seg
  by_cases htt₁ : t ≤ t₁
  · exact Or.inl ⟨ha, γ t, ⟨⟨t, ⟨ht0, htt₁⟩, rfl⟩, hya⟩⟩
  · refine Or.inr ⟨ha, γ t, ⟨hδ_ball ?_, hya⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : 1 - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) (not_le.mp htt₁)
    constructor <;> linarith

end LocalFiniteness

/-! ### 4. Hyperplane complement chambers and unique boundary chamber closure -/

section HyperplaneChambers

section Defs

variable {R H : Type*} [CommRing R] [LinearOrder R] [AddCommGroup H] [Module R H]

/-- The **hyperplane complement** `lorentzPositiveCone q h₀ \ ⋃ a ∈ A, {y | q.polarBilin a y = 0}`
inside the Lorentzian positive cone. -/
def hyperplaneComplement (q : _root_.QuadraticForm R H) (h₀ : H) (A : Set H) : Set H :=
  lorentzPositiveCone q h₀ \ ⋃ a ∈ A, {y : H | q.polarBilin a y = 0}

/-- Unfolding lemma for `hyperplaneComplement`. -/
theorem hyperplaneComplement_def (q : _root_.QuadraticForm R H) (h₀ : H) (A : Set H) :
    hyperplaneComplement q h₀ A =
      lorentzPositiveCone q h₀ \ ⋃ a ∈ A, {y : H | q.polarBilin a y = 0} := rfl

/-- Membership characterization for `hyperplaneComplement`. -/
@[simp, grind =]
theorem mem_hyperplaneComplement_iff {q : _root_.QuadraticForm R H} {h₀ : H} {A : Set H} {x : H} :
    x ∈ hyperplaneComplement q h₀ A ↔
      x ∈ lorentzPositiveCone q h₀ ∧ ∀ a ∈ A, q.polarBilin a x ≠ 0 := by simp [hyperplaneComplement]

end Defs

section ChamberBasic

variable {H : Type*} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]

/-- A **chamber** of `hyperplaneComplement q h₀ A` is a connected component of some member point. -/
def IsChamber (q : _root_.QuadraticForm ℝ H) (h₀ : H) (A : Set H) (K : Set H) : Prop :=
  ∃ x ∈ hyperplaneComplement q h₀ A, K = connectedComponentIn (hyperplaneComplement q h₀ A) x

/-- Unfolding lemma for `IsChamber`. -/
theorem isChamber_def (q : _root_.QuadraticForm ℝ H) (h₀ : H) (A : Set H) (K : Set H) :
    q.IsChamber h₀ A K ↔ ∃ x ∈ hyperplaneComplement q h₀ A,
      K = connectedComponentIn (hyperplaneComplement q h₀ A) x := Iff.rfl

/-- Characterization of `IsChamber`. -/
theorem isChamber_iff {q : _root_.QuadraticForm ℝ H} {h₀ : H} {A K : Set H} :
    q.IsChamber h₀ A K ↔ ∃ x ∈ hyperplaneComplement q h₀ A,
      K = connectedComponentIn (hyperplaneComplement q h₀ A) x := Iff.rfl

/-- Every chamber is nonempty. -/
theorem IsChamber.nonempty {q : _root_.QuadraticForm ℝ H} {h₀ : H} {A K : Set H}
    (hK : q.IsChamber h₀ A K) : K.Nonempty := by
  rcases hK with ⟨x, hx, rfl⟩; exact ⟨x, mem_connectedComponentIn hx⟩

/-- Every chamber is contained in `hyperplaneComplement q h₀ A`. -/
theorem IsChamber.subset_hyperplaneComplement {q : _root_.QuadraticForm ℝ H} {h₀ : H} {A K : Set H}
    (hK : q.IsChamber h₀ A K) : K ⊆ hyperplaneComplement q h₀ A := by
  rcases hK with ⟨x, _, rfl⟩; exact connectedComponentIn_subset _ x

/-- Two chambers sharing a point are equal. -/
theorem IsChamber.eq_of_mem {q : _root_.QuadraticForm ℝ H} {h₀ : H} {A K₁ K₂ : Set H}
    (hK₁ : q.IsChamber h₀ A K₁) (hK₂ : q.IsChamber h₀ A K₂) {y : H} (hy₁ : y ∈ K₁)
    (hy₂ : y ∈ K₂) : K₁ = K₂ := by
  rcases hK₁ with ⟨x₁, _, rfl⟩; rcases hK₂ with ⟨x₂, _, rfl⟩
  exact (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm

end ChamberBasic

section ChamberTopology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

private theorem convex_strictSignCone {q : _root_.QuadraticForm ℝ H} (hsig : sigPos q = 1)
    {h₀ : H} (hh₀ : 0 < q h₀) (A : Set H) (x : H) :
    Convex ℝ {y ∈ lorentzPositiveCone q h₀ | ∀ a ∈ A, 0 < q.polarBilin a x * q.polarBilin a y} := by
  change Convex ℝ (lorentzPositiveCone q h₀ ∩
    {y : H | ∀ a ∈ A, 0 < q.polarBilin a x * q.polarBilin a y})
  refine (convex_lorentzPositiveCone hsig hh₀).inter fun y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc₁₂ a ha ↦ ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add]
  rcases hc₁.eq_or_lt with rfl | hc₁_pos
  · simp only [zero_add] at hc₁₂; subst hc₁₂; linarith [hy₂ a ha]
  · linarith [mul_pos hc₁_pos (hy₁ a ha), mul_nonneg hc₂ (hy₂ a ha).le]

/-- **Half-space characterization of chambers.** -/
theorem connectedComponentIn_hyperplaneComplement_eq {q : _root_.QuadraticForm ℝ H}
    (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀) {A : Set H} {x : H}
    (hx : x ∈ hyperplaneComplement q h₀ A) :
    connectedComponentIn (hyperplaneComplement q h₀ A) x =
      {y ∈ lorentzPositiveCone q h₀ | ∀ a ∈ A, 0 < q.polarBilin a x * q.polarBilin a y} := by
  have hx' := mem_hyperplaneComplement_iff.mp hx
  let S := {y ∈ lorentzPositiveCone q h₀ | ∀ a ∈ A, 0 < q.polarBilin a x * q.polarBilin a y}
  have hxS : x ∈ S := ⟨hx'.1, fun a ha ↦ mul_self_pos.mpr (hx'.2 a ha)⟩
  have hS_sub : S ⊆ hyperplaneComplement q h₀ A := fun y ⟨hyC, hyA⟩ ↦
    mem_hyperplaneComplement_iff.mpr ⟨hyC, fun a ha hy0 ↦ (hyA a ha).ne' (by simp [hy0])⟩
  refine Subset.antisymm (fun y hyK ↦ ?_)
    ((convex_strictSignCone hsig hh₀ A x).isPreconnected.subset_connectedComponentIn hxS hS_sub)
  have hyF := mem_hyperplaneComplement_iff.mp (connectedComponentIn_subset _ x hyK)
  refine ⟨hyF.1, fun a ha ↦ ?_⟩
  by_contra hnot
  have hle : q.polarBilin a x * q.polarBilin a y ≤ 0 := not_lt.mp hnot
  let img := (fun z : H ↦ q.polarBilin a z) '' connectedComponentIn (hyperplaneComplement q h₀ A) x
  have himg : IsPreconnected img :=
    isPreconnected_connectedComponentIn.image _ (continuous_polarBilin_right q a).continuousOn
  have hcov : img ⊆ Iio (0 : ℝ) ∪ Ioi (0 : ℝ) := by
    rintro _ ⟨z, hzK, rfl⟩
    exact (mem_hyperplaneComplement_iff.mp (connectedComponentIn_subset _ x hzK)).2 a ha |>.lt_or_gt
  have h_neg : (img ∩ Iio 0).Nonempty := (hx'.2 a ha).lt_or_gt.elim
    (fun h ↦ ⟨_, ⟨x, mem_connectedComponentIn hx, rfl⟩, h⟩)
    (fun _ ↦ ⟨_, ⟨y, hyK, rfl⟩, lt_of_le_of_ne (by nlinarith) (hyF.2 a ha)⟩)
  have h_pos : (img ∩ Ioi 0).Nonempty := (hx'.2 a ha).lt_or_gt.elim
    (fun _ ↦ ⟨_, ⟨y, hyK, rfl⟩, lt_of_le_of_ne (by nlinarith) (hyF.2 a ha).symm⟩)
    (fun h ↦ ⟨_, ⟨x, mem_connectedComponentIn hx, rfl⟩, h⟩)
  obtain ⟨r, _, hr_lt, hr_gt⟩ := himg (Iio 0) (Ioi 0) isOpen_Iio isOpen_Ioi hcov h_neg h_pos
  exact lt_asymm hr_lt hr_gt

/-- Every chamber of `hyperplaneComplement q h₀ A` is convex. -/
theorem IsChamber.convex {q : _root_.QuadraticForm ℝ H} (hsig : sigPos q = 1) {h₀ : H}
    (hh₀ : 0 < q h₀) {A K : Set H} (hK : q.IsChamber h₀ A K) : Convex ℝ K := by
  rcases hK with ⟨x, hx, rfl⟩
  exact connectedComponentIn_hyperplaneComplement_eq hsig hh₀ hx ▸
    convex_strictSignCone hsig hh₀ A x

/-- Under local finiteness, `hyperplaneComplement q h₀ A` is open in `H`. -/
theorem isOpen_hyperplaneComplement {q : _root_.QuadraticForm ℝ H} (hq : q.Nondegenerate)
    (hsig : sigPos q = 1) (h₀ : H) {A : Set H} (hA_cl : IsClosed A) (hA_disc : DiscreteTopology A)
    {c : ℝ} (hA_bdd : ∀ a ∈ A, -c ≤ q a) : IsOpen (hyperplaneComplement q h₀ A) := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  have hx' := mem_hyperplaneComplement_iff.mp hx
  obtain ⟨U, hU_open, hxU, hU_sub, hfin⟩ :=
    exists_open_subset_lorentzPositiveCone_finite_orthogonal hq hsig hA_cl hA_disc hA_bdd hx'.1
  let F := hfin.toFinset
  refine ⟨U ∩ ⋂ a ∈ F, {y : H | q.polarBilin a y ≠ 0},
    fun y ⟨hyU, hyF⟩ ↦ mem_hyperplaneComplement_iff.mpr ⟨hU_sub hyU, fun a haA hay ↦
      (mem_iInter₂.mp hyF a (hfin.mem_toFinset.mpr ⟨haA, y, hyU, hay⟩)) hay⟩,
    hU_open.inter (isOpen_biInter_finset fun a _ ↦
      isOpen_ne_fun (continuous_polarBilin_right q a) continuous_const),
    ⟨hxU, mem_iInter₂.mpr fun a haF ↦ hx'.2 a (hfin.mem_toFinset.mp haF).1⟩⟩

/-- Under local finiteness, every chamber of `hyperplaneComplement q h₀ A` is open in `H`. -/
theorem IsChamber.isOpen {q : _root_.QuadraticForm ℝ H} (hq : q.Nondegenerate)
    (hsig : sigPos q = 1) {h₀ : H} {A K : Set H} (hA_cl : IsClosed A)
    (hA_disc : DiscreteTopology A) {c : ℝ} (hA_bdd : ∀ a ∈ A, -c ≤ q a)
    (hK : q.IsChamber h₀ A K) : IsOpen K := by
  rcases hK with ⟨x, _, rfl⟩
  exact (isOpen_hyperplaneComplement hq hsig h₀ hA_cl hA_disc hA_bdd).connectedComponentIn

/-- Under local finiteness and `0 ∉ A`, `hyperplaneComplement q h₀ A` is nonempty. -/
theorem hyperplaneComplement_nonempty {q : _root_.QuadraticForm ℝ H} (hq : q.Nondegenerate)
    (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀) {A : Set H} (hA_cl : IsClosed A)
    (hA_disc : DiscreteTopology A) {c : ℝ} (hA_bdd : ∀ a ∈ A, -c ≤ q a) (h0A : (0 : H) ∉ A) :
    (hyperplaneComplement q h₀ A).Nonempty := by
  obtain ⟨U, hU_open, hh₀U, hU_sub, hfin⟩ :=
    exists_open_subset_lorentzPositiveCone_finite_orthogonal hq hsig hA_cl hA_disc hA_bdd
      (mem_lorentzPositiveCone_self hh₀)
  let F := hfin.toFinset
  have hdense : Dense (⋂ a : F, (LinearMap.ker (q.polarBilin a.1) : Set H)ᶜ) := by
    refine dense_iInter_of_isOpen
      (fun a ↦ (LinearMap.ker (q.polarBilin a.1)).isClosed_of_finiteDimensional.isOpen_compl)
      fun a ↦ interior_eq_empty_iff_dense_compl.mp (not_nonempty_iff_eq_empty.mp fun hint ↦ ?_)
    have htop := (LinearMap.ker (q.polarBilin a.1)).eq_top_of_nonempty_interior' hint
    have ha0 := (polarBilin_nondegenerate hq).1 a.1 fun w ↦
      LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top : w ∈ LinearMap.ker (q.polarBilin a.1))
    exact h0A (ha0 ▸ (hfin.mem_toFinset.mp a.2).1)
  obtain ⟨u, huU, huF⟩ := hdense.inter_open_nonempty U hU_open ⟨h₀, hh₀U⟩
  exact ⟨u, mem_hyperplaneComplement_iff.mpr ⟨hU_sub huU, fun a haA hay ↦
    (mem_iInter.mp huF ⟨a, hfin.mem_toFinset.mpr ⟨haA, u, huU, hay⟩⟩) hay⟩⟩

/-- **Tail segment wall avoidance.** -/
theorem exists_Ioo_segment_mem_hyperplaneComplement {q : _root_.QuadraticForm ℝ H}
    (hq : q.Nondegenerate) (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀) {A : Set H}
    (hA_cl : IsClosed A) (hA_disc : DiscreteTopology A) {c : ℝ} (hA_bdd : ∀ a ∈ A, -c ≤ q a)
    (H₀ : Submodule ℝ H) (hAH₀ : A ⊆ H₀) {x u : H} (hx : x ∈ lorentzPositiveCone q h₀)
    (hu : u ∈ frontier (lorentzPositiveCone q h₀) \ {0}) (huH₀ : u ∉ H₀)
    (huA : ∀ a ∈ A, q.polarBilin a u ≠ 0) :
    ∃ t₀ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ioo t₀ 1,
      (1 - t) • x + t • u ∈ hyperplaneComplement q h₀ A := by
  have hfin := finite_orthogonal_inter_segment hq hsig hh₀ hA_cl hA_disc hA_bdd H₀ hAH₀ hx hu huH₀
  let F := hfin.toFinset; let V : Set H := ⋂ a ∈ F, {y : H | q.polarBilin a y ≠ 0}
  have hV_open : IsOpen V := isOpen_biInter_finset fun a _ ↦
    isOpen_ne_fun (continuous_polarBilin_right q a) continuous_const
  have huV : u ∈ V := mem_iInter₂.mpr fun a haF ↦ huA a (hfin.mem_toFinset.mp haF).1
  let γ : ℝ → H := fun t ↦ (1 - t) • x + t • u; have hγ_cont : Continuous γ := by fun_prop
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp (hV_open.preimage hγ_cont) 1
    (by simpa [γ] using huV)
  refine ⟨max 0 (1 - δ / 2), ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩,
    fun t ⟨htt₀, ht1⟩ ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans htt₀.le
  have hγV : γ t ∈ V := hδ_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : 1 - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) htt₀
    constructor <;> linarith
  refine mem_hyperplaneComplement_iff.mpr
    ⟨segment_open_mem_lorentzPositiveCone hq hsig hh₀ hx hu ht0 ht1, fun a haA hay ↦ ?_⟩
  have hseg : γ t ∈ segment ℝ x u := by rw [segment_eq_image]; exact ⟨t, ⟨ht0, ht1.le⟩, rfl⟩
  exact (mem_iInter₂.mp hγV a (hfin.mem_toFinset.mpr ⟨haA, γ t, hseg, hay⟩)) hay

/-- **Unique chamber closure at non-subspace boundary points.** -/
theorem existsUnique_isChamber_mem_closure {q : _root_.QuadraticForm ℝ H} (hq : q.Nondegenerate)
    (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀) {A : Set H} (hA_cl : IsClosed A)
    (hA_disc : DiscreteTopology A) {c : ℝ} (hA_bdd : ∀ a ∈ A, -c ≤ q a) (H₀ : Submodule ℝ H)
    (hAH₀ : A ⊆ H₀) {u : H} (hu : u ∈ frontier (lorentzPositiveCone q h₀) \ {0}) (huH₀ : u ∉ H₀)
    (huA : ∀ a ∈ A, q.polarBilin a u ≠ 0) :
    ∃! K : Set H, q.IsChamber h₀ A K ∧ u ∈ closure K := by
  obtain ⟨U₀, hU₀_open, huU₀, hfin⟩ := exists_open_nhds_finite_orthogonal_of_mem_compl_submodule
    hq hsig hA_cl hA_disc hA_bdd H₀ hAH₀ huH₀
    ((mem_frontier_lorentzPositiveCone_diff_zero_iff hq hsig hh₀).mp hu).1
  let F := hfin.toFinset; let U₁ : Set H := U₀ ∩ ⋂ a ∈ F, {y : H | q.polarBilin a y ≠ 0}
  have hU₁_open : IsOpen U₁ := hU₀_open.inter (isOpen_biInter_finset fun a _ ↦
    isOpen_ne_fun (continuous_polarBilin_right q a) continuous_const)
  have huU₁ : u ∈ U₁ := ⟨huU₀, mem_iInter₂.mpr fun a haF ↦ huA a (hfin.mem_toFinset.mp haF).1⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU₁_open u huU₁
  let W : Set H := Metric.ball u r ∩ lorentzPositiveCone q h₀
  have hW_sub : W ⊆ hyperplaneComplement q h₀ A := fun y ⟨hy_ball, hy_cone⟩ ↦
    mem_hyperplaneComplement_iff.mpr ⟨hy_cone, fun a haA hay ↦
      (mem_iInter₂.mp (hr_sub hy_ball).2 a
        (hfin.mem_toFinset.mpr ⟨haA, y, (hr_sub hy_ball).1, hay⟩)) hay⟩
  have hW_conv : Convex ℝ W := (convex_ball u r).inter (convex_lorentzPositiveCone hsig hh₀)
  obtain ⟨w₀, hw₀_cone, hw₀_ball⟩ := Metric.mem_closure_iff.mp hu.1.1 r hr_pos
  have hw₀W : w₀ ∈ W := ⟨by rwa [Metric.mem_ball, dist_comm], hw₀_cone⟩
  let K : Set H := connectedComponentIn (hyperplaneComplement q h₀ A) w₀
  have hK_cham : q.IsChamber h₀ A K := ⟨w₀, hW_sub hw₀W, rfl⟩
  have hWK : W ⊆ K := hW_conv.isPreconnected.subset_connectedComponentIn hw₀W hW_sub
  have hu_clK : u ∈ closure K := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨z, hz_cone, hz_dist⟩ := Metric.mem_closure_iff.mp hu.1.1 (min ε r) (lt_min hε hr_pos)
    exact ⟨z, hWK ⟨by rw [Metric.mem_ball, dist_comm]; exact hz_dist.trans_le (min_le_right _ _),
      hz_cone⟩, hz_dist.trans_le (min_le_left _ _)⟩
  refine ⟨K, ⟨hK_cham, hu_clK⟩, fun K' ⟨hK'_cham, hu_clK'⟩ ↦ ?_⟩
  obtain ⟨z, hzK', hz_dist⟩ := Metric.mem_closure_iff.mp hu_clK' r hr_pos
  exact (hK_cham.eq_of_mem hK'_cham (hWK ⟨by rwa [Metric.mem_ball, dist_comm],
    (hK'_cham.subset_hyperplaneComplement hzK').1⟩) hzK').symm

end ChamberTopology

end HyperplaneChambers

/-! ### 5. Open boundary patches in chamber closures and countable subspace avoidance -/

section OpenBoundaryPatch

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Open boundary patch in a chamber closure.** -/
theorem exists_isOpen_frontier_subset_closure_chamber {q : _root_.QuadraticForm ℝ H}
    (hq : q.Nondegenerate) (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀)
    (hdim : 2 ≤ Module.finrank ℝ H) {H₀ : Submodule ℝ H} (hH₀ : H₀ ≠ ⊤) {A : Set H}
    (hAH₀ : A ⊆ H₀) (hA_cl : IsClosed A) (hA_disc : DiscreteTopology A) {c : ℝ}
    (hA_bdd : ∀ a ∈ A, -c ≤ q a) {K : Set H} (hK : q.IsChamber h₀ A K) :
    ∃ W : Set H, IsOpen W ∧
      (W ∩ (frontier (lorentzPositiveCone q h₀) \ {0})).Nonempty ∧
      W ∩ (frontier (lorentzPositiveCone q h₀) \ {0}) ⊆ closure K := by
  have hK_open : IsOpen K := hK.isOpen hq hsig hA_cl hA_disc hA_bdd
  have h_ortho_pos : 0 < Module.finrank ℝ (LinearMap.BilinForm.orthogonal q.polarBilin H₀) := by
    rw [LinearMap.BilinForm.finrank_orthogonal (polarBilin_nondegenerate hq) H₀]
    have := Submodule.finrank_lt hH₀; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hb ↦ h_ortho_pos.ne' (Submodule.finrank_eq_zero.mpr hb))
  have hspan_ne_top : Submodule.span ℝ {v} ≠ ⊤ := fun htop ↦ by
    have h1 : Module.finrank ℝ (Submodule.span ℝ {v}) ≤ 1 := finrank_span_le_card {v}
    rw [htop, finrank_top] at h1; omega
  have hnot_sub : ¬ (K ⊆ (Submodule.span ℝ {v} : Set H)) := fun hsub ↦
    hspan_ne_top <| (Submodule.span ℝ {v}).eq_top_of_nonempty_interior'
      (hK.nonempty.mono (hK_open.subset_interior_iff.mpr hsub))
  obtain ⟨y₁, hy₁K, hy₁_not⟩ := not_subset.mp hnot_sub
  have hy₁_cone : y₁ ∈ lorentzPositiveCone q h₀ := (hK.subset_hyperplaneComplement hy₁K).1
  have hcone_eq := lorentzPositiveCone_eq_of_mem hsig hh₀ hy₁_cone
  let a₀ : ℝ := q.polarBilin y₁ v / (2 * q y₁); let w : H := v - a₀ • y₁
  have hy₁w : q.polarBilin y₁ w = 0 := polarBilin_sub_proj_eq_zero hy₁_cone.1.ne' v
  have hw_ne : w ≠ 0 := fun hw0 ↦ hy₁_not <| by
    have hv_eq : v = a₀ • y₁ := sub_eq_zero.mp hw0
    have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hv_ne (by simp [hv_eq, h0])
    rw [← (show a₀⁻¹ • v = y₁ by rw [hv_eq, smul_smul, inv_mul_cancel₀ ha₀_ne, one_smul])]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hqw_neg := apply_lt_zero_of_ne_zero_of_polarBilin_eq_zero hq hsig hy₁_cone.1 hw_ne hy₁w
  let μ : ℝ := Real.sqrt (-q w / q y₁)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hqw_neg) hy₁_cone.1)
  let t₀ : ℝ := if a₀ ≤ 0 then (μ - a₀)⁻¹ else -(μ + a₀)⁻¹; let α : ℝ := 1 + t₀ * a₀
  have hα : 0 < α ∧ α ^ 2 = μ ^ 2 * t₀ ^ 2 := by
    dsimp [α, t₀]; split_ifs with ha₀
    · have hmc : 0 < μ - a₀ := by linarith
      rw [show 1 + (μ - a₀)⁻¹ * a₀ = μ * (μ - a₀)⁻¹ by field_simp [hmc.ne']; ring]
      exact ⟨by positivity, by ring⟩
    · have hmc : 0 < μ + a₀ := by linarith
      rw [show 1 + -(μ + a₀)⁻¹ * a₀ = μ * (μ + a₀)⁻¹ by field_simp [hmc.ne']; ring]
      exact ⟨by positivity, by ring⟩
  have hu₁F : y₁ + t₀ • v ∈ frontier (lorentzPositiveCone q h₀) \ {0} := by
    have heq_u : y₁ + t₀ • v = α • y₁ + t₀ • w := by dsimp [α, w]; module
    have hy₁tw : q.polarBilin y₁ (t₀ • w) = 0 := by rw [map_smul, smul_eq_mul, hy₁w, mul_zero]
    rw [← hcone_eq, mem_frontier_lorentzPositiveCone_diff_zero_iff hq hsig hy₁_cone.1, heq_u]
    refine ⟨?_, ?_⟩
    · rw [apply_add_ortho hy₁tw α, QuadraticMap.map_smul, smul_eq_mul, ← _root_.sq, hα.2]
      dsimp [μ]; rw [Real.sq_sqrt (div_nonneg (neg_pos.mpr hqw_neg).le hy₁_cone.1.le)]
      field_simp [hy₁_cone.1.ne']; ring
    · rw [map_add, map_smul, smul_eq_mul, hy₁tw, add_zero, q.polarBilin_apply_apply, polar_self,
        two_nsmul]; linarith [mul_pos hα.1 hy₁_cone.1]
  let W : Set H := (fun z : H ↦ z - t₀ • v) ⁻¹' K
  refine ⟨W, hK_open.preimage (continuous_sub_right _),
    ⟨y₁ + t₀ • v, by simp [W, hy₁K], hu₁F⟩, fun u ⟨huW, huF⟩ ↦ ?_⟩
  let y' : H := u - t₀ • v
  have hy'_comp := mem_hyperplaneComplement_iff.mp (hK.subset_hyperplaneComplement (huW : y' ∈ K))
  let γ : ℝ → H := fun s ↦ (1 - s) • y' + s • u; have hγ_cont : Continuous γ := by fun_prop
  have hγ_eq : ∀ s : ℝ, γ s = y' + (s * t₀) • v := fun s ↦ by
    dsimp [γ]; rw [show u = y' + t₀ • v by simp [y']]; module
  have hγ_sub : γ '' Ico (0 : ℝ) 1 ⊆ K := by
    have h_comp : γ '' Ico (0 : ℝ) 1 ⊆ hyperplaneComplement q h₀ A := by
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine mem_hyperplaneComplement_iff.mpr
        ⟨segment_open_mem_lorentzPositiveCone hq hsig hh₀ hy'_comp.1 huF hs0 hs1, fun a haA ↦ ?_⟩
      have hav := LinearMap.BilinForm.mem_orthogonal_iff.mp hv_mem a (hAH₀ haA)
      rw [hγ_eq s, map_add, map_smul, smul_eq_mul, hav, mul_zero, add_zero]; exact hy'_comp.2 a haA
    rcases hK with ⟨x₀, _, rfl⟩
    rw [connectedComponentIn_eq (huW : y' ∈ _)]
    exact ((convex_Ico (0 : ℝ) 1).isPreconnected.image γ hγ_cont.continuousOn)
      |>.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp [γ]⟩ h_comp
  have hu_img : u ∈ γ '' closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩
  exact closure_mono hγ_sub (image_closure_subset_closure_image hγ_cont hu_img)

/-- **Linear spanning of open light-cone patches (`dim H ≥ 3`).** -/
theorem span_open_inter_frontier_lorentzPositiveCone_eq_top {q : _root_.QuadraticForm ℝ H}
    (hq : q.Nondegenerate) (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀)
    (hdim : 3 ≤ Module.finrank ℝ H) {W : Set H} (hW : IsOpen W)
    (hU : (W ∩ (frontier (lorentzPositiveCone q h₀) \ {0})).Nonempty) :
    Submodule.span ℝ (W ∩ (frontier (lorentzPositiveCone q h₀) \ {0})) = ⊤ := by
  let S : Submodule ℝ H := Submodule.span ℝ (W ∩ (frontier (lorentzPositiveCone q h₀) \ {0}))
  let V₀ : Submodule ℝ H := LinearMap.ker (q.polarBilin h₀)
  have hdim_ker : 2 ≤ Module.finrank ℝ V₀ := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (q.polarBilin h₀)
    have hrle : Module.finrank ℝ (LinearMap.range (q.polarBilin h₀)) ≤ 1 :=
      (Submodule.finrank_le _).trans (by simp)
    dsimp [V₀]; omega
  let Φ : V₀ → H := fun w ↦ Real.sqrt (-q w.1 / q h₀) • h₀ + w.1
  have hΦ_cont : Continuous Φ :=
    ((Real.continuous_sqrt.comp ((q.continuous.comp continuous_subtype_val).neg.div_const _)).smul
      continuous_const).add continuous_subtype_val
  have hΦ_mem : ∀ w : V₀, w ≠ 0 → Φ w ∈ frontier (lorentzPositiveCone q h₀) \ {0} := fun w hw ↦ by
    have hqw_neg := apply_lt_zero_of_ne_zero_of_polarBilin_eq_zero hq hsig hh₀
      (fun h0 ↦ hw (Subtype.ext h0)) w.2
    let r := Real.sqrt (-q w.1 / q h₀)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hqw_neg) hh₀)
    rw [mem_frontier_lorentzPositiveCone_diff_zero_iff hq hsig hh₀]
    refine ⟨?_, ?_⟩
    · dsimp [Φ]; rw [apply_add_ortho w.2 r,
        Real.sq_sqrt (div_nonneg (neg_pos.mpr hqw_neg).le hh₀.le), div_mul_cancel₀ _ hh₀.ne']; ring
    · dsimp [Φ]; rw [map_add, map_smul, smul_eq_mul, w.2, add_zero, q.polarBilin_apply_apply,
        polar_self, two_nsmul]; positivity
  obtain ⟨u₀, hu₀W, hu₀F⟩ := hU
  have hu₀_iff := (mem_frontier_lorentzPositiveCone_diff_zero_iff hq hsig hh₀).mp hu₀F
  let s₀ : ℝ := q.polarBilin h₀ u₀ / (2 * q h₀)
  have hs₀_pos : 0 < s₀ := div_pos hu₀_iff.2 (by positivity)
  let w₀ : V₀ := ⟨u₀ - s₀ • h₀, polarBilin_sub_proj_eq_zero hh₀.ne' u₀⟩
  have hqw₀ : -q w₀.1 = s₀ ^ 2 * q h₀ := by
    have h0 := hu₀_iff.1.symm.trans
      (by conv_lhs => rw [show u₀ = s₀ • h₀ + w₀.1 by simp [w₀]]; exact apply_add_ortho w₀.2 s₀)
    linarith
  have hw₀_ne : w₀ ≠ 0 := fun hw0 ↦ by
    linarith [show -q w₀.1 = 0 by simp [hw0], mul_pos (sq_pos_of_pos hs₀_pos) hh₀]
  have hΦw₀ : Φ w₀ = u₀ := by
    dsimp [Φ]; rw [hqw₀, mul_div_cancel_right₀ _ hh₀.ne', Real.sqrt_sq hs₀_pos.le]; simp [w₀]
  have hO_open : IsOpen (Φ ⁻¹' W ∩ ({0} : Set V₀)ᶜ) :=
    (hW.preimage hΦ_cont).inter isClosed_singleton.isOpen_compl
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.isOpen_iff.mp hO_open w₀ ⟨by simpa [hΦw₀] using hu₀W, hw₀_ne⟩
  have hball_S : ∀ w ∈ Metric.ball w₀ δ, Φ w ∈ S := fun w hw ↦
    Submodule.subset_span ⟨(hδ_ball hw).1, hΦ_mem w (hδ_ball hw).2⟩
  let ℓ : V₀ →ₗ[ℝ] ℝ := (q.polarBilin w₀.1).comp V₀.subtype
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker ℓ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
    have hrle : Module.finrank ℝ (LinearMap.range ℓ) ≤ 1 :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  obtain ⟨z₀, hz₀_ker, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hb ↦ hker_pos.ne' (Submodule.finrank_eq_zero.mpr hb))
  have hqz₀_neg := apply_lt_zero_of_ne_zero_of_polarBilin_eq_zero hq hsig hh₀
    (fun h0 ↦ hz₀_ne (Subtype.ext h0)) z₀.2
  obtain ⟨ε, hε_pos, hp_mem, hm_mem⟩ := exists_pos_smul_mem_ball w₀ z₀ hδ_pos
  have hq_pm : ∀ η : ℝ, q (w₀.1 + η • z₀.1) = q w₀.1 + η ^ 2 * q z₀.1 := fun η ↦ by
    rw [QuadraticMap.map_add q, QuadraticMap.map_smul, polar_smul_right,
      ← q.polarBilin_apply_apply, show q.polarBilin w₀.1 z₀.1 = 0 from hz₀_ker]
    simp only [smul_eq_mul]; ring
  let α := Real.sqrt (-q w₀.1 / q h₀); let β := Real.sqrt (-(q w₀.1 + ε ^ 2 * q z₀.1) / q h₀)
  have hα_lt_β : α < β := by
    apply Real.sqrt_lt_sqrt (div_nonneg (by linarith [mul_pos (sq_pos_of_pos hs₀_pos) hh₀]) hh₀.le)
    rw [div_lt_div_iff_of_pos_right hh₀]
    linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hε_pos) hqz₀_neg]
  have hcomb_S : Φ (w₀ + ε • z₀) + Φ (w₀ - ε • z₀) - (2 : ℝ) • Φ w₀ ∈ S :=
    S.sub_mem (S.add_mem (hball_S _ hp_mem) (hball_S _ hm_mem))
      (S.smul_mem 2 (hball_S w₀ (Metric.mem_ball_self hδ_pos)))
  have hcomb_eq : Φ (w₀ + ε • z₀) + Φ (w₀ - ε • z₀) - (2 : ℝ) • Φ w₀ = (2 * (β - α)) • h₀ := by
    have hqm : q (w₀.1 - ε • z₀.1) = q w₀.1 + ε ^ 2 * q z₀.1 := by
      simpa [sub_eq_add_neg, neg_smul] using hq_pm (-ε)
    dsimp [Φ]; rw [hq_pm ε, hqm]
    change β • h₀ + (w₀.1 + ε • z₀.1) + (β • h₀ + (w₀.1 - ε • z₀.1)) -
      (2 : ℝ) • (α • h₀ + w₀.1) = (2 * (β - α)) • h₀; module
  rw [hcomb_eq] at hcomb_S
  have hh₀_S : h₀ ∈ S := by
    have hsmul := S.smul_mem (2 * (β - α))⁻¹ hcomb_S
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hα_lt_β.ne')),
      one_smul] at hsmul
  have hball_V₀ : Metric.ball w₀ δ ⊆ (S.comap V₀.subtype : Set V₀) := fun w hw ↦ by
    simpa [Φ, add_sub_cancel_left] using
      S.sub_mem (hball_S w hw) (S.smul_mem (Real.sqrt (-q w.1 / q h₀)) hh₀_S)
  have hV₀_top : S.comap V₀.subtype = ⊤ := (S.comap V₀.subtype).eq_top_of_nonempty_interior'
    ⟨w₀, Metric.isOpen_ball.subset_interior_iff.mpr hball_V₀ (Metric.mem_ball_self hδ_pos)⟩
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  let s : ℝ := q.polarBilin h₀ x / (2 * q h₀)
  have hx_S : x - s • h₀ ∈ S := Submodule.mem_comap.mp
    (hV₀_top.symm ▸ Submodule.mem_top : (⟨x - s • h₀, polarBilin_sub_proj_eq_zero hh₀.ne' x⟩ : V₀)
      ∈ S.comap V₀.subtype)
  simpa using S.add_mem (S.smul_mem s hh₀_S) hx_S

/-- **Countable proper-subspace avoidance (`cor_main` density).** -/
theorem dense_compl_iUnion_submodule_frontier {q : _root_.QuadraticForm ℝ H}
    (hq : q.Nondegenerate) (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀)
    (hdim : 3 ≤ Module.finrank ℝ H) {W U : Set H} (hW : IsOpen W)
    (hU_eq : U = W ∩ (frontier (lorentzPositiveCone q h₀) \ {0})) {ι : Type*} [Countable ι]
    (P : ι → Submodule ℝ H) (hP : ∀ i, P i ≠ ⊤) :
    Dense {u : U | ∀ i, (u : H) ∉ P i} := by
  let _ : LocallyCompactSpace U := (show IsLocallyClosed U by
    rw [hU_eq, sdiff_eq]
    exact hW.isLocallyClosed.inter (isClosed_frontier.isLocallyClosed.inter
      isClosed_singleton.isOpen_compl.isLocallyClosed)).locallyCompactSpace
  rw [show {u : U | ∀ i, (u : H) ∉ P i} = ⋂ i : ι, {u : U | (u : H) ∉ P i} by ext u; simp]
  refine dense_iInter_of_isOpen
    (fun i ↦ (P i).isClosed_of_finiteDimensional.isOpen_compl.preimage continuous_subtype_val)
    fun i ↦ dense_iff_inter_open.mpr fun V hV_open ⟨u₀, hu₀V⟩ ↦ ?_
  obtain ⟨V₁, hV₁_open, rfl⟩ := isOpen_induced_iff.mp hV_open
  have hu₀U : (u₀ : H) ∈ W ∩ (frontier (lorentzPositiveCone q h₀) \ {0}) := hU_eq ▸ u₀.2
  have hspan := span_open_inter_frontier_lorentzPositiveCone_eq_top hq hsig hh₀ hdim
    (hV₁_open.inter hW) ⟨u₀.1, ⟨hu₀V, hu₀U.1⟩, hu₀U.2⟩
  have hnot_sub : ¬ ((V₁ ∩ W) ∩ (frontier (lorentzPositiveCone q h₀) \ {0}) ⊆ (P i : Set H)) :=
    fun hsub ↦ hP i (top_unique (hspan ▸ Submodule.span_le.mpr hsub))
  obtain ⟨x, ⟨⟨hxV₁, hxW⟩, hxF⟩, hxP⟩ := not_subset.mp hnot_sub
  exact ⟨⟨x, hU_eq ▸ ⟨hxW, hxF⟩⟩, hxV₁, hxP⟩

/-- Nonemptiness of `{u ∈ U | ∀ i, u ∉ P i}` for any nonempty open patch `U` (`dim H ≥ 3`). -/
theorem nonempty_compl_iUnion_submodule_frontier {q : _root_.QuadraticForm ℝ H}
    (hq : q.Nondegenerate) (hsig : sigPos q = 1) {h₀ : H} (hh₀ : 0 < q h₀)
    (hdim : 3 ≤ Module.finrank ℝ H) {W U : Set H} (hW : IsOpen W)
    (hU_eq : U = W ∩ (frontier (lorentzPositiveCone q h₀) \ {0})) (hU_ne : U.Nonempty)
    {ι : Type*} [Countable ι] (P : ι → Submodule ℝ H) (hP : ∀ i, P i ≠ ⊤) :
    {u ∈ U | ∀ i, u ∉ P i}.Nonempty := by
  have _ : Nonempty U := hU_ne.to_subtype
  obtain ⟨u, huP⟩ := (dense_compl_iUnion_submodule_frontier hq hsig hh₀ hdim hW hU_eq P hP).nonempty
  exact ⟨u.1, u.2, huP⟩

end OpenBoundaryPatch

/-! ### 6. Signature `(1, 2)` Minkowski witnesses and hypothesis sharpness -/

section MinkowskiWitnesses

/-- The Lorentzian quadratic form `t^2 - y₀^2 - y₁^2` of signature `(1, 2)` on
`ℝ × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def minkowskiForm12 : _root_.QuadraticForm ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  (QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.weightedSumSquares ℝ (1 : Fin 2 → ℝ)).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap)

/-- Unfolding lemma for `minkowskiForm12`. -/
theorem minkowskiForm12_def : minkowskiForm12 = (QuadraticMap.sq (R := ℝ)).prod
    (-(QuadraticMap.weightedSumSquares ℝ (1 : Fin 2 → ℝ)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap) := rfl

/-- Explicit evaluation of `minkowskiForm12`. -/
@[simp]
theorem minkowskiForm12_apply (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    minkowskiForm12 p = p.1 ^ 2 - (p.2 0 ^ 2 + p.2 1 ^ 2) := by
  simp [minkowskiForm12, QuadraticMap.prod_apply, weightedSumSquares_apply, Fin.sum_univ_two,
    _root_.sq]; ring

@[simp]
private theorem polar_minkowskiForm12_apply (p r : ℝ × EuclideanSpace ℝ (Fin 2)) :
    QuadraticMap.polar minkowskiForm12 p r = 2 * (p.1 * r.1 - p.2 0 * r.2 0 - p.2 1 * r.2 1) := by
  rw [QuadraticMap.polar]
  simp only [minkowskiForm12_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring

/-- Explicit evaluation of `minkowskiForm12.polarBilin`. -/
theorem polarBilin_minkowskiForm12_apply (p r : ℝ × EuclideanSpace ℝ (Fin 2)) :
    minkowskiForm12.polarBilin p r = 2 * (p.1 * r.1 - p.2 0 * r.2 0 - p.2 1 * r.2 1) := by simp

/-- Positive signature index of `minkowskiForm12` is `1`. -/
@[simp]
theorem sigPos_minkowskiForm12 : sigPos minkowskiForm12 = 1 := by
  have hsq : sigPos (QuadraticMap.sq (R := ℝ)) = 1 := by
    have hle : sigPos (QuadraticMap.sq (R := ℝ)) ≤ 1 := (sigPos_le_finrank _).trans (by simp)
    have hge : 1 ≤ sigPos (QuadraticMap.sq (R := ℝ)) := by
      simpa using le_sigPos_of_posDef (Q := QuadraticMap.sq (R := ℝ)) (V := ⊤)
        (fun x hx ↦ mul_self_pos.mpr (Submodule.coe_eq_zero.not.mpr hx))
    omega
  rw [minkowskiForm12_def, QuadraticForm.sigPos_prod, hsq]
  refine add_eq_left.mpr ((QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mp fun y ↦ ?_)
  simp [weightedSumSquares_apply, Fin.sum_univ_two]; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

/-- Negative signature index of `minkowskiForm12` is `2`. -/
@[simp]
theorem sigNeg_minkowskiForm12 : sigNeg minkowskiForm12 = 2 := by
  rw [minkowskiForm12_def, QuadraticForm.sigNeg_prod,
    (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mp (fun t : ℝ ↦ mul_self_nonneg t),
    zero_add, ← sigPos_neg, neg_neg]
  have heq : QuadraticMap.Equivalent
      ((QuadraticMap.weightedSumSquares ℝ (1 : Fin 2 → ℝ)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap)
      (QuadraticMap.weightedSumSquares ℝ (1 : Fin 2 → ℝ)) :=
    ⟨{ toLinearEquiv := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ), map_app' := fun _ ↦ rfl }⟩
  rw [heq.sigPos_eq, sigPos_weightedSumSquares,
    show {i : Fin 2 | (0 : ℝ) < (1 : Fin 2 → ℝ) i} = Set.univ by ext i; simp,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `minkowskiForm12` is nondegenerate. -/
theorem nondegenerate_minkowskiForm12 : minkowskiForm12.Nondegenerate := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, ← Submodule.finrank_eq_zero]
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := minkowskiForm12)
  rw [sigPos_minkowskiForm12, sigNeg_minkowskiForm12, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin] at hsum; omega

private theorem isClosed_discrete_injective_of_section
    {φ : ℝ → ℝ} (hφ : Continuous φ) (f : ℕ → ℝ × EuclideanSpace ℝ (Fin 2))
    (hf : ∀ n : ℕ, f n = (φ n, !₂[(n : ℝ) + 2, 0])) :
    IsClosed (range f) ∧ DiscreteTopology (range f) ∧ Function.Injective f := by
  let g : ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun x ↦ (φ x, (x + 2) • !₂[1, 0])
  let ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p.2 0 - 2
  have hg_cont : Continuous g :=
    hφ.prodMk ((continuous_id.add continuous_const).smul continuous_const)
  have hψ_cont : Continuous ψ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd).sub continuous_const
  have hleft : Function.LeftInverse ψ g := fun x ↦ by simp [ψ, g]
  have hf_eq : f = g ∘ ((↑) : ℕ → ℝ) := funext fun n ↦ by
    rw [hf n, Function.comp_apply]; exact Prod.ext rfl (by ext i; fin_cases i <;> simp [g])
  have hemb : Topology.IsClosedEmbedding f := hf_eq ▸
    (hleft.isClosedEmbedding hψ_cont hg_cont).comp Nat.isClosedEmbedding_coe_real
  exact ⟨hemb.isClosed_range, hemb.isEmbedding.toHomeomorph.discreteTopology, hemb.injective⟩

/-- **Active positive witness on `ℝ × EuclideanSpace ℝ (Fin 2)`:** distinct chambers, unique
boundary chamber closure, and nonempty open boundary patch in a chamber closure. -/
theorem exists_chamber_and_open_frontier_minkowskiForm12 :
    let b₀ : ℝ × EuclideanSpace ℝ (Fin 2) := (1, 0)
    let e₁ : ℝ × EuclideanSpace ℝ (Fin 2) := (0, !₂[1, 0])
    let u : ℝ × EuclideanSpace ℝ (Fin 2) := (1, !₂[1, 0])
    let A : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := {e₁}
    (∃ K₁ K₂, minkowskiForm12.IsChamber b₀ A K₁ ∧ minkowskiForm12.IsChamber b₀ A K₂ ∧ K₁ ≠ K₂) ∧
    (∃! K, minkowskiForm12.IsChamber b₀ A K ∧ u ∈ closure K) ∧
    (∃ K, minkowskiForm12.IsChamber b₀ A K ∧ ∃ W, IsOpen W ∧
      (W ∩ (frontier (lorentzPositiveCone minkowskiForm12 b₀) \ {0})).Nonempty ∧
      W ∩ (frontier (lorentzPositiveCone minkowskiForm12 b₀) \ {0}) ⊆ closure K) := by
  intro b₀ e₁ u A
  have hA_bdd : ∀ a ∈ A, (-1 : ℝ) ≤ minkowskiForm12 a := by rintro a rfl; simp [e₁]
  let H₀ : Submodule ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  have hH₀_ne : H₀ ≠ ⊤ := fun htop ↦ by
    have h1 : Module.finrank ℝ H₀ ≤ 1 := finrank_span_le_card {e₁}
    rw [htop, finrank_top, hdim] at h1; omega
  have hAH₀ : A ⊆ H₀ := fun a ha ↦ mem_singleton_iff.mp ha ▸ Submodule.subset_span rfl
  have hh₀ : 0 < minkowskiForm12 b₀ := by simp [b₀]
  let p₁ : ℝ × EuclideanSpace ℝ (Fin 2) := (2, !₂[1, 0])
  let p₂ : ℝ × EuclideanSpace ℝ (Fin 2) := (2, !₂[-1, 0])
  have hp₁ : p₁ ∈ hyperplaneComplement minkowskiForm12 b₀ A := mem_hyperplaneComplement_iff.mpr
    ⟨⟨by simp [p₁], by simp [b₀, p₁]⟩, by rintro a rfl; simp [e₁, p₁]⟩
  have hp₂ : p₂ ∈ hyperplaneComplement minkowskiForm12 b₀ A := mem_hyperplaneComplement_iff.mpr
    ⟨⟨by simp [p₂], by simp [b₀, p₂]⟩, by rintro a rfl; simp [e₁, p₂]⟩
  have hK_ne : connectedComponentIn (hyperplaneComplement minkowskiForm12 b₀ A) p₁ ≠
      connectedComponentIn (hyperplaneComplement minkowskiForm12 b₀ A) p₂ := fun heq ↦ by
    have hp₂_mem := (connectedComponentIn_hyperplaneComplement_eq sigPos_minkowskiForm12 hh₀ hp₁)
      ▸ (heq ▸ mem_connectedComponentIn hp₂)
    have hsign := hp₂_mem.2 e₁ rfl; simp [e₁, p₁, p₂] at hsign; norm_num at hsign
  have huF : u ∈ frontier (lorentzPositiveCone minkowskiForm12 b₀) \ {0} := by
    rw [mem_frontier_lorentzPositiveCone_diff_zero_iff nondegenerate_minkowskiForm12
      sigPos_minkowskiForm12 hh₀]; simp [b₀, u]
  have huH₀ : u ∉ H₀ := fun hmem ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem; simpa [e₁, u] using congrArg Prod.fst hc
  have huA : ∀ a ∈ A, minkowskiForm12.polarBilin a u ≠ 0 := by rintro a rfl; simp [e₁, u]
  exact ⟨⟨_, _, ⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩, hK_ne⟩,
    existsUnique_isChamber_mem_closure nondegenerate_minkowskiForm12 sigPos_minkowskiForm12 hh₀
      isClosed_singleton inferInstance hA_bdd H₀ hAH₀ huF huH₀ huA,
    ⟨_, ⟨p₁, hp₁, rfl⟩, exists_isOpen_frontier_subset_closure_chamber nondegenerate_minkowskiForm12
      sigPos_minkowskiForm12 hh₀ (by omega) hH₀_ne hAH₀ isClosed_singleton inferInstance hA_bdd
      ⟨p₁, hp₁, rfl⟩⟩⟩

/-- **Sharpness of `-c ≤ q a` in `prop_loc_fin` (`q(a_n) → -∞`).** -/
theorem not_locallyFinite_of_unbounded_neg_minkowskiForm12 :
    let seq : ℕ → ℝ × EuclideanSpace ℝ (Fin 2) := fun n ↦ (1, !₂[(n : ℝ) + 2, 0])
    let A := range seq
    IsClosed A ∧ DiscreteTopology A ∧ (∀ a ∈ A, minkowskiForm12 a < 0) ∧
      ∀ U : Set (ℝ × EuclideanSpace ℝ (Fin 2)), IsOpen U → ((1 : ℝ), 0) ∈ U →
        {a ∈ A | (U ∩ {y | minkowskiForm12.polarBilin a y = 0}).Nonempty}.Infinite := by
  intro seq A
  have ⟨hcl, hdisc, hinj⟩ := isClosed_discrete_injective_of_section (φ := fun _ ↦ 1)
    continuous_const seq fun _ ↦ rfl
  refine ⟨hcl, hdisc, ?_, fun U hU_open hbU ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    simp only [seq, minkowskiForm12_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun s ↦ (1, s • !₂[1, 0])
    have hγ_cont : Continuous γ := continuous_const.prodMk (continuous_id.smul continuous_const)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hU_open.preimage hγ_cont) 0
      (by simpa [γ] using hbU)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    refine (infinite_range_of_injective (fun k₁ k₂ h ↦ Nat.add_left_cancel (hinj h) :
      Function.Injective fun k : ℕ ↦ seq (N + k))).mono ?_
    rintro _ ⟨k, rfl⟩
    let m : ℝ := (N + k : ℕ) + 2; have hm_pos : 0 < m := by positivity
    have hpU : γ m⁻¹ ∈ U := hr_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hm_pos)]
      have hgt : 1 / r < m := lt_of_lt_of_le hN <| by
        dsimp [m]; exact_mod_cast (Nat.le_add_right N k).trans (Nat.le_add_right _ 2)
      exact (inv_lt_comm₀ hm_pos hr_pos).mpr (by rwa [one_div] at hgt)
    refine ⟨⟨N + k, rfl⟩, γ m⁻¹, hpU, ?_⟩
    change minkowskiForm12.polarBilin (seq (N + k)) (γ m⁻¹) = 0
    simp only [seq, γ, polarBilin_minkowskiForm12_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
    rw [show ((N + k : ℕ) : ℝ) + 2 = m from rfl, mul_inv_cancel₀ hm_pos.ne']; ring

/-- **Sharpness of `A ⊆ H₀` (`u ∉ H₀`) in `cor_loc_fin`.** -/
theorem infinite_segment_inter_of_spanning_minkowskiForm12 :
    let seq : ℕ → ℝ × EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ (Real.sqrt (((n : ℝ) + 2) ^ 2 - 1), !₂[(n : ℝ) + 2, 0])
    let A := range seq
    let b₀ : ℝ × EuclideanSpace ℝ (Fin 2) := (1, 0)
    let u : ℝ × EuclideanSpace ℝ (Fin 2) := (1, !₂[1, 0])
    IsClosed A ∧ DiscreteTopology A ∧ (∀ a ∈ A, minkowskiForm12 a = -1) ∧
      u ∈ frontier (lorentzPositiveCone minkowskiForm12 b₀) \ {0} ∧
      (∀ a ∈ A, minkowskiForm12.polarBilin a u ≠ 0) ∧
      {a ∈ A | (segment ℝ b₀ u ∩ {y | minkowskiForm12.polarBilin a y = 0}).Nonempty}.Infinite := by
  intro seq A b₀ u
  have ⟨hcl, hdisc, hinj⟩ := isClosed_discrete_injective_of_section
    (φ := fun x ↦ Real.sqrt ((x + 2) ^ 2 - 1)) (by fun_prop) seq fun _ ↦ rfl
  have hh₀ : 0 < minkowskiForm12 b₀ := by simp [b₀]
  have huF : u ∈ frontier (lorentzPositiveCone minkowskiForm12 b₀) \ {0} := by
    rw [mem_frontier_lorentzPositiveCone_diff_zero_iff nondegenerate_minkowskiForm12
      sigPos_minkowskiForm12 hh₀]; simp [b₀, u]
  refine ⟨hcl, hdisc, ?_, huF, ?_, (infinite_range_of_injective hinj).mono ?_⟩
  · rintro _ ⟨n, rfl⟩
    simp only [seq, minkowskiForm12_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sq_sqrt (show 0 ≤ ((n : ℝ) + 2) ^ 2 - 1 by nlinarith [Nat.cast_nonneg (α := ℝ) n])]; ring
  · rintro _ ⟨n, rfl⟩
    simp only [seq, u, polarBilin_minkowskiForm12_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero]
    have hm_pos : 0 < (n : ℝ) + 2 := by positivity
    have hlt : Real.sqrt (((n : ℝ) + 2) ^ 2 - 1) < (n : ℝ) + 2 := by
      conv_rhs => rw [← Real.sqrt_sq hm_pos.le]
      exact Real.sqrt_lt_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    linarith
  · rintro _ ⟨n, rfl⟩
    let m : ℝ := (n : ℝ) + 2; let t : ℝ := Real.sqrt (m ^ 2 - 1) / m
    have hm_pos : 0 < m := by positivity
    have ht1 : t ≤ 1 := by
      rw [div_le_one hm_pos]; conv_rhs => rw [← Real.sqrt_sq hm_pos.le]
      exact Real.sqrt_le_sqrt (by linarith)
    refine ⟨⟨n, rfl⟩, (1 - t) • b₀ + t • u,
      segment_eq_image ℝ b₀ u ▸ ⟨t, ⟨div_nonneg (Real.sqrt_nonneg _) hm_pos.le, ht1⟩, rfl⟩, ?_⟩
    change minkowskiForm12.polarBilin (seq n) ((1 - t) • b₀ + t • u) = 0
    rw [show (1 - t) • b₀ + t • u = (1, !₂[t, 0]) from
      Prod.ext (by simp [b₀, u]) (by ext i; fin_cases i <;> simp [b₀, u])]
    simp only [seq, polarBilin_minkowskiForm12_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (n : ℝ) + 2 = m from rfl]; dsimp [t]; rw [mul_div_cancel₀ _ hm_pos.ne']; ring

end MinkowskiWitnesses

end QuadraticForm
