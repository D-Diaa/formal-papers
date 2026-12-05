module

public import PaperLib.Analysis.VonNeumannAlgebra.FrameFunctionDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Continuity of Nonnegative Real Frame Functions on `S²`

Building on the gnomonic descent and minimum-attainment estimates in
`PaperLib.Analysis.VonNeumannAlgebra.FrameFunctionDescent`, this module proves unconditionally
under standard Lean axioms that every nonnegative real frame function on `S² ⊆ ℝ³` satisfies
the sharp quadratic vanishing bound and is everywhere continuous (Gleason 1957;
Cooke--Keane--Moran 1985).

## Main results

* `PaperLib.VonNeumannAlgebra.IsRealFrameFunction.le_weight_mul_one_sub_inner_sq_of_eq_zero`: if a
  nonnegative real frame function of weight `W` vanishes at `p ∈ S²`, then
  `f u ≤ W * (1 - ⟪u, p⟫_ℝ ^ 2)` for every `u ∈ S²`.
* `PaperLib.VonNeumannAlgebra.IsRealFrameFunction.continuous`: every nonnegative real frame
  function on `S²` is continuous.

## References

* A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. **6**
  (1957), 885–893.
* R. Cooke, M. Keane, and W. Moran, *An elementary proof of Gleason's theorem*, Math. Proc.
  Cambridge Philos. Soc. **98** (1985), 117–128.
-/

public section

noncomputable section

namespace PaperLib.VonNeumannAlgebra

open scoped InnerProductSpace Topology
open Metric Filter

/-! ### Private Euclidean `ℝ³` and `S²` Geometry Helpers -/

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def mkVec (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

private lemma mkVec_zero (x y z : ℝ) : mkVec x y z 0 = x := rfl

private lemma mkVec_one (x y z : ℝ) : mkVec x y z 1 = y := rfl

private lemma mkVec_two (x y z : ℝ) : mkVec x y z 2 = z := rfl

private lemma norm_sq_eq_coords (u : E3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_coords (u v : E3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma mem_sphere_iff_coords (u : E3) :
    u ∈ S2 ↔ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    have h2 : ‖u‖ ^ 2 = 1 := by rw [h]; ring
    linarith [norm_sq_eq_coords u]
  · intro h
    have h2 : ‖u‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq_coords]; linarith
    exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp h2

private lemma coords_sq_sum (u : S2) :
    u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 :=
  (mem_sphere_iff_coords u.1).mp u.2

private lemma inner_sq_le_one (u v : S2) : ⟪u.1, v.1⟫_ℝ ^ 2 ≤ 1 := by
  have hcs : |⟪u.1, v.1⟫_ℝ| ≤ ‖u.1‖ * ‖v.1‖ := abs_real_inner_le_norm u.1 v.1
  rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp v.2, mul_one] at hcs
  have hsq : |⟪u.1, v.1⟫_ℝ| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg ⟪u.1, v.1⟫_ℝ]
  simpa [sq_abs] using hsq

private lemma one_sub_inner_sq_nonneg (u v : S2) : 0 ≤ 1 - ⟪u.1, v.1⟫_ℝ ^ 2 := by
  linarith [inner_sq_le_one u v]

private def mkS2 (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : S2 :=
  ⟨mkVec x y z, (mem_sphere_iff_coords (mkVec x y z)).mpr h⟩

private lemma mkS2_zero (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkS2 x y z h).1 0 = x := rfl

private lemma mkS2_one (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkS2 x y z h).1 1 = y := rfl

private lemma mkS2_two (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkS2 x y z h).1 2 = z := rfl

private lemma S2_ext {u v : S2}
    (h0 : u.1 0 = v.1 0) (h1 : u.1 1 = v.1 1) (h2 : u.1 2 = v.1 2) : u = v := by
  apply Subtype.ext
  ext i
  fin_cases i <;> assumption

private def negS2 (u : S2) : S2 :=
  ⟨-u.1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, mem_sphere_zero_iff_norm.mp u.2])⟩

private lemma negS2_apply (u : S2) (i : Fin 3) : (negS2 u).1 i = -u.1 i := rfl

private def e0 : S2 := mkS2 1 0 0 (by ring)

private def e1 : S2 := mkS2 0 1 0 (by ring)

private def e2 : S2 := mkS2 0 0 1 (by ring)

/-- Quarter-turn rotation around the north pole `e₂ = (0, 0, 1)`. -/
private def rot90 (u : S2) : S2 :=
  mkS2 (-u.1 1) (u.1 0) (u.1 2) (by linarith [coords_sq_sum u])

private lemma rot90_negS2 (u : S2) : rot90 (negS2 u) = negS2 (rot90 u) := by
  apply S2_ext <;> simp [rot90, negS2, mkS2, mkVec]

private lemma rot90_e2 : rot90 e2 = e2 := by
  apply S2_ext <;> simp [rot90, e2, mkS2, mkVec]

private lemma inner_rot90 (u v : S2) : ⟪(rot90 u).1, (rot90 v).1⟫_ℝ = ⟪u.1, v.1⟫_ℝ := by
  rw [inner_eq_coords, inner_eq_coords]
  simp only [rot90, mkS2_zero, mkS2_one, mkS2_two]
  ring

/-- Unit vector orthogonal to `u` in `span {e₂, u}` (with nonnegative third coordinate). -/
private def uStar (u : S2) : S2 :=
  if h : u.1 0 = 0 ∧ u.1 1 = 0 then e0
  else
    let r := Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2)
    mkS2 (-u.1 2 * u.1 0 / r) (-u.1 2 * u.1 1 / r) r (by
      have hpos : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
        rcases not_and_or.mp h with h0 | h1
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.1 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u.1 0)]
      have hr : r ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := Real.sq_sqrt hpos.le
      have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hu := coords_sq_sum u
      field_simp [hr0]
      nlinarith [hr, hu])

/-- Equatorial projection of `u` (defaulting to `e₀` at the poles). -/
private def eHoriz (u : S2) : S2 :=
  if h : u.1 0 = 0 ∧ u.1 1 = 0 then e0
  else
    let r := Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2)
    mkS2 (u.1 0 / r) (u.1 1 / r) 0 (by
      have hpos : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
        rcases not_and_or.mp h with h0 | h1
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.1 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u.1 0)]
      have hr : r ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := Real.sq_sqrt hpos.le
      have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hr0]
      linarith [hr])

private lemma uStar_z_sq (u : S2) : (uStar u).1 2 ^ 2 = 1 - u.1 2 ^ 2 := by
  unfold uStar
  split_ifs with h
  · have hu := coords_sq_sum u
    rw [h.1, h.2] at hu
    simp only [e0, mkS2_two]
    linarith
  · have hpos : 0 ≤ u.1 0 ^ 2 + u.1 1 ^ 2 := by positivity
    simp only [mkS2_two, Real.sq_sqrt hpos]
    linarith [coords_sq_sum u]

private lemma eHoriz_z (u : S2) : (eHoriz u).1 2 = 0 := by
  unfold eHoriz
  split_ifs <;> rfl

private lemma inner_u_uStar (u : S2) : ⟪u.1, (uStar u).1⟫_ℝ = 0 := by
  unfold uStar
  split_ifs with h
  · rw [inner_eq_coords, h.1, h.2]
    simp only [e0, mkS2_zero, mkS2_one, mkS2_two]
    ring
  · have hpos : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
      rcases not_and_or.mp h with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.1 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u.1 0)]
    have hr : Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2) ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 :=
      Real.sq_sqrt hpos.le
    have hr0 : Real.sqrt (u.1 0 ^ 2 + u.1 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [inner_eq_coords]
    simp only [mkS2_zero, mkS2_one, mkS2_two]
    field_simp [hr0]
    rw [hr]; ring

private lemma inner_u_rot90_eHoriz (u : S2) : ⟪u.1, (rot90 (eHoriz u)).1⟫_ℝ = 0 := by
  unfold eHoriz
  split_ifs with h
  · rw [inner_eq_coords, h.1, h.2]
    simp only [rot90, e0, mkS2_zero, mkS2_one, mkS2_two]
    ring
  · rw [inner_eq_coords]
    simp only [rot90, mkS2_zero, mkS2_one, mkS2_two]
    ring

private lemma inner_uStar_rot90_eHoriz (u : S2) :
    ⟪(uStar u).1, (rot90 (eHoriz u)).1⟫_ℝ = 0 := by
  unfold uStar eHoriz
  split_ifs with h
  · rw [inner_eq_coords]
    simp only [rot90, e0, mkS2_zero, mkS2_one, mkS2_two]
    ring
  · rw [inner_eq_coords]
    simp only [rot90, mkS2_zero, mkS2_one, mkS2_two]
    ring

private lemma inner_e2_of_z_zero {v : S2} (hv : v.1 2 = 0) : ⟪e2.1, v.1⟫_ℝ = 0 := by
  rw [inner_eq_coords, hv]
  simp only [e2, mkS2_zero, mkS2_one, mkS2_two]
  ring

private lemma inner_self_rot90_of_z_zero {v : S2} (hv : v.1 2 = 0) :
    ⟪v.1, (rot90 v).1⟫_ℝ = 0 := by
  rw [inner_eq_coords, hv]
  simp only [rot90, mkS2_zero, mkS2_one, mkS2_two]
  ring

/-- Unit cross product `n × w` for orthogonal unit vectors `n, w ∈ S²`. -/
private def crossS2 (n w : S2) (hnw : ⟪n.1, w.1⟫_ℝ = 0) : S2 :=
  mkS2
    (n.1 1 * w.1 2 - n.1 2 * w.1 1)
    (n.1 2 * w.1 0 - n.1 0 * w.1 2)
    (n.1 0 * w.1 1 - n.1 1 * w.1 0)
    (by
      have hn := coords_sq_sum n
      have hw := coords_sq_sum w
      rw [inner_eq_coords] at hnw
      nlinarith [sq_nonneg (n.1 0 * w.1 0 + n.1 1 * w.1 1 + n.1 2 * w.1 2)])

private lemma inner_left_crossS2 (n w : S2) (hnw : ⟪n.1, w.1⟫_ℝ = 0) :
    ⟪n.1, (crossS2 n w hnw).1⟫_ℝ = 0 := by
  rw [inner_eq_coords]
  simp only [crossS2, mkS2_zero, mkS2_one, mkS2_two]
  ring

private lemma inner_right_crossS2 (n w : S2) (hnw : ⟪n.1, w.1⟫_ℝ = 0) :
    ⟪w.1, (crossS2 n w hnw).1⟫_ℝ = 0 := by
  rw [inner_eq_coords]
  simp only [crossS2, mkS2_zero, mkS2_one, mkS2_two]
  ring

/-- Step 4: Construct an explicit orthonormal triple on `S²` with prescribed third
coordinates `(a, b, c)` satisfying `a² + b² + c² = 1`. -/
private lemma exists_ortho_triple_of_z (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ∃ u₁ u₂ u₃ : S2,
      ⟪u₁.1, u₂.1⟫_ℝ = 0 ∧ ⟪u₁.1, u₃.1⟫_ℝ = 0 ∧ ⟪u₂.1, u₃.1⟫_ℝ = 0 ∧
      u₁.1 2 = a ∧ u₂.1 2 = b ∧ u₃.1 2 = c := by
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨e0, e1, mkS2 0 0 c (by rw [hab.1, hab.2] at h; linarith), ?_, ?_, ?_,
      ?_, ?_, rfl⟩
    · rw [inner_eq_coords]; simp only [e0, e1, mkS2_zero, mkS2_one, mkS2_two]; ring
    · rw [inner_eq_coords]; simp only [e0, mkS2_zero, mkS2_one, mkS2_two]; ring
    · rw [inner_eq_coords]; simp only [e1, mkS2_zero, mkS2_one, mkS2_two]; ring
    · simp only [e0, mkS2_two, hab.1]
    · simp only [e1, mkS2_two, hab.2]
  · have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases not_and_or.mp hab with ha | hb
      · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
      · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
    set r := Real.sqrt (a ^ 2 + b ^ 2)
    have hr : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    let u₁ : S2 := mkS2 (-b / r) (-a * c / r) a (by field_simp [hr0]; nlinarith [hr, h])
    let u₂ : S2 := mkS2 (a / r) (-b * c / r) b (by field_simp [hr0]; nlinarith [hr, h])
    let u₃ : S2 := mkS2 0 r c (by nlinarith [hr, h])
    refine ⟨u₁, u₂, u₃, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · rw [inner_eq_coords]
      simp only [u₁, u₂, mkS2_zero, mkS2_one, mkS2_two]
      field_simp [hr0]
      rw [hr]; linear_combination b * a * h
    · rw [inner_eq_coords]
      simp only [u₁, u₃, mkS2_zero, mkS2_one, mkS2_two]
      field_simp [hr0]
      ring
    · rw [inner_eq_coords]
      simp only [u₂, u₃, mkS2_zero, mkS2_one, mkS2_two]
      field_simp [hr0]
      ring

/-- Explicit linear isometry equivalence of `ℝ³` sending `e₂ = (0, 0, 1)` to any unit vector `p`. -/
private lemma exists_linearIsometryEquiv_e2_eq (p : S2) :
    ∃ U : E3 ≃ₗᵢ[ℝ] E3, U e2.1 = p.1 := by
  let q₀ : S2 := rot90 (eHoriz p)
  let q₁ : S2 := uStar p
  let q₂ : S2 := p
  have h01 : ⟪q₀.1, q₁.1⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_uStar_rot90_eHoriz p
  have h02 : ⟪q₀.1, q₂.1⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_u_rot90_eHoriz p
  have h12 : ⟪q₁.1, q₂.1⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_u_uStar p
  let f : E3 →ₗ[ℝ] E3 :=
    { toFun := fun v ↦ v 0 • q₀.1 + v 1 • q₁.1 + v 2 • q₂.1
      map_add' := fun v w ↦ by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hf_norm : ∀ v : E3, ‖f v‖ = ‖v‖ := by
    intro v
    have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change ⟪v 0 • q₀.1 + v 1 • q₁.1 + v 2 • q₂.1,
        v 0 • q₀.1 + v 1 • q₁.1 + v 2 • q₂.1⟫_ℝ = ⟪v, v⟫_ℝ
      have h10 : ⟪q₁.1, q₀.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
      have h20 : ⟪q₂.1, q₀.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h02
      have h21 : ⟪q₂.1, q₁.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h01, h02, h12, h10, h20, h21, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        mem_sphere_zero_iff_norm.mp q₀.2, mem_sphere_zero_iff_norm.mp q₁.2,
        mem_sphere_zero_iff_norm.mp q₂.2]
      rw [norm_sq_eq_coords]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let fi : E3 →ₗᵢ[ℝ] E3 := ⟨f, hf_norm⟩
  have hbij : Function.Bijective fi :=
    (LinearMap.injective_iff_surjective.mp fi.injective) |> fun hs ↦ ⟨fi.injective, hs⟩
  refine ⟨LinearIsometryEquiv.ofSurjective fi hbij.2, ?_⟩
  change f e2.1 = p.1
  change e2.1 0 • q₀.1 + e2.1 1 • q₁.1 + e2.1 2 • q₂.1 = p.1
  simp only [e2, mkS2_zero, mkS2_one, mkS2_two, zero_smul, one_smul, zero_add, q₂]


/-! ### Step 6: Exact Quadratic Bound when `f p = 0` -/

private lemma monotone_additive_linear {ψ : ℝ → ℝ}
    (h0 : ψ 0 = 0)
    (hmono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ψ s ≤ ψ t)
    (hadd : ∀ s t, 0 < s → 0 < t → s + t ≤ 1 → ψ (s + t) = ψ s + ψ t) :
    ∀ t, 0 ≤ t → t ≤ 1 → ψ t = t * ψ 1 := by
  have hadd0 : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → ψ (s + t) = ψ s + ψ t := by
    intro s t hs ht hst
    rcases eq_or_lt_of_le hs with rfl | hs'
    · simp [h0]
    · rcases eq_or_lt_of_le ht with rfl | ht'
      · simp [h0]
      · exact hadd s t hs' ht' hst
  have hnat : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → (n : ℝ) * x ≤ 1 → ψ ((n : ℝ) * x) = n * ψ x := by
    intro n
    induction n with
    | zero => intro x _ _; simp [h0]
    | succ k ih =>
      intro x hx hkx
      have hk1 : (k : ℝ) * x ≤ 1 := by push_cast at hkx; nlinarith
      have heq : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
      rw [heq, hadd0 ((k : ℝ) * x) x (by positivity) hx (by linarith), ih x hx hk1]
      push_cast; ring
  have hrat : ∀ m n : ℕ, 0 < n → m ≤ n → ψ ((m : ℝ) / n) = ((m : ℝ) / n) * ψ 1 := by
    intro m n hn hmn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ψ 1 = (n : ℝ) * ψ (1 / (n : ℝ)) := by
      have := hnat n (1 / (n : ℝ)) (by positivity) (by field_simp [hn_pos.ne']; linarith)
      rw [show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [hn_pos.ne']] at this
      exact this
    have h2 : ψ ((m : ℝ) / n) = (m : ℝ) * ψ (1 / (n : ℝ)) := by
      have hm_le : (m : ℝ) * (1 / (n : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one hn_pos]; exact_mod_cast hmn
      have := hnat m (1 / (n : ℝ)) (by positivity) hm_le
      rwa [mul_one_div] at this
    rw [h2, h1]
    field_simp [hn_pos.ne']
  have hψ1_nonneg : 0 ≤ ψ 1 := by rw [← h0]; exact hmono 0 1 le_rfl zero_le_one le_rfl
  intro t ht0 ht1
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp [h0]
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp
  have habs_le : ∀ n : ℕ, 0 < n → |ψ t - t * ψ 1| ≤ ψ 1 / n := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    let m : ℕ := ⌊(n : ℝ) * t⌋₊
    have hm_le : (m : ℝ) ≤ (n : ℝ) * t := Nat.floor_le (by positivity)
    have hlt_m : (n : ℝ) * t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_lt_n : m < n := by
      have : (m : ℝ) < n := by nlinarith
      exact_mod_cast this
    have hm1_le_n : m + 1 ≤ n := hm_lt_n
    have hlo : (m : ℝ) / n ≤ t := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hhi : t ≤ ((m + 1 : ℕ) : ℝ) / n := by
      rw [le_div_iff₀ hn_pos]; push_cast; linarith
    have hlo_ψ : ((m : ℝ) / n) * ψ 1 ≤ ψ t := by
      rw [← hrat m n hn hm_lt_n.le]
      exact hmono _ _ (by positivity) hlo ht1
    have hhi_ψ : ψ t ≤ (((m + 1 : ℕ) : ℝ) / n) * ψ 1 := by
      rw [← hrat (m + 1) n hn hm1_le_n]
      exact hmono _ _ ht0 hhi (by rw [div_le_one hn_pos]; exact_mod_cast hm1_le_n)
    push_cast at hhi hhi_ψ
    rw [abs_le]
    constructor
    · have h1 : t - (m : ℝ) / n ≤ 1 / n := by
        rw [add_div] at hhi; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hψ1_nonneg
      rw [one_div_mul_eq_div] at h2
      linarith
    · have h1 : ((m : ℝ) + 1) / n - t ≤ 1 / n := by
        rw [add_div]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hψ1_nonneg
      rw [one_div_mul_eq_div] at h2
      linarith
  have habs0 : |ψ t - t * ψ 1| ≤ 0 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_gt (ψ 1 / |ψ t - t * ψ 1|)
    have hn0 : 0 < n := by
      by_contra h0n
      have : n = 0 := by omega
      subst this
      have : 0 ≤ ψ 1 / |ψ t - t * ψ 1| := by positivity
      linarith
    have hbn := habs_le n hn0
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hgt] at hn
    rw [le_div_iff₀ hn_pos] at hbn
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

private lemma descentFn_eq_mul_z_sq_of_zero {f : S2 → ℝ} {W : ℝ} (hf : IsRealFrameFunction f W)
    (he2 : f e2 = 0) (u : S2) : frameDescent f W u = W * u.1 2 ^ 2 := by
  let h := frameDescent f W
  have he2_z : e2.1 2 = 1 := rfl
  have hdh : IsRealFrameFunction h W := by
    have := frameDescent_isRealFrameFunction hf he2_z
    rwa [he2, mul_zero, add_zero] at this
  have hleW : ∀ v : S2, h v ≤ W := fun v ↦ by
    have := frameDescent_le hf he2_z v; rwa [he2, add_zero] at this
  have hstar : ∀ v : S2, ∃ vstar : S2, vstar.1 2 ^ 2 = 1 - v.1 2 ^ 2 ∧ h v + h vstar = W :=
    fun v ↦ by
      obtain ⟨vstar, hv1, hv2⟩ := exists_frameDescent_add_eq hf he2_z v
      rw [he2, add_zero] at hv2
      exact ⟨vstar, hv1, hv2⟩
  let S : ℝ → Set ℝ := fun t ↦ {y | ∃ v : S2, v.1 2 ^ 2 < t ∧ y = h v}
  have hSne : ∀ {t : ℝ}, 0 < t → (S t).Nonempty := fun {t} ht ↦
    ⟨h e0, e0, by simp only [e0, mkS2_two]; linarith, rfl⟩
  have hSbdd : ∀ t : ℝ, BddAbove (S t) := fun t ↦
    ⟨W, by rintro _ ⟨v, -, rfl⟩; exact hleW v⟩
  let ψ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else sSup (S t)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_nonneg : ∀ t, 0 ≤ ψ t := by
    intro t; dsimp only [ψ]; split_ifs with ht
    · exact le_rfl
    · exact (hdh.nonneg e0).trans (le_csSup (hSbdd t) ⟨e0, by
        simp only [e0, mkS2_two]; linarith, rfl⟩)
  have hle_ψ : ∀ {v : S2} {t : ℝ}, v.1 2 ^ 2 < t → h v ≤ ψ t := by
    intro v t hvt
    have ht : 0 < t := lt_of_le_of_lt (sq_nonneg _) hvt
    dsimp only [ψ]; simp only [not_le.mpr ht, ↓reduceIte]
    exact le_csSup (hSbdd t) ⟨v, hvt, rfl⟩
  have hψ_le : ∀ {v : S2} {t : ℝ}, t < v.1 2 ^ 2 → ψ t ≤ h v := by
    intro v t htv
    dsimp only [ψ]; split_ifs with ht
    · exact hdh.nonneg v
    · exact csSup_le (hSne (lt_of_not_ge ht)) (by
        rintro _ ⟨w, hw, rfl⟩
        exact frameDescent_mono_of_eq_zero hf he2_z he2 (hw.trans htv))
  have hmono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ψ s ≤ ψ t := by
    intro s t hs hst _
    rcases eq_or_lt_of_le hs with rfl | hs'
    · rw [hψ0]; exact hψ_nonneg t
    · have ht' : 0 < t := hs'.trans_le hst
      dsimp only [ψ]; simp only [not_le.mpr hs', not_le.mpr ht', ↓reduceIte]
      exact csSup_le_csSup (hSbdd t) (hSne hs') (by
        rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hv.trans_le hst, rfl⟩)
  have hadd : ∀ s t, 0 < s → 0 < t → s + t ≤ 1 → ψ (s + t) = ψ s + ψ t := by
    intro s t hs ht hst
    apply le_antisymm
    · dsimp only [ψ]; simp only [not_le.mpr (show 0 < s + t by linarith), ↓reduceIte]
      refine csSup_le (hSne (by linarith)) ?_
      rintro _ ⟨w, hw, rfl⟩
      set r := w.1 2 ^ 2
      have hr0 : 0 ≤ r := sq_nonneg _
      have hr_lt : r < s + t := hw
      set lam := (1 + r / (s + t)) / 2
      have hlam_pos : 0 < lam := by
        have : 0 ≤ r / (s + t) := by positivity
        simp only [lam]; linarith
      have hlam_lt : lam < 1 := by
        have : r / (s + t) < 1 := (div_lt_one (by linarith)).mpr hr_lt
        simp only [lam]; linarith
      have hr_lt_lam : r < lam * (s + t) := by
        have hst_pos : 0 < s + t := by linarith
        have h1 : r / (s + t) < lam := by
          have : r / (s + t) < 1 := (div_lt_one hst_pos).mpr hr_lt
          simp only [lam]; linarith
        exact (div_lt_iff₀ hst_pos).mp h1
      set s' := lam * s
      set t' := lam * t
      have hs'0 : 0 < s' := by positivity
      have ht'0 : 0 < t' := by positivity
      have hrem : 0 ≤ 1 - s' - t' := by nlinarith
      obtain ⟨v₁, v₂, v₃, h12, h13, h23, hv₁, hv₂, hv₃⟩ :=
        exists_ortho_triple_of_z (Real.sqrt s') (Real.sqrt t') (Real.sqrt (1 - s' - t')) (by
          rw [Real.sq_sqrt hs'0.le, Real.sq_sqrt ht'0.le, Real.sq_sqrt hrem]; ring)
      obtain ⟨v₃s, hv3s_sq, hv3s_add⟩ := hstar v₃
      have hv3_star : v₃s.1 2 ^ 2 = s' + t' := by
        rw [hv3s_sq, hv₃, Real.sq_sqrt hrem]; ring
      have hw_le : h w ≤ h v₃s :=
        frameDescent_mono_of_eq_zero hf he2_z he2 (by rw [hv3_star]; linarith)
      have hsum : h v₁ + h v₂ = h v₃s := by
        linarith [hdh.sum_eq h12 h13 h23, hv3s_add]
      have hv₁_le : h v₁ ≤ ψ s := hle_ψ (by rw [hv₁, Real.sq_sqrt hs'0.le]; nlinarith)
      have hv₂_le : h v₂ ≤ ψ t := hle_ψ (by rw [hv₂, Real.sq_sqrt ht'0.le]; nlinarith)
      linarith
    · have hpair : ∀ u₁ u₂ : S2, u₁.1 2 ^ 2 < s → u₂.1 2 ^ 2 < t →
          h u₁ + h u₂ ≤ ψ (s + t) := by
        intro u₁ u₂ hu₁ hu₂
        set s' := (u₁.1 2 ^ 2 + s) / 2
        set t' := (u₂.1 2 ^ 2 + t) / 2
        have hs'0 : 0 < s' := by simp only [s']; nlinarith [sq_nonneg (u₁.1 2)]
        have ht'0 : 0 < t' := by simp only [t']; nlinarith [sq_nonneg (u₂.1 2)]
        have hrem : 0 ≤ 1 - s' - t' := by simp only [s', t']; linarith
        obtain ⟨v₁, v₂, v₃, h12, h13, h23, hv₁, hv₂, hv₃⟩ :=
          exists_ortho_triple_of_z (Real.sqrt s') (Real.sqrt t') (Real.sqrt (1 - s' - t')) (by
            rw [Real.sq_sqrt hs'0.le, Real.sq_sqrt ht'0.le, Real.sq_sqrt hrem]; ring)
        have h1 : h u₁ ≤ h v₁ :=
          frameDescent_mono_of_eq_zero hf he2_z he2
            (by rw [hv₁, Real.sq_sqrt hs'0.le]; simp only [s']; linarith)
        have h2 : h u₂ ≤ h v₂ :=
          frameDescent_mono_of_eq_zero hf he2_z he2
            (by rw [hv₂, Real.sq_sqrt ht'0.le]; simp only [t']; linarith)
        obtain ⟨v₃s, hv3s_sq, hv3s_add⟩ := hstar v₃
        have hsum : h v₁ + h v₂ = h v₃s := by
          linarith [hdh.sum_eq h12 h13 h23, hv3s_add]
        have h3 : h v₃s ≤ ψ (s + t) := hle_ψ (by
          rw [hv3s_sq, hv₃, Real.sq_sqrt hrem]; simp only [s', t']; linarith)
        linarith
      have hstep1 : ∀ u₂ : S2, u₂.1 2 ^ 2 < t → ψ s ≤ ψ (s + t) - h u₂ := by
        intro u₂ hu₂
        dsimp only [ψ]; simp only [not_le.mpr hs, ↓reduceIte]
        refine csSup_le (hSne hs) ?_
        rintro _ ⟨u₁, hu₁, rfl⟩
        linarith [hpair u₁ u₂ hu₁ hu₂]
      have hstep2 : ψ t ≤ ψ (s + t) - ψ s := by
        dsimp only [ψ]; simp only [not_le.mpr ht, ↓reduceIte]
        refine csSup_le (hSne ht) ?_
        rintro _ ⟨u₂, hu₂, rfl⟩
        linarith [hstep1 u₂ hu₂]
      linarith
  have hlin := monotone_additive_linear hψ0 hmono hadd
  have hmid : ∀ v : S2, 0 < v.1 2 ^ 2 → v.1 2 ^ 2 < 1 → h v = v.1 2 ^ 2 * ψ 1 := by
    intro v hv0 hv1
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      set δ := h v - v.1 2 ^ 2 * ψ 1
      have hψ1_nonneg : 0 ≤ ψ 1 := by rw [← hψ0]; exact hmono 0 1 le_rfl zero_le_one le_rfl
      set t₂ := min ((v.1 2 ^ 2 + 1) / 2) (v.1 2 ^ 2 + δ / (2 * (ψ 1 + 1)))
      have ht₂_gt : v.1 2 ^ 2 < t₂ := by
        simp only [t₂, lt_min_iff]
        refine ⟨by linarith, ?_⟩
        have hpos : 0 < δ / (2 * (ψ 1 + 1)) := by positivity
        linarith
      have ht₂_le1 : t₂ ≤ 1 := (min_le_left _ _).trans (by linarith)
      have hv_le := hle_ψ ht₂_gt
      rw [hlin t₂ (by linarith) ht₂_le1] at hv_le
      have ht₂_ub : t₂ ≤ v.1 2 ^ 2 + δ / (2 * (ψ 1 + 1)) := min_le_right _ _
      have hmul : δ / (2 * (ψ 1 + 1)) * ψ 1 ≤ δ / 2 := by
        have hpos : (0 : ℝ) < 2 * (ψ 1 + 1) := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
        nlinarith
      nlinarith
    · by_contra hlt
      push Not at hlt
      set δ := v.1 2 ^ 2 * ψ 1 - h v
      have hψ1_nonneg : 0 ≤ ψ 1 := by rw [← hψ0]; exact hmono 0 1 le_rfl zero_le_one le_rfl
      set t₁ := max (v.1 2 ^ 2 / 2) (v.1 2 ^ 2 - δ / (2 * (ψ 1 + 1)))
      have ht₁_lt : t₁ < v.1 2 ^ 2 := by
        simp only [t₁, max_lt_iff]
        refine ⟨by linarith, ?_⟩
        have hpos : 0 < δ / (2 * (ψ 1 + 1)) := by positivity
        linarith
      have ht₁_ge0 : 0 ≤ t₁ := le_trans (by linarith) (le_max_left _ _)
      have hle_v := hψ_le ht₁_lt
      rw [hlin t₁ ht₁_ge0 (by linarith)] at hle_v
      have ht₁_lb : v.1 2 ^ 2 - δ / (2 * (ψ 1 + 1)) ≤ t₁ := le_max_right _ _
      have hmul : δ / (2 * (ψ 1 + 1)) * ψ 1 ≤ δ / 2 := by
        have hpos : (0 : ℝ) < 2 * (ψ 1 + 1) := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
        nlinarith
      nlinarith
  have hψ1_eq : ψ 1 = W := by
    let v : S2 := mkS2 (1 / Real.sqrt 2) 0 (1 / Real.sqrt 2) (by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h20 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h20]; linarith)
    have hv_sq : v.1 2 ^ 2 = 1 / 2 := by
      simp only [v, mkS2_two, div_pow, one_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    obtain ⟨vs, hvs1, hs⟩ := hstar v
    have hvs_sq : vs.1 2 ^ 2 = 1 / 2 := by rw [hvs1, hv_sq]; norm_num
    have h1 := hmid v (by rw [hv_sq]; norm_num) (by rw [hv_sq]; norm_num)
    have h2 := hmid vs (by rw [hvs_sq]; norm_num) (by rw [hvs_sq]; norm_num)
    rw [hv_sq] at h1
    rw [hvs_sq] at h2
    linarith
  by_cases hu0 : u.1 2 = 0
  · change frameDescent f W u = W * u.1 2 ^ 2
    rw [frameDescent_eq_of_z_zero hf he2_z hu0, he2, hu0]
    ring
  · by_cases hu1 : u.1 2 ^ 2 = 1
    · have hp0 : u.1 0 = 0 ∧ u.1 1 = 0 := by
        have hsq := coords_sq_sum u
        constructor <;> nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1)]
      have hu_eq : u = e2 ∨ u = negS2 e2 := by
        rcases sq_eq_one_iff.mp hu1 with hpos | hneg
        · left; exact S2_ext hp0.1 hp0.2 hpos
        · right; exact S2_ext (by simp [negS2_apply, e2, mkS2_zero, hp0.1])
            (by simp [negS2_apply, e2, mkS2_one, hp0.2])
            (by simp [negS2_apply, e2, mkS2_two, hneg])
      change h u = W * u.1 2 ^ 2
      rw [hu1, mul_one]
      rcases hu_eq with rfl | rfl
      · simp only [h, frameDescent_of_z_eq_one he2_z, he2, sub_zero]
      · dsimp only [negS2]; rw [hdh.neg e2]
        simp only [h, frameDescent_of_z_eq_one he2_z, he2, sub_zero]
    · have hlt1 : u.1 2 ^ 2 < 1 :=
        lt_of_le_of_ne (by nlinarith [coords_sq_sum u, sq_nonneg (u.1 0), sq_nonneg (u.1 1)]) hu1
      have hgt0 : 0 < u.1 2 ^ 2 := sq_pos_of_ne_zero hu0
      have hm := hmid u hgt0 hlt1
      rw [hψ1_eq] at hm
      linarith

/-- If a nonnegative real frame function `f` of weight `W` vanishes at `p ∈ S²`, then
`f u ≤ W * (1 - ⟪u, p⟫_ℝ ^ 2)` for every `u ∈ S²`. -/
theorem IsRealFrameFunction.le_weight_mul_one_sub_inner_sq_of_eq_zero
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : f p = 0)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    f u ≤ W * (1 - ⟪(u : EuclideanSpace ℝ (Fin 3)),
      (p : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_e2_eq p
  let g : S2 → ℝ := fun v ↦ f ⟨U v.1, mem_sphere_zero_iff_norm.mpr
    (by rw [U.norm_map, mem_sphere_zero_iff_norm.mp v.2])⟩
  have hg : IsRealFrameFunction g W := hf.comp_linearIsometryEquiv U
  let u' : S2 := ⟨U.symm u.1, mem_sphere_zero_iff_norm.mpr
    (by rw [U.symm.norm_map, mem_sphere_zero_iff_norm.mp u.2])⟩
  have hge2 : g e2 = 0 := by
    have : g e2 = f p := by simp only [g]; congr 1; exact Subtype.ext hU
    rw [this, hp]
  have hgu' : g u' = f u := by
    simp only [g, u']; congr 1; exact Subtype.ext (U.apply_symm_apply u.1)
  have hu'2 : u'.1 2 = ⟪u.1, p.1⟫_ℝ := by
    have he2_inner : ⟪u'.1, e2.1⟫_ℝ = u'.1 2 := by
      rw [inner_eq_coords]; simp only [e2, mkS2_zero, mkS2_one, mkS2_two]; ring
    rw [← he2_inner, ← hU, ← U.inner_map_map]
    simp only [u', LinearIsometryEquiv.apply_symm_apply]
  have hdesc := descentFn_eq_mul_z_sq_of_zero hg hge2 u'
  have hle := add_frameDescent_le hg (show e2.1 2 = 1 from rfl) u'
  rw [hu'2] at hdesc
  rw [hge2, hgu'] at hle
  linarith

/-! ### Step 7: Penalized Continuity -/

private lemma upperSemicontinuousAt_of_isRealFrameFunction {f : S2 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W) (u₀ : S2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝 u₀, f u < f u₀ + ε := by
  let A : ℕ → Set ℝ := fun n ↦ {y | ∃ v : S2, dist v u₀ < ((n : ℝ) + 1)⁻¹ ∧ y = f v}
  have hAne : ∀ n, (A n).Nonempty := fun n ↦
    ⟨f u₀, u₀, by simp only [dist_self]; positivity, rfl⟩
  have hAbdd : ∀ n, BddBelow (A n) := fun n ↦
    ⟨0, by rintro _ ⟨v, -, rfl⟩; exact hf.nonneg v⟩
  let a : ℕ → ℝ := fun n ↦ sInf (A n)
  have ha_le : ∀ n, a n ≤ f u₀ := fun n ↦
    csInf_le (hAbdd n) ⟨u₀, by simp only [dist_self]; positivity, rfl⟩
  have ha_mono : Monotone a := by
    intro m n hmn
    refine le_csInf (hAne n) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact csInf_le (hAbdd m) ⟨v, hv.trans_le hinv, rfl⟩
  let L : ℝ := sSup (Set.range a)
  have hL_bdd : BddAbove (Set.range a) := ⟨f u₀, by rintro _ ⟨n, rfl⟩; exact ha_le n⟩
  have hL_ne : (Set.range a).Nonempty := ⟨a 0, 0, rfl⟩
  have hL_le : L ≤ f u₀ := csSup_le hL_ne (by rintro _ ⟨n, rfl⟩; exact ha_le n)
  have ha_le_L : ∀ n, a n ≤ L := fun n ↦ le_csSup hL_bdd ⟨n, rfl⟩
  have hL_lb : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ v : S2, dist v u₀ < ((N : ℝ) + 1)⁻¹ →
      L - δ < f v := by
    intro δ hδ
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := (lt_csSup_iff hL_bdd hL_ne).mp (show L - δ < L by linarith)
    refine ⟨N, fun v hv ↦ hN.trans_le (csInf_le (hAbdd N) ⟨v, hv, rfl⟩)⟩
  have hex_v : ∀ k : ℕ, ∃ v : S2, dist v u₀ < ((k : ℝ) + 1)⁻¹ ∧
      f v < a k + ((k : ℝ) + 1)⁻¹ := by
    intro k
    have hlt : a k < a k + ((k : ℝ) + 1)⁻¹ := by
      have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    obtain ⟨_, ⟨v, hv, rfl⟩, hfv⟩ := (csInf_lt_iff (hAbdd k) (hAne k)).mp hlt
    exact ⟨v, hv, hfv⟩
  choose v hv_dist hfv using hex_v
  have hv_lim : Tendsto v atTop (𝓝 u₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
    refine ⟨N, fun k hk ↦ (hv_dist k).trans ?_⟩
    have h1 : δ⁻¹ < (k : ℝ) + 1 := by
      have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr
      ((inv_lt_iff_one_lt_mul₀ hδ).mp h1 |> fun h ↦ by linarith)
  have hfv_lim : Tendsto (fun k ↦ f (v k)) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := hL_lb δ hδ
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt δ⁻¹
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
    have hk2 : N₂ ≤ k := (le_max_right _ _).trans hk
    have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ ((N₁ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk1 1)
    have hlb : L - δ < f (v k) := hN₁ (v k) ((hv_dist k).trans_le hinv1)
    have hinv2 : ((k : ℝ) + 1)⁻¹ < δ := by
      have hk2' : (N₂ : ℝ) ≤ k := by exact_mod_cast hk2
      have h1 : δ⁻¹ < (k : ℝ) + 1 := by linarith
      exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr
        ((inv_lt_iff_one_lt_mul₀ hδ).mp h1 |> fun h ↦ by linarith)
    have hub : f (v k) < L + δ := by linarith [hfv k, ha_le_L k]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  let d : ℕ → ℝ := fun k ↦ 1 - ⟪(v k).1, u₀.1⟫_ℝ ^ 2
  have hd_nonneg : ∀ k, 0 ≤ d k := fun k ↦ one_sub_inner_sq_nonneg (v k) u₀
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    have hcont : Continuous (fun q : S2 ↦ 1 - ⟪q.1, u₀.1⟫_ℝ ^ 2) := by fun_prop
    have h0 := hcont.continuousAt.tendsto.comp hv_lim
    have hval : 1 - ⟪u₀.1, u₀.1⟫_ℝ ^ 2 = 0 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u₀.2]; ring
    simpa [Function.comp_def, d, hval] using h0
  let lam : ℕ → ℝ := fun k ↦
    if d k = 0 then (k : ℝ) + 1 else min ((k : ℝ) + 1) (Real.sqrt (d k))⁻¹
  have hlam_pos : ∀ k, 0 < lam k := by
    intro k; dsimp only [lam]; split_ifs with hd0
    · positivity
    · exact lt_min (by positivity)
        (inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne (hd_nonneg k) (Ne.symm hd0))))
  have hlam_top : Tendsto lam atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    set B := max M 1
    have hB : 0 < B := by positivity
    have hev_d : ∀ᶠ k in atTop, d k < B⁻¹ ^ 2 :=
      hd_lim.eventually (gt_mem_nhds (by positivity))
    rw [eventually_atTop] at hev_d
    obtain ⟨N₁, hN₁⟩ := hev_d
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt B
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
    have hk2 : N₂ ≤ k := (le_max_right _ _).trans hk
    have hk_ge : B ≤ (k : ℝ) + 1 := by
      have : (N₂ : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hM_le_B : M ≤ B := le_max_left M 1
    dsimp only [lam]; split_ifs with hd0
    · linarith
    · apply le_min (by linarith)
      have hdk_pos : 0 < d k := lt_of_le_of_ne (hd_nonneg k) (Ne.symm hd0)
      have hsq : Real.sqrt (d k) < B⁻¹ := by
        calc Real.sqrt (d k) < Real.sqrt (B⁻¹ ^ 2) := Real.sqrt_lt_sqrt hdk_pos.le (hN₁ k hk1)
          _ = B⁻¹ := Real.sqrt_sq (by positivity)
      have hinv : B < (Real.sqrt (d k))⁻¹ := by
        rw [lt_inv_comm₀ hB (Real.sqrt_pos.mpr hdk_pos)]
        exact hsq
      linarith
  have hlam_d_lim : Tendsto (fun k ↦ lam k * d k) atTop (𝓝 0) := by
    have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (d k)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hd_lim
    refine squeeze_zero (fun k ↦ mul_nonneg (hlam_pos k).le (hd_nonneg k)) (fun k ↦ ?_) hsqrt_lim
    dsimp only [lam]; split_ifs with hd0
    · simp [hd0]
    · have hdk_pos : 0 < d k := lt_of_le_of_ne (hd_nonneg k) (Ne.symm hd0)
      have hle : min ((k : ℝ) + 1) (Real.sqrt (d k))⁻¹ ≤ (Real.sqrt (d k))⁻¹ := min_le_right _ _
      calc min ((k : ℝ) + 1) (Real.sqrt (d k))⁻¹ * d k
          ≤ (Real.sqrt (d k))⁻¹ * d k := mul_le_mul_of_nonneg_right hle hdk_pos.le
        _ = Real.sqrt (d k) := by
            have hs := Real.mul_self_sqrt hdk_pos.le
            have hs0 : Real.sqrt (d k) ≠ 0 := (Real.sqrt_pos.mpr hdk_pos).ne'
            calc (Real.sqrt (d k))⁻¹ * d k
                = (Real.sqrt (d k))⁻¹ * (Real.sqrt (d k) * Real.sqrt (d k)) := by rw [hs]
              _ = Real.sqrt (d k) := by field_simp [hs0]
  let g : ℕ → S2 → ℝ := fun k u ↦ f u + lam k * (1 - ⟪u.1, u₀.1⟫_ℝ ^ 2)
  have hg : ∀ k, IsRealFrameFunction (g k) (W + 2 * lam k) := fun k ↦
    hf.add_one_sub_inner_sq u₀ (hlam_pos k).le
  have hex_p : ∀ k, ∃ p : S2, IsMinOn (g k) Set.univ p ∧ 0 ≤ ⟪p.1, u₀.1⟫_ℝ := by
    intro k
    obtain ⟨q, hq⟩ := (hg k).exists_isMinOn
    by_cases hsign : 0 ≤ ⟪q.1, u₀.1⟫_ℝ
    · exact ⟨q, hq, hsign⟩
    · refine ⟨negS2 q, ?_, ?_⟩
      · intro u hu
        have heq : g k (negS2 q) = g k q := (hg k).neg q
        rw [heq]; exact hq hu
      · simp only [negS2, inner_neg_left]; linarith
  choose p hp_min hp_inner using hex_p
  let m : ℕ → ℝ := fun k ↦ g k (p k)
  have hm_nonneg : ∀ k, 0 ≤ m k := fun k ↦ (hg k).nonneg (p k)
  have hm_le_gv : ∀ k, m k ≤ f (v k) + lam k * d k := fun k ↦ hp_min k (Set.mem_univ (v k))
  have hgv_lim : Tendsto (fun k ↦ f (v k) + lam k * d k) atTop (𝓝 L) := by
    simpa using hfv_lim.add hlam_d_lim
  let e : ℕ → ℝ := fun k ↦ 1 - ⟪(p k).1, u₀.1⟫_ℝ ^ 2
  have he_nonneg : ∀ k, 0 ≤ e k := fun k ↦ one_sub_inner_sq_nonneg (p k) u₀
  have he_lim : Tendsto e atTop (𝓝 0) := by
    have hev_m : ∀ᶠ k in atTop, m k ≤ L + 1 :=
      (hgv_lim.eventually (gt_mem_nhds (show L < L + 1 by linarith))).mono fun k hk ↦
        (hm_le_gv k).trans hk.le
    have hdiv_lim : Tendsto (fun k ↦ (L + 1) / lam k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlam_top)
    refine squeeze_zero' (Eventually.of_forall he_nonneg) ?_ hdiv_lim
    refine hev_m.mono fun k hk ↦ ?_
    have h1 : lam k * e k ≤ m k := by
      simp only [m, g, e]; linarith [hf.nonneg (p k)]
    exact (le_div_iff₀ (hlam_pos k)).mpr (by linarith)
  have hp_lim : Tendsto p atTop (𝓝 u₀) := by
    have hinner_sq_lim : Tendsto (fun k ↦ ⟪(p k).1, u₀.1⟫_ℝ ^ 2) atTop (𝓝 1) := by
      have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub he_lim
      simpa [e] using h1
    have hinner_lim : Tendsto (fun k ↦ ⟪(p k).1, u₀.1⟫_ℝ) atTop (𝓝 1) := by
      have h1 := (Real.continuous_sqrt.tendsto 1).comp hinner_sq_lim
      simp only [Real.sqrt_one] at h1
      exact h1.congr fun k ↦ Real.sqrt_sq (hp_inner k)
    have hdist_sq_lim : Tendsto (fun k ↦ dist (p k) u₀ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ 2 - 2 * ⟪(p k).1, u₀.1⟫_ℝ) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hinner_lim)
      refine h1.congr fun k ↦ ?_
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real,
        mem_sphere_zero_iff_norm.mp (p k).2, mem_sphere_zero_iff_norm.mp u₀.2]
      ring
    have hdist_lim : Tendsto (fun k ↦ dist (p k) u₀) atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hdist_sq_lim
      simp only [Real.sqrt_zero] at h1
      exact h1.congr fun k ↦ Real.sqrt_sq dist_nonneg
    exact tendsto_iff_dist_tendsto_zero.mpr hdist_lim
  have hlam_e_lim : Tendsto (fun k ↦ lam k * e k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := hL_lb (δ / 2) (by positivity)
    have hev1 : ∀ᶠ k in atTop, dist (p k) u₀ < ((N₁ : ℝ) + 1)⁻¹ :=
      (tendsto_iff_dist_tendsto_zero.mp hp_lim).eventually (gt_mem_nhds (by positivity))
    have hev2 : ∀ᶠ k in atTop, f (v k) + lam k * d k < L + δ / 2 :=
      hgv_lim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN k hk
    have hfp : L - δ / 2 < f (p k) := hN₁ (p k) h1
    have hmk : f (p k) + lam k * e k < L + δ / 2 := (hm_le_gv k).trans_lt h2
    have hnn : 0 ≤ lam k * e k := mul_nonneg (hlam_pos k).le (he_nonneg k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  have hpen_lim : Tendsto (fun k ↦ (W + 2 * lam k) * e k) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := W).mul he_lim).add
      (tendsto_const_nhds (x := (2 : ℝ)).mul hlam_e_lim)
    simpa [add_mul, mul_assoc] using h1
  intro ε hε
  have hev_m : ∀ᶠ k in atTop, m k < L + ε / 3 :=
    (hgv_lim.eventually (gt_mem_nhds (by linarith))).mono fun k hk ↦ (hm_le_gv k).trans_lt hk
  have hev_pen : ∀ᶠ k in atTop, (W + 2 * lam k) * e k < ε / 3 :=
    hpen_lim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hk_m, hk_pen⟩ := (hev_m.and hev_pen).exists
  let φ : S2 → ℝ := fun u ↦ (W + 2 * lam k) * (1 - ⟪u.1, (p k).1⟫_ℝ ^ 2)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_u0 : φ u₀ < ε / 3 := by
    simpa [φ, e, real_inner_comm] using hk_pen
  have hφ_ev : ∀ᶠ u in 𝓝 u₀, φ u < ε / 3 :=
    hφ_cont.continuousAt.eventually (gt_mem_nhds hφ_u0)
  refine hφ_ev.mono fun u hu ↦ ?_
  have hgk_sub : IsRealFrameFunction (fun w ↦ g k w - m k) (W + 2 * lam k - 3 * m k) :=
    (hg k).sub_const fun w ↦ hp_min k (Set.mem_univ w)
  have hbound := hgk_sub.le_weight_mul_one_sub_inner_sq_of_eq_zero (p := p k) (sub_self _) u
  have hfu_le_gu : f u ≤ g k u := by
    simp only [g]
    nlinarith [hlam_pos k, one_sub_inner_sq_nonneg u u₀]
  have hW_le : (W + 2 * lam k - 3 * m k) * (1 - ⟪u.1, (p k).1⟫_ℝ ^ 2) ≤ φ u := by
    dsimp only [φ]
    exact mul_le_mul_of_nonneg_right (by linarith [hm_nonneg k]) (one_sub_inner_sq_nonneg u (p k))
  linarith

/-- Every nonnegative real frame function on the unit sphere `S² ⊆ ℝ³` is continuous. -/
theorem IsRealFrameFunction.continuous
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} {W : ℝ}
    (hf : IsRealFrameFunction f W) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hup := upperSemicontinuousAt_of_isRealFrameFunction hf u₀ ε hε
  have hlo := upperSemicontinuousAt_of_isRealFrameFunction hf.weight_sub u₀ ε hε
  refine (hup.and hlo).mono fun u ⟨hu1, hu2⟩ ↦ ?_
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end PaperLib.VonNeumannAlgebra
