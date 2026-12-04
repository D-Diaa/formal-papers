module

public import PaperLib.Geometry.StrebelDessinModuli.BelyiStrebel
public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.Basic
public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.CanonicalModels
public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.Subdivision
public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.Defs
public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.Mobius
public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.ThreePole
public import TauCeti.Combinatorics.RibbonGraph.ConnectedClassification

/-!
# Rational Tetrahedral Subdivision Dichotomy, Klein Four-Group Involutions, and Belyi Bridge

Under standard Lean axioms, combinatorial and analytic-Belyi infrastructure on
`PaperLib.RibbonGraph`,
`TauCeti.BipartiteRibbonGraph`, and `TauCeti.AnalyticBelyiPair`.

## Main declarations

* `ratOpenSimplex3Denom`, `ratOpenSimplex3Num`, `ratTetrahedralWeight`,
  `isUniformSubdivision_tetrahedral_iff`, `isBipartite_subdivide_tetrahedral_iff`,
  `edgeCount_subdivide_tetrahedral_of_class`, `min_edges_le_of_bipartite_uniformSubdivision`,
  `exists_bipartite_uniformSubdivision_edges_eq_two_mul_iff`,
  `exists_bipartite_uniformSubdivision_edges_eq_four_mul`.
* `BipartiteRibbonGraph.IsFreeInvolution`,
  `BipartiteRibbonGraph.exists_freeInvolution_of_tetrahedral_subdivide`.
* `AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph`,
  `AnalyticBelyiPair.exists_ramification_scale_of_strebelDifferential_smul`,
  `meromorphicEq_mulasePenkava_pullback_quad_pureZFC`.
-/

@[expose] public section

open OnePoint
open scoped Manifold

namespace TauCeti

open PaperLib
/-! ### 1. Rational tetrahedral bipartite subdivision dichotomy (`2d` vs `4d`) -/

section RationalTetrahedralDichotomy

/-- Least common denominator `d = lcm(den(r₀), den(r₁), den(r₂))` of a rational triple `r`. -/
def ratOpenSimplex3Denom (r : Fin 3 → ℚ) : ℕ :=
  (r 0).den.lcm ((r 1).den.lcm (r 2).den)

/-- Definitional unfolding of `ratOpenSimplex3Denom`. -/
theorem ratOpenSimplex3Denom_def (r : Fin 3 → ℚ) :
    ratOpenSimplex3Denom r = (r 0).den.lcm ((r 1).den.lcm (r 2).den) := rfl

/-- Scaled integer numerator `nᵢ = num(rᵢ) * (d / den(rᵢ))` of a positive rational triple `r`. -/
def ratOpenSimplex3Num (r : Fin 3 → ℚ) (i : Fin 3) : ℕ :=
  (r i).num.toNat * (ratOpenSimplex3Denom r / (r i).den)

/-- Definitional unfolding of `ratOpenSimplex3Num`. -/
theorem ratOpenSimplex3Num_def (r : Fin 3 → ℚ) (i : Fin 3) :
    ratOpenSimplex3Num r i = (r i).num.toNat * (ratOpenSimplex3Denom r / (r i).den) := rfl

/-- Real tetrahedral edge weight induced by a rational triple `r : Fin 3 → ℚ`. -/
def ratTetrahedralWeight (r : Fin 3 → ℚ) : tetrahedralRibbonGraph.Edge → ℝ :=
  tetrahedralWeight (r 0 : ℝ) (r 1 : ℝ) (r 2 : ℝ)

/-- Definitional unfolding of `ratTetrahedralWeight`. -/
theorem ratTetrahedralWeight_def (r : Fin 3 → ℚ) :
    ratTetrahedralWeight r = tetrahedralWeight (r 0 : ℝ) (r 1 : ℝ) (r 2 : ℝ) := rfl

/-- The least common denominator `ratOpenSimplex3Denom r` is strictly positive. -/
theorem ratOpenSimplex3Denom_pos (r : Fin 3 → ℚ) : 0 < ratOpenSimplex3Denom r :=
  Nat.lcm_pos (r 0).pos (Nat.lcm_pos (r 1).pos (r 2).pos)

/-- Each coordinate denominator `(r i).den` divides `ratOpenSimplex3Denom r`. -/
theorem den_dvd_ratOpenSimplex3Denom (r : Fin 3 → ℚ) (i : Fin 3) :
    (r i).den ∣ ratOpenSimplex3Denom r := by
  fin_cases i
  · exact Nat.dvd_lcm_left _ _
  · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
  · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)

/-- For a strictly positive rational triple `r`, `ratOpenSimplex3Num r i / ratOpenSimplex3Denom r`
recovers `r i`. -/
theorem ratOpenSimplex3Num_div_denom {r : Fin 3 → ℚ} (hr_pos : ∀ i, 0 < r i) (i : Fin 3) :
    (ratOpenSimplex3Num r i : ℚ) / (ratOpenSimplex3Denom r : ℚ) = r i := by
  have hd_pos : (0 : ℚ) < (ratOpenSimplex3Denom r : ℚ) :=
    Nat.cast_pos.mpr (ratOpenSimplex3Denom_pos r)
  have hden_pos : (0 : ℚ) < ((r i).den : ℚ) := Nat.cast_pos.mpr (r i).pos
  have hnum_pos : 0 < (r i).num := Rat.num_pos.mpr (hr_pos i)
  have hmul : (r i).den * (ratOpenSimplex3Denom r / (r i).den) = ratOpenSimplex3Denom r :=
    Nat.mul_div_cancel' (den_dvd_ratOpenSimplex3Denom r i)
  have hcast : ((r i).num.toNat : ℚ) = ((r i).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
  rw [ratOpenSimplex3Num, Nat.cast_mul, hcast]
  conv_rhs => rw [← Rat.num_div_den (r i)]
  have hmul_q : ((r i).den : ℚ) * ((ratOpenSimplex3Denom r / (r i).den : ℕ) : ℚ) =
      (ratOpenSimplex3Denom r : ℚ) := by exact_mod_cast hmul
  rw [div_eq_div_iff hd_pos.ne' hden_pos.ne']
  calc ((r i).num : ℚ) * ((ratOpenSimplex3Denom r / (r i).den : ℕ) : ℚ) * ((r i).den : ℚ)
      = ((r i).num : ℚ) *
          (((r i).den : ℚ) * ((ratOpenSimplex3Denom r / (r i).den : ℕ) : ℚ)) := by ring
    _ = ((r i).num : ℚ) * (ratOpenSimplex3Denom r : ℚ) := by rw [hmul_q]

/-- Each scaled numerator `ratOpenSimplex3Num r i` is strictly positive when `∀ i, 0 < r i`. -/
theorem ratOpenSimplex3Num_pos {r : Fin 3 → ℚ} (hr_pos : ∀ i, 0 < r i) (i : Fin 3) :
    0 < ratOpenSimplex3Num r i := by
  have h1 : 0 < (r i).num.toNat := by
    have := Rat.num_pos.mpr (hr_pos i); omega
  have h2 : 0 < ratOpenSimplex3Denom r / (r i).den :=
    Nat.div_pos (Nat.le_of_dvd (ratOpenSimplex3Denom_pos r) (den_dvd_ratOpenSimplex3Denom r i))
      (r i).pos
  exact Nat.mul_pos h1 h2

/-- When `r` lies in the open rational probability simplex, the three scaled numerators sum to
`ratOpenSimplex3Denom r`. -/
theorem ratOpenSimplex3Num_sum {r : Fin 3 → ℚ} (hr_pos : ∀ i, 0 < r i)
    (hr_sum : r 0 + r 1 + r 2 = 1) :
    ratOpenSimplex3Num r 0 + ratOpenSimplex3Num r 1 + ratOpenSimplex3Num r 2 =
      ratOpenSimplex3Denom r := by
  have hd_ne : (ratOpenSimplex3Denom r : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ratOpenSimplex3Denom_pos r).ne'
  have hq : ((ratOpenSimplex3Num r 0 + ratOpenSimplex3Num r 1 + ratOpenSimplex3Num r 2 : ℕ) : ℚ) /
      (ratOpenSimplex3Denom r : ℚ) = 1 := by
    push_cast
    rw [add_div, add_div, ratOpenSimplex3Num_div_denom hr_pos 0,
      ratOpenSimplex3Num_div_denom hr_pos 1, ratOpenSimplex3Num_div_denom hr_pos 2, hr_sum]
  have hq' : ((ratOpenSimplex3Num r 0 + ratOpenSimplex3Num r 1 + ratOpenSimplex3Num r 2 : ℕ) : ℚ) =
      (ratOpenSimplex3Denom r : ℚ) := by
    rwa [div_eq_one_iff_eq hd_ne] at hq
  exact_mod_cast hq'

/-- For a rational triple in the open probability simplex, the three scaled numerators are jointly
coprime (`gcd = 1`). -/
theorem ratOpenSimplex3Num_gcd_eq_one {r : Fin 3 → ℚ} (hr_pos : ∀ i, 0 < r i)
    (hr_sum : r 0 + r 1 + r 2 = 1) :
    Nat.gcd (ratOpenSimplex3Num r 0)
      (Nat.gcd (ratOpenSimplex3Num r 1) (ratOpenSimplex3Num r 2)) = 1 := by
  set g := Nat.gcd (ratOpenSimplex3Num r 0)
    (Nat.gcd (ratOpenSimplex3Num r 1) (ratOpenSimplex3Num r 2))
  by_contra hne1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (ratOpenSimplex3Num_pos hr_pos 0)
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
  have hp_dvd_num : ∀ i : Fin 3, p ∣ ratOpenSimplex3Num r i := fun i ↦ by
    fin_cases i
    · exact hpg.trans (Nat.gcd_dvd_left _ _)
    · exact hpg.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    · exact hpg.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hp_dvd_d : p ∣ ratOpenSimplex3Denom r := by
    rw [← ratOpenSimplex3Num_sum hr_pos hr_sum]
    exact Nat.dvd_add (Nat.dvd_add (hp_dvd_num 0) (hp_dvd_num 1)) (hp_dvd_num 2)
  have hp_dvd_q : ∀ i : Fin 3, p ∣ ratOpenSimplex3Denom r / (r i).den := fun i ↦ by
    have hdvd := hp_dvd_num i
    rw [ratOpenSimplex3Num] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hna : (r i).num.toNat = (r i).num.natAbs := by
        have := Rat.num_pos.mpr (hr_pos i); omega
      rw [hna] at h1
      have hnot_den : ¬ p ∣ (r i).den := fun hden ↦ by
        have h1' : p ∣ Nat.gcd (r i).num.natAbs (r i).den := Nat.dvd_gcd h1 hden
        rw [(r i).reduced] at h1'
        exact hp.not_dvd_one h1'
      have hprod : p ∣ (r i).den * (ratOpenSimplex3Denom r / (r i).den) := by
        rwa [Nat.mul_div_cancel' (den_dvd_ratOpenSimplex3Denom r i)]
      exact (hp.dvd_mul.mp hprod).resolve_left hnot_den
    · exact h2
  have hden_dvd_dp : ∀ i : Fin 3, (r i).den ∣ ratOpenSimplex3Denom r / p := fun i ↦ by
    obtain ⟨k, hk⟩ := hp_dvd_q i
    refine ⟨k, ?_⟩
    have hmul : (r i).den * (p * k) = ratOpenSimplex3Denom r := by
      rw [← hk, Nat.mul_div_cancel' (den_dvd_ratOpenSimplex3Denom r i)]
    have h1 : p * ((r i).den * k) = p * (ratOpenSimplex3Denom r / p) := by
      rw [Nat.mul_div_cancel' hp_dvd_d]; linarith
    exact (Nat.mul_left_cancel hp.pos h1).symm
  have hlcm_dvd : ratOpenSimplex3Denom r ∣ ratOpenSimplex3Denom r / p :=
    Nat.lcm_dvd (hden_dvd_dp 0) (Nat.lcm_dvd (hden_dvd_dp 1) (hden_dvd_dp 2))
  have hdp_pos : 0 < ratOpenSimplex3Denom r / p :=
    Nat.div_pos (Nat.le_of_dvd (ratOpenSimplex3Denom_pos r) hp_dvd_d) hp.pos
  have hle : ratOpenSimplex3Denom r ≤ ratOpenSimplex3Denom r / p :=
    Nat.le_of_dvd hdp_pos hlcm_dvd
  have hlt : ratOpenSimplex3Denom r / p < ratOpenSimplex3Denom r :=
    Nat.div_lt_self (ratOpenSimplex3Denom_pos r) hp.one_lt
  omega

/-- Uniform-step subdivisions of `(tetrahedralRibbonGraph, ratTetrahedralWeight r)` are precisely
positive integer multiples `t * ratOpenSimplex3Num r` on the three opposite-edge classes. -/
theorem isUniformSubdivision_tetrahedral_iff {r : Fin 3 → ℚ} (hr_pos : ∀ i, 0 < r i)
    (hr_sum : r 0 + r 1 + r 2 = 1) (k : tetrahedralRibbonGraph.Edge → ℕ) :
    tetrahedralRibbonGraph.IsUniformSubdivision (ratTetrahedralWeight r) k ↔
      ∃ t : ℕ, 0 < t ∧ ∀ d : Fin 12,
        k (tetrahedralRibbonGraph.edgeOf d) =
          t * ratOpenSimplex3Num r (tetrahedralDartClass d) := by
  rw [tetrahedralRibbonGraph.isUniformSubdivision_iff]
  have hvec : ∀ i : Fin 3,
      ![((r 0 : ℚ) : ℝ), ((r 1 : ℚ) : ℝ), ((r 2 : ℚ) : ℝ)] i = (r i : ℝ) := fun i ↦ by
    fin_cases i <;> rfl
  constructor
  · rintro ⟨hk_pos, δ, hδ_pos, hlen⟩
    have hstep : ∀ d : Fin 12,
        (k (tetrahedralRibbonGraph.edgeOf d) : ℝ) * δ =
          (r (tetrahedralDartClass d) : ℝ) := fun d ↦ by
      have h := hlen (tetrahedralRibbonGraph.edgeOf d)
      rw [ratTetrahedralWeight, tetrahedralWeight_edgeOf, hvec] at h; exact h.symm
    set k0 := k (tetrahedralRibbonGraph.edgeOf (0 : Fin 12))
    set k1 := k (tetrahedralRibbonGraph.edgeOf (1 : Fin 12))
    set k2 := k (tetrahedralRibbonGraph.edgeOf (2 : Fin 12))
    have hk_eq : ∀ d : Fin 12,
        k (tetrahedralRibbonGraph.edgeOf d) = ![k0, k1, k2] (tetrahedralDartClass d) := by
      intro d
      have hd := hstep d
      have h0 : ((k0 : ℕ) : ℝ) * δ = (r 0 : ℝ) := by simpa using hstep 0
      have h1 : ((k1 : ℕ) : ℝ) * δ = (r 1 : ℝ) := by simpa using hstep 1
      have h2 : ((k2 : ℕ) : ℝ) * δ = (r 2 : ℝ) := by simpa using hstep 2
      generalize hc : tetrahedralDartClass d = c
      rw [hc] at hd
      fin_cases c
      · exact_mod_cast mul_right_cancel₀ hδ_pos.ne' (hd.trans h0.symm)
      · exact_mod_cast mul_right_cancel₀ hδ_pos.ne' (hd.trans h1.symm)
      · exact_mod_cast mul_right_cancel₀ hδ_pos.ne' (hd.trans h2.symm)
    have hsum_k_mul : ((k0 + k1 + k2 : ℕ) : ℝ) * δ = 1 := by
      push_cast
      rw [add_mul, add_mul, hstep 0, hstep 1, hstep 2]
      exact_mod_cast hr_sum
    have hsum_pos_r : (0 : ℝ) < ((k0 + k1 + k2 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := hk_pos (tetrahedralRibbonGraph.edgeOf (0 : Fin 12)); omega)
    have hδ_eq : δ = 1 / ((k0 + k1 + k2 : ℕ) : ℝ) := by
      field_simp [hsum_pos_r.ne']; linarith
    have hrat_eq : ∀ i : Fin 3,
        (![k0, k1, k2] i : ℚ) * (ratOpenSimplex3Denom r : ℚ) =
          ((k0 + k1 + k2 : ℕ) : ℚ) * (ratOpenSimplex3Num r i : ℚ) := fun i ↦ by
      have hi_r : (![k0, k1, k2] i : ℝ) * δ = (r i : ℝ) := by
        fin_cases i
        · exact hstep 0
        · exact hstep 1
        · exact hstep 2
      rw [hδ_eq] at hi_r
      have h1 : (![k0, k1, k2] i : ℝ) = ((k0 + k1 + k2 : ℕ) : ℝ) * (r i : ℝ) := by
        field_simp [hsum_pos_r.ne'] at hi_r; linarith
      have hq : (![k0, k1, k2] i : ℚ) = ((k0 + k1 + k2 : ℕ) : ℚ) * r i := by exact_mod_cast h1
      rw [← ratOpenSimplex3Num_div_denom hr_pos i] at hq
      have hd_ne : (ratOpenSimplex3Denom r : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ratOpenSimplex3Denom_pos r).ne'
      field_simp [hd_ne] at hq; linarith
    have hnat_eq : ∀ i : Fin 3,
        ![k0, k1, k2] i * ratOpenSimplex3Denom r =
          (k0 + k1 + k2) * ratOpenSimplex3Num r i := fun i ↦ by exact_mod_cast hrat_eq i
    have hd_dvd_sum : ratOpenSimplex3Denom r ∣ (k0 + k1 + k2) := by
      have h0 : ratOpenSimplex3Denom r ∣ (k0 + k1 + k2) * ratOpenSimplex3Num r 0 :=
        ⟨k0, by have := hnat_eq 0; simp only [Matrix.cons_val_zero] at this; linarith⟩
      have h1 : ratOpenSimplex3Denom r ∣ (k0 + k1 + k2) * ratOpenSimplex3Num r 1 :=
        ⟨k1, by have := hnat_eq 1; simp at this; linarith⟩
      have h2 : ratOpenSimplex3Denom r ∣ (k0 + k1 + k2) * ratOpenSimplex3Num r 2 :=
        ⟨k2, by have := hnat_eq 2; simp at this; linarith⟩
      have hgcd : ratOpenSimplex3Denom r ∣
          Nat.gcd ((k0 + k1 + k2) * ratOpenSimplex3Num r 0)
            (Nat.gcd ((k0 + k1 + k2) * ratOpenSimplex3Num r 1)
              ((k0 + k1 + k2) * ratOpenSimplex3Num r 2)) :=
        Nat.dvd_gcd h0 (Nat.dvd_gcd h1 h2)
      rw [Nat.gcd_mul_left, Nat.gcd_mul_left, ratOpenSimplex3Num_gcd_eq_one hr_pos hr_sum,
        mul_one] at hgcd
      exact hgcd
    obtain ⟨t, ht_eq⟩ := hd_dvd_sum
    have ht_pos : 0 < t := by
      have hk0_pos := hk_pos (tetrahedralRibbonGraph.edgeOf (0 : Fin 12))
      by_contra h0; have : t = 0 := by omega
      rw [this, mul_zero] at ht_eq; omega
    refine ⟨t, ht_pos, fun d ↦ ?_⟩
    rw [hk_eq d]
    have hi := hnat_eq (tetrahedralDartClass d)
    rw [ht_eq] at hi
    exact Nat.mul_right_cancel (ratOpenSimplex3Denom_pos r)
      (by linarith : ![k0, k1, k2] (tetrahedralDartClass d) * ratOpenSimplex3Denom r =
        t * ratOpenSimplex3Num r (tetrahedralDartClass d) * ratOpenSimplex3Denom r)
  · rintro ⟨t, ht_pos, hk_eq⟩
    have htd_pos : (0 : ℝ) < ((t * ratOpenSimplex3Denom r : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos ht_pos (ratOpenSimplex3Denom_pos r))
    refine ⟨fun e ↦ ?_, 1 / ((t * ratOpenSimplex3Denom r : ℕ) : ℝ), div_pos one_pos htd_pos,
      fun e ↦ ?_⟩
    · obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.edgeOf_surjective e
      rw [hk_eq d]; exact Nat.mul_pos ht_pos (ratOpenSimplex3Num_pos hr_pos _)
    · obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.edgeOf_surjective e
      let d' : Fin 12 := d
      have hqR : ((ratOpenSimplex3Num r (tetrahedralDartClass d') : ℕ) : ℝ) /
          (ratOpenSimplex3Denom r : ℝ) = (r (tetrahedralDartClass d') : ℝ) := by
        have hq := congrArg ((↑) : ℚ → ℝ)
          (ratOpenSimplex3Num_div_denom hr_pos (tetrahedralDartClass d'))
        simpa using hq
      change tetrahedralWeight (r 0 : ℝ) (r 1 : ℝ) (r 2 : ℝ) (tetrahedralRibbonGraph.edgeOf d') =
        ((k (tetrahedralRibbonGraph.edgeOf d') : ℕ) : ℝ) *
          (1 / ((t * ratOpenSimplex3Denom r : ℕ) : ℝ))
      rw [hk_eq d', tetrahedralWeight_edgeOf, hvec, ← hqR]
      push_cast
      have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
      have hd_ne : (ratOpenSimplex3Denom r : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ratOpenSimplex3Denom_pos r).ne'
      field_simp [ht_ne, hd_ne]

/-- An opposite-edge-symmetric subdivision of `tetrahedralRibbonGraph` with class multiplicities
`m : Fin 3 → ℕ` is bipartite if and only if `m 0 + m 1 + m 2` is even. -/
theorem isBipartite_subdivide_tetrahedral_iff (k : tetrahedralRibbonGraph.Edge → ℕ)
    (hk : ∀ e, 0 < k e) (m : Fin 3 → ℕ)
    (hm : ∀ d : Fin 12, k (tetrahedralRibbonGraph.edgeOf d) = m (tetrahedralDartClass d)) :
    PaperLib.RibbonGraph.IsBipartite (tetrahedralRibbonGraph.subdivide k hk) ↔
      Even (m 0 + m 1 + m 2) := by
  rw [tetrahedralRibbonGraph.isBipartite_subdivide_iff k hk]
  have hv10 : tetrahedralRibbonGraph.vertexOf (1 : Fin 12) =
      tetrahedralRibbonGraph.vertexOf (0 : Fin 12) :=
    tetrahedralRibbonGraph.vertexOf_rot (0 : Fin 12)
  have hv53 : tetrahedralRibbonGraph.vertexOf (5 : Fin 12) =
      tetrahedralRibbonGraph.vertexOf (3 : Fin 12) :=
    (tetrahedralRibbonGraph.vertexOf_rot (4 : Fin 12)).trans
      (tetrahedralRibbonGraph.vertexOf_rot (3 : Fin 12))
  have hv76 : tetrahedralRibbonGraph.vertexOf (7 : Fin 12) =
      tetrahedralRibbonGraph.vertexOf (6 : Fin 12) :=
    tetrahedralRibbonGraph.vertexOf_rot (6 : Fin 12)
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc (0 : Fin 12)
    have h1 := hc (1 : Fin 12)
    have h5 := hc (5 : Fin 12)
    rw [hm 0] at h0; rw [hm 1] at h1; rw [hm 5] at h5
    have he0 : tetrahedralRibbonGraph.edgeRev (0 : Fin 12) = (3 : Fin 12) := rfl
    have he1 : tetrahedralRibbonGraph.edgeRev (1 : Fin 12) = (6 : Fin 12) := rfl
    have he5 : tetrahedralRibbonGraph.edgeRev (5 : Fin 12) = (7 : Fin 12) := rfl
    rw [he0] at h0; rw [he1] at h1; rw [he5] at h5
    rw [hv10] at h1; rw [hv76, hv53] at h5
    change (c (tetrahedralRibbonGraph.vertexOf (3 : Fin 12)) !=
      c (tetrahedralRibbonGraph.vertexOf (0 : Fin 12))) = (m 0 % 2 == 1) at h0
    change (c (tetrahedralRibbonGraph.vertexOf (6 : Fin 12)) !=
      c (tetrahedralRibbonGraph.vertexOf (0 : Fin 12))) = (m 1 % 2 == 1) at h1
    change (c (tetrahedralRibbonGraph.vertexOf (6 : Fin 12)) !=
      c (tetrahedralRibbonGraph.vertexOf (3 : Fin 12))) = (m 2 % 2 == 1) at h5
    rw [Nat.even_iff]
    cases hc0 : c (tetrahedralRibbonGraph.vertexOf (0 : Fin 12)) <;>
      cases hc3 : c (tetrahedralRibbonGraph.vertexOf (3 : Fin 12)) <;>
      cases hc6 : c (tetrahedralRibbonGraph.vertexOf (6 : Fin 12)) <;>
      simp only [hc0, hc3, hc6] at h0 h1 h5 <;>
      rcases Nat.mod_two_eq_zero_or_one (m 0) with hm0 | hm0 <;>
      rcases Nat.mod_two_eq_zero_or_one (m 1) with hm1 | hm1 <;>
      rcases Nat.mod_two_eq_zero_or_one (m 2) with hm2 | hm2 <;>
      simp [hm0, hm1, hm2] at h0 h1 h5 <;> omega
  · intro heven
    rw [Nat.even_iff] at heven
    let vcls : Fin 12 → Fin 4 := fun d ↦
      if d.1 < 3 then 0 else if d.1 < 6 then 1 else if d.1 < 9 then 2 else 3
    have hvcls_step : ∀ z : tetrahedralRibbonGraph.D,
        vcls (tetrahedralRibbonGraph.rot z) = vcls z := fun z ↦ by
      fin_cases z <;> rfl
    have hvcls_rot : ∀ x y : tetrahedralRibbonGraph.D, tetrahedralRibbonGraph.rot.SameCycle x y →
        vcls x = vcls y := by
      rintro x y ⟨n, rfl⟩
      induction n generalizing x with
      | zero => rfl
      | succ k ih =>
        rw [zpow_add_one, Equiv.Perm.mul_apply]
        exact (hvcls_step x).symm.trans (ih (tetrahedralRibbonGraph.rot x))
      | pred k ih =>
        rw [zpow_sub_one, Equiv.Perm.mul_apply]
        have hr : tetrahedralRibbonGraph.rot (tetrahedralRibbonGraph.rot⁻¹ x) = x := by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        have hstep := hvcls_step (tetrahedralRibbonGraph.rot⁻¹ x)
        rw [hr] at hstep
        exact hstep.trans (ih (tetrahedralRibbonGraph.rot⁻¹ x))
    let colorOf (b0 b1 b2 b3 : Bool) : tetrahedralRibbonGraph.Vertex → Bool :=
      Quotient.lift (fun d : tetrahedralRibbonGraph.D ↦ ![b0, b1, b2, b3] (vcls d)) fun x y hxy ↦
        congrArg _ (hvcls_rot x y hxy)
    have hcheck : ∀ (b0 b1 b2 b3 : Bool),
        (∀ d : Fin 12,
          (![b0, b1, b2, b3] (vcls (tetrahedralRibbonGraph.edgeRev d)) !=
            ![b0, b1, b2, b3] (vcls d)) = (m (tetrahedralDartClass d) % 2 == 1)) →
        ∃ c : tetrahedralRibbonGraph.Vertex → Bool, ∀ d : tetrahedralRibbonGraph.D,
          (c (tetrahedralRibbonGraph.vertexOf (tetrahedralRibbonGraph.edgeRev d)) !=
            c (tetrahedralRibbonGraph.vertexOf d)) =
            (k (tetrahedralRibbonGraph.edgeOf d) % 2 == 1) :=
      fun b0 b1 b2 b3 h ↦ ⟨colorOf b0 b1 b2 b3, fun d ↦ by rw [hm d]; exact h d⟩
    have hmod : ∀ d : Fin 12,
        m (tetrahedralDartClass d) % 2 =
          ![m 0 % 2, m 1 % 2, m 2 % 2] (tetrahedralDartClass d) := fun d ↦ by
      generalize tetrahedralDartClass d = c; fin_cases c <;> rfl
    rcases Nat.mod_two_eq_zero_or_one (m 0) with hm0 | hm0 <;>
      rcases Nat.mod_two_eq_zero_or_one (m 1) with hm1 | hm1 <;>
      rcases Nat.mod_two_eq_zero_or_one (m 2) with hm2 | hm2
    · exact hcheck false false false false fun d ↦ by rw [hmod, hm0, hm1, hm2]; revert d; decide
    · omega
    · omega
    · exact hcheck false false true true fun d ↦ by rw [hmod, hm0, hm1, hm2]; revert d; decide
    · omega
    · exact hcheck false true false true fun d ↦ by rw [hmod, hm0, hm1, hm2]; revert d; decide
    · exact hcheck false true true false fun d ↦ by rw [hmod, hm0, hm1, hm2]; revert d; decide
    · omega

/-- Edge count of an opposite-edge-symmetric subdivision of `tetrahedralRibbonGraph` with class
multiplicities `m : Fin 3 → ℕ` equals `2 * (m 0 + m 1 + m 2)`. -/
theorem edgeCount_subdivide_tetrahedral_of_class (k : tetrahedralRibbonGraph.Edge → ℕ)
    (hk : ∀ e, 0 < k e) (m : Fin 3 → ℕ)
    (hm : ∀ d : Fin 12, k (tetrahedralRibbonGraph.edgeOf d) = m (tetrahedralDartClass d)) :
    (tetrahedralRibbonGraph.subdivide k hk).edgeCount = 2 * (m 0 + m 1 + m 2) := by
  rw [tetrahedralRibbonGraph.edgeCount_subdivide k hk]
  have hsix : (Finset.univ : Finset tetrahedralRibbonGraph.Edge) =
      {tetrahedralRibbonGraph.edgeOf (0 : Fin 12), tetrahedralRibbonGraph.edgeOf (1 : Fin 12),
       tetrahedralRibbonGraph.edgeOf (2 : Fin 12), tetrahedralRibbonGraph.edgeOf (4 : Fin 12),
       tetrahedralRibbonGraph.edgeOf (5 : Fin 12), tetrahedralRibbonGraph.edgeOf (8 : Fin 12)} := by
    ext e
    obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.edgeOf_surjective e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    fin_cases d
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (tetrahedralRibbonGraph.edgeOf_edgeRev (0 : Fin 12))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inl (tetrahedralRibbonGraph.edgeOf_edgeRev (1 : Fin 12)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (tetrahedralRibbonGraph.edgeOf_edgeRev (5 : Fin 12))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inr (Or.inl (tetrahedralRibbonGraph.edgeOf_edgeRev (2 : Fin 12))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (tetrahedralRibbonGraph.edgeOf_edgeRev (8 : Fin 12))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (tetrahedralRibbonGraph.edgeOf_edgeRev (4 : Fin 12)))))
  let α12 : Equiv.Perm (Fin 12) := tetrahedralRibbonGraph.edgeRev
  have hne : ∀ a b : Fin 12, a ≠ b → a ≠ α12 b →
      tetrahedralRibbonGraph.edgeOf a ≠ tetrahedralRibbonGraph.edgeOf b :=
    fun a b h1 h2 heq ↦ (tetrahedralRibbonGraph.edgeOf_eq_edgeOf_iff.mp heq).elim h1 h2
  have h0_nm : tetrahedralRibbonGraph.edgeOf (0 : Fin 12) ∉
      ({tetrahedralRibbonGraph.edgeOf (1 : Fin 12), tetrahedralRibbonGraph.edgeOf (2 : Fin 12),
        tetrahedralRibbonGraph.edgeOf (4 : Fin 12), tetrahedralRibbonGraph.edgeOf (5 : Fin 12),
        tetrahedralRibbonGraph.edgeOf (8 : Fin 12)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 0 1 (by decide) (by decide), hne 0 2 (by decide) (by decide),
      hne 0 4 (by decide) (by decide), hne 0 5 (by decide) (by decide),
      hne 0 8 (by decide) (by decide)⟩
  have h1_nm : tetrahedralRibbonGraph.edgeOf (1 : Fin 12) ∉
      ({tetrahedralRibbonGraph.edgeOf (2 : Fin 12), tetrahedralRibbonGraph.edgeOf (4 : Fin 12),
        tetrahedralRibbonGraph.edgeOf (5 : Fin 12), tetrahedralRibbonGraph.edgeOf (8 : Fin 12)} :
        Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 1 2 (by decide) (by decide), hne 1 4 (by decide) (by decide),
      hne 1 5 (by decide) (by decide), hne 1 8 (by decide) (by decide)⟩
  have h2_nm : tetrahedralRibbonGraph.edgeOf (2 : Fin 12) ∉
      ({tetrahedralRibbonGraph.edgeOf (4 : Fin 12), tetrahedralRibbonGraph.edgeOf (5 : Fin 12),
        tetrahedralRibbonGraph.edgeOf (8 : Fin 12)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 2 4 (by decide) (by decide), hne 2 5 (by decide) (by decide),
      hne 2 8 (by decide) (by decide)⟩
  have h4_nm : tetrahedralRibbonGraph.edgeOf (4 : Fin 12) ∉
      ({tetrahedralRibbonGraph.edgeOf (5 : Fin 12), tetrahedralRibbonGraph.edgeOf (8 : Fin 12)} :
        Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 4 5 (by decide) (by decide), hne 4 8 (by decide) (by decide)⟩
  rw [hsix, Finset.sum_insert h0_nm, Finset.sum_insert h1_nm, Finset.sum_insert h2_nm,
    Finset.sum_insert h4_nm, Finset.sum_pair (hne 5 8 (by decide) (by decide)),
    hm 0, hm 1, hm 2, hm 4, hm 5, hm 8]
  simp only [tetrahedralDartClass_0, tetrahedralDartClass_1, tetrahedralDartClass_2,
    tetrahedralDartClass_4, tetrahedralDartClass_5, tetrahedralDartClass_8]; ring

/-- **Sharp lower bound (`2d` vs `4d`)**: any bipartite uniform-step subdivision of
`(tetrahedralRibbonGraph, ratTetrahedralWeight r)` has at least `2 * d` edges when `2 ∣ d`, and at
least `4 * d` edges when `¬ 2 ∣ d`, where `d = ratOpenSimplex3Denom r`. -/
theorem min_edges_le_of_bipartite_uniformSubdivision {r : Fin 3 → ℚ} (hr_pos : ∀ i, 0 < r i)
    (hr_sum : r 0 + r 1 + r 2 = 1) {k : tetrahedralRibbonGraph.Edge → ℕ}
    (hk : ∀ e, 0 < k e)
    (hu : tetrahedralRibbonGraph.IsUniformSubdivision (ratTetrahedralWeight r) k)
    (hbip : PaperLib.RibbonGraph.IsBipartite (tetrahedralRibbonGraph.subdivide k hk)) :
    (if Even (ratOpenSimplex3Denom r) then 2 * ratOpenSimplex3Denom r
      else 4 * ratOpenSimplex3Denom r) ≤ (tetrahedralRibbonGraph.subdivide k hk).edgeCount := by
  obtain ⟨t, ht_pos, hkt⟩ := (isUniformSubdivision_tetrahedral_iff hr_pos hr_sum k).mp hu
  have hec := edgeCount_subdivide_tetrahedral_of_class k hk (fun i ↦ t * ratOpenSimplex3Num r i) hkt
  have hsum : t * ratOpenSimplex3Num r 0 + t * ratOpenSimplex3Num r 1 +
      t * ratOpenSimplex3Num r 2 = t * ratOpenSimplex3Denom r := by
    rw [← mul_add, ← mul_add, ratOpenSimplex3Num_sum hr_pos hr_sum]
  rw [hsum] at hec
  have hev : Even (t * ratOpenSimplex3Denom r) := by
    rw [← hsum]
    exact (isBipartite_subdivide_tetrahedral_iff k hk
      (fun i ↦ t * ratOpenSimplex3Num r i) hkt).mp hbip
  rw [hec]
  split_ifs with hd_even
  · nlinarith
  · have ht_even : Even t := (Nat.even_mul.mp hev).resolve_right hd_even
    obtain ⟨s, hs⟩ := ht_even
    have hs_pos : 0 < s := by omega
    nlinarith

/-- **Parity realization criterion (`2d`)**: `(tetrahedralRibbonGraph, ratTetrahedralWeight r)`
admits a bipartite uniform-step subdivision of `2 * d` edges if and only if `Even d`. -/
theorem exists_bipartite_uniformSubdivision_edges_eq_two_mul_iff {r : Fin 3 → ℚ}
    (hr_pos : ∀ i, 0 < r i) (hr_sum : r 0 + r 1 + r 2 = 1) :
    (∃ (k : tetrahedralRibbonGraph.Edge → ℕ) (hk : ∀ e, 0 < k e),
        tetrahedralRibbonGraph.IsUniformSubdivision (ratTetrahedralWeight r) k ∧
        PaperLib.RibbonGraph.IsBipartite (tetrahedralRibbonGraph.subdivide k hk) ∧
        (tetrahedralRibbonGraph.subdivide k hk).edgeCount = 2 * ratOpenSimplex3Denom r) ↔
      Even (ratOpenSimplex3Denom r) := by
  constructor
  · rintro ⟨k, hk, hu, hbip, hec⟩
    have hlb := min_edges_le_of_bipartite_uniformSubdivision hr_pos hr_sum hk hu hbip
    by_contra hodd
    simp only [hodd, ↓reduceIte] at hlb
    have hd_pos := ratOpenSimplex3Denom_pos r
    omega
  · intro hd_even
    let α12 : Equiv.Perm (Fin 12) := tetrahedralRibbonGraph.edgeRev
    have hcl : ∀ z : Fin 12, tetrahedralDartClass (α12 z) = tetrahedralDartClass z := by decide
    let k : tetrahedralRibbonGraph.Edge → ℕ :=
      Quotient.lift (fun d : Fin 12 ↦ ratOpenSimplex3Num r (tetrahedralDartClass d))
        fun x y hxy ↦ by
          rcases tetrahedralRibbonGraph.edgeOf_eq_edgeOf_iff.mp (Quotient.sound hxy) with rfl | h
          · rfl
          · let x' : Fin 12 := x; let y' : Fin 12 := y
            have h' : x' = α12 y' := h
            change ratOpenSimplex3Num r (tetrahedralDartClass x') =
              ratOpenSimplex3Num r (tetrahedralDartClass y')
            rw [h', hcl]
    have hk : ∀ e, 0 < k e := fun e ↦ by
      obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.edgeOf_surjective e
      exact ratOpenSimplex3Num_pos hr_pos _
    have hm : ∀ d : Fin 12,
        k (tetrahedralRibbonGraph.edgeOf d) = 1 * ratOpenSimplex3Num r (tetrahedralDartClass d) :=
      fun d ↦ by change ratOpenSimplex3Num r (tetrahedralDartClass d) = 1 * _; ring
    refine ⟨k, hk, (isUniformSubdivision_tetrahedral_iff hr_pos hr_sum k).mpr ⟨1, Nat.one_pos, hm⟩,
      (isBipartite_subdivide_tetrahedral_iff k hk (fun i ↦ ratOpenSimplex3Num r i)
        (fun d ↦ by simpa using hm d)).mpr
        (by rwa [ratOpenSimplex3Num_sum hr_pos hr_sum]),
      by rw [edgeCount_subdivide_tetrahedral_of_class k hk (fun i ↦ ratOpenSimplex3Num r i)
          (fun d ↦ by simpa using hm d),
          ratOpenSimplex3Num_sum hr_pos hr_sum]⟩

/-- **Unconditional `4d` realization**: `(tetrahedralRibbonGraph, ratTetrahedralWeight r)` always
admits a bipartite uniform-step subdivision of `4 * d` edges. -/
theorem exists_bipartite_uniformSubdivision_edges_eq_four_mul {r : Fin 3 → ℚ}
    (hr_pos : ∀ i, 0 < r i) (hr_sum : r 0 + r 1 + r 2 = 1) :
    ∃ (k : tetrahedralRibbonGraph.Edge → ℕ) (hk : ∀ e, 0 < k e),
      tetrahedralRibbonGraph.IsUniformSubdivision (ratTetrahedralWeight r) k ∧
      PaperLib.RibbonGraph.IsBipartite (tetrahedralRibbonGraph.subdivide k hk) ∧
      (tetrahedralRibbonGraph.subdivide k hk).edgeCount = 4 * ratOpenSimplex3Denom r := by
  let α12 : Equiv.Perm (Fin 12) := tetrahedralRibbonGraph.edgeRev
  have hcl : ∀ z : Fin 12, tetrahedralDartClass (α12 z) = tetrahedralDartClass z := by decide
  let k : tetrahedralRibbonGraph.Edge → ℕ :=
    Quotient.lift (fun d : Fin 12 ↦ 2 * ratOpenSimplex3Num r (tetrahedralDartClass d))
      fun x y hxy ↦ by
        rcases tetrahedralRibbonGraph.edgeOf_eq_edgeOf_iff.mp (Quotient.sound hxy) with rfl | h
        · rfl
        · let x' : Fin 12 := x; let y' : Fin 12 := y
          have h' : x' = α12 y' := h
          change 2 * ratOpenSimplex3Num r (tetrahedralDartClass x') =
            2 * ratOpenSimplex3Num r (tetrahedralDartClass y')
          rw [h', hcl]
  have hk : ∀ e, 0 < k e := fun e ↦ by
    obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.edgeOf_surjective e
    exact Nat.mul_pos (by norm_num) (ratOpenSimplex3Num_pos hr_pos _)
  have hm : ∀ d : Fin 12,
      k (tetrahedralRibbonGraph.edgeOf d) = 2 * ratOpenSimplex3Num r (tetrahedralDartClass d) :=
    fun _ ↦ rfl
  have hsum : 2 * ratOpenSimplex3Num r 0 + 2 * ratOpenSimplex3Num r 1 +
      2 * ratOpenSimplex3Num r 2 = 2 * ratOpenSimplex3Denom r := by
    rw [← mul_add, ← mul_add, ratOpenSimplex3Num_sum hr_pos hr_sum]
  refine ⟨k, hk, (isUniformSubdivision_tetrahedral_iff hr_pos hr_sum k).mpr ⟨2, by norm_num, hm⟩,
    (isBipartite_subdivide_tetrahedral_iff k hk (fun i ↦ 2 * ratOpenSimplex3Num r i) hm).mpr
      (by rw [hsum]; exact even_two_mul _),
    by rw [edgeCount_subdivide_tetrahedral_of_class k hk (fun i ↦ 2 * ratOpenSimplex3Num r i) hm,
        hsum]; ring⟩

end RationalTetrahedralDichotomy

/-! ### 2. Klein four-group free involutions on subdivided tetrahedral bipartite ribbon graphs -/

namespace BipartiteRibbonGraph

/-- An automorphism `τ : Γ.Iso Γ` is a **free involution** when `τ.edge ∘ τ.edge = id` and
`τ.edge` has no fixed edge. -/
def IsFreeInvolution (Γ : BipartiteRibbonGraph.{0}) (τ : Γ.Iso Γ) : Prop :=
  (∀ e : Γ.E, τ.edge (τ.edge e) = e) ∧ ∀ e : Γ.E, τ.edge e ≠ e

/-- Definitional characterization of `BipartiteRibbonGraph.IsFreeInvolution`. -/
@[simp, grind =]
theorem isFreeInvolution_iff (Γ : BipartiteRibbonGraph.{0}) (τ : Γ.Iso Γ) :
    Γ.IsFreeInvolution τ ↔
      (∀ e : Γ.E, τ.edge (τ.edge e) = e) ∧ ∀ e : Γ.E, τ.edge e ≠ e := Iff.rfl

private def kleinInvolution : Fin 3 → tetrahedralRibbonGraph.Iso tetrahedralRibbonGraph
  | 0 =>
    { dart := (⟨fun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
                    | 6 => 11 | 7 => 9 | 8 => 10 | 9 => 7 | 10 => 8 | 11 => 6,
                fun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
                    | 6 => 11 | 7 => 9 | 8 => 10 | 9 => 7 | 10 => 8 | 11 => 6,
                by decide, by decide⟩ : Equiv.Perm (Fin 12))
      map_rot := fun x ↦ by fin_cases x <;> rfl
      map_edgeRev := fun x ↦ by fin_cases x <;> rfl }
  | 1 =>
    { dart := (⟨fun | 0 => 8 | 1 => 6 | 2 => 7 | 3 => 10 | 4 => 11 | 5 => 9
                    | 6 => 1 | 7 => 2 | 8 => 0 | 9 => 5 | 10 => 3 | 11 => 4,
                fun | 0 => 8 | 1 => 6 | 2 => 7 | 3 => 10 | 4 => 11 | 5 => 9
                    | 6 => 1 | 7 => 2 | 8 => 0 | 9 => 5 | 10 => 3 | 11 => 4,
                by decide, by decide⟩ : Equiv.Perm (Fin 12))
      map_rot := fun x ↦ by fin_cases x <;> rfl
      map_edgeRev := fun x ↦ by fin_cases x <;> rfl }
  | 2 =>
    { dart := (⟨fun | 0 => 10 | 1 => 11 | 2 => 9 | 3 => 8 | 4 => 6 | 5 => 7
                    | 6 => 4 | 7 => 5 | 8 => 3 | 9 => 2 | 10 => 0 | 11 => 1,
                fun | 0 => 10 | 1 => 11 | 2 => 9 | 3 => 8 | 4 => 6 | 5 => 7
                    | 6 => 4 | 7 => 5 | 8 => 3 | 9 => 2 | 10 => 0 | 11 => 1,
                by decide, by decide⟩ : Equiv.Perm (Fin 12))
      map_rot := fun x ↦ by fin_cases x <;> rfl
      map_edgeRev := fun x ↦ by fin_cases x <;> rfl }

private theorem kleinInvolution_invol (i : Fin 3) (d : Fin 12) :
    (kleinInvolution i).dart ((kleinInvolution i).dart d) = d := by
  fin_cases i <;> fin_cases d <;> rfl

private theorem kleinInvolution_class (i : Fin 3) (d : Fin 12) :
    tetrahedralDartClass ((kleinInvolution i).dart d) = tetrahedralDartClass d := by
  fin_cases i <;> fin_cases d <;> rfl

private theorem kleinInvolution_ne_self (i : Fin 3) (d : Fin 12) :
    (kleinInvolution i).dart d ≠ d := by
  let f : Fin 3 → Equiv.Perm (Fin 12) := fun j ↦ (kleinInvolution j).dart
  change f i d ≠ d
  fin_cases i <;> fin_cases d <;> decide

private def kleinBaseDart : Fin 3 → Fin 12
  | 0 => 0
  | 1 => 1
  | 2 => 2

private theorem endpoint_eq_of_semiconj_cycle {E V : Type*} (rot : Equiv.Perm E)
    (endp : E → V) (eFun : E → E) (hrot : Function.Semiconj eFun rot rot)
    (hend : ∀ e, endp (rot e) = endp e)
    (hcyc : ∀ v : V, rot.IsCycleOn {e : E | endp e = v})
    {e₁ e₂ : E} (h : endp e₁ = endp e₂) : endp (eFun e₁) = endp (eFun e₂) := by
  obtain ⟨n, hn⟩ := (hcyc (endp e₂)).2
    (show e₁ ∈ {e : E | endp e = endp e₂} by simpa using h)
    (show e₂ ∈ {e : E | endp e = endp e₂} by rfl)
  have hpow : ∀ (k : ℤ) (e : E), eFun ((rot ^ k) e) = (rot ^ k) (eFun e) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ _ ih =>
      intro e; rw [zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hrot]
    | pred _ ih =>
      intro e; rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; congr 1
      apply rot.injective
      rw [← hrot, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
        ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hmem : ∀ (k : ℤ) (e : E), endp ((rot ^ k) e) = endp e := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ _ ih => intro e; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hend]
    | pred _ ih =>
      intro e; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      rw [← hend (rot⁻¹ e), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have h1 : (rot ^ n) (eFun e₁) = eFun e₂ := by rw [← hpow, hn]
  rw [← h1, hmem]

private theorem exists_freeInvolution_of_colorPreserving_involution (Γ : BipartiteRibbonGraph.{0})
    (α : (PaperLib.RibbonGraph.ofBipartite Γ).Iso (PaperLib.RibbonGraph.ofBipartite Γ))
    (hα_color : ∀ x : (PaperLib.RibbonGraph.ofBipartite Γ).D, (α.dart x).1 = x.1)
    (hα_invol : ∀ x : (PaperLib.RibbonGraph.ofBipartite Γ).D, α.dart (α.dart x) = x)
    (hα_free : ∀ x : (PaperLib.RibbonGraph.ofBipartite Γ).D, α.dart x ≠ x) :
    ∃ τ : Γ.Iso Γ, Γ.IsFreeInvolution τ := by
  let eFun : Γ.E → Γ.E := fun e ↦ (α.dart (true, e)).2
  have he_true : ∀ e : Γ.E, α.dart (true, e) = (true, eFun e) := fun e ↦
    Prod.ext (hα_color (true, e)) rfl
  have he_false : ∀ e : Γ.E, α.dart (false, e) = (false, eFun e) := fun e ↦ by
    have h := α.map_edgeRev (true, e)
    change α.dart (false, e) =
      (PaperLib.RibbonGraph.ofBipartite Γ).edgeRev (α.dart (true, e)) at h
    rw [he_true e] at h; exact h
  have he_invol : ∀ e : Γ.E, eFun (eFun e) = e := fun e ↦ by
    have h1 : α.dart (α.dart (true, e)) = (true, e) := hα_invol (true, e)
    rw [he_true, he_true] at h1; exact congrArg Prod.snd h1
  have he_free : ∀ e : Γ.E, eFun e ≠ e := fun e h ↦
    hα_free (true, e) (by rw [he_true, h])
  have he_rotB : Function.Semiconj eFun Γ.rotB Γ.rotB := fun e ↦ by
    have h := α.map_rot (true, e)
    have hl : (PaperLib.RibbonGraph.ofBipartite Γ).rot (true, e) = (true, Γ.rotB e) := rfl
    have hr : (PaperLib.RibbonGraph.ofBipartite Γ).rot (true, eFun e) =
        (true, Γ.rotB (eFun e)) := rfl
    rw [hl, he_true e, hr, he_true (Γ.rotB e)] at h; exact congrArg Prod.snd h
  have he_rotW : Function.Semiconj eFun Γ.rotW Γ.rotW := fun e ↦ by
    have h := α.map_rot (false, e)
    have hl : (PaperLib.RibbonGraph.ofBipartite Γ).rot (false, e) = (false, Γ.rotW e) := rfl
    have hr : (PaperLib.RibbonGraph.ofBipartite Γ).rot (false, eFun e) =
        (false, Γ.rotW (eFun e)) := rfl
    rw [hl, he_false e, hr, he_false (Γ.rotW e)] at h; exact congrArg Prod.snd h
  have hblack_eq : ∀ e₁ e₂ : Γ.E, Γ.blackEnd e₁ = Γ.blackEnd e₂ →
      Γ.blackEnd (eFun e₁) = Γ.blackEnd (eFun e₂) := fun _ _ h ↦
    endpoint_eq_of_semiconj_cycle Γ.rotB Γ.blackEnd eFun he_rotB Γ.blackEnd_rotB Γ.isCycleOn_rotB h
  have hwhite_eq : ∀ e₁ e₂ : Γ.E, Γ.whiteEnd e₁ = Γ.whiteEnd e₂ →
      Γ.whiteEnd (eFun e₁) = Γ.whiteEnd (eFun e₂) := fun _ _ h ↦
    endpoint_eq_of_semiconj_cycle Γ.rotW Γ.whiteEnd eFun he_rotW Γ.whiteEnd_rotW Γ.isCycleOn_rotW h
  let bFun : Γ.B → Γ.B := fun b ↦ Γ.blackEnd (eFun (Γ.blackEnd_surjective b).choose)
  let wFun : Γ.W → Γ.W := fun w ↦ Γ.whiteEnd (eFun (Γ.whiteEnd_surjective w).choose)
  have hb_map : ∀ e : Γ.E, Γ.blackEnd (eFun e) = bFun (Γ.blackEnd e) := fun e ↦
    hblack_eq e _ (Γ.blackEnd_surjective (Γ.blackEnd e)).choose_spec.symm
  have hw_map : ∀ e : Γ.E, Γ.whiteEnd (eFun e) = wFun (Γ.whiteEnd e) := fun e ↦
    hwhite_eq e _ (Γ.whiteEnd_surjective (Γ.whiteEnd e)).choose_spec.symm
  have hb_invol : ∀ b : Γ.B, bFun (bFun b) = b := fun b ↦ by
    obtain ⟨e, rfl⟩ := Γ.blackEnd_surjective b; rw [← hb_map e, ← hb_map (eFun e), he_invol]
  have hw_invol : ∀ w : Γ.W, wFun (wFun w) = w := fun w ↦ by
    obtain ⟨e, rfl⟩ := Γ.whiteEnd_surjective w; rw [← hw_map e, ← hw_map (eFun e), he_invol]
  exact ⟨{ edge := ⟨eFun, eFun, he_invol, he_invol⟩
           black := ⟨bFun, bFun, hb_invol, hb_invol⟩
           white := ⟨wFun, wFun, hw_invol, hw_invol⟩
           map_blackEnd := hb_map
           map_whiteEnd := hw_map
           map_rotB := he_rotB
           map_rotW := he_rotW }, he_invol, he_free⟩

private theorem subDart_ext {M : RibbonGraph.{0}} {k : M.Edge → ℕ} {hk : ∀ e, 0 < k e}
    {x y : (M.subdivide k hk).D} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨d₁, ⟨j₁, hj₁⟩⟩
  rcases y with ⟨d₂, ⟨j₂, hj₂⟩⟩
  dsimp only at h1 h2
  subst h1; subst h2; rfl

private theorem colorPreserving_of_tetrahedral_subdivide {Γ : BipartiteRibbonGraph.{0}}
    {k : tetrahedralRibbonGraph.Edge → ℕ} (hk : ∀ e, 0 < k e) {m : Fin 3 → ℕ}
    (hm : ∀ d : Fin 12, k (tetrahedralRibbonGraph.edgeOf d) = m (tetrahedralDartClass d))
    (φ : (PaperLib.RibbonGraph.ofBipartite Γ).Iso (tetrahedralRibbonGraph.subdivide k hk))
    {i₀ : Fin 3} (hi₀_even : Even (m i₀))
    (hk_inv : ∀ e : tetrahedralRibbonGraph.Edge,
      k ((kleinInvolution i₀).edgeEquiv e) = k e)
    (x : (PaperLib.RibbonGraph.ofBipartite Γ).D) :
    ((φ.trans (((kleinInvolution i₀).liftSubdivide hk hk hk_inv).trans φ.symm)).dart x).1 =
      x.1 := by
  let S := tetrahedralRibbonGraph.subdivide k hk
  let σ : S.Iso S := (kleinInvolution i₀).liftSubdivide hk hk hk_inv
  have hσ_fst : ∀ y : S.D, (σ.dart y).1 = (kleinInvolution i₀).dart y.1 := fun y ↦
    (kleinInvolution i₀).liftSubdivide_dart_fst hk hk hk_inv y
  have hσ_snd : ∀ y : S.D, (σ.dart y).2.1 = y.2.1 := fun y ↦
    (kleinInvolution i₀).liftSubdivide_dart_snd_val hk hk hk_inv y
  let cG : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex → Bool :=
    Quotient.lift (fun x : (PaperLib.RibbonGraph.ofBipartite Γ).D ↦ x.1) fun x y hxy ↦ by
      obtain ⟨n, hn⟩ := hxy
      have hz : ∀ (r : ℤ) (z : (PaperLib.RibbonGraph.ofBipartite Γ).D),
          (((PaperLib.RibbonGraph.ofBipartite Γ).rot ^ r) z).1 = z.1 := fun r ↦ by
        induction r with
        | zero => intro _; rfl
        | succ _ ih =>
          intro z; rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
          rcases z with ⟨b, e⟩; cases b <;> rfl
        | pred _ ih =>
          intro z; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
          rcases z with ⟨b, e⟩; cases b <;> rfl
      rw [← hn, hz]
  let cS : S.Vertex → Bool := fun v ↦ cG (φ.symm.vertexEquiv v)
  have hcS : ∀ x : S.D, cS (S.vertexOf (S.edgeRev x)) ≠ cS (S.vertexOf x) := fun x ↦ by
    dsimp only [cS]
    rw [φ.symm.vertexEquiv_vertexOf, φ.symm.vertexEquiv_vertexOf, φ.symm.map_edgeRev]
    rcases φ.symm.dart x with ⟨b, e⟩
    change (!b) ≠ b; cases b <;> decide
  let d₀ : tetrahedralRibbonGraph.D := kleinBaseDart i₀
  have hd₀_cl : tetrahedralDartClass d₀ = i₀ := by dsimp only [d₀]; fin_cases i₀ <;> rfl
  have hd₀_rev : (kleinInvolution i₀).dart d₀ = tetrahedralRibbonGraph.edgeRev d₀ := by
    dsimp only [d₀]; fin_cases i₀ <;> rfl
  have hkd₀ : k (tetrahedralRibbonGraph.edgeOf d₀) = m i₀ := by rw [hm d₀, hd₀_cl]
  let x₀ : S.D := tetrahedralRibbonGraph.subMk k hk d₀ ⟨0, hk _⟩
  have hσ_x₀ : σ.dart x₀ =
      tetrahedralRibbonGraph.subMk k hk (tetrahedralRibbonGraph.edgeRev d₀) ⟨0, hk _⟩ :=
    subDart_ext ((hσ_fst x₀).trans hd₀_rev) (hσ_snd x₀)
  have hwalk : ∀ (j : ℕ) (hj : j < k (tetrahedralRibbonGraph.edgeOf d₀)),
      cS (S.vertexOf (tetrahedralRibbonGraph.subMk k hk d₀ ⟨j, hj⟩)) =
        xor (cS (S.vertexOf x₀)) (j % 2 == 1) := by
    intro j; induction j with
    | zero => intro _; simp [x₀]
    | succ n ih =>
      intro hn
      have hn' : n < k (tetrahedralRibbonGraph.edgeOf d₀) := by omega
      have hstep1 : cS (S.vertexOf (S.edgeRev (tetrahedralRibbonGraph.subMk k hk d₀ ⟨n, hn'⟩))) =
          !cS (S.vertexOf (tetrahedralRibbonGraph.subMk k hk d₀ ⟨n, hn'⟩)) := by
        have := hcS (tetrahedralRibbonGraph.subMk k hk d₀ ⟨n, hn'⟩)
        cases h1 : cS (S.vertexOf (S.edgeRev (tetrahedralRibbonGraph.subMk k hk d₀ ⟨n, hn'⟩))) <;>
          cases h2 : cS (S.vertexOf (tetrahedralRibbonGraph.subMk k hk d₀ ⟨n, hn'⟩)) <;> simp_all
      have hrot_step : S.rot (S.edgeRev (tetrahedralRibbonGraph.subMk k hk d₀ ⟨n, hn'⟩)) =
          tetrahedralRibbonGraph.subMk k hk d₀ ⟨n + 1, hn⟩ := by
        rw [tetrahedralRibbonGraph.subdivide_edgeRev_subMk]
        have hpos : 0 < ((Fin.rev ⟨n, hn'⟩).cast
            (congrArg k (tetrahedralRibbonGraph.edgeOf_edgeRev d₀).symm)).1 := by
          simp [Fin.val_rev]; omega
        rw [tetrahedralRibbonGraph.subdivide_rot_of_pos k hk _ _ hpos]
        refine subDart_ext (by simp [tetrahedralRibbonGraph.edgeRev_apply_apply]) ?_
        simp [Fin.val_rev]; omega
      rw [← hrot_step, S.vertexOf_rot, hstep1, ih hn']
      cases cS (S.vertexOf x₀) <;>
        (rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h])
  have hsame_base : cS (S.vertexOf (σ.dart x₀)) = cS (S.vertexOf x₀) := by
    have hm_pos : 0 < k (tetrahedralRibbonGraph.edgeOf d₀) := hk _
    have hlast := hwalk (k (tetrahedralRibbonGraph.edgeOf d₀) - 1) (by omega)
    have hrev_last :
        S.edgeRev (tetrahedralRibbonGraph.subMk k hk d₀
          ⟨k (tetrahedralRibbonGraph.edgeOf d₀) - 1, by omega⟩) = σ.dart x₀ := by
      rw [hσ_x₀, tetrahedralRibbonGraph.subdivide_edgeRev_subMk]
      refine subDart_ext rfl ?_
      simp [Fin.val_rev]; omega
    have hflip : cS (S.vertexOf (σ.dart x₀)) =
        !cS (S.vertexOf (tetrahedralRibbonGraph.subMk k hk d₀
          ⟨k (tetrahedralRibbonGraph.edgeOf d₀) - 1, by omega⟩)) := by
      rw [← hrev_last]
      have := hcS (tetrahedralRibbonGraph.subMk k hk d₀
        ⟨k (tetrahedralRibbonGraph.edgeOf d₀) - 1, by omega⟩)
      cases h1 : cS (S.vertexOf (S.edgeRev (tetrahedralRibbonGraph.subMk k hk d₀
          ⟨k (tetrahedralRibbonGraph.edgeOf d₀) - 1, by omega⟩))) <;>
        cases h2 : cS (S.vertexOf (tetrahedralRibbonGraph.subMk k hk d₀
          ⟨k (tetrahedralRibbonGraph.edgeOf d₀) - 1, by omega⟩)) <;>
        simp_all
    rw [hflip, hlast]
    have hodd_last : (k (tetrahedralRibbonGraph.edgeOf d₀) - 1) % 2 = 1 := by
      rw [hkd₀]; obtain ⟨s, hs⟩ := hi₀_even; omega
    rw [hodd_last]; cases cS (S.vertexOf x₀) <;> decide
  have hS_conn : S.IsConnected :=
    (tetrahedralRibbonGraph.isConnected_subdivide_iff k hk).mpr isConnected_tetrahedralRibbonGraph
  have hpres : ∀ y : S.D, cS (S.vertexOf (σ.dart y)) = cS (S.vertexOf y) := by
    intro y
    obtain ⟨⟨g, hg⟩, hgy⟩ := (S.isConnected_iff.mp hS_conn).2.exists_smul_eq x₀ y
    have hstep : ∀ g : Equiv.Perm S.D, g ∈ S.monodromyGroup → ∀ z : S.D,
        (cS (S.vertexOf (σ.dart z)) = cS (S.vertexOf z)) ↔
        (cS (S.vertexOf (σ.dart (g z))) = cS (S.vertexOf (g z))) := by
      intro g hg
      rw [S.monodromyGroup_def] at hg
      refine Subgroup.closure_induction
        (p := fun (g : Equiv.Perm S.D) _ ↦ ∀ z : S.D,
          (cS (S.vertexOf (σ.dart z)) = cS (S.vertexOf z)) ↔
          (cS (S.vertexOf (σ.dart (g z))) = cS (S.vertexOf (g z))))
        (fun w hw z ↦ by
          rcases hw with rfl | rfl
          · rw [σ.map_rot, S.vertexOf_rot, S.vertexOf_rot]
          · rw [σ.map_edgeRev]
            have h1 : cS (S.vertexOf (S.edgeRev (σ.dart z))) = !cS (S.vertexOf (σ.dart z)) := by
              have := hcS (σ.dart z)
              cases ha : cS (S.vertexOf (S.edgeRev (σ.dart z))) <;>
                cases hb : cS (S.vertexOf (σ.dart z)) <;> simp_all
            have h2 : cS (S.vertexOf (S.edgeRev z)) = !cS (S.vertexOf z) := by
              have := hcS z
              cases ha : cS (S.vertexOf (S.edgeRev z)) <;>
                cases hb : cS (S.vertexOf z) <;> simp_all
            rw [h1, h2]; exact Bool.not_inj_iff.symm)
        (fun _ ↦ Iff.rfl)
        (fun a b _ _ ha hb z ↦ (hb z).trans (ha (b z)))
        (fun a _ ha z ↦ by simpa using (ha (a⁻¹ z)).symm)
        hg
    rw [← hgy]; exact (hstep g hg x₀).mp hsame_base
  have h := hpres (φ.dart x)
  dsimp only [cS] at h
  rw [φ.symm.vertexEquiv_vertexOf, φ.symm.vertexEquiv_vertexOf] at h
  have hx : φ.symm.dart (φ.dart x) = x := by rw [φ.symm_dart_apply, φ.dart.symm_apply_apply]
  have happly : (φ.trans (σ.trans φ.symm)).dart x = φ.symm.dart (σ.dart (φ.dart x)) := by
    simp only [RibbonGraph.Iso.trans_dart_apply]
  rw [hx, ← happly] at h
  exact h

/-- **Klein four-group free involution theorem**: every bipartite ribbon graph `Γ` whose
underlying ribbon graph `ofBipartite Γ` is isomorphic to an opposite-edge-symmetric subdivision of
`tetrahedralRibbonGraph` admits a fixed-point-free automorphism involution `τ : Γ.Iso Γ`. -/
theorem exists_freeInvolution_of_tetrahedral_subdivide {Γ : BipartiteRibbonGraph.{0}}
    {k : tetrahedralRibbonGraph.Edge → ℕ} (hk : ∀ e, 0 < k e) {m : Fin 3 → ℕ}
    (hm : ∀ d : Fin 12, k (tetrahedralRibbonGraph.edgeOf d) = m (tetrahedralDartClass d))
    (φ : (PaperLib.RibbonGraph.ofBipartite Γ).Iso (tetrahedralRibbonGraph.subdivide k hk)) :
    ∃ τ : Γ.Iso Γ, Γ.IsFreeInvolution τ := by
  set S := tetrahedralRibbonGraph.subdivide k hk
  have hbip : PaperLib.RibbonGraph.IsBipartite S :=
    (PaperLib.RibbonGraph.Iso.isBipartite_iff φ).mp
      (PaperLib.RibbonGraph.isBipartite_ofBipartite Γ)
  have hev_sum : Even (m 0 + m 1 + m 2) :=
    (isBipartite_subdivide_tetrahedral_iff k hk m hm).mp hbip
  have hex_even : ∃ i₀ : Fin 3, Even (m i₀) := by
    rw [Nat.even_iff] at hev_sum
    by_cases h0 : Even (m 0)
    · exact ⟨0, h0⟩
    · by_cases h1 : Even (m 1)
      · exact ⟨1, h1⟩
      · refine ⟨2, Nat.even_iff.mpr ?_⟩
        rw [Nat.even_iff] at h0 h1; omega
  obtain ⟨i₀, hi₀_even⟩ := hex_even
  have hk_inv : ∀ e : tetrahedralRibbonGraph.Edge,
      k ((kleinInvolution i₀).edgeEquiv e) = k e := fun e ↦ by
    obtain ⟨d, rfl⟩ := tetrahedralRibbonGraph.edgeOf_surjective e
    rw [(kleinInvolution i₀).edgeEquiv_edgeOf]
    let d' : Fin 12 := d
    let d'' : Fin 12 := (kleinInvolution i₀).dart d'
    change k (tetrahedralRibbonGraph.edgeOf d'') = k (tetrahedralRibbonGraph.edgeOf d')
    rw [hm d'', hm d', kleinInvolution_class]
  let σ : S.Iso S := (kleinInvolution i₀).liftSubdivide hk hk hk_inv
  have hσ_fst : ∀ y : S.D, (σ.dart y).1 = (kleinInvolution i₀).dart y.1 := fun y ↦
    (kleinInvolution i₀).liftSubdivide_dart_fst hk hk hk_inv y
  have hσ_snd : ∀ y : S.D, (σ.dart y).2.1 = y.2.1 := fun y ↦
    (kleinInvolution i₀).liftSubdivide_dart_snd_val hk hk hk_inv y
  have hσ_invol : ∀ x : S.D, σ.dart (σ.dart x) = x := fun x ↦
    subDart_ext
      (by rw [hσ_fst, hσ_fst]; exact kleinInvolution_invol i₀ x.1)
      (by rw [hσ_snd, hσ_snd])
  have hσ_free : ∀ x : S.D, σ.dart x ≠ x := fun ⟨d, j⟩ h ↦
    kleinInvolution_ne_self i₀ d ((hσ_fst ⟨d, j⟩).symm.trans (congrArg Sigma.fst h))
  let α : (PaperLib.RibbonGraph.ofBipartite Γ).Iso (PaperLib.RibbonGraph.ofBipartite Γ) :=
    φ.trans (σ.trans φ.symm)
  have hα_apply : ∀ x : (PaperLib.RibbonGraph.ofBipartite Γ).D,
      α.dart x = φ.symm.dart (σ.dart (φ.dart x)) := fun x ↦ by
    simp only [α, RibbonGraph.Iso.trans_dart_apply]
  have hα_invol : ∀ x : (PaperLib.RibbonGraph.ofBipartite Γ).D,
      α.dart (α.dart x) = x := fun x ↦ by
    rw [hα_apply, hα_apply, φ.symm_dart_apply, φ.symm_dart_apply,
      φ.dart.apply_symm_apply, hσ_invol, φ.dart.symm_apply_apply]
  have hα_free : ∀ x : (PaperLib.RibbonGraph.ofBipartite Γ).D, α.dart x ≠ x := fun x hx ↦ by
    rw [hα_apply, φ.symm_dart_apply] at hx
    have h2 : σ.dart (φ.dart x) = φ.dart x := by
      have := congrArg φ.dart hx; rwa [φ.dart.apply_symm_apply] at this
    exact hσ_free (φ.dart x) h2
  exact exists_freeInvolution_of_colorPreserving_involution Γ α
    (colorPreserving_of_tetrahedral_subdivide hk hm φ hi₀_even hk_inv) hα_invol hα_free

end BipartiteRibbonGraph

/-! ### 3. standard Lean axioms Grothendieck–Belyi equivalence and integer ramification scaling
-/

namespace AnalyticBelyiPair

open RiemannSurface

/-- **Under standard Lean axioms, analytic Grothendieck--Belyi correspondence**: isomorphism
classes of degree-`n`
analytic Belyi pairs are in canonical bijection with isomorphism classes of connected `n`-edge
bipartite ribbon graphs (combining `TauCeti.AnalyticBelyiPair.isoClassEquivConnectedIsoClass`
with `TauCeti.BipartiteRibbonGraph.connectedIsoClassEquiv`). -/
noncomputable def isoClassEquivBipartiteRibbonGraph (n : ℕ) :
    Quotient (AnalyticBelyiPair.isoSetoid.{0} n) ≃
      Quotient (BipartiteRibbonGraph.connectedIsoSetoid.{0} n) :=
  (AnalyticBelyiPair.isoClassEquivConnectedIsoClass n).trans
    (BipartiteRibbonGraph.connectedIsoClassEquiv.{0} n).symm

/-- Definitional formula for `AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph`. -/
theorem isoClassEquivBipartiteRibbonGraph_def (n : ℕ) :
    isoClassEquivBipartiteRibbonGraph n =
      (AnalyticBelyiPair.isoClassEquivConnectedIsoClass n).trans
        (BipartiteRibbonGraph.connectedIsoClassEquiv.{0} n).symm := rfl

/-- **Under standard Lean axioms, integer ramification scaling**: if an analytic Belyi pair `P` on
`OnePoint ℂ` (via
a biholomorphism `e : P.X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ`) has
`P.strebelDifferential.MeromorphicEq (c • q.pullback e)` for a unit-residue Strebel differential
`q` on `S ⊆ OnePoint ℂ`, then `c = m ^ 2` for a positive integer `m` equal to the common local
multiplicity of `P.β` at every point in `P.β ⁻¹' {∞}`. -/
theorem exists_ramification_scale_of_strebelDifferential_smul (P : AnalyticBelyiPair.{0})
    (e : P.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) {q : QuadraticDifferential (OnePoint ℂ)}
    {S : Finset (OnePoint ℂ)} (hq : q.IsStrebelOn S (fun _ ↦ 1)) {c : ℂ}
    (hsmul : P.strebelDifferential.MeromorphicEq (c • q.pullback e)) :
    ∃ m : ℕ, 0 < m ∧ c = (m : ℂ) ^ 2 ∧
      ∀ x : P.X, P.β x = OnePoint.infty → localMultiplicity P.β x = m := by
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hmult_pos : ∀ x : P.X, 0 < localMultiplicity P.β x := fun x ↦
    (localMultiplicity_pos_iff (Filter.Eventually.of_forall fun y ↦ P.β.holomorphic y)).mpr
      (P.β.not_eventuallyConst x)
  have hres_eq : ∀ x : P.X, P.β x = OnePoint.infty →
      c = (localMultiplicity P.β x : ℂ) ^ 2 := by
    intro x hx
    have hq_res_P := P.quadResidue_strebelDifferential_of_eq_infty hx
    have hord_P : P.strebelDifferential.order x = (-2 : ℤ) :=
      P.order_strebelDifferential_of_eq_infty hx
    have hord_q_pb : (q.pullback e).order x < 0 := by
      have hne_c : c ≠ 0 := by
        intro hc0; rw [hc0, zero_smul] at hsmul
        have hres0 : P.strebelDifferential.quadResidue x = 0 := by
          rw [hsmul.quadResidue_eq x]; exact QuadraticDifferential.quadResidue_zero x
        rw [hq_res_P] at hres0
        have hm_pos : 0 < localMultiplicity P.β x := hmult_pos x
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
          mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        have hne : -((localMultiplicity P.β x : ℂ) / (2 * Real.pi)) ^ 2 ≠ 0 :=
          neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne') hpi))
        exact hne hres0
      have hord_smul : (c • q.pullback e).order x = (q.pullback e).order x :=
        QuadraticDifferential.order_const_smul (q := q.pullback e) hne_c
      rw [hsmul.order_eq x, hord_smul] at hord_P
      rw [hord_P]; decide
    have hex_mem : e x ∈ S := by
      have hord_q : q.order (e x) < 0 := by
        rw [QuadraticDifferential.order_pullback (hq.meromorphicAt (e x))
          (Filter.Eventually.of_forall fun u ↦ he_md u)
          (QuadraticDifferential.not_eventuallyConst_diffeomorph e x),
          QuadraticDifferential.localMultiplicity_diffeomorph e x] at hord_q_pb
        simpa using hord_q_pb
      rw [← Finset.mem_coe, ← hq.poleSet_eq]
      exact hord_q
    have hq_res_S := (hq.isStrebelRingPole hex_mem).2.2.2
    have hres_pb : (q.pullback e).quadResidue x = q.quadResidue (e x) := by
      have h := QuadraticDifferential.quadResidue_pullback (q := q) (φ := e) (x := x)
        (hq.meromorphicAt (e x)) (by rw [(hq.isStrebelRingPole hex_mem).2.2.1]; decide)
        (Filter.Eventually.of_forall fun u ↦ he_md u)
        (QuadraticDifferential.not_eventuallyConst_diffeomorph e x)
      rwa [QuadraticDifferential.localMultiplicity_diffeomorph e x, Nat.cast_one, one_pow,
        one_mul] at h
    have hres_smul : P.strebelDifferential.quadResidue x = c * q.quadResidue (e x) := by
      rw [hsmul.quadResidue_eq x, QuadraticDifferential.quadResidue_const_smul, hres_pb]
    rw [hq_res_P, hq_res_S] at hres_smul
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hunit_ne : -(((1 : ℝ) : ℂ) / (2 * Real.pi)) ^ 2 ≠ 0 := by
      simp only [Complex.ofReal_one]
      exact neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero one_ne_zero hpi))
    have hmul_eq : c * (-(((1 : ℝ) : ℂ) / (2 * Real.pi)) ^ 2) =
        ((localMultiplicity P.β x : ℂ) ^ 2) *
          (-(((1 : ℝ) : ℂ) / (2 * Real.pi)) ^ 2) := by
      rw [← hres_smul]; simp only [Complex.ofReal_one]; ring
    exact mul_right_cancel₀ hunit_ne hmul_eq
  obtain ⟨x₀, hx₀⟩ := P.β.surjective OnePoint.infty
  set m := localMultiplicity P.β x₀
  refine ⟨m, hmult_pos x₀, hres_eq x₀ hx₀, fun x hx ↦ ?_⟩
  have hsq : (localMultiplicity P.β x : ℂ) ^ 2 = (m : ℂ) ^ 2 :=
    (hres_eq x hx).symm.trans (hres_eq x₀ hx₀)
  have hsq_nat : (localMultiplicity P.β x) ^ 2 = m ^ 2 := by
    exact_mod_cast hsq
  exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq_nat

end AnalyticBelyiPair

/-- **Under standard Lean axioms, witness for meromorphic vs pointwise Belyi--Strebel pullback**:
pulling back
`mulasePenkavaStrebel` along the degree-`2` Belyi map `f(z) = 4 z (1 - z)` satisfies
`(mulasePenkavaStrebel.pullback f).MeromorphicEq ((4 : ℂ) • mulasePenkavaStrebel)`, whereas literal
pointwise equality fails at the degree-`2` subdivision point `z = 1/2` (where the pullback vanishes
while `4 • mulasePenkavaStrebel` is nonzero). -/
theorem meromorphicEq_mulasePenkava_pullback_quad_pureZFC :
    let f : OnePoint ℂ → OnePoint ℂ :=
      OnePoint.rec (∞ : OnePoint ℂ) (fun z : ℂ ↦ ((4 * z * (1 - z) : ℂ) : OnePoint ℂ))
    (RiemannSurface.mulasePenkavaStrebel.pullback f).MeromorphicEq
        ((4 : ℂ) • RiemannSurface.mulasePenkavaStrebel) ∧
      RiemannSurface.mulasePenkavaStrebel.pullback f ≠
        (4 : ℂ) • RiemannSurface.mulasePenkavaStrebel := by
  intro f
  let g : ℂ → ℂ := fun z ↦ 4 * z * (1 - z)
  have hf_coe : ∀ z : ℂ, f (z : OnePoint ℂ) = (g z : OnePoint ℂ) := fun _ ↦ rfl
  have hderiv : ∀ z : ℂ, deriv g z = 4 * (1 - 2 * z) := fun z ↦ by
    have hhd : HasDerivAt g (4 * (1 - 2 * z)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 4 * w) (4 * 1) z := (hasDerivAt_id z).const_mul (4 : ℂ)
      have h2 : HasDerivAt (fun w : ℂ ↦ 1 - w) (0 - 1) z :=
        (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)
      convert h1.mul h2 using 1; ring
    exact hhd.deriv
  have hf_comp : (affineChart ∘ f) ∘ affineChart.symm = g := by
    funext z; simp [hf_coe, g]
  have hf_mdiff : ∀ z : ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (z : OnePoint ℂ) := fun z ↦ by
    have hdiff : DifferentiableAt ℂ g z :=
      (differentiableAt_const (4 : ℂ) |>.mul differentiableAt_id).mul
        (differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id)
    have hmd_af : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (affineChart : OnePoint ℂ → ℂ) (z : OnePoint ℂ) :=
      mdifferentiableAt_atlas (Or.inl rfl) (by simp)
    have hmd_g : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ (g w : OnePoint ℂ))
        (affineChart (z : OnePoint ℂ)) := by
      rw [OnePoint.affineChart_coe]
      exact (OnePoint.contMDiff_coe.mdifferentiable (by simp) (g z)).comp z
        hdiff.mdifferentiableAt
    have hev : f =ᶠ[nhds (z : OnePoint ℂ)] fun x ↦ (g (affineChart x) : OnePoint ℂ) := by
      filter_upwards [OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨z, rfl⟩] with x hx
      rcases hx with ⟨w, rfl⟩
      simp [hf_coe]
    exact (hmd_g.comp (z : OnePoint ℂ) hmd_af).congr_of_eventuallyEq hev
  have hcoeff : ∀ z : ℂ,
      (RiemannSurface.mulasePenkavaStrebel.pullback f).coeff affineChart z =
        (1 / (4 * (Real.pi : ℂ) ^ 2 * (4 * z * (1 - z)) * (1 - 4 * z * (1 - z)))) *
          (4 * (1 - 2 * z)) ^ 2 := fun z ↦ by
    have h := RiemannSurface.mulasePenkavaStrebel.coeff_pullback
      RiemannSurface.affineChart_mem_maxAtlas RiemannSurface.affineChart_mem_maxAtlas
      (by simp : (z : OnePoint ℂ) ∈ affineChart.source)
      (by rw [hf_coe]; simp : f (z : OnePoint ℂ) ∈ affineChart.source) (hf_mdiff z)
    simpa [hf_comp, hderiv, hf_coe, g] using h
  constructor
  · refine RiemannSurface.QuadraticDifferential.MeromorphicEq.of_eqOn_compl_finite
      (S := {(∞ : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        (((1 / 2 : ℂ)) : OnePoint ℂ)})
      (by simp) fun x hx ↦ ?_
    induction x using OnePoint.rec with
    | infty => exact absurd (by simp) hx
    | coe z =>
      have hzhalf : z ≠ 1 / 2 := fun h ↦ hx (by simp [h])
      have h1m2z : 1 - 2 * z ≠ 0 := fun h ↦ hzhalf (by linear_combination -h / 2)
      have hceq : (RiemannSurface.mulasePenkavaStrebel.pullback f).coeff affineChart z =
          ((4 : ℂ) • RiemannSurface.mulasePenkavaStrebel).coeff affineChart z := by
        rw [hcoeff z, RiemannSurface.QuadraticDifferential.coeff_const_smul, Pi.smul_apply,
          smul_eq_mul, RiemannSurface.coeff_mulasePenkavaStrebel_affineChart]
        have hid : 1 - 4 * z * (1 - z) = (1 - 2 * z) ^ 2 := by ring
        rw [hid, one_div, one_div]
        have hnum : (4 * (1 - 2 * z)) ^ 2 = 16 * (1 - 2 * z) ^ 2 := by ring
        have hmul : 4 * (Real.pi : ℂ) ^ 2 * (4 * z * (1 - z)) * (1 - 2 * z) ^ 2 =
            (4 * (Real.pi : ℂ) ^ 2 * z * (1 - z)) * (4 * (1 - 2 * z) ^ 2) := by ring
        rw [hnum, hmul, mul_inv, mul_inv, mul_assoc]
        have hcancel : (4 * (1 - 2 * z) ^ 2)⁻¹ * (16 * (1 - 2 * z) ^ 2) = 4 := by
          rw [mul_inv]
          calc (4 : ℂ)⁻¹ * ((1 - 2 * z) ^ 2)⁻¹ * (16 * (1 - 2 * z) ^ 2)
              = ((4 : ℂ)⁻¹ * 16) * (((1 - 2 * z) ^ 2)⁻¹ * (1 - 2 * z) ^ 2) := by ring
            _ = 4 * 1 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 h1m2z)]; norm_num
            _ = 4 := mul_one 4
        rw [hcancel, mul_comm]
      have h1 := (RiemannSurface.QuadraticDifferential.coeff_eq_iff
        (RiemannSurface.mulasePenkavaStrebel.pullback f) RiemannSurface.affineChart_mem_maxAtlas
        (by simp : (z : OnePoint ℂ) ∈ affineChart.source)).mp rfl
      have h2 := (RiemannSurface.QuadraticDifferential.coeff_eq_iff
        ((4 : ℂ) • RiemannSurface.mulasePenkavaStrebel) RiemannSurface.affineChart_mem_maxAtlas
        (by simp : (z : OnePoint ℂ) ∈ affineChart.source)).mp rfl
      rw [OnePoint.affineChart_coe, hceq] at h1
      rw [OnePoint.affineChart_coe] at h2
      exact h1.symm.trans h2
  · intro heq
    have hc := congrArg
      (fun q : RiemannSurface.QuadraticDifferential (OnePoint ℂ) ↦
        q.coeff affineChart (1 / 2 : ℂ)) heq
    rw [hcoeff (1 / 2 : ℂ), RiemannSurface.QuadraticDifferential.coeff_const_smul, Pi.smul_apply,
      smul_eq_mul, RiemannSurface.coeff_mulasePenkavaStrebel_affineChart] at hc
    have hzero : (1 - 2 * (1 / 2 : ℂ)) = 0 := by ring
    rw [hzero] at hc
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hc
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc' : (0 : ℂ) = 4 / ((Real.pi : ℂ) ^ 2) := by
      rw [hc]; field_simp [hpi]; ring
    have h0 : (4 : ℂ) = 0 := by
      have := congrArg (fun u : ℂ ↦ u * (Real.pi : ℂ) ^ 2) hc'
      simpa [div_mul_cancel₀ _ (pow_ne_zero 2 hpi)] using this.symm
    norm_num at h0

end TauCeti
