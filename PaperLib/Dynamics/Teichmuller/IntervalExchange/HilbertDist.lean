module

public import PaperLib.Dynamics.Teichmuller.IntervalExchange.HilbertMetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Projective Hilbert Metric, Birkhoff Log-Contraction, and Compact Norm Equivalence

Develops the projective Hilbert pseudo-metric
`hilbertProjDist x y = Real.log (hilbertProjRatio x y)` on the positive cone `ℝ_{>0}^𝒜`,
establishing its projective metric axioms (nonnegativity, symmetry, scale invariance, collinearity
vanishing, simplex definiteness, and triangle inequality), non-expansion under nonnegative
row-positive matrices, Birkhoff's sharp projective ratio bound and log-contraction
`d_p(M x, M y) ≤ ((K - 1) / (K + 1)) * d_p(x, y)` for matrices satisfying `1 ≤ M_{α, β} ≤ K`,
quantitative comparison with the sup norm on the unit simplex `Δ_𝒜`, bi-Lipschitz equivalence and
bounded diameter on compact subsets of `Δ_𝒜`, and concrete `Fin 2` non-vacuity witnesses.

## Main declarations

* `Dynamics.hilbertProjDist`, `Dynamics.hilbertProjDist_def`, `Dynamics.hilbertProjDist_nonneg`,
  `Dynamics.hilbertProjDist_self`, `Dynamics.hilbertProjDist_symm`,
  `Dynamics.hilbertProjDist_eq_zero_iff`,
  `Dynamics.hilbertProjDist_eq_zero_iff_eq_of_ietTotalLength_eq_one`,
  `Dynamics.hilbertProjDist_smul_left`, `Dynamics.hilbertProjDist_smul_right`,
  `Dynamics.hilbertProjDist_triangle`: projective Hilbert distance and metric axioms.
* `Dynamics.hilbertProjDist_mulVec_le`, `Dynamics.hilbertProjRatio_mulVec_le_birkhoff`,
  `Dynamics.hilbertProjDist_mulVec_contraction`: cone non-expansion and Birkhoff strict
  log-contraction.
* `Dynamics.abs_sub_le_exp_hilbertProjDist_sub_one_mul`,
  `Dynamics.norm_sub_le_exp_hilbertProjDist_sub_one`,
  `Dynamics.norm_sub_le_mul_hilbertProjDist_of_dist_le`,
  `Dynamics.hilbertProjDist_le_of_lower_bound`,
  `Dynamics.exists_pos_hilbertProjDist_equiv_norm_on_compact`: norm comparison on `Δ_𝒜` and
  compact bi-Lipschitz equivalence.
* `Dynamics.exists_fin_two_hilbertProjDist_contraction_and_norm_witness`: nontrivial `Fin 2`
  witnesses for strict log-contraction and norm comparison.
-/

@[expose] public section

open scoped Matrix

namespace Dynamics

section HilbertDistance

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Projective Hilbert distance `d_p(x, y) = log R(x, y)` on the positive cone `ℝ_{>0}^𝒜`. -/
noncomputable def hilbertProjDist (x y : 𝒜 → ℝ) : ℝ := Real.log (hilbertProjRatio x y)

/-- Definitional formula for `Dynamics.hilbertProjDist`. -/
lemma hilbertProjDist_def (x y : 𝒜 → ℝ) :
    hilbertProjDist x y = Real.log (hilbertProjRatio x y) := rfl

private lemma hilbertProjRatio_le_of_bounds' {x y : 𝒜 → ℝ} {a b : ℝ} (ha : 0 < a)
    (hbd : ∀ α, a ≤ x α / y α ∧ x α / y α ≤ b) : hilbertProjRatio x y ≤ b / a := by
  let g : 𝒜 → ℝ := fun α ↦ x α / y α
  have hsup := Finset.sup'_le Finset.univ_nonempty g fun α _ ↦ (hbd α).2
  have hinf := Finset.le_inf' Finset.univ_nonempty g fun α _ ↦ (hbd α).1
  obtain ⟨α₀⟩ := ‹Nonempty 𝒜›
  have hle : Finset.univ.inf' Finset.univ_nonempty g ≤ Finset.univ.sup' Finset.univ_nonempty g :=
    (Finset.inf'_le g (Finset.mem_univ α₀)).trans (Finset.le_sup' g (Finset.mem_univ α₀))
  have hb : 0 ≤ b := (ha.le.trans (hinf.trans hle)).trans hsup
  rw [hilbertProjRatio_def]
  exact (div_le_div_of_nonneg_right hsup (ha.trans_le hinf).le).trans
    (div_le_div_of_nonneg_left hb ha hinf)

/-- The projective Hilbert ratio of a positive vector with itself equals `1`. -/
lemma hilbertProjRatio_self {x : 𝒜 → ℝ} (hx : IsPosLengthVec x) : hilbertProjRatio x x = 1 :=
  (hilbertProjRatio_eq_one_iff hx hx).mpr ⟨1, one_pos, (one_smul ℝ x).symm⟩

/-- Symmetry of the projective Hilbert ratio: `R(x, y) = R(y, x)` for positive vectors. -/
lemma hilbertProjRatio_symm {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y) :
    hilbertProjRatio x y = hilbertProjRatio y x := by
  have hle : ∀ {u v : 𝒜 → ℝ}, IsPosLengthVec u → IsPosLengthVec v →
      hilbertProjRatio u v ≤ hilbertProjRatio v u := by
    intro u v hu hv
    let f : 𝒜 → ℝ := fun α ↦ v α / u α
    have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty f := inf_div_pos hv hu
    have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty f := by
      obtain ⟨α₀⟩ := ‹Nonempty 𝒜›
      exact (div_pos (hv α₀) (hu α₀)).trans_le (Finset.le_sup' f (Finset.mem_univ α₀))
    have hbd : ∀ α, (Finset.univ.sup' Finset.univ_nonempty f)⁻¹ ≤ u α / v α ∧
        u α / v α ≤ (Finset.univ.inf' Finset.univ_nonempty f)⁻¹ := fun α ↦ by
      have hinv : u α / v α = (f α)⁻¹ := (inv_div (v α) (u α)).symm
      rw [hinv]
      exact ⟨inv_anti₀ (div_pos (hv α) (hu α)) (Finset.le_sup' f (Finset.mem_univ α)),
        inv_anti₀ hinf_pos (Finset.inf'_le f (Finset.mem_univ α))⟩
    refine (hilbertProjRatio_le_of_bounds' (inv_pos.mpr hsup_pos) hbd).trans_eq ?_
    rw [hilbertProjRatio_def, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
  exact le_antisymm (hle hx hy) (hle hy hx)

/-- Left positive-scalar invariance of `hilbertProjRatio`. -/
lemma hilbertProjRatio_smul_left {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y)
    {c : ℝ} (hc : 0 < c) : hilbertProjRatio (c • x) y = hilbertProjRatio x y := by
  have hcx : IsPosLengthVec (c • x) := fun α ↦ mul_pos hc (hx α)
  have hmul : ∀ {a : ℝ}, 0 < a → ∀ {u : 𝒜 → ℝ}, IsPosLengthVec u →
      hilbertProjRatio (a • u) y ≤ hilbertProjRatio u y := by
    intro a ha u hu
    let f : 𝒜 → ℝ := fun α ↦ u α / y α
    have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty f := inf_div_pos hu hy
    refine (hilbertProjRatio_le_of_bounds' (mul_pos ha hinf_pos)
      (b := a * Finset.univ.sup' Finset.univ_nonempty f) fun α ↦ ?_).trans_eq ?_
    · have hEq : (a • u) α / y α = a * f α := by
        simp only [f, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      rw [hEq]
      exact ⟨mul_le_mul_of_nonneg_left (Finset.inf'_le f (Finset.mem_univ α)) ha.le,
        mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ α)) ha.le⟩
    · rw [hilbertProjRatio_def, mul_div_mul_left _ _ ha.ne']
  refine le_antisymm (hmul hc hx) ?_
  have hback : c⁻¹ • (c • x) = x := inv_smul_smul₀ hc.ne' x
  simpa only [hback] using hmul (inv_pos.mpr hc) hcx

/-- Right positive-scalar invariance of `hilbertProjRatio`. -/
lemma hilbertProjRatio_smul_right {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y)
    {c : ℝ} (hc : 0 < c) : hilbertProjRatio x (c • y) = hilbertProjRatio x y := by
  have hcy : IsPosLengthVec (c • y) := fun α ↦ mul_pos hc (hy α)
  rw [hilbertProjRatio_symm hx hcy, hilbertProjRatio_smul_left hy hx hc,
    hilbertProjRatio_symm hy hx]

/-- Submultiplicativity of the projective Hilbert ratio: `R(x, z) ≤ R(x, y) * R(y, z)`. -/
lemma hilbertProjRatio_le_mul {x y z : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y)
    (hz : IsPosLengthVec z) :
    hilbertProjRatio x z ≤ hilbertProjRatio x y * hilbertProjRatio y z := by
  let f : 𝒜 → ℝ := fun α ↦ x α / y α
  let g : 𝒜 → ℝ := fun α ↦ y α / z α
  have hinf_f : 0 < Finset.univ.inf' Finset.univ_nonempty f := inf_div_pos hx hy
  have hinf_g : 0 < Finset.univ.inf' Finset.univ_nonempty g := inf_div_pos hy hz
  refine (hilbertProjRatio_le_of_bounds' (mul_pos hinf_f hinf_g)
    (b := Finset.univ.sup' Finset.univ_nonempty f *
      Finset.univ.sup' Finset.univ_nonempty g) fun α ↦ ?_).trans_eq ?_
  · have hEq : x α / z α = f α * g α := by
      simp only [f, g]; field_simp [(hy α).ne', (hz α).ne']
    rw [hEq]
    exact ⟨mul_le_mul (Finset.inf'_le f (Finset.mem_univ α)) (Finset.inf'_le g (Finset.mem_univ α))
        hinf_g.le (div_pos (hx α) (hy α)).le,
      mul_le_mul (Finset.le_sup' f (Finset.mem_univ α)) (Finset.le_sup' g (Finset.mem_univ α))
        (div_pos (hy α) (hz α)).le
        (hinf_f.le.trans ((Finset.inf'_le f (Finset.mem_univ α)).trans
          (Finset.le_sup' f (Finset.mem_univ α))))⟩
  · rw [hilbertProjRatio_def, hilbertProjRatio_def, mul_div_mul_comm]

/-- Nonnegativity of the projective Hilbert distance for positive vectors. -/
theorem hilbertProjDist_nonneg {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y) :
    0 ≤ hilbertProjDist x y := Real.log_nonneg (one_le_hilbertProjRatio hx hy)

/-- Reflexivity: `d_p(x, x) = 0` for positive vectors. -/
theorem hilbertProjDist_self {x : 𝒜 → ℝ} (hx : IsPosLengthVec x) : hilbertProjDist x x = 0 := by
  rw [hilbertProjDist_def, hilbertProjRatio_self hx, Real.log_one]

/-- Symmetry: `d_p(x, y) = d_p(y, x)` for positive vectors. -/
theorem hilbertProjDist_symm {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y) :
    hilbertProjDist x y = hilbertProjDist y x := by
  rw [hilbertProjDist_def, hilbertProjDist_def, hilbertProjRatio_symm hx hy]

/-- Collinearity criterion: `d_p(x, y) = 0 ↔ ∃ c > 0, x = c • y` for positive vectors. -/
theorem hilbertProjDist_eq_zero_iff {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y) :
    hilbertProjDist x y = 0 ↔ ∃ c : ℝ, 0 < c ∧ x = c • y := by
  have hpos : 0 < hilbertProjRatio x y := zero_lt_one.trans_le (one_le_hilbertProjRatio hx hy)
  rw [hilbertProjDist_def, Real.log_eq_zero, hilbertProjRatio_eq_one_iff hx hy]
  constructor
  · rintro (h | h | h)
    · exact absurd h hpos.ne'
    · exact h
    · linarith
  · exact fun h ↦ Or.inr (Or.inl h)

/-- Definiteness on the unit simplex: if `|x| = |y| = 1`, then `d_p(x, y) = 0 ↔ x = y`. -/
theorem hilbertProjDist_eq_zero_iff_eq_of_ietTotalLength_eq_one {x y : 𝒜 → ℝ}
    (hx : IsPosLengthVec x) (hy : IsPosLengthVec y) (hx1 : ietTotalLength x = 1)
    (hy1 : ietTotalLength y = 1) : hilbertProjDist x y = 0 ↔ x = y := by
  rw [hilbertProjDist_eq_zero_iff hx hy]
  refine ⟨?_, fun h ↦ ⟨1, one_pos, by rw [h, one_smul]⟩⟩
  rintro ⟨c, _, rfl⟩
  have hc : c = 1 := by
    have hsum : ∑ α : 𝒜, (c • y) α = c * ∑ α : 𝒜, y α := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [ietTotalLength_apply] at hx1 hy1
    nlinarith
  rw [hc, one_smul]

/-- Left positive-scalar invariance: `d_p(c • x, y) = d_p(x, y)` for `c > 0`. -/
theorem hilbertProjDist_smul_left {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y)
    {c : ℝ} (hc : 0 < c) : hilbertProjDist (c • x) y = hilbertProjDist x y := by
  rw [hilbertProjDist_def, hilbertProjDist_def, hilbertProjRatio_smul_left hx hy hc]

/-- Right positive-scalar invariance: `d_p(x, c • y) = d_p(x, y)` for `c > 0`. -/
theorem hilbertProjDist_smul_right {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y)
    {c : ℝ} (hc : 0 < c) : hilbertProjDist x (c • y) = hilbertProjDist x y := by
  rw [hilbertProjDist_def, hilbertProjDist_def, hilbertProjRatio_smul_right hx hy hc]

/-- Triangle inequality for the projective Hilbert distance on `ℝ_{>0}^𝒜`. -/
theorem hilbertProjDist_triangle {x y z : 𝒜 → ℝ} (hx : IsPosLengthVec x) (hy : IsPosLengthVec y)
    (hz : IsPosLengthVec z) :
    hilbertProjDist x z ≤ hilbertProjDist x y + hilbertProjDist y z := by
  have hxy : 0 < hilbertProjRatio x y := zero_lt_one.trans_le (one_le_hilbertProjRatio hx hy)
  have hyz : 0 < hilbertProjRatio y z := zero_lt_one.trans_le (one_le_hilbertProjRatio hy hz)
  have hxz : 0 < hilbertProjRatio x z := zero_lt_one.trans_le (one_le_hilbertProjRatio hx hz)
  rw [hilbertProjDist_def, hilbertProjDist_def, hilbertProjDist_def,
    ← Real.log_mul hxy.ne' hyz.ne']
  exact Real.log_le_log hxz (hilbertProjRatio_le_mul hx hy hz)

end HilbertDistance

section BirkhoffContraction

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Non-expansion of the projective Hilbert distance under nonnegative row-positive matrices. -/
theorem hilbertProjDist_mulVec_le {A : Matrix 𝒜 𝒜 ℝ} (hA_nonneg : ∀ α β, 0 ≤ A α β)
    (hA_row : ∀ α, ∃ β, 0 < A α β) {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x)
    (hy : IsPosLengthVec y) :
    hilbertProjDist (A *ᵥ x) (A *ᵥ y) ≤ hilbertProjDist x y := by
  have hAx := isPosLengthVec_mulVec_of_nonneg_row_pos hA_nonneg hA_row hx
  have hAy := isPosLengthVec_mulVec_of_nonneg_row_pos hA_nonneg hA_row hy
  have hpos : 0 < hilbertProjRatio (A *ᵥ x) (A *ᵥ y) :=
    zero_lt_one.trans_le (one_le_hilbertProjRatio hAx hAy)
  have hle : hilbertProjRatio (A *ᵥ x) (A *ᵥ y) ≤ hilbertProjRatio x y := by
    linarith [hilbertProjRatio_mulVec_sub_one_le hA_nonneg hA_row hx hy]
  rw [hilbertProjDist_def, hilbertProjDist_def]
  exact Real.log_le_log hpos hle

/-- Birkhoff's sharp projective ratio bound: for `1 ≤ M_{α, β} ≤ K` and positive `x, y`,
`R(M x, M y) ≤ ((K √R(x, y) + 1) / (K + √R(x, y)))²`. -/
theorem hilbertProjRatio_mulVec_le_birkhoff {M : Matrix 𝒜 𝒜 ℝ} {K : ℝ}
    (hM : ∀ α β, 1 ≤ M α β ∧ M α β ≤ K) {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x)
    (hy : IsPosLengthVec y) :
    hilbertProjRatio (M *ᵥ x) (M *ᵥ y) ≤
      ((K * Real.sqrt (hilbertProjRatio x y) + 1) /
        (K + Real.sqrt (hilbertProjRatio x y))) ^ 2 := by
  obtain ⟨α₀⟩ := ‹Nonempty 𝒜›
  have hK1 : 1 ≤ K := (hM α₀ α₀).1.trans (hM α₀ α₀).2
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let f : 𝒜 → ℝ := fun β ↦ x β / y β
  let rMin := Finset.univ.inf' Finset.univ_nonempty f
  let rMax := Finset.univ.sup' Finset.univ_nonempty f
  have hrMin_pos : 0 < rMin := inf_div_pos hx hy
  have hR_ge : 1 ≤ hilbertProjRatio x y := one_le_hilbertProjRatio hx hy
  set s : ℝ := Real.sqrt (hilbertProjRatio x y)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hR_ge
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hs_sq : s ^ 2 = rMax / rMin := by
    rw [Real.sq_sqrt (zero_le_one.trans hR_ge), hilbertProjRatio_def]
  have hrMax_eq : rMax = s ^ 2 * rMin := ((eq_div_iff hrMin_pos.ne').mp hs_sq).symm
  have hle_r : rMin ≤ rMax :=
    (Finset.inf'_le f (Finset.mem_univ α₀)).trans (Finset.le_sup' f (Finset.mem_univ α₀))
  rcases eq_or_lt_of_le hle_r with heq | hlt
  · have hR1 : hilbertProjRatio x y = 1 := by
      rw [hilbertProjRatio_def]
      change rMax / rMin = 1
      rw [← heq, div_self hrMin_pos.ne']
    have hs_eq1 : s = 1 := by rw [show s = Real.sqrt (hilbertProjRatio x y) from rfl, hR1,
      Real.sqrt_one]
    have hxy_eq : x = rMin • y := by
      obtain ⟨c, _, hc⟩ := (hilbertProjRatio_eq_one_iff hx hy).mp hR1
      have hcf : c = rMin := by
        have h1 : f α₀ = c := by
          simp only [f, hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ c (hy α₀).ne']
        exact le_antisymm (h1 ▸ (Finset.le_sup' f (Finset.mem_univ α₀)).trans_eq heq.symm)
          (h1 ▸ Finset.inf'_le f (Finset.mem_univ α₀))
      exact hcf ▸ hc
    have hMxy : M *ᵥ x = rMin • (M *ᵥ y) := by rw [hxy_eq, Matrix.mulVec_smul]
    have hMy : IsPosLengthVec (M *ᵥ y) := isPosLengthVec_mulVec_of_one_le
      (fun α β ↦ (hM α β).1) hy.nonneg (fun hc ↦ (hy α₀).ne' (congrFun hc α₀))
    have hMx : IsPosLengthVec (M *ᵥ x) := hMxy ▸ fun α ↦ mul_pos hrMin_pos (hMy α)
    have hMR1 : hilbertProjRatio (M *ᵥ x) (M *ᵥ y) = 1 :=
      (hilbertProjRatio_eq_one_iff hMx hMy).mpr ⟨rMin, hrMin_pos, hMxy⟩
    rw [hMR1, hs_eq1, mul_one, div_self (by linarith : K + 1 ≠ 0), one_pow]
  · let u : 𝒜 → ℝ := fun β ↦ x β - rMin * y β
    let v : 𝒜 → ℝ := fun β ↦ rMax * y β - x β
    have hu_nn : ∀ β, 0 ≤ u β := fun β ↦
      sub_nonneg.mpr ((le_div_iff₀ (hy β)).mp (Finset.inf'_le f (Finset.mem_univ β)))
    have hv_nn : ∀ β, 0 ≤ v β := fun β ↦
      sub_nonneg.mpr ((div_le_iff₀ (hy β)).mp (Finset.le_sup' f (Finset.mem_univ β)))
    obtain ⟨βMax, _, hβMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    obtain ⟨βMin, _, hβMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    have hu_pos_at : 0 < u βMax := by
      have h1 : x βMax = rMax * y βMax := (div_eq_iff (hy βMax).ne').mp hβMax.symm
      dsimp only [u]; rw [h1]; nlinarith [hy βMax]
    have hv_pos_at : 0 < v βMin := by
      have h1 : x βMin = rMin * y βMin := (div_eq_iff (hy βMin).ne').mp hβMin.symm
      dsimp only [v]; rw [h1]; nlinarith [hy βMin]
    let U : ℝ := ∑ β, u β
    let V : ℝ := ∑ β, v β
    have hU_pos : 0 < U := Finset.sum_pos' (fun β _ ↦ hu_nn β) ⟨βMax, Finset.mem_univ _, hu_pos_at⟩
    have hV_pos : 0 < V := Finset.sum_pos' (fun β _ ↦ hv_nn β) ⟨βMin, Finset.mem_univ _, hv_pos_at⟩
    have hM_bd : ∀ (w : 𝒜 → ℝ), (∀ β, 0 ≤ w β) → ∀ α,
        (∑ β, w β) ≤ (M *ᵥ w) α ∧ (M *ᵥ w) α ≤ K * ∑ β, w β := fun w hw α ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact ⟨Finset.sum_le_sum fun β _ ↦ by
          simpa using mul_le_mul_of_nonneg_right (hM α β).1 (hw β),
        Finset.sum_le_sum fun β _ ↦ mul_le_mul_of_nonneg_right (hM α β).2 (hw β)⟩
    have hMu_bd := hM_bd u hu_nn
    have hMv_bd := hM_bd v hv_nn
    let t : ℝ := K * (U / V)
    have ht_pos : 0 < t := mul_pos hK_pos (div_pos hU_pos hV_pos)
    have hratio_eq : ∀ α, (M *ᵥ x) α / (M *ᵥ y) α =
        rMin * ((s ^ 2 * ((M *ᵥ u) α / (M *ᵥ v) α) + 1) / (((M *ᵥ u) α / (M *ᵥ v) α) + 1)) := by
      intro α
      have hMv_pos : 0 < (M *ᵥ v) α := hV_pos.trans_le (hMv_bd α).1
      have hMu_pos : 0 < (M *ᵥ u) α := hU_pos.trans_le (hMu_bd α).1
      have hdiff_ne : rMax - rMin ≠ 0 := (sub_pos.mpr hlt).ne'
      have hMy_eq : (rMax - rMin) * (M *ᵥ y) α = (M *ᵥ u) α + (M *ᵥ v) α := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun β _ ↦ by dsimp only [u, v]; ring
      have hMx_eq : (rMax - rMin) * (M *ᵥ x) α = rMax * (M *ᵥ u) α + rMin * (M *ᵥ v) α := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun β _ ↦ by dsimp only [u, v]; ring
      have hMy_pos : 0 < (M *ᵥ y) α := isPosLengthVec_mulVec_of_one_le (fun a b ↦ (hM a b).1)
        hy.nonneg (fun hc ↦ (hy α₀).ne' (congrFun hc α₀)) α
      have h1 : (M *ᵥ x) α / (M *ᵥ y) α =
          (rMax * (M *ᵥ u) α + rMin * (M *ᵥ v) α) / ((M *ᵥ u) α + (M *ᵥ v) α) := by
        rw [← hMx_eq, ← hMy_eq, mul_div_mul_left _ _ hdiff_ne]
      rw [h1, hrMax_eq]
      have hden1 : (M *ᵥ u) α + (M *ᵥ v) α ≠ 0 := (add_pos hMu_pos hMv_pos).ne'
      have hden2 : (M *ᵥ u) α / (M *ᵥ v) α + 1 ≠ 0 :=
        (add_pos (div_pos hMu_pos hMv_pos) one_pos).ne'
      field_simp [hMv_pos.ne', hden1, hden2]
    have hg_mono : ∀ {a b : ℝ}, 0 < a → a ≤ b →
        (s ^ 2 * a + 1) / (a + 1) ≤ (s ^ 2 * b + 1) / (b + 1) := by
      intro a b ha hab
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hs2 : 0 ≤ s ^ 2 - 1 := by nlinarith
      nlinarith
    have hlow_pos : 0 < rMin * ((s ^ 2 * (t / K ^ 2) + 1) / (t / K ^ 2 + 1)) :=
      mul_pos hrMin_pos (div_pos (by positivity) (by positivity))
    have hrat_le : hilbertProjRatio (M *ᵥ x) (M *ᵥ y) ≤
        (rMin * ((s ^ 2 * t + 1) / (t + 1))) /
          (rMin * ((s ^ 2 * (t / K ^ 2) + 1) / (t / K ^ 2 + 1))) :=
      hilbertProjRatio_le_of_bounds' hlow_pos fun α ↦ by
        have hMv_pos : 0 < (M *ᵥ v) α := hV_pos.trans_le (hMv_bd α).1
        have hθ_lo : t / K ^ 2 ≤ (M *ᵥ u) α / (M *ᵥ v) α := by
          have htK : t / K ^ 2 = U / (K * V) := by
            dsimp only [t]; field_simp [hK_pos.ne', hV_pos.ne']
          rw [htK]
          exact (div_le_div_of_nonneg_right (hMu_bd α).1 (mul_pos hK_pos hV_pos).le).trans
            (div_le_div_of_nonneg_left (hU_pos.le.trans (hMu_bd α).1) hMv_pos (hMv_bd α).2)
        have hθ_hi : (M *ᵥ u) α / (M *ᵥ v) α ≤ t := by
          have htK : t = (K * U) / V := by dsimp only [t]; ring
          rw [htK]
          exact (div_le_div_of_nonneg_right (hMu_bd α).2 hMv_pos.le).trans
            (div_le_div_of_nonneg_left (mul_pos hK_pos hU_pos).le hV_pos (hMv_bd α).1)
        rw [hratio_eq α]
        exact ⟨mul_le_mul_of_nonneg_left (hg_mono (div_pos ht_pos (sq_pos_of_pos hK_pos)) hθ_lo)
            hrMin_pos.le,
          mul_le_mul_of_nonneg_left (hg_mono (div_pos (hU_pos.trans_le (hMu_bd α).1) hMv_pos) hθ_hi)
            hrMin_pos.le⟩
    refine hrat_le.trans ?_
    rw [mul_div_mul_left _ _ hrMin_pos.ne', div_pow]
    have hden_lhs : (s ^ 2 * (t / K ^ 2) + 1) / (t / K ^ 2 + 1) =
        (t * s ^ 2 + K ^ 2) / (t + K ^ 2) := by
      have hK2 : K ^ 2 ≠ 0 := (sq_pos_of_pos hK_pos).ne'
      field_simp [hK2]
    rw [hden_lhs, div_div_div_eq]
    have hd1 : 0 < (t + 1) * (t * s ^ 2 + K ^ 2) := by positivity
    have hd2 : 0 < (K + s) ^ 2 := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have hid : (K * s + 1) ^ 2 * ((t + 1) * (t * s ^ 2 + K ^ 2)) -
        (s ^ 2 * t + 1) * (t + K ^ 2) * (K + s) ^ 2 =
        (K ^ 2 - 1) * (s ^ 2 - 1) * (K - t * s) ^ 2 := by ring
    have hnn : 0 ≤ (K ^ 2 - 1) * (s ^ 2 - 1) * (K - t * s) ^ 2 :=
      mul_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (sq_nonneg _)
    linarith

private lemma log_birkhoff_ratio_le {K u : ℝ} (hK : 1 ≤ K) (hu : 0 ≤ u) :
    Real.log ((K * Real.exp u + 1) / (K + Real.exp u)) ≤ ((K - 1) / (K + 1)) * u := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (K * Real.exp t + 1) - Real.log (K + Real.exp t) -
    ((K - 1) / (K + 1)) * t
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      ((K * Real.exp t) / (K * Real.exp t + 1) - Real.exp t / (K + Real.exp t) -
        (K - 1) / (K + 1)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ K * Real.exp s + 1) (K * Real.exp t) t := by
      simpa using ((Real.hasDerivAt_exp t).const_mul K).add_const 1
    have h2 : HasDerivAt (fun s ↦ K + Real.exp s) (Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_add K
    have h3 : HasDerivAt (fun s ↦ ((K - 1) / (K + 1)) * s) ((K - 1) / (K + 1)) t := by
      simpa using (hasDerivAt_id t).const_mul ((K - 1) / (K + 1))
    exact ((h1.log (by positivity)).sub (h2.log (by positivity))).sub h3
  have hanti : Antitone φ := antitone_of_deriv_nonpos
    (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
      rw [(hderiv t).deriv]
      have hA : 0 < K * Real.exp t + 1 := by positivity
      have hB : 0 < K + Real.exp t := by positivity
      have hC : 0 < K + 1 := by linarith
      have hEq : (K * Real.exp t) / (K * Real.exp t + 1) - Real.exp t / (K + Real.exp t) -
          (K - 1) / (K + 1) =
          -((K - 1) * K * (Real.exp t - 1) ^ 2) /
            ((K * Real.exp t + 1) * (K + Real.exp t) * (K + 1)) := by
        field_simp [hA.ne', hB.ne', hC.ne']; ring
      rw [hEq]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by linarith) hK_pos.le) (sq_nonneg _)))
        (by positivity)
  have hle : φ u ≤ φ 0 := hanti hu
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at hle
  have hlog : Real.log ((K * Real.exp u + 1) / (K + Real.exp u)) =
      Real.log (K * Real.exp u + 1) - Real.log (K + Real.exp u) :=
    Real.log_div (by positivity) (by positivity)
  dsimp only [φ] at hle
  linarith

/-- Birkhoff strict log-contraction: if `1 ≤ M_{α, β} ≤ K`, then
`d_p(M x, M y) ≤ ((K - 1) / (K + 1)) * d_p(x, y)` for all `x, y ∈ ℝ_{>0}^𝒜`. -/
theorem hilbertProjDist_mulVec_contraction {M : Matrix 𝒜 𝒜 ℝ} {K : ℝ}
    (hM : ∀ α β, 1 ≤ M α β ∧ M α β ≤ K) {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x)
    (hy : IsPosLengthVec y) :
    hilbertProjDist (M *ᵥ x) (M *ᵥ y) ≤ ((K - 1) / (K + 1)) * hilbertProjDist x y := by
  obtain ⟨α₀⟩ := ‹Nonempty 𝒜›
  have hK1 : 1 ≤ K := (hM α₀ α₀).1.trans (hM α₀ α₀).2
  have hMx : IsPosLengthVec (M *ᵥ x) := isPosLengthVec_mulVec_of_one_le (fun α β ↦ (hM α β).1)
    hx.nonneg (fun hc ↦ (hx α₀).ne' (congrFun hc α₀))
  have hMy : IsPosLengthVec (M *ᵥ y) := isPosLengthVec_mulVec_of_one_le (fun α β ↦ (hM α β).1)
    hy.nonneg (fun hc ↦ (hy α₀).ne' (congrFun hc α₀))
  have hMR_pos : 0 < hilbertProjRatio (M *ᵥ x) (M *ᵥ y) :=
    zero_lt_one.trans_le (one_le_hilbertProjRatio hMx hMy)
  have hR_pos : 0 < hilbertProjRatio x y :=
    zero_lt_one.trans_le (one_le_hilbertProjRatio hx hy)
  let u : ℝ := hilbertProjDist x y / 2
  have hu_nn : 0 ≤ u := div_nonneg (hilbertProjDist_nonneg hx hy) two_pos.le
  have hsqrt : Real.sqrt (hilbertProjRatio x y) = Real.exp u := by
    refine (Real.sqrt_eq_iff_eq_sq hR_pos.le (Real.exp_pos u).le).mpr ?_
    rw [← Real.exp_nat_mul, show (2 : ℕ) * u = hilbertProjDist x y by dsimp only [u]; ring,
      hilbertProjDist_def, Real.exp_log hR_pos]
  have hbirk := hilbertProjRatio_mulVec_le_birkhoff hM hx hy
  rw [hsqrt] at hbirk
  have hlog_le : hilbertProjDist (M *ᵥ x) (M *ᵥ y) ≤
      2 * Real.log ((K * Real.exp u + 1) / (K + Real.exp u)) := by
    rw [hilbertProjDist_def]
    calc Real.log (hilbertProjRatio (M *ᵥ x) (M *ᵥ y))
        ≤ Real.log (((K * Real.exp u + 1) / (K + Real.exp u)) ^ 2) :=
          Real.log_le_log hMR_pos hbirk
      _ = 2 * Real.log ((K * Real.exp u + 1) / (K + Real.exp u)) := by
          rw [Real.log_pow]; norm_num
  have hcalc := log_birkhoff_ratio_le hK1 hu_nn
  have h2u : 2 * (((K - 1) / (K + 1)) * u) = ((K - 1) / (K + 1)) * hilbertProjDist x y := by
    dsimp only [u]; ring
  linarith

end BirkhoffContraction

section NormEquivalence

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Coordinatewise deviation on the unit simplex `Δ_𝒜` bounded by `(exp d_p(x, y) - 1) * y α`. -/
theorem abs_sub_le_exp_hilbertProjDist_sub_one_mul {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x)
    (hy : IsPosLengthVec y) (hx1 : ietTotalLength x = 1) (hy1 : ietTotalLength y = 1) (α : 𝒜) :
    |x α - y α| ≤ (Real.exp (hilbertProjDist x y) - 1) * y α := by
  let f : 𝒜 → ℝ := fun β ↦ x β / y β
  let rMin := Finset.univ.inf' Finset.univ_nonempty f
  let rMax := Finset.univ.sup' Finset.univ_nonempty f
  have hrMin_pos : 0 < rMin := inf_div_pos hx hy
  have hbd : ∀ β, rMin * y β ≤ x β ∧ x β ≤ rMax * y β := fun β ↦
    ⟨(le_div_iff₀ (hy β)).mp (Finset.inf'_le f (Finset.mem_univ β)),
      (div_le_iff₀ (hy β)).mp (Finset.le_sup' f (Finset.mem_univ β))⟩
  have hrMin_le1 : rMin ≤ 1 := by
    have h1 : rMin * ∑ β, y β ≤ ∑ β, x β := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun β _ ↦ (hbd β).1
    rw [ietTotalLength_apply] at hx1 hy1; nlinarith
  have h1_le_rMax : 1 ≤ rMax := by
    have h1 : ∑ β, x β ≤ rMax * ∑ β, y β := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun β _ ↦ (hbd β).2
    rw [ietTotalLength_apply] at hx1 hy1; nlinarith
  have hR_ge : 1 ≤ hilbertProjRatio x y := one_le_hilbertProjRatio hx hy
  have hexp : Real.exp (hilbertProjDist x y) = hilbertProjRatio x y := by
    rw [hilbertProjDist_def, Real.exp_log (zero_lt_one.trans_le hR_ge)]
  rw [hexp]
  have hR_eq : hilbertProjRatio x y = rMax / rMin := hilbertProjRatio_def x y
  have hrMax_le_R : rMax ≤ hilbertProjRatio x y := by
    rw [hR_eq, le_div_iff₀ hrMin_pos]; nlinarith
  have hinvR_le_rMin : (hilbertProjRatio x y)⁻¹ ≤ rMin := by
    rw [hR_eq, inv_div, div_le_iff₀ (zero_lt_one.trans_le h1_le_rMax)]; nlinarith
  have hsub_le : 1 - rMin ≤ hilbertProjRatio x y - 1 := by
    have h1 : 1 - (hilbertProjRatio x y)⁻¹ ≤ hilbertProjRatio x y - 1 := by
      have hR_pos : 0 < hilbertProjRatio x y := zero_lt_one.trans_le hR_ge
      have hmul : (hilbertProjRatio x y - 1) ^ 2 ≥ 0 := sq_nonneg _
      have h2 : 1 - (hilbertProjRatio x y)⁻¹ =
          (hilbertProjRatio x y - 1) / hilbertProjRatio x y := by
        field_simp [hR_pos.ne']
      rw [h2]
      exact div_le_self (sub_nonneg.mpr hR_ge) hR_ge
    linarith
  rw [abs_sub_le_iff]
  constructor
  · nlinarith [(hbd α).2, hy α]
  · nlinarith [(hbd α).1, hy α]

/-- Sup-norm deviation on the unit simplex `Δ_𝒜` bounded by `exp d_p(x, y) - 1`. -/
theorem norm_sub_le_exp_hilbertProjDist_sub_one {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x)
    (hy : IsPosLengthVec y) (hx1 : ietTotalLength x = 1) (hy1 : ietTotalLength y = 1) :
    ‖x - y‖ ≤ Real.exp (hilbertProjDist x y) - 1 := by
  have hexp_ge : 1 ≤ Real.exp (hilbertProjDist x y) :=
    Real.one_le_exp (hilbertProjDist_nonneg hx hy)
  refine (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hexp_ge)).mpr fun α ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hy_le1 : y α ≤ 1 := by
    have h := Finset.single_le_sum (fun β _ ↦ (hy β).le) (Finset.mem_univ α)
    rw [ietTotalLength_apply] at hy1; linarith
  exact (abs_sub_le_exp_hilbertProjDist_sub_one_mul hx hy hx1 hy1 α).trans
    (mul_le_of_le_one_right (sub_nonneg.mpr hexp_ge) hy_le1)

/-- Quantitative Lipschitz bound `‖x - y‖ ≤ exp D * d_p(x, y)` on `Δ_𝒜` when `d_p(x, y) ≤ D`. -/
theorem norm_sub_le_mul_hilbertProjDist_of_dist_le {x y : 𝒜 → ℝ} (hx : IsPosLengthVec x)
    (hy : IsPosLengthVec y) (hx1 : ietTotalLength x = 1) (hy1 : ietTotalLength y = 1) {D : ℝ}
    (hD : hilbertProjDist x y ≤ D) :
    ‖x - y‖ ≤ Real.exp D * hilbertProjDist x y := by
  set d := hilbertProjDist x y
  have hd_nn : 0 ≤ d := hilbertProjDist_nonneg hx hy
  have hexp_sub : Real.exp d - 1 ≤ Real.exp d * d := by
    have h1 := Real.add_one_le_exp (-d)
    have h2 : (-d + 1) * Real.exp d ≤ Real.exp (-d) * Real.exp d :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos d).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  exact (norm_sub_le_exp_hilbertProjDist_sub_one hx hy hx1 hy1).trans
    (hexp_sub.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hD) hd_nn))

private lemma abs_log_sub_log_le {c₀ a b : ℝ} (hc₀ : 0 < c₀) (ha : c₀ ≤ a) (hb : c₀ ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c₀ := by
  have h1 : ∀ {u v : ℝ}, c₀ ≤ u → c₀ ≤ v → Real.log u - Real.log v ≤ |u - v| / c₀ := by
    intro u v hu hv
    have hu_pos : 0 < u := hc₀.trans_le hu
    have hv_pos : 0 < v := hc₀.trans_le hv
    rcases le_or_gt u v with huv | hvu
    · exact (sub_nonpos.mpr (Real.log_le_log hu_pos huv)).trans
        (div_nonneg (abs_nonneg _) hc₀.le)
    · rw [← Real.log_div hu_pos.ne' hv_pos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)).trans ?_
      have hsub : u / v - 1 = (u - v) / v := by field_simp [hv_pos.ne']
      rw [hsub, abs_of_pos (sub_pos.mpr hvu)]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hvu.le) hc₀ hv
  rw [abs_sub_le_iff]
  exact ⟨h1 ha hb, by simpa only [abs_sub_comm] using h1 hb ha⟩

/-- Uniform lower-coordinate comparison: if `c₀ ≤ x α` and `c₀ ≤ y α` for all `α` (`0 < c₀`), then
`d_p(x, y) ≤ (2 / c₀) * ‖x - y‖`. -/
theorem hilbertProjDist_le_of_lower_bound {c₀ : ℝ} (hc₀ : 0 < c₀) {x y : 𝒜 → ℝ}
    (hx : ∀ α, c₀ ≤ x α) (hy : ∀ α, c₀ ≤ y α) :
    hilbertProjDist x y ≤ (2 / c₀) * ‖x - y‖ := by
  let f : 𝒜 → ℝ := fun α ↦ x α / y α
  obtain ⟨α₁, _, hα₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  obtain ⟨α₂, _, hα₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  have hx_pos : ∀ α, 0 < x α := fun α ↦ hc₀.trans_le (hx α)
  have hy_pos : ∀ α, 0 < y α := fun α ↦ hc₀.trans_le (hy α)
  have hlog : hilbertProjDist x y =
      (Real.log (x α₁) - Real.log (y α₁)) - (Real.log (x α₂) - Real.log (y α₂)) := by
    rw [hilbertProjDist_def, hilbertProjRatio_def, hα₁, hα₂]
    dsimp only [f]
    rw [Real.log_div (div_pos (hx_pos α₁) (hy_pos α₁)).ne' (div_pos (hx_pos α₂) (hy_pos α₂)).ne',
      Real.log_div (hx_pos α₁).ne' (hy_pos α₁).ne',
      Real.log_div (hx_pos α₂).ne' (hy_pos α₂).ne']
  have h1 := (abs_log_sub_log_le hc₀ (hx α₁) (hy α₁)).trans
    (div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) α₁)
      hc₀.le)
  have h2 := (abs_log_sub_log_le hc₀ (hx α₂) (hy α₂)).trans
    (div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) α₂)
      hc₀.le)
  have hle1 : Real.log (x α₁) - Real.log (y α₁) ≤ |Real.log (x α₁) - Real.log (y α₁)| :=
    le_abs_self _
  have hle2 : -(Real.log (x α₂) - Real.log (y α₂)) ≤ |Real.log (x α₂) - Real.log (y α₂)| :=
    neg_le_abs _
  rw [hlog]
  calc (Real.log (x α₁) - Real.log (y α₁)) - (Real.log (x α₂) - Real.log (y α₂))
      ≤ ‖x - y‖ / c₀ + ‖x - y‖ / c₀ := by linarith
    _ = (2 / c₀) * ‖x - y‖ := by ring

/-- Bi-Lipschitz equivalence and bounded Hilbert diameter on compact subsets of the unit simplex
`Δ_𝒜`. -/
theorem exists_pos_hilbertProjDist_equiv_norm_on_compact {K : Set (𝒜 → ℝ)} (hK : IsCompact K)
    (hK_sub : ∀ x ∈ K, IsPosLengthVec x ∧ ietTotalLength x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      C⁻¹ * ‖x - y‖ ≤ hilbertProjDist x y ∧ hilbertProjDist x y ≤ C * ‖x - y‖ ∧
        hilbertProjDist x y ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ hx ↦ hx.elim⟩
  have hmin : ∀ α : 𝒜, ∃ x ∈ K, IsMinOn (fun v : 𝒜 → ℝ ↦ v α) K x := fun α ↦
    hK.exists_isMinOn hKne (continuous_apply α).continuousOn
  choose xmin hxmin_mem hxmin_min using hmin
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun α ↦ xmin α α
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun α _ ↦
    (hK_sub (xmin α) (hxmin_mem α)).1 α
  have hlow : ∀ x ∈ K, ∀ α, c₀ ≤ x α := fun x hx α ↦
    (Finset.inf'_le (fun β ↦ xmin β β) (Finset.mem_univ α)).trans (hxmin_min α hx)
  obtain ⟨x₀, hx₀⟩ := hKne
  obtain ⟨α₀⟩ := ‹Nonempty 𝒜›
  have hc₀_le1 : c₀ ≤ 1 := by
    have h1 : x₀ α₀ ≤ 1 := by
      have h := Finset.single_le_sum (fun β _ ↦ ((hK_sub x₀ hx₀).1 β).le) (Finset.mem_univ α₀)
      have hx0 := (hK_sub x₀ hx₀).2; rw [ietTotalLength_apply] at hx0; linarith
    exact (hlow x₀ hx₀ α₀).trans h1
  let D : ℝ := Real.log (1 / c₀ ^ 2)
  let C : ℝ := 2 / c₀ ^ 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun x hx y hy ↦ ?_⟩
  have hx_pos := (hK_sub x hx).1
  have hy_pos := (hK_sub y hy).1
  have hx1 := (hK_sub x hx).2
  have hy1 := (hK_sub y hy).2
  have hdist_le_D : hilbertProjDist x y ≤ D := by
    have hrat : hilbertProjRatio x y ≤ 1 / c₀ ^ 2 := by
      refine (hilbertProjRatio_le_of_bounds' hc₀_pos (b := 1 / c₀) fun α ↦ ?_).trans_eq ?_
      · have hx_le1 : x α ≤ 1 := by
          have h := Finset.single_le_sum (fun β _ ↦ (hx_pos β).le) (Finset.mem_univ α)
          rw [ietTotalLength_apply] at hx1; linarith
        have hy_le1 : y α ≤ 1 := by
          have h := Finset.single_le_sum (fun β _ ↦ (hy_pos β).le) (Finset.mem_univ α)
          rw [ietTotalLength_apply] at hy1; linarith
        exact ⟨(le_div_iff₀ (hy_pos α)).mpr (by nlinarith [hlow x hx α]),
          (div_le_div_of_nonneg_right hx_le1 (hy_pos α).le).trans
            (div_le_div_of_nonneg_left zero_le_one hc₀_pos (hlow y hy α))⟩
      · field_simp [hc₀_pos.ne']
    rw [hilbertProjDist_def]
    exact Real.log_le_log (zero_lt_one.trans_le (one_le_hilbertProjRatio hx_pos hy_pos)) hrat
  have hD_le_C : D ≤ C := by
    have h1 : D ≤ 1 / c₀ ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : 1 / c₀ ^ 2 ≤ 2 / c₀ ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg c₀)
    dsimp only [C]
    linarith
  have hnorm_le : ‖x - y‖ ≤ C * hilbertProjDist x y := by
    have h1 := norm_sub_le_mul_hilbertProjDist_of_dist_le hx_pos hy_pos hx1 hy1 hdist_le_D
    have hexpD : Real.exp D = 1 / c₀ ^ 2 := Real.exp_log (by positivity)
    rw [hexpD] at h1
    have hleC : 1 / c₀ ^ 2 ≤ C :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg c₀)
    exact h1.trans (mul_le_mul_of_nonneg_right hleC (hilbertProjDist_nonneg hx_pos hy_pos))
  have hlower : C⁻¹ * ‖x - y‖ ≤ hilbertProjDist x y := by
    rw [inv_mul_le_iff₀ hC_pos]; exact hnorm_le
  have hupper : hilbertProjDist x y ≤ C * ‖x - y‖ := by
    have h1 := hilbertProjDist_le_of_lower_bound hc₀_pos (hlow x hx) (hlow y hy)
    have h2 : 2 / c₀ ≤ C := by
      dsimp only [C]
      rw [div_le_div_iff₀ hc₀_pos (sq_pos_of_pos hc₀_pos)]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  exact ⟨hlower, hupper, hdist_le_D.trans hD_le_C⟩

end NormEquivalence

section Witnesses

/-- Nontrivial `Fin 2` witness exhibiting strict Birkhoff log-contraction, strict positivity of the
contracted Hilbert distance, and quantitative norm comparison on the unit simplex `Δ_{Fin 2}`. -/
theorem exists_fin_two_hilbertProjDist_contraction_and_norm_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) (x y : Fin 2 → ℝ),
      (∀ α β, 1 ≤ M α β ∧ M α β ≤ K) ∧
      IsPosLengthVec x ∧ IsPosLengthVec y ∧
      ietTotalLength x = 1 ∧ ietTotalLength y = 1 ∧
      0 < hilbertProjDist (M *ᵥ x) (M *ᵥ y) ∧
      hilbertProjDist (M *ᵥ x) (M *ᵥ y) ≤ ((K - 1) / (K + 1)) * hilbertProjDist x y ∧
      ((K - 1) / (K + 1)) * hilbertProjDist x y < hilbertProjDist x y ∧
      0 < ‖x - y‖ ∧ ‖x - y‖ ≤ Real.exp (hilbertProjDist x y) - 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
  let K : ℝ := 2
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then (2 : ℝ) / 3 else 1 / 3
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) / 3 else 2 / 3
  have hM : ∀ α β, 1 ≤ M α β ∧ M α β ≤ K := fun α β ↦ by
    fin_cases α <;> fin_cases β <;> simp [M, K]
  have hx : IsPosLengthVec x := fun i ↦ by fin_cases i <;> simp [x]
  have hy : IsPosLengthVec y := fun i ↦ by fin_cases i <;> simp [y]
  have hx1 : ietTotalLength x = 1 := by
    rw [ietTotalLength_apply, Fin.sum_univ_two]; simp [x]; norm_num
  have hy1 : ietTotalLength y = 1 := by
    rw [ietTotalLength_apply, Fin.sum_univ_two]; simp [y]; norm_num
  have hMx : IsPosLengthVec (M *ᵥ x) := isPosLengthVec_mulVec_of_one_le (fun α β ↦ (hM α β).1)
    hx.nonneg (fun hc ↦ (hx 0).ne' (congrFun hc 0))
  have hMy : IsPosLengthVec (M *ᵥ y) := isPosLengthVec_mulVec_of_one_le (fun α β ↦ (hM α β).1)
    hy.nonneg (fun hc ↦ (hy 0).ne' (congrFun hc 0))
  have hMx0 : (M *ᵥ x) 0 = 5 / 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, x]; norm_num
  have hMx1 : (M *ᵥ x) 1 = 4 / 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, x]; norm_num
  have hMy0 : (M *ᵥ y) 0 = 4 / 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, y]; norm_num
  have hMy1 : (M *ᵥ y) 1 = 5 / 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, y]; norm_num
  have hdist_M_ne : hilbertProjDist (M *ᵥ x) (M *ᵥ y) ≠ 0 := by
    rw [ne_eq, hilbertProjDist_eq_zero_iff hMx hMy]
    rintro ⟨c, _, hc⟩
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, hMx0, hMx1, hMy0, hMy1] at h0 h1
    linarith
  have hdist_M_pos : 0 < hilbertProjDist (M *ᵥ x) (M *ᵥ y) :=
    lt_of_le_of_ne (hilbertProjDist_nonneg hMx hMy) hdist_M_ne.symm
  have hdist_xy_ne : hilbertProjDist x y ≠ 0 := by
    rw [ne_eq, hilbertProjDist_eq_zero_iff_eq_of_ietTotalLength_eq_one hx hy hx1 hy1]
    intro h
    have h0 := congrFun h 0; simp [x, y] at h0; norm_num at h0
  have hdist_xy_pos : 0 < hilbertProjDist x y :=
    lt_of_le_of_ne (hilbertProjDist_nonneg hx hy) hdist_xy_ne.symm
  have hcontr := hilbertProjDist_mulVec_contraction hM hx hy
  have hstrict : ((K - 1) / (K + 1)) * hilbertProjDist x y < hilbertProjDist x y := by
    dsimp only [K]; nlinarith
  have hnorm_pos : 0 < ‖x - y‖ := by
    refine norm_pos_iff.mpr fun h ↦ ?_
    have h0 := congrFun (sub_eq_zero.mp h) 0; simp [x, y] at h0; norm_num at h0
  exact ⟨M, K, x, y, hM, hx, hy, hx1, hy1, hdist_M_pos, hcontr, hstrict, hnorm_pos,
    norm_sub_le_exp_hilbertProjDist_sub_one hx hy hx1 hy1⟩

end Witnesses

end Dynamics
