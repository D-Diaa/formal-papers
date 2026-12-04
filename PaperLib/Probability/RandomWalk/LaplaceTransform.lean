module

public import PaperLib.Probability.RandomWalk.GroupConvolution

import PaperLib.Analysis.Asymptotics.SlowDivergence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Laplace Transform and Unique Minimizer on Free Abelian Groups

This module develops the exponential-character Laplace transform
$\varphi_\omega(v) = \sum_{m \in \mathbb{Z}^k} \mathrm{e}^{\langle v, m \rangle} \omega(m)$
for random walks $\omega \in \mathcal{P}(\mathrm{Multiplicative}(\mathrm{Fin}\ k \to \mathbb{Z}))$,
its lower semicontinuity, coercivity for non-degenerate walks, strict convexity, and the
existence and uniqueness of its global minimizer `PMF.laplaceMinimizer`.

## Main declarations

- `PMF.expChar`, `PMF.expChar_def`, `PMF.expChar_apply`, `PMF.expChar_pos`, `PMF.expChar_zero`,
  `PMF.expChar_add`.
- `PMF.laplaceTransform`, `PMF.laplaceTransform_def`, `PMF.laplaceTransform_zero`,
  `PMF.laplaceTransform_pos`, `PMF.laplaceTransform_ne_zero`,
  `PMF.laplaceTransform_lt_top_iff_summable`, `PMF.toReal_laplaceTransform_eq_tsum`,
  `PMF.expTiltNorm_expChar_eq_toReal_laplaceTransform`, `PMF.laplaceTransform_expTilt_expChar`.
- `PMF.lowerSemicontinuous_laplaceTransform`, `PMF.tendsto_laplaceTransform_atTop`,
  `PMF.laplaceTransform_strictConvex_midpoint`, `PMF.existsUnique_isMinOn_laplaceTransform`,
  `PMF.laplaceMinimizer`, `PMF.laplaceTransform_laplaceMinimizer_le`,
  `PMF.eq_laplaceMinimizer_of_le`, `PMF.laplaceTransform_laplaceMinimizer_le_one`,
  `PMF.laplaceTransform_laplaceMinimizer_ne_top`, `PMF.laplaceTransform_laplaceMinimizer_eq_iInf`,
  `PMF.summable_toReal_mul_expChar_laplaceMinimizer`,
  `PMF.laplaceTransform_laplaceMinimizer_eq_one_iff_eq_zero`,
  `PMF.laplaceTransform_laplaceMinimizer_eq_one_iff_forall_one_le`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal Finset NNReal Pointwise

namespace PMF

section ExpCharAndLaplace

variable {k : ℕ}

/-- The exponential character `m ↦ exp (∑ i, v i * m_i)` on
`Multiplicative (Fin k → ℤ)` parameterized by `v : Fin k → ℝ`. -/
def expChar (v : Fin k → ℝ) : Multiplicative (Fin k → ℤ) →* ℝ where
  toFun m := Real.exp (∑ i : Fin k, v i * ((Multiplicative.toAdd m i : ℤ) : ℝ))
  map_one' := by simp
  map_mul' m₁ m₂ := by
    simp only [toAdd_mul, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
      Real.exp_add]

/-- Definitional unfolding of `PMF.expChar`. -/
theorem expChar_def (v : Fin k → ℝ) (m : Multiplicative (Fin k → ℤ)) :
    expChar v m = Real.exp (∑ i : Fin k, v i * ((Multiplicative.toAdd m i : ℤ) : ℝ)) := rfl

/-- Evaluation formula for `PMF.expChar`. -/
@[simp, grind =]
theorem expChar_apply (v : Fin k → ℝ) (m : Multiplicative (Fin k → ℤ)) :
    expChar v m = Real.exp (∑ i : Fin k, v i * ((Multiplicative.toAdd m i : ℤ) : ℝ)) := rfl

/-- `PMF.expChar` is strictly positive everywhere. -/
theorem expChar_pos (v : Fin k → ℝ) (m : Multiplicative (Fin k → ℤ)) :
    0 < expChar v m :=
  Real.exp_pos _

/-- At `v = 0`, `PMF.expChar` is identically `1`. -/
theorem expChar_zero (m : Multiplicative (Fin k → ℤ)) :
    expChar (0 : Fin k → ℝ) m = 1 := by
  simp

/-- Additivity in the parameter: `expChar (u + v) m = expChar u m * expChar v m`. -/
theorem expChar_add (u v : Fin k → ℝ) (m : Multiplicative (Fin k → ℤ)) :
    expChar (u + v) m = expChar u m * expChar v m := by
  simp only [expChar_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, Real.exp_add]

/-- The Laplace transform $\varphi_\omega(v) = \sum_{m \in \mathbb{Z}^k} e^{\langle v, m \rangle}
\omega(m)$ in $\overline{\mathbb{R}}_{\ge 0}$ for a probability mass function $\omega$ on
`Multiplicative (Fin k → ℤ)`. -/
def laplaceTransform (ω : PMF (Multiplicative (Fin k → ℤ))) (v : Fin k → ℝ) : ℝ≥0∞ :=
  ∑' m : Multiplicative (Fin k → ℤ), ENNReal.ofReal (expChar v m) * ω m

/-- Definitional unfolding of `PMF.laplaceTransform`. -/
theorem laplaceTransform_def (ω : PMF (Multiplicative (Fin k → ℤ))) (v : Fin k → ℝ) :
    laplaceTransform ω v =
      ∑' m : Multiplicative (Fin k → ℤ), ENNReal.ofReal (expChar v m) * ω m := rfl

/-- At `v = 0`, the Laplace transform equals `1`. -/
@[simp]
theorem laplaceTransform_zero (ω : PMF (Multiplicative (Fin k → ℤ))) :
    laplaceTransform ω 0 = 1 := by
  simp [laplaceTransform_def, ω.tsum_coe]

/-- The Laplace transform is strictly positive everywhere. -/
theorem laplaceTransform_pos (ω : PMF (Multiplicative (Fin k → ℤ))) (v : Fin k → ℝ) :
    0 < laplaceTransform ω v := by
  obtain ⟨m₀, hm₀⟩ := ω.support_nonempty
  have hm₀_pos : 0 < ENNReal.ofReal (expChar v m₀) * ω m₀ :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (expChar_pos v m₀)).ne'
      ((PMF.mem_support_iff _ _).mp hm₀)
  exact lt_of_lt_of_le hm₀_pos
    (le_tsum (fun m ↦ ENNReal.ofReal (expChar v m) * ω m) m₀)

/-- The Laplace transform is nonzero everywhere. -/
theorem laplaceTransform_ne_zero (ω : PMF (Multiplicative (Fin k → ℤ))) (v : Fin k → ℝ) :
    laplaceTransform ω v ≠ 0 :=
  (laplaceTransform_pos ω v).ne'

/-- Finiteness of `laplaceTransform ω v` is equivalent to real summability of
`m ↦ (ω m).toReal * expChar v m`. -/
theorem laplaceTransform_lt_top_iff_summable (ω : PMF (Multiplicative (Fin k → ℤ)))
    (v : Fin k → ℝ) :
    laplaceTransform ω v < ⊤ ↔
      Summable (fun m : Multiplicative (Fin k → ℤ) ↦ (ω m).toReal * expChar v m) := by
  let f : Multiplicative (Fin k → ℤ) → ℝ≥0 :=
    fun m ↦ ⟨(ω m).toReal * expChar v m,
      mul_nonneg ENNReal.toReal_nonneg (expChar_pos v m).le⟩
  have heq : (fun m ↦ ENNReal.ofReal (expChar v m) * ω m) = fun m ↦ (f m : ℝ≥0∞) := by
    funext m
    have hf : (f m : ℝ≥0∞) = ENNReal.ofReal ((ω m).toReal * expChar v m) :=
      (ENNReal.ofReal_eq_coe_nnreal (mul_nonneg ENNReal.toReal_nonneg (expChar_pos v m).le)).symm
    rw [hf, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ω.apply_ne_top m),
      mul_comm]
  rw [laplaceTransform_def, heq, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable]
  exact NNReal.summable_coe.symm

/-- Real evaluation of `laplaceTransform ω v` when finite. -/
theorem toReal_laplaceTransform_eq_tsum (ω : PMF (Multiplicative (Fin k → ℤ)))
    {v : Fin k → ℝ} (_hv : laplaceTransform ω v ≠ ⊤) :
    (laplaceTransform ω v).toReal =
      ∑' m : Multiplicative (Fin k → ℤ), (ω m).toReal * expChar v m := by
  rw [laplaceTransform_def, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun m ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (expChar_pos v m).le, mul_comm]
  · intro m
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ω.apply_ne_top m)

/-- The tilting normalization constant `expTiltNorm ω (expChar v)` equals
`(laplaceTransform ω v).toReal` when `laplaceTransform ω v ≠ ⊤`. -/
theorem expTiltNorm_expChar_eq_toReal_laplaceTransform (ω : PMF (Multiplicative (Fin k → ℤ)))
    {v : Fin k → ℝ} (hv : laplaceTransform ω v ≠ ⊤) :
    expTiltNorm ω (expChar v) = (laplaceTransform ω v).toReal :=
  (toReal_laplaceTransform_eq_tsum ω hv).symm

/-- Laplace transform of an exponentially tilted walk along `expChar ξ`:
`laplaceTransform (ω.expTilt (expChar ξ) ...) v` equals
`laplaceTransform ω (v + ξ) / laplaceTransform ω ξ`. -/
theorem laplaceTransform_expTilt_expChar (ω : PMF (Multiplicative (Fin k → ℤ)))
    {ξ : Fin k → ℝ} (hξ : laplaceTransform ω ξ ≠ ⊤) (v : Fin k → ℝ) :
    laplaceTransform
        (ω.expTilt (expChar ξ) (expChar_pos ξ)
          ((laplaceTransform_lt_top_iff_summable ω ξ).mp hξ.lt_top)) v =
      laplaceTransform ω (v + ξ) / laplaceTransform ω ξ := by
  have hsum : Summable (fun m : Multiplicative (Fin k → ℤ) ↦ (ω m).toReal * expChar ξ m) :=
    (laplaceTransform_lt_top_iff_summable ω ξ).mp hξ.lt_top
  set ω_ξ := ω.expTilt (expChar ξ) (expChar_pos ξ) hsum
  have hZ_pos : 0 < expTiltNorm ω (expChar ξ) := expTiltNorm_pos ω (expChar_pos ξ) hsum
  have hZ_eq : ENNReal.ofReal (expTiltNorm ω (expChar ξ)) = laplaceTransform ω ξ := by
    rw [expTiltNorm_expChar_eq_toReal_laplaceTransform ω hξ, ENNReal.ofReal_toReal hξ]
  have hterm (m : Multiplicative (Fin k → ℤ)) :
      ENNReal.ofReal (expChar v m) * ω_ξ m =
        (ENNReal.ofReal (expChar (v + ξ) m) * ω m) / laplaceTransform ω ξ := by
    rw [div_eq_mul_inv, ← hZ_eq, ← ENNReal.ofReal_inv_of_pos hZ_pos]
    have h1 : ENNReal.ofReal (expChar v m) * ω_ξ m =
        ENNReal.ofReal (expChar v m * (ω_ξ m).toReal) := by
      rw [ENNReal.ofReal_mul (expChar_pos v m).le, ENNReal.ofReal_toReal (ω_ξ.apply_ne_top m)]
    have h2 :
        ENNReal.ofReal (expChar (v + ξ) m) * ω m *
            ENNReal.ofReal (expTiltNorm ω (expChar ξ))⁻¹ =
          ENNReal.ofReal (expChar (v + ξ) m * (ω m).toReal *
            (expTiltNorm ω (expChar ξ))⁻¹) := by
      calc ENNReal.ofReal (expChar (v + ξ) m) * ω m *
              ENNReal.ofReal (expTiltNorm ω (expChar ξ))⁻¹
          = ENNReal.ofReal (expChar (v + ξ) m) * ENNReal.ofReal (ω m).toReal *
              ENNReal.ofReal (expTiltNorm ω (expChar ξ))⁻¹ := by
            rw [ENNReal.ofReal_toReal (ω.apply_ne_top m)]
        _ = ENNReal.ofReal (expChar (v + ξ) m * (ω m).toReal) *
              ENNReal.ofReal (expTiltNorm ω (expChar ξ))⁻¹ := by
            rw [← ENNReal.ofReal_mul (expChar_pos (v + ξ) m).le]
        _ = ENNReal.ofReal (expChar (v + ξ) m * (ω m).toReal *
              (expTiltNorm ω (expChar ξ))⁻¹) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (expChar_pos (v + ξ) m).le ENNReal.toReal_nonneg)]
    rw [h1, h2]
    congr 1
    rw [toReal_expTilt_apply ω (expChar_pos ξ) hsum m, expChar_add]
    ring
  rw [laplaceTransform_def]
  simp_rw [hterm, div_eq_mul_inv, ENNReal.tsum_mul_right, laplaceTransform_def]

end ExpCharAndLaplace

section StoneMinimizer

variable {k : ℕ}

/-- Lower semicontinuity of `laplaceTransform ω` as a countable supremum of continuous finite
sums. -/
theorem lowerSemicontinuous_laplaceTransform (ω : PMF (Multiplicative (Fin k → ℤ))) :
    LowerSemicontinuous (laplaceTransform ω) := by
  refine lowerSemicontinuous_tsum fun m ↦ Continuous.lowerSemicontinuous ?_
  have hcont_exp : Continuous fun v : Fin k → ℝ ↦ ENNReal.ofReal (expChar v m) := by
    refine ENNReal.continuous_ofReal.comp ?_
    simp only [expChar_def]
    fun_prop
  exact (ENNReal.continuous_mul_const (ω.apply_ne_top m)).comp hcont_exp

private lemma exists_word_of_mem_subsemigroupClosure {G : Type*} [Group G] {S : Set G} {g : G}
    (hg : g ∈ Subsemigroup.closure S) :
    ∃ (n : ℕ) (w : Fin n → G), 0 < n ∧ (∀ i, w i ∈ S) ∧ (List.ofFn w).prod = g := by
  induction hg using Subsemigroup.closure_induction with
  | mem x hx =>
    refine ⟨1, fun _ ↦ x, Nat.one_pos, fun _ ↦ hx, ?_⟩
    simp
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨m, wx, hm, hwx, hpx⟩
    rcases ihy with ⟨n, wy, hn, hwy, hpy⟩
    refine ⟨m + n, Fin.append wx wy, Nat.add_pos_left hm n, fun i ↦ ?_, ?_⟩
    · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simp [Fin.append_left, hwx]
      · simp [Fin.append_right, hwy]
    · rw [List.ofFn_add, List.prod_append]
      have hl :
          List.ofFn (fun i : Fin m ↦ Fin.append wx wy (Fin.castLE (Nat.le_add_right m n) i)) =
            List.ofFn wx := by
        apply List.ext_getElem
        · simp
        · intro i _ _
          simp
      have hr : List.ofFn (fun i : Fin n ↦ Fin.append wx wy (Fin.natAdd m i)) =
          List.ofFn wy := by
        apply List.ext_getElem
        · simp
        · intro i _ _
          simp
      rw [hl, hr, hpx, hpy]

private lemma exists_finset_support_bound {k : ℕ} {ω : PMF (Multiplicative (Fin k → ℤ))}
    (hω : ω.IsNonDegenerate) :
    ∃ (F : Finset (Multiplicative (Fin k → ℤ))) (L : ℕ),
      (∀ s ∈ F, s ∈ ω.support) ∧ 1 ≤ L ∧
      ∀ j : Fin k, ∀ sg : Bool,
        ∃ (n : ℕ) (w : Fin n → Multiplicative (Fin k → ℤ)),
          1 ≤ n ∧ n ≤ L ∧ (∀ i, w i ∈ F) ∧
          (List.ofFn w).prod =
            Multiplicative.ofAdd (Pi.single j (if sg then (1 : ℤ) else (-1 : ℤ))) := by
  classical
  have hex (p : Fin k × Bool) :
      ∃ (n : ℕ) (w : Fin n → Multiplicative (Fin k → ℤ)),
        0 < n ∧ (∀ i, w i ∈ ω.support) ∧
        (List.ofFn w).prod =
          Multiplicative.ofAdd (Pi.single p.1 (if p.2 then (1 : ℤ) else (-1 : ℤ))) := by
    refine exists_word_of_mem_subsemigroupClosure ?_
    rw [isNonDegenerate_iff.mp hω]
    trivial
  choose n w hn hw hp using hex
  let F : Finset (Multiplicative (Fin k → ℤ)) :=
    Finset.univ.biUnion fun p : Fin k × Bool ↦ Finset.image (w p) Finset.univ
  let L : ℕ := max 1 (Finset.univ.sup n)
  refine ⟨F, L, ?_, le_max_left 1 _, fun j sg ↦ ?_⟩
  · intro s hs
    simp only [F, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and] at hs
    rcases hs with ⟨p, i, _, rfl⟩
    exact hw p i
  · refine ⟨n (j, sg), w (j, sg), hn (j, sg), ?_, fun i ↦ ?_, hp (j, sg)⟩
    · exact le_trans (Finset.le_sup (f := n) (Finset.mem_univ (j, sg))) (le_max_right 1 _)
    · simp only [F, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
      exact ⟨(j, sg), i, rfl⟩

/-- Coercivity of `laplaceTransform ω` when `ω` is non-degenerate:
`laplaceTransform ω v → ⊤` as `v → cocompact (Fin k → ℝ)`. -/
theorem tendsto_laplaceTransform_atTop {ω : PMF (Multiplicative (Fin k → ℤ))}
    (hω : ω.IsNonDegenerate) :
    Tendsto (laplaceTransform ω) (cocompact (Fin k → ℝ)) (𝓝 ⊤) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : CompactSpace (Fin 0 → ℝ) := inferInstance
    rw [Filter.cocompact_eq_bot]
    exact tendsto_bot
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨F, L, hF_supp, hL, hword⟩ := exists_finset_support_bound hω
    have hF_ne : F.Nonempty := by
      obtain ⟨n, w, hn, _, hw, _⟩ := hword ⟨0, hk⟩ true
      exact ⟨w ⟨0, hn⟩, hw ⟨0, hn⟩⟩
    let cmin : ℝ≥0∞ := F.inf' hF_ne ω
    have hcmin_pos : 0 < cmin := by
      rw [Finset.lt_inf'_iff]
      intro s hs
      exact (PMF.apply_pos_iff _ _).mpr (hF_supp s hs)
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hbound (v : Fin k → ℝ) :
        cmin * ENNReal.ofReal (Real.exp (‖v‖ / L)) ≤ laplaceTransform ω v := by
      obtain ⟨j, _, hj⟩ :=
        Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin k)) (fun i : Fin k ↦ ‖v i‖₊)
      have hnorm_eq : ‖v‖ = |v j| := by
        have hsup : ‖v‖₊ = ‖v j‖₊ := by
          rw [Pi.nnNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hj]
        rw [← coe_nnNorm, hsup, coe_nnNorm, Real.norm_eq_abs]
      have hsg : ∃ sg : Bool,
          ‖v‖ ≤ (if sg then (1 : ℝ) else (-1 : ℝ)) * v j := by
        rcases le_total 0 (v j) with hvj | hvj
        · refine ⟨true, ?_⟩
          rw [hnorm_eq, abs_of_nonneg hvj]
          simp
        · refine ⟨false, ?_⟩
          rw [hnorm_eq, abs_of_nonpos hvj]
          simp
      obtain ⟨sg, hsg⟩ := hsg
      obtain ⟨n, w, hn, hnL, hw, hprod⟩ := hword j sg
      let ip : (Fin k → ℝ) → Multiplicative (Fin k → ℤ) → ℝ :=
        fun u m ↦ ∑ i : Fin k, u i * ((Multiplicative.toAdd m i : ℤ) : ℝ)
      have hip_prod :
          (∑ a : Fin n, ip v (w a)) =
            ip v (Multiplicative.ofAdd (Pi.single j (if sg then (1 : ℤ) else (-1 : ℤ)))) := by
        have hlist : (List.ofFn (fun a : Fin n ↦ ip v (w a))).sum =
            ip v ((List.ofFn w).prod) := by
          clear hprod hw hn hnL
          induction n with
          | zero => simp [ip]
          | succ n ih =>
            simp only [List.ofFn_succ, List.sum_cons, List.prod_cons]
            rw [ih (fun i ↦ w i.succ)]
            simp only [ip, toAdd_mul, Pi.add_apply, Int.cast_add, mul_add,
              Finset.sum_add_distrib]
        rw [List.sum_ofFn] at hlist
        rw [hlist, hprod]
      have hip_target :
          ip v (Multiplicative.ofAdd (Pi.single j (if sg then (1 : ℤ) else (-1 : ℤ)))) =
            (if sg then (1 : ℝ) else (-1 : ℝ)) * v j := by
        simp only [ip, toAdd_ofAdd]
        rw [Finset.sum_eq_single j]
        · cases sg <;> simp [mul_comm]
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij]
        · intro hjmem
          exact absurd (Finset.mem_univ j) hjmem
      have havg : ∃ i₀ : Fin n, ‖v‖ / L ≤ ip v (w i₀) := by
        by_contra hlt
        push Not at hlt
        have hsum_lt : ∑ a : Fin n, ip v (w a) < ∑ _a : Fin n, (‖v‖ / L) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun a _ ↦ hlt a
        rw [hip_prod, hip_target, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum_lt
        have hnL_real : (n : ℝ) ≤ L := by exact_mod_cast hnL
        have hmul : (n : ℝ) * (‖v‖ / L) ≤ ‖v‖ := by
          calc (n : ℝ) * (‖v‖ / L) ≤ (L : ℝ) * (‖v‖ / L) :=
                mul_le_mul_of_nonneg_right hnL_real (div_nonneg (norm_nonneg v) hL_pos.le)
            _ = ‖v‖ := mul_div_cancel₀ _ hL_pos.ne'
        linarith
      obtain ⟨i₀, hi₀⟩ := havg
      have hmem : w i₀ ∈ F := hw i₀
      have hterm_le : cmin * ENNReal.ofReal (Real.exp (‖v‖ / L)) ≤
          ENNReal.ofReal (expChar v (w i₀)) * ω (w i₀) := by
        calc cmin * ENNReal.ofReal (Real.exp (‖v‖ / L))
            ≤ ω (w i₀) * ENNReal.ofReal (Real.exp (ip v (w i₀))) :=
              mul_le_mul' (Finset.inf'_le _ hmem)
                (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hi₀))
          _ = ENNReal.ofReal (expChar v (w i₀)) * ω (w i₀) := by
              rw [mul_comm, expChar_def]
      exact hterm_le.trans (le_tsum (fun m ↦ ENNReal.ofReal (expChar v m) * ω m) (w i₀))
    have hcmin_ne_top : cmin ≠ ⊤ := by
      obtain ⟨s, hs⟩ := hF_ne
      exact ne_top_of_le_ne_top (ω.apply_ne_top s) (Finset.inf'_le ω hs)
    have hcomp : Tendsto (fun v : Fin k → ℝ ↦ cmin * ENNReal.ofReal (Real.exp (‖v‖ / L)))
        (cocompact (Fin k → ℝ)) (𝓝 ⊤) := by
      have hnorm : Tendsto (fun v : Fin k → ℝ ↦ ‖v‖ / L) (cocompact (Fin k → ℝ)) atTop :=
        (tendsto_norm_cocompact_atTop (E := Fin k → ℝ)).atTop_div_const hL_pos
      have hexp : Tendsto (fun v : Fin k → ℝ ↦ Real.exp (‖v‖ / L))
          (cocompact (Fin k → ℝ)) atTop :=
        Real.tendsto_exp_atTop.comp hnorm
      have hof : Tendsto (fun v : Fin k → ℝ ↦ ENNReal.ofReal (Real.exp (‖v‖ / L)))
          (cocompact (Fin k → ℝ)) (𝓝 ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp hexp
      simpa [ENNReal.mul_top hcmin_pos.ne'] using
        ENNReal.Tendsto.const_mul hof (Or.inr hcmin_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hcomp tendsto_const_nhds hbound (fun _ ↦ le_top)

/-- Strict midpoint convexity of `laplaceTransform ω` when `ω` is non-degenerate and both values
are finite. -/
theorem laplaceTransform_strictConvex_midpoint {ω : PMF (Multiplicative (Fin k → ℤ))}
    (hω : ω.IsNonDegenerate) {u v : Fin k → ℝ} (huv : u ≠ v)
    (hu : laplaceTransform ω u ≠ ⊤) (hv : laplaceTransform ω v ≠ ⊤) :
    laplaceTransform ω ((2⁻¹ : ℝ) • (u + v)) <
      (2⁻¹ : ℝ≥0∞) * (laplaceTransform ω u + laplaceTransform ω v) := by
  have hsum_u : Summable (fun m ↦ (ω m).toReal * expChar u m) :=
    (laplaceTransform_lt_top_iff_summable ω u).mp hu.lt_top
  have hsum_v : Summable (fun m ↦ (ω m).toReal * expChar v m) :=
    (laplaceTransform_lt_top_iff_summable ω v).mp hv.lt_top
  let ip : (Fin k → ℝ) → Multiplicative (Fin k → ℤ) → ℝ :=
    fun w m ↦ ∑ i : Fin k, w i * ((Multiplicative.toAdd m i : ℤ) : ℝ)
  have hex_diff : ∃ m₀ ∈ ω.support, ip u m₀ ≠ ip v m₀ := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ m : Multiplicative (Fin k → ℤ), ip u m = ip v m := by
      intro m
      have hm : m ∈ Subsemigroup.closure ω.support := by
        rw [isNonDegenerate_iff.mp hω]
        trivial
      induction hm using Subsemigroup.closure_induction with
      | mem x hx => exact hcon x hx
      | mul x y _ _ ihx ihy =>
        simp only [ip, toAdd_mul, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
          ihx, ihy]
    apply huv
    funext i
    have hi := hall (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
    simpa [ip, Pi.single_apply] using hi
  obtain ⟨m₀, hm₀_supp, hm₀_ne⟩ := hex_diff
  have half_pos : (0 : ℝ) < (2⁻¹ : ℝ) := by norm_num
  have half_sum : (2⁻¹ : ℝ) + (2⁻¹ : ℝ) = 1 := by norm_num
  have hip_mid (m : Multiplicative (Fin k → ℤ)) :
      ip ((2⁻¹ : ℝ) • (u + v)) m = (2⁻¹ : ℝ) * ip u m + (2⁻¹ : ℝ) * ip v m := by
    simp only [ip, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hle_term (m : Multiplicative (Fin k → ℤ)) :
      (ω m).toReal * expChar ((2⁻¹ : ℝ) • (u + v)) m ≤
        (2⁻¹ : ℝ) * ((ω m).toReal * expChar u m + (ω m).toReal * expChar v m) := by
    have hcvx := convexOn_exp.2 (Set.mem_univ (ip u m)) (Set.mem_univ (ip v m))
      half_pos.le half_pos.le half_sum
    have hexp_le : expChar ((2⁻¹ : ℝ) • (u + v)) m ≤
        (2⁻¹ : ℝ) * expChar u m + (2⁻¹ : ℝ) * expChar v m := by
      simpa only [expChar_def, ip, hip_mid m, smul_eq_mul] using hcvx
    have hmul := mul_le_mul_of_nonneg_left hexp_le (ENNReal.toReal_nonneg : 0 ≤ (ω m).toReal)
    linarith
  have hlt_term :
      (ω m₀).toReal * expChar ((2⁻¹ : ℝ) • (u + v)) m₀ <
        (2⁻¹ : ℝ) * ((ω m₀).toReal * expChar u m₀ + (ω m₀).toReal * expChar v m₀) := by
    have hcvx := strictConvexOn_exp.2 (Set.mem_univ (ip u m₀)) (Set.mem_univ (ip v m₀))
      hm₀_ne half_pos half_pos half_sum
    have hexp_lt : expChar ((2⁻¹ : ℝ) • (u + v)) m₀ <
        (2⁻¹ : ℝ) * expChar u m₀ + (2⁻¹ : ℝ) * expChar v m₀ := by
      simpa only [expChar_def, ip, hip_mid m₀, smul_eq_mul] using hcvx
    have hm₀_pos : 0 < (ω m₀).toReal := (ω.toReal_apply_pos_iff m₀).mpr hm₀_supp
    have hmul := mul_lt_mul_of_pos_left hexp_lt hm₀_pos
    linarith
  have hsum_rhs :
      Summable (fun m ↦ (2⁻¹ : ℝ) * ((ω m).toReal * expChar u m + (ω m).toReal * expChar v m)) :=
    (hsum_u.add hsum_v).mul_left _
  have hsum_lhs : Summable (fun m ↦ (ω m).toReal * expChar ((2⁻¹ : ℝ) • (u + v)) m) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg ENNReal.toReal_nonneg (expChar_pos _ _).le)
      hle_term hsum_rhs
  have hlhs_lt_top : laplaceTransform ω ((2⁻¹ : ℝ) • (u + v)) ≠ ⊤ :=
    ((laplaceTransform_lt_top_iff_summable ω _).mpr hsum_lhs).ne
  have hreal_lt :
      (laplaceTransform ω ((2⁻¹ : ℝ) • (u + v))).toReal <
        ((2⁻¹ : ℝ≥0∞) * (laplaceTransform ω u + laplaceTransform ω v)).toReal := by
    rw [toReal_laplaceTransform_eq_tsum ω hlhs_lt_top, ENNReal.toReal_mul,
      ENNReal.toReal_add hu hv, toReal_laplaceTransform_eq_tsum ω hu,
      toReal_laplaceTransform_eq_tsum ω hv]
    have h2 : ((2⁻¹ : ℝ≥0∞)).toReal = (2⁻¹ : ℝ) := by norm_num
    rw [h2, ← hsum_u.tsum_add hsum_v, ← tsum_mul_left]
    exact hsum_lhs.tsum_lt_tsum hle_term hlt_term hsum_rhs
  have hrhs_ne_top : (2⁻¹ : ℝ≥0∞) * (laplaceTransform ω u + laplaceTransform ω v) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hu, hv⟩)
  rwa [← ENNReal.toReal_lt_toReal hlhs_lt_top hrhs_ne_top]

/-- Existence and uniqueness of the global minimizer of `laplaceTransform ω` for any
non-degenerate walk `ω` on `Multiplicative (Fin k → ℤ)`. -/
theorem existsUnique_isMinOn_laplaceTransform {ω : PMF (Multiplicative (Fin k → ℤ))}
    (hω : ω.IsNonDegenerate) :
    ∃! ξ : Fin k → ℝ, ∀ v : Fin k → ℝ, laplaceTransform ω ξ ≤ laplaceTransform ω v := by
  have htend := tendsto_laplaceTransform_atTop hω
  have hsublevel : IsCompact {v : Fin k → ℝ | laplaceTransform ω v ≤ 1} := by
    have hev : {v : Fin k → ℝ | (2 : ℝ≥0∞) ≤ laplaceTransform ω v} ∈ cocompact (Fin k → ℝ) :=
      htend (Ici_mem_nhds (by norm_num : (2 : ℝ≥0∞) < ⊤))
    rw [mem_cocompact] at hev
    rcases hev with ⟨K, hK_cpt, hK_sub⟩
    have hsub_K : {v : Fin k → ℝ | laplaceTransform ω v ≤ 1} ⊆ K := by
      intro v hv
      by_contra hvK
      have hv2 : (2 : ℝ≥0∞) ≤ laplaceTransform ω v := hK_sub hvK
      have : (2 : ℝ≥0∞) ≤ 1 := hv2.trans hv
      norm_num at this
    have hclosed : IsClosed {v : Fin k → ℝ | laplaceTransform ω v ≤ 1} :=
      (lowerSemicontinuous_laplaceTransform ω).isClosed_preimage 1
    exact hK_cpt.of_isClosed_subset hclosed hsub_K
  have hne : ({v : Fin k → ℝ | laplaceTransform ω v ≤ 1}).Nonempty :=
    ⟨0, by simp⟩
  obtain ⟨ξ, hξ_mem, hξ_min⟩ :=
    ((lowerSemicontinuous_laplaceTransform ω).lowerSemicontinuousOn
      {v : Fin k → ℝ | laplaceTransform ω v ≤ 1}).exists_isMinOn hne hsublevel
  have hξ_global (v : Fin k → ℝ) : laplaceTransform ω ξ ≤ laplaceTransform ω v := by
    by_cases hv : laplaceTransform ω v ≤ 1
    · exact hξ_min hv
    · have hv1 : 1 ≤ laplaceTransform ω v := (not_le.mp hv).le
      exact hξ_mem.trans hv1
  refine ⟨ξ, hξ_global, fun η hη ↦ ?_⟩
  by_contra hne_eq
  have hξ_ne_top : laplaceTransform ω ξ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hξ_mem
  have hη_ne_top : laplaceTransform ω η ≠ ⊤ :=
    ne_top_of_le_ne_top hξ_ne_top (hη ξ)
  have heq_val : laplaceTransform ω η = laplaceTransform ω ξ :=
    le_antisymm (hη ξ) (hξ_global η)
  have hstrict :=
    laplaceTransform_strictConvex_midpoint hω (fun h ↦ hne_eq h.symm) hξ_ne_top hη_ne_top
  have hge := hξ_global ((2⁻¹ : ℝ) • (ξ + η))
  rw [heq_val, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_mul] at hstrict
  exact (not_le_of_gt hstrict) hge

/-- The unique global minimizer `ξ` of `laplaceTransform ω` for a non-degenerate walk `ω` on
`Multiplicative (Fin k → ℤ)`. -/
def laplaceMinimizer (ω : PMF (Multiplicative (Fin k → ℤ)))
    (hω : ω.IsNonDegenerate) : Fin k → ℝ :=
  Classical.choose (existsUnique_isMinOn_laplaceTransform hω)

/-- Global minimality of `PMF.laplaceMinimizer`. -/
theorem laplaceTransform_laplaceMinimizer_le (ω : PMF (Multiplicative (Fin k → ℤ)))
    (hω : ω.IsNonDegenerate) (v : Fin k → ℝ) :
    laplaceTransform ω (laplaceMinimizer ω hω) ≤ laplaceTransform ω v :=
  (Classical.choose_spec (existsUnique_isMinOn_laplaceTransform hω)).1 v

/-- Uniqueness characterization of `PMF.laplaceMinimizer`. -/
theorem eq_laplaceMinimizer_of_le {ω : PMF (Multiplicative (Fin k → ℤ))}
    (hω : ω.IsNonDegenerate) {ξ : Fin k → ℝ}
    (hξ : ∀ v : Fin k → ℝ, laplaceTransform ω ξ ≤ laplaceTransform ω v) :
    ξ = laplaceMinimizer ω hω :=
  (Classical.choose_spec (existsUnique_isMinOn_laplaceTransform hω)).2 ξ hξ

/-- Upper bound `laplaceTransform ω (laplaceMinimizer ω hω) ≤ 1`. -/
theorem laplaceTransform_laplaceMinimizer_le_one (ω : PMF (Multiplicative (Fin k → ℤ)))
    (hω : ω.IsNonDegenerate) :
    laplaceTransform ω (laplaceMinimizer ω hω) ≤ 1 := by
  simpa using laplaceTransform_laplaceMinimizer_le ω hω 0

/-- Finiteness of `laplaceTransform ω` at `laplaceMinimizer ω hω`. -/
theorem laplaceTransform_laplaceMinimizer_ne_top (ω : PMF (Multiplicative (Fin k → ℤ)))
    (hω : ω.IsNonDegenerate) :
    laplaceTransform ω (laplaceMinimizer ω hω) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (laplaceTransform_laplaceMinimizer_le_one ω hω)

/-- Infimum characterization:
`laplaceTransform ω (laplaceMinimizer ω hω) = ⨅ v, laplaceTransform ω v`. -/
theorem laplaceTransform_laplaceMinimizer_eq_iInf (ω : PMF (Multiplicative (Fin k → ℤ)))
    (hω : ω.IsNonDegenerate) :
    laplaceTransform ω (laplaceMinimizer ω hω) = ⨅ v : Fin k → ℝ, laplaceTransform ω v :=
  le_antisymm (le_iInf (laplaceTransform_laplaceMinimizer_le ω hω))
    (iInf_le (laplaceTransform ω) (laplaceMinimizer ω hω))

/-- Real summability of the tilted weights at `laplaceMinimizer ω hω`. -/
theorem summable_toReal_mul_expChar_laplaceMinimizer (ω : PMF (Multiplicative (Fin k → ℤ)))
    (hω : ω.IsNonDegenerate) :
    Summable (fun m : Multiplicative (Fin k → ℤ) ↦
      (ω m).toReal * expChar (laplaceMinimizer ω hω) m) :=
  (laplaceTransform_lt_top_iff_summable ω _).mp
    (laplaceTransform_laplaceMinimizer_ne_top ω hω).lt_top

/-- `laplaceTransform ω (laplaceMinimizer ω hω) = 1 ↔ laplaceMinimizer ω hω = 0`. -/
theorem laplaceTransform_laplaceMinimizer_eq_one_iff_eq_zero
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate) :
    laplaceTransform ω (laplaceMinimizer ω hω) = 1 ↔ laplaceMinimizer ω hω = 0 := by
  constructor
  · intro h1
    symm
    refine eq_laplaceMinimizer_of_le hω fun v ↦ ?_
    rw [laplaceTransform_zero, ← h1]
    exact laplaceTransform_laplaceMinimizer_le ω hω v
  · intro h0
    rw [h0, laplaceTransform_zero]

/-- `laplaceTransform ω (laplaceMinimizer ω hω) = 1 ↔ ∀ v, 1 ≤ laplaceTransform ω v`. -/
theorem laplaceTransform_laplaceMinimizer_eq_one_iff_forall_one_le
    {ω : PMF (Multiplicative (Fin k → ℤ))} (hω : ω.IsNonDegenerate) :
    laplaceTransform ω (laplaceMinimizer ω hω) = 1 ↔
      ∀ v : Fin k → ℝ, 1 ≤ laplaceTransform ω v := by
  constructor
  · intro h1 v
    rw [← h1]
    exact laplaceTransform_laplaceMinimizer_le ω hω v
  · intro hv
    exact le_antisymm (laplaceTransform_laplaceMinimizer_le_one ω hω) (hv (laplaceMinimizer ω hω))

end StoneMinimizer

end PMF
