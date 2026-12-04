module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Subadditive

/-!
# Pexider Functional Equations on Intervals and Convex Sets

This module develops local Pexider and restricted additivity predicates and proves the
one-dimensional and higher-dimensional Pexider interval rigidity theorems on intervals and convex
subsets of real vector and seminormed spaces:

1. **Local Pexider and restricted additivity (`Subadditive.IsPexiderOn`,
   `Subadditive.IsAdditiveOn`)**: functional equations `f u + g v = h (u + v)` and
   `π u + π v = π (u + v)` on `U × V`, symmetry, monotonicity, and `AddMonoidHom.isAdditiveOn`.
2. **One-dimensional Pexider interval rigidity (`Subadditive.pexider_interval_lemma`)**: bounded
   solutions on `[u₁, u₂] × [v₁, v₂]` (`u₁ < u₂`, `v₁ < v₂`, boundedness via
   `Subadditive.exists_abs_le_iff_bddBelow_and_bddAbove`) are affine on `[u₁, u₂]`, `[v₁, v₂]`, and
   `[u₁ + v₁, u₂ + v₂]` with unique common slope `(f u₂ - f u₁) / (u₂ - u₁)`.
3. **Directional and subspace Pexider rigidity (`Subadditive.directional_interval_lemma`,
   `Subadditive.subspace_interval_lemma`, `Subadditive.full_space_interval_lemma`)**: affine segment
   stability (`Subadditive.convex_add_smul_mem_of_mem_Icc`) propagates rigidity along directions and
   yields `g : Module.Dual ℝ L` governing `π` across `U`, `V`, and `U + V`.
4. **Euclidean planar witnesses (`Subadditive.planarAffineWitness`,
   `Subadditive.planarQuadraticWitness`, `Subadditive.planarUnitBox`)**: separation witnesses on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Subadditive.IsPexiderOn`, `Subadditive.IsAdditiveOn`, `AddMonoidHom.isAdditiveOn`.
* `Subadditive.exists_abs_le_iff_bddBelow_and_bddAbove`, `Subadditive.pexider_sub_add_nat_mul_eq`,
  `Subadditive.pexider_rat_slope_eq`, `Subadditive.pexider_affine_on_first_Icc`,
  `Subadditive.pexider_interval_lemma`, `Subadditive.pexider_interval_lemma_of_bdd`,
  `Subadditive.pexider_interval_slope_unique`.
* `Subadditive.convex_add_smul_mem_of_mem_Icc`, `Subadditive.directional_interval_lemma_Icc`,
  `Subadditive.directional_interval_lemma`, `Subadditive.directional_slope_eq`.
* `Subadditive.stepRadius`, `Subadditive.subspaceSlopeAt`, `Subadditive.subspaceDualAt`,
  `Subadditive.subspace_interval_lemma`, `Subadditive.full_space_interval_lemma`.
* `Subadditive.planarAffineWitness`, `Subadditive.planarQuadraticWitness`,
  `Subadditive.planarUnitBox`.
-/

public section

open Set
open scoped Pointwise

namespace Subadditive

/-! ### Local Pexider and Restricted Additivity Predicates -/

section Predicates

/-- A triple `(f, g, h)` on an additive type `E` satisfies Pexider's functional equation on `U × V`
if `f u + g v = h (u + v)` for all `u ∈ U` and `v ∈ V`. -/
def IsPexiderOn {E : Type*} [Add E] (f g h : E → ℝ) (U V : Set E) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, f u + g v = h (u + v)

/-- Unfolding equivalence for `IsPexiderOn f g h U V`: `f u + g v = h (u + v)` for all `u ∈ U`
and `v ∈ V`. -/
theorem isPexiderOn_iff {E : Type*} [Add E] {f g h : E → ℝ} {U V : Set E} :
    IsPexiderOn f g h U V ↔ ∀ u ∈ U, ∀ v ∈ V, f u + g v = h (u + v) := by rfl

/-- On a commutative additive magma, `IsPexiderOn` is symmetric under swapping `(f, U)` and
`(g, V)`. -/
theorem IsPexiderOn.symm {E : Type*} [AddCommMagma E] {f g h : E → ℝ} {U V : Set E}
    (hpex : IsPexiderOn f g h U V) : IsPexiderOn g f h V U := fun v hv u hu ↦ by
  rw [add_comm (g v), add_comm v u]; exact hpex u hu v hv

/-- `IsPexiderOn` is monotone under shrinking `U' ⊆ U` and `V' ⊆ V`. -/
theorem IsPexiderOn.mono {E : Type*} [Add E] {f g h : E → ℝ} {U U' V V' : Set E}
    (hpex : IsPexiderOn f g h U V) (hU : U' ⊆ U) (hV : V' ⊆ V) : IsPexiderOn f g h U' V' :=
  fun u hu v hv ↦ hpex u (hU hu) v (hV hv)

/-- A function `π : E → ℝ` on an additive type `E` is additive on `U × V` if
`π u + π v = π (u + v)` for all `u ∈ U` and `v ∈ V`. -/
def IsAdditiveOn {E : Type*} [Add E] (π : E → ℝ) (U V : Set E) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, π u + π v = π (u + v)

/-- Unfolding equivalence for `IsAdditiveOn π U V`: `π u + π v = π (u + v)` for all `u ∈ U` and
`v ∈ V`. -/
theorem isAdditiveOn_iff {E : Type*} [Add E] {π : E → ℝ} {U V : Set E} :
    IsAdditiveOn π U V ↔ ∀ u ∈ U, ∀ v ∈ V, π u + π v = π (u + v) := by rfl

/-- Every function `π` satisfying `IsAdditiveOn π U V` satisfies `IsPexiderOn π π π U V`. -/
theorem IsAdditiveOn.isPexiderOn {E : Type*} [Add E] {π : E → ℝ} {U V : Set E}
    (hadd : IsAdditiveOn π U V) : IsPexiderOn π π π U V := hadd

/-- Pexider's equation for `(π, π, π)` on `U × V` is equivalent to `IsAdditiveOn π U V`. -/
theorem isPexiderOn_self_iff_isAdditiveOn {E : Type*} [Add E] {π : E → ℝ} {U V : Set E} :
    IsPexiderOn π π π U V ↔ IsAdditiveOn π U V := Iff.rfl

/-- On a commutative additive magma, `IsAdditiveOn` is symmetric in `U` and `V`. -/
theorem IsAdditiveOn.symm {E : Type*} [AddCommMagma E] {π : E → ℝ} {U V : Set E}
    (hadd : IsAdditiveOn π U V) : IsAdditiveOn π V U := fun v hv u hu ↦ by
  rw [add_comm (π v), add_comm v u]; exact hadd u hu v hv

/-- `IsAdditiveOn` is monotone under shrinking `U' ⊆ U` and `V' ⊆ V`. -/
theorem IsAdditiveOn.mono {E : Type*} [Add E] {π : E → ℝ} {U U' V V' : Set E}
    (hadd : IsAdditiveOn π U V) (hU : U' ⊆ U) (hV : V' ⊆ V) : IsAdditiveOn π U' V' :=
  fun u hu v hv ↦ hadd u (hU hu) v (hV hv)

/-- Every additive monoid homomorphism `φ : E →+ ℝ` satisfies `IsAdditiveOn` on any subsets
`U, V ⊆ E`. -/
theorem _root_.AddMonoidHom.isAdditiveOn {E : Type*} [AddZeroClass E] (φ : E →+ ℝ)
    {U V : Set E} : IsAdditiveOn φ U V :=
  fun u _ v _ ↦ (φ.map_add u v).symm

end Predicates

/-! ### One-Dimensional Pexider Interval Theorem -/

section OneDimensionalBounds

/-- A function `f : ℝ → ℝ` is uniformly bounded in absolute value on `s ⊆ ℝ` if and only if its
image `f '' s` is bounded below and bounded above. -/
theorem exists_abs_le_iff_bddBelow_and_bddAbove {s : Set ℝ} {f : ℝ → ℝ} :
    (∃ M : ℝ, ∀ u ∈ s, |f u| ≤ M) ↔ BddBelow (f '' s) ∧ BddAbove (f '' s) := by
  rw [← isBounded_iff_bddBelow_bddAbove, isBounded_iff_forall_norm_le]
  simp [Real.norm_eq_abs]

end OneDimensionalBounds

section OneDimensionalInterval

variable {u₁ u₂ v₁ v₂ : ℝ} {f g h : ℝ → ℝ}

private lemma rat_cast_eq_natAbs_mul_inv {q : ℚ} (hq : 0 < q) {d K : ℕ} (hd : d ≠ 0)
    (hK : K ≠ 0) :
    (q : ℝ) = ((q.num.natAbs * d * K : ℕ) : ℝ) * (1 / ((q.den * d * K : ℕ) : ℝ)) := by
  have hnum : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    simpa using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq.le))
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  rw [Rat.cast_def]; push_cast; rw [hnum]; field_simp

/-- Equal-increment identity `f (u + ε) - f u = g (v + ε) - g v` for Pexider triples on
`[u₁, u₂] × [v₁, v₂]`. -/
theorem pexider_sub_add_eq (hpex : IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂))
    {u v ε : ℝ} (hu : u ∈ Icc u₁ u₂) (huε : u + ε ∈ Icc u₁ u₂)
    (hv : v ∈ Icc v₁ v₂) (hvε : v + ε ∈ Icc v₁ v₂) :
    f (u + ε) - f u = g (v + ε) - g v := by
  have h1 : f (u + ε) + g v = h (u + (v + ε)) := by
    simpa only [show u + ε + v = u + (v + ε) by ring] using hpex (u + ε) huε v hv
  linarith [hpex u hu (v + ε) hvε]

/-- Natural-multiple telescoping `f (u + p * ε) - f u = p * (g (v₁ + ε) - g v₁)` on
`[u₁, u₂] × [v₁, v₂]`. -/
theorem pexider_sub_add_nat_mul_eq (hv₁₂ : v₁ ≤ v₂)
    (hpex : IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂))
    {u ε : ℝ} (hu : u ∈ Icc u₁ u₂) (hε : 0 ≤ ε) (hvε : v₁ + ε ∈ Icc v₁ v₂)
    (p : ℕ) (hup : u + (p : ℝ) * ε ∈ Icc u₁ u₂) :
    f (u + (p : ℝ) * ε) - f u = (p : ℝ) * (g (v₁ + ε) - g v₁) := by
  induction p with
  | zero => simp
  | succ k ih =>
    have huk : u + (k : ℝ) * ε ∈ Icc u₁ u₂ :=
      ⟨by linarith [hu.1, mul_nonneg (Nat.cast_nonneg k) hε],
        (by push_cast; linarith : u + (k : ℝ) * ε ≤ u + ((k + 1 : ℕ) : ℝ) * ε).trans hup.2⟩
    have heq : u + ((k + 1 : ℕ) : ℝ) * ε = (u + (k : ℝ) * ε) + ε := by push_cast; ring
    have hstep := pexider_sub_add_eq hpex huk (heq ▸ hup) ⟨le_rfl, hv₁₂⟩ hvε
    rw [← heq] at hstep
    have hih := ih huk
    push_cast at hstep ⊢; linarith

/-- Self-step telescoping `f (u + p * ε) - f u = p * (f (u + ε) - f u)` when
`u + ε ∈ [u₁, u₂]`. -/
theorem pexider_sub_add_nat_mul_eq_self (hv₁₂ : v₁ ≤ v₂)
    (hpex : IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂))
    {u ε : ℝ} (hu : u ∈ Icc u₁ u₂) (hε : 0 ≤ ε) (huε : u + ε ∈ Icc u₁ u₂)
    (hvε : v₁ + ε ∈ Icc v₁ v₂) (p : ℕ) (hup : u + (p : ℝ) * ε ∈ Icc u₁ u₂) :
    f (u + (p : ℝ) * ε) - f u = (p : ℝ) * (f (u + ε) - f u) := by
  rw [pexider_sub_add_nat_mul_eq hv₁₂ hpex hu hε hvε p hup,
    pexider_sub_add_eq hpex hu huε ⟨le_rfl, hv₁₂⟩ hvε]

private lemma pexider_sub_div_eq_of_nat_mul (hv₁₂ : v₁ ≤ v₂)
    (hpex : IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂))
    {u u' ε : ℝ} (hu : u ∈ Icc u₁ u₂) (hu' : u' ∈ Icc u₁ u₂) (huu' : u' < u)
    (hε : 0 < ε) (hvε : v₁ + ε ∈ Icc v₁ v₂) {p : ℕ} (hp : u - u' = (p : ℝ) * ε) :
    (f u - f u') / (u - u') = (g (v₁ + ε) - g v₁) / ε := by
  have hup : u' + (p : ℝ) * ε = u := by linarith
  have hclaim := pexider_sub_add_nat_mul_eq hv₁₂ hpex hu' hε.le hvε p (hup.symm ▸ hu)
  rw [hup] at hclaim
  have hp_ne : (p : ℝ) ≠ 0 := fun hp0 ↦ by rw [hp0, zero_mul] at hp; linarith [sub_pos.mpr huu']
  rw [hclaim, hp, mul_div_mul_left _ _ hp_ne]

/-- Pairs `u' < u` and `bar_u' < bar_u` in `[u₁, u₂]` with rational differences have equal
difference quotients under `IsPexiderOn` when `v₁ < v₂`. -/
theorem pexider_rat_slope_eq (hv₁₂ : v₁ < v₂)
    (hpex : IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂))
    {u u' bar_u bar_u' : ℝ} (hu : u ∈ Icc u₁ u₂) (hu' : u' ∈ Icc u₁ u₂) (huu' : u' < u)
    (hbar_u : bar_u ∈ Icc u₁ u₂) (hbar_u' : bar_u' ∈ Icc u₁ u₂) (hbar : bar_u' < bar_u)
    {q bar_q : ℚ} (hq : u - u' = (q : ℝ)) (hbar_q : bar_u - bar_u' = (bar_q : ℝ)) :
    (f u - f u') / (u - u') = (f bar_u - f bar_u') / (bar_u - bar_u') := by
  have hq_pos : 0 < q := Rat.cast_pos.mp (hq ▸ sub_pos.mpr huu')
  have hbar_q_pos : 0 < bar_q := Rat.cast_pos.mp (hbar_q ▸ sub_pos.mpr hbar)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (1 / (v₂ - v₁))
  have hK_pos : 0 < K := Nat.cast_pos.mp ((div_pos zero_lt_one (sub_pos.mpr hv₁₂)).trans hK_gt)
  set M : ℕ := q.den * bar_q.den * K
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast Nat.mul_pos (Nat.mul_pos q.pos bar_q.pos) hK_pos
  set ε : ℝ := 1 / (M : ℝ)
  have hε_pos : 0 < ε := div_pos zero_lt_one hM_pos
  have hKM : (K : ℝ) ≤ (M : ℝ) :=
    by exact_mod_cast Nat.le_mul_of_pos_left K (Nat.mul_pos q.pos bar_q.pos)
  have hε_le : ε ≤ v₂ - v₁ := (div_le_iff₀ hM_pos).mpr
    (by linarith [(div_lt_iff₀ (sub_pos.mpr hv₁₂)).mp (hK_gt.trans_le hKM)])
  have hvε : v₁ + ε ∈ Icc v₁ v₂ := ⟨by linarith, by linarith⟩
  have hp₁ : u - u' = ((q.num.natAbs * bar_q.den * K : ℕ) : ℝ) * ε :=
    hq.trans (rat_cast_eq_natAbs_mul_inv hq_pos bar_q.den_nz hK_pos.ne')
  have hp₂ : bar_u - bar_u' = ((bar_q.num.natAbs * q.den * K : ℕ) : ℝ) * ε := by
    have hmul : bar_q.den * q.den * K = M := by dsimp [M]; ring
    simpa only [ε, hmul] using
      hbar_q.trans (rat_cast_eq_natAbs_mul_inv hbar_q_pos q.den_nz hK_pos.ne')
  rw [pexider_sub_div_eq_of_nat_mul hv₁₂.le hpex hu hu' huu' hε_pos hvε hp₁,
    pexider_sub_div_eq_of_nat_mul hv₁₂.le hpex hbar_u hbar_u' hbar hε_pos hvε hp₂]

/-- Unordered rational-difference linearity of `f` on `[u₁, u₂]` relative to any reference pair
`bar_u' < bar_u` with rational difference. -/
theorem pexider_sub_eq_mul_of_rat_sub (hv₁₂ : v₁ < v₂)
    (hpex : IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂))
    {bar_u bar_u' : ℝ} (hbar_u : bar_u ∈ Icc u₁ u₂) (hbar_u' : bar_u' ∈ Icc u₁ u₂)
    (hbar : bar_u' < bar_u) {bar_q : ℚ} (hbar_q : bar_u - bar_u' = (bar_q : ℝ))
    {u u' : ℝ} (hu : u ∈ Icc u₁ u₂) (hu' : u' ∈ Icc u₁ u₂) {q : ℚ} (hq : u - u' = (q : ℝ)) :
    f u - f u' = ((f bar_u - f bar_u') / (bar_u - bar_u')) * (u - u') := by
  rcases lt_trichotomy u' u with hlt | rfl | hgt
  · exact (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp
      (pexider_rat_slope_eq hv₁₂ hpex hu hu' hlt hbar_u hbar_u' hbar hq hbar_q)
  · simp
  · have hq' : u' - u = ((-q : ℚ) : ℝ) := by push_cast; linarith
    have heq := (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp
      (pexider_rat_slope_eq hv₁₂ hpex hu' hu hgt hbar_u hbar_u' hbar hq' hbar_q)
    linarith

/-- First-factor affine rigidity: if `u₁ < u₂`, `v₁ < v₂`, `f` is bounded on `[u₁, u₂]`, and
`(f, g, h)` satisfies Pexider's equation on `[u₁, u₂] × [v₁, v₂]`, then `f` is affine on
`[u₁, u₂]` with slope `(f u₂ - f u₁) / (u₂ - u₁)`. -/
theorem pexider_affine_on_first_Icc (hu₁₂ : u₁ < u₂) (hv₁₂ : v₁ < v₂)
    (hbdd : ∃ M : ℝ, ∀ u ∈ Icc u₁ u₂, |f u| ≤ M)
    (hpex : IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂)) :
    ∀ u ∈ Icc u₁ u₂, f u = f u₁ + ((f u₂ - f u₁) / (u₂ - u₁)) * (u - u₁) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨q₀, hq₀_pos, hq₀_lt⟩ := exists_rat_btwn (sub_pos.mpr hu₁₂)
  set bar_u : ℝ := u₁ + (q₀ : ℝ)
  have hbar_u_mem : bar_u ∈ Icc u₁ u₂ := ⟨by linarith, by linarith⟩
  have hbar_lt : u₁ < bar_u := by dsimp [bar_u]; linarith
  have hbar_q₀ : bar_u - u₁ = (q₀ : ℝ) := by dsimp [bar_u]; ring
  set c : ℝ := (f bar_u - f u₁) / (bar_u - u₁)
  set φ : ℝ → ℝ := fun x ↦ f x - c * x
  have hφ_rat : ∀ {x y : ℝ}, x ∈ Icc u₁ u₂ → y ∈ Icc u₁ u₂ →
      (∃ q : ℚ, x - y = (q : ℝ)) → φ x = φ y := by
    rintro x y hx hy ⟨q, hq⟩
    have hsub := pexider_sub_eq_mul_of_rat_sub hv₁₂ hpex hbar_u_mem ⟨le_rfl, hu₁₂.le⟩
      hbar_lt hbar_q₀ hx hy hq
    dsimp [φ, c] at hsub ⊢; linarith
  set B : ℝ := |M| + |c| * (|u₁| + |u₂|)
  have hφ_bdd : ∀ x ∈ Icc u₁ u₂, |φ x| ≤ B := fun x hx ↦ by
    have hx_abs : |x| ≤ |u₁| + |u₂| := abs_le.mpr
      ⟨by linarith [hx.1, neg_abs_le u₁, abs_nonneg u₂],
        by linarith [hx.2, le_abs_self u₂, abs_nonneg u₁]⟩
    exact ((abs_sub _ _).trans_eq (by rw [abs_mul])).trans
      (add_le_add ((hM x hx).trans (le_abs_self M))
        (mul_le_mul_of_nonneg_left hx_abs (abs_nonneg c)))
  have hφ_const : ∀ u ∈ Icc u₁ u₂, φ u = φ u₁ := fun u hu ↦ by
    by_cases hu1 : u = u₁
    · exact hu1 ▸ rfl
    · have hu_gt : u₁ < u := lt_of_le_of_ne hu.1 (Ne.symm hu1)
      by_contra hne
      have hdiff_pos : 0 < |φ u - φ u₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨N, hN_gt⟩ := exists_nat_gt ((2 * B + 1) / |φ u - φ u₁|)
      have hN_pos : (0 : ℝ) < N := (div_pos (by positivity) hdiff_pos).trans hN_gt
      have hN_mul : 2 * B + 1 < (N : ℝ) * |φ u - φ u₁| := (div_lt_iff₀ hdiff_pos).mp hN_gt
      set δ : ℝ := min (u - u₁) (min ((u₂ - u₁) / (N : ℝ)) (v₂ - v₁))
      have hδ_pos : 0 < δ :=
        lt_min (sub_pos.mpr hu_gt) (lt_min (div_pos (sub_pos.mpr hu₁₂) hN_pos) (sub_pos.mpr hv₁₂))
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (sub_lt_self (u - u₁) hδ_pos)
      set ε : ℝ := u - (q : ℝ) - u₁
      have hε_pos : 0 < ε := by dsimp [ε]; linarith
      have hε_lt_δ : ε < δ := by dsimp [ε]; linarith
      have hε_lt_u : ε < u - u₁ := hε_lt_δ.trans_le (min_le_left _ _)
      have hε_lt_N : ε < (u₂ - u₁) / (N : ℝ) :=
        hε_lt_δ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hε_lt_v : ε < v₂ - v₁ :=
        hε_lt_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hu1_mem : u₁ ∈ Icc u₁ u₂ := ⟨le_rfl, hu₁₂.le⟩
      have hu1ε_mem : u₁ + ε ∈ Icc u₁ u₂ :=
        ⟨by linarith, (by linarith : u₁ + ε ≤ u).trans hu.2⟩
      have hu1Nε_mem : u₁ + (N : ℝ) * ε ∈ Icc u₁ u₂ := by
        have hmul : (N : ℝ) * ε < u₂ - u₁ := by rw [mul_comm]; exact (lt_div_iff₀ hN_pos).mp hε_lt_N
        exact ⟨by linarith [mul_pos hN_pos hε_pos], by linarith⟩
      have hφ_eq : φ (u₁ + ε) = φ u := (hφ_rat hu hu1ε_mem ⟨q, by dsimp [ε]; ring⟩).symm
      have hclaim1 := pexider_sub_add_nat_mul_eq_self hv₁₂.le hpex hu1_mem hε_pos.le
        hu1ε_mem ⟨by linarith, by linarith⟩ N hu1Nε_mem
      have hφ_N : φ (u₁ + (N : ℝ) * ε) - φ u₁ = (N : ℝ) * (φ u - φ u₁) := by
        rw [← hφ_eq]; dsimp [φ]; linear_combination hclaim1
      have h_upper : |φ (u₁ + (N : ℝ) * ε) - φ u₁| ≤ 2 * B :=
        (abs_sub _ _).trans
          ((add_le_add (hφ_bdd _ hu1Nε_mem) (hφ_bdd _ hu1_mem)).trans_eq (by ring))
      have h_lower : |φ (u₁ + (N : ℝ) * ε) - φ u₁| = (N : ℝ) * |φ u - φ u₁| := by
        rw [hφ_N, abs_mul, abs_of_pos hN_pos]
      linarith
  have hc_eq : c = (f u₂ - f u₁) / (u₂ - u₁) := by
    have h2 : φ u₂ = φ u₁ := hφ_const u₂ ⟨hu₁₂.le, le_rfl⟩
    dsimp [φ] at h2
    exact ((div_eq_iff (sub_ne_zero.mpr hu₁₂.ne')).mpr (by linarith)).symm
  intro u hu
  have hu_eq : φ u = φ u₁ := hφ_const u hu
  dsimp [φ] at hu_eq; rw [← hc_eq]; linarith

/-- Under the hypotheses of `pexider_affine_on_first_Icc`, every rational `q` in `[0, u₂ - u₁]`
satisfies `f (u₁ + q) - f u₁ = ((f u₂ - f u₁) / (u₂ - u₁)) * q`. -/
theorem pexider_sub_eq_slope_mul_rat (hu₁₂ : u₁ < u₂) (hv₁₂ : v₁ < v₂)
    (hbdd : ∃ M : ℝ, ∀ u ∈ Icc u₁ u₂, |f u| ≤ M)
    (hpex : IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂)) {q : ℚ} (hq : (q : ℝ) ∈ Icc 0 (u₂ - u₁)) :
    f (u₁ + (q : ℝ)) - f u₁ = ((f u₂ - f u₁) / (u₂ - u₁)) * (q : ℝ) := by
  have hmem : u₁ + (q : ℝ) ∈ Icc u₁ u₂ := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  linarith [pexider_affine_on_first_Icc hu₁₂ hv₁₂ hbdd hpex (u₁ + (q : ℝ)) hmem]

/-- **One-Dimensional Pexider Interval Lemma**: if `u₁ < u₂`, `v₁ < v₂`, `f` is bounded on
`[u₁, u₂]`, and `IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂)`, then `f`, `g`, and `h` are affine on
`[u₁, u₂]`, `[v₁, v₂]`, and `[u₁ + v₁, u₂ + v₂]` with common slope `(f u₂ - f u₁) / (u₂ - u₁)`. -/
theorem pexider_interval_lemma (hu₁₂ : u₁ < u₂) (hv₁₂ : v₁ < v₂)
    (hbdd : ∃ M : ℝ, ∀ u ∈ Icc u₁ u₂, |f u| ≤ M)
    (hpex : IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂)) :
    (∀ u ∈ Icc u₁ u₂, f u = f u₁ + ((f u₂ - f u₁) / (u₂ - u₁)) * (u - u₁)) ∧
      (∀ v ∈ Icc v₁ v₂, g v = g v₁ + ((f u₂ - f u₁) / (u₂ - u₁)) * (v - v₁)) ∧
      (∀ w ∈ Icc (u₁ + v₁) (u₂ + v₂),
        h w = h (u₁ + v₁) + ((f u₂ - f u₁) / (u₂ - u₁)) * (w - u₁ - v₁)) := by
  set c : ℝ := (f u₂ - f u₁) / (u₂ - u₁)
  have hf := pexider_affine_on_first_Icc hu₁₂ hv₁₂ hbdd hpex
  have hg : ∀ v ∈ Icc v₁ v₂, g v = g v₁ + c * (v - v₁) := fun v hv ↦ by
    obtain ⟨N, hN_gt⟩ := exists_nat_gt ((v - v₁) / (u₂ - u₁))
    have hN_pos : (0 : ℝ) < N :=
      (div_nonneg (sub_nonneg.mpr hv.1) (sub_pos.mpr hu₁₂).le).trans_lt hN_gt
    set ε : ℝ := (v - v₁) / (N : ℝ)
    have hε_nonneg : 0 ≤ ε := div_nonneg (sub_nonneg.mpr hv.1) hN_pos.le
    have hε_le : ε ≤ u₂ - u₁ :=
      (div_le_iff₀ hN_pos).mpr (by linarith [(div_lt_iff₀ (sub_pos.mpr hu₁₂)).mp hN_gt])
    have hu1ε : u₁ + ε ∈ Icc u₁ u₂ := ⟨by linarith, by linarith⟩
    have hvNε : v₁ + (N : ℝ) * ε = v := by dsimp [ε]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
    have hclaim1 := pexider_sub_add_nat_mul_eq hu₁₂.le hpex.symm ⟨le_rfl, hv₁₂.le⟩ hε_nonneg
      hu1ε N (hvNε.symm ▸ hv)
    rw [hvNε, show f (u₁ + ε) - f u₁ = c * ε by linarith [hf (u₁ + ε) hu1ε], ← mul_left_comm,
      (by linarith : (N : ℝ) * ε = v - v₁)] at hclaim1
    linarith
  refine ⟨hf, hg, fun w hw ↦ ?_⟩
  set u : ℝ := min u₂ (w - v₁)
  set v : ℝ := w - u
  have hu_mem : u ∈ Icc u₁ u₂ := ⟨le_min hu₁₂.le (by linarith [hw.1]), min_le_left _ _⟩
  have hv_mem : v ∈ Icc v₁ v₂ := by
    refine ⟨by dsimp [v, u]; linarith [min_le_right u₂ (w - v₁)], ?_⟩
    dsimp [v, u]
    rcases le_total u₂ (w - v₁) with hle | hle
    · rw [min_eq_left hle]; linarith [hw.2]
    · rw [min_eq_right hle]; linarith [hv₁₂.le]
  rw [← (by dsimp [v]; ring : u + v = w), ← hpex u hu_mem v hv_mem,
    ← hpex u₁ ⟨le_rfl, hu₁₂.le⟩ v₁ ⟨le_rfl, hv₁₂.le⟩, hf u hu_mem, hg v hv_mem]
  dsimp [v]; ring

/-- Variant of `pexider_interval_lemma` assuming `BddBelow (f '' Icc u₁ u₂)` and
`BddAbove (f '' Icc u₁ u₂)`. -/
theorem pexider_interval_lemma_of_bdd (hu₁₂ : u₁ < u₂) (hv₁₂ : v₁ < v₂)
    (hbddBelow : BddBelow (f '' Icc u₁ u₂)) (hbddAbove : BddAbove (f '' Icc u₁ u₂))
    (hpex : IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂)) :
    (∀ u ∈ Icc u₁ u₂, f u = f u₁ + ((f u₂ - f u₁) / (u₂ - u₁)) * (u - u₁)) ∧
      (∀ v ∈ Icc v₁ v₂, g v = g v₁ + ((f u₂ - f u₁) / (u₂ - u₁)) * (v - v₁)) ∧
      (∀ w ∈ Icc (u₁ + v₁) (u₂ + v₂),
        h w = h (u₁ + v₁) + ((f u₂ - f u₁) / (u₂ - u₁)) * (w - u₁ - v₁)) :=
  pexider_interval_lemma hu₁₂ hv₁₂
    (exists_abs_le_iff_bddBelow_and_bddAbove.mpr ⟨hbddBelow, hbddAbove⟩) hpex

/-- Existence and uniqueness of the common affine slope `c` in `pexider_interval_lemma`. -/
theorem pexider_interval_slope_unique (hu₁₂ : u₁ < u₂) (hv₁₂ : v₁ < v₂)
    (hbdd : ∃ M : ℝ, ∀ u ∈ Icc u₁ u₂, |f u| ≤ M)
    (hpex : IsPexiderOn f g h (Icc u₁ u₂) (Icc v₁ v₂)) :
    ∃! c : ℝ,
      (∀ u ∈ Icc u₁ u₂, f u = f u₁ + c * (u - u₁)) ∧
      (∀ v ∈ Icc v₁ v₂, g v = g v₁ + c * (v - v₁)) ∧
      (∀ w ∈ Icc (u₁ + v₁) (u₂ + v₂), h w = h (u₁ + v₁) + c * (w - u₁ - v₁)) := by
  refine ⟨(f u₂ - f u₁) / (u₂ - u₁), pexider_interval_lemma hu₁₂ hv₁₂ hbdd hpex, ?_⟩
  rintro c' ⟨hf', -, -⟩
  have h2 := hf' u₂ ⟨hu₁₂.le, le_rfl⟩
  exact ((div_eq_iff (sub_ne_zero.mpr hu₁₂.ne')).mpr (by linarith)).symm

end OneDimensionalInterval

/-! ### Directional Pexider Rigidity on Convex Subsets of Real Vector Spaces -/

section DirectionalInterval

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If a convex set `U` in a real vector space `E` contains `u₀ + a • d` and `u₀ + b • d`, then
`u₀ + t • d ∈ U` for every `t ∈ [a, b]`. -/
theorem convex_add_smul_mem_of_mem_Icc {U : Set E} (hU : Convex ℝ U) {u₀ d : E} {a b t : ℝ}
    (ha : u₀ + a • d ∈ U) (hb : u₀ + b • d ∈ U) (ht : t ∈ Icc a b) : u₀ + t • d ∈ U := by
  rw [← segment_eq_Icc (ht.1.trans ht.2)] at ht
  rcases ht with ⟨w₁, w₂, hw₁, hw₂, hw₁₂, hcomb⟩
  have heq : w₁ • (u₀ + a • d) + w₂ • (u₀ + b • d) = u₀ + t • d := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul,
      hw₁₂, one_smul]
    simpa only [smul_eq_mul] using congrArg (fun r ↦ u₀ + r • d) hcomb
  exact heq ▸ hU ha hb hw₁ hw₂ hw₁₂

private lemma convex_segment_extend {U : Set E} (hU : Convex ℝ U) {u₀ d : E} {δ t : ℝ}
    (hu_neg : u₀ + (-δ) • d ∈ U) (hu_pos : u₀ + δ • d ∈ U) (ht : u₀ + t • d ∈ U) :
    ∀ r ∈ Icc (min (-δ) t) (max δ t), u₀ + r • d ∈ U := by
  have ha_mem : u₀ + min (-δ) t • d ∈ U := by
    rcases min_cases (-δ) t with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rwa [h1]
  have hb_mem : u₀ + max δ t • d ∈ U := by
    rcases max_cases δ t with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rwa [h1]
  exact fun r hr ↦ convex_add_smul_mem_of_mem_Icc hU ha_mem hb_mem hr

/-- If `π : E → ℝ` is bounded on `U` and satisfies `IsAdditiveOn π U V`, and `u₀ + [a, b] • d ⊆ U`
(`a < b`) and `v₀ + [c₁, c₂] • d ⊆ V` (`c₁ < c₂`), then the restrictions along `d` are affine with
slope `(π (u₀ + b • d) - π (u₀ + a • d)) / (b - a)`. -/
theorem directional_interval_lemma_Icc {U V : Set E} {π : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V)
    {u₀ v₀ d : E} {a b c₁ c₂ : ℝ} (hab : a < b) (hc₁₂ : c₁ < c₂)
    (hU_seg : ∀ t ∈ Icc a b, u₀ + t • d ∈ U) (hV_seg : ∀ s ∈ Icc c₁ c₂, v₀ + s • d ∈ V) :
    (∀ t ∈ Icc a b, π (u₀ + t • d) =
        π (u₀ + a • d) + ((π (u₀ + b • d) - π (u₀ + a • d)) / (b - a)) * (t - a)) ∧
      (∀ s ∈ Icc c₁ c₂, π (v₀ + s • d) =
        π (v₀ + c₁ • d) + ((π (u₀ + b • d) - π (u₀ + a • d)) / (b - a)) * (s - c₁)) ∧
      (∀ w ∈ Icc (a + c₁) (b + c₂), π (u₀ + v₀ + w • d) =
        π (u₀ + v₀ + (a + c₁) • d) +
          ((π (u₀ + b • d) - π (u₀ + a • d)) / (b - a)) * (w - a - c₁)) := by
  obtain ⟨M, hM⟩ := hbdd
  refine pexider_interval_lemma hab hc₁₂ ⟨M, fun t ht ↦ hM _ (hU_seg t ht)⟩ fun t ht s hs ↦ ?_
  have h1 := hadd (u₀ + t • d) (hU_seg t ht) (v₀ + s • d) (hV_seg s hs)
  rwa [add_add_add_comm, ← add_smul] at h1

/-- **Directional Pexider Interval Lemma**: if `U, V ⊆ E` are convex sets in a real vector space
`E`, `π : E → ℝ` is bounded on `U` and satisfies `IsAdditiveOn π U V`, and `δ > 0` satisfies
`u₀ ± δ • d ∈ U` and `v₀ ± δ • d ∈ V`, then `π` is affine along `d` with directional slope
`(π (u₀ + δ • d) - π u₀) / δ`. -/
theorem directional_interval_lemma {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V) {π : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V)
    {u₀ v₀ d : E} {δ : ℝ} (hδ : 0 < δ)
    (hu_neg : u₀ + (-δ) • d ∈ U) (hu_pos : u₀ + δ • d ∈ U)
    (hv_neg : v₀ + (-δ) • d ∈ V) (hv_pos : v₀ + δ • d ∈ V) :
    (∀ t : ℝ, u₀ + t • d ∈ U → π (u₀ + t • d) = π u₀ + ((π (u₀ + δ • d) - π u₀) / δ) * t) ∧
      (∀ s : ℝ, v₀ + s • d ∈ V → π (v₀ + s • d) = π v₀ + ((π (u₀ + δ • d) - π u₀) / δ) * s) ∧
      (∀ t s : ℝ, u₀ + t • d ∈ U → v₀ + s • d ∈ V →
        π (u₀ + v₀ + (t + s) • d) =
          π (u₀ + v₀) + ((π (u₀ + δ • d) - π u₀) / δ) * (t + s)) := by
  set c : ℝ := (π (u₀ + δ • d) - π u₀) / δ
  have hU_base : ∀ r ∈ Icc (-δ) δ, u₀ + r • d ∈ U :=
    fun r hr ↦ convex_add_smul_mem_of_mem_Icc hU hu_neg hu_pos hr
  have hV_base : ∀ r ∈ Icc (-δ) δ, v₀ + r • d ∈ V :=
    fun r hr ↦ convex_add_smul_mem_of_mem_Icc hV hv_neg hv_pos hr
  have hu : ∀ t : ℝ, u₀ + t • d ∈ U → π (u₀ + t • d) = π u₀ + c * t := fun t ht ↦ by
    set a : ℝ := min (-δ) t; set b : ℝ := max δ t
    obtain ⟨hf_ab, -, -⟩ := directional_interval_lemma_Icc hbdd hadd
      (by linarith [min_le_left (-δ) t, le_max_left δ t] : a < b)
      (by linarith : -δ < δ) (convex_segment_extend hU hu_neg hu_pos ht) hV_base
    have hf0 := hf_ab 0 ⟨by linarith [min_le_left (-δ) t], by linarith [le_max_left δ t]⟩
    have hfδ := hf_ab δ ⟨by linarith [min_le_left (-δ) t], le_max_left δ t⟩
    have hft := hf_ab t ⟨min_le_right _ _, le_max_right _ _⟩
    rw [zero_smul, add_zero] at hf0
    set slope : ℝ := (π (u₀ + b • d) - π (u₀ + a • d)) / (b - a)
    have hc_eq : slope = c := by
      dsimp [c]; rw [show π (u₀ + δ • d) - π u₀ = slope * δ by linarith,
        mul_div_cancel_right₀ _ hδ.ne']
    rw [hc_eq] at hf0 hft; linarith
  have hg : ∀ s : ℝ, v₀ + s • d ∈ V → π (v₀ + s • d) = π v₀ + c * s := fun s hs ↦ by
    set c₁ : ℝ := min (-δ) s; set c₂ : ℝ := max δ s
    obtain ⟨hf_base, hg_c, -⟩ := directional_interval_lemma_Icc hbdd hadd (by linarith : -δ < δ)
      (by linarith [min_le_left (-δ) s, le_max_left δ s] : c₁ < c₂)
      hU_base (convex_segment_extend hV hv_neg hv_pos hs)
    have hf0 := hf_base 0 ⟨by linarith, by linarith⟩
    have hfδ := hf_base δ ⟨by linarith, le_rfl⟩
    have hg0 := hg_c 0 ⟨by linarith [min_le_left (-δ) s], by linarith [le_max_left δ s]⟩
    have hgs := hg_c s ⟨min_le_right _ _, le_max_right _ _⟩
    rw [zero_smul, add_zero] at hf0 hg0
    set slope : ℝ := (π (u₀ + δ • d) - π (u₀ + (-δ) • d)) / (δ - -δ)
    have hc_eq : slope = c := by
      dsimp [c]; rw [show π (u₀ + δ • d) - π u₀ = slope * δ by linarith,
        mul_div_cancel_right₀ _ hδ.ne']
    rw [hc_eq] at hg0 hgs; linarith
  refine ⟨hu, hg, fun t s ht hs ↦ ?_⟩
  have hu0 : u₀ ∈ U := by simpa using hU_base 0 ⟨by linarith, by linarith⟩
  have hv0 : v₀ ∈ V := by simpa using hV_base 0 ⟨by linarith, by linarith⟩
  have hsum : (u₀ + t • d) + (v₀ + s • d) = u₀ + v₀ + (t + s) • d := by
    rw [add_add_add_comm, ← add_smul]
  rw [← hsum, ← hadd _ ht _ hs, hu t ht, hg s hs, ← hadd u₀ hu0 v₀ hv0]; ring

/-- Basepoint and radius independence of directional slopes along direction `d`. -/
theorem directional_slope_eq {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V) {π : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V)
    {u₀ v₀ u₁ v₁ d : E} {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hu₀_neg : u₀ + (-δ₀) • d ∈ U) (hu₀_pos : u₀ + δ₀ • d ∈ U)
    (hv₀_neg : v₀ + (-δ₀) • d ∈ V) (hv₀_pos : v₀ + δ₀ • d ∈ V)
    (hu₁_neg : u₁ + (-δ₁) • d ∈ U) (hu₁_pos : u₁ + δ₁ • d ∈ U)
    (hv₁_neg : v₁ + (-δ₁) • d ∈ V) (hv₁_pos : v₁ + δ₁ • d ∈ V) :
    (π (u₁ + δ₁ • d) - π u₁) / δ₁ = (π (u₀ + δ₀ • d) - π u₀) / δ₀ := by
  set r : ℝ := min δ₀ δ₁
  have hr_pos : 0 < r := lt_min hδ₀ hδ₁
  have hr₀ : -δ₀ ≤ -r ∧ r ≤ δ₀ := ⟨neg_le_neg (min_le_left _ _), min_le_left _ _⟩
  have hr₁ : -δ₁ ≤ -r ∧ r ≤ δ₁ := ⟨neg_le_neg (min_le_right _ _), min_le_right _ _⟩
  have hu₁_r_neg := convex_add_smul_mem_of_mem_Icc hU hu₁_neg hu₁_pos ⟨hr₁.1, by linarith⟩
  have hu₁_r_pos := convex_add_smul_mem_of_mem_Icc hU hu₁_neg hu₁_pos ⟨by linarith, hr₁.2⟩
  have hv₀_r_neg := convex_add_smul_mem_of_mem_Icc hV hv₀_neg hv₀_pos ⟨hr₀.1, by linarith⟩
  have hv₀_r_pos := convex_add_smul_mem_of_mem_Icc hV hv₀_neg hv₀_pos ⟨by linarith, hr₀.2⟩
  obtain ⟨-, hg₀, -⟩ :=
    directional_interval_lemma hU hV hbdd hadd hδ₀ hu₀_neg hu₀_pos hv₀_neg hv₀_pos
  obtain ⟨hu₁, -, -⟩ :=
    directional_interval_lemma hU hV hbdd hadd hδ₁ hu₁_neg hu₁_pos hv₁_neg hv₁_pos
  obtain ⟨-, hg_mix, -⟩ :=
    directional_interval_lemma hU hV hbdd hadd hr_pos hu₁_r_neg hu₁_r_pos hv₀_r_neg hv₀_r_pos
  have h1 := hg₀ δ₀ hv₀_pos; have h2 := hg_mix δ₀ hv₀_pos; have h3 := hu₁ r hu₁_r_pos
  set c₀ : ℝ := (π (u₀ + δ₀ • d) - π u₀) / δ₀
  set c₁ : ℝ := (π (u₁ + δ₁ • d) - π u₁) / δ₁
  set cm : ℝ := (π (u₁ + r • d) - π u₁) / r
  have h_cm_c₁ : cm = c₁ := by
    dsimp [cm]; rw [show π (u₁ + r • d) - π u₁ = c₁ * r by linarith,
      mul_div_cancel_right₀ _ hr_pos.ne']
  exact h_cm_c₁.symm.trans (mul_right_cancel₀ hδ₀.ne' (by linarith : cm * δ₀ = c₀ * δ₀))

end DirectionalInterval

/-! ### Higher-Dimensional Subspace Pexider Rigidity on Seminormed Spaces -/

section SubspaceInterval

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Auxiliary step radius `δ / (‖(p : E)‖ + 1)` scaling `p ∈ L` into the closed `δ`-ball. -/
noncomputable def stepRadius {L : Submodule ℝ E} (δ : ℝ) (p : L) : ℝ := δ / (‖(p : E)‖ + 1)

/-- Evaluation formula for `stepRadius δ p`: `stepRadius δ p = δ / (‖(p : E)‖ + 1)`. -/
theorem stepRadius_apply {L : Submodule ℝ E} (δ : ℝ) (p : L) :
    stepRadius δ p = δ / (‖(p : E)‖ + 1) := by rfl

/-- For `δ > 0`, `stepRadius δ p` is strictly positive for every `p ∈ L`. -/
theorem stepRadius_pos {L : Submodule ℝ E} {δ : ℝ} (hδ : 0 < δ) (p : L) : 0 < stepRadius δ p :=
  div_pos hδ (by positivity)

private lemma norm_smul_le_of_div_bound {L : Submodule ℝ E} {r D : ℝ} (hr : 0 ≤ r) (hD : 0 < D)
    (p : L) (hp : ‖(p : E)‖ ≤ D) : ‖(((r / D) • p : L) : E)‖ ≤ r := by
  rw [Submodule.coe_smul_of_tower, norm_smul, Real.norm_of_nonneg (div_nonneg hr hD.le),
    div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hr) hD.le).trans_eq
    (mul_div_cancel_right₀ r hD.ne')

private lemma norm_smul_le_of_abs_le_stepRadius {L : Submodule ℝ E} {δ : ℝ} (hδ : 0 < δ) (p : L)
    {t : ℝ} (ht : |t| ≤ stepRadius δ p) : ‖((t • p : L) : E)‖ ≤ δ := by
  have hstep : ‖((stepRadius δ p • p : L) : E)‖ ≤ δ :=
    norm_smul_le_of_div_bound hδ.le (by positivity) p (by linarith)
  rw [Submodule.coe_smul_of_tower, norm_smul, Real.norm_eq_abs] at hstep ⊢
  rw [abs_of_pos (stepRadius_pos hδ p)] at hstep
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans hstep

private lemma mem_of_abs_le_stepRadius {U V : Set E} {L : Submodule ℝ E} {u₀ v₀ : E} {δ : ℝ}
    (hδ : 0 < δ) (hball : ∀ p : L, ‖(p : E)‖ ≤ δ → u₀ + (p : E) ∈ U ∧ v₀ + (p : E) ∈ V)
    (p : L) {t : ℝ} (ht : |t| ≤ stepRadius δ p) : u₀ + t • (p : E) ∈ U ∧ v₀ + t • (p : E) ∈ V := by
  simpa [Submodule.coe_smul_of_tower] using
    hball (t • p) (norm_smul_le_of_abs_le_stepRadius hδ p ht)

/-- Directional slope of `π : E → ℝ` at basepoint `u₀` with ball radius `δ` along `p ∈ L`. -/
noncomputable def subspaceSlopeAt {L : Submodule ℝ E} (π : E → ℝ) (u₀ : E) (δ : ℝ) (p : L) : ℝ :=
  (π (u₀ + stepRadius δ p • (p : E)) - π u₀) / stepRadius δ p

/-- Evaluation formula for `subspaceSlopeAt π u₀ δ p`. -/
@[simp, grind =]
theorem subspaceSlopeAt_apply {L : Submodule ℝ E} (π : E → ℝ) (u₀ : E) (δ : ℝ) (p : L) :
    subspaceSlopeAt π u₀ δ p = (π (u₀ + stepRadius δ p • (p : E)) - π u₀) / stepRadius δ p := by
  rfl

private lemma subspaceSlopeAt_apply_eq {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V)
    {π : E → ℝ} (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V)
    {L : Submodule ℝ E} {u₀ v₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ p : L, ‖(p : E)‖ ≤ δ → u₀ + (p : E) ∈ U ∧ v₀ + (p : E) ∈ V) (p : L) :
    (∀ t : ℝ, u₀ + t • (p : E) ∈ U → π (u₀ + t • (p : E)) = π u₀ + subspaceSlopeAt π u₀ δ p * t) ∧
      (∀ s : ℝ, v₀ + s • (p : E) ∈ V →
        π (v₀ + s • (p : E)) = π v₀ + subspaceSlopeAt π u₀ δ p * s) := by
  have hr_pos : 0 < stepRadius δ p := stepRadius_pos hδ p
  have h_pos := mem_of_abs_le_stepRadius hδ hball p (by rw [abs_of_pos hr_pos])
  have h_neg := mem_of_abs_le_stepRadius hδ hball p (by rw [abs_neg, abs_of_pos hr_pos])
  obtain ⟨hu, hv, -⟩ :=
    directional_interval_lemma hU hV hbdd hadd hr_pos h_neg.1 h_pos.1 h_neg.2 h_pos.2
  exact ⟨hu, hv⟩

private lemma subspaceSlopeAt_indep {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V) {π : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V)
    {L : Submodule ℝ E} {u₀ v₀ u₁ v₁ : E} {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hball₀ : ∀ p : L, ‖(p : E)‖ ≤ δ₀ → u₀ + (p : E) ∈ U ∧ v₀ + (p : E) ∈ V)
    (hball₁ : ∀ p : L, ‖(p : E)‖ ≤ δ₁ → u₁ + (p : E) ∈ U ∧ v₁ + (p : E) ∈ V) (p : L) :
    subspaceSlopeAt π u₁ δ₁ p = subspaceSlopeAt π u₀ δ₀ p := by
  have hr₀ : 0 < stepRadius δ₀ p := stepRadius_pos hδ₀ p
  have hr₁ : 0 < stepRadius δ₁ p := stepRadius_pos hδ₁ p
  have h₀_pos := mem_of_abs_le_stepRadius hδ₀ hball₀ p (by rw [abs_of_pos hr₀])
  have h₀_neg := mem_of_abs_le_stepRadius hδ₀ hball₀ p (by rw [abs_neg, abs_of_pos hr₀])
  have h₁_pos := mem_of_abs_le_stepRadius hδ₁ hball₁ p (by rw [abs_of_pos hr₁])
  have h₁_neg := mem_of_abs_le_stepRadius hδ₁ hball₁ p (by rw [abs_neg, abs_of_pos hr₁])
  exact directional_slope_eq hU hV hbdd hadd hr₀ hr₁
    h₀_neg.1 h₀_pos.1 h₀_neg.2 h₀_pos.2 h₁_neg.1 h₁_pos.1 h₁_neg.2 h₁_pos.2

private lemma subspaceSlopeAt_smul {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V) {π : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V)
    {L : Submodule ℝ E} {u₀ v₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ p : L, ‖(p : E)‖ ≤ δ → u₀ + (p : E) ∈ U ∧ v₀ + (p : E) ∈ V) (a : ℝ) (p : L) :
    subspaceSlopeAt π u₀ δ (a • p) = a * subspaceSlopeAt π u₀ δ p := by
  set m : ℝ := min (stepRadius δ p) (stepRadius δ (a • p))
  have hm_pos : 0 < m := lt_min (stepRadius_pos hδ p) (stepRadius_pos hδ (a • p))
  have hdenom : 0 < |a| + 1 := by positivity
  set t : ℝ := m / (|a| + 1)
  have ht_pos : 0 < t := div_pos hm_pos hdenom
  have ht_le_ap : |t| ≤ stepRadius δ (a • p) := by
    rw [abs_of_pos ht_pos]
    exact ((div_le_div_of_nonneg_left hm_pos.le zero_lt_one (by linarith [abs_nonneg a])).trans_eq
      (div_one m)).trans (min_le_right _ _)
  have hta_le_p : |t * a| ≤ stepRadius δ p := by
    rw [abs_mul, abs_of_pos ht_pos]; dsimp [t]; rw [div_mul_eq_mul_div]
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hm_pos.le)
      hdenom.le).trans_eq (mul_div_cancel_right₀ _ hdenom.ne')).trans (min_le_left _ _)
  have h1 := (subspaceSlopeAt_apply_eq hU hV hbdd hadd hδ hball (a • p)).1 t
    (mem_of_abs_le_stepRadius hδ hball (a • p) ht_le_ap).1
  have h2 := (subspaceSlopeAt_apply_eq hU hV hbdd hadd hδ hball p).1 (t * a)
    (mem_of_abs_le_stepRadius hδ hball p hta_le_p).1
  rw [Submodule.coe_smul_of_tower, smul_smul] at h1
  exact mul_right_cancel₀ ht_pos.ne' (by linarith)

private lemma subspaceSlopeAt_add {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V) {π : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V)
    {L : Submodule ℝ E} {u₀ v₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ p : L, ‖(p : E)‖ ≤ δ → u₀ + (p : E) ∈ U ∧ v₀ + (p : E) ∈ V) (p q : L) :
    subspaceSlopeAt π u₀ δ (p + q) = subspaceSlopeAt π u₀ δ p + subspaceSlopeAt π u₀ δ q := by
  set D : ℝ := ‖(p : E)‖ + ‖(q : E)‖ + 1
  have hD_pos : 0 < D := by positivity
  set t : ℝ := (δ / 2) / D
  have ht_pos : 0 < t := div_pos (half_pos hδ) hD_pos
  have htp_norm : ‖((t • p : L) : E)‖ ≤ δ / 2 := norm_smul_le_of_div_bound (half_pos hδ).le hD_pos
    p (by dsimp [D]; linarith [norm_nonneg (q : E)])
  have htq_norm : ‖((t • q : L) : E)‖ ≤ δ / 2 := norm_smul_le_of_div_bound (half_pos hδ).le hD_pos
    q (by dsimp [D]; linarith [norm_nonneg (p : E)])
  set u' : E := u₀ + t • (p : E)
  have hball' : ∀ z : L, ‖(z : E)‖ ≤ δ / 2 → u' + (z : E) ∈ U ∧ v₀ + (z : E) ∈ V := fun z hz ↦ by
    refine ⟨?_, (hball z (hz.trans (by linarith))).2⟩
    have hnorm : ‖((t • p + z : L) : E)‖ ≤ δ :=
      (norm_add_le _ _).trans ((add_le_add htp_norm hz).trans_eq (add_halves δ))
    have hmem := (hball (t • p + z) hnorm).1
    rwa [Submodule.coe_add, Submodule.coe_smul_of_tower, ← add_assoc] at hmem
  have hmem_p : u₀ + t • (p : E) ∈ U := by
    simpa [Submodule.coe_smul_of_tower] using (hball (t • p) (htp_norm.trans (by linarith))).1
  have hmem_q' : u' + t • (q : E) ∈ U := by
    simpa [Submodule.coe_smul_of_tower] using (hball' (t • q) htq_norm).1
  have heq : u₀ + t • ((p + q : L) : E) = u' + t • (q : E) := by
    dsimp [u']; rw [smul_add, add_assoc]
  have h1 := (subspaceSlopeAt_apply_eq hU hV hbdd hadd hδ hball (p + q)).1 t (heq.symm ▸ hmem_q')
  have h2 := (subspaceSlopeAt_apply_eq hU hV hbdd hadd (half_pos hδ) hball' q).1 t hmem_q'
  have h3 := (subspaceSlopeAt_apply_eq hU hV hbdd hadd hδ hball p).1 t hmem_p
  have hindep := subspaceSlopeAt_indep hU hV hbdd hadd hδ (half_pos hδ) hball hball' q
  rw [heq] at h1; rw [hindep, h3] at h2
  exact mul_right_cancel₀ ht_pos.ne' (by linarith)

/-- Bundled linear functional in `Module.Dual ℝ L` assigning to each `p ∈ L` the directional slope
`subspaceSlopeAt π u₀ δ p`. -/
noncomputable def subspaceDualAt {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V) {π : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V)
    {L : Submodule ℝ E} {u₀ v₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ p : L, ‖(p : E)‖ ≤ δ → u₀ + (p : E) ∈ U ∧ v₀ + (p : E) ∈ V) :
    Module.Dual ℝ L where
  toFun := subspaceSlopeAt π u₀ δ
  map_add' := subspaceSlopeAt_add hU hV hbdd hadd hδ hball
  map_smul' a p := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact subspaceSlopeAt_smul hU hV hbdd hadd hδ hball a p

/-- Underlying function of `subspaceDualAt` on `L`, equal to `subspaceSlopeAt π u₀ δ`. -/
theorem subspaceDualAt_def {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V) {π : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V)
    {L : Submodule ℝ E} {u₀ v₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ p : L, ‖(p : E)‖ ≤ δ → u₀ + (p : E) ∈ U ∧ v₀ + (p : E) ∈ V) :
    ⇑(subspaceDualAt hU hV hbdd hadd hδ hball) = subspaceSlopeAt π u₀ δ := by rfl

/-- Evaluation formula for `subspaceDualAt` at `p : L`, returning `subspaceSlopeAt π u₀ δ p`. -/
@[simp, grind =]
theorem subspaceDualAt_apply {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V) {π : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V)
    {L : Submodule ℝ E} {u₀ v₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ p : L, ‖(p : E)‖ ≤ δ → u₀ + (p : E) ∈ U ∧ v₀ + (p : E) ∈ V) (p : L) :
    subspaceDualAt hU hV hbdd hadd hδ hball p = subspaceSlopeAt π u₀ δ p := by rfl

private lemma neg_ray_mem_of_add_eq {V : Set E} (hV : Convex ℝ V) {L : Submodule ℝ E}
    {u₀ v₀ u v : E} (hv : v ∈ V) {δ : ℝ} (hδ : 0 < δ)
    (hball_V : ∀ z : L, ‖(z : E)‖ ≤ δ → v₀ + (z : E) ∈ V)
    {p : L} (huv : u + v = u₀ + v₀ + (p : E))
    {s : ℝ} (hs : s ∈ Icc (-(δ / (‖(p : E)‖ + δ + 1))) 0) : v₀ + s • (u - u₀) ∈ V := by
  set ε : ℝ := δ / (‖(p : E)‖ + δ + 1)
  have hdenom : 0 < ‖(p : E)‖ + δ + 1 := by positivity
  have hε_lt_one : ε < 1 := (div_lt_one hdenom).mpr (by linarith [norm_nonneg (p : E)])
  set σ : ℝ := -s
  have hσ_nonneg : 0 ≤ σ := by dsimp [σ]; linarith [hs.2]
  have hσ_le : σ ≤ ε := by dsimp [σ]; linarith [hs.1]
  have h1σ_pos : 0 < 1 - σ := by linarith
  set α : ℝ := -(σ / (1 - σ))
  have hαp_norm : ‖((α • p : L) : E)‖ ≤ δ := by
    rw [Submodule.coe_smul_of_tower, norm_smul, Real.norm_eq_abs]; dsimp [α]
    rw [abs_neg, abs_of_nonneg (div_nonneg hσ_nonneg h1σ_pos.le), div_mul_eq_mul_div,
      div_le_iff₀ h1σ_pos]
    have hσ_mul : σ * (‖(p : E)‖ + δ + 1) ≤ δ :=
      (mul_le_mul_of_nonneg_right hσ_le hdenom.le).trans_eq (div_mul_cancel₀ δ hdenom.ne')
    linarith
  have hcomb_v : (1 - σ) • (v₀ + ((α • p : L) : E)) + σ • v = v₀ + s • (u - u₀) := by
    rw [Submodule.coe_smul_of_tower, smul_add, smul_smul,
      show (1 - σ) * α = -σ by dsimp [α]; rw [mul_neg, mul_div_cancel₀ _ h1σ_pos.ne']]
    have hd_eq : u - u₀ = (p : E) - (v - v₀) := by
      have h1 : (u + v) - (u₀ + v₀) = (p : E) := by rw [huv]; abel
      rw [← h1]; abel
    rw [hd_eq, show s = -σ by dsimp [σ]; ring]
    simp only [smul_sub, sub_smul, neg_smul, one_smul]; abel
  exact hcomb_v ▸ hV (hball_V (α • p) hαp_norm) hv h1σ_pos.le hσ_nonneg (sub_add_cancel 1 σ)

/-- **Higher-Dimensional Subspace Pexider Interval Lemma**: for convex `U, V ⊆ E` in a real
seminormed space `E`, `π : E → ℝ` bounded on `U` with `IsAdditiveOn π U V`, and `L : Submodule ℝ E`,
there exists `g : Module.Dual ℝ L` governing `π` across `U`, `V`, and `U + V` at every pair
`(u₀, v₀)` admitting a subspace ball of radius `δ > 0`. -/
theorem subspace_interval_lemma {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V) {π : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V) (L : Submodule ℝ E) :
    ∃ g : Module.Dual ℝ L, ∀ u₀ ∈ U, ∀ v₀ ∈ V,
      (∃ δ > 0, ∀ p : L, ‖(p : E)‖ ≤ δ → u₀ + (p : E) ∈ U ∧ v₀ + (p : E) ∈ V) →
      (∀ p : L, u₀ + (p : E) ∈ U → π (u₀ + (p : E)) = π u₀ + g p) ∧
        (∀ p : L, v₀ + (p : E) ∈ V → π (v₀ + (p : E)) = π v₀ + g p) ∧
        (∀ p : L, u₀ + v₀ + (p : E) ∈ U + V → π (u₀ + v₀ + (p : E)) = π (u₀ + v₀) + g p) := by
  classical
  by_cases hex : ∃ u₀ ∈ U, ∃ v₀ ∈ V, ∃ δ > 0,
      ∀ p : L, ‖(p : E)‖ ≤ δ → u₀ + (p : E) ∈ U ∧ v₀ + (p : E) ∈ V
  · rcases hex with ⟨u₁, -, v₁, -, δ₁, hδ₁, hball₁⟩
    set g : Module.Dual ℝ L := subspaceDualAt hU hV hbdd hadd hδ₁ hball₁
    refine ⟨g, fun u₀ hu₀ v₀ hv₀ ⟨δ, hδ, hball⟩ ↦ ?_⟩
    have hg_eq : ∀ p : L, g p = subspaceSlopeAt π u₀ δ p :=
      fun p ↦ subspaceSlopeAt_indep hU hV hbdd hadd hδ hδ₁ hball hball₁ p
    have h_i : ∀ p : L, u₀ + (p : E) ∈ U → π (u₀ + (p : E)) = π u₀ + g p := fun p hp ↦ by
      rw [hg_eq p]
      simpa using (subspaceSlopeAt_apply_eq hU hV hbdd hadd hδ hball p).1 1 (by simpa using hp)
    have h_ii : ∀ p : L, v₀ + (p : E) ∈ V → π (v₀ + (p : E)) = π v₀ + g p := fun p hp ↦ by
      rw [hg_eq p]
      simpa using (subspaceSlopeAt_apply_eq hU hV hbdd hadd hδ hball p).2 1 (by simpa using hp)
    refine ⟨h_i, h_ii, fun p hp_mem ↦ ?_⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_add.mp hp_mem
    set d : E := u - u₀; set d' : E := v - v₀; set ε : ℝ := δ / (‖(p : E)‖ + δ + 1)
    have hdenom : 0 < ‖(p : E)‖ + δ + 1 := by positivity
    have hε_pos : 0 < ε := div_pos hδ hdenom
    have hε_lt_one : ε < 1 := (div_lt_one hdenom).mpr (by linarith [norm_nonneg (p : E)])
    have hU_01 : ∀ t ∈ Icc (0 : ℝ) 1, u₀ + t • d ∈ U := fun t ht ↦
      convex_add_smul_mem_of_mem_Icc hU (by simpa using hu₀)
        (by dsimp [d]; rw [one_smul, add_sub_cancel]; exact hu) ht
    have hV_01 : ∀ t ∈ Icc (0 : ℝ) 1, v₀ + t • d' ∈ V := fun t ht ↦
      convex_add_smul_mem_of_mem_Icc hV (by simpa using hv₀)
        (by dsimp [d']; rw [one_smul, add_sub_cancel]; exact hv) ht
    have hvu : v + u = v₀ + u₀ + (p : E) := by rw [add_comm v u, huv, add_comm u₀ v₀]
    obtain ⟨hf_d, -, -⟩ := directional_interval_lemma_Icc hbdd hadd zero_lt_one
      (by linarith : -ε < 0) hU_01
      (fun s hs ↦ neg_ray_mem_of_add_eq hV hv hδ (fun z hz ↦ (hball z hz).2) huv hs)
    obtain ⟨-, hg_d', -⟩ := directional_interval_lemma_Icc hbdd hadd (by linarith : -ε < 0)
      zero_lt_one (fun s hs ↦ neg_ray_mem_of_add_eq hU hu hδ (fun z hz ↦ (hball z hz).1) hvu hs)
      hV_01
    set τ : ℝ := ε / 2
    have hτ_pos : 0 < τ := half_pos hε_pos
    have hτ_mem : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ_pos.le, by dsimp [τ]; linarith⟩
    have hd_τ := hf_d τ hτ_mem; have hd_1 := hf_d 1 ⟨zero_le_one, le_rfl⟩
    have hd'_τ := hg_d' τ hτ_mem; have hd'_1 := hg_d' 1 ⟨zero_le_one, le_rfl⟩
    rw [zero_smul, add_zero] at hd_τ hd_1 hd'_τ hd'_1
    rw [show u₀ + (1 : ℝ) • d = u by dsimp [d]; rw [one_smul, add_sub_cancel]] at hd_τ hd_1
    rw [show v₀ + (1 : ℝ) • d' = v by dsimp [d']; rw [one_smul, add_sub_cancel]] at hd'_1
    have h_u_tau : π (u₀ + τ • d) - π u₀ = τ * (π u - π u₀) := by linear_combination hd_τ - τ * hd_1
    have h_v_tau : π (v₀ + τ • d') - π v₀ = τ * (π v - π v₀) := by
      linear_combination hd'_τ - τ * hd'_1
    have h_sum_tau : (u₀ + τ • d) + (v₀ + τ • d') = u₀ + v₀ + τ • (p : E) := by
      have hdd' : d + d' = (p : E) := by
        dsimp [d, d']
        have h1 : (u + v) - (u₀ + v₀) = (p : E) := by rw [huv]; abel
        rw [← h1]; abel
      rw [add_add_add_comm, ← smul_add, hdd']
    have h_lhs_tau : π (u₀ + v₀ + τ • (p : E)) - π (u₀ + v₀) =
        τ * (π (u₀ + v₀ + (p : E)) - π (u₀ + v₀)) := by
      have ha1 := hadd (u₀ + τ • d) (hU_01 τ hτ_mem) (v₀ + τ • d') (hV_01 τ hτ_mem)
      have ha0 := hadd u₀ hu₀ v₀ hv₀; have ha_uv := hadd u hu v hv
      rw [h_sum_tau] at ha1; rw [huv] at ha_uv
      linear_combination h_u_tau + h_v_tau - ha1 + ha0 + τ * ha_uv - τ * ha0
    have hτ2_norm : ‖(((τ / 2) • p : L) : E)‖ ≤ δ := by
      have hε_norm := norm_smul_le_of_div_bound hδ.le hdenom p (by linarith)
      rw [Submodule.coe_smul_of_tower, norm_smul, Real.norm_of_nonneg (half_pos hτ_pos).le]
      rw [Submodule.coe_smul_of_tower, norm_smul, Real.norm_of_nonneg hε_pos.le] at hε_norm
      exact (mul_le_mul_of_nonneg_right (by dsimp [τ]; linarith) (norm_nonneg _)).trans hε_norm
    have hball_τ2 := hball ((τ / 2) • p) hτ2_norm
    have hi_τ2 := h_i ((τ / 2) • p) hball_τ2.1; have hii_τ2 := h_ii ((τ / 2) • p) hball_τ2.2
    have ha_τ2 := hadd _ hball_τ2.1 _ hball_τ2.2; have ha0 := hadd u₀ hu₀ v₀ hv₀
    rw [show (u₀ + (((τ / 2) • p : L) : E)) + (v₀ + (((τ / 2) • p : L) : E)) =
        u₀ + v₀ + τ • (p : E) by
      rw [Submodule.coe_smul_of_tower, add_add_add_comm, ← add_smul, add_halves]] at ha_τ2
    simp only [map_smul, smul_eq_mul] at hi_τ2 hii_τ2
    linarith [mul_left_cancel₀ hτ_pos.ne' (by linarith :
      τ * (π (u₀ + v₀ + (p : E)) - π (u₀ + v₀)) = τ * g p)]
  · exact ⟨0, fun u₀ hu₀ v₀ hv₀ h ↦ (hex ⟨u₀, hu₀, v₀, hv₀, h⟩).elim⟩

/-- **Full-Space Pexider Interval Lemma**: specializing `subspace_interval_lemma` to `L = ⊤` yields
`g : Module.Dual ℝ E` governing `π` across `U`, `V`, and `U + V` at every interior pair
`(u₀, v₀) ∈ U × V`. -/
theorem full_space_interval_lemma {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V) {π : E → ℝ}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, |π u| ≤ M) (hadd : IsAdditiveOn π U V) :
    ∃ g : Module.Dual ℝ E, ∀ u₀ ∈ U, ∀ v₀ ∈ V,
      (∃ δ > 0, ∀ p : E, ‖p‖ ≤ δ → u₀ + p ∈ U ∧ v₀ + p ∈ V) →
      (∀ p : E, u₀ + p ∈ U → π (u₀ + p) = π u₀ + g p) ∧
        (∀ p : E, v₀ + p ∈ V → π (v₀ + p) = π v₀ + g p) ∧
        (∀ p : E, u₀ + v₀ + p ∈ U + V → π (u₀ + v₀ + p) = π (u₀ + v₀) + g p) := by
  obtain ⟨g_top, hg_top⟩ := subspace_interval_lemma hU hV hbdd hadd (⊤ : Submodule ℝ E)
  refine ⟨g_top.comp Submodule.topEquiv.symm.toLinearMap, fun u₀ hu₀ v₀ hv₀ ⟨δ, hδ, hball⟩ ↦ ?_⟩
  obtain ⟨hi, hii, hiii⟩ := hg_top u₀ hu₀ v₀ hv₀ ⟨δ, hδ, fun p hp ↦ hball (p : E) hp⟩
  exact ⟨fun p hp ↦ hi ⟨p, trivial⟩ hp, fun p hp ↦ hii ⟨p, trivial⟩ hp,
    fun p hp ↦ hiii ⟨p, trivial⟩ hp⟩

end SubspaceInterval

/-! ### Euclidean Planar Separation Witnesses -/

section PlanarWitnesses

/-- Canonical two-dimensional linear witness `π x = 3 * x 0 - 2 * x 1` on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarAffineWitness (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 3 * x 0 - 2 * x 1

/-- Evaluation formula for `planarAffineWitness x`: `3 * x 0 - 2 * x 1`. -/
@[simp, grind =]
theorem planarAffineWitness_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarAffineWitness x = 3 * x 0 - 2 * x 1 := by rfl

/-- Canonical two-dimensional quadratic witness `π_bad x = (x 0) ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarQuadraticWitness (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2

/-- Evaluation formula for `planarQuadraticWitness x`: `(x 0) ^ 2`. -/
@[simp, grind =]
theorem planarQuadraticWitness_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadraticWitness x = (x 0) ^ 2 := by rfl

/-- The Euclidean planar unit box `[0, 1]² ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def planarUnitBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1}

/-- Definitional set formula for `planarUnitBox`. -/
theorem planarUnitBox_def :
    planarUnitBox = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} := by
  rfl

/-- Membership characterization of `planarUnitBox`: both coordinates lie in `[0, 1]`. -/
@[simp, grind =]
theorem mem_planarUnitBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarUnitBox ↔ x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 := by rfl

/-- The linear functional `planarAffineWitness` is subadditive on `EuclideanSpace ℝ (Fin 2)`. -/
theorem subadditive_planarAffineWitness : Subadditive planarAffineWitness := by
  intro x y; simp only [planarAffineWitness_apply, PiLp.add_apply]; linarith

/-- The quadratic functional `planarQuadraticWitness` is not subadditive on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_subadditive_planarQuadraticWitness : ¬ Subadditive planarQuadraticWitness := by
  intro h
  have h1 := h (WithLp.toLp 2 (fun _ ↦ 1)) (WithLp.toLp 2 (fun _ ↦ 1))
  simp only [planarQuadraticWitness_apply, PiLp.add_apply] at h1
  norm_num at h1

/-- `planarAffineWitness` satisfies `IsAdditiveOn` on `planarUnitBox × planarUnitBox`. -/
theorem isAdditiveOn_planarAffineWitness :
    IsAdditiveOn planarAffineWitness planarUnitBox planarUnitBox := by
  intro u _ v _; simp only [planarAffineWitness_apply, PiLp.add_apply]; ring

/-- `planarAffineWitness` satisfies `IsPexiderOn` on `planarUnitBox × planarUnitBox`. -/
theorem isPexiderOn_planarAffineWitness :
    IsPexiderOn planarAffineWitness planarAffineWitness planarAffineWitness
      planarUnitBox planarUnitBox :=
  isAdditiveOn_planarAffineWitness.isPexiderOn

/-- `planarQuadraticWitness` fails `IsAdditiveOn` on `planarUnitBox × planarUnitBox`. -/
theorem not_isAdditiveOn_planarQuadraticWitness :
    ¬ IsAdditiveOn planarQuadraticWitness planarUnitBox planarUnitBox := by
  rw [isAdditiveOn_iff]
  push Not
  refine ⟨WithLp.toLp 2 (fun _ ↦ 1), ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩,
    WithLp.toLp 2 (fun _ ↦ 1), ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩, ?_⟩
  simp only [planarQuadraticWitness_apply, PiLp.add_apply]; norm_num

/-- `planarQuadraticWitness` fails self-Pexider additivity on `planarUnitBox × planarUnitBox`. -/
theorem not_isPexiderOn_planarQuadraticWitness :
    ¬ IsPexiderOn planarQuadraticWitness planarQuadraticWitness planarQuadraticWitness
      planarUnitBox planarUnitBox := by
  rw [isPexiderOn_self_iff_isAdditiveOn]
  exact not_isAdditiveOn_planarQuadraticWitness

/-- The Euclidean planar unit box `planarUnitBox` is convex over `ℝ`. -/
theorem convex_planarUnitBox : Convex ℝ planarUnitBox := by
  intro x hx y hy a b ha hb hab
  rw [mem_planarUnitBox_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
    ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩

/-- On the Euclidean planar unit box `planarUnitBox`, `planarAffineWitness` satisfies the explicit
bound `|planarAffineWitness u| ≤ 5`. -/
theorem abs_planarAffineWitness_le_five :
    ∀ u ∈ planarUnitBox, |planarAffineWitness u| ≤ 5 := fun u hu ↦ by
  rw [mem_planarUnitBox_iff] at hu
  rw [planarAffineWitness_apply, abs_le]
  exact ⟨by linarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2],
    by linarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2]⟩

/-- `planarAffineWitness` is uniformly bounded in absolute value on `planarUnitBox`. -/
theorem bdd_planarAffineWitness_on_planarUnitBox :
    ∃ M : ℝ, ∀ u ∈ planarUnitBox, |planarAffineWitness u| ≤ M :=
  ⟨5, abs_planarAffineWitness_le_five⟩

end PlanarWitnesses

end Subadditive
