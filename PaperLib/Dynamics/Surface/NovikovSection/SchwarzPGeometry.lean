module

public import PaperLib.Dynamics.Surface.NovikovSection.HeegaardGenus

/-!
# Height Critical Points and Geometry of Schwarz's P-Surface

Differential-topological and analytic geometry of linear height functionals `⟨H, ·⟩` on
triply-periodic level surfaces in `𝕋³ = ℝ³ / ℤ³`, specialized to Schwarz's P-surface
`zeroSurface unitTorusCos`:

1. **Height critical points (`heightCritPoints H f`)**: definition as the torus projection of
   `{x ∈ periodicLift (zeroSurface f) | ∃ c : ℝ, gradient (f ∘ torusProj) x = c • H}`,
   membership criteria, nonzero scaling and negation invariance, and equivalence with
   `Function.planeGradient H (f ∘ torusProj) x = 0` when `‖H‖ = 1`.
2. **Path-connectedness and topological rank of Schwarz's P-surface**: explicit quarter-integer
   grid paths and cosine-branch homotopy proving `isPathConnected_periodicLift_unitTorusCos` and
   `topologicalRank_zeroSurface_unitTorusCos = 3`.
3. **Absence of height local extrema**: full proof (under standard Lean axioms) of
   `hasNoHeightLocalExtrema_periodicLift_unitTorusCos` across non-critical points (tangent-plane
   perturbation), ordinary saddles (strictly indefinite bordered Hessian on `(∇F)ᗮ`), and monkey
   saddles (`cos = 0`, cubic harmonic perturbation).
4. **Sharp four-saddle upper bound**: proof that `heightCritPoints H unitTorusCos` is finite with
   `ncard ≤ 4` for every `H ≠ 0`, attained with equality `ncard = 4` at `H = e₂`.

## Main definitions

- `PaperLib.Dynamics.heightCritPoints`

## Main results

- `PaperLib.Dynamics.mem_heightCritPoints_iff`,
  `PaperLib.Dynamics.torusProj_mem_heightCritPoints_iff`,
  `PaperLib.Dynamics.heightCritPoints_subset_zeroSurface`,
  `PaperLib.Dynamics.heightCritPoints_smul_left`,
  `PaperLib.Dynamics.heightCritPoints_neg_left`,
  `PaperLib.Dynamics.torusProj_mem_heightCritPoints_iff_planeGradient_eq_zero`
- `PaperLib.Dynamics.hasGradientAt_unitTorusCos_comp`,
  `PaperLib.Dynamics.gradient_unitTorusCos_comp_apply`,
  `PaperLib.Dynamics.isPathConnected_periodicLift_unitTorusCos`,
  `PaperLib.Dynamics.topologicalRank_zeroSurface_unitTorusCos`,
  `PaperLib.Dynamics.hasNoHeightLocalExtrema_periodicLift_unitTorusCos`,
  `PaperLib.Dynamics.heightCritPoints_unitTorusCos_finite_and_ncard_le_four`,
  `PaperLib.Dynamics.heightCritPoints_unitTorusCos_e2_ncard`
-/

public section

namespace PaperLib.Dynamics

open Filter Set
open scoped ContDiff Manifold Topology

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "𝕋³" => UnitAddTorus (Fin 3)

/-! ### Section 1: Height Critical Points on Smooth Torus Level Surfaces -/

section HeightCritPoints

/-- Height critical locus `Crit_H(M_f) ⊆ zeroSurface f` of the linear height functional `⟨H, ·⟩` on
the zero-level surface `zeroSurface f ⊆ 𝕋³`: points `torusProj x` with `f (torusProj x) = 0` at
which `gradient (f ∘ torusProj) x` is a scalar multiple of `H`. -/
def heightCritPoints (H : E₃) (f : 𝕋³ → ℝ) : Set 𝕋³ :=
  torusProj '' {x ∈ periodicLift (zeroSurface f) | ∃ c : ℝ, gradient (f ∘ torusProj) x = c • H}

lemma heightCritPoints_def (H : E₃) (f : 𝕋³ → ℝ) :
    heightCritPoints H f =
      torusProj ''
        {x ∈ periodicLift (zeroSurface f) | ∃ c : ℝ, gradient (f ∘ torusProj) x = c • H} := by rfl

/-- Membership characterization of `heightCritPoints H f`. -/
theorem mem_heightCritPoints_iff {H : E₃} {f : 𝕋³ → ℝ} {q : 𝕋³} :
    q ∈ heightCritPoints H f ↔
      ∃ x : E₃, torusProj x = q ∧ f q = 0 ∧ ∃ c : ℝ, gradient (f ∘ torusProj) x = c • H := by
  rw [heightCritPoints_def, mem_image]
  refine ⟨fun ⟨x, ⟨hx0, hc⟩, hxq⟩ ↦
      ⟨x, hxq, hxq ▸ (mem_zeroSurface.mp (mem_periodicLift.mp hx0)), hc⟩,
    fun ⟨x, hxq, hfq, hc⟩ ↦ ⟨x, ⟨by rw [mem_periodicLift, mem_zeroSurface, hxq]; exact hfq, hc⟩,
      hxq⟩⟩

private lemma periodic_comp_torusProj (f : 𝕋³ → ℝ) (z : Fin 3 → ℤ) :
    Function.Periodic (f ∘ torusProj) (intVec z) := fun x ↦ by
  simp only [Function.comp_apply, torusProj_add_intVec]

/-- Lift-level membership characterization of `heightCritPoints H f`. -/
theorem torusProj_mem_heightCritPoints_iff {H : E₃} {f : 𝕋³ → ℝ} {x : E₃} :
    torusProj x ∈ heightCritPoints H f ↔
      f (torusProj x) = 0 ∧ ∃ c : ℝ, gradient (f ∘ torusProj) x = c • H := by
  rw [mem_heightCritPoints_iff]
  refine ⟨fun ⟨y, hyx, hfx, c, hc⟩ ↦ ⟨hfx, c, ?_⟩, fun ⟨hfx, hc⟩ ↦ ⟨x, rfl, hfx, hc⟩⟩
  obtain ⟨z, rfl⟩ := torusProj_eq_iff.mp hyx.symm
  rwa [(periodic_comp_torusProj f z).gradient_add x] at hc

/-- Every height critical point of `(H, f)` lies on `zeroSurface f`. -/
theorem heightCritPoints_subset_zeroSurface (H : E₃) (f : 𝕋³ → ℝ) :
    heightCritPoints H f ⊆ zeroSurface f := fun _ hq ↦
  (mem_heightCritPoints_iff.mp hq).choose_spec.2.1

/-- Scaling `H` by any nonzero real `c ≠ 0` leaves `heightCritPoints H f` unchanged. -/
theorem heightCritPoints_smul_left {c : ℝ} (hc : c ≠ 0) (H : E₃) (f : 𝕋³ → ℝ) :
    heightCritPoints (c • H) f = heightCritPoints H f := by
  ext q; obtain ⟨x, rfl⟩ := surjective_torusProj q
  rw [torusProj_mem_heightCritPoints_iff, torusProj_mem_heightCritPoints_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨a, ha⟩ ↦ ⟨a * c, by rwa [mul_smul]⟩,
    fun ⟨a, ha⟩ ↦ ⟨a / c, by rw [smul_smul, div_mul_cancel₀ _ hc, ha]⟩⟩

/-- Negating `H` leaves `heightCritPoints H f` unchanged. -/
@[simp] theorem heightCritPoints_neg_left (H : E₃) (f : 𝕋³ → ℝ) :
    heightCritPoints (-H) f = heightCritPoints H f := by
  simpa using heightCritPoints_smul_left (neg_ne_zero.mpr one_ne_zero) H f

/-- When `‖H‖ = 1`, `torusProj x ∈ heightCritPoints H f` iff `f (torusProj x) = 0` and the projected
plane gradient `Function.planeGradient H (f ∘ torusProj) x` vanishes. -/
theorem torusProj_mem_heightCritPoints_iff_planeGradient_eq_zero {H : E₃} (hH : ‖H‖ = 1)
    (f : 𝕋³ → ℝ) (x : E₃) :
    torusProj x ∈ heightCritPoints H f ↔
      f (torusProj x) = 0 ∧ Function.planeGradient H (f ∘ torusProj) x = 0 := by
  rw [torusProj_mem_heightCritPoints_iff, Function.planeGradient_eq_zero_iff hH]

end HeightCritPoints

/-! ### Section 2: Gradient, Path-Connectedness, and Topological Rank of `unitTorusCos` -/

section UnitTorusCosPathConnected

private lemma mem_periodicLift_unitTorusCos_iff {x : E₃} :
    x ∈ periodicLift (zeroSurface unitTorusCos) ↔
      ∑ i : Fin 3, Real.cos (2 * Real.pi * x i) = 0 := by
  simp [mem_periodicLift, mem_zeroSurface]

/-- Exact gradient of the lifted Schwarz P potential `unitTorusCos ∘ torusProj`. -/
theorem hasGradientAt_unitTorusCos_comp (x : E₃) :
    HasGradientAt (unitTorusCos ∘ torusProj)
      (WithLp.toLp 2 fun i : Fin 3 ↦ -(2 * Real.pi * Real.sin (2 * Real.pi * x i))) x := by
  have hfun : unitTorusCos ∘ torusProj = fun y : E₃ ↦ ∑ i : Fin 3, Real.cos (2 * Real.pi * y i) :=
    funext unitTorusCos_torusProj
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin 3,
      HasFDerivAt (fun y : E₃ ↦ Real.cos (2 * Real.pi * y i))
        ((-(2 * Real.pi * Real.sin (2 * Real.pi * x i))) •
          (EuclideanSpace.proj i : E₃ →L[ℝ] ℝ)) x := fun i ↦ by
    have hlin : HasFDerivAt (fun y : E₃ ↦ 2 * Real.pi * y i)
        ((2 * Real.pi) • (EuclideanSpace.proj i : E₃ →L[ℝ] ℝ)) x := by
      simpa using ((EuclideanSpace.proj i : E₃ →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul
        (2 * Real.pi)
    have hcos := (Real.hasDerivAt_cos (2 * Real.pi * x i)).comp_hasFDerivAt x hlin
    have hsmul : (-Real.sin (2 * Real.pi * x i)) • ((2 * Real.pi) •
        (EuclideanSpace.proj i : E₃ →L[ℝ] ℝ)) =
        (-(2 * Real.pi * Real.sin (2 * Real.pi * x i))) • (EuclideanSpace.proj i : E₃ →L[ℝ] ℝ) := by
      rw [smul_smul]; congr 1; ring
    rwa [hsmul] at hcos
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm i
  convert hsum using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v i * (-(2 * Real.pi * Real.sin (2 * Real.pi * x i))) =
    -(2 * Real.pi * Real.sin (2 * Real.pi * x i)) * v i
  ring

/-- Coordinate evaluation of `gradient (unitTorusCos ∘ torusProj) x`. -/
theorem gradient_unitTorusCos_comp_apply (x : E₃) (i : Fin 3) :
    gradient (unitTorusCos ∘ torusProj) x i = -(2 * Real.pi * Real.sin (2 * Real.pi * x i)) := by
  rw [(hasGradientAt_unitTorusCos_comp x).gradient]

private noncomputable def quarterGrid (k : Fin 3 → ℤ) : E₃ :=
  WithLp.toLp 2 fun i ↦ 1 / 4 + (k i : ℝ) / 2

private lemma quarterGrid_mem (k : Fin 3 → ℤ) :
    quarterGrid k ∈ periodicLift (zeroSurface unitTorusCos) := by
  rw [mem_periodicLift_unitTorusCos_iff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change Real.cos (2 * Real.pi * (1 / 4 + (k i : ℝ) / 2)) = 0
  rw [show 2 * Real.pi * (1 / 4 + (k i : ℝ) / 2) = Real.pi / 2 + (k i : ℝ) * Real.pi by ring,
    Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]

private lemma cos_quarter_shift (k : ℤ) (u : ℝ) :
    Real.cos (2 * Real.pi * (1 / 4 + (k : ℝ) / 2 + u)) =
      -((-1 : ℝ) ^ k * Real.sin (2 * Real.pi * u)) := by
  rw [show 2 * Real.pi * (1 / 4 + (k : ℝ) / 2 + u) =
      (2 * Real.pi * u + Real.pi / 2) + (k : ℝ) * Real.pi by ring,
    Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two]
  ring

private lemma quarterGrid_joinedIn_step (k : Fin 3 → ℤ) (j : Fin 3) :
    JoinedIn (periodicLift (zeroSurface unitTorusCos))
      (quarterGrid k) (quarterGrid (k + Pi.single j 1)) := by
  let i : Fin 3 := j + 1
  have hij : i ≠ j := by fin_cases j <;> decide
  let s : ℝ := if Even (k i + k j) then -1 else 1
  have hs_cancel : (-1 : ℝ) ^ (k i) * s + (-1 : ℝ) ^ (k j) = 0 := by
    dsimp only [s]; split_ifs with hev
    · have hpow : (-1 : ℝ) ^ (k i) = (-1 : ℝ) ^ (k j) := by
        have hsub : Even (k i - k j) := by
          rcases hev with ⟨m, hm⟩; exact ⟨m - k j, by omega⟩
        have h1 : (-1 : ℝ) ^ (k i - k j) = 1 := hsub.neg_one_zpow
        rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0)] at h1
        exact (div_eq_one_iff_eq (zpow_ne_zero _ (by norm_num))).mp h1
      rw [hpow]; ring
    · have hodd : Odd (k i - k j) := by
        rcases Int.not_even_iff_odd.mp hev with ⟨m, hm⟩; exact ⟨m - k j, by omega⟩
      have hpow : (-1 : ℝ) ^ (k i) = -((-1 : ℝ) ^ (k j)) := by
        have h1 : (-1 : ℝ) ^ (k i - k j) = -1 := hodd.neg_one_zpow
        rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0)] at h1
        have hmul := congr_arg (· * (-1 : ℝ) ^ (k j)) h1
        rw [div_mul_cancel₀ _ (zpow_ne_zero _ (by norm_num))] at hmul; linarith
      rw [hpow]; ring
  let mid : E₃ := WithLp.toLp 2 fun r ↦
    if r = i then quarterGrid k i + s / 4
    else if r = j then quarterGrid k j + 1 / 4
    else quarterGrid k r
  let γ₁ : Path (quarterGrid k) mid :=
    { toFun t := WithLp.toLp 2 fun r ↦
        if r = i then quarterGrid k i + s * ((t : ℝ) / 4)
        else if r = j then quarterGrid k j + (t : ℝ) / 4
        else quarterGrid k r
      continuous_toFun := by
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun r ↦ ?_)
        split_ifs <;> fun_prop
      source' := by
        ext r; change (if r = i then _ else if r = j then _ else _) = quarterGrid k r
        split_ifs with h1 h2
        · subst h1; simp
        · subst h2; simp
        · rfl
      target' := by
        ext r; change (if r = i then _ else if r = j then _ else _) = mid r
        dsimp only [mid]; split_ifs <;> simp [div_eq_mul_inv] }
  let γ₂ : Path mid (quarterGrid (k + Pi.single j 1)) :=
    { toFun t := WithLp.toLp 2 fun r ↦
        if r = i then quarterGrid k i + s * ((1 - (t : ℝ)) / 4)
        else if r = j then quarterGrid k j + (1 + (t : ℝ)) / 4
        else quarterGrid k r
      continuous_toFun := by
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun r ↦ ?_)
        split_ifs <;> fun_prop
      source' := by
        ext r; change (if r = i then _ else if r = j then _ else _) = mid r
        dsimp only [mid]; split_ifs <;> simp [div_eq_mul_inv]
      target' := by
        ext r; change (if r = i then _ else if r = j then _ else _) = _
        by_cases hri : r = i
        · subst hri; simp [quarterGrid, hij]
        · by_cases hrj : r = j
          · subst hrj; simp [quarterGrid, hri]; ring
          · simp [quarterGrid, hri, hrj] }
  have hcos_other : ∀ r : Fin 3, r ≠ i → r ≠ j → Real.cos (2 * Real.pi * quarterGrid k r) = 0 :=
    fun r _ _ ↦ by
      change Real.cos (2 * Real.pi * (1 / 4 + (k r : ℝ) / 2)) = 0
      rw [show 2 * Real.pi * (1 / 4 + (k r : ℝ) / 2) = Real.pi / 2 + (k r : ℝ) * Real.pi by ring,
        Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  have hsin_s : ∀ u : ℝ, Real.sin (2 * Real.pi * (s * u)) = s * Real.sin (2 * Real.pi * u) :=
    fun u ↦ by
      dsimp only [s]; split_ifs
      · rw [show 2 * Real.pi * (-1 * u) = -(2 * Real.pi * u) by ring, Real.sin_neg]; ring
      · simp
  have hsum_ij : ∀ (f : Fin 3 → ℝ), (∀ r, r ≠ i → r ≠ j → f r = 0) →
      ∑ r : Fin 3, f r = f i + f j := fun f hf ↦ by
    rw [Fin.sum_univ_three]
    fin_cases j
    · have h2 := hf 2 (by decide) (by decide)
      change f 0 + f 1 + f 2 = f (0 + 1) + f 0; rw [show (0 : Fin 3) + 1 = 1 by decide]; linarith
    · have h0 := hf 0 (by decide) (by decide)
      change f 0 + f 1 + f 2 = f (1 + 1) + f 1; rw [show (1 : Fin 3) + 1 = 2 by decide]; linarith
    · have h1 := hf 1 (by decide) (by decide)
      change f 0 + f 1 + f 2 = f (2 + 1) + f 2; rw [show (2 : Fin 3) + 1 = 0 by decide]; linarith
  have hγ₁ : ∀ t : unitInterval, γ₁ t ∈ periodicLift (zeroSurface unitTorusCos) := fun t ↦ by
    rw [mem_periodicLift_unitTorusCos_iff, hsum_ij _ fun r hri hrj ↦ by
      simpa [γ₁, hri, hrj] using hcos_other r hri hrj]
    simp only [γ₁, Path.coe_mk_mk, WithLp.ofLp_toLp, ↓reduceIte, hij.symm]
    change Real.cos (2 * Real.pi * (1 / 4 + (k i : ℝ) / 2 + s * ((t : ℝ) / 4))) +
        Real.cos (2 * Real.pi * (1 / 4 + (k j : ℝ) / 2 + (t : ℝ) / 4)) = 0
    rw [cos_quarter_shift, cos_quarter_shift, hsin_s]
    calc -((-1 : ℝ) ^ k i * (s * Real.sin (2 * Real.pi * ((t : ℝ) / 4)))) +
          -((-1 : ℝ) ^ k j * Real.sin (2 * Real.pi * ((t : ℝ) / 4)))
        = -(((-1 : ℝ) ^ k i * s + (-1 : ℝ) ^ k j) * Real.sin (2 * Real.pi * ((t : ℝ) / 4))) := by
          ring
      _ = 0 := by rw [hs_cancel, zero_mul, neg_zero]
  have hγ₂ : ∀ t : unitInterval, γ₂ t ∈ periodicLift (zeroSurface unitTorusCos) := fun t ↦ by
    rw [mem_periodicLift_unitTorusCos_iff, hsum_ij _ fun r hri hrj ↦ by
      simpa [γ₂, hri, hrj] using hcos_other r hri hrj]
    simp only [γ₂, Path.coe_mk_mk, WithLp.ofLp_toLp, ↓reduceIte, hij.symm]
    have hcos_j : Real.cos (2 * Real.pi * (1 / 4 + (k j : ℝ) / 2 + (1 + (t : ℝ)) / 4)) =
        -((-1 : ℝ) ^ k j * Real.sin (2 * Real.pi * ((1 - (t : ℝ)) / 4))) := by
      rw [show 2 * Real.pi * (1 / 4 + (k j : ℝ) / 2 + (1 + (t : ℝ)) / 4) =
          ((Real.pi - 2 * Real.pi * ((1 - (t : ℝ)) / 4)) + Real.pi / 2) + (k j : ℝ) * Real.pi by
            ring,
        Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, Real.sin_pi_sub]
      ring
    change Real.cos (2 * Real.pi * (1 / 4 + (k i : ℝ) / 2 + s * ((1 - (t : ℝ)) / 4))) +
        Real.cos (2 * Real.pi * (1 / 4 + (k j : ℝ) / 2 + (1 + (t : ℝ)) / 4)) = 0
    rw [cos_quarter_shift, hsin_s, hcos_j]
    calc -((-1 : ℝ) ^ k i * (s * Real.sin (2 * Real.pi * ((1 - (t : ℝ)) / 4)))) +
          -((-1 : ℝ) ^ k j * Real.sin (2 * Real.pi * ((1 - (t : ℝ)) / 4)))
        = -(((-1 : ℝ) ^ k i * s + (-1 : ℝ) ^ k j) *
            Real.sin (2 * Real.pi * ((1 - (t : ℝ)) / 4))) := by ring
      _ = 0 := by rw [hs_cancel, zero_mul, neg_zero]
  exact JoinedIn.trans ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩

private lemma quarterGrid_joinedIn_zero (k : Fin 3 → ℤ) :
    JoinedIn (periodicLift (zeroSurface unitTorusCos)) (quarterGrid 0) (quarterGrid k) := by
  have hstep_z : ∀ (j : Fin 3) (n : ℤ) (m : Fin 3 → ℤ),
      JoinedIn (periodicLift (zeroSurface unitTorusCos))
        (quarterGrid m) (quarterGrid (m + Pi.single j n)) := fun j n ↦ by
    induction n using Int.induction_on with
    | zero => intro m; simp [JoinedIn.refl (quarterGrid_mem m)]
    | succ a ih =>
      intro m
      have h1 := ih m
      have h2 := quarterGrid_joinedIn_step (m + Pi.single j (a : ℤ)) j
      rw [add_assoc, ← Pi.single_add] at h2
      simpa [Nat.cast_add, Nat.cast_one] using h1.trans h2
    | pred a ih =>
      intro m
      have h1 := ih m
      have h2 := (quarterGrid_joinedIn_step (m + Pi.single j (-(a : ℤ) - 1)) j).symm
      rw [add_assoc, ← Pi.single_add, sub_add_cancel] at h2
      exact h1.trans h2
  have h0 := hstep_z 0 (k 0) 0
  have h1 := hstep_z 1 (k 1) (0 + Pi.single 0 (k 0))
  have h2 := hstep_z 2 (k 2) ((0 + Pi.single 0 (k 0)) + Pi.single 1 (k 1))
  have hk : ((0 + Pi.single 0 (k 0)) + Pi.single 1 (k 1)) + Pi.single 2 (k 2) = k := by
    ext r; fin_cases r <;> simp
  rw [hk] at h2
  exact (h0.trans h1).trans h2

private noncomputable def cosBranch (a u : ℝ) : ℝ :=
  (⌊2 * a⌋ : ℝ) / 2 + Real.arccos (if Even ⌊2 * a⌋ then u else -u) / (2 * Real.pi)

private lemma continuous_cosBranch (a : ℝ) : Continuous (cosBranch a) := by
  unfold cosBranch; split_ifs <;> fun_prop

private lemma cos_cosBranch {a u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    Real.cos (2 * Real.pi * cosBranch a u) = u := by
  unfold cosBranch
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_add, show 2 * Real.pi * ((⌊2 * a⌋ : ℝ) / 2) = (⌊2 * a⌋ : ℝ) * Real.pi by ring,
    mul_div_cancel₀ _ hpi, add_comm, Real.cos_add_int_mul_pi]
  split_ifs with hev
  · rw [Real.cos_arccos hu.1 hu.2, hev.neg_one_zpow, one_mul]
  · have hodd := Int.not_even_iff_odd.mp hev
    rw [Real.cos_arccos (by linarith [hu.2]) (by linarith [hu.1]), hodd.neg_one_zpow]
    ring

private lemma cosBranch_cos_self (a : ℝ) : cosBranch a (Real.cos (2 * Real.pi * a)) = a := by
  unfold cosBranch
  have hfl0 : (⌊2 * a⌋ : ℝ) ≤ 2 * a := Int.floor_le (2 * a)
  have hfl1 : 2 * a < (⌊2 * a⌋ : ℝ) + 1 := Int.lt_floor_add_one (2 * a)
  set θ : ℝ := 2 * Real.pi * a - (⌊2 * a⌋ : ℝ) * Real.pi
  have hθ0 : 0 ≤ θ := by nlinarith [Real.pi_pos]
  have hθ1 : θ ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hcos_θ : Real.cos θ = Real.cos (2 * Real.pi * a) * (-1 : ℝ) ^ ⌊2 * a⌋ := by
    have h1 := Real.cos_add_int_mul_pi (2 * Real.pi * a) (-⌊2 * a⌋)
    rw [show 2 * Real.pi * a + ((-⌊2 * a⌋ : ℤ) : ℝ) * Real.pi = θ by push_cast; dsimp [θ]; ring]
      at h1
    rw [h1, zpow_neg, show ((-1 : ℝ) ^ ⌊2 * a⌋)⁻¹ = (-1 : ℝ) ^ ⌊2 * a⌋ by
      rcases Int.even_or_odd ⌊2 * a⌋ with h | h <;> rw [h.neg_one_zpow] <;> norm_num, mul_comm]
  have harc : Real.arccos (if Even ⌊2 * a⌋ then Real.cos (2 * Real.pi * a) else
      -Real.cos (2 * Real.pi * a)) = θ := by
    split_ifs with hev
    · rw [← mul_one (Real.cos _), ← hev.neg_one_zpow, ← hcos_θ, Real.arccos_cos hθ0 hθ1]
    · have hodd := Int.not_even_iff_odd.mp hev
      rw [show -Real.cos (2 * Real.pi * a) = Real.cos (2 * Real.pi * a) * (-1 : ℝ) ^ ⌊2 * a⌋ by
        rw [hodd.neg_one_zpow]; ring, ← hcos_θ, Real.arccos_cos hθ0 hθ1]
  rw [harc]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]; dsimp [θ]; ring

private lemma cosBranch_zero (a : ℝ) : cosBranch a 0 = 1 / 4 + (⌊2 * a⌋ : ℝ) / 2 := by
  unfold cosBranch
  have h0 : (if Even ⌊2 * a⌋ then (0 : ℝ) else -(0 : ℝ)) = 0 := by simp
  rw [h0, Real.arccos_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- The periodic lift `periodicLift (zeroSurface unitTorusCos) ⊆ ℝ³` of Schwarz's P-surface is
path-connected. -/
theorem isPathConnected_periodicLift_unitTorusCos :
    IsPathConnected (periodicLift (zeroSurface unitTorusCos)) := by
  refine ⟨quarterGrid 0, quarterGrid_mem 0, fun x hx ↦ ?_⟩
  let k : Fin 3 → ℤ := fun i ↦ ⌊2 * x i⌋
  let γ : Path x (quarterGrid k) :=
    { toFun t := WithLp.toLp 2 fun i ↦
        cosBranch (x i) ((1 - (t : ℝ)) * Real.cos (2 * Real.pi * x i))
      continuous_toFun := by
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
        exact (continuous_cosBranch (x i)).comp (by fun_prop)
      source' := by ext i; simp [cosBranch_cos_self]
      target' := by ext i; simp [quarterGrid, k, cosBranch_zero] }
  have hγ : ∀ t : unitInterval, γ t ∈ periodicLift (zeroSurface unitTorusCos) := fun t ↦ by
    rw [mem_periodicLift_unitTorusCos_iff]
    have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have ht1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
    have hterm : ∀ i : Fin 3,
        Real.cos (2 * Real.pi * γ t i) = (1 - (t : ℝ)) * Real.cos (2 * Real.pi * x i) := fun i ↦ by
      refine cos_cosBranch ⟨?_, ?_⟩
      · nlinarith [Real.neg_one_le_cos (2 * Real.pi * x i)]
      · nlinarith [Real.cos_le_one (2 * Real.pi * x i)]
    simp_rw [hterm, ← Finset.mul_sum, mem_periodicLift_unitTorusCos_iff.mp hx, mul_zero]
  exact (quarterGrid_joinedIn_zero k).trans (JoinedIn.symm ⟨γ, hγ⟩)

/-- Schwarz's P-surface `zeroSurface unitTorusCos ⊆ 𝕋³` has topological rank `3`. -/
theorem topologicalRank_zeroSurface_unitTorusCos :
    topologicalRank (zeroSurface unitTorusCos) = 3 :=
  topologicalRank_eq_three_of_isPathConnected_periodicLift
    isPathConnected_periodicLift_unitTorusCos.nonempty isPathConnected_periodicLift_unitTorusCos

end UnitTorusCosPathConnected

/-! ### Section 3: Absence of Height Local Extrema on `periodicLift (zeroSurface unitTorusCos)` -/

section UnitTorusCosNoExtrema

private lemma pos_eventually_nhdsWithin_of_deriv_pos {φ : ℝ → ℝ} {d : ℝ} (h0 : φ 0 = 0)
    (hd : 0 < d) (hderiv : HasDerivAt φ d 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ t := by
  have hslope : Tendsto (fun t ↦ (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 d) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hderiv.hasDerivWithinAt (s := Ioi 0))
    refine (h.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := Ioi 0 \ {0})
      fun t ht ↦ ⟨ht, ne_of_gt ht⟩)).congr fun t ↦ ?_
    simp [slope_def_field]
  filter_upwards [hslope.eventually (Ioi_mem_nhds hd), self_mem_nhdsWithin] with t ht hpos
  rw [h0, sub_zero, lt_div_iff₀ hpos, zero_mul] at ht
  exact ht

private lemma neg_eventually_nhdsWithin_of_deriv_neg {φ : ℝ → ℝ} {d : ℝ} (h0 : φ 0 = 0)
    (hd : d < 0) (hderiv : HasDerivAt φ d 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t < 0 := by
  have h := pos_eventually_nhdsWithin_of_deriv_pos (φ := fun t ↦ -φ t) (d := -d)
    (by simp [h0]) (neg_pos.mpr hd) hderiv.neg
  exact h.mono fun t ht ↦ neg_pos.mp ht

private lemma pos_eventually_nhdsWithin_of_deriv_zero_deriv2_pos {φ φ' : ℝ → ℝ} {d2 : ℝ}
    (h0 : φ 0 = 0) (h'0 : φ' 0 = 0) (hd2 : 0 < d2)
    (hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hderiv2 : HasDerivAt φ' d2 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ t := by
  have hφ'_pos := pos_eventually_nhdsWithin_of_deriv_pos h'0 hd2 hderiv2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hφ'_pos
  obtain ⟨δ, hδ, hpos⟩ := hφ'_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht htp ↦ ?_⟩
  have htp' : 0 < t := htp
  have hcont : ContinuousOn φ (Icc 0 t) := fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt
  have hdiff : ∀ s ∈ Ioo 0 t, HasDerivAt φ (φ' s) s := fun s _ ↦ hderiv s
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' htp' hcont hdiff
  have hξ_pos : 0 < φ' ξ := hpos (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    exact hξ.2.trans (by simpa [Real.dist_eq, abs_of_pos htp'] using ht)) hξ.1
  rw [h0, sub_zero, sub_zero, eq_div_iff htp'.ne'] at hslope
  rw [← hslope]
  exact mul_pos hξ_pos htp'

private lemma neg_eventually_nhdsWithin_of_deriv_zero_deriv2_neg {φ φ' : ℝ → ℝ} {d2 : ℝ}
    (h0 : φ 0 = 0) (h'0 : φ' 0 = 0) (hd2 : d2 < 0)
    (hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hderiv2 : HasDerivAt φ' d2 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t < 0 := by
  have h := pos_eventually_nhdsWithin_of_deriv_zero_deriv2_pos (φ := fun t ↦ -φ t)
    (φ' := fun t ↦ -φ' t) (d2 := -d2) (by simp [h0]) (by simp [h'0]) (neg_pos.mpr hd2)
    (fun t ↦ (hderiv t).neg) hderiv2.neg
  exact h.mono fun t ht ↦ neg_pos.mp ht

private lemma exists_zero_on_Icc_of_opposite_signs {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hsign : g a * g b < 0) : ∃ u ∈ Icc a b, g u = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsign.ne) with ha | ha
  · have hb : 0 < g b := by nlinarith
    exact intermediate_value_Icc hab hcont ⟨ha.le, hb.le⟩
  · have hb : g b < 0 := by nlinarith
    exact intermediate_value_Icc' hab hcont ⟨hb.le, ha.le⟩

private lemma exists_pos_and_neg_of_indefinite_quad {A B C : ℝ} (hdisc : A * C - B ^ 2 < 0) :
    (∃ u v : ℝ, 0 < A * u ^ 2 + 2 * B * u * v + C * v ^ 2) ∧
      (∃ u v : ℝ, A * u ^ 2 + 2 * B * u * v + C * v ^ 2 < 0) := by
  have hneg : ∀ a b c : ℝ, a * c - b ^ 2 < 0 →
      ∃ u v : ℝ, a * u ^ 2 + 2 * b * u * v + c * v ^ 2 < 0 :=
    fun a b c hd ↦ by
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · exact ⟨1, 0, by nlinarith⟩
      · have hb : b ≠ 0 := fun hb0 ↦ by rw [hb0] at hd; norm_num at hd
        refine ⟨-(c + 1) / (2 * b), 1, ?_⟩
        have heq : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) * 1 + c * 1 ^ 2 =
            -1 := by field_simp [hb]; ring
        linarith
      · exact ⟨-b, a, by nlinarith⟩
  refine ⟨?_, hneg A B C hdisc⟩
  obtain ⟨u, v, huv⟩ := hneg (-A) (-B) (-C) (by linarith)
  exact ⟨u, v, by linarith⟩

private lemma hasDerivAt_unitTorusCos_quadCurve (x w H : E₃) (a : ℝ) :
    (∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ (unitTorusCos ∘ torusProj) (x + r • w + (a * r ^ 2) • H))
      (∑ i : Fin 3, -(2 * Real.pi *
        Real.sin (2 * Real.pi * (x i + t * w i + a * t ^ 2 * H i))) *
        (w i + 2 * a * t * H i)) t) ∧
    HasDerivAt (fun t : ℝ ↦ ∑ i : Fin 3, -(2 * Real.pi *
        Real.sin (2 * Real.pi * (x i + t * w i + a * t ^ 2 * H i))) *
        (w i + 2 * a * t * H i))
      (∑ i : Fin 3, (-(4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x i)) * w i ^ 2 -
        4 * Real.pi * a * Real.sin (2 * Real.pi * x i) * H i)) 0 := by
  have harg : ∀ (i : Fin 3) (t : ℝ),
      HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * (x i + r * w i + a * r ^ 2 * H i))
        (2 * Real.pi * (w i + 2 * a * t * H i)) t := fun i t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ x i + r * w i + a * r ^ 2 * H i)
        (w i + 2 * a * t * H i) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ x i + r * w i) (w i) t := by
        simpa [one_mul] using ((hasDerivAt_id' t).mul_const (w i)).const_add (x i)
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * t) t := by
        have hm := (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
        have hfun : (fun r : ℝ ↦ r ^ 2) = fun r : ℝ ↦ r * r := funext fun r ↦ sq r
        rw [hfun]; simpa [two_mul] using hm
      have hquad : HasDerivAt (fun r : ℝ ↦ a * r ^ 2 * H i) (2 * a * t * H i) t := by
        have hq := (hsq.const_mul a).mul_const (H i)
        have hd : a * (2 * t) * H i = 2 * a * t * H i := by ring
        rwa [hd] at hq
      exact hlin.fun_add hquad
    simpa using h1.const_mul (2 * Real.pi)
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hfun : (fun r : ℝ ↦ (unitTorusCos ∘ torusProj) (x + r • w + (a * r ^ 2) • H)) =
        fun r : ℝ ↦ ∑ i : Fin 3,
          Real.cos (2 * Real.pi * (x i + r * w i + a * r ^ 2 * H i)) := by
      ext r; simp only [Function.comp_apply, unitTorusCos_torusProj, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
    rw [hfun]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hc := (Real.hasDerivAt_cos _).comp t (harg i t)
    have hmul : -Real.sin (2 * Real.pi * (x i + t * w i + a * t ^ 2 * H i)) *
        (2 * Real.pi * (w i + 2 * a * t * H i)) =
        -(2 * Real.pi * Real.sin (2 * Real.pi * (x i + t * w i + a * t ^ 2 * H i))) *
          (w i + 2 * a * t * H i) := by ring
    rwa [hmul] at hc
  · refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hsin : HasDerivAt
        (fun t : ℝ ↦ -(2 * Real.pi * Real.sin (2 * Real.pi * (x i + t * w i + a * t ^ 2 * H i))))
        (-(2 * Real.pi * (Real.cos (2 * Real.pi * (x i + 0 * w i + a * 0 ^ 2 * H i)) *
          (2 * Real.pi * (w i + 2 * a * 0 * H i))))) 0 :=
      (((Real.hasDerivAt_sin _).comp 0 (harg i 0)).const_mul (2 * Real.pi)).neg
    have hlin : HasDerivAt (fun t : ℝ ↦ w i + 2 * a * t * H i) (2 * a * H i) 0 := by
      have h0 := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * a)).mul_const (H i)).const_add (w i)
      simpa [mul_one] using h0
    have hmul := hsin.mul hlin
    have hval : -(2 * Real.pi * (Real.cos (2 * Real.pi * (x i + 0 * w i + a * 0 ^ 2 * H i)) *
          (2 * Real.pi * (w i + 2 * a * 0 * H i)))) * (w i + 2 * a * 0 * H i) +
        -(2 * Real.pi * Real.sin (2 * Real.pi * (x i + 0 * w i + a * 0 ^ 2 * H i))) *
          (2 * a * H i) =
        -(4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x i)) * w i ^ 2 -
          4 * Real.pi * a * Real.sin (2 * Real.pi * x i) * H i := by simp; ring
    rwa [hval] at hmul

private lemma continuous_unitTorusCos_comp : Continuous (unitTorusCos ∘ torusProj) :=
  isMorse_unitTorusCos.contMDiff.continuous.comp continuous_torusProj

private lemma exists_higher_monkeySaddle {H x : E₃} {lam : ℝ} (hlam_ne : lam ≠ 0)
    (hlam : gradient (unitTorusCos ∘ torusProj) x = lam • H)
    (hc_zero : ∀ i : Fin 3, Real.cos (2 * Real.pi * x i) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ periodicLift (zeroSurface unitTorusCos), dist y x < ε ∧ inner ℝ H x < inner ℝ H y := by
  let F : E₃ → ℝ := unitTorusCos ∘ torusProj
  let s : Fin 3 → ℝ := fun i ↦ Real.sin (2 * Real.pi * x i)
  have hs_sq : ∀ i : Fin 3, s i ^ 2 = 1 := fun i ↦ by
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * x i); rw [hc_zero i] at h; linarith
  have hF_exact : ∀ (y : E₃), F (x + y) = -∑ i : Fin 3, s i * Real.sin (2 * Real.pi * y i) :=
    fun y ↦ by
      rw [show F (x + y) = ∑ i : Fin 3, Real.cos (2 * Real.pi * (x + y) i) from
          unitTorusCos_torusProj (x + y), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.add_apply]
      rw [mul_add, Real.cos_add, hc_zero i, zero_mul, zero_sub]
  let σ : ℝ := if 0 < lam then -1 else 1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_lam : σ / lam < 0 := by
    dsimp only [σ]; split_ifs with hl
    · exact div_neg_of_neg_of_pos (by norm_num) hl
    · exact div_neg_of_pos_of_neg zero_lt_one (lt_of_le_of_ne (not_lt.mp hl) hlam_ne)
  let t : ℝ := min (1 / 24) (ε / 10)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le : t ≤ 1 / 24 := min_le_left _ _
  have ht_lt_eps : t < ε / 9 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let t₁ : ℝ := -σ * t
  let w : ℝ → E₃ := fun u ↦ WithLp.toLp 2 ![s 0 * t₁, s 1 * t₁, s 2 * (-2 * t₁ + u)]
  have hsi : ∀ (i : Fin 3) (r : ℝ),
      s i * Real.sin (2 * Real.pi * (s i * r)) = Real.sin (2 * Real.pi * r) := fun i r ↦ by
    rcases sq_eq_one_iff.mp (hs_sq i) with h1 | h1
    · rw [h1]; simp
    · rw [h1, show 2 * Real.pi * (-1 * r) = -(2 * Real.pi * r) by ring, Real.sin_neg]; ring
  have hFw : ∀ u : ℝ, F (x + w u) =
      -(2 * Real.sin (2 * Real.pi * t₁) + Real.sin (2 * Real.pi * (-2 * t₁ + u))) := fun u ↦ by
    rw [hF_exact, Fin.sum_univ_three]
    change -(s 0 * Real.sin (2 * Real.pi * (s 0 * t₁)) +
      s 1 * Real.sin (2 * Real.pi * (s 1 * t₁)) +
      s 2 * Real.sin (2 * Real.pi * (s 2 * (-2 * t₁ + u)))) = _
    rw [hsi 0 t₁, hsi 1 t₁, hsi 2 (-2 * t₁ + u)]; ring
  have hsin_σ : ∀ r : ℝ, Real.sin (σ * r) = σ * Real.sin r := fun r ↦ by
    dsimp only [σ]; split_ifs <;> simp [Real.sin_neg]
  have hFw0 : F (x + w 0) =
      σ * (2 * Real.sin (2 * Real.pi * t) - Real.sin (4 * Real.pi * t)) := by
    rw [hFw 0, add_zero, show 2 * Real.pi * t₁ = -(σ * (2 * Real.pi * t)) by dsimp [t₁]; ring,
      show 2 * Real.pi * (-2 * t₁) = σ * (4 * Real.pi * t) by dsimp [t₁]; ring,
      Real.sin_neg, hsin_σ, hsin_σ]; ring
  have hFw2 : F (x + w (σ * (2 * t))) =
      -σ * (Real.sin (8 * Real.pi * t) - 2 * Real.sin (2 * Real.pi * t)) := by
    rw [hFw (σ * (2 * t)), show 2 * Real.pi * t₁ = -(σ * (2 * Real.pi * t)) by dsimp [t₁]; ring,
      show 2 * Real.pi * (-2 * t₁ + σ * (2 * t)) = σ * (8 * Real.pi * t) by dsimp [t₁]; ring,
      Real.sin_neg, hsin_σ, hsin_σ]; ring
  set θ : ℝ := 2 * Real.pi * t
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ Real.pi / 12 := by dsimp only [θ]; nlinarith [Real.pi_pos]
  have hsinθ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hpos1 : 0 < 2 * Real.sin (2 * Real.pi * t) - Real.sin (4 * Real.pi * t) := by
    rw [show 4 * Real.pi * t = 2 * θ by dsimp [θ]; ring, Real.sin_two_mul]
    have hcos_lt : Real.cos θ < 1 := by
      have hsq := Real.sin_sq_add_cos_sq θ; nlinarith [Real.cos_le_one θ]
    nlinarith
  have hpos2 : 0 < Real.sin (8 * Real.pi * t) - 2 * Real.sin (2 * Real.pi * t) := by
    have h4 : Real.sin (8 * Real.pi * t) = 4 * Real.sin θ * Real.cos θ * Real.cos (2 * θ) := by
      rw [show 8 * Real.pi * t = 2 * (2 * θ) by dsimp [θ]; ring, Real.sin_two_mul,
        Real.sin_two_mul]; ring
    have hc1 : Real.sqrt 3 / 2 ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_six]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hθ_pos.le (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    have hc2 : Real.sqrt 3 / 2 ≤ Real.cos (2 * θ) := by
      rw [← Real.cos_pi_div_six]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hprod : 3 / 4 ≤ Real.cos θ * Real.cos (2 * θ) := by
      have hs3 : 0 ≤ Real.sqrt 3 / 2 := by positivity
      nlinarith
    rw [h4]; change 0 < 4 * Real.sin θ * Real.cos θ * Real.cos (2 * θ) - 2 * Real.sin θ
    nlinarith
  let g : ℝ → ℝ := fun r ↦ F (x + w (σ * r))
  have hg_cont : Continuous g := continuous_unitTorusCos_comp.comp <| continuous_const.add <|
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
      fin_cases i <;> dsimp [w] <;> fun_prop
  have hg0 : g 0 = σ * (2 * Real.sin (2 * Real.pi * t) - Real.sin (4 * Real.pi * t)) := by
    simpa [g] using hFw0
  have hg2 : g (2 * t) = -σ * (Real.sin (8 * Real.pi * t) - 2 * Real.sin (2 * Real.pi * t)) :=
    hFw2
  have hgsign : g 0 * g (2 * t) < 0 := by
    rw [hg0, hg2]
    have hprod : 0 < (2 * Real.sin (2 * Real.pi * t) - Real.sin (4 * Real.pi * t)) *
        (Real.sin (8 * Real.pi * t) - 2 * Real.sin (2 * Real.pi * t)) := mul_pos hpos1 hpos2
    nlinarith [hσ_sq]
  obtain ⟨r, hr, hgr⟩ := exists_zero_on_Icc_of_opposite_signs (by linarith : (0 : ℝ) ≤ 2 * t)
    hg_cont.continuousOn hgsign
  have hr_pos : 0 < r := lt_of_le_of_ne hr.1 fun h0 ↦ by
    rw [← h0, hg0] at hgr; have : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
    exact mul_ne_zero this hpos1.ne' hgr
  refine ⟨x + w (σ * r), mem_periodicLift.mpr hgr, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left]
    have hsq_le : ‖w (σ * r)‖ ^ 2 ≤ (5 * t) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      change ‖s 0 * t₁‖ ^ 2 + ‖s 1 * t₁‖ ^ 2 + ‖s 2 * (-2 * t₁ + σ * r)‖ ^ 2 ≤ (5 * t) ^ 2
      simp only [Real.norm_eq_abs, sq_abs, mul_pow, hs_sq, one_mul]
      have ht₁2 : t₁ ^ 2 = t ^ 2 := by dsimp [t₁]; nlinarith [hσ_sq]
      have h2r : (-2 * t₁ + σ * r) ^ 2 ≤ (4 * t) ^ 2 := by
        have heq : -2 * t₁ + σ * r = σ * (2 * t + r) := by dsimp [t₁]; ring
        rw [heq, mul_pow, hσ_sq, one_mul]
        nlinarith [hr.1, hr.2]
      nlinarith
    have hnorm_le : ‖w (σ * r)‖ ≤ 5 * t := by nlinarith [norm_nonneg (w (σ * r)), ht_pos]
    linarith
  · rw [inner_add_right, lt_add_iff_pos_right]
    have hgrad_w : inner ℝ (gradient F x) (w (σ * r)) = -(2 * Real.pi * (σ * r)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      change w (σ * r) 0 * gradient F x 0 + w (σ * r) 1 * gradient F x 1 +
          w (σ * r) 2 * gradient F x 2 = -(2 * Real.pi * (σ * r))
      simp only [gradient_unitTorusCos_comp_apply, F]
      change (s 0 * t₁) * -(2 * Real.pi * s 0) + (s 1 * t₁) * -(2 * Real.pi * s 1) +
        (s 2 * (-2 * t₁ + σ * r)) * -(2 * Real.pi * s 2) = -(2 * Real.pi * (σ * r))
      have h0 := hs_sq 0; have h1 := hs_sq 1; have h2 := hs_sq 2
      have hcalc : (s 0 * t₁) * -(2 * Real.pi * s 0) + (s 1 * t₁) * -(2 * Real.pi * s 1) +
          (s 2 * (-2 * t₁ + σ * r)) * -(2 * Real.pi * s 2) =
          -(2 * Real.pi) * (t₁ * s 0 ^ 2 + t₁ * s 1 ^ 2 + (-2 * t₁ + σ * r) * s 2 ^ 2) := by ring
      rw [hcalc, h0, h1, h2]; ring
    rw [hlam, inner_smul_left, RCLike.conj_to_real] at hgrad_w
    have hHw : inner ℝ H (w (σ * r)) = -(2 * Real.pi) * (σ / lam) * r := by
      field_simp [hlam_ne]; linarith
    rw [hHw]
    have hpos_coef : 0 < -(2 * Real.pi) * (σ / lam) := by nlinarith [Real.pi_pos, hσ_lam]
    exact mul_pos hpos_coef hr_pos

private lemma exists_higher_ordinarySaddle_sign {x w H : E₃} {lam Q a : ℝ} (hlam_ne : lam ≠ 0)
    (hx : x ∈ periodicLift (zeroSurface unitTorusCos))
    (hw_s : ∑ r : Fin 3, Real.sin (2 * Real.pi * x r) * w r = 0)
    (hQ_eq : Q = ∑ r : Fin 3, Real.cos (2 * Real.pi * x r) * w r ^ 2)
    (hsin_H : ∑ i : Fin 3, -(2 * Real.pi * Real.sin (2 * Real.pi * x i)) * H i = lam * ‖H‖ ^ 2)
    (hd2_zero : lam * (-(4 * Real.pi ^ 2 * Q)) < 0)
    (hd2_a : 0 < lam * (-(4 * Real.pi ^ 2 * Q) + 2 * a * lam * ‖H‖ ^ 2)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (unitTorusCos ∘ torusProj) (x + t • w) *
        (unitTorusCos ∘ torusProj) (x + t • w + (a * t ^ 2) • H) < 0 := by
  have hd2_eval : ∀ r : ℝ,
      ∑ i : Fin 3, (-(4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x i)) * w i ^ 2 -
        4 * Real.pi * r * Real.sin (2 * Real.pi * x i) * H i) =
      -(4 * Real.pi ^ 2 * Q) + 2 * r * lam * ‖H‖ ^ 2 := fun r ↦ by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin 3, -(4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x i)) * w i ^ 2 =
        -(4 * Real.pi ^ 2) * Q := by
      rw [hQ_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i : Fin 3, 4 * Real.pi * r * Real.sin (2 * Real.pi * x i) * H i =
        -(2 * r) * (lam * ‖H‖ ^ 2) := by
      rw [← hsin_H, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2]; ring
  have hzero_deriv : ∀ r : ℝ,
      ∑ i : Fin 3, -(2 * Real.pi *
        Real.sin (2 * Real.pi * (x i + 0 * w i + r * 0 ^ 2 * H i))) *
        (w i + 2 * r * 0 * H i) = 0 := fun r ↦ by
    calc ∑ i : Fin 3, -(2 * Real.pi *
          Real.sin (2 * Real.pi * (x i + 0 * w i + r * 0 ^ 2 * H i))) *
          (w i + 2 * r * 0 * H i)
        = -(2 * Real.pi) * ∑ i : Fin 3, Real.sin (2 * Real.pi * x i) * w i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
      _ = 0 := by rw [hw_s, mul_zero]
  have h0d := hasDerivAt_unitTorusCos_quadCurve x w H 0
  have had := hasDerivAt_unitTorusCos_quadCurve x w H a
  rw [hd2_eval 0] at h0d; rw [hd2_eval a] at had
  have hFx0 : (unitTorusCos ∘ torusProj) (x + (0 : ℝ) • w + ((0 : ℝ) * (0 : ℝ) ^ 2) • H) = 0 := by
    simpa using hx
  have hFxa : (unitTorusCos ∘ torusProj) (x + (0 : ℝ) • w + (a * (0 : ℝ) ^ 2) • H) = 0 := by
    simpa using hx
  rcases lt_or_gt_of_ne hlam_ne with hl | hl
  · have h1 := pos_eventually_nhdsWithin_of_deriv_zero_deriv2_pos hFx0 (hzero_deriv 0)
      (by nlinarith : 0 < -(4 * Real.pi ^ 2 * Q) + 2 * 0 * lam * ‖H‖ ^ 2) h0d.1 h0d.2
    have h2 := neg_eventually_nhdsWithin_of_deriv_zero_deriv2_neg hFxa (hzero_deriv a)
      (by nlinarith : -(4 * Real.pi ^ 2 * Q) + 2 * a * lam * ‖H‖ ^ 2 < 0) had.1 had.2
    filter_upwards [h1, h2] with t ht1 ht2
    have ht1' : 0 < (unitTorusCos ∘ torusProj) (x + t • w) := by simpa using ht1
    exact mul_neg_of_pos_of_neg ht1' ht2
  · have h1 := neg_eventually_nhdsWithin_of_deriv_zero_deriv2_neg hFx0 (hzero_deriv 0)
      (by nlinarith : -(4 * Real.pi ^ 2 * Q) + 2 * 0 * lam * ‖H‖ ^ 2 < 0) h0d.1 h0d.2
    have h2 := pos_eventually_nhdsWithin_of_deriv_zero_deriv2_pos hFxa (hzero_deriv a)
      (by nlinarith : 0 < -(4 * Real.pi ^ 2 * Q) + 2 * a * lam * ‖H‖ ^ 2) had.1 had.2
    filter_upwards [h1, h2] with t ht1 ht2
    have ht1' : (unitTorusCos ∘ torusProj) (x + t • w) < 0 := by simpa using ht1
    exact mul_neg_of_neg_of_pos ht1' ht2

private lemma exists_higher_ordinarySaddle {H x : E₃} {lam : ℝ} (hH : H ≠ 0) (hlam_ne : lam ≠ 0)
    (hx : x ∈ periodicLift (zeroSurface unitTorusCos))
    (hlam : gradient (unitTorusCos ∘ torusProj) x = lam • H)
    {i₀ ic : Fin 3} (hi₀ : Real.sin (2 * Real.pi * x i₀) ≠ 0)
    (hic : Real.cos (2 * Real.pi * x ic) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ periodicLift (zeroSurface unitTorusCos), dist y x < ε ∧ inner ℝ H x < inner ℝ H y := by
  let F : E₃ → ℝ := unitTorusCos ∘ torusProj
  let c : Fin 3 → ℝ := fun i ↦ Real.cos (2 * Real.pi * x i)
  let s : Fin 3 → ℝ := fun i ↦ Real.sin (2 * Real.pi * x i)
  have hcsum : c 0 + c 1 + c 2 = 0 := by
    simpa [c, Fin.sum_univ_three] using mem_periodicLift_unitTorusCos_iff.mp hx
  have hsc : ∀ i : Fin 3, s i ^ 2 + c i ^ 2 = 1 := fun i ↦ Real.sin_sq_add_cos_sq _
  have hH2 : 0 < ‖H‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hH)
  let j₀ : Fin 3 := i₀ + 1
  let k₀ : Fin 3 := i₀ + 2
  have h_ne1 : j₀ ≠ i₀ := by fin_cases i₀ <;> decide
  have h_ne2 : k₀ ≠ i₀ := by fin_cases i₀ <;> decide
  have h_ne3 : k₀ ≠ j₀ := by fin_cases i₀ <;> decide
  have hsum_perm : ∀ f : Fin 3 → ℝ, ∑ r : Fin 3, f r = f i₀ + f j₀ + f k₀ := fun f ↦ by
    fin_cases i₀ <;> simp [j₀, k₀, Fin.sum_univ_three] <;> ring
  have hc_perm : c i₀ + c j₀ + c k₀ = 0 := by
    rw [← hsum_perm c]; simpa [Fin.sum_univ_three] using hcsum
  have hcsq_pos : 0 < c i₀ ^ 2 + c j₀ ^ 2 + c k₀ ^ 2 := by
    have hle : c ic ^ 2 ≤ c i₀ ^ 2 + c j₀ ^ 2 + c k₀ ^ 2 := by
      have : c ic ^ 2 ≤ ∑ r : Fin 3, c r ^ 2 :=
        Finset.single_le_sum (fun r _ ↦ sq_nonneg (c r)) (Finset.mem_univ ic)
      rwa [hsum_perm (fun r ↦ c r ^ 2)] at this
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hic) hle
  let A : ℝ := c i₀ * s j₀ ^ 2 + c j₀ * s i₀ ^ 2
  let B : ℝ := c i₀ * s j₀ * s k₀
  let C : ℝ := c i₀ * s k₀ ^ 2 + c k₀ * s i₀ ^ 2
  have hdisc : A * C - B ^ 2 < 0 := by
    have hid : A * C - B ^ 2 =
        s i₀ ^ 2 * (c i₀ * c j₀ * s k₀ ^ 2 + c i₀ * c k₀ * s j₀ ^ 2 + c j₀ * c k₀ * s i₀ ^ 2) := by
      dsimp only [A, B, C]; ring
    have hinner : c i₀ * c j₀ * s k₀ ^ 2 + c i₀ * c k₀ * s j₀ ^ 2 + c j₀ * c k₀ * s i₀ ^ 2 =
        -(1 / 2) * (c i₀ ^ 2 + c j₀ ^ 2 + c k₀ ^ 2) := by
      have hs0 : s i₀ ^ 2 = 1 - c i₀ ^ 2 := by linarith [hsc i₀]
      have hs1 : s j₀ ^ 2 = 1 - c j₀ ^ 2 := by linarith [hsc j₀]
      have hs2 : s k₀ ^ 2 = 1 - c k₀ ^ 2 := by linarith [hsc k₀]
      rw [hs0, hs1, hs2]
      have hfactor :
          c i₀ * c j₀ * (1 - c k₀ ^ 2) + c i₀ * c k₀ * (1 - c j₀ ^ 2) +
              c j₀ * c k₀ * (1 - c i₀ ^ 2) =
            (c i₀ * c j₀ + c i₀ * c k₀ + c j₀ * c k₀) -
              c i₀ * c j₀ * c k₀ * (c i₀ + c j₀ + c k₀) := by ring
      rw [hfactor, hc_perm, mul_zero, sub_zero]
      nlinarith [sq_nonneg (c i₀ + c j₀ + c k₀)]
    rw [hid, hinner]
    have hs0_pos : 0 < s i₀ ^ 2 := sq_pos_of_ne_zero hi₀
    nlinarith
  obtain ⟨⟨u₁, v₁, hq_pos⟩, ⟨u₂, v₂, hq_neg⟩⟩ := exists_pos_and_neg_of_indefinite_quad hdisc
  let wUV : ℝ → ℝ → E₃ := fun u v ↦ WithLp.toLp 2 fun r ↦
    if r = i₀ then -(s j₀ * u + s k₀ * v) else if r = j₀ then s i₀ * u else s i₀ * v
  have hw_quad : ∀ u v : ℝ,
      ∑ r : Fin 3, c r * (wUV u v r) ^ 2 = A * u ^ 2 + 2 * B * u * v + C * v ^ 2 := fun u v ↦ by
    rw [hsum_perm]; simp only [wUV, ↓reduceIte, h_ne1, h_ne2, h_ne3, A, B, C]; ring
  have hw_orth : ∀ u v : ℝ, ∑ r : Fin 3, s r * wUV u v r = 0 := fun u v ↦ by
    rw [hsum_perm]; simp only [wUV, ↓reduceIte, h_ne1, h_ne2, h_ne3]; ring
  have hw_choice : ∃ w : E₃, (∑ r : Fin 3, s r * w r = 0) ∧
      0 < lam * ∑ r : Fin 3, c r * (w r) ^ 2 := by
    rcases lt_or_gt_of_ne hlam_ne with hl | hl
    · exact ⟨wUV u₂ v₂, hw_orth u₂ v₂, by rw [hw_quad]; exact mul_pos_of_neg_of_neg hl hq_neg⟩
    · exact ⟨wUV u₁ v₁, hw_orth u₁ v₁, by rw [hw_quad]; exact mul_pos hl hq_pos⟩
  obtain ⟨w, hw_s, hw_lamQ⟩ := hw_choice
  set Q : ℝ := ∑ r : Fin 3, c r * (w r) ^ 2
  have hgrad_H : inner ℝ (gradient F x) H = lam * ‖H‖ ^ 2 := by
    rw [hlam, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hsin_H : ∑ i : Fin 3, -(2 * Real.pi * s i) * H i = lam * ‖H‖ ^ 2 := by
    rw [← hgrad_H, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change -(2 * Real.pi * s i) * H i = H i * gradient (unitTorusCos ∘ torusProj) x i
    rw [gradient_unitTorusCos_comp_apply]; dsimp only [s]; ring
  have hw_H : inner ℝ H w = 0 := by
    have hgw : inner ℝ (gradient F x) w = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      calc ∑ i : Fin 3, w i * (gradient F x i)
          = -(2 * Real.pi) * ∑ i : Fin 3, s i * w i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            change w i * gradient (unitTorusCos ∘ torusProj) x i = -(2 * Real.pi) * (s i * w i)
            rw [gradient_unitTorusCos_comp_apply]; dsimp only [s]; ring
        _ = 0 := by rw [hw_s, mul_zero]
    rw [hlam, inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at hgw
    exact hgw.resolve_left hlam_ne
  let a : ℝ := (2 * Real.pi ^ 2 * (lam * Q) + 1) / (lam ^ 2 * ‖H‖ ^ 2)
  have ha_pos : 0 < a := by
    have hden : 0 < lam ^ 2 * ‖H‖ ^ 2 := mul_pos (sq_pos_of_ne_zero hlam_ne) hH2
    have hnum : 0 < 2 * Real.pi ^ 2 * (lam * Q) + 1 := by nlinarith [Real.pi_pos, hw_lamQ]
    exact div_pos hnum hden
  have hd2_zero : lam * (-(4 * Real.pi ^ 2 * Q)) < 0 := by
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos; nlinarith [hw_lamQ]
  have hd2_a : 0 < lam * (-(4 * Real.pi ^ 2 * Q) + 2 * a * lam * ‖H‖ ^ 2) := by
    have hmul : a * (lam ^ 2 * ‖H‖ ^ 2) = 2 * Real.pi ^ 2 * (lam * Q) + 1 :=
      div_mul_cancel₀ _ (mul_pos (sq_pos_of_ne_zero hlam_ne) hH2).ne'
    have hcalc : lam * (-(4 * Real.pi ^ 2 * Q) + 2 * a * lam * ‖H‖ ^ 2) =
        2 * (a * (lam ^ 2 * ‖H‖ ^ 2)) - 4 * Real.pi ^ 2 * (lam * Q) := by ring
    rw [hcalc, hmul]; linarith
  have hsign_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      F (x + t • w) * F (x + t • w + (a * t ^ 2) • H) < 0 :=
    exists_higher_ordinarySaddle_sign hlam_ne hx hw_s rfl hsin_H hd2_zero hd2_a
  have hdist_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * ‖w‖ + a * t ^ 2 * ‖H‖ < ε := by
    have hcont : Continuous fun t : ℝ ↦ t * ‖w‖ + a * t ^ 2 * ‖H‖ := by fun_prop
    exact nhdsWithin_le_nhds ((isOpen_lt hcont continuous_const).mem_nhds (by simpa using hε))
  have hall_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧ F (x + t • w) * F (x + t • w + (a * t ^ 2) • H) < 0 ∧
        t * ‖w‖ + a * t ^ 2 * ‖H‖ < ε := by
    filter_upwards [self_mem_nhdsWithin, hsign_ev, hdist_ev] with t ht1 ht2 ht3
    exact ⟨ht1, ht2, ht3⟩
  obtain ⟨t, ht_pos, ht_sign, ht_dist⟩ := hall_ev.exists
  have hcont_u : Continuous fun u : ℝ ↦ F (x + t • w + u • H) :=
    continuous_unitTorusCos_comp.comp (by fun_prop)
  obtain ⟨u, hu, hFu⟩ := exists_zero_on_Icc_of_opposite_signs (mul_nonneg ha_pos.le (sq_nonneg t))
    hcont_u.continuousOn (by simpa using ht_sign)
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 fun h0 ↦ by
    rw [← h0, zero_smul, add_zero] at hFu; rw [hFu, zero_mul] at ht_sign; exact lt_irrefl 0 ht_sign
  refine ⟨x + t • w + u • H, mem_periodicLift.mpr hFu, ?_, ?_⟩
  · rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
    calc ‖t • w + u • H‖ ≤ ‖t • w‖ + ‖u • H‖ := norm_add_le _ _
      _ = t * ‖w‖ + u * ‖H‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg hu.1]
      _ ≤ t * ‖w‖ + a * t ^ 2 * ‖H‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg H))
      _ < ε := ht_dist
  · rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hw_H, mul_zero,
      add_zero, real_inner_self_eq_norm_sq, lt_add_iff_pos_right]
    exact mul_pos hu_pos hH2

private lemma exists_higher_nonParallel {H x : E₃} (hH : H ≠ 0)
    (hx : x ∈ periodicLift (zeroSurface unitTorusCos))
    (hgrad_ne : gradient (unitTorusCos ∘ torusProj) x ≠ 0)
    (hpar : ¬ ∃ lam : ℝ, gradient (unitTorusCos ∘ torusProj) x = lam • H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ periodicLift (zeroSurface unitTorusCos), dist y x < ε ∧ inner ℝ H x < inner ℝ H y := by
  let F : E₃ → ℝ := unitTorusCos ∘ torusProj
  have hFx : F x = 0 := mem_periodicLift.mp hx
  let g : E₃ := gradient F x
  have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)
  have hH2 : 0 < ‖H‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hH)
  let v : E₃ := (‖g‖ ^ 2) • H - (inner ℝ g H) • g
  have hgv : inner ℝ g v = 0 := by
    dsimp only [v]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hHv_pos : 0 < inner ℝ H v := by
    have hneq : (‖H‖ ^ 2) • g - (inner ℝ g H) • H ≠ 0 := fun h0 ↦ by
      have heq : (‖H‖ ^ 2) • g = (inner ℝ g H) • H := sub_eq_zero.mp h0
      refine hpar ⟨inner ℝ g H / ‖H‖ ^ 2, ?_⟩
      rw [div_eq_inv_mul, mul_smul, ← heq, inv_smul_smul₀ hH2.ne']
    have hsq_pos : 0 < ‖(‖H‖ ^ 2) • g - (inner ℝ g H) • H‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hneq)
    have hexp : ‖(‖H‖ ^ 2) • g - (inner ℝ g H) • H‖ ^ 2 =
        ‖H‖ ^ 2 * (‖g‖ ^ 2 * ‖H‖ ^ 2 - (inner ℝ g H) ^ 2) := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, Real.norm_of_nonneg hH2.le, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs]
      ring
    rw [hexp] at hsq_pos
    have hval : inner ℝ H v = ‖g‖ ^ 2 * ‖H‖ ^ 2 - (inner ℝ g H) ^ 2 := by
      dsimp only [v]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm H g]
      ring
    rw [hval]; nlinarith
  let δ : ℝ := inner ℝ H v / (2 * (|inner ℝ H g| + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_bound : δ * |inner ℝ H g| < inner ℝ H v := by
    dsimp only [δ]
    have hden : 0 < 2 * (|inner ℝ H g| + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [abs_nonneg (inner ℝ H g)]
  have hdir_deriv : ∀ w : E₃, HasDerivAt (fun t : ℝ ↦ F (x + t • w)) (inner ℝ g w) 0 := fun w ↦
    Function.hasDerivAt_comp_add_smul_of_differentiableAt
      (hasGradientAt_unitTorusCos_comp x).differentiableAt w
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F (x + t • (v + δ • g)) :=
    pos_eventually_nhdsWithin_of_deriv_pos (by simpa [F] using hFx)
      (by rw [inner_add_right, inner_smul_right, hgv, zero_add, real_inner_self_eq_norm_sq]
          exact mul_pos hδ_pos hg2)
      (hdir_deriv (v + δ • g))
  have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (x + t • (v - δ • g)) < 0 :=
    neg_eventually_nhdsWithin_of_deriv_neg (by simpa [F] using hFx)
      (by rw [inner_sub_right, inner_smul_right, hgv, zero_sub, real_inner_self_eq_norm_sq]
          exact neg_neg_of_pos (mul_pos hδ_pos hg2))
      (hdir_deriv (v - δ • g))
  have hdist_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * (‖v‖ + δ * ‖g‖) < ε := by
    have hcont : Continuous fun t : ℝ ↦ t * (‖v‖ + δ * ‖g‖) := by fun_prop
    exact nhdsWithin_le_nhds ((isOpen_lt hcont continuous_const).mem_nhds (by simpa using hε))
  have hall_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧ 0 < F (x + t • (v + δ • g)) ∧ F (x + t • (v - δ • g)) < 0 ∧
        t * (‖v‖ + δ * ‖g‖) < ε := by
    filter_upwards [self_mem_nhdsWithin, hpos_ev, hneg_ev, hdist_ev] with t ht1 ht2 ht3 ht4
    exact ⟨ht1, ht2, ht3, ht4⟩
  obtain ⟨t, ht_pos, ht_posF, ht_negF, ht_dist⟩ := hall_ev.exists
  have hcont_u : Continuous fun u : ℝ ↦ F (x + t • v + u • g) :=
    continuous_unitTorusCos_comp.comp (by fun_prop)
  have hleft : x + t • v + (-(δ * t)) • g = x + t • (v - δ • g) := by
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hright : x + t • v + (δ * t) • g = x + t • (v + δ • g) := by
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsign : F (x + t • v + (-(δ * t)) • g) * F (x + t • v + (δ * t) • g) < 0 := by
    rw [hleft, hright]; exact mul_neg_of_neg_of_pos ht_negF ht_posF
  obtain ⟨u, hu, hFu⟩ := exists_zero_on_Icc_of_opposite_signs (by nlinarith : -(δ * t) ≤ δ * t)
    hcont_u.continuousOn hsign
  refine ⟨x + t • v + u • g, mem_periodicLift.mpr hFu, ?_, ?_⟩
  · rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
    have habs_u : |u| ≤ δ * t := abs_le.mpr hu
    calc ‖t • v + u • g‖ ≤ ‖t • v‖ + ‖u • g‖ := norm_add_le _ _
      _ = t * ‖v‖ + |u| * ‖g‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs]
      _ ≤ t * (‖v‖ + δ * ‖g‖) := by nlinarith [norm_nonneg g]
      _ < ε := ht_dist
  · rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    have hlow : -(δ * t * |inner ℝ H g|) ≤ u * inner ℝ H g := by
      have h1 : |u * inner ℝ H g| ≤ δ * t * |inner ℝ H g| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.mpr hu) (abs_nonneg _)
      linarith [(abs_le.mp h1).1]
    nlinarith

private lemma not_isLocalMaxOn_periodicLift_unitTorusCos {H x : E₃} (hH : H ≠ 0)
    (hx : x ∈ periodicLift (zeroSurface unitTorusCos)) :
    ¬ IsLocalMaxOn (inner ℝ H) (periodicLift (zeroSurface unitTorusCos)) x := by
  have hcsum : Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1) +
      Real.cos (2 * Real.pi * x 2) = 0 := by
    simpa [Fin.sum_univ_three] using mem_periodicLift_unitTorusCos_iff.mp hx
  have hs_ne : ∃ i₀ : Fin 3, Real.sin (2 * Real.pi * x i₀) ≠ 0 := by
    by_contra hall; push Not at hall
    have hci : ∀ i : Fin 3, Real.cos (2 * Real.pi * x i) = 1 ∨
        Real.cos (2 * Real.pi * x i) = -1 := fun i ↦ by
      have h := Real.sin_sq_add_cos_sq (2 * Real.pi * x i); rw [hall i] at h
      exact sq_eq_one_iff.mp (by linarith)
    rcases hci 0 with h0 | h0 <;> rcases hci 1 with h1 | h1 <;> rcases hci 2 with h2 | h2 <;>
      linarith
  obtain ⟨i₀, hi₀⟩ := hs_ne
  have hgrad_ne : gradient (unitTorusCos ∘ torusProj) x ≠ 0 := fun h0 ↦ by
    have hgi : gradient (unitTorusCos ∘ torusProj) x i₀ = 0 := by rw [h0]; rfl
    rw [gradient_unitTorusCos_comp_apply] at hgi
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact hi₀ (mul_left_cancel₀ hpi (by linarith))
  intro hmax
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
  obtain ⟨ε, hε, hle⟩ := hmax
  have hex : ∃ y ∈ periodicLift (zeroSurface unitTorusCos),
      dist y x < ε ∧ inner ℝ H x < inner ℝ H y := by
    by_cases hpar : ∃ lam : ℝ, gradient (unitTorusCos ∘ torusProj) x = lam • H
    · obtain ⟨lam, hlam⟩ := hpar
      have hlam_ne : lam ≠ 0 := fun h0 ↦ hgrad_ne (by simp [hlam, h0])
      by_cases hc_zero : ∀ i : Fin 3, Real.cos (2 * Real.pi * x i) = 0
      · exact exists_higher_monkeySaddle hlam_ne hlam hc_zero hε
      · push Not at hc_zero; obtain ⟨ic, hic⟩ := hc_zero
        exact exists_higher_ordinarySaddle hH hlam_ne hx hlam hi₀ hic hε
    · exact exists_higher_nonParallel hH hx hgrad_ne hpar hε
  obtain ⟨y, hyS, hyd, hygt⟩ := hex
  exact not_lt.mpr (hle hyd hyS) hygt

/-- The periodic lift `periodicLift (zeroSurface unitTorusCos)` of Schwarz's P-surface has no
height local maxima or local minima for any nonzero direction `H`. -/
theorem hasNoHeightLocalExtrema_periodicLift_unitTorusCos :
    HasNoHeightLocalExtrema (periodicLift (zeroSurface unitTorusCos)) := by
  rw [hasNoHeightLocalExtrema_iff]
  intro H hH x hx
  refine ⟨not_isLocalMaxOn_periodicLift_unitTorusCos hH hx, fun hmin ↦ ?_⟩
  have hmax : IsLocalMaxOn (inner ℝ (-H)) (periodicLift (zeroSurface unitTorusCos)) x := by
    have heq : (inner ℝ (-H) : E₃ → ℝ) = fun y ↦ -inner ℝ H y := funext fun y ↦ inner_neg_left H y
    rw [heq]; exact hmin.neg
  exact not_isLocalMaxOn_periodicLift_unitTorusCos (neg_ne_zero.mpr hH) hx hmax

end UnitTorusCosNoExtrema

/-! ### Section 4: Sharp Four-Saddle Bound on `heightCritPoints H unitTorusCos` -/

section UnitTorusCosFourSaddles

private lemma torusProj_eq_of_cos_sin_eq {x y : E₃}
    (hcos : ∀ i : Fin 3, Real.cos (2 * Real.pi * x i) = Real.cos (2 * Real.pi * y i))
    (hsin : ∀ i : Fin 3, Real.sin (2 * Real.pi * x i) = Real.sin (2 * Real.pi * y i)) :
    torusProj x = torusProj y := by
  have hk_ex : ∀ i : Fin 3, ∃ k : ℤ, y i = x i + (k : ℝ) := fun i ↦ by
    have hcos_sub : Real.cos (2 * Real.pi * (y i - x i)) = 1 := by
      rw [mul_sub, Real.cos_sub, ← hcos i, ← hsin i, ← sq, ← sq, add_comm, Real.sin_sq_add_cos_sq]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (2 * Real.pi * (y i - x i))).mp hcos_sub
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact ⟨k, by have h0 : y i - x i = (k : ℝ) := mul_left_cancel₀ hpi (by linarith); linarith⟩
  choose z hz using hk_ex
  exact torusProj_eq_iff.mpr ⟨z, by ext i; simp [intVec_apply, hz i]⟩

private lemma heightCrit_t_unique {a0 a1 a2 t1 t2 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : a0 ≤ a1) (ha2 : a1 ≤ a2) (ha2_pos : 0 < a2)
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (h1a : t1 * a2 ≤ 1) (h2a : t2 * a2 ≤ 1)
    (heq1 : Real.sqrt (1 - t1 * a0) = Real.sqrt (1 - t1 * a1) + Real.sqrt (1 - t1 * a2))
    (heq2 : Real.sqrt (1 - t2 * a0) = Real.sqrt (1 - t2 * a1) + Real.sqrt (1 - t2 * a2)) :
    t1 = t2 := by
  have hsq : ∀ {t : ℝ}, 0 ≤ t → t * a2 ≤ 1 →
      Real.sqrt (1 - t * a0) = Real.sqrt (1 - t * a1) + Real.sqrt (1 - t * a2) →
      2 * Real.sqrt (1 - t * a1) * Real.sqrt (1 - t * a2) = t * (a1 + a2 - a0) - 1 :=
    fun {t} ht hta heq ↦ by
      have h0 : 0 ≤ 1 - t * a0 := by nlinarith
      have h1 : 0 ≤ 1 - t * a1 := by nlinarith
      have h2 : 0 ≤ 1 - t * a2 := by linarith
      have hsq' := congr_arg (· ^ 2) heq
      rw [Real.sq_sqrt h0, add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq'
      linarith
  have hm1 := hsq ht1 h1a heq1
  have hm2 := hsq ht2 h2a heq2
  have hslope : 0 < a1 + a2 - a0 := by linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hr1 : Real.sqrt (1 - t2 * a1) ≤ Real.sqrt (1 - t1 * a1) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hr2 : Real.sqrt (1 - t2 * a2) ≤ Real.sqrt (1 - t1 * a2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hmul_le : 2 * Real.sqrt (1 - t2 * a1) * Real.sqrt (1 - t2 * a2) ≤
        2 * Real.sqrt (1 - t1 * a1) * Real.sqrt (1 - t1 * a2) := by
      have hnn1 := Real.sqrt_nonneg (1 - t1 * a1); have hnn2 := Real.sqrt_nonneg (1 - t2 * a2)
      nlinarith
    nlinarith [hslope]
  · have hr1 : Real.sqrt (1 - t1 * a1) ≤ Real.sqrt (1 - t2 * a1) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hr2 : Real.sqrt (1 - t1 * a2) ≤ Real.sqrt (1 - t2 * a2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hmul_le : 2 * Real.sqrt (1 - t1 * a1) * Real.sqrt (1 - t1 * a2) ≤
        2 * Real.sqrt (1 - t2 * a1) * Real.sqrt (1 - t2 * a2) := by
      have hnn1 := Real.sqrt_nonneg (1 - t2 * a1); have hnn2 := Real.sqrt_nonneg (1 - t1 * a2)
      nlinarith
    nlinarith [hslope]

private lemma sorted_fin3_indices (a : Fin 3 → ℝ) :
    ∃ p : Equiv.Perm (Fin 3), a (p 0) ≤ a (p 1) ∧ a (p 1) ≤ a (p 2) := by
  let p012 : Equiv.Perm (Fin 3) := 1
  let p021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p120 : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  let p201 : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  let p210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨p012, h01, h12⟩
    · push Not at h12
      by_cases h02 : a 0 ≤ a 2
      · refine ⟨p021, ?_, ?_⟩
        · rw [show p021 0 = 0 by decide, show p021 1 = 2 by decide]; exact h02
        · rw [show p021 1 = 2 by decide, show p021 2 = 1 by decide]; exact h12.le
      · push Not at h02
        refine ⟨p201, ?_, ?_⟩
        · rw [show p201 0 = 2 by decide, show p201 1 = 0 by decide]; exact h02.le
        · rw [show p201 1 = 0 by decide, show p201 2 = 1 by decide]; exact h01
  · push Not at h01
    by_cases h02 : a 0 ≤ a 2
    · refine ⟨p102, ?_, ?_⟩
      · rw [show p102 0 = 1 by decide, show p102 1 = 0 by decide]; exact h01.le
      · rw [show p102 1 = 0 by decide, show p102 2 = 2 by decide]; exact h02
    · push Not at h02
      by_cases h12 : a 1 ≤ a 2
      · refine ⟨p120, ?_, ?_⟩
        · rw [show p120 0 = 1 by decide, show p120 1 = 2 by decide]; exact h12
        · rw [show p120 1 = 2 by decide, show p120 2 = 0 by decide]; exact h02.le
      · push Not at h12
        refine ⟨p210, ?_, ?_⟩
        · rw [show p210 0 = 2 by decide, show p210 1 = 1 by decide]; exact h12.le
        · rw [show p210 1 = 1 by decide, show p210 2 = 0 by decide]; exact h01.le

/-- Trigonometric parameterization of a height critical point of `unitTorusCos` relative to a
permutation `p` sorting `i ↦ H i ^ 2` in nondecreasing order. -/
private lemma heightCritPoints_unitTorusCos_data {H : E₃} {p : Equiv.Perm (Fin 3)}
    (hp01 : H (p 0) ^ 2 ≤ H (p 1) ^ 2) (hp12 : H (p 1) ^ 2 ≤ H (p 2) ^ 2)
    {q : 𝕋³} (hq : q ∈ heightCritPoints H unitTorusCos) :
    ∃ (x : E₃) (lam : ℝ), torusProj x = q ∧
      (∑ i : Fin 3, Real.cos (2 * Real.pi * x i) = 0) ∧
      (∀ i : Fin 3, Real.sin (2 * Real.pi * x i) = lam * H i) ∧
      lam ≠ 0 ∧ lam ^ 2 * H (p 2) ^ 2 ≤ 1 ∧
      Real.sqrt (1 - lam ^ 2 * H (p 0) ^ 2) =
        Real.sqrt (1 - lam ^ 2 * H (p 1) ^ 2) + Real.sqrt (1 - lam ^ 2 * H (p 2) ^ 2) ∧
      ∀ i : Fin 3, |Real.cos (2 * Real.pi * x i)| = Real.sqrt (1 - lam ^ 2 * H i ^ 2) := by
  obtain ⟨x, rfl, hfx, c0, hc0⟩ := mem_heightCritPoints_iff.mp hq
  let lam : ℝ := -c0 / (2 * Real.pi)
  have hsin : ∀ i : Fin 3, Real.sin (2 * Real.pi * x i) = lam * H i := fun i ↦ by
    have hi := congr_arg (fun y : E₃ ↦ y i) hc0
    rw [gradient_unitTorusCos_comp_apply, PiLp.smul_apply, smul_eq_mul] at hi
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    dsimp only [lam]; field_simp [hpi]; linarith
  have habs_cos : ∀ i : Fin 3, |Real.cos (2 * Real.pi * x i)| =
      Real.sqrt (1 - lam ^ 2 * H i ^ 2) := fun i ↦ by
    have hsq : Real.cos (2 * Real.pi * x i) ^ 2 = 1 - lam ^ 2 * H i ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x i)
      rw [hsin i] at h1; nlinarith
    rw [← hsq, Real.sqrt_sq_eq_abs]
  have hle1 : lam ^ 2 * H (p 2) ^ 2 ≤ 1 := by
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * x (p 2))
    rw [hsin (p 2)] at hsq
    nlinarith [sq_nonneg (Real.cos (2 * Real.pi * x (p 2)))]
  have hsum0 : ∑ i : Fin 3, Real.cos (2 * Real.pi * x i) = 0 := by
    simpa [unitTorusCos_torusProj] using hfx
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by
    have hci : ∀ i : Fin 3, Real.cos (2 * Real.pi * x i) = 1 ∨
        Real.cos (2 * Real.pi * x i) = -1 := fun i ↦ by
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x i)
      rw [hsin i, h0, zero_mul] at h1; exact sq_eq_one_iff.mp (by linarith)
    rw [Fin.sum_univ_three] at hsum0
    rcases hci 0 with h0' | h0' <;> rcases hci 1 with h1' | h1' <;>
      rcases hci 2 with h2' | h2' <;> linarith
  have htri : Real.sqrt (1 - lam ^ 2 * H (p 0) ^ 2) =
      Real.sqrt (1 - lam ^ 2 * H (p 1) ^ 2) + Real.sqrt (1 - lam ^ 2 * H (p 2) ^ 2) := by
    set u0 := Real.sqrt (1 - lam ^ 2 * H (p 0) ^ 2)
    set u1 := Real.sqrt (1 - lam ^ 2 * H (p 1) ^ 2)
    set u2 := Real.sqrt (1 - lam ^ 2 * H (p 2) ^ 2)
    have hu21 : u2 ≤ u1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg lam])
    have hu10 : u1 ≤ u0 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg lam])
    have hc0' := habs_cos (p 0); have hc1' := habs_cos (p 1); have hc2' := habs_cos (p 2)
    have hsum_p : ∑ i : Fin 3, Real.cos (2 * Real.pi * x i) =
        Real.cos (2 * Real.pi * x (p 0)) + Real.cos (2 * Real.pi * x (p 1)) +
          Real.cos (2 * Real.pi * x (p 2)) := by
      rw [← Equiv.sum_comp p (fun i ↦ Real.cos (2 * Real.pi * x i)), Fin.sum_univ_three]
    rw [hsum_p] at hsum0
    rcases eq_or_eq_neg_of_abs_eq hc0' with h0' | h0' <;>
      rcases eq_or_eq_neg_of_abs_eq hc1' with h1' | h1' <;>
      rcases eq_or_eq_neg_of_abs_eq hc2' with h2' | h2' <;>
      have _hnn0 := Real.sqrt_nonneg (1 - lam ^ 2 * H (p 0) ^ 2) <;>
      have hnn1 := Real.sqrt_nonneg (1 - lam ^ 2 * H (p 1) ^ 2) <;>
      have hnn2 := Real.sqrt_nonneg (1 - lam ^ 2 * H (p 2) ^ 2) <;> linarith
  exact ⟨x, lam, rfl, hsum0, hsin, hlam_ne, hle1, htri, habs_cos⟩

/-- For every nonzero direction `H ∈ ℝ³`, the height critical locus
`heightCritPoints H unitTorusCos` on Schwarz's P-surface is finite of cardinality at most `4`. -/
theorem heightCritPoints_unitTorusCos_finite_and_ncard_le_four {H : E₃} (hH : H ≠ 0) :
    (heightCritPoints H unitTorusCos).Finite ∧ (heightCritPoints H unitTorusCos).ncard ≤ 4 := by
  classical
  let a : Fin 3 → ℝ := fun i ↦ H i ^ 2
  obtain ⟨p, hp01, hp12⟩ := sorted_fin3_indices a
  have ha0 : 0 ≤ a (p 0) := sq_nonneg _
  have ha2_pos : 0 < a (p 2) := by
    by_contra hle; push Not at hle
    have hall : ∀ i : Fin 3, H i = 0 := fun i ↦ by
      have hi : a i ≤ a (p 2) := by
        have htri : p.symm i = 0 ∨ p.symm i = 1 ∨ p.symm i = 2 := by
          have hlt : (p.symm i).1 < 3 := (p.symm i).2
          rcases (show (p.symm i).1 = 0 ∨ (p.symm i).1 = 1 ∨ (p.symm i).1 = 2 by omega) with
            h0 | h1 | h2
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext h2))
        rcases htri with h | h | h
        · rw [← p.apply_symm_apply i, h]; exact hp01.trans hp12
        · rw [← p.apply_symm_apply i, h]; exact hp12
        · rw [← p.apply_symm_apply i, h]
      exact sq_eq_zero_iff.mp (le_antisymm (hi.trans hle) (sq_nonneg _))
    exact hH (by ext i; exact hall i)
  have hsum_p : ∀ f : Fin 3 → ℝ, ∑ i : Fin 3, f i = f (p 0) + f (p 1) + f (p 2) := fun f ↦ by
    rw [← Equiv.sum_comp p f, Fin.sum_univ_three]
  let φ : ↥(heightCritPoints H unitTorusCos) → Bool × Bool := fun q ↦
    let hq := heightCritPoints_unitTorusCos_data hp01 hp12 q.2
    let x := hq.choose
    let lam := hq.choose_spec.choose
    (decide (0 ≤ lam), decide (0 ≤ Real.cos (2 * Real.pi * x (p 0))))
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hφeq
    have hd₁ := heightCritPoints_unitTorusCos_data hp01 hp12 q₁.2
    have hd₂ := heightCritPoints_unitTorusCos_data hp01 hp12 q₂.2
    have hsp₁ := hd₁.choose_spec.choose_spec
    have hsp₂ := hd₂.choose_spec.choose_spec
    set x₁ := hd₁.choose
    set lam₁ := hd₁.choose_spec.choose
    set x₂ := hd₂.choose
    set lam₂ := hd₂.choose_spec.choose
    obtain ⟨hq₁, hsum₁, hsin₁, hlam₁_ne, hle₁, htri₁, habs₁⟩ := hsp₁
    obtain ⟨hq₂, hsum₂, hsin₂, _, hle₂, htri₂, habs₂⟩ := hsp₂
    have hlam_sq : lam₁ ^ 2 = lam₂ ^ 2 :=
      heightCrit_t_unique ha0 hp01 hp12 ha2_pos (sq_nonneg lam₁) (sq_nonneg lam₂) hle₁ hle₂
        htri₁ htri₂
    have hb1 : decide (0 ≤ lam₁) = decide (0 ≤ lam₂) := congr_arg Prod.fst hφeq
    have hb2 : decide (0 ≤ Real.cos (2 * Real.pi * x₁ (p 0))) =
        decide (0 ≤ Real.cos (2 * Real.pi * x₂ (p 0))) := congr_arg Prod.snd hφeq
    have hlam_eq : lam₁ = lam₂ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hlam_sq with h | h
      · exact h
      · exfalso
        rcases lt_or_gt_of_ne hlam₁_ne with h1 | h1
        · have h2 : 0 ≤ lam₂ := by linarith
          rw [decide_eq_false (not_le.mpr h1), decide_eq_true h2] at hb1
          exact Bool.false_ne_true hb1
        · have h2 : ¬ (0 ≤ lam₂) := by linarith
          rw [decide_eq_true h1.le, decide_eq_false h2] at hb1
          exact Bool.false_ne_true hb1.symm
    have hsin_eq : ∀ i : Fin 3, Real.sin (2 * Real.pi * x₁ i) = Real.sin (2 * Real.pi * x₂ i) :=
      fun i ↦ by rw [hsin₁ i, hsin₂ i, hlam_eq]
    have habs_eq : ∀ i : Fin 3,
        |Real.cos (2 * Real.pi * x₁ i)| = |Real.cos (2 * Real.pi * x₂ i)| := fun i ↦ by
      rw [habs₁ i, habs₂ i, hlam_eq]
    have hcos_p0 : Real.cos (2 * Real.pi * x₁ (p 0)) = Real.cos (2 * Real.pi * x₂ (p 0)) := by
      by_cases h0 : 0 ≤ Real.cos (2 * Real.pi * x₁ (p 0))
      · have h0' : 0 ≤ Real.cos (2 * Real.pi * x₂ (p 0)) := by simpa [h0] using hb2
        have h := habs_eq (p 0); rwa [abs_of_nonneg h0, abs_of_nonneg h0'] at h
      · have h0' : ¬ (0 ≤ Real.cos (2 * Real.pi * x₂ (p 0))) := by simpa [h0] using hb2
        push Not at h0 h0'
        have h := habs_eq (p 0); rw [abs_of_neg h0, abs_of_neg h0'] at h; linarith
    have hcos_p : ∀ r : Fin 3,
        Real.cos (2 * Real.pi * x₁ (p r)) = Real.cos (2 * Real.pi * x₂ (p r)) := by
      have h1sum := hsum₁; rw [hsum_p] at h1sum
      have h2sum := hsum₂; rw [hsum_p] at h2sum
      set c₁0 := Real.cos (2 * Real.pi * x₁ (p 0))
      set c₁1 := Real.cos (2 * Real.pi * x₁ (p 1))
      set c₁2 := Real.cos (2 * Real.pi * x₁ (p 2))
      set c₂0 := Real.cos (2 * Real.pi * x₂ (p 0))
      set c₂1 := Real.cos (2 * Real.pi * x₂ (p 1))
      set c₂2 := Real.cos (2 * Real.pi * x₂ (p 2))
      have ha1_eq : |c₁1| = |c₂1| := habs_eq (p 1)
      have ha2_eq : |c₁2| = |c₂2| := habs_eq (p 2)
      have htri_c : |c₁0| = |c₁1| + |c₁2| := by rw [habs₁, habs₁, habs₁]; exact htri₁
      have hpair : c₁1 = c₂1 ∧ c₁2 = c₂2 := by
        rcases le_total 0 c₁0 with h0 | h0
        · rw [abs_of_nonneg h0] at htri_c
          have hneg1 : c₁1 = -|c₁1| ∧ c₁2 = -|c₁2| := by
            have h1 := neg_abs_le c₁1; have h2 := neg_abs_le c₁2; constructor <;> linarith
          have hneg2 : c₂1 = -|c₂1| ∧ c₂2 = -|c₂2| := by
            have h1 := neg_abs_le c₂1; have h2 := neg_abs_le c₂2; constructor <;> linarith
          exact ⟨by linarith, by linarith⟩
        · rw [abs_of_nonpos h0] at htri_c
          have hpos1 : c₁1 = |c₁1| ∧ c₁2 = |c₁2| := by
            have h1 := le_abs_self c₁1; have h2 := le_abs_self c₁2; constructor <;> linarith
          have hpos2 : c₂1 = |c₂1| ∧ c₂2 = |c₂2| := by
            have h1 := le_abs_self c₂1; have h2 := le_abs_self c₂2; constructor <;> linarith
          exact ⟨by linarith, by linarith⟩
      intro r; fin_cases r
      · exact hcos_p0
      · exact hpair.1
      · exact hpair.2
    have hcos_eq : ∀ i : Fin 3, Real.cos (2 * Real.pi * x₁ i) = Real.cos (2 * Real.pi * x₂ i) :=
      fun i ↦ by simpa using hcos_p (p.symm i)
    exact Subtype.ext (hq₁.symm.trans ((torusProj_eq_of_cos_sin_eq hcos_eq hsin_eq).trans hq₂))
  have hfin : (heightCritPoints H unitTorusCos).Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective φ hφ_inj)
  refine ⟨hfin, ?_⟩
  rw [← Nat.card_coe_set_eq]
  simpa using Nat.card_le_card_of_injective φ hφ_inj

/-- Sharpness witness for the `4`-saddle upper bound: at `H = e₂`, `heightCritPoints (e₂)
unitTorusCos` has cardinality exactly `4` (the four saddle points `(0, 1/2, ±1/4)` and
`(1/2, 0, ±1/4)` modulo `ℤ³`). -/
theorem heightCritPoints_unitTorusCos_e2_ncard :
    (heightCritPoints (EuclideanSpace.single 2 (1 : ℝ)) unitTorusCos).ncard = 4 := by
  have hpi_half : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have hpi_q : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  have hpi_3q : 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi := by ring
  have hcos_3q : Real.cos (2 * Real.pi * (3 / 4 : ℝ)) = 0 := by
    rw [hpi_3q, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin_3q : Real.sin (2 * Real.pi * (3 / 4 : ℝ)) = -1 := by
    rw [hpi_3q, Real.sin_add_pi, Real.sin_pi_div_two]
  let p : Bool × Bool → 𝕋³ := fun b ↦ torusProj <| WithLp.toLp 2
    ![if b.1 then (0 : ℝ) else 1 / 2, if b.1 then 1 / 2 else 0, if b.2 then 1 / 4 else 3 / 4]
  have hp_mem : ∀ b : Bool × Bool,
      p b ∈ heightCritPoints (EuclideanSpace.single 2 (1 : ℝ)) unitTorusCos := fun b ↦ by
    rw [torusProj_mem_heightCritPoints_iff, unitTorusCos_torusProj, Fin.sum_univ_three]
    refine ⟨?_, ?_⟩
    · rcases b with ⟨b1, b2⟩; cases b1 <;> cases b2
      · change Real.cos (2 * Real.pi * (1 / 2)) + Real.cos (2 * Real.pi * 0) +
          Real.cos (2 * Real.pi * (3 / 4)) = 0
        rw [hpi_half, mul_zero, Real.cos_pi, Real.cos_zero, hcos_3q]; ring
      · change Real.cos (2 * Real.pi * (1 / 2)) + Real.cos (2 * Real.pi * 0) +
          Real.cos (2 * Real.pi * (1 / 4)) = 0
        rw [hpi_half, mul_zero, hpi_q, Real.cos_pi, Real.cos_zero, Real.cos_pi_div_two]; ring
      · change Real.cos (2 * Real.pi * 0) + Real.cos (2 * Real.pi * (1 / 2)) +
          Real.cos (2 * Real.pi * (3 / 4)) = 0
        rw [hpi_half, mul_zero, Real.cos_pi, Real.cos_zero, hcos_3q]; ring
      · change Real.cos (2 * Real.pi * 0) + Real.cos (2 * Real.pi * (1 / 2)) +
          Real.cos (2 * Real.pi * (1 / 4)) = 0
        rw [hpi_half, mul_zero, hpi_q, Real.cos_pi, Real.cos_zero, Real.cos_pi_div_two]; ring
    · refine ⟨if b.2 then -(2 * Real.pi) else 2 * Real.pi, ?_⟩
      ext i; rw [gradient_unitTorusCos_comp_apply, PiLp.smul_apply, smul_eq_mul]
      rcases b with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> fin_cases i
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * (1 / 2))) = _
        rw [hpi_half, Real.sin_pi]; simp
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * 0)) = _; simp
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * (3 / 4))) = _
        rw [hsin_3q]; simp
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * (1 / 2))) = _
        rw [hpi_half, Real.sin_pi]; simp
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * 0)) = _; simp
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * (1 / 4))) = _
        rw [hpi_q, Real.sin_pi_div_two]; simp
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * 0)) = _; simp
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * (1 / 2))) = _
        rw [hpi_half, Real.sin_pi]; simp
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * (3 / 4))) = _
        rw [hsin_3q]; simp
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * 0)) = _; simp
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * (1 / 2))) = _
        rw [hpi_half, Real.sin_pi]; simp
      · change -(2 * Real.pi * Real.sin (2 * Real.pi * (1 / 4))) = _
        rw [hpi_q, Real.sin_pi_div_two]; simp
  have hp_inj : Function.Injective p := by
    intro b₁ b₂ h
    obtain ⟨z, hz⟩ := torusProj_eq_iff.mp h
    have h0 := congr_arg (fun y : E₃ ↦ y 0) hz
    have h2 := congr_arg (fun y : E₃ ↦ y 2) hz
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, intVec_apply] at h0 h2
    rcases b₁ with ⟨a1, c1⟩; rcases b₂ with ⟨a2, c2⟩
    have ha : a1 = a2 := by
      cases a1 <;> cases a2
      · rfl
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at h0
        have : (2 * z 0 : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * z 0 = -1)
        omega
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at h0
        have : (2 * z 0 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * z 0 = 1)
        omega
      · rfl
    have hc : c1 = c2 := by
      cases c1 <;> cases c2
      · rfl
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at h2
        have : (2 * z 2 : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * z 2 = -1)
        omega
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at h2
        have : (2 * z 2 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * z 2 = 1)
        omega
      · rfl
    rw [ha, hc]
  have hsub : range p ⊆ heightCritPoints (EuclideanSpace.single 2 (1 : ℝ)) unitTorusCos :=
    range_subset_iff.mpr hp_mem
  have hfin_le := heightCritPoints_unitTorusCos_finite_and_ncard_le_four
    (H := EuclideanSpace.single 2 (1 : ℝ)) (by
      intro h; have := congr_arg (fun y : E₃ ↦ y 2) h; simp at this)
  have hge : 4 ≤ (heightCritPoints (EuclideanSpace.single 2 (1 : ℝ)) unitTorusCos).ncard := by
    calc 4 = (range p).ncard := by
            rw [ncard_range_of_injective hp_inj, Nat.card_eq_fintype_card]; decide
      _ ≤ (heightCritPoints (EuclideanSpace.single 2 (1 : ℝ)) unitTorusCos).ncard :=
            Set.ncard_le_ncard hsub hfin_le.1
  omega

end UnitTorusCosFourSaddles

end PaperLib.Dynamics
