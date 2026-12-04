module

public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# Calabi's Lemma, Brickman's Theorem, and Polyak's Convexity Theorem

For real finite-dimensional symmetric matrices `Matrix n n ℝ` (`[Fintype n]`), this module develops
the geometric convexity theory of joint quadratic numerical ranges in dimension at least three,
together with `Fin 2` sharpness counterexamples and `Fin 3` non-degenerate witnesses:

1. **Unit-sphere pair ranges and finite quadratic-form family/triple cones**:
   `Matrix.unitSphereQuadPairRange A₁ A₂`, `Matrix.quadFormFamilyRange B`, and
   `Matrix.quadFormTripleRange A₁ A₂ A₃`, with `@[simp, grind =]` membership characterizations,
   compactness of the unit-sphere pair range, zero and nonnegative scaling closure, and coordinate
   equivalences between `quadFormTripleRange` and `quadFormFamilyRange` on `Fin 3`.
2. **2D convex cone half-plane separation**:
   `Convex.exists_ne_zero_forall_nonneg_of_cone_ne_univ`, showing every proper convex cone
   `K ≠ Set.univ` in `ℝ × ℝ` lies in a homogeneous closed half-plane.
3. **Calabi's 3D non-surjectivity and definite-pencil lemmas**:
   `Matrix.quadFormPair_range_ne_univ_of_anisotropic_fin_three` proves that two real symmetric
   `3 × 3` matrices with no common nontrivial isotropic vector cannot have full joint range `ℝ²`,
   yielding a nonzero positive semidefinite combination
   (`Matrix.exists_ne_zero_posSemidef_smul_add_smul_of_anisotropic_fin_three`) via Dines's theorem
   and, via Brickman's theorem, a positive definite combination
   (`Matrix.exists_posDef_smul_add_smul_of_anisotropic`) in every dimension `≥ 3`.
4. **Brickman's Theorem (1961)**:
   `Matrix.convex_unitSphereQuadPairRange` proves convexity of `unitSphereQuadPairRange A₁ A₂` for
   real symmetric matrices whenever `3 ≤ Fintype.card n`, first on `Fin 3` and then by lifting to
   an embedded three-dimensional Euclidean subspace.
5. **Polyak's Convexity Theorem (1998)**:
   for real symmetric matrices `A₁, A₂, A₃` possessing a positive definite linear combination
   `s₁ • A₁ + s₂ • A₂ + s₃ • A₃`, establishes unconditional salience
   (`Matrix.salient_quadFormTripleRange_of_posDef`), unconditional topological closedness
   (`Matrix.isClosed_quadFormTripleRange_of_posDef`), and convexity when `3 ≤ Fintype.card n`
   (`Matrix.convex_quadFormTripleRange_of_posDef`), together with `Fin 3` family formulations.
6. **Sharpness and non-vacuity witnesses**:
   explicit `Fin 2` counterexamples showing the dimension threshold `3 ≤ Fintype.card n` is sharp
   for both Brickman's and Polyak's theorems, alongside a non-degenerate `Fin 3` witness of three
   linearly independent symmetric matrices satisfying all Polyak hypotheses.

## Main declarations

- `Matrix.unitSphereQuadPairRange`, `Matrix.unitSphereQuadPairRange_def`,
  `Matrix.mem_unitSphereQuadPairRange_iff`, `Matrix.isCompact_unitSphereQuadPairRange`,
  `Matrix.nonempty_unitSphereQuadPairRange`: unit-sphere joint quadratic range of two matrices.
- `Matrix.quadFormFamilyRange`, `Matrix.quadFormFamilyRange_def`,
  `Matrix.mem_quadFormFamilyRange_iff`, `Matrix.zero_mem_quadFormFamilyRange`,
  `Matrix.smul_mem_quadFormFamilyRange`: joint quadratic range of a matrix family.
- `Matrix.quadFormTripleRange`, `Matrix.quadFormTripleRange_def`,
  `Matrix.mem_quadFormTripleRange_iff`, `Matrix.zero_mem_quadFormTripleRange`,
  `Matrix.smul_mem_quadFormTripleRange`,
  `Matrix.mem_quadFormTripleRange_iff_mem_quadFormFamilyRange`,
  `Matrix.mem_quadFormFamilyRange_fin_three_iff`,
  `Matrix.quadFormTripleRange_eq_preimage_quadFormFamilyRange`,
  `Matrix.quadFormFamilyRange_fin_three_eq_preimage_quadFormTripleRange`: triple quadratic range and
  `Fin 3` family bridges.
- `Convex.exists_ne_zero_forall_nonneg_of_cone_ne_univ`: 2D convex cone half-plane lemma.
- `Matrix.quadFormPair_range_ne_univ_of_anisotropic_fin_three`,
  `Matrix.exists_ne_zero_posSemidef_smul_add_smul_of_anisotropic_fin_three`,
  `Matrix.exists_posDef_smul_add_smul_of_anisotropic`: Calabi's 3D non-surjectivity and
  definite-pencil lemmas.
- `Matrix.convex_unitSphereQuadPairRange`: Brickman's Theorem (1961).
- `Matrix.salient_quadFormTripleRange_of_posDef`,
  `Matrix.isClosed_quadFormTripleRange_of_posDef`, `Matrix.convex_quadFormTripleRange_of_posDef`,
  `Matrix.salient_quadFormFamilyRange_fin_three_of_posDef`,
  `Matrix.isClosed_quadFormFamilyRange_fin_three_of_posDef`,
  `Matrix.convex_quadFormFamilyRange_fin_three_of_posDef`: Polyak's Convexity Theorem (1998).
- `Matrix.exists_not_convex_unitSphereQuadPairRange_fin_two`,
  `Matrix.exists_posDef_not_convex_quadFormTripleRange_fin_two`,
  `Matrix.exists_posDef_quadFormTripleRange_witness_fin_three`: `Fin 2` sharpness counterexamples
  and `Fin 3` non-degenerate Polyak witness.
-/

@[expose] public section

open Set
open scoped Matrix

/-! ### 2D Convex Cone Half-Plane Separation -/

section PlanarCone

/-- Every proper convex cone `K ≠ Set.univ` in `ℝ × ℝ` containing `0` lies in a homogeneous
closed half-plane `{y : ℝ × ℝ | 0 ≤ μ.1 * y.1 + μ.2 * y.2}` for some `μ ≠ (0, 0)`. -/
theorem Convex.exists_ne_zero_forall_nonneg_of_cone_ne_univ {K : Set (ℝ × ℝ)}
    (hconv : Convex ℝ K) (_h0 : (0 : ℝ × ℝ) ∈ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ y ∈ K, c • y ∈ K) (hne : K ≠ Set.univ) :
    ∃ μ : ℝ × ℝ, μ ≠ (0, 0) ∧ ∀ y ∈ K, 0 ≤ μ.1 * y.1 + μ.2 * y.2 := by
  by_cases hint : (interior K).Nonempty
  · have hnot_univ : ∃ p : ℝ × ℝ, p ∉ K := by
      by_contra! hall; exact hne (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨p, hp⟩ := hnot_univ
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hconv.interior isOpen_interior
      (fun hp_in ↦ hp (interior_subset hp_in))
    obtain ⟨u₀, hu₀⟩ := hint
    have hf_ne : f ≠ 0 := fun hf0 ↦ by have hlt := hf u₀ hu₀; simp [hf0] at hlt
    have hf_ge : ∀ y ∈ K, f p ≤ f y := fun y hy ↦ by
      by_contra! hlt
      let d : ℝ := f p - f y
      let M : ℝ := |f u₀ - f y| + 1
      let ε : ℝ := min (1 / 2) (d / (2 * M))
      have hd : 0 < d := sub_pos.mpr hlt
      have hM : 0 < M := by positivity
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hd (by positivity))
      have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr (lt_of_le_of_lt (min_le_left _ _) (by norm_num)).le
      have hf_mem := hf _ (hconv.combo_self_interior_mem_interior hy hu₀ h1ε hε_pos (by ring))
      have hcalc : f ((1 - ε) • y + ε • u₀) = f y + ε * (f u₀ - f y) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have hεM : ε * M ≤ d / 2 := by
        calc ε * M ≤ (d / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
          _ = d / 2 := by field_simp [hM.ne']
      have hle1 : ε * (f u₀ - f y) ≤ ε * M :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by dsimp [M]; linarith)) hε_pos.le
      dsimp [d] at hεM; linarith
    have hf_nonneg : ∀ y ∈ K, 0 ≤ f y := fun y hy ↦ by
      by_contra! hneg
      let R : ℝ := (|f p| + 1) / (-f y)
      have hR_pos : 0 < R := div_pos (by positivity) (by linarith)
      have hge := hf_ge (R • y) (hcone R hR_pos.le y hy)
      rw [map_smul, smul_eq_mul] at hge
      have hprod : R * f y = -(|f p| + 1) := by dsimp [R]; field_simp [hneg.ne]
      linarith [neg_abs_le (f p)]
    let μ : ℝ × ℝ := (f (1, 0), f (0, 1))
    have hf_eval : ∀ y : ℝ × ℝ, f y = μ.1 * y.1 + μ.2 * y.2 := fun y ↦ by
      have hy_decomp : y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hy_decomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp [μ]; ring
    have hμ_ne : μ ≠ (0, 0) := fun h0 ↦ hf_ne <| ContinuousLinearMap.ext fun y ↦ by
      rw [hf_eval y, h0]; simp
    exact ⟨μ, hμ_ne, fun y hy ↦ by simpa only [hf_eval y] using hf_nonneg y hy⟩
  · by_cases hall0 : ∀ y ∈ K, y = (0 : ℝ × ℝ)
    · exact ⟨(1, 0), by norm_num, fun y hy ↦ by rw [hall0 y hy]; simp⟩
    · push Not at hall0
      obtain ⟨u, huK, hu_ne⟩ := hall0
      let μ : ℝ × ℝ := (-u.2, u.1)
      have hμ_ne : μ ≠ (0, 0) := fun h0 ↦ hu_ne <| by
        have h1 : -u.2 = 0 := by simpa [μ] using congrArg Prod.fst h0
        have h2 : u.1 = 0 := by simpa [μ] using congrArg Prod.snd h0
        exact Prod.ext (by rw [Prod.fst_zero]; exact h2) (by rw [Prod.snd_zero]; linarith)
      by_cases hlin : ∀ v ∈ K, μ.1 * v.1 + μ.2 * v.2 = 0
      · exact ⟨μ, hμ_ne, fun v hv ↦ le_of_eq (hlin v hv).symm⟩
      · push Not at hlin
        obtain ⟨v, hvK, hdet⟩ := hlin
        let det : ℝ := u.1 * v.2 - u.2 * v.1
        have hdet_ne : det ≠ 0 := fun h0 ↦ hdet (by dsimp [μ, det] at h0 ⊢; linarith)
        let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
          { toFun := fun p ↦ p.1 • u + p.2 • v
            invFun := fun q ↦ ((v.2 * q.1 - v.1 * q.2) / det, (-u.2 * q.1 + u.1 * q.2) / det)
            left_inv := fun p ↦ by
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;> field_simp [hdet_ne] <;> dsimp [det] <;> ring
            right_inv := fun q ↦ by
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;> field_simp [hdet_ne] <;> dsimp [det] <;> ring
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
        have hU_sub : h '' (Ioi 0 ×ˢ Ioi 0) ⊆ K := by
          rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          have hc_pos : 0 < a + b := add_pos ha hb
          have hmem := hcone (a + b) hc_pos.le _ <| hconv huK hvK
            (div_nonneg (le_of_lt ha) hc_pos.le) (div_nonneg (le_of_lt hb) hc_pos.le)
            (by rw [← add_div, div_self hc_pos.ne'])
          have hscale : (a + b) • ((a / (a + b)) • u + (b / (a + b)) • v) = h (a, b) := by
            change (a + b) • ((a / (a + b)) • u + (b / (a + b)) • v) = a • u + b • v
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> field_simp [hc_pos.ne']
          rwa [hscale] at hmem
        exact False.elim <| hint ⟨h (1, 1), interior_maximal hU_sub
          (h.isOpenMap _ (isOpen_Ioi.prod isOpen_Ioi)) ⟨(1, 1), ⟨zero_lt_one, zero_lt_one⟩, rfl⟩⟩

end PlanarCone

namespace Matrix

/-! ### Unit-Sphere Pair Ranges and Joint Quadratic Range Cones -/

section RangeDefs

variable {n : Type*}

/-- The joint numerical range of two matrices `A₁, A₂ : Matrix n n ℝ` on the Euclidean unit sphere
`{x : n → ℝ | x ⬝ᵥ x = 1}`. -/
def unitSphereQuadPairRange [Fintype n] (A₁ A₂ : Matrix n n ℝ) : Set (ℝ × ℝ) :=
  (fun x : n → ℝ ↦ (x ⬝ᵥ A₁ *ᵥ x, x ⬝ᵥ A₂ *ᵥ x)) '' {x : n → ℝ | x ⬝ᵥ x = 1}

/-- Definitional expansion of `Matrix.unitSphereQuadPairRange`. -/
lemma unitSphereQuadPairRange_def [Fintype n] (A₁ A₂ : Matrix n n ℝ) :
    unitSphereQuadPairRange A₁ A₂ =
      (fun x : n → ℝ ↦ (x ⬝ᵥ A₁ *ᵥ x, x ⬝ᵥ A₂ *ᵥ x)) '' {x : n → ℝ | x ⬝ᵥ x = 1} := rfl

/-- Membership characterization for `Matrix.unitSphereQuadPairRange`. -/
@[simp, grind =]
lemma mem_unitSphereQuadPairRange_iff [Fintype n] {A₁ A₂ : Matrix n n ℝ} {y : ℝ × ℝ} :
    y ∈ unitSphereQuadPairRange A₁ A₂ ↔
      ∃ x : n → ℝ, x ⬝ᵥ x = 1 ∧ (x ⬝ᵥ A₁ *ᵥ x, x ⬝ᵥ A₂ *ᵥ x) = y := Iff.rfl

private lemma dotProduct_self_nonneg' [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_iff [Fintype n] {x : n → ℝ} : 0 < x ⬝ᵥ x ↔ x ≠ 0 := by
  refine ⟨fun h h0 ↦ by simp [h0] at h, fun hx ↦ lt_of_le_of_ne (dotProduct_self_nonneg' x) ?_⟩
  exact fun h0 ↦ hx (dotProduct_self_eq_zero.mp h0.symm)

private lemma continuous_dotProduct_self [Fintype n] : Continuous (fun x : n → ℝ ↦ x ⬝ᵥ x) := by
  simp only [dotProduct]; fun_prop

private lemma continuous_quadForm [Fintype n] (A : Matrix n n ℝ) :
    Continuous (fun x : n → ℝ ↦ x ⬝ᵥ A *ᵥ x) := by
  simp only [dotProduct, mulVec]; fun_prop

/-- For any finite index type `n` and matrices `A₁, A₂ : Matrix n n ℝ`, the unit-sphere joint
quadratic range `Matrix.unitSphereQuadPairRange A₁ A₂` is compact in `ℝ × ℝ`. -/
theorem isCompact_unitSphereQuadPairRange [Fintype n] (A₁ A₂ : Matrix n n ℝ) :
    IsCompact (unitSphereQuadPairRange A₁ A₂) := by
  let S : Set (n → ℝ) := {x : n → ℝ | x ⬝ᵥ x = 1}
  have hS_closed : IsClosed S := isClosed_singleton.preimage continuous_dotProduct_self
  have hS_sub : S ⊆ Metric.closedBall (0 : n → ℝ) 1 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : (x i) ^ 2 ≤ x ⬝ᵥ x := by
      rw [dotProduct, sq]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hle1 : |x i| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs, one_pow]; linarith [show x ⬝ᵥ x = 1 from hx]
    simpa only [Real.norm_eq_abs] using le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hle1
  rw [unitSphereQuadPairRange_def]
  exact ((isCompact_closedBall (0 : n → ℝ) 1).of_isClosed_subset hS_closed hS_sub).image
    ((continuous_quadForm A₁).prodMk (continuous_quadForm A₂))

/-- When `n` is nonempty, `Matrix.unitSphereQuadPairRange A₁ A₂` is nonempty. -/
theorem nonempty_unitSphereQuadPairRange [Fintype n] [Nonempty n] (A₁ A₂ : Matrix n n ℝ) :
    (unitSphereQuadPairRange A₁ A₂).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let x : n → ℝ := Pi.single i₀ 1
  exact ⟨_, mem_unitSphereQuadPairRange_iff.mpr
    ⟨x, by simp [x, dotProduct, Pi.single_apply], rfl⟩⟩

private lemma sqrt_smul_dotProduct_mulVec' [Fintype n] (M : Matrix n n ℝ) {r : ℝ} (hr : 0 ≤ r)
    (x : n → ℝ) :
    (Real.sqrt r • x) ⬝ᵥ M *ᵥ (Real.sqrt r • x) = r * (x ⬝ᵥ M *ᵥ x) := by
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt hr]

/-- The joint quadratic range `{(x ⬝ᵥ B i *ᵥ x)_{i : ι} | x : n → ℝ}` of an arbitrary indexed
family `B : ι → Matrix n n ℝ` of real square matrices. -/
def quadFormFamilyRange [Fintype n] {ι : Type*} (B : ι → Matrix n n ℝ) : Set (ι → ℝ) :=
  Set.range fun x : n → ℝ ↦ fun i : ι ↦ x ⬝ᵥ B i *ᵥ x

/-- Definitional expansion of `Matrix.quadFormFamilyRange`. -/
lemma quadFormFamilyRange_def [Fintype n] {ι : Type*} (B : ι → Matrix n n ℝ) :
    quadFormFamilyRange B = Set.range fun x : n → ℝ ↦ fun i : ι ↦ x ⬝ᵥ B i *ᵥ x := rfl

/-- Membership characterization for `Matrix.quadFormFamilyRange`. -/
@[simp, grind =]
lemma mem_quadFormFamilyRange_iff [Fintype n] {ι : Type*} {B : ι → Matrix n n ℝ}
    {y : ι → ℝ} :
    y ∈ quadFormFamilyRange B ↔ ∃ x : n → ℝ, (fun i : ι ↦ x ⬝ᵥ B i *ᵥ x) = y := Iff.rfl

/-- The origin `0` always belongs to `Matrix.quadFormFamilyRange B`. -/
theorem zero_mem_quadFormFamilyRange [Fintype n] {ι : Type*} (B : ι → Matrix n n ℝ) :
    (0 : ι → ℝ) ∈ quadFormFamilyRange B :=
  ⟨0, funext fun _ ↦ by simp⟩

/-- `Matrix.quadFormFamilyRange B` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_quadFormFamilyRange [Fintype n] {ι : Type*} (B : ι → Matrix n n ℝ)
    {c : ℝ} (hc : 0 ≤ c) {y : ι → ℝ} (hy : y ∈ quadFormFamilyRange B) :
    c • y ∈ quadFormFamilyRange B := by
  rcases hy with ⟨x, rfl⟩
  refine ⟨Real.sqrt c • x, funext fun i ↦ ?_⟩
  dsimp only [Pi.smul_apply, smul_eq_mul]
  exact sqrt_smul_dotProduct_mulVec' (B i) hc x

/-- The joint quadratic range `{(x ⬝ᵥ A₁ *ᵥ x, x ⬝ᵥ A₂ *ᵥ x, x ⬝ᵥ A₃ *ᵥ x) | x : n → ℝ}` of
three real square matrices in `ℝ × ℝ × ℝ`. -/
def quadFormTripleRange [Fintype n] (A₁ A₂ A₃ : Matrix n n ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.range fun x : n → ℝ ↦ (x ⬝ᵥ A₁ *ᵥ x, x ⬝ᵥ A₂ *ᵥ x, x ⬝ᵥ A₃ *ᵥ x)

/-- Definitional expansion of `Matrix.quadFormTripleRange`. -/
lemma quadFormTripleRange_def [Fintype n] (A₁ A₂ A₃ : Matrix n n ℝ) :
    quadFormTripleRange A₁ A₂ A₃ =
      Set.range fun x : n → ℝ ↦ (x ⬝ᵥ A₁ *ᵥ x, x ⬝ᵥ A₂ *ᵥ x, x ⬝ᵥ A₃ *ᵥ x) := rfl

/-- Membership characterization for `Matrix.quadFormTripleRange`. -/
@[simp, grind =]
lemma mem_quadFormTripleRange_iff [Fintype n] {A₁ A₂ A₃ : Matrix n n ℝ} {y : ℝ × ℝ × ℝ} :
    y ∈ quadFormTripleRange A₁ A₂ A₃ ↔
      ∃ x : n → ℝ, (x ⬝ᵥ A₁ *ᵥ x, x ⬝ᵥ A₂ *ᵥ x, x ⬝ᵥ A₃ *ᵥ x) = y := Iff.rfl

/-- The origin `(0, 0, 0)` always belongs to `Matrix.quadFormTripleRange A₁ A₂ A₃`. -/
theorem zero_mem_quadFormTripleRange [Fintype n] (A₁ A₂ A₃ : Matrix n n ℝ) :
    (0 : ℝ × ℝ × ℝ) ∈ quadFormTripleRange A₁ A₂ A₃ :=
  ⟨0, by simp⟩

/-- `Matrix.quadFormTripleRange A₁ A₂ A₃` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_quadFormTripleRange [Fintype n] (A₁ A₂ A₃ : Matrix n n ℝ)
    {c : ℝ} (hc : 0 ≤ c) {y : ℝ × ℝ × ℝ} (hy : y ∈ quadFormTripleRange A₁ A₂ A₃) :
    c • y ∈ quadFormTripleRange A₁ A₂ A₃ := by
  rcases hy with ⟨x, rfl⟩
  refine ⟨Real.sqrt c • x, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    simp [sqrt_smul_dotProduct_mulVec' _ hc]

/-- Equivalence between membership in `Matrix.quadFormTripleRange A₁ A₂ A₃` and membership in
`Matrix.quadFormFamilyRange ![A₁, A₂, A₃]`. -/
theorem mem_quadFormTripleRange_iff_mem_quadFormFamilyRange [Fintype n]
    {A₁ A₂ A₃ : Matrix n n ℝ} {y : ℝ × ℝ × ℝ} :
    y ∈ quadFormTripleRange A₁ A₂ A₃ ↔
      ![y.1, y.2.1, y.2.2] ∈ quadFormFamilyRange ![A₁, A₂, A₃] := by
  rw [mem_quadFormTripleRange_iff, mem_quadFormFamilyRange_iff]
  refine exists_congr fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦
    Prod.ext (congrFun hx 0) (Prod.ext (congrFun hx 1) (congrFun hx 2))⟩
  ext i; fin_cases i <;> simp_all [Prod.ext_iff]

/-- Equivalence between membership in `Matrix.quadFormFamilyRange B` for a three-matrix family
`B : Fin 3 → Matrix n n ℝ` and membership in `Matrix.quadFormTripleRange (B 0) (B 1) (B 2)`. -/
theorem mem_quadFormFamilyRange_fin_three_iff [Fintype n] {B : Fin 3 → Matrix n n ℝ}
    {z : Fin 3 → ℝ} :
    z ∈ quadFormFamilyRange B ↔ (z 0, z 1, z 2) ∈ quadFormTripleRange (B 0) (B 1) (B 2) := by
  rw [mem_quadFormFamilyRange_iff, mem_quadFormTripleRange_iff]
  refine exists_congr fun x ↦ ⟨fun hx ↦
    Prod.ext (congrFun hx 0) (Prod.ext (congrFun hx 1) (congrFun hx 2)), fun hx ↦ ?_⟩
  ext i; fin_cases i <;> simp_all [Prod.ext_iff]

/-- `Matrix.quadFormTripleRange A₁ A₂ A₃` as a preimage of
`Matrix.quadFormFamilyRange ![A₁, A₂, A₃]`. -/
theorem quadFormTripleRange_eq_preimage_quadFormFamilyRange [Fintype n]
    (A₁ A₂ A₃ : Matrix n n ℝ) :
    quadFormTripleRange A₁ A₂ A₃ =
      (fun y : ℝ × ℝ × ℝ ↦ ![y.1, y.2.1, y.2.2]) ⁻¹' quadFormFamilyRange ![A₁, A₂, A₃] :=
  Set.ext fun _ ↦ mem_quadFormTripleRange_iff_mem_quadFormFamilyRange

/-- `Matrix.quadFormFamilyRange B` for `B : Fin 3 → Matrix n n ℝ` as a preimage of
`Matrix.quadFormTripleRange (B 0) (B 1) (B 2)`. -/
theorem quadFormFamilyRange_fin_three_eq_preimage_quadFormTripleRange [Fintype n]
    (B : Fin 3 → Matrix n n ℝ) :
    quadFormFamilyRange B =
      (fun z : Fin 3 → ℝ ↦ (z 0, z 1, z 2)) ⁻¹' quadFormTripleRange (B 0) (B 1) (B 2) :=
  Set.ext fun _ ↦ mem_quadFormFamilyRange_fin_three_iff

end RangeDefs

/-! ### Calabi's 3D Non-Surjectivity Lemma -/

section Calabi

private lemma dotProduct_mulVec_comm' {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (R : Matrix n m ℝ) : (Rᵀ * A * R).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

private lemma transpose_mulVec_dotProduct_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (R : Matrix n m ℝ) (y : m → ℝ) :
    (R *ᵥ y) ⬝ᵥ A *ᵥ (R *ᵥ y) = y ⬝ᵥ (Rᵀ * A * R) *ᵥ y := by
  symm
  calc y ⬝ᵥ (Rᵀ * A * R) *ᵥ y = y ⬝ᵥ Rᵀ *ᵥ (A *ᵥ (R *ᵥ y)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = (R *ᵥ y) ⬝ᵥ A *ᵥ (R *ᵥ y) := by rw [dotProduct_mulVec, vecMul_transpose]

private lemma herm_eigenvectorUnitary_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hM.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hM.eigenvectorUnitary

private lemma herm_eigenvectorUnitary_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix n n ℝ) * (hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hM.eigenvectorUnitary

private lemma herm_eigenvectorUnitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ * M * (hM.eigenvectorUnitary : Matrix n n ℝ) =
      Matrix.diagonal hM.eigenvalues := by
  simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hM.conjStarAlgAut_star_eigenvectorUnitary

private lemma exists_det_zero_rotation_fin_three (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ θ₀ ∈ Set.Icc (0 : ℝ) Real.pi, (Real.cos θ₀ • M₁ + Real.sin θ₀ • M₂).det = 0 := by
  let g : ℝ → ℝ := fun θ ↦ (Real.cos θ • M₁ + Real.sin θ • M₂).det
  have hg_cont : Continuous g := by
    have hmat : Continuous (fun θ : ℝ ↦ Real.cos θ • M₁ + Real.sin θ • M₂) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    exact hmat.matrix_det
  have hg0 : g 0 = M₁.det := by simp [g]
  have hgpi : g Real.pi = -M₁.det := by
    have hmat : Real.cos Real.pi • M₁ + Real.sin Real.pi • M₂ = -M₁ := by
      simp [Real.cos_pi, Real.sin_pi]
    dsimp [g]; rw [hmat, Matrix.det_neg, Fintype.card_fin]; ring
  by_cases hle : g 0 ≤ g Real.pi
  · exact intermediate_value_Icc Real.pi_pos.le hg_cont.continuousOn
      ⟨by linarith [hg0, hgpi], by linarith [hg0, hgpi]⟩
  · push Not at hle
    exact intermediate_value_Icc' Real.pi_pos.le hg_cont.continuousOn
      ⟨by linarith [hg0, hgpi], by linarith [hg0, hgpi]⟩

private lemma univ_fin_three_eq {i0 ip im : Fin 3}
    (h0p : i0 ≠ ip) (h0m : i0 ≠ im) (hpm : ip ≠ im) :
    ({i0, ip, im} : Finset (Fin 3)) = Finset.univ := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  rw [Finset.card_insert_of_notMem (by simp [h0p, h0m]),
    Finset.card_insert_of_notMem (by simpa using hpm), Finset.card_singleton,
    Finset.card_univ, Fintype.card_fin]

private lemma sum_univ_fin_three_of_distinct {i0 ip im : Fin 3}
    (h0p : i0 ≠ ip) (h0m : i0 ≠ im) (hpm : ip ≠ im) (f : Fin 3 → ℝ) :
    ∑ i : Fin 3, f i = f i0 + f ip + f im := by
  rw [← univ_fin_three_eq h0p h0m hpm, Finset.sum_insert (by simp [h0p, h0m]),
    Finset.sum_insert (by simpa using hpm), Finset.sum_singleton]
  ring

private lemma sign_const_on_zero_diag_quad_fin_three {lam : Fin 3 → ℝ} {i0 ip im : Fin 3}
    (hi0 : lam i0 = 0) (hip : 0 < lam ip) (him : lam im < 0)
    (N' : Matrix (Fin 3) (Fin 3) ℝ)
    (hAniso : ∀ y : Fin 3 → ℝ, y ≠ 0 → ∑ i : Fin 3, lam i * (y i) ^ 2 = 0 →
      y ⬝ᵥ N' *ᵥ y ≠ 0) :
    ∀ y : Fin 3 → ℝ, y ≠ 0 → ∑ i : Fin 3, lam i * (y i) ^ 2 = 0 →
      0 < (Pi.single i0 (1 : ℝ) ⬝ᵥ N' *ᵥ Pi.single i0 (1 : ℝ)) * (y ⬝ᵥ N' *ᵥ y) := by
  have h0p : i0 ≠ ip := fun h ↦ by rw [h] at hi0; linarith
  have h0m : i0 ≠ im := fun h ↦ by rw [h] at hi0; linarith
  have hpm : ip ≠ im := fun h ↦ by rw [h] at hip; linarith
  have huniv := univ_fin_three_eq h0p h0m hpm
  let e₀ : Fin 3 → ℝ := Pi.single i0 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by have h0 := congrFun h i0; simp [e₀] at h0
  have he₀_diag : ∑ i : Fin 3, lam i * (e₀ i) ^ 2 = 0 := by
    rw [sum_univ_fin_three_of_distinct h0p h0m hpm]; simp [e₀, hi0, h0p.symm, h0m.symm]
  let c₀ : ℝ := e₀ ⬝ᵥ N' *ᵥ e₀
  have hc₀_ne : c₀ ≠ 0 := hAniso e₀ he₀_ne he₀_diag
  let r : ℝ := Real.sqrt ((-lam im) / lam ip)
  have hr_sq : r ^ 2 = (-lam im) / lam ip := Real.sq_sqrt (div_nonneg (by linarith) hip.le)
  have hlam_r : lam ip * r ^ 2 + lam im = 0 := by rw [hr_sq]; field_simp [hip.ne']; ring
  intro y hy_ne hy_diag
  have hy_pm : lam ip * (y ip) ^ 2 + lam im * (y im) ^ 2 = 0 := by
    rw [sum_univ_fin_three_of_distinct h0p h0m hpm, hi0] at hy_diag; linarith
  have hy_sq : (y ip) ^ 2 = (r * y im) ^ 2 := by
    refine mul_left_cancel₀ hip.ne' ?_
    calc lam ip * (y ip) ^ 2 = -lam im * (y im) ^ 2 := by linarith
      _ = (lam ip * r ^ 2) * (y im) ^ 2 := by rw [show -lam im = lam ip * r ^ 2 by linarith]
      _ = lam ip * (r * y im) ^ 2 := by ring
  by_cases hym : y im = 0
  · have hyp : y ip = 0 := by
      rw [hym, mul_zero, zero_pow two_ne_zero, sq_eq_zero_iff] at hy_sq; exact hy_sq
    have hy_eq : y = y i0 • e₀ := funext fun i ↦ by
      rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ i) with rfl | hi
      · simp [e₀]
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · simp [e₀, hyp, h0p.symm]
        · rw [Finset.mem_singleton.mp hi]; simp [e₀, hym, h0m.symm]
    have hy0 : y i0 ≠ 0 := fun h0 ↦ hy_ne (hy_eq.trans (by simp [h0]))
    have hval : y ⬝ᵥ N' *ᵥ y = (y i0) ^ 2 * c₀ := by
      conv_lhs => rw [hy_eq]
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      dsimp [c₀]; ring
    rw [hval]
    nlinarith [mul_pos (sq_pos_of_ne_zero hy0) (sq_pos_of_ne_zero hc₀_ne)]
  · let sgn : ℝ := if y ip = r * y im then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by by_cases h : y ip = r * y im <;> simp [sgn, h]
    have hyp_eq : y ip = sgn * r * y im := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with h | h
      · simp [sgn, h]
      · by_cases heq : y ip = r * y im <;> simp [sgn, heq]; linarith
    let w : Fin 3 → ℝ := Pi.single im 1 + (sgn * r) • Pi.single ip 1
    have hy_eq : y = y im • w + y i0 • e₀ := funext fun i ↦ by
      rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ i) with rfl | hi
      · simp [w, e₀, h0m, h0p]
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · simp [w, e₀, h0p.symm, hpm.symm]; linarith
        · rw [Finset.mem_singleton.mp hi]; simp [w, e₀, h0m.symm, hpm]
    let γ : ℝ → Fin 3 → ℝ := fun s ↦ ((1 - s) * y im) • w + ((1 - s) * y i0 + s) • e₀
    let φ : ℝ → ℝ := fun s ↦ γ s ⬝ᵥ N' *ᵥ γ s
    have hφ_cont : Continuous φ :=
      (continuous_quadForm N').comp (continuous_pi fun i ↦ by dsimp [γ]; fun_prop)
    have hφ_ne_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ s ≠ 0 := fun s _ ↦ by
      have hγ_ne : γ s ≠ 0 := fun h0 ↦ by
        by_cases hs1 : s = 1
        · have h0_at := congrFun h0 i0; simp [γ, w, e₀, hs1] at h0_at
        · have hm_at : (1 - s) * y im = 0 := by
            simpa [γ, w, e₀, h0m.symm, hpm] using congrFun h0 im
          rcases mul_eq_zero.mp hm_at with h1s | hy0
          · exact hs1 (by linarith)
          · exact hym hy0
      have hγ_diag : ∑ i : Fin 3, lam i * (γ s i) ^ 2 = 0 := by
        rw [sum_univ_fin_three_of_distinct h0p h0m hpm, hi0, zero_mul, zero_add]
        have hp_at : γ s ip = ((1 - s) * y im) * (sgn * r) := by simp [γ, w, e₀, h0p.symm, hpm.symm]
        have hm_at : γ s im = (1 - s) * y im := by simp [γ, w, e₀, h0m.symm, hpm]
        rw [hp_at, hm_at]
        calc lam ip * (((1 - s) * y im) * (sgn * r)) ^ 2 + lam im * ((1 - s) * y im) ^ 2
            = ((1 - s) * y im) ^ 2 * (lam ip * (sgn ^ 2 * r ^ 2) + lam im) := by ring
          _ = 0 := by rw [hsgn_sq, one_mul, hlam_r, mul_zero]
      exact hAniso (γ s) hγ_ne hγ_diag
    have hφ0 : φ 0 = y ⬝ᵥ N' *ᵥ y := by
      dsimp [φ, γ]; simp only [sub_zero, one_mul, add_zero]; rw [← hy_eq]
    have hφ1 : φ 1 = c₀ := by dsimp [φ, γ, c₀]; simp
    by_contra! hle
    have hφ0_ne : y ⬝ᵥ N' *ᵥ y ≠ 0 := hφ0 ▸ hφ_ne_zero 0 ⟨le_rfl, zero_le_one⟩
    have hφ1_ne : c₀ ≠ 0 := hφ1 ▸ hφ_ne_zero 1 ⟨zero_le_one, le_rfl⟩
    have hprod_neg : φ 1 * φ 0 < 0 := by
      rw [hφ1, hφ0]; exact lt_of_le_of_ne hle (mul_ne_zero hφ1_ne hφ0_ne)
    rcases lt_or_gt_of_ne (hφ0 ▸ hφ0_ne) with h0neg | h0pos
    · obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn
        ⟨h0neg.le, by nlinarith⟩
      exact hφ_ne_zero s hs hfs
    · obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hφ_cont.continuousOn
        ⟨by nlinarith, h0pos.le⟩
      exact hφ_ne_zero s hs hfs

/-- **Calabi's 3D Non-Surjectivity Lemma**: if two symmetric `3 × 3` real matrices `M₁, M₂` have
no common nontrivial zero (`(x ⬝ᵥ M₁ *ᵥ x, x ⬝ᵥ M₂ *ᵥ x) ≠ (0, 0)` for every `x ≠ 0`), then
their joint quadratic range is not all of `ℝ × ℝ`. -/
theorem quadFormPair_range_ne_univ_of_anisotropic_fin_three
    {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ} (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm)
    (hAniso : ∀ x : Fin 3 → ℝ, x ≠ 0 → (x ⬝ᵥ M₁ *ᵥ x, x ⬝ᵥ M₂ *ᵥ x) ≠ (0, 0)) :
    Set.range (fun x : Fin 3 → ℝ ↦ (x ⬝ᵥ M₁ *ᵥ x, x ⬝ᵥ M₂ *ᵥ x)) ≠ Set.univ := by
  intro hrange
  obtain ⟨θ₀, -, hdet0⟩ := exists_det_zero_rotation_fin_three M₁ M₂
  let M : Matrix (Fin 3) (Fin 3) ℝ := Real.cos θ₀ • M₁ + Real.sin θ₀ • M₂
  let N : Matrix (Fin 3) (Fin 3) ℝ := (-Real.sin θ₀) • M₁ + Real.cos θ₀ • M₂
  have hM : M.IsSymm := (hM₁.smul _).add (hM₂.smul _)
  have hcs := Real.cos_sq_add_sin_sq θ₀
  have hAniso_MN : ∀ x : Fin 3 → ℝ, x ≠ 0 → (x ⬝ᵥ M *ᵥ x, x ⬝ᵥ N *ᵥ x) ≠ (0, 0) :=
    fun x hx h0 ↦ by
      have hM_exp : Real.cos θ₀ * (x ⬝ᵥ M₁ *ᵥ x) + Real.sin θ₀ * (x ⬝ᵥ M₂ *ᵥ x) = 0 := by
        have h1 := congrArg Prod.fst h0
        simp only [M, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
        exact h1
      have hN_exp : -Real.sin θ₀ * (x ⬝ᵥ M₁ *ᵥ x) + Real.cos θ₀ * (x ⬝ᵥ M₂ *ᵥ x) = 0 := by
        have h2 := congrArg Prod.snd h0
        simp only [N, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at h2
        linarith
      apply hAniso x hx (Prod.ext ?_ ?_)
      · linear_combination -(x ⬝ᵥ M₁ *ᵥ x) * hcs + Real.cos θ₀ * hM_exp - Real.sin θ₀ * hN_exp
      · linear_combination -(x ⬝ᵥ M₂ *ᵥ x) * hcs + Real.sin θ₀ * hM_exp + Real.cos θ₀ * hN_exp
  have hsurj_MN : ∀ a b : ℝ, ∃ x : Fin 3 → ℝ, x ⬝ᵥ M *ᵥ x = a ∧ x ⬝ᵥ N *ᵥ x = b := fun a b ↦ by
    have hmem : (Real.cos θ₀ * a - Real.sin θ₀ * b, Real.sin θ₀ * a + Real.cos θ₀ * b) ∈
        Set.range (fun x : Fin 3 → ℝ ↦ (x ⬝ᵥ M₁ *ᵥ x, x ⬝ᵥ M₂ *ᵥ x)) := by rw [hrange]; trivial
    obtain ⟨x, hx⟩ := hmem
    have h1 : x ⬝ᵥ M₁ *ᵥ x = Real.cos θ₀ * a - Real.sin θ₀ * b := congrArg Prod.fst hx
    have h2 : x ⬝ᵥ M₂ *ᵥ x = Real.sin θ₀ * a + Real.cos θ₀ * b := congrArg Prod.snd hx
    refine ⟨x, ?_, ?_⟩
    · simp only [M, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2]
      linear_combination a * hcs
    · simp only [N, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2]
      linear_combination b * hcs
  have hM_herm : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hM_herm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let lam : Fin 3 → ℝ := hM_herm.eigenvalues
  have hU_mul : Uᵀ * U = 1 := herm_eigenvectorUnitary_transpose_mul hM_herm
  have hU_mul' : U * Uᵀ = 1 := herm_eigenvectorUnitary_mul_transpose hM_herm
  have hU_diag : Uᵀ * M * U = Matrix.diagonal lam := herm_eigenvectorUnitary_diag hM_herm
  let N' : Matrix (Fin 3) (Fin 3) ℝ := Uᵀ * N * U
  have hquad_M : ∀ y : Fin 3 → ℝ, (U *ᵥ y) ⬝ᵥ M *ᵥ (U *ᵥ y) = ∑ i : Fin 3, lam i * (y i) ^ 2 :=
    fun y ↦ by
      rw [transpose_mulVec_dotProduct_mulVec, hU_diag]
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad_N : ∀ y : Fin 3 → ℝ, (U *ᵥ y) ⬝ᵥ N *ᵥ (U *ᵥ y) = y ⬝ᵥ N' *ᵥ y :=
    transpose_mulVec_dotProduct_mulVec N U
  have hU_bij : ∀ x : Fin 3 → ℝ, ∃ y : Fin 3 → ℝ, U *ᵥ y = x := fun x ↦
    ⟨Uᵀ *ᵥ x, by rw [mulVec_mulVec, hU_mul', one_mulVec]⟩
  have hU_inj : ∀ y : Fin 3 → ℝ, U *ᵥ y = 0 → y = 0 := fun y hy ↦ by
    simpa [mulVec_mulVec, hU_mul, one_mulVec] using congrArg (fun v ↦ Uᵀ *ᵥ v) hy
  have hAniso_y : ∀ y : Fin 3 → ℝ, y ≠ 0 → ∑ i : Fin 3, lam i * (y i) ^ 2 = 0 →
      y ⬝ᵥ N' *ᵥ y ≠ 0 := fun y hy hdiag hNy ↦
    hAniso_MN (U *ᵥ y) (fun h0 ↦ hy (hU_inj y h0))
      (Prod.ext ((hquad_M y).trans hdiag) ((hquad_N y).trans hNy))
  have hprod_zero : ∏ i : Fin 3, lam i = 0 := by
    simpa [lam] using hM_herm.det_eq_prod_eigenvalues.symm.trans hdet0
  obtain ⟨i0, -, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
  obtain ⟨xp, hxp, -⟩ := hsurj_MN 1 0
  obtain ⟨yp, rfl⟩ := hU_bij xp
  have hyp_pos : 0 < ∑ i : Fin 3, lam i * (yp i) ^ 2 := by rw [← hquad_M yp, hxp]; exact zero_lt_one
  obtain ⟨ip, hip⟩ : ∃ ip : Fin 3, 0 < lam ip := by
    by_contra! hle
    have hsum : ∑ i : Fin 3, lam i * (yp i) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hle i) (sq_nonneg (yp i))
    linarith
  obtain ⟨xm, hxm, -⟩ := hsurj_MN (-1) 0
  obtain ⟨ym, rfl⟩ := hU_bij xm
  have hym_neg : ∑ i : Fin 3, lam i * (ym i) ^ 2 < 0 := by rw [← hquad_M ym, hxm]; norm_num
  obtain ⟨im, him⟩ : ∃ im : Fin 3, lam im < 0 := by
    by_contra! hge
    have hsum : 0 ≤ ∑ i : Fin 3, lam i * (ym i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hge i) (sq_nonneg (ym i))
    linarith
  have hsign := sign_const_on_zero_diag_quad_fin_three hi0 hip him N' hAniso_y
  obtain ⟨zp, hzpM, hzpN⟩ := hsurj_MN 0 1
  obtain ⟨wp, rfl⟩ := hU_bij zp
  have hwp_ne : wp ≠ 0 := fun hw0 ↦ by simp [hw0] at hzpN
  have hpos_c₀ : 0 < Pi.single i0 (1 : ℝ) ⬝ᵥ N' *ᵥ Pi.single i0 (1 : ℝ) := by
    have h := hsign wp hwp_ne (by rw [← hquad_M wp, hzpM])
    rwa [← hquad_N wp, hzpN, mul_one] at h
  obtain ⟨zm, hzmM, hzmN⟩ := hsurj_MN 0 (-1)
  obtain ⟨wm, rfl⟩ := hU_bij zm
  have hwm_ne : wm ≠ 0 := fun hw0 ↦ by simp [hw0] at hzmN
  have hneg_c₀ : 0 < -(Pi.single i0 (1 : ℝ) ⬝ᵥ N' *ᵥ Pi.single i0 (1 : ℝ)) := by
    have h := hsign wm hwm_ne (by rw [← hquad_M wm, hzmM])
    rw [← hquad_N wm, hzmN] at h; linarith
  linarith

/-- **Calabi's 3D Semidefinite-Pencil Lemma**: if two symmetric `3 × 3` real matrices `M₁, M₂`
have no common nontrivial zero, then some nontrivial linear combination `μ.1 • M₁ + μ.2 • M₂`
(`μ ≠ (0, 0)`) is positive semidefinite. -/
theorem exists_ne_zero_posSemidef_smul_add_smul_of_anisotropic_fin_three
    {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ} (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm)
    (hAniso : ∀ x : Fin 3 → ℝ, x ≠ 0 → (x ⬝ᵥ M₁ *ᵥ x, x ⬝ᵥ M₂ *ᵥ x) ≠ (0, 0)) :
    ∃ μ : ℝ × ℝ, μ ≠ (0, 0) ∧ (μ.1 • M₁ + μ.2 • M₂).PosSemidef := by
  let K : Set (ℝ × ℝ) := Set.range fun x : Fin 3 → ℝ ↦ (x ⬝ᵥ M₁ *ᵥ x, x ⬝ᵥ M₂ *ᵥ x)
  have hconv : Convex ℝ K := convex_image_quadFormPair hM₁ hM₂
  have hcone : ∀ c : ℝ, 0 ≤ c → ∀ y ∈ K, c • y ∈ K := by
    rintro c hc _ ⟨x, rfl⟩
    exact ⟨Real.sqrt c • x, Prod.ext (by simp [sqrt_smul_dotProduct_mulVec' M₁ hc])
      (by simp [sqrt_smul_dotProduct_mulVec' M₂ hc])⟩
  obtain ⟨μ, hμ_ne, hμ_nonneg⟩ := hconv.exists_ne_zero_forall_nonneg_of_cone_ne_univ
    ⟨0, by simp⟩ hcone (quadFormPair_range_ne_univ_of_anisotropic_fin_three hM₁ hM₂ hAniso)
  refine ⟨μ, hμ_ne, ?_⟩
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr ((hM₁.smul μ.1).add (hM₂.smul μ.2)), fun x ↦ ?_⟩
  simpa only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] using hμ_nonneg _ ⟨x, rfl⟩

end Calabi

/-! ### Brickman's Theorem (1961) and Calabi's Definite-Pencil Theorem -/

section Brickman

variable {n : Type*}

private lemma mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) {x : n → ℝ} (hx : x ⬝ᵥ P *ᵥ x = 0) :
    P *ᵥ x = 0 := by
  classical
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hquad_nonneg : ∀ z : n → ℝ, 0 ≤ z ⬝ᵥ P *ᵥ z := fun z ↦ by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg z
  ext i
  let w : n → ℝ := Pi.single i 1
  have hwi : w ⬝ᵥ P *ᵥ x = (P *ᵥ x) i := by simp [w, dotProduct, Pi.single_apply]
  by_contra hne
  let α : ℝ := w ⬝ᵥ P *ᵥ x
  let β : ℝ := w ⬝ᵥ P *ᵥ w
  have hα : α ≠ 0 := by dsimp [α]; rwa [hwi]
  have hβ : 0 ≤ β := hquad_nonneg w
  let t : ℝ := -α / (β + 1)
  have hden : 0 < β + 1 := by linarith
  have hval := hquad_nonneg (x + t • w)
  have hexp : (x + t • w) ⬝ᵥ P *ᵥ (x + t • w) = x ⬝ᵥ P *ᵥ x + 2 * t * α + t ^ 2 * β := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_mulVec_comm' hPsymm x w]; dsimp [α, β]; ring
  rw [hexp, hx, zero_add] at hval
  have hneg : 2 * t * α + t ^ 2 * β = -(α ^ 2 * (β + 2)) / (β + 1) ^ 2 := by
    dsimp [t]; field_simp [hden.ne']; ring
  rw [hneg] at hval
  have hlt0 : -(α ^ 2 * (β + 2)) / (β + 1) ^ 2 < 0 := by
    rw [neg_div, neg_lt_zero]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hα) (by linarith)) (by positivity)
  linarith

private lemma exists_zero_on_segment_of_linear_comb_zero {u v : Fin 3 → ℝ}
    {M N : Matrix (Fin 3) (Fin 3) ℝ} {a b ν₁ ν₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hν₂ : ν₂ ≠ 0)
    (hcomb : a * (u ⬝ᵥ M *ᵥ u) + b * (v ⬝ᵥ M *ᵥ v) = 0)
    (hlin : ∀ s : ℝ, ν₁ * (((1 - s) • u + s • v) ⬝ᵥ M *ᵥ ((1 - s) • u + s • v)) +
      ν₂ * (((1 - s) • u + s • v) ⬝ᵥ N *ᵥ ((1 - s) • u + s • v)) = 0) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      ((1 - s) • u + s • v) ⬝ᵥ M *ᵥ ((1 - s) • u + s • v) = 0 ∧
      ((1 - s) • u + s • v) ⬝ᵥ N *ᵥ ((1 - s) • u + s • v) = 0 := by
  let x : ℝ → Fin 3 → ℝ := fun s ↦ (1 - s) • u + s • v
  let φ : ℝ → ℝ := fun s ↦ x s ⬝ᵥ M *ᵥ x s
  have hx_cont : Continuous x := continuous_pi fun i ↦ by dsimp [x]; fun_prop
  have hφ_cont : Continuous φ := (continuous_quadForm M).comp hx_cont
  have hφ0 : φ 0 = u ⬝ᵥ M *ᵥ u := by simp [φ, x]
  have hφ1 : φ 1 = v ⬝ᵥ M *ᵥ v := by simp [φ, x]
  have hprod_le : φ 0 * φ 1 ≤ 0 := by
    rw [hφ0, hφ1]
    have hv_val : v ⬝ᵥ M *ᵥ v = -(a / b) * (u ⬝ᵥ M *ᵥ u) := by
      field_simp [hb.ne']; linarith
    rw [hv_val]
    have : 0 ≤ (a / b) * (u ⬝ᵥ M *ᵥ u) ^ 2 := mul_nonneg (div_nonneg ha.le hb.le) (sq_nonneg _)
    nlinarith
  obtain ⟨s, hs, hφs⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, φ s = 0 := by
    rcases le_or_gt (φ 0) (φ 1) with h01 | h10
    · exact intermediate_value_Icc zero_le_one hφ_cont.continuousOn ⟨by nlinarith, by nlinarith⟩
    · exact intermediate_value_Icc' zero_le_one hφ_cont.continuousOn ⟨by nlinarith, by nlinarith⟩
  have hNs : x s ⬝ᵥ N *ᵥ x s = 0 := by
    have hs_eq := hlin s
    change ν₁ * φ s + ν₂ * (x s ⬝ᵥ N *ᵥ x s) = 0 at hs_eq
    rw [hφs, mul_zero, zero_add] at hs_eq
    exact (mul_eq_zero.mp hs_eq).resolve_left hν₂
  exact ⟨s, hs, hφs, hNs⟩

private lemma convex_unitSphereQuadPairRange_fin_three
    {A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) :
    Convex ℝ (unitSphereQuadPairRange A₁ A₂) := by
  rintro p₁ ⟨u, hu, rfl⟩ p₂ ⟨v, hv, rfl⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; rw [zero_smul, one_smul, zero_add]; exact ⟨v, hv, rfl⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; rw [one_smul, zero_smul, add_zero]; exact ⟨u, hu, rfl⟩
  let c₁ : ℝ := a * (u ⬝ᵥ A₁ *ᵥ u) + b * (v ⬝ᵥ A₁ *ᵥ v)
  let c₂ : ℝ := a * (u ⬝ᵥ A₂ *ᵥ u) + b * (v ⬝ᵥ A₂ *ᵥ v)
  change (c₁, c₂) ∈ unitSphereQuadPairRange A₁ A₂
  let M₁ : Matrix (Fin 3) (Fin 3) ℝ := A₁ - c₁ • 1
  let M₂ : Matrix (Fin 3) (Fin 3) ℝ := A₂ - c₂ • 1
  have hM₁ : M₁.IsSymm := hA₁.sub (isSymm_one.smul c₁)
  have hM₂ : M₂.IsSymm := hA₂.sub (isSymm_one.smul c₂)
  have hM_eval : ∀ (A M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (x : Fin 3 → ℝ),
      M = A - c • 1 → x ⬝ᵥ M *ᵥ x = x ⬝ᵥ A *ᵥ x - c * (x ⬝ᵥ x) := by
    rintro A M c x rfl
    simp [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  by_cases hex_zero : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ w ⬝ᵥ M₁ *ᵥ w = 0 ∧ w ⬝ᵥ M₂ *ᵥ w = 0
  · obtain ⟨w, hw_ne, hw₁, hw₂⟩ := hex_zero
    have hw_dot_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_iff.mpr hw_ne
    let r : ℝ := Real.sqrt (w ⬝ᵥ w)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_dot_pos
    let w₀ : Fin 3 → ℝ := r⁻¹ • w
    have hw₀_unit : w₀ ⬝ᵥ w₀ = 1 := by
      simp only [w₀, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hr_sq : r * r = w ⬝ᵥ w := Real.mul_self_sqrt hw_dot_pos.le
      field_simp [hr_pos.ne']; linarith
    have hw₀_1 : w₀ ⬝ᵥ A₁ *ᵥ w₀ = c₁ := by
      have hsub : w₀ ⬝ᵥ M₁ *ᵥ w₀ = 0 := by simp [w₀, mulVec_smul, dotProduct_smul, hw₁]
      have hev := hM_eval A₁ M₁ c₁ w₀ rfl; rw [hw₀_unit, mul_one] at hev; linarith
    have hw₀_2 : w₀ ⬝ᵥ A₂ *ᵥ w₀ = c₂ := by
      have hsub : w₀ ⬝ᵥ M₂ *ᵥ w₀ = 0 := by simp [w₀, mulVec_smul, dotProduct_smul, hw₂]
      have hev := hM_eval A₂ M₂ c₂ w₀ rfl; rw [hw₀_unit, mul_one] at hev; linarith
    exact ⟨w₀, hw₀_unit, Prod.ext hw₀_1 hw₀_2⟩
  · push Not at hex_zero
    have hAniso : ∀ x : Fin 3 → ℝ, x ≠ 0 → (x ⬝ᵥ M₁ *ᵥ x, x ⬝ᵥ M₂ *ᵥ x) ≠ (0, 0) :=
      fun x hx h0 ↦ hex_zero x hx (congrArg Prod.fst h0) (congrArg Prod.snd h0)
    obtain ⟨μ, hμ_ne, hP_psd⟩ :=
      exists_ne_zero_posSemidef_smul_add_smul_of_anisotropic_fin_three hM₁ hM₂ hAniso
    let P : Matrix (Fin 3) (Fin 3) ℝ := μ.1 • M₁ + μ.2 • M₂
    have hu_M₁ : u ⬝ᵥ M₁ *ᵥ u = u ⬝ᵥ A₁ *ᵥ u - c₁ := by
      have h := hM_eval A₁ M₁ c₁ u rfl; rwa [hu, mul_one] at h
    have hv_M₁ : v ⬝ᵥ M₁ *ᵥ v = v ⬝ᵥ A₁ *ᵥ v - c₁ := by
      have h := hM_eval A₁ M₁ c₁ v rfl; rwa [hv, mul_one] at h
    have hu_M₂ : u ⬝ᵥ M₂ *ᵥ u = u ⬝ᵥ A₂ *ᵥ u - c₂ := by
      have h := hM_eval A₂ M₂ c₂ u rfl; rwa [hu, mul_one] at h
    have hv_M₂ : v ⬝ᵥ M₂ *ᵥ v = v ⬝ᵥ A₂ *ᵥ v - c₂ := by
      have h := hM_eval A₂ M₂ c₂ v rfl; rwa [hv, mul_one] at h
    have hcombo_M₁ : a * (u ⬝ᵥ M₁ *ᵥ u) + b * (v ⬝ᵥ M₁ *ᵥ v) = 0 := by
      rw [hu_M₁, hv_M₁]; dsimp [c₁]
      linear_combination -(a * (u ⬝ᵥ A₁ *ᵥ u) + b * (v ⬝ᵥ A₁ *ᵥ v)) * hab
    have hcombo_M₂ : a * (u ⬝ᵥ M₂ *ᵥ u) + b * (v ⬝ᵥ M₂ *ᵥ v) = 0 := by
      rw [hu_M₂, hv_M₂]; dsimp [c₂]
      linear_combination -(a * (u ⬝ᵥ A₂ *ᵥ u) + b * (v ⬝ᵥ A₂ *ᵥ v)) * hab
    have hP_nonneg : ∀ z : Fin 3 → ℝ, 0 ≤ z ⬝ᵥ P *ᵥ z := fun z ↦ by
      simpa only [star_trivial] using hP_psd.dotProduct_mulVec_nonneg z
    have hcombo_P : a * (u ⬝ᵥ P *ᵥ u) + b * (v ⬝ᵥ P *ᵥ v) = 0 := by
      simp only [P, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linear_combination μ.1 * hcombo_M₁ + μ.2 * hcombo_M₂
    have hPu : P *ᵥ u = 0 := mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hP_psd
      (by nlinarith [hP_nonneg u, hP_nonneg v])
    have hPv : P *ᵥ v = 0 := mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hP_psd
      (by nlinarith [hP_nonneg u, hP_nonneg v])
    let x : ℝ → Fin 3 → ℝ := fun s ↦ (1 - s) • u + s • v
    have hx_P : ∀ s : ℝ, x s ⬝ᵥ P *ᵥ x s = 0 := fun s ↦ by
      have hmul : P *ᵥ x s = 0 := by simp [x, mulVec_add, mulVec_smul, hPu, hPv]
      rw [hmul, dotProduct_zero]
    by_cases hseg0 : ∃ s ∈ Set.Icc (0 : ℝ) 1, x s = 0
    · obtain ⟨s, hs, hxs⟩ := hseg0
      have hline : (1 - s) • u = (-s) • v := by
        simpa [x, add_sub_cancel_right] using congrArg (fun z ↦ z - s • v) hxs
      have hsq : (1 - s) ^ 2 = s ^ 2 := by
        have hdot := congrArg (fun z : Fin 3 → ℝ ↦ z ⬝ᵥ z) hline
        simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at hdot
        rw [hu, hv] at hdot; linarith
      have hs_half : s = 1 / 2 := by linarith [sq_eq_sq₀ (sub_nonneg.mpr hs.2) hs.1 |>.mp hsq]
      have hv_eq : v = -u := by
        dsimp [x] at hxs
        rw [hs_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hxs
        have h3 := congrArg (fun z : Fin 3 → ℝ ↦ (2 : ℝ) • z) hxs
        rw [smul_add, smul_smul, smul_smul, smul_zero] at h3; norm_num at h3
        exact eq_neg_of_add_eq_zero_right h3
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
      have h1_eq : u ⬝ᵥ M₁ *ᵥ u = 0 := by
        rw [hu_M₁]; dsimp [c₁]
        rw [hv_eq, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
        linear_combination -(u ⬝ᵥ A₁ *ᵥ u) * hab
      have h2_eq : u ⬝ᵥ M₂ *ᵥ u = 0 := by
        rw [hu_M₂]; dsimp [c₂]
        rw [hv_eq, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
        linear_combination -(u ⬝ᵥ A₂ *ᵥ u) * hab
      exact absurd (Prod.ext h1_eq h2_eq) (hAniso u hu_ne)
    · push Not at hseg0
      by_cases hμ₂ : μ.2 ≠ 0
      · obtain ⟨s, hs, hs1, hs2⟩ := exists_zero_on_segment_of_linear_comb_zero (M := M₁) (N := M₂)
          ha_pos hb_pos hμ₂ hcombo_M₁ fun s ↦ by
            simpa only [P, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
              smul_eq_mul] using hx_P s
        exact absurd (Prod.ext hs1 hs2) (hAniso (x s) (hseg0 s hs))
      · have hμ₁ : μ.1 ≠ 0 := fun h1 ↦ hμ_ne (Prod.ext h1 (not_not.mp hμ₂))
        obtain ⟨s, hs, hs2, hs1⟩ := exists_zero_on_segment_of_linear_comb_zero (M := M₂) (N := M₁)
          ha_pos hb_pos hμ₁ hcombo_M₂ fun s ↦ by
            have hxP := hx_P s
            simp only [P, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
              smul_eq_mul] at hxP
            exact show μ.2 * _ + μ.1 * _ = 0 by linarith
        exact absurd (Prod.ext hs1 hs2) (hAniso (x s) (hseg0 s hs))

private lemma exists_submodule_le_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (d : ℕ) (S : Submodule ℝ E), Module.finrank ℝ S + d ≤ Module.finrank ℝ E →
      ∃ W : Submodule ℝ E, S ≤ W ∧ Module.finrank ℝ W = Module.finrank ℝ S + d := by
  intro d
  induction d with
  | zero => intro S _; exact ⟨S, le_rfl, by simp⟩
  | succ d ih =>
    intro S hle
    obtain ⟨w, hw⟩ := Submodule.exists_of_finrank_lt S (by omega)
    have hw_notMem : w ∉ S := by simpa using hw 1 one_ne_zero
    have hw_ne : w ≠ 0 := fun h0 ↦ hw_notMem (by rw [h0]; exact S.zero_mem)
    let L : Submodule ℝ E := Submodule.span ℝ {w}
    have hdisj : Disjoint S L := Submodule.disjoint_span_singleton.mpr fun hmem ↦
      False.elim (hw_notMem hmem)
    have hdim_sup : Module.finrank ℝ (S ⊔ L : Submodule ℝ E) = Module.finrank ℝ S + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq S L
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hw_ne] at h
      exact h
    obtain ⟨W, hSW, hW_dim⟩ := ih (S ⊔ L) (by omega)
    exact ⟨W, le_trans le_sup_left hSW, by omega⟩

/-- **Brickman's Theorem (1961)**: for symmetric real matrices `A₁, A₂ : Matrix n n ℝ` on a finite
index type `n` with `3 ≤ Fintype.card n`, the joint numerical range on the Euclidean unit sphere
`Matrix.unitSphereQuadPairRange A₁ A₂` is convex in `ℝ × ℝ`. -/
theorem convex_unitSphereQuadPairRange [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) :
    Convex ℝ (unitSphereQuadPairRange A₁ A₂) := by
  classical
  rintro p₁ ⟨u, hu, rfl⟩ p₂ ⟨v, hv, rfl⟩ a b ha hb hab
  let u' : EuclideanSpace ℝ n := WithLp.toLp 2 u
  let v' : EuclideanSpace ℝ n := WithLp.toLp 2 v
  let S : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ {u', v'}
  have hS_le : Module.finrank ℝ S ≤ 2 := by
    have hle := finrank_span_le_card (R := ℝ) ({u', v'} : Set (EuclideanSpace ℝ n))
    simp only [Set.toFinset_insert, Set.toFinset_singleton] at hle
    exact hle.trans ((Finset.card_insert_le _ _).trans (by simp))
  have hE_dim : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  obtain ⟨W, hSW, hW_dim⟩ :=
    exists_submodule_le_finrank_eq (3 - Module.finrank ℝ S) S (by omega)
  have hW_three : Module.finrank ℝ W = 3 := by omega
  let bW : OrthonormalBasis (Fin 3) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW_three)
  let Q : Matrix n (Fin 3) ℝ := Matrix.of fun i j ↦ ((bW j : W) : EuclideanSpace ℝ n).ofLp i
  have hQ_ortho : Qᵀ * Q = 1 := by
    ext j k; rw [Matrix.mul_apply]
    have hinner :
        inner ℝ ((bW j : W) : EuclideanSpace ℝ n) ((bW k : W) : EuclideanSpace ℝ n) =
          if j = k then 1 else 0 := orthonormal_iff_ite.mp bW.orthonormal j k
    rw [PiLp.inner_apply] at hinner
    simpa [Q, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, mul_comm,
      Matrix.one_apply] using hinner
  let B₁ : Matrix (Fin 3) (Fin 3) ℝ := Qᵀ * A₁ * Q
  let B₂ : Matrix (Fin 3) (Fin 3) ℝ := Qᵀ * A₂ * Q
  have huW : u' ∈ W := hSW (Submodule.subset_span (by simp))
  have hvW : v' ∈ W := hSW (Submodule.subset_span (by simp))
  let u₀ : Fin 3 → ℝ := fun j ↦ bW.repr ⟨u', huW⟩ j
  let v₀ : Fin 3 → ℝ := fun j ↦ bW.repr ⟨v', hvW⟩ j
  have hQu₀ : Q *ᵥ u₀ = u := by
    ext i
    have hsum := congrArg Subtype.val (bW.sum_repr' ⟨u', huW⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
    simpa [Q, Matrix.mulVec, dotProduct, mul_comm, u', u₀, bW.repr_apply_apply] using
      congrFun (congrArg WithLp.ofLp hsum) i
  have hQv₀ : Q *ᵥ v₀ = v := by
    ext i
    have hsum := congrArg Subtype.val (bW.sum_repr' ⟨v', hvW⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
    simpa [Q, Matrix.mulVec, dotProduct, mul_comm, v', v₀, bW.repr_apply_apply] using
      congrFun (congrArg WithLp.ofLp hsum) i
  have hQ_dot : ∀ w₀ : Fin 3 → ℝ, (Q *ᵥ w₀) ⬝ᵥ (Q *ᵥ w₀) = w₀ ⬝ᵥ w₀ := fun w₀ ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ_ortho, one_mulVec]
  have hu₀_mem : (u ⬝ᵥ A₁ *ᵥ u, u ⬝ᵥ A₂ *ᵥ u) ∈ unitSphereQuadPairRange B₁ B₂ := by
    refine ⟨u₀, ?_, ?_⟩
    · change u₀ ⬝ᵥ u₀ = 1; rw [← hQ_dot u₀, hQu₀, hu]
    · dsimp only
      exact Prod.ext (by dsimp only [B₁]; rw [← transpose_mulVec_dotProduct_mulVec, hQu₀])
        (by dsimp only [B₂]; rw [← transpose_mulVec_dotProduct_mulVec, hQu₀])
  have hv₀_mem : (v ⬝ᵥ A₁ *ᵥ v, v ⬝ᵥ A₂ *ᵥ v) ∈ unitSphereQuadPairRange B₁ B₂ := by
    refine ⟨v₀, ?_, ?_⟩
    · change v₀ ⬝ᵥ v₀ = 1; rw [← hQ_dot v₀, hQv₀, hv]
    · dsimp only
      exact Prod.ext (by dsimp only [B₁]; rw [← transpose_mulVec_dotProduct_mulVec, hQv₀])
        (by dsimp only [B₂]; rw [← transpose_mulVec_dotProduct_mulVec, hQv₀])
  obtain ⟨w₀, hw₀_unit, hw₀_eq⟩ := convex_unitSphereQuadPairRange_fin_three
    (isSymm_transpose_mul_mul hA₁ Q) (isSymm_transpose_mul_mul hA₂ Q) hu₀_mem hv₀_mem ha hb hab
  refine ⟨Q *ᵥ w₀, ?_, ?_⟩
  · change (Q *ᵥ w₀) ⬝ᵥ (Q *ᵥ w₀) = 1; rw [hQ_dot w₀, hw₀_unit]
  · rw [← hw₀_eq]
    exact Prod.ext (transpose_mulVec_dotProduct_mulVec A₁ Q w₀)
      (transpose_mulVec_dotProduct_mulVec A₂ Q w₀)

/-- **Calabi's Definite-Pencil Lemma (arbitrary dimension `≥ 3`)**: if two real symmetric matrices
`M₁, M₂ : Matrix n n ℝ` with `3 ≤ Fintype.card n` have no common nontrivial zero
(`(x ⬝ᵥ M₁ *ᵥ x, x ⬝ᵥ M₂ *ᵥ x) ≠ (0, 0)` for all `x ≠ 0`), then there exist scalars `μ₁, μ₂ : ℝ`
such that `μ₁ • M₁ + μ₂ • M₂` is positive definite. -/
theorem exists_posDef_smul_add_smul_of_anisotropic [Fintype n] (hn : 3 ≤ Fintype.card n)
    {M₁ M₂ : Matrix n n ℝ} (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm)
    (hAniso : ∀ x : n → ℝ, x ≠ 0 → (x ⬝ᵥ M₁ *ᵥ x, x ⬝ᵥ M₂ *ᵥ x) ≠ (0, 0)) :
    ∃ μ₁ μ₂ : ℝ, (μ₁ • M₁ + μ₂ • M₂).PosDef := by
  classical
  have h0_notMem : (0 : ℝ × ℝ) ∉ unitSphereQuadPairRange M₁ M₂ := by
    rintro ⟨x, hx, hfx⟩
    exact hAniso x (fun h0 ↦ by simp [h0] at hx) hfx
  obtain ⟨f, u, h0u, hfu⟩ := geometric_hahn_banach_point_closed
    (convex_unitSphereQuadPairRange hn hM₁ hM₂) (isCompact_unitSphereQuadPairRange M₁ M₂).isClosed
    h0_notMem
  have hu_pos : 0 < u := by simpa using h0u
  let μ₁ : ℝ := f (1, 0)
  let μ₂ : ℝ := f (0, 1)
  have hf_eval : ∀ y : ℝ × ℝ, f y = μ₁ * y.1 + μ₂ * y.2 := fun y ↦ by
    have hy : y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hy]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp [μ₁, μ₂]; ring
  refine ⟨μ₁, μ₂, ?_⟩
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr ((hM₁.smul μ₁).add (hM₂.smul μ₂)), fun x hx ↦ ?_⟩
  have hx_dot_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos_iff.mpr hx
  let r : ℝ := Real.sqrt (x ⬝ᵥ x)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hx_dot_pos
  let x₀ : n → ℝ := r⁻¹ • x
  have hx₀_unit : x₀ ⬝ᵥ x₀ = 1 := by
    simp only [x₀, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hr_sq : r * r = x ⬝ᵥ x := Real.mul_self_sqrt hx_dot_pos.le
    field_simp [hr_pos.ne']; linarith
  have hf_pos : 0 < μ₁ * (x₀ ⬝ᵥ M₁ *ᵥ x₀) + μ₂ * (x₀ ⬝ᵥ M₂ *ᵥ x₀) := by
    rw [← hf_eval (x₀ ⬝ᵥ M₁ *ᵥ x₀, x₀ ⬝ᵥ M₂ *ᵥ x₀)]
    exact hu_pos.trans (hfu _ ⟨x₀, hx₀_unit, rfl⟩)
  have hscale :
      star x ⬝ᵥ (μ₁ • M₁ + μ₂ • M₂) *ᵥ x =
        r ^ 2 * (μ₁ * (x₀ ⬝ᵥ M₁ *ᵥ x₀) + μ₂ * (x₀ ⬝ᵥ M₂ *ᵥ x₀)) := by
    have hrx : r • x₀ = x := smul_inv_smul₀ hr_pos.ne' x
    calc star x ⬝ᵥ (μ₁ • M₁ + μ₂ • M₂) *ᵥ x
        = (r • x₀) ⬝ᵥ (μ₁ • M₁ + μ₂ • M₂) *ᵥ (r • x₀) := by rw [star_trivial, hrx]
      _ = r ^ 2 * (μ₁ * (x₀ ⬝ᵥ M₁ *ᵥ x₀) + μ₂ * (x₀ ⬝ᵥ M₂ *ᵥ x₀)) := by
          simp only [add_mulVec, smul_mulVec, mulVec_smul, dotProduct_add, dotProduct_smul,
            smul_dotProduct, smul_eq_mul]
          ring
  rw [hscale]
  exact mul_pos (sq_pos_of_ne_zero hr_pos.ne') hf_pos

end Brickman

/-! ### Polyak's Convexity Theorem (1998) -/

section Polyak

variable {n : Type*}

/-- **Salience (acuteness) of Polyak's joint quadratic range**: for any finite index type `n`, if
`s₁ • A₁ + s₂ • A₂ + s₃ • A₃` is positive definite, then `Matrix.quadFormTripleRange A₁ A₂ A₃`
contains no opposite nonzero pair (`y ∈ Ω → -y ∈ Ω → y = 0`). -/
theorem salient_quadFormTripleRange_of_posDef [Fintype n] {A₁ A₂ A₃ : Matrix n n ℝ}
    {s₁ s₂ s₃ : ℝ} (hPD : (s₁ • A₁ + s₂ • A₂ + s₃ • A₃).PosDef)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ quadFormTripleRange A₁ A₂ A₃)
    (hny : -y ∈ quadFormTripleRange A₁ A₂ A₃) : y = 0 := by
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨z, hz⟩ := hny
  have hz1 : z ⬝ᵥ A₁ *ᵥ z = -(x ⬝ᵥ A₁ *ᵥ x) := congrArg Prod.fst hz
  have hz2 : z ⬝ᵥ A₂ *ᵥ z = -(x ⬝ᵥ A₂ *ᵥ x) := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hz
  have hz3 : z ⬝ᵥ A₃ *ᵥ z = -(x ⬝ᵥ A₃ *ᵥ x) := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hz
  let S : Matrix n n ℝ := s₁ • A₁ + s₂ • A₂ + s₃ • A₃
  have hxS_nonneg : 0 ≤ x ⬝ᵥ S *ᵥ x := by
    simpa only [star_trivial] using hPD.posSemidef.dotProduct_mulVec_nonneg x
  have hzS_nonneg : 0 ≤ z ⬝ᵥ S *ᵥ z := by
    simpa only [star_trivial] using hPD.posSemidef.dotProduct_mulVec_nonneg z
  have hsum : x ⬝ᵥ S *ᵥ x + z ⬝ᵥ S *ᵥ z = 0 := by
    simp only [S, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hz1, hz2, hz3]
    ring
  have hxS_zero : x ⬝ᵥ S *ᵥ x = 0 := by linarith
  have hx_zero : x = 0 := by
    by_contra hx_ne
    have hpos : 0 < x ⬝ᵥ S *ᵥ x := by
      simpa only [star_trivial] using hPD.dotProduct_mulVec_pos hx_ne
    linarith
  subst hx_zero; simp

/-- **Closedness of Polyak's joint quadratic range**: for any finite index type `n`, if
`s₁ • A₁ + s₂ • A₂ + s₃ • A₃` is positive definite, then `Matrix.quadFormTripleRange A₁ A₂ A₃`
is topologically closed in `ℝ × ℝ × ℝ`. -/
theorem isClosed_quadFormTripleRange_of_posDef [Fintype n] (A₁ A₂ A₃ : Matrix n n ℝ)
    {s₁ s₂ s₃ : ℝ} (hPD : (s₁ • A₁ + s₂ • A₂ + s₃ • A₃).PosDef) :
    IsClosed (quadFormTripleRange A₁ A₂ A₃) := by
  classical
  by_cases hn_empty : IsEmpty n
  · have hrange : quadFormTripleRange A₁ A₂ A₃ = {(0 : ℝ × ℝ × ℝ)} := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; simp [Subsingleton.elim x 0]
      · rintro rfl; exact zero_mem_quadFormTripleRange A₁ A₂ A₃
    rw [hrange]; exact isClosed_singleton
  · rw [not_isEmpty_iff] at hn_empty
    let S : Matrix n n ℝ := s₁ • A₁ + s₂ • A₂ + s₃ • A₃
    let U : Matrix n n ℝ := (hPD.1.eigenvectorUnitary : Matrix n n ℝ)
    let lam : n → ℝ := hPD.1.eigenvalues
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
    have hc_pos : 0 < c := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty lam
      dsimp [c]; rw [hi]; exact hPD.eigenvalues_pos i
    have hU_mul : U * Uᵀ = 1 := herm_eigenvectorUnitary_mul_transpose hPD.1
    have hU_diag : Uᵀ * S * U = Matrix.diagonal lam := herm_eigenvectorUnitary_diag hPD.1
    have hcoercive : ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ S *ᵥ x := fun x ↦ by
      let y : n → ℝ := Uᵀ *ᵥ x
      have hx_eq : x = U *ᵥ y := by simp [y, mulVec_mulVec, hU_mul]
      have hy_dot : y ⬝ᵥ y = x ⬝ᵥ x := by
        dsimp only [y]
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hU_mul,
          one_mulVec]
      have hSx : x ⬝ᵥ S *ᵥ x = ∑ i : n, lam i * (y i) ^ 2 := by
        conv_lhs => rw [hx_eq]
        rw [transpose_mulVec_dotProduct_mulVec, hU_diag]
        simp only [dotProduct, mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hSx, ← hy_dot, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc c * (y i * y i) = c * (y i) ^ 2 := by ring
        _ ≤ lam i * (y i) ^ 2 :=
            mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (sq_nonneg _)
    rw [← isSeqClosed_iff_isClosed]
    intro f p hf_mem hf_tendsto
    choose x hx using hf_mem
    let L : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ s₁ * q.1 + s₂ * q.2.1 + s₃ * q.2.2
    obtain ⟨M, hM⟩ := ((show Continuous L by dsimp [L]; fun_prop).tendsto p |>.comp
      hf_tendsto).bddAbove_range
    let R : ℝ := Real.sqrt (max (M / c) 0)
    have hx_ball : ∀ k : ℕ, x k ∈ Metric.closedBall (0 : n → ℝ) R := fun k ↦ by
      have hk_le : x k ⬝ᵥ S *ᵥ x k ≤ M := by
        have hLk : L (f k) = x k ⬝ᵥ S *ᵥ x k := by
          rw [← hx k]
          simp [L, S, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        rw [← hLk]; exact hM ⟨k, rfl⟩
      have hdot_le : x k ⬝ᵥ x k ≤ M / c := by
        rw [le_div_iff₀ hc_pos]; linarith [hcoercive (x k)]
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      have hsq : (x k i) ^ 2 ≤ x k ⬝ᵥ x k := by
        rw [dotProduct, sq]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x k j)) (Finset.mem_univ i)
      have hsq_R : |x k i| ^ 2 ≤ R ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (le_max_right _ _)]
        exact hsq.trans (hdot_le.trans (le_max_left _ _))
      simpa only [Real.norm_eq_abs] using
        le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq_R
    obtain ⟨x₀, -, φ, hφ_mono, hφ_tendsto⟩ :=
      (isCompact_closedBall (0 : n → ℝ) R).tendsto_subseq hx_ball
    let F : (n → ℝ) → (ℝ × ℝ × ℝ) :=
      fun z ↦ (z ⬝ᵥ A₁ *ᵥ z, z ⬝ᵥ A₂ *ᵥ z, z ⬝ᵥ A₃ *ᵥ z)
    have hF_cont : Continuous F :=
      (continuous_quadForm A₁).prodMk ((continuous_quadForm A₂).prodMk (continuous_quadForm A₃))
    have hF_t1 : Filter.Tendsto (fun k ↦ F (x (φ k))) Filter.atTop (nhds (F x₀)) :=
      (hF_cont.tendsto x₀).comp hφ_tendsto
    have hF_t2 : Filter.Tendsto (fun k ↦ F (x (φ k))) Filter.atTop (nhds p) := by
      have hsub : (fun k ↦ F (x (φ k))) = fun k ↦ f (φ k) := funext fun k ↦ hx (φ k)
      rw [hsub]; exact hf_tendsto.comp hφ_mono.tendsto_atTop
    exact ⟨x₀, (tendsto_nhds_unique hF_t2 hF_t1).symm⟩

private lemma exists_congruence_eq_one_of_posDef [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∃ R R_inv : Matrix n n ℝ, R * R_inv = 1 ∧ R_inv * R = 1 ∧ Rᵀ * S * R = 1 := by
  let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
  let lam : n → ℝ := hS.1.eigenvalues
  let D : Matrix n n ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i))⁻¹
  let D_inv : Matrix n n ℝ := Matrix.diagonal fun i ↦ Real.sqrt (lam i)
  let R : Matrix n n ℝ := U * D
  let R_inv : Matrix n n ℝ := D_inv * Uᵀ
  have hU_mul : Uᵀ * U = 1 := herm_eigenvectorUnitary_transpose_mul hS.1
  have hU_mul' : U * Uᵀ = 1 := herm_eigenvectorUnitary_mul_transpose hS.1
  have hU_diag : Uᵀ * S * U = Matrix.diagonal lam := herm_eigenvectorUnitary_diag hS.1
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ hS.eigenvalues_pos i
  have hD_mul : D * D_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne'
  have hD_inv_mul : D_inv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne'
  refine ⟨R, R_inv, ?_, ?_, ?_⟩
  · calc R * R_inv = U * (D * D_inv) * Uᵀ := by dsimp [R, R_inv]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul, Matrix.mul_one, hU_mul']
  · calc R_inv * R = D_inv * (Uᵀ * U) * D := by dsimp [R, R_inv]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_mul, Matrix.mul_one, hD_inv_mul]
  · have hD_lam_D : D * Matrix.diagonal lam * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i
      have hrt_sq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
        Real.mul_self_sqrt (hlam_pos i).le
      have hrt_ne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam_pos i)).ne'
      calc (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹
          = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i) * Real.sqrt (lam i)) *
              (Real.sqrt (lam i))⁻¹ := by rw [hrt_sq]
        _ = 1 := by field_simp [hrt_ne]
    calc Rᵀ * S * R = Dᵀ * (Uᵀ * S * U) * D := by
          dsimp [R]; rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [diagonal_transpose, hU_diag, hD_lam_D]

private lemma convex_quadFormTripleRange_of_linear_comb_eq_one [Fintype n] [DecidableEq n]
    (hn : 3 ≤ Fintype.card n) {A₁ A₂ A₃ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {s₁ s₂ s₃ : ℝ} (hs₃ : s₃ ≠ 0) (hcomb : s₁ • A₁ + s₂ • A₂ + s₃ • A₃ = 1) :
    Convex ℝ (quadFormTripleRange A₁ A₂ A₃) := by
  let Ω : Set (ℝ × ℝ × ℝ) := quadFormTripleRange A₁ A₂ A₃
  let ℓ : ℝ × ℝ × ℝ → ℝ := fun z ↦ s₁ * z.1 + s₂ * z.2.1 + s₃ * z.2.2
  have hℓ_dot : ∀ y : n → ℝ,
      ℓ (y ⬝ᵥ A₁ *ᵥ y, y ⬝ᵥ A₂ *ᵥ y, y ⬝ᵥ A₃ *ᵥ y) = y ⬝ᵥ y := fun y ↦ by
    have h := congrArg (fun M : Matrix n n ℝ ↦ y ⬝ᵥ M *ᵥ y) hcomb
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      one_mulVec] at h
    exact h
  have hℓ_pos : ∀ z ∈ Ω, z ≠ 0 → 0 < ℓ z := by
    rintro z ⟨y, rfl⟩ hz_ne
    rw [hℓ_dot y]
    exact dotProduct_self_pos_iff.mpr fun hy0 ↦ hz_ne (by simp [hy0])
  let Ω₁ : Set (ℝ × ℝ × ℝ) := {z ∈ Ω | ℓ z = 1}
  let aff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun uv ↦ (uv.1, uv.2, (1 - s₁ * uv.1 - s₂ * uv.2) / s₃)
      linear :=
        { toFun := fun uv ↦ (uv.1, uv.2, (-s₁ * uv.1 - s₂ * uv.2) / s₃)
          map_add' := fun u v ↦ by ext <;> simp; ring
          map_smul' := fun r u ↦ by ext <;> simp; ring }
      map_vadd' := fun p v ↦ by ext <;> simp; ring }
  have hΩ₁_eq : Ω₁ = aff '' unitSphereQuadPairRange A₁ A₂ := by
    ext z; constructor
    · rintro ⟨⟨y, rfl⟩, hℓ1⟩
      refine ⟨(y ⬝ᵥ A₁ *ᵥ y, y ⬝ᵥ A₂ *ᵥ y), ⟨y, by simpa using (hℓ_dot y).symm.trans hℓ1, rfl⟩,
        Prod.ext rfl (Prod.ext rfl ?_)⟩
      change (1 - s₁ * (y ⬝ᵥ A₁ *ᵥ y) - s₂ * (y ⬝ᵥ A₂ *ᵥ y)) / s₃ = y ⬝ᵥ A₃ *ᵥ y
      dsimp [ℓ] at hℓ1; field_simp [hs₃]; linarith
    · rintro ⟨uv, ⟨y, hy_unit, rfl⟩, rfl⟩
      refine ⟨⟨y, Prod.ext rfl (Prod.ext rfl ?_)⟩, ?_⟩
      · change y ⬝ᵥ A₃ *ᵥ y = (1 - s₁ * (y ⬝ᵥ A₁ *ᵥ y) - s₂ * (y ⬝ᵥ A₂ *ᵥ y)) / s₃
        have hℓ1 : s₁ * (y ⬝ᵥ A₁ *ᵥ y) + s₂ * (y ⬝ᵥ A₂ *ᵥ y) + s₃ * (y ⬝ᵥ A₃ *ᵥ y) = 1 := by
          simpa only [ℓ] using (hℓ_dot y).trans hy_unit
        field_simp [hs₃]; linarith
      · change s₁ * (y ⬝ᵥ A₁ *ᵥ y) + s₂ * (y ⬝ᵥ A₂ *ᵥ y) +
            s₃ * ((1 - s₁ * (y ⬝ᵥ A₁ *ᵥ y) - s₂ * (y ⬝ᵥ A₂ *ᵥ y)) / s₃) = 1
        field_simp [hs₃]; ring
  have hΩ₁_conv : Convex ℝ Ω₁ :=
    hΩ₁_eq ▸ (convex_unitSphereQuadPairRange hn hA₁ hA₂).affine_image aff
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa
  by_cases hz₁_zero : z₁ = 0
  · subst hz₁_zero; simpa using smul_mem_quadFormTripleRange A₁ A₂ A₃ hb hz₂
  by_cases hz₂_zero : z₂ = 0
  · subst hz₂_zero; simpa using smul_mem_quadFormTripleRange A₁ A₂ A₃ ha hz₁
  let t₁ : ℝ := ℓ z₁
  let t₂ : ℝ := ℓ z₂
  have ht₁_pos : 0 < t₁ := hℓ_pos z₁ hz₁ hz₁_zero
  have ht₂_pos : 0 < t₂ := hℓ_pos z₂ hz₂ hz₂_zero
  have hz₁'_mem : t₁⁻¹ • z₁ ∈ Ω₁ :=
    ⟨smul_mem_quadFormTripleRange A₁ A₂ A₃ (inv_pos.mpr ht₁_pos).le hz₁, by
      change s₁ * (t₁⁻¹ * z₁.1) + s₂ * (t₁⁻¹ * z₁.2.1) + s₃ * (t₁⁻¹ * z₁.2.2) = 1
      calc s₁ * (t₁⁻¹ * z₁.1) + s₂ * (t₁⁻¹ * z₁.2.1) + s₃ * (t₁⁻¹ * z₁.2.2)
          = t₁⁻¹ * ℓ z₁ := by dsimp [ℓ]; ring
        _ = 1 := inv_mul_cancel₀ ht₁_pos.ne'⟩
  have hz₂'_mem : t₂⁻¹ • z₂ ∈ Ω₁ :=
    ⟨smul_mem_quadFormTripleRange A₁ A₂ A₃ (inv_pos.mpr ht₂_pos).le hz₂, by
      change s₁ * (t₂⁻¹ * z₂.1) + s₂ * (t₂⁻¹ * z₂.2.1) + s₃ * (t₂⁻¹ * z₂.2.2) = 1
      calc s₁ * (t₂⁻¹ * z₂.1) + s₂ * (t₂⁻¹ * z₂.2.1) + s₃ * (t₂⁻¹ * z₂.2.2)
          = t₂⁻¹ * ℓ z₂ := by dsimp [ℓ]; ring
        _ = 1 := inv_mul_cancel₀ ht₂_pos.ne'⟩
  let t : ℝ := a * t₁ + b * t₂
  have ht_pos : 0 < t := by positivity
  let α : ℝ := (a * t₁) / t
  let β : ℝ := (b * t₂) / t
  have hw_mem : α • (t₁⁻¹ • z₁) + β • (t₂⁻¹ • z₂) ∈ Ω₁ :=
    hΩ₁_conv hz₁'_mem hz₂'_mem (div_nonneg (mul_nonneg ha_pos.le ht₁_pos.le) ht_pos.le)
      (div_nonneg (mul_nonneg hb_pos.le ht₂_pos.le) ht_pos.le)
      (by dsimp [α, β, t]; rw [← add_div, div_self ht_pos.ne'])
  have hscaled := smul_mem_quadFormTripleRange A₁ A₂ A₃ ht_pos.le hw_mem.1
  have hcombine : t • (α • (t₁⁻¹ • z₁) + β • (t₂⁻¹ • z₂)) = a • z₁ + b • z₂ := by
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have hc₁ : t * α * t₁⁻¹ = a := by dsimp [α]; field_simp [ht_pos.ne', ht₁_pos.ne']
    have hc₂ : t * β * t₂⁻¹ = b := by dsimp [β]; field_simp [ht_pos.ne', ht₂_pos.ne']
    rw [hc₁, hc₂]
  rwa [hcombine] at hscaled

/-- **Polyak's Convexity Theorem (1998, triple form)**: for symmetric real matrices
`A₁, A₂, A₃ : Matrix n n ℝ` on a finite index type `n` with `3 ≤ Fintype.card n`, if some linear
combination `s₁ • A₁ + s₂ • A₂ + s₃ • A₃` is positive definite, then
`Matrix.quadFormTripleRange A₁ A₂ A₃` is a closed, salient, convex cone in `ℝ × ℝ × ℝ`. -/
theorem convex_quadFormTripleRange_of_posDef [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₁ A₂ A₃ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) (hA₃ : A₃.IsSymm)
    {s₁ s₂ s₃ : ℝ} (hPD : (s₁ • A₁ + s₂ • A₂ + s₃ • A₃).PosDef) :
    Convex ℝ (quadFormTripleRange A₁ A₂ A₃) := by
  classical
  obtain ⟨R, R_inv, hRRinv, -, hRSR⟩ := exists_congruence_eq_one_of_posDef hPD
  let B₁ : Matrix n n ℝ := Rᵀ * A₁ * R
  let B₂ : Matrix n n ℝ := Rᵀ * A₂ * R
  let B₃ : Matrix n n ℝ := Rᵀ * A₃ * R
  have hB₁ : B₁.IsSymm := isSymm_transpose_mul_mul hA₁ R
  have hB₂ : B₂.IsSymm := isSymm_transpose_mul_mul hA₂ R
  have hB₃ : B₃.IsSymm := isSymm_transpose_mul_mul hA₃ R
  have hcomb : s₁ • B₁ + s₂ • B₂ + s₃ • B₃ = 1 := by
    calc s₁ • B₁ + s₂ • B₂ + s₃ • B₃
        = Rᵀ * (s₁ • A₁ + s₂ • A₂ + s₃ • A₃) * R := by
            simp only [B₁, B₂, B₃, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
              Matrix.smul_mul]
      _ = 1 := hRSR
  have heq_range : quadFormTripleRange A₁ A₂ A₃ = quadFormTripleRange B₁ B₂ B₃ := by
    ext y; simp only [mem_quadFormTripleRange_iff]; constructor
    · rintro ⟨x, rfl⟩
      refine ⟨R_inv *ᵥ x, ?_⟩
      have hRx : R *ᵥ (R_inv *ᵥ x) = x := by rw [mulVec_mulVec, hRRinv, one_mulVec]
      simp only [B₁, B₂, B₃, ← transpose_mulVec_dotProduct_mulVec, hRx]
    · rintro ⟨y₀, rfl⟩
      exact ⟨R *ᵥ y₀, by simp only [B₁, B₂, B₃, transpose_mulVec_dotProduct_mulVec]⟩
  rw [heq_range]
  have hne0 : s₁ ≠ 0 ∨ s₂ ≠ 0 ∨ s₃ ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨rfl, rfl, rfl⟩
    simp only [zero_smul, add_zero] at hcomb
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card n)
    have h01 := congrArg (fun M : Matrix n n ℝ ↦ M i₀ i₀) hcomb
    simp at h01
  rcases hne0 with hs₁ | hs₂ | hs₃
  · have hcomb' : s₃ • B₃ + s₂ • B₂ + s₁ • B₁ = 1 := by
      rw [add_comm (s₃ • B₃) (s₂ • B₂), add_comm, ← add_assoc, hcomb]
    have hconv' :=
      convex_quadFormTripleRange_of_linear_comb_eq_one hn (A₃ := B₁) hB₃ hB₂ hs₁ hcomb'
    let swap₁₃ : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
      ⟨⟨fun p ↦ (p.2.2, p.2.1, p.1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hpre : quadFormTripleRange B₁ B₂ B₃ = swap₁₃ ⁻¹' quadFormTripleRange B₃ B₂ B₁ := by
      ext ⟨p1, p2, p3⟩
      simp only [Set.mem_preimage, mem_quadFormTripleRange_iff, swap₁₃, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.mk.injEq]
      exact ⟨fun ⟨x, h1, h2, h3⟩ ↦ ⟨x, h3, h2, h1⟩, fun ⟨x, h3, h2, h1⟩ ↦ ⟨x, h1, h2, h3⟩⟩
    exact hpre ▸ hconv'.linear_preimage swap₁₃
  · have hcomb' : s₁ • B₁ + s₃ • B₃ + s₂ • B₂ = 1 := by
      rw [add_assoc, add_comm (s₃ • B₃) (s₂ • B₂), ← add_assoc, hcomb]
    have hconv' :=
      convex_quadFormTripleRange_of_linear_comb_eq_one hn (A₃ := B₂) hB₁ hB₃ hs₂ hcomb'
    let swap₂₃ : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
      ⟨⟨fun p ↦ (p.1, p.2.2, p.2.1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hpre : quadFormTripleRange B₁ B₂ B₃ = swap₂₃ ⁻¹' quadFormTripleRange B₁ B₃ B₂ := by
      ext ⟨p1, p2, p3⟩
      simp only [Set.mem_preimage, mem_quadFormTripleRange_iff, swap₂₃, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.mk.injEq]
      exact ⟨fun ⟨x, h1, h2, h3⟩ ↦ ⟨x, h1, h3, h2⟩, fun ⟨x, h1, h3, h2⟩ ↦ ⟨x, h1, h2, h3⟩⟩
    exact hpre ▸ hconv'.linear_preimage swap₂₃
  · exact convex_quadFormTripleRange_of_linear_comb_eq_one hn hB₁ hB₂ hs₃ hcomb

/-- **Salience of `Matrix.quadFormFamilyRange`** for a three-matrix family
`B : Fin 3 → Matrix n n ℝ` possessing a positive definite linear combination `∑ j, s j • B j`. -/
theorem salient_quadFormFamilyRange_fin_three_of_posDef [Fintype n]
    {B : Fin 3 → Matrix n n ℝ} {s : Fin 3 → ℝ} (hPD : (∑ j, s j • B j).PosDef)
    {y : Fin 3 → ℝ} (hy : y ∈ quadFormFamilyRange B) (hny : -y ∈ quadFormFamilyRange B) :
    y = 0 := by
  have hPD' : (s 0 • B 0 + s 1 • B 1 + s 2 • B 2).PosDef := by
    simpa [Fin.sum_univ_three, add_assoc] using hPD
  rw [mem_quadFormFamilyRange_fin_three_iff] at hy
  have hny' : -(y 0, y 1, y 2) ∈ quadFormTripleRange (B 0) (B 1) (B 2) := by
    simpa using (mem_quadFormFamilyRange_fin_three_iff (B := B) (z := -y)).mp hny
  have h0 := salient_quadFormTripleRange_of_posDef hPD' hy hny'
  ext i; fin_cases i <;> simp_all [Prod.ext_iff]

/-- **Closedness of `Matrix.quadFormFamilyRange`** for a three-matrix family
`B : Fin 3 → Matrix n n ℝ` possessing a positive definite linear combination `∑ j, s j • B j`. -/
theorem isClosed_quadFormFamilyRange_fin_three_of_posDef [Fintype n]
    (B : Fin 3 → Matrix n n ℝ) {s : Fin 3 → ℝ} (hPD : (∑ j, s j • B j).PosDef) :
    IsClosed (quadFormFamilyRange B) := by
  have hPD' : (s 0 • B 0 + s 1 • B 1 + s 2 • B 2).PosDef := by
    simpa [Fin.sum_univ_three, add_assoc] using hPD
  rw [quadFormFamilyRange_fin_three_eq_preimage_quadFormTripleRange]
  exact (isClosed_quadFormTripleRange_of_posDef (B 0) (B 1) (B 2) hPD').preimage
    (by fun_prop : Continuous fun z : Fin 3 → ℝ ↦ (z 0, z 1, z 2))

/-- **Polyak's Convexity Theorem (1998, `Fin 3` family form)**: for a three-matrix family
`B : Fin 3 → Matrix n n ℝ` of real symmetric matrices with `3 ≤ Fintype.card n` and a positive
definite linear combination `∑ j, s j • B j`, `Matrix.quadFormFamilyRange B` is convex in
`Fin 3 → ℝ`. -/
theorem convex_quadFormFamilyRange_fin_three_of_posDef [Fintype n] (hn : 3 ≤ Fintype.card n)
    {B : Fin 3 → Matrix n n ℝ} (hB : ∀ j, (B j).IsSymm) {s : Fin 3 → ℝ}
    (hPD : (∑ j, s j • B j).PosDef) :
    Convex ℝ (quadFormFamilyRange B) := by
  have hPD' : (s 0 • B 0 + s 1 • B 1 + s 2 • B 2).PosDef := by
    simpa [Fin.sum_univ_three, add_assoc] using hPD
  rw [quadFormFamilyRange_fin_three_eq_preimage_quadFormTripleRange]
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    ⟨⟨fun z ↦ (z 0, z 1, z 2), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  exact (convex_quadFormTripleRange_of_posDef hn (hB 0) (hB 1) (hB 2) hPD').linear_preimage L

end Polyak

/-! ### Sharpness Counterexamples on `Fin 2` and Non-Degenerate Witness on `Fin 3` -/

section Witnesses

private lemma quad_fin_two_diag_sub (x : Fin 2 → ℝ) :
    x ⬝ᵥ (Matrix.diagonal ![1, -1]) *ᵥ x = x 0 ^ 2 - x 1 ^ 2 := by
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]; ring

private lemma quad_fin_two_offdiag (x : Fin 2 → ℝ) :
    x ⬝ᵥ (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) *ᵥ x = 2 * x 0 * x 1 := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]; ring

/-- **Sharpness of dimension `≥ 3` in Brickman's theorem (`Fin 2` counterexample)**: for
`A₁ = diagonal ![1, -1]` and `A₂ = Matrix.of fun i j ↦ if i = j then 0 else 1`, the unit-sphere
joint range `unitSphereQuadPairRange A₁ A₂` is the unit circle `{u² + v² = 1}`, which contains
`(1, 0)` and `(-1, 0)` but not their midpoint `(0, 0)`, hence is not convex. -/
theorem exists_not_convex_unitSphereQuadPairRange_fin_two :
    ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ,
      A₁.IsSymm ∧ A₂.IsSymm ∧ ¬ Convex ℝ (unitSphereQuadPairRange A₁ A₂) := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hA₁ : A₁.IsSymm := isSymm_diagonal _
  have hA₂ : A₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  refine ⟨A₁, A₂, hA₁, hA₂, fun hconv ↦ ?_⟩
  have hm₁ : (1, 0) ∈ unitSphereQuadPairRange A₁ A₂ := by
    refine ⟨![1, 0], by simp [dotProduct, Fin.sum_univ_two], Prod.ext ?_ ?_⟩
    · dsimp [A₁]; rw [quad_fin_two_diag_sub]; norm_num
    · dsimp [A₂]; rw [quad_fin_two_offdiag]; norm_num
  have hm₂ : (-1, 0) ∈ unitSphereQuadPairRange A₁ A₂ := by
    refine ⟨![0, 1], by simp [dotProduct, Fin.sum_univ_two], Prod.ext ?_ ?_⟩
    · dsimp [A₁]; rw [quad_fin_two_diag_sub]; norm_num
    · dsimp [A₂]; rw [quad_fin_two_offdiag]; norm_num
  have hmid : (0, 0) ∈ unitSphereQuadPairRange A₁ A₂ := by
    have h := hconv hm₁ hm₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have heq : (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((-1 : ℝ), (0 : ℝ)) = (0, 0) := by
      ext <;> norm_num
    rwa [heq] at h
  obtain ⟨x, hx_unit, hx_eq⟩ := hmid
  have hx1 : x 0 ^ 2 - x 1 ^ 2 = 0 := by
    have h1 := congrArg Prod.fst hx_eq
    dsimp [A₁] at h1; rwa [quad_fin_two_diag_sub] at h1
  have hx2 : 2 * x 0 * x 1 = 0 := by
    have h2 := congrArg Prod.snd hx_eq
    dsimp [A₂] at h2; rwa [quad_fin_two_offdiag] at h2
  have hdot : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using hx_unit
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- **Sharpness of dimension `≥ 3` in Polyak's theorem (`Fin 2` counterexample)**: with
`A₁ = diagonal ![1, -1]`, `A₂ = Matrix.of fun i j ↦ if i = j then 0 else 1`, and `A₃ = 1`
(so `(0 • A₁ + 0 • A₂ + 1 • A₃).PosDef`), `quadFormTripleRange A₁ A₂ A₃` contains `(1, 0, 1)` and
`(-1, 0, 1)` but not their midpoint `(0, 0, 1)`, hence is not convex. -/
theorem exists_posDef_not_convex_quadFormTripleRange_fin_two :
    ∃ A₁ A₂ A₃ : Matrix (Fin 2) (Fin 2) ℝ,
      A₁.IsSymm ∧ A₂.IsSymm ∧ A₃.IsSymm ∧
      (∃ s₁ s₂ s₃ : ℝ, (s₁ • A₁ + s₂ • A₂ + s₃ • A₃).PosDef) ∧
      ¬ Convex ℝ (quadFormTripleRange A₁ A₂ A₃) := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let A₃ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA₁ : A₁.IsSymm := isSymm_diagonal _
  have hA₂ : A₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have hPD : ((0 : ℝ) • A₁ + (0 : ℝ) • A₂ + (1 : ℝ) • A₃).PosDef := by
    simpa [A₃] using PosDef.one
  refine ⟨A₁, A₂, A₃, hA₁, hA₂, isSymm_one, ⟨0, 0, 1, hPD⟩, fun hconv ↦ ?_⟩
  have hm₁ : (1, 0, 1) ∈ quadFormTripleRange A₁ A₂ A₃ := ⟨![1, 0], by
    dsimp [A₁, A₂, A₃]
    rw [quad_fin_two_diag_sub, quad_fin_two_offdiag]; simp [dotProduct, Fin.sum_univ_two]⟩
  have hm₂ : (-1, 0, 1) ∈ quadFormTripleRange A₁ A₂ A₃ := ⟨![0, 1], by
    dsimp [A₁, A₂, A₃]
    rw [quad_fin_two_diag_sub, quad_fin_two_offdiag]; simp [dotProduct, Fin.sum_univ_two]⟩
  have hmid : (0, 0, 1) ∈ quadFormTripleRange A₁ A₂ A₃ := by
    have h := hconv hm₁ hm₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have heq : (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ), (1 : ℝ)) +
        (1 / 2 : ℝ) • ((-1 : ℝ), (0 : ℝ), (1 : ℝ)) = (0, 0, 1) := by
      ext <;> norm_num
    rwa [heq] at h
  obtain ⟨x, hx_eq⟩ := hmid
  have hx1 : x 0 ^ 2 - x 1 ^ 2 = 0 := by
    have h1 := congrArg Prod.fst hx_eq
    dsimp [A₁] at h1; rwa [quad_fin_two_diag_sub] at h1
  have hx2 : 2 * x 0 * x 1 = 0 := by
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hx_eq
    dsimp [A₂] at h2; rwa [quad_fin_two_offdiag] at h2
  have hx3 : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    simpa [A₃, dotProduct, Fin.sum_univ_two, sq] using
      congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hx_eq
  nlinarith

/-- **Non-degenerate `Fin 3` Polyak witness**: three linearly independent symmetric `3 × 3` matrices
(two indefinite, one positive definite) satisfying the positive-definite combination hypothesis,
whose joint quadratic range is convex, closed, and salient. -/
theorem exists_posDef_quadFormTripleRange_witness_fin_three :
    ∃ A₁ A₂ A₃ : Matrix (Fin 3) (Fin 3) ℝ,
      LinearIndependent ℝ ![A₁, A₂, A₃] ∧
      A₁.IsSymm ∧ A₂.IsSymm ∧ A₃.IsSymm ∧
      (∃ s₁ s₂ s₃ : ℝ, (s₁ • A₁ + s₂ • A₂ + s₃ • A₃).PosDef) ∧
      Convex ℝ (quadFormTripleRange A₁ A₂ A₃) ∧
      IsClosed (quadFormTripleRange A₁ A₂ A₃) ∧
      (∀ y ∈ quadFormTripleRange A₁ A₂ A₃, -y ∈ quadFormTripleRange A₁ A₂ A₃ → y = 0) := by
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 0]
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  let A₃ : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hA₁ : A₁.IsSymm := isSymm_diagonal _
  have hA₂ : A₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have hA₃ : A₃.IsSymm := isSymm_one
  have hLI : LinearIndependent ℝ ![A₁, A₂, A₃] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc22 := congrFun (congrFun hc 2) 2
    have hc00 := congrFun (congrFun hc 0) 0
    have hc01 := congrFun (congrFun hc 0) 1
    simp only [Fin.sum_univ_three, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.zero_apply,
      A₁, A₂, A₃, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue] at hc22 hc00 hc01
    norm_num at hc22 hc00 hc01
    intro i; fin_cases i <;> dsimp <;> linarith
  have hPD : ((0 : ℝ) • A₁ + (0 : ℝ) • A₂ + (1 : ℝ) • A₃).PosDef := by
    simpa [A₃] using PosDef.one
  have hn : 3 ≤ Fintype.card (Fin 3) := by simp
  refine ⟨A₁, A₂, A₃, hLI, hA₁, hA₂, hA₃, ⟨0, 0, 1, hPD⟩,
    convex_quadFormTripleRange_of_posDef hn hA₁ hA₂ hA₃ hPD,
    isClosed_quadFormTripleRange_of_posDef A₁ A₂ A₃ hPD,
    fun y hy hny ↦ salient_quadFormTripleRange_of_posDef hPD hy hny⟩

end Witnesses

end Matrix
