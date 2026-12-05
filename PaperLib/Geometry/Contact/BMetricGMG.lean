module

public import PaperLib.Geometry.Contact.BMetric

/-!
# Ganchev–Mihova–Gribachev 11-Class Orthogonal Decomposition

Basis-free formalization of the Ganchev–Mihova–Gribachev (1993) classification of almost contact
B-metric manifolds `(M, φ, ξ, η, g)` into 11 basic classes `𝓕₁, …, 𝓕₁₁` (indexed by `k : Fin 11`,
with `k = 0` for `𝓕₁`, `k = 3` for `𝓕₄`, `k = 4` for `𝓕₅`, `k = 9` for `𝓕₁₀`, and `k = 10` for
`𝓕₁₁`), formulated directly on `TauCeti.Manifold.AlmostContactBMetricStructure` without proxy
structures.

## Main declarations

- **GMG 11-component projectors (`TauCeti.Manifold.AlmostContactBMetricStructure`)**:
  `gmgComponent`, evaluation lemmas `gmgComponent_zero`–`gmgComponent_ten`,
  `gmgComponent_comm_right`, `sum_gmgComponent_eq_tensorF`, `gmgComponent_ξ_left`,
  `gmgComponent_horiz_right`, `gmgComponent_horiz_left`, `gmgComponent_horiz`,
  `gmgComponent_of_isCosymplectic`.
- **GMG class predicates**:
  `IsInGMGClassSet`, `IsGMGBasicClass`, `IsF4`, `IsF5`, `IsF10`, `IsF11`,
  `isInGMGClassSet_def`, `isInGMGClassSet_iff`, `isGMGBasicClass_def`, `isGMGBasicClass_iff`,
  `IsInGMGClassSet.mono`, `IsInGMGClassSet.inter`, `IsInGMGClassSet.tensorF_eq_sum`,
  `IsGMGBasicClass.tensorF_eq`, `isInGMGClassSet_univ`.
- **Exact characterizations of `𝓕₀`, `𝓕₄`, `𝓕₅`, `𝓕₁₀`, `𝓕₁₁`, and direct sums**:
  `isCosymplectic_iff_isInGMGClassSet_empty`,
  `gmgComponent_ten_eq_zero_iff_leeFormOmega_eq_zero`,
  `isInGMGClassSet_erase_ten_iff`, `gmgComponent_nine_and_ten_eq_zero_iff`,
  `isInGMGClassSet_erase_ten_erase_nine_iff`,
  `isF4_iff_isGMGBasicClass_three`, `isF4_iff_covDerivPhi`, `isF4_of_covDerivPhi_eq`,
  `isF5_iff_isGMGBasicClass_four`, `isF5_iff_covDerivPhi`, `isF5_of_covDerivPhi_eq`,
  `cov_ξ_of_isF4`, `cov_ξ_of_isF5`, `isF10_iff_isGMGBasicClass_nine`,
  `isF11_iff_isGMGBasicClass_ten`.
- **Torse-forming `ξ` class restriction**:
  `leeFormOmega_eq_zero_of_torseForming`, `leeFormTheta_ξ_eq_zero_of_torseForming`,
  `leeFormThetaStar_ξ_of_torseForming`, `gmgComponent_eq_zero_of_torseForming`,
  `isInGMGClassSet_of_torseForming`, `isInGMGClassSet_six_of_torseForming`,
  `eq_four_of_isGMGBasicClass_of_torseForming`.
- **Nontrivial Lie-group witnesses on `SemidirectProdR`**:
  `isInGMGClassSet_empty_semidirectBMetric3_zero`,
  `not_isInGMGClassSet_empty_semidirectBMetric3_id`,
  `isF5_semidirectBMetric3_id`, `isGMGBasicClass_four_semidirectBMetric3_id`,
  `leeFormThetaStar_ξ_semidirectBMetric3_id`, `not_isF4_semidirectBMetric3_id`,
  `not_isGMGBasicClass_three_semidirectBMetric3_id`, `not_isF11_semidirectBMetric3_id`.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.AlmostContactBMetricStructure

section Components
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-! ### 1. GMG 11-Component Projectors -/

private def gmg0 (x : M) (u v w : TangentSpace I x) : ℝ :=
  (1 / (2 * (S.halfDim : ℝ))) *
    (S.metric x (S.φ x u) (S.φ x v) * S.leeFormTheta x (S.φ x (S.φ x w)) +
      S.metric x (S.φ x u) (S.φ x w) * S.leeFormTheta x (S.φ x (S.φ x v)) +
      S.metric x u (S.φ x v) * S.leeFormTheta x (S.φ x w) +
      S.metric x u (S.φ x w) * S.leeFormTheta x (S.φ x v))

private def gmg2 (x : M) (u v w : TangentSpace I x) : ℝ :=
  let fh := fun a b c ↦ S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c)
  (1 / 4 : ℝ) *
    (2 * fh u v w - fh v w u - fh w u v -
      fh (S.φ x v) (S.φ x w) u - fh (S.φ x w) u (S.φ x v))

private def gmg3 (x : M) (u v w : TangentSpace I x) : ℝ :=
  -(S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
    (S.metric x (S.φ x u) (S.φ x v) * S.η x w + S.metric x (S.φ x u) (S.φ x w) * S.η x v)

private def gmg4 (x : M) (u v w : TangentSpace I x) : ℝ :=
  -(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
    (S.metric x u (S.φ x v) * S.η x w + S.metric x u (S.φ x w) * S.η x v)

/-- The `k`-th Ganchev–Mihova–Gribachev component `F_{k+1}(u, v, w)` (`k : Fin 11`) of the
fundamental `(0, 3)`-tensor `F` at `x : M`. -/
def gmgComponent (k : Fin 11) (x : M) (u v w : TangentSpace I x) : ℝ :=
  let B := fun a b ↦ S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x)
  match k with
  | ⟨0, _⟩ => S.gmg0 x u v w
  | ⟨1, _⟩ =>
    S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) -
      S.gmg0 x u v w - S.gmg2 x u v w
  | ⟨2, _⟩ => S.gmg2 x u v w
  | ⟨3, _⟩ => S.gmg3 x u v w
  | ⟨4, _⟩ => S.gmg4 x u v w
  | ⟨5, _⟩ =>
    (1 / 4 : ℝ) *
      ((B u v + B v u - B (S.φ x u) (S.φ x v) - B (S.φ x v) (S.φ x u)) * S.η x w +
        (B u w + B w u - B (S.φ x u) (S.φ x w) - B (S.φ x w) (S.φ x u)) * S.η x v) -
      S.gmg3 x u v w - S.gmg4 x u v w
  | ⟨6, _⟩ =>
    (1 / 4 : ℝ) *
      ((B u v - B v u - B (S.φ x u) (S.φ x v) + B (S.φ x v) (S.φ x u)) * S.η x w +
        (B u w - B w u - B (S.φ x u) (S.φ x w) + B (S.φ x w) (S.φ x u)) * S.η x v)
  | ⟨7, _⟩ =>
    (1 / 4 : ℝ) *
      ((B u v + B v u + B (S.φ x u) (S.φ x v) + B (S.φ x v) (S.φ x u)) * S.η x w +
        (B u w + B w u + B (S.φ x u) (S.φ x w) + B (S.φ x w) (S.φ x u)) * S.η x v)
  | ⟨8, _⟩ =>
    (1 / 4 : ℝ) *
      ((B u v - B v u + B (S.φ x u) (S.φ x v) - B (S.φ x v) (S.φ x u)) * S.η x w +
        (B u w - B w u + B (S.φ x u) (S.φ x w) - B (S.φ x w) (S.φ x u)) * S.η x v)
  | ⟨9, _⟩ => S.η x u * S.tensorF x (S.ξ x) (S.horizProj x v) (S.horizProj x w)
  | ⟨10, _⟩ => S.η x u * (S.η x v * S.leeFormOmega x w + S.η x w * S.leeFormOmega x v)

theorem gmgComponent_zero (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 0 x u v w =
      (1 / (2 * (S.halfDim : ℝ))) *
        (S.metric x (S.φ x u) (S.φ x v) * S.leeFormTheta x (S.φ x (S.φ x w)) +
          S.metric x (S.φ x u) (S.φ x w) * S.leeFormTheta x (S.φ x (S.φ x v)) +
          S.metric x u (S.φ x v) * S.leeFormTheta x (S.φ x w) +
          S.metric x u (S.φ x w) * S.leeFormTheta x (S.φ x v)) := by rfl

theorem gmgComponent_one (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 1 x u v w =
      S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) -
        S.gmgComponent 0 x u v w - S.gmgComponent 2 x u v w := by rfl

theorem gmgComponent_two (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 2 x u v w =
      (1 / 4 : ℝ) *
        (2 * S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) -
          S.tensorF x (S.horizProj x v) (S.horizProj x w) (S.horizProj x u) -
          S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.horizProj x v) -
          S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x w)) (S.horizProj x u) -
          S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x u) (S.horizProj x (S.φ x v))) := by
  rfl

theorem gmgComponent_three (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 3 x u v w =
      -(S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
        (S.metric x (S.φ x u) (S.φ x v) * S.η x w +
          S.metric x (S.φ x u) (S.φ x w) * S.η x v) := by rfl

theorem gmgComponent_four (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 4 x u v w =
      -(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
        (S.metric x u (S.φ x v) * S.η x w + S.metric x u (S.φ x w) * S.η x v) := by rfl

theorem gmgComponent_five (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 5 x u v w =
      (1 / 4 : ℝ) *
        ((S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) +
            S.tensorF x (S.horizProj x v) (S.horizProj x u) (S.ξ x) -
            S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x v)) (S.ξ x) -
            S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x u)) (S.ξ x)) * S.η x w +
          (S.tensorF x (S.horizProj x u) (S.horizProj x w) (S.ξ x) +
            S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.ξ x) -
            S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x w)) (S.ξ x) -
            S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x (S.φ x u)) (S.ξ x)) * S.η x v) -
        S.gmgComponent 3 x u v w - S.gmgComponent 4 x u v w := by rfl

theorem gmgComponent_six (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 6 x u v w =
      (1 / 4 : ℝ) *
        ((S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) -
            S.tensorF x (S.horizProj x v) (S.horizProj x u) (S.ξ x) -
            S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x v)) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x u)) (S.ξ x)) * S.η x w +
          (S.tensorF x (S.horizProj x u) (S.horizProj x w) (S.ξ x) -
            S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.ξ x) -
            S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x w)) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x (S.φ x u)) (S.ξ x)) * S.η x v) :=
  by rfl

theorem gmgComponent_seven (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 7 x u v w =
      (1 / 4 : ℝ) *
        ((S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) +
            S.tensorF x (S.horizProj x v) (S.horizProj x u) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x v)) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x u)) (S.ξ x)) * S.η x w +
          (S.tensorF x (S.horizProj x u) (S.horizProj x w) (S.ξ x) +
            S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x w)) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x (S.φ x u)) (S.ξ x)) * S.η x v) :=
  by rfl

theorem gmgComponent_eight (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 8 x u v w =
      (1 / 4 : ℝ) *
        ((S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) -
            S.tensorF x (S.horizProj x v) (S.horizProj x u) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x v)) (S.ξ x) -
            S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x u)) (S.ξ x)) * S.η x w +
          (S.tensorF x (S.horizProj x u) (S.horizProj x w) (S.ξ x) -
            S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x w)) (S.ξ x) -
            S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x (S.φ x u)) (S.ξ x)) * S.η x v) :=
  by rfl

theorem gmgComponent_nine (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 9 x u v w =
      S.η x u * S.tensorF x (S.ξ x) (S.horizProj x v) (S.horizProj x w) := by rfl

theorem gmgComponent_ten (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 10 x u v w =
      S.η x u * (S.η x v * S.leeFormOmega x w + S.η x w * S.leeFormOmega x v) := by rfl

private theorem gmgComponent_two_comm_right (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 2 x u v w = S.gmgComponent 2 x u w v := by
  rw [gmgComponent_two, gmgComponent_two,
    S.tensorF_comm_right x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w),
    S.tensorF_comm_right x (S.horizProj x v) (S.horizProj x w) (S.horizProj x u),
    S.tensorF_comm_right x (S.horizProj x w) (S.horizProj x u) (S.horizProj x v),
    S.tensorF_comm_right x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x w)) (S.horizProj x u),
    S.tensorF_comm_right x (S.horizProj x (S.φ x w)) (S.horizProj x u) (S.horizProj x (S.φ x v))]
  ring

/-- Every GMG component `F_{k+1}` is symmetric in its last two tangent slots. -/
theorem gmgComponent_comm_right (k : Fin 11) (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent k x u v w = S.gmgComponent k x u w v := by
  fin_cases k
  · change S.gmgComponent 0 x u v w = S.gmgComponent 0 x u w v
    rw [gmgComponent_zero, gmgComponent_zero]; ring
  · change S.gmgComponent 1 x u v w = S.gmgComponent 1 x u w v
    rw [gmgComponent_one, gmgComponent_one, S.tensorF_comm_right, S.gmgComponent_two_comm_right,
      gmgComponent_zero, gmgComponent_zero]; ring
  · exact S.gmgComponent_two_comm_right x u v w
  · change S.gmgComponent 3 x u v w = S.gmgComponent 3 x u w v
    rw [gmgComponent_three, gmgComponent_three]; ring
  · change S.gmgComponent 4 x u v w = S.gmgComponent 4 x u w v
    rw [gmgComponent_four, gmgComponent_four]; ring
  · change S.gmgComponent 5 x u v w = S.gmgComponent 5 x u w v
    rw [gmgComponent_five, gmgComponent_five, gmgComponent_three, gmgComponent_three,
      gmgComponent_four, gmgComponent_four]; ring
  · change S.gmgComponent 6 x u v w = S.gmgComponent 6 x u w v
    rw [gmgComponent_six, gmgComponent_six]; ring
  · change S.gmgComponent 7 x u v w = S.gmgComponent 7 x u w v
    rw [gmgComponent_seven, gmgComponent_seven]; ring
  · change S.gmgComponent 8 x u v w = S.gmgComponent 8 x u w v
    rw [gmgComponent_eight, gmgComponent_eight]; ring
  · change S.gmgComponent 9 x u v w = S.gmgComponent 9 x u w v
    rw [gmgComponent_nine, gmgComponent_nine, S.tensorF_comm_right]
  · change S.gmgComponent 10 x u v w = S.gmgComponent 10 x u w v
    rw [gmgComponent_ten, gmgComponent_ten]; ring

/-- **GMG 11-component decomposition**: `F(u, v, w) = ∑ k : Fin 11, F_{k+1}(u, v, w)` holds
unconditionally on every almost contact B-metric manifold. -/
theorem sum_gmgComponent_eq_tensorF (x : M) (u v w : TangentSpace I x) :
    ∑ k : Fin 11, S.gmgComponent k x u v w = S.tensorF x u v w := by
  have hsum : ∑ k : Fin 11, S.gmgComponent k x u v w =
      S.gmgComponent 0 x u v w + S.gmgComponent 1 x u v w + S.gmgComponent 2 x u v w +
      S.gmgComponent 3 x u v w + S.gmgComponent 4 x u v w + S.gmgComponent 5 x u v w +
      S.gmgComponent 6 x u v w + S.gmgComponent 7 x u v w + S.gmgComponent 8 x u v w +
      S.gmgComponent 9 x u v w + S.gmgComponent 10 x u v w := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]
    change S.gmgComponent 0 x u v w + (S.gmgComponent 1 x u v w + (S.gmgComponent 2 x u v w +
      (S.gmgComponent 3 x u v w + (S.gmgComponent 4 x u v w + (S.gmgComponent 5 x u v w +
      (S.gmgComponent 6 x u v w + (S.gmgComponent 7 x u v w + (S.gmgComponent 8 x u v w +
      (S.gmgComponent 9 x u v w + S.gmgComponent 10 x u v w))))))))) = _
    ring
  rw [hsum, gmgComponent_one, gmgComponent_five, gmgComponent_six, gmgComponent_seven,
    gmgComponent_eight, gmgComponent_nine, gmgComponent_ten]
  have hωh (z : TangentSpace I x) : S.leeFormOmega x (S.horizProj x z) = S.leeFormOmega x z := by
    rw [S.horizProj_apply, map_sub, map_smul, S.leeFormOmega_ξ, smul_zero, sub_zero]
  conv_rhs =>
    rw [← S.horizProj_add_smul_ξ x u, ← S.horizProj_add_smul_ξ x v, ← S.horizProj_add_smul_ξ x w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    S.tensorF_ξ_ξ, mul_zero, add_zero]
  rw [S.tensorF_comm_right x (S.horizProj x u) (S.ξ x) (S.horizProj x w),
    S.tensorF_comm_right x (S.ξ x) (S.horizProj x v) (S.ξ x),
    ← S.leeFormOmega_apply x (S.horizProj x v), ← S.leeFormOmega_apply x (S.horizProj x w),
    hωh v, hωh w]
  ring

/-- The first nine GMG components (`k ≤ 8`, i.e. `𝓕₁, …, 𝓕₉`) vanish when the first argument
is `ξ`. -/
theorem gmgComponent_ξ_left {k : Fin 11} (hk : k ≤ 8) (x : M) (v w : TangentSpace I x) :
    S.gmgComponent k x (S.ξ x) v w = 0 := by
  have h0 : S.gmgComponent 0 x (S.ξ x) v w = 0 := by simp [gmgComponent_zero]
  have h2 : S.gmgComponent 2 x (S.ξ x) v w = 0 := by simp [gmgComponent_two, S.horizProj_ξ]
  have h3 : S.gmgComponent 3 x (S.ξ x) v w = 0 := by simp [gmgComponent_three]
  have h4 : S.gmgComponent 4 x (S.ξ x) v w = 0 := by simp [gmgComponent_four]
  fin_cases k
  · exact h0
  · change S.gmgComponent 1 x (S.ξ x) v w = 0; rw [gmgComponent_one, h0, h2]; simp [S.horizProj_ξ]
  · exact h2
  · exact h3
  · exact h4
  · change S.gmgComponent 5 x (S.ξ x) v w = 0; rw [gmgComponent_five, h3, h4]; simp [S.horizProj_ξ]
  · change S.gmgComponent 6 x (S.ξ x) v w = 0; rw [gmgComponent_six]; simp [S.horizProj_ξ]
  · change S.gmgComponent 7 x (S.ξ x) v w = 0; rw [gmgComponent_seven]; simp [S.horizProj_ξ]
  · change S.gmgComponent 8 x (S.ξ x) v w = 0; rw [gmgComponent_eight]; simp [S.horizProj_ξ]
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)

/-- Components `𝓕₄, …, 𝓕₉` (`3 ≤ k ≤ 8`) vanish when the last two arguments are horizontal. -/
theorem gmgComponent_horiz_right {k : Fin 11} (hk₁ : 3 ≤ k) (hk₂ : k ≤ 8) (x : M)
    (u v w : TangentSpace I x) :
    S.gmgComponent k x u (S.horizProj x v) (S.horizProj x w) = 0 := by
  have h3 : S.gmgComponent 3 x u (S.horizProj x v) (S.horizProj x w) = 0 := by
    simp [gmgComponent_three]
  have h4 : S.gmgComponent 4 x u (S.horizProj x v) (S.horizProj x w) = 0 := by
    simp [gmgComponent_four]
  fin_cases k
  · exact absurd hk₁ (by decide)
  · exact absurd hk₁ (by decide)
  · exact absurd hk₁ (by decide)
  · exact h3
  · exact h4
  · change S.gmgComponent 5 x u (S.horizProj x v) (S.horizProj x w) = 0
    rw [gmgComponent_five, h3, h4]; simp
  · change S.gmgComponent 6 x u (S.horizProj x v) (S.horizProj x w) = 0; simp [gmgComponent_six]
  · change S.gmgComponent 7 x u (S.horizProj x v) (S.horizProj x w) = 0; simp [gmgComponent_seven]
  · change S.gmgComponent 8 x u (S.horizProj x v) (S.horizProj x w) = 0; simp [gmgComponent_eight]
  · exact absurd hk₂ (by decide)
  · exact absurd hk₂ (by decide)

/-- Components `𝓕₁₀, 𝓕₁₁` (`9 ≤ k`) vanish when the first argument is horizontal. -/
theorem gmgComponent_horiz_left {k : Fin 11} (hk : 9 ≤ k) (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent k x (S.horizProj x u) v w = 0 := by
  fin_cases k
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · change S.gmgComponent 9 x (S.horizProj x u) v w = 0; simp [gmgComponent_nine]
  · change S.gmgComponent 10 x (S.horizProj x u) v w = 0; simp [gmgComponent_ten]

/-- Components `𝓕₄, …, 𝓕₁₁` (`3 ≤ k`) vanish on triples of horizontal tangent vectors. -/
theorem gmgComponent_horiz {k : Fin 11} (hk : 3 ≤ k) (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent k x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) = 0 := by
  by_cases h8 : k ≤ 8
  · exact S.gmgComponent_horiz_right hk h8 x (S.horizProj x u) v w
  · have h9 : 9 ≤ k := by
      have hlt : 8 < k.val := by
        rw [Fin.le_iff_val_le_val] at h8; exact Nat.lt_of_not_ge h8
      rw [Fin.le_iff_val_le_val]; exact hlt
    exact S.gmgComponent_horiz_left h9 x u (S.horizProj x v) (S.horizProj x w)

/-- On any cosymplectic manifold (`F = 0`), every GMG component vanishes. -/
theorem gmgComponent_of_isCosymplectic {S : AlmostContactBMetricStructure I M}
    (h : S.IsCosymplectic) (k : Fin 11) (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent k x u v w = 0 := by
  have hF : ∀ a b c, S.tensorF x a b c = 0 := fun a b c ↦ (isCosymplectic_iff S).mp h x a b c
  have hθ := h.leeFormTheta_eq_zero x
  have hθs := h.leeFormThetaStar_eq_zero x
  have hω := h.leeFormOmega_eq_zero x
  have h0 : S.gmgComponent 0 x u v w = 0 := by simp [gmgComponent_zero, hθ]
  have h2 : S.gmgComponent 2 x u v w = 0 := by simp [gmgComponent_two, hF]
  have h3 : S.gmgComponent 3 x u v w = 0 := by simp [gmgComponent_three, hθ]
  have h4 : S.gmgComponent 4 x u v w = 0 := by simp [gmgComponent_four, hθs]
  fin_cases k
  · exact h0
  · change S.gmgComponent 1 x u v w = 0; simp [gmgComponent_one, hF, h0, h2]
  · exact h2
  · exact h3
  · exact h4
  · change S.gmgComponent 5 x u v w = 0; simp [gmgComponent_five, hF, h3, h4]
  · change S.gmgComponent 6 x u v w = 0; simp [gmgComponent_six, hF]
  · change S.gmgComponent 7 x u v w = 0; simp [gmgComponent_seven, hF]
  · change S.gmgComponent 8 x u v w = 0; simp [gmgComponent_eight, hF]
  · change S.gmgComponent 9 x u v w = 0; simp [gmgComponent_nine, hF]
  · change S.gmgComponent 10 x u v w = 0; simp [gmgComponent_ten, hω]

/-! ### 2. GMG Class Predicates -/

/-- Membership of `S` in the direct-sum GMG class `⨁_{k ∈ J} 𝓕_{k+1}`: every component
`F_{k+1}` with `k ∉ J` vanishes identically. -/
def IsInGMGClassSet (J : Finset (Fin 11)) : Prop :=
  ∀ (k : Fin 11), k ∉ J → ∀ (x : M) (u v w : TangentSpace I x), S.gmgComponent k x u v w = 0

/-- Membership of `S` in the `k`-th basic GMG class `𝓕_{k+1}` (`IsInGMGClassSet {k}`). -/
def IsGMGBasicClass (k : Fin 11) : Prop := S.IsInGMGClassSet {k}

/-- Basic class `𝓕₄`: `F(u, v, w) = -(θ(ξ) / (2n)) (g(φ u, φ v) η(w) + g(φ u, φ w) η(v))`. -/
def IsF4 : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 3 x u v w

/-- Basic class `𝓕₅`: `F(u, v, w) = -(θ^*(ξ) / (2n)) (g(u, φ v) η(w) + g(u, φ w) η(v))`. -/
def IsF5 : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 4 x u v w

/-- Basic class `𝓕₁₀`: `F(u, v, w) = η(u) F(ξ, horizProj v, horizProj w)`. -/
def IsF10 : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 9 x u v w

/-- Basic class `𝓕₁₁`: `F(u, v, w) = η(u) (η(v) ω(w) + η(w) ω(v))`. -/
def IsF11 : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 10 x u v w

theorem isInGMGClassSet_def (J : Finset (Fin 11)) :
    S.IsInGMGClassSet J ↔
      ∀ (k : Fin 11), k ∉ J → ∀ (x : M) (u v w : TangentSpace I x), S.gmgComponent k x u v w = 0 :=
  Iff.rfl

@[simp, grind =] theorem isInGMGClassSet_iff (J : Finset (Fin 11)) :
    S.IsInGMGClassSet J ↔
      ∀ (k : Fin 11), k ∉ J → ∀ (x : M) (u v w : TangentSpace I x), S.gmgComponent k x u v w = 0 :=
  Iff.rfl

theorem isGMGBasicClass_def (k : Fin 11) : S.IsGMGBasicClass k ↔ S.IsInGMGClassSet {k} := Iff.rfl

@[simp, grind =] theorem isGMGBasicClass_iff (k : Fin 11) :
    S.IsGMGBasicClass k ↔
      ∀ (j : Fin 11), j ≠ k → ∀ (x : M) (u v w : TangentSpace I x), S.gmgComponent j x u v w = 0 :=
  by simp [isGMGBasicClass_def]

theorem isF4_def :
    S.IsF4 ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 3 x u v w :=
  Iff.rfl

@[simp, grind =] theorem isF4_iff :
    S.IsF4 ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 3 x u v w :=
  Iff.rfl

theorem isF5_def :
    S.IsF5 ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 4 x u v w :=
  Iff.rfl

@[simp, grind =] theorem isF5_iff :
    S.IsF5 ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 4 x u v w :=
  Iff.rfl

theorem isF10_def :
    S.IsF10 ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 9 x u v w :=
  Iff.rfl

@[simp, grind =] theorem isF10_iff :
    S.IsF10 ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 9 x u v w :=
  Iff.rfl

theorem isF11_def :
    S.IsF11 ↔
      ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 10 x u v w :=
  Iff.rfl

@[simp, grind =] theorem isF11_iff :
    S.IsF11 ↔
      ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 10 x u v w :=
  Iff.rfl

theorem IsInGMGClassSet.mono {S : AlmostContactBMetricStructure I M} {J₁ J₂ : Finset (Fin 11)}
    (hsub : J₁ ⊆ J₂) (h : S.IsInGMGClassSet J₁) : S.IsInGMGClassSet J₂ :=
  fun k hk x u v w ↦ h k (fun h1 ↦ hk (hsub h1)) x u v w

theorem IsInGMGClassSet.inter {S : AlmostContactBMetricStructure I M} {J₁ J₂ : Finset (Fin 11)}
    (h₁ : S.IsInGMGClassSet J₁) (h₂ : S.IsInGMGClassSet J₂) : S.IsInGMGClassSet (J₁ ∩ J₂) := by
  intro k hk x u v w
  rw [Finset.mem_inter, not_and_or] at hk
  rcases hk with h1 | h2
  · exact h₁ k h1 x u v w
  · exact h₂ k h2 x u v w

/-- If `S ∈ ⨁_{k ∈ J} 𝓕_{k+1}`, then `F` equals the sum of its components indexed by `J`. -/
theorem IsInGMGClassSet.tensorF_eq_sum {S : AlmostContactBMetricStructure I M}
    {J : Finset (Fin 11)} (h : S.IsInGMGClassSet J) (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = ∑ k ∈ J, S.gmgComponent k x u v w := by
  rw [← S.sum_gmgComponent_eq_tensorF, ← Finset.sum_subset (Finset.subset_univ J)]
  intro k _ hk; exact h k hk x u v w

/-- If `S ∈ 𝓕_{k+1}`, then `F` coincides identically with its `k`-th GMG component. -/
theorem IsGMGBasicClass.tensorF_eq {S : AlmostContactBMetricStructure I M} {k : Fin 11}
    (h : S.IsGMGBasicClass k) (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.gmgComponent k x u v w := by
  simpa using IsInGMGClassSet.tensorF_eq_sum h x u v w

theorem isInGMGClassSet_univ : S.IsInGMGClassSet Finset.univ :=
  fun _ hk ↦ (hk (Finset.mem_univ _)).elim

/-! ### 3. Basis-Free Trace Helpers and Exact Class Characterizations -/

/-- Class `𝓕₀ = IsInGMGClassSet ∅` coincides with cosymplectic manifolds (`F = 0`). -/
theorem isCosymplectic_iff_isInGMGClassSet_empty : S.IsCosymplectic ↔ S.IsInGMGClassSet ∅ :=
  ⟨fun h k _ x u v w ↦ gmgComponent_of_isCosymplectic h k x u v w,
   fun h ↦ (isCosymplectic_iff S).mpr fun x u v w ↦ by simpa using h.tensorF_eq_sum x u v w⟩

/-- Vanishing of `F₁₁` (`k = 10`) is equivalent to vanishing of the Lee form `ω`. -/
theorem gmgComponent_ten_eq_zero_iff_leeFormOmega_eq_zero :
    (∀ (x : M) (u v w : TangentSpace I x), S.gmgComponent 10 x u v w = 0) ↔
      ∀ x : M, S.leeFormOmega x = 0 := by
  refine ⟨fun h x ↦ LinearMap.ext fun z ↦ ?_, fun h x u v w ↦ ?_⟩
  · have h0 := h x (S.ξ x) (S.ξ x) z
    rw [gmgComponent_ten, S.η_ξ, S.leeFormOmega_ξ, mul_zero, add_zero, one_mul, one_mul] at h0
    exact h0
  · rw [gmgComponent_ten, h x]; simp

/-- `S ∈ 𝓕₁ ⊕ ⋯ ⊕ 𝓕₁₀` if and only if `ω = 0`. -/
theorem isInGMGClassSet_erase_ten_iff :
    S.IsInGMGClassSet (Finset.univ.erase 10) ↔ ∀ x : M, S.leeFormOmega x = 0 := by
  rw [← S.gmgComponent_ten_eq_zero_iff_leeFormOmega_eq_zero, isInGMGClassSet_iff]
  refine ⟨fun h x u v w ↦ h 10 (Finset.notMem_erase 10 Finset.univ) x u v w,
    fun h k hk x u v w ↦ ?_⟩
  have hk10 : k = 10 := by
    by_contra hne; exact hk (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
  subst hk10; exact h x u v w

/-- Simultaneous vanishing of `F₁₀` and `F₁₁` is equivalent to `F(ξ, ·, ·) = 0`. -/
theorem gmgComponent_nine_and_ten_eq_zero_iff :
    (∀ (x : M) (u v w : TangentSpace I x),
        S.gmgComponent 9 x u v w = 0 ∧ S.gmgComponent 10 x u v w = 0) ↔
      ∀ (x : M) (v w : TangentSpace I x), S.tensorF x (S.ξ x) v w = 0 := by
  refine ⟨fun h x v w ↦ ?_, fun h x u v w ↦ ?_⟩
  · rw [← S.sum_gmgComponent_eq_tensorF]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    fin_cases k
    · exact S.gmgComponent_ξ_left (by decide) x v w
    · exact S.gmgComponent_ξ_left (by decide) x v w
    · exact S.gmgComponent_ξ_left (by decide) x v w
    · exact S.gmgComponent_ξ_left (by decide) x v w
    · exact S.gmgComponent_ξ_left (by decide) x v w
    · exact S.gmgComponent_ξ_left (by decide) x v w
    · exact S.gmgComponent_ξ_left (by decide) x v w
    · exact S.gmgComponent_ξ_left (by decide) x v w
    · exact S.gmgComponent_ξ_left (by decide) x v w
    · exact (h x (S.ξ x) v w).1
    · exact (h x (S.ξ x) v w).2
  · refine ⟨?_, ?_⟩
    · rw [gmgComponent_nine, h x, mul_zero]
    · rw [gmgComponent_ten, S.leeFormOmega_apply, S.leeFormOmega_apply, h x, h x]; ring

/-- `S ∈ 𝓕₁ ⊕ ⋯ ⊕ 𝓕₉` if and only if `F(ξ, ·, ·) = 0`. -/
theorem isInGMGClassSet_erase_ten_erase_nine_iff :
    S.IsInGMGClassSet ((Finset.univ.erase 10).erase 9) ↔
      ∀ (x : M) (v w : TangentSpace I x), S.tensorF x (S.ξ x) v w = 0 := by
  rw [← S.gmgComponent_nine_and_ten_eq_zero_iff, isInGMGClassSet_iff]
  refine ⟨fun h x u v w ↦
      ⟨h 9 (Finset.notMem_erase 9 _) x u v w,
        h 10 (fun hm ↦ Finset.notMem_erase 10 Finset.univ (Finset.mem_of_mem_erase hm)) x u v w⟩,
    fun h k hk x u v w ↦ ?_⟩
  by_cases h9 : k = 9
  · subst h9; exact (h x u v w).1
  · have h10 : k = 10 := by
      by_contra hne
      exact hk (Finset.mem_erase.mpr ⟨h9, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩⟩)
    subst h10; exact (h x u v w).2

private def gtBilin (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  -(S.metric x).toBilinForm + (S.η x).smulRight (S.η x)

private lemma gtBilin_apply (x : M) (u v : TangentSpace I x) :
    S.gtBilin x u v = S.metric x (S.φ x u) (S.φ x v) := by
  change -(S.metric x u v) + S.η x u * S.η x v = _; rw [S.metric_φ_φ']

private def gφBilin (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (S.metric x).toBilinForm.compRight (S.φ x)

private lemma gφBilin_apply (x : M) (u v : TangentSpace I x) :
    S.gφBilin x u v = S.metric x u (S.φ x v) := by rfl

private theorem metricTrace_gtBilin (x : M) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.gtBilin x) =
      -(2 * (S.halfDim : ℝ)) := by
  have _ : Nonempty M := ⟨x⟩
  have hdim : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
    S.finrank_eq_two_mul_halfDim_add_one
  have htrη : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((S.η x).smulRight (S.η x)) = 1 := (S.isBMetric x).metricTrace_etaMulEta
  rw [gtBilin, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_neg,
    LinearMap.BilinForm.metricTrace_self, htrη, hdim]
  push_cast; ring

private theorem metricTrace_gφBilin (x : M) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.gφBilin x) = 0 := by
  rw [gφBilin, LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
    (S.toAlmostContact x).trace_φ_eq_zero]

private theorem metricTrace_gtBilin_compRight_φ (x : M) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((S.gtBilin x).compRight (S.φ x)) = 0 := by
  have heq : (S.gtBilin x).compRight (S.φ x) = -(S.gφBilin x) := by
    ext u v
    change S.gtBilin x u (S.φ x v) = -(S.gφBilin x u v)
    rw [gtBilin_apply, gφBilin_apply, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
      S.metric_apply_ξ, S.η_φ, mul_zero, add_zero, S.metric_φ_apply]
  rw [heq, LinearMap.BilinForm.metricTrace_neg, S.metricTrace_gφBilin, neg_zero]

private theorem metricTrace_gφBilin_compRight_φ (x : M) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((S.gφBilin x).compRight (S.φ x)) = -(2 * (S.halfDim : ℝ)) := by
  have heq : (S.gφBilin x).compRight (S.φ x) = S.gtBilin x := by
    ext u v
    change S.metric x u (S.φ x (S.φ x v)) = S.gtBilin x u v
    rw [gtBilin_apply, ← S.metric_φ_apply]
  rw [heq, S.metricTrace_gtBilin]

private theorem leeFormThetaStar_eq_metricTrace (x : M) (z : TangentSpace I x)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB : ∀ u v : TangentSpace I x, S.tensorF x u (S.φ x v) z = B u v) :
    S.leeFormThetaStar x z =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) B := by
  rw [S.leeFormThetaStar_def]
  have hbilin : LinearMap.BilinForm.compRight
      (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
      (S.φ x) = B := by ext u v; exact hB u v
  rw [hbilin]

private theorem leeFormTheta_eq_metricTrace (x : M) (z : TangentSpace I x)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB : ∀ u v : TangentSpace I x, S.tensorF x (S.horizProj x u) (S.horizProj x v) z = B u v) :
    S.leeFormTheta x z =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) B := by
  rw [S.leeFormTheta_def]
  have hbilin : LinearMap.BilinForm.comp
      (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
      (S.horizProj x) (S.horizProj x) = B := by ext u v; exact hB u v
  rw [hbilin]

private theorem exists_metric_φ_ne_zero (x : M) (hn : 1 ≤ S.halfDim) :
    ∃ u v : TangentSpace I x, S.η x v = 0 ∧ S.metric x u (S.φ x v) ≠ 0 := by
  have _ : Nonempty M := ⟨x⟩
  have hdim : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
    S.finrank_eq_two_mul_halfDim_add_one
  have hker : 0 < Module.finrank ℝ (LinearMap.ker (S.η x)) := by
    have h := (S.toAlmostContact x).finrank_ker_η
    change Module.finrank ℝ (LinearMap.ker (S.η x)) =
      Module.finrank ℝ (TangentSpace I x) - 1 at h
    omega
  have _ : Nontrivial (LinearMap.ker (S.η x)) := Module.nontrivial_of_finrank_pos (R := ℝ) hker
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  have hvη : S.η x v = 0 := LinearMap.mem_ker.mp hv
  have hφv : S.φ x v ≠ 0 := by
    intro h0
    have h1 := S.φ_apply_φ x v
    rw [h0, map_zero, hvη, zero_smul, add_zero] at h1
    exact hv0 (Subtype.ext (by simpa using congrArg Neg.neg h1.symm))
  by_contra h; push Not at h
  exact hφv ((S.metric.nondegenerate x).2 (S.φ x v) fun u ↦ h u v hvη)

private theorem gmgComponent_zero_one_two_eq_zero (x : M)
    (hfh : ∀ a b c : TangentSpace I x,
      S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c) = 0)
    (hθφ : ∀ z : TangentSpace I x, S.leeFormTheta x (S.φ x z) = 0)
    (u v w : TangentSpace I x) :
    S.gmgComponent 0 x u v w = 0 ∧ S.gmgComponent 1 x u v w = 0 ∧
      S.gmgComponent 2 x u v w = 0 := by
  have h0 : S.gmgComponent 0 x u v w = 0 := by rw [gmgComponent_zero, hθφ, hθφ, hθφ, hθφ]; ring
  have h2 : S.gmgComponent 2 x u v w = 0 := by rw [gmgComponent_two, hfh, hfh, hfh, hfh, hfh]; ring
  exact ⟨h0, by rw [gmgComponent_one, hfh, h0, h2]; ring, h2⟩

private theorem gmgComponent_five_to_eight_of_symm_anti (x : M)
    (hsymm : ∀ a b : TangentSpace I x,
      S.tensorF x (S.horizProj x b) (S.horizProj x a) (S.ξ x) =
        S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x))
    (hφ : ∀ a b : TangentSpace I x,
      S.tensorF x (S.horizProj x (S.φ x a)) (S.horizProj x (S.φ x b)) (S.ξ x) =
        -S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x))
    (u v w : TangentSpace I x) :
    S.gmgComponent 5 x u v w =
      S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) * S.η x w +
        S.tensorF x (S.horizProj x u) (S.horizProj x w) (S.ξ x) * S.η x v -
        S.gmgComponent 3 x u v w - S.gmgComponent 4 x u v w ∧
    S.gmgComponent 6 x u v w = 0 ∧ S.gmgComponent 7 x u v w = 0 ∧
      S.gmgComponent 8 x u v w = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gmgComponent_five, hsymm u v, hsymm u w, hφ u v, hφ v u, hφ u w, hφ w u, hsymm u v,
      hsymm u w]; ring
  · rw [gmgComponent_six, hsymm u v, hsymm u w, hφ u v, hφ v u, hφ u w, hφ w u, hsymm u v,
      hsymm u w]; ring
  · rw [gmgComponent_seven, hsymm u v, hsymm u w, hφ u v, hφ v u, hφ u w, hφ w u, hsymm u v,
      hsymm u w]; ring
  · rw [gmgComponent_eight, hsymm u v, hsymm u w, hφ u v, hφ v u, hφ u w, hφ w u, hsymm u v,
      hsymm u w]; ring

private theorem gmgComponent_five_to_eight_eq_zero_of_B_eq_zero (x : M) (u v w : TangentSpace I x)
    (hB : ∀ a b : TangentSpace I x, S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) = 0)
    (h3 : S.gmgComponent 3 x u v w = 0) (h4 : S.gmgComponent 4 x u v w = 0) :
    S.gmgComponent 5 x u v w = 0 ∧ S.gmgComponent 6 x u v w = 0 ∧
      S.gmgComponent 7 x u v w = 0 ∧ S.gmgComponent 8 x u v w = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gmgComponent_five, h3, h4, hB, hB, hB, hB, hB, hB, hB, hB]; ring
  · rw [gmgComponent_six, hB, hB, hB, hB, hB, hB, hB, hB]; ring
  · rw [gmgComponent_seven, hB, hB, hB, hB, hB, hB, hB, hB]; ring
  · rw [gmgComponent_eight, hB, hB, hB, hB, hB, hB, hB, hB]; ring

/-- On a manifold with `halfDim ≥ 1`, vanishing of `F₄` at `x` forces `θ_x(ξ_x) = 0`. -/
theorem leeFormTheta_ξ_eq_zero_of_gmgComponent_three (hn : 1 ≤ S.halfDim) (x : M)
    (h3 : ∀ u v w : TangentSpace I x, S.gmgComponent 3 x u v w = 0) :
    S.leeFormTheta x (S.ξ x) = 0 := by
  obtain ⟨u, v, hvη, huv⟩ := S.exists_metric_φ_ne_zero x hn
  have h0 := h3 (S.φ x u) v (S.ξ x)
  rw [gmgComponent_three, S.η_ξ, mul_one, hvη, mul_zero, add_zero, S.φ_apply_φ,
    map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_apply, S.η_φ, mul_zero, add_zero] at h0
  have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  rcases mul_eq_zero.mp h0 with hcoef | hval
  · exact (div_eq_zero_iff.mp (neg_eq_zero.mp hcoef)).resolve_right hn0
  · exact absurd (neg_eq_zero.mp hval) huv

/-- On a manifold with `halfDim ≥ 1`, vanishing of `F₅` at `x` forces `θ^*_x(ξ_x) = 0`. -/
theorem leeFormThetaStar_ξ_eq_zero_of_gmgComponent_four (hn : 1 ≤ S.halfDim) (x : M)
    (h4 : ∀ u v w : TangentSpace I x, S.gmgComponent 4 x u v w = 0) :
    S.leeFormThetaStar x (S.ξ x) = 0 := by
  obtain ⟨u, v, hvη, huv⟩ := S.exists_metric_φ_ne_zero x hn
  have h0 := h4 u v (S.ξ x)
  rw [gmgComponent_four, S.η_ξ, mul_one, hvη, mul_zero, add_zero] at h0
  have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  rcases mul_eq_zero.mp h0 with hcoef | hval
  · exact (div_eq_zero_iff.mp (neg_eq_zero.mp hcoef)).resolve_right hn0
  · exact absurd hval huv

/-- If `F(u, v, w) = c(x) (g(φ u, φ v) η(w) + g(φ u, φ w) η(v))` on a manifold with `halfDim ≥ 1`,
then `S ∈ 𝓕₄` (`IsGMGBasicClass 3` and `IsF4`) and `θ_x(ξ_x) = -2 n c(x)`. -/
theorem isGMGBasicClass_three_of_tensorF_eq (hn : 1 ≤ S.halfDim) {c : M → ℝ}
    (hF : ∀ (x : M) (u v w : TangentSpace I x),
      S.tensorF x u v w =
        c x * (S.metric x (S.φ x u) (S.φ x v) * S.η x w +
          S.metric x (S.φ x u) (S.φ x w) * S.η x v)) :
    S.IsGMGBasicClass 3 ∧ ∀ x : M, S.leeFormTheta x (S.ξ x) = -2 * (S.halfDim : ℝ) * c x := by
  have hfh (x : M) (u v w : TangentSpace I x) :
      S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) = 0 := by
    rw [hF, S.η_horizProj, S.η_horizProj]; ring
  have hξ (x : M) (v w : TangentSpace I x) : S.tensorF x (S.ξ x) v w = 0 := by simp [hF]
  have hθ (x : M) (z : TangentSpace I x) :
      S.leeFormTheta x z = -2 * (S.halfDim : ℝ) * c x * S.η x z := by
    rw [S.leeFormTheta_eq_metricTrace x z ((c x * S.η x z) • S.gtBilin x) (fun u v ↦ by
        change _ = (c x * S.η x z) * S.gtBilin x u v
        rw [hF, S.φ_horizProj, S.φ_horizProj, S.η_horizProj, gtBilin_apply]; ring),
      LinearMap.BilinForm.metricTrace_smul, S.metricTrace_gtBilin]; ring
  have hθξ (x : M) : S.leeFormTheta x (S.ξ x) = -2 * (S.halfDim : ℝ) * c x := by
    rw [hθ, S.η_ξ, mul_one]
  have hθsξ (x : M) : S.leeFormThetaStar x (S.ξ x) = 0 := by
    rw [S.leeFormThetaStar_eq_metricTrace x (S.ξ x) (c x • (S.gtBilin x).compRight (S.φ x))
        (fun u v ↦ by
          change _ = c x * S.gtBilin x u (S.φ x v)
          rw [hF, S.η_ξ, S.η_φ, gtBilin_apply]; ring),
      LinearMap.BilinForm.metricTrace_smul, S.metricTrace_gtBilin_compRight_φ, mul_zero]
  have hB (x : M) (u v : TangentSpace I x) :
      S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) =
        c x * S.metric x (S.φ x u) (S.φ x v) := by
    rw [hF, S.φ_horizProj, S.φ_horizProj, S.η_ξ, S.η_horizProj]; ring
  have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  refine ⟨(isGMGBasicClass_iff S 3).mpr fun j hj x u v w ↦ ?_, hθξ⟩
  have h012 := S.gmgComponent_zero_one_two_eq_zero x (hfh x) (fun z ↦ by rw [hθ, S.η_φ, mul_zero])
    u v w
  have h58 := S.gmgComponent_five_to_eight_of_symm_anti x
    (fun a b ↦ by rw [hB, hB, S.metric.apply_comm])
    (fun a b ↦ by rw [hB, hB, S.metric_φ_φ', S.η_φ, zero_mul, add_zero]; ring) u v w
  have h910 := (S.gmgComponent_nine_and_ten_eq_zero_iff.mpr hξ) x u v w
  fin_cases j
  · exact h012.1
  · exact h012.2.1
  · exact h012.2.2
  · exact (hj rfl).elim
  · change S.gmgComponent 4 x u v w = 0; rw [gmgComponent_four, hθsξ]; simp
  · change S.gmgComponent 5 x u v w = 0
    rw [h58.1, hB, hB, gmgComponent_three, gmgComponent_four, hθξ, hθsξ]
    field_simp [hn0]; ring
  · exact h58.2.1
  · exact h58.2.2.1
  · exact h58.2.2.2
  · exact h910.1
  · exact h910.2

/-- Exact equivalence `IsF4 ↔ IsGMGBasicClass 3` when `halfDim ≥ 1`. -/
theorem isF4_iff_isGMGBasicClass_three (hn : 1 ≤ S.halfDim) :
    S.IsF4 ↔ S.IsGMGBasicClass 3 :=
  ⟨fun h ↦ (S.isGMGBasicClass_three_of_tensorF_eq hn (fun x u v w ↦ by
      rw [h x u v w, gmgComponent_three])).1,
   fun h x u v w ↦ h.tensorF_eq x u v w⟩

/-- Covariant-derivative characterization of `𝓕₄`:
`S.IsF4 ↔ ∀ x u v, (∇_u φ) v = -(θ(ξ)/(2n)) (g(φ u, φ v) ξ + η(v) φ² u)`. -/
theorem isF4_iff_covDerivPhi :
    S.IsF4 ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.covDerivPhi x u v =
          -(S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
            (S.metric x (S.φ x u) (S.φ x v) • S.ξ x + S.η x v • S.φ x (S.φ x u)) := by
  refine ⟨fun h x u v ↦ sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_),
    fun h x u v w ↦ ?_⟩
  · change S.metric x (S.covDerivPhi x u v -
        -(S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          (S.metric x (S.φ x u) (S.φ x v) • S.ξ x + S.η x v • S.φ x (S.φ x u))) w = 0
    have hF := h x u v w
    rw [S.tensorF_apply_eq, gmgComponent_three] at hF
    rw [map_sub, sub_apply, hF, map_smul, smul_apply, map_add, add_apply, map_smul, smul_apply,
      map_smul, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, S.metric_ξ_apply,
      S.metric_φ_apply x (S.φ x u) w]
    ring
  · rw [S.tensorF_apply_eq, h x u v, gmgComponent_three, map_smul, smul_apply, map_add, add_apply,
      map_smul, smul_apply, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      S.metric_ξ_apply, S.metric_φ_apply x (S.φ x u) w]
    ring

/-- Any structure satisfying `(∇_u φ) v = c(x) (g(φ u, φ v) ξ + η(v) φ² u)` (in particular,
Sasaki-like with `c = 1`) lies in `𝓕₄` (`IsF4` and `IsGMGBasicClass 3`) with `θ(ξ) = -2n c`. -/
theorem isF4_of_covDerivPhi_eq (hn : 1 ≤ S.halfDim) {c : M → ℝ}
    (h : ∀ (x : M) (u v : TangentSpace I x),
      S.covDerivPhi x u v =
        c x • (S.metric x (S.φ x u) (S.φ x v) • S.ξ x + S.η x v • S.φ x (S.φ x u))) :
    S.IsF4 ∧ S.IsGMGBasicClass 3 ∧
      ∀ x : M, S.leeFormTheta x (S.ξ x) = -2 * (S.halfDim : ℝ) * c x := by
  have hF : ∀ (x : M) (u v w : TangentSpace I x),
      S.tensorF x u v w =
        c x * (S.metric x (S.φ x u) (S.φ x v) * S.η x w +
          S.metric x (S.φ x u) (S.φ x w) * S.η x v) := fun x u v w ↦ by
    rw [S.tensorF_apply_eq, h x u v, map_smul, smul_apply, map_add, add_apply, map_smul,
      smul_apply, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      S.metric_ξ_apply, S.metric_φ_apply x (S.φ x u) w]
    ring
  have ⟨h3, hθ⟩ := S.isGMGBasicClass_three_of_tensorF_eq hn hF
  exact ⟨(S.isF4_iff_isGMGBasicClass_three hn).mpr h3, h3, hθ⟩

/-- If `F(u, v, w) = c(x) (g(u, φ v) η(w) + g(u, φ w) η(v))` on a manifold with `halfDim ≥ 1`,
then `S ∈ 𝓕₅` (`IsGMGBasicClass 4` and `IsF5`) and `θ^*_x(ξ_x) = -2 n c(x)`. -/
theorem isGMGBasicClass_four_of_tensorF_eq (hn : 1 ≤ S.halfDim) {c : M → ℝ}
    (hF : ∀ (x : M) (u v w : TangentSpace I x),
      S.tensorF x u v w =
        c x * (S.metric x u (S.φ x v) * S.η x w + S.metric x u (S.φ x w) * S.η x v)) :
    S.IsGMGBasicClass 4 ∧ ∀ x : M, S.leeFormThetaStar x (S.ξ x) = -2 * (S.halfDim : ℝ) * c x := by
  have hfh (x : M) (u v w : TangentSpace I x) :
      S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) = 0 := by
    rw [hF, S.η_horizProj, S.η_horizProj]; ring
  have hξ (x : M) (v w : TangentSpace I x) : S.tensorF x (S.ξ x) v w = 0 := by
    rw [hF, S.metric_ξ_apply, S.metric_ξ_apply, S.η_φ, S.η_φ]; ring
  have hmh (x : M) (u v : TangentSpace I x) :
      S.metric x (S.horizProj x u) (S.φ x v) = S.metric x u (S.φ x v) := by
    rw [S.horizProj_apply, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      S.metric_ξ_apply, S.η_φ, mul_zero, sub_zero]
  have hθ (x : M) (z : TangentSpace I x) : S.leeFormTheta x z = 0 := by
    rw [S.leeFormTheta_eq_metricTrace x z ((c x * S.η x z) • S.gφBilin x) (fun u v ↦ by
        change _ = (c x * S.η x z) * S.gφBilin x u v
        rw [hF, S.φ_horizProj, S.η_horizProj, hmh, gφBilin_apply]; ring),
      LinearMap.BilinForm.metricTrace_smul, S.metricTrace_gφBilin, mul_zero]
  have hθsξ (x : M) : S.leeFormThetaStar x (S.ξ x) = -2 * (S.halfDim : ℝ) * c x := by
    rw [S.leeFormThetaStar_eq_metricTrace x (S.ξ x) (c x • (S.gφBilin x).compRight (S.φ x))
        (fun u v ↦ by
          change _ = c x * S.gφBilin x u (S.φ x v)
          rw [hF, S.η_ξ, S.η_φ, gφBilin_apply]; ring),
      LinearMap.BilinForm.metricTrace_smul, S.metricTrace_gφBilin_compRight_φ]; ring
  have hB (x : M) (u v : TangentSpace I x) :
      S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) = c x * S.metric x u (S.φ x v) := by
    rw [hF, S.φ_horizProj, S.η_ξ, S.η_horizProj, hmh]; ring
  have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  refine ⟨(isGMGBasicClass_iff S 4).mpr fun j hj x u v w ↦ ?_, hθsξ⟩
  have h012 := S.gmgComponent_zero_one_two_eq_zero x (hfh x) (fun z ↦ hθ x _) u v w
  have h58 := S.gmgComponent_five_to_eight_of_symm_anti x
    (fun a b ↦ by rw [hB, hB, S.metric.apply_comm, S.metric_φ_apply])
    (fun a b ↦ by rw [hB, hB, S.metric_φ_φ', S.η_φ, mul_zero, add_zero]; ring) u v w
  have h910 := (S.gmgComponent_nine_and_ten_eq_zero_iff.mpr hξ) x u v w
  fin_cases j
  · exact h012.1
  · exact h012.2.1
  · exact h012.2.2
  · change S.gmgComponent 3 x u v w = 0; rw [gmgComponent_three, hθ]; simp
  · exact (hj rfl).elim
  · change S.gmgComponent 5 x u v w = 0
    rw [h58.1, hB, hB, gmgComponent_three, gmgComponent_four, hθ, hθsξ]
    field_simp [hn0]; ring
  · exact h58.2.1
  · exact h58.2.2.1
  · exact h58.2.2.2
  · exact h910.1
  · exact h910.2

/-- Exact equivalence `IsF5 ↔ IsGMGBasicClass 4` when `halfDim ≥ 1`. -/
theorem isF5_iff_isGMGBasicClass_four (hn : 1 ≤ S.halfDim) :
    S.IsF5 ↔ S.IsGMGBasicClass 4 :=
  ⟨fun h ↦ (S.isGMGBasicClass_four_of_tensorF_eq hn (fun x u v w ↦ by
      rw [h x u v w, gmgComponent_four])).1,
   fun h x u v w ↦ h.tensorF_eq x u v w⟩

/-- Any structure satisfying `(∇_u φ) v = -f(x) (g(u, φ v) ξ + η(v) φ u)` lies in `𝓕₅` (`IsF5`
and `IsGMGBasicClass 4`) with `θ^*(ξ) = 2n f`. -/
theorem isF5_of_covDerivPhi_eq (hn : 1 ≤ S.halfDim) {f : M → ℝ}
    (h : ∀ (x : M) (u v : TangentSpace I x),
      S.covDerivPhi x u v =
        -f x • (S.metric x u (S.φ x v) • S.ξ x + S.η x v • S.φ x u)) :
    S.IsF5 ∧ S.IsGMGBasicClass 4 ∧
      ∀ x : M, S.leeFormThetaStar x (S.ξ x) = 2 * (S.halfDim : ℝ) * f x := by
  have hF : ∀ (x : M) (u v w : TangentSpace I x),
      S.tensorF x u v w =
        (-f x) * (S.metric x u (S.φ x v) * S.η x w + S.metric x u (S.φ x w) * S.η x v) :=
    fun x u v w ↦ by
      rw [S.tensorF_apply_eq, h x u v, map_smul, smul_apply, map_add, add_apply, map_smul,
        smul_apply, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        S.metric_ξ_apply, S.metric_φ_apply]
      ring
  have ⟨h4, hθs⟩ := S.isGMGBasicClass_four_of_tensorF_eq hn hF
  exact ⟨(S.isF5_iff_isGMGBasicClass_four hn).mpr h4, h4, fun x ↦ by linarith [hθs x]⟩

/-- Covariant-derivative characterization of `𝓕₅` when `halfDim ≥ 1`:
`S.IsF5 ↔ ∃ f : M → ℝ, ∀ x u v, (∇_u φ) v = -f(x) (g(u, φ v) ξ + η(v) φ u)`. -/
theorem isF5_iff_covDerivPhi (hn : 1 ≤ S.halfDim) :
    S.IsF5 ↔
      ∃ f : M → ℝ, ∀ (x : M) (u v : TangentSpace I x),
        S.covDerivPhi x u v =
          -f x • (S.metric x u (S.φ x v) • S.ξ x + S.η x v • S.φ x u) := by
  refine ⟨fun h ↦ ⟨fun x ↦ S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ)),
    fun x u v ↦ sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)⟩,
    fun ⟨_, hf⟩ ↦ (S.isF5_of_covDerivPhi_eq hn hf).1⟩
  change S.metric x (S.covDerivPhi x u v -
      -(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
        (S.metric x u (S.φ x v) • S.ξ x + S.η x v • S.φ x u)) w = 0
  have hF := h x u v w
  rw [S.tensorF_apply_eq, gmgComponent_four] at hF
  rw [map_sub, sub_apply, hF, map_smul, smul_apply, map_add, add_apply, map_smul, smul_apply,
    map_smul, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, S.metric_ξ_apply,
    S.metric_φ_apply]
  ring

/-- On any `𝓕₄`-manifold, `∇_u ξ = (θ(ξ) / (2n)) φ u`. -/
theorem cov_ξ_of_isF4 {S : AlmostContactBMetricStructure I M} (h4 : S.IsF4) (x : M)
    (u : TangentSpace I x) :
    S.cov S.ξ x u = (S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) • S.φ x u := by
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
  have h1 := S.tensorF_φ_left_ξ x u w
  rw [h4, gmgComponent_three, S.η_ξ, mul_one, S.η_φ, mul_zero, add_zero, S.φ_apply_φ,
    map_add, map_neg, map_smul, smul_eq_mul, S.metric_apply_ξ, S.η_φ, mul_zero, add_zero] at h1
  change S.metric x (S.cov S.ξ x u -
      (S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) • S.φ x u) w = 0
  rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, ← h1]; ring

/-- On any `𝓕₅`-manifold, `ξ` is automatically torse-forming:
`∇_u ξ = -(θ^*(ξ) / (2n)) φ² u`. -/
theorem cov_ξ_of_isF5 {S : AlmostContactBMetricStructure I M} (h5 : S.IsF5) (x : M)
    (u : TangentSpace I x) :
    S.cov S.ξ x u =
      -(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) • S.φ x (S.φ x u) := by
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
  have h1 := S.tensorF_φ_left_ξ x u w
  rw [h5, gmgComponent_four, S.η_ξ, mul_one, S.η_φ, mul_zero, add_zero,
    ← S.metric_φ_apply, ← S.metric_φ_apply] at h1
  change S.metric x (S.cov S.ξ x u -
      -(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) • S.φ x (S.φ x u)) w = 0
  rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, ← h1]; ring

/-- Exact equivalence `IsF10 ↔ IsGMGBasicClass 9` (unconditional in all dimensions). -/
theorem isF10_iff_isGMGBasicClass_nine : S.IsF10 ↔ S.IsGMGBasicClass 9 := by
  refine ⟨fun h ↦ (isGMGBasicClass_iff S 9).mpr fun j hj x u v w ↦ ?_,
    fun h x u v w ↦ h.tensorF_eq x u v w⟩
  have hfh (a b c : TangentSpace I x) :
      S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c) = 0 := by
    rw [h, gmgComponent_nine, S.η_horizProj, zero_mul]
  have hB (a b : TangentSpace I x) :
      S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) = 0 := by
    rw [h, gmgComponent_nine, S.η_horizProj, zero_mul]
  have hω : S.leeFormOmega x = 0 := LinearMap.ext fun z ↦ by
    rw [LinearMap.zero_apply, S.leeFormOmega_apply, h, gmgComponent_nine, S.horizProj_ξ,
      map_zero, LinearMap.zero_apply, mul_zero]
  have hθ (z : TangentSpace I x) : S.leeFormTheta x z = 0 := by
    rw [S.leeFormTheta_eq_metricTrace x z 0 (fun a b ↦ by
        rw [h, gmgComponent_nine, S.η_horizProj, zero_mul]; rfl),
      LinearMap.BilinForm.metricTrace_zero]
  have hθsξ : S.leeFormThetaStar x (S.ξ x) = 0 := by
    rw [S.leeFormThetaStar_eq_metricTrace x (S.ξ x) 0 (fun a b ↦ by
        rw [h, gmgComponent_nine, S.horizProj_ξ, map_zero, mul_zero]; rfl),
      LinearMap.BilinForm.metricTrace_zero]
  have h012 := S.gmgComponent_zero_one_two_eq_zero x hfh (fun z ↦ hθ _) u v w
  have h3 : S.gmgComponent 3 x u v w = 0 := by rw [gmgComponent_three, hθ]; simp
  have h4 : S.gmgComponent 4 x u v w = 0 := by rw [gmgComponent_four, hθsξ]; simp
  have h58 := S.gmgComponent_five_to_eight_eq_zero_of_B_eq_zero x u v w hB h3 h4
  fin_cases j
  · exact h012.1
  · exact h012.2.1
  · exact h012.2.2
  · exact h3
  · exact h4
  · exact h58.1
  · exact h58.2.1
  · exact h58.2.2.1
  · exact h58.2.2.2
  · exact (hj rfl).elim
  · change S.gmgComponent 10 x u v w = 0; rw [gmgComponent_ten, hω]; simp

/-- Exact equivalence `IsF11 ↔ IsGMGBasicClass 10` (unconditional in all dimensions). -/
theorem isF11_iff_isGMGBasicClass_ten : S.IsF11 ↔ S.IsGMGBasicClass 10 := by
  refine ⟨fun h ↦ (isGMGBasicClass_iff S 10).mpr fun j hj x u v w ↦ ?_,
    fun h x u v w ↦ h.tensorF_eq x u v w⟩
  have hfh (a b c : TangentSpace I x) :
      S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c) = 0 := by
    rw [h, gmgComponent_ten, S.η_horizProj, zero_mul]
  have hB (a b : TangentSpace I x) :
      S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) = 0 := by
    rw [h, gmgComponent_ten, S.η_horizProj, zero_mul]
  have hθ (z : TangentSpace I x) : S.leeFormTheta x z = 0 := by
    rw [S.leeFormTheta_eq_metricTrace x z 0 (fun a b ↦ by
        rw [h, gmgComponent_ten, S.η_horizProj, zero_mul]; rfl),
      LinearMap.BilinForm.metricTrace_zero]
  have hθsξ : S.leeFormThetaStar x (S.ξ x) = 0 := by
    have hsharp : (S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x) (S.η x) =
        S.ξ x := (S.isBMetric x).metricSharp_η
    rw [S.leeFormThetaStar_eq_metricTrace x (S.ξ x)
        ((S.η x).smulRight ((S.leeFormOmega x).comp (S.φ x))) (fun a b ↦ by
          change S.tensorF x a (S.φ x b) (S.ξ x) = S.η x a * S.leeFormOmega x (S.φ x b)
          rw [h, gmgComponent_ten, S.η_φ, S.η_ξ]; ring),
      LinearMap.BilinForm.metricTrace_smulRight_symm (S.metric.symm x), hsharp]
    simp
  have h012 := S.gmgComponent_zero_one_two_eq_zero x hfh (fun z ↦ hθ _) u v w
  have h3 : S.gmgComponent 3 x u v w = 0 := by rw [gmgComponent_three, hθ]; simp
  have h4 : S.gmgComponent 4 x u v w = 0 := by rw [gmgComponent_four, hθsξ]; simp
  have h58 := S.gmgComponent_five_to_eight_eq_zero_of_B_eq_zero x u v w hB h3 h4
  fin_cases j
  · exact h012.1
  · exact h012.2.1
  · exact h012.2.2
  · exact h3
  · exact h4
  · exact h58.1
  · exact h58.2.1
  · exact h58.2.2.1
  · exact h58.2.2.2
  · change S.gmgComponent 9 x u v w = 0
    rw [gmgComponent_nine, h, gmgComponent_ten, S.η_horizProj, S.η_horizProj]; ring
  · exact (hj rfl).elim

/-! ### 4. Torse-Forming `ξ` Class Restriction -/

section TorseForming
variable {S} {f : M → ℝ}

private lemma tensorF_horiz_ξ_of_torseForming
    (htf : ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = -f x • S.φ x (S.φ x u))
    (x : M) (a b : TangentSpace I x) :
    S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) = -f x * S.metric x a (S.φ x b) := by
  rw [S.tensorF_apply_ξ_eq, htf, S.φ_apply_φ, S.η_horizProj, zero_smul, add_zero, S.φ_horizProj,
    smul_neg, neg_smul, neg_neg, map_smul, smul_apply, smul_eq_mul, S.horizProj_apply, map_sub,
    map_smul, sub_apply, smul_apply, smul_eq_mul, S.metric_ξ_apply, S.η_φ, mul_zero, sub_zero]
  ring

/-- A torse-forming characteristic vector field `∇_u ξ = -f φ² u` satisfies `ω = 0`. -/
theorem leeFormOmega_eq_zero_of_torseForming
    (htf : ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = -f x • S.φ x (S.φ x u)) (x : M) :
    S.leeFormOmega x = 0 := by
  ext z
  rw [S.leeFormOmega_eq, htf, S.φ_ξ, map_zero, smul_zero, map_zero, zero_apply, neg_zero,
    LinearMap.zero_apply]

/-- A torse-forming characteristic vector field `∇_u ξ = -f φ² u` satisfies `θ(ξ) = 0`. -/
theorem leeFormTheta_ξ_eq_zero_of_torseForming
    (htf : ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = -f x • S.φ x (S.φ x u)) (x : M) :
    S.leeFormTheta x (S.ξ x) = 0 := by
  rw [S.leeFormTheta_eq_metricTrace x (S.ξ x) ((-f x) • S.gφBilin x) (fun u v ↦ by
      change S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) = -f x * S.gφBilin x u v
      exact tensorF_horiz_ξ_of_torseForming htf x u v),
    LinearMap.BilinForm.metricTrace_smul, S.metricTrace_gφBilin, mul_zero]

/-- A torse-forming characteristic vector field `∇_u ξ = -f φ² u` satisfies `θ^*(ξ) = 2n f`. -/
theorem leeFormThetaStar_ξ_of_torseForming
    (htf : ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = -f x • S.φ x (S.φ x u)) (x : M) :
    S.leeFormThetaStar x (S.ξ x) = 2 * (S.halfDim : ℝ) * f x := by
  rw [S.leeFormThetaStar_eq_metricTrace x (S.ξ x) ((-f x) • S.gtBilin x) (fun u v ↦ by
      change S.tensorF x u (S.φ x v) (S.ξ x) = -f x * S.gtBilin x u v
      rw [S.tensorF_φ_left_ξ, htf, map_smul, smul_apply, smul_eq_mul, S.metric_φ_apply,
        gtBilin_apply]),
    LinearMap.BilinForm.metricTrace_smul, S.metricTrace_gtBilin]; ring

/-- If `ξ` is torse-forming (`∇_u ξ = -f φ² u`), then `F₄ = F₆ = F₇ = F₈ = F₉ = F₁₁ = 0`. -/
theorem gmgComponent_eq_zero_of_torseForming
    (htf : ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = -f x • S.φ x (S.φ x u))
    {k : Fin 11} (hk : k ∈ ({3, 5, 6, 7, 8, 10} : Finset (Fin 11)))
    (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent k x u v w = 0 := by
  have hω := leeFormOmega_eq_zero_of_torseForming htf x
  have hθ := leeFormTheta_ξ_eq_zero_of_torseForming htf x
  have hθs := leeFormThetaStar_ξ_of_torseForming htf x
  have hB := tensorF_horiz_ξ_of_torseForming htf x
  have h58 := S.gmgComponent_five_to_eight_of_symm_anti x
    (fun a b ↦ by rw [hB, hB, S.metric.apply_comm, S.metric_φ_apply])
    (fun a b ↦ by rw [hB, hB, S.metric_φ_φ', S.η_φ, mul_zero, add_zero]; ring) u v w
  fin_cases k
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · change S.gmgComponent 3 x u v w = 0; rw [gmgComponent_three, hθ]; simp
  · exact absurd hk (by decide)
  · change S.gmgComponent 5 x u v w = 0
    rw [h58.1, hB, hB, gmgComponent_three, gmgComponent_four, hθ, hθs]
    by_cases hn0 : (S.halfDim : ℝ) = 0
    · have _ : Nonempty M := ⟨x⟩
      have h0 : S.halfDim = 0 := Nat.cast_eq_zero.mp hn0
      have hdim : Module.finrank ℝ (TangentSpace I x) = 1 := by
        have hd : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
          S.finrank_eq_two_mul_halfDim_add_one
        omega
      have hker0 : Module.finrank ℝ (LinearMap.ker (S.η x)) = 0 := by
        have h := (S.toAlmostContact x).finrank_ker_η
        change Module.finrank ℝ (LinearMap.ker (S.η x)) =
          Module.finrank ℝ (TangentSpace I x) - 1 at h
        omega
      have hbot : LinearMap.ker (S.η x) = ⊥ := Submodule.finrank_eq_zero.mp hker0
      have hφ0 (z : TangentSpace I x) : S.φ x z = 0 := by
        have hmem : S.φ x z ∈ LinearMap.ker (S.η x) := LinearMap.mem_ker.mpr (S.η_φ x z)
        rw [hbot] at hmem; simpa using hmem
      simp [hφ0]
    · have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hn0
      field_simp [h2n]; ring
  · exact h58.2.1
  · exact h58.2.2.1
  · exact h58.2.2.2
  · exact absurd hk (by decide)
  · change S.gmgComponent 10 x u v w = 0; rw [gmgComponent_ten, hω]; simp

/-- Sharp class restriction: any manifold with torse-forming `ξ` belongs to
`𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₃ ⊕ 𝓕₅ ⊕ 𝓕₁₀`. -/
theorem isInGMGClassSet_of_torseForming
    (htf : ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = -f x • S.φ x (S.φ x u)) :
    S.IsInGMGClassSet {0, 1, 2, 4, 9} := by
  intro k hk x u v w
  have hk' : k ∈ ({3, 5, 6, 7, 8, 10} : Finset (Fin 11)) := by
    fin_cases k <;> first | exact (hk (by decide)).elim | decide
  exact gmgComponent_eq_zero_of_torseForming htf hk' x u v w

/-- Any manifold with torse-forming `ξ` belongs to `𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₃ ⊕ 𝓕₅ ⊕ 𝓕₆ ⊕ 𝓕₁₀`. -/
theorem isInGMGClassSet_six_of_torseForming
    (htf : ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = -f x • S.φ x (S.φ x u)) :
    S.IsInGMGClassSet {0, 1, 2, 4, 5, 9} :=
  (isInGMGClassSet_of_torseForming htf).mono (by decide)

/-- Among the 11 basic GMG classes on a manifold with `halfDim ≥ 1`, only `𝓕₅` (`k = 4`) can
admit a non-parallel torse-forming characteristic vector field `ξ`. -/
theorem eq_four_of_isGMGBasicClass_of_torseForming (hn : 1 ≤ S.halfDim)
    (htf : ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = -f x • S.φ x (S.φ x u))
    {k : Fin 11} (hk : S.IsGMGBasicClass k) (hf : ∃ x : M, f x ≠ 0) :
    k = 4 := by
  by_contra hne
  obtain ⟨x, hfx⟩ := hf
  have h4 : ∀ u v w : TangentSpace I x, S.gmgComponent 4 x u v w = 0 :=
    (isGMGBasicClass_iff S k).mp hk 4 (Ne.symm hne) x
  have hθ0 := S.leeFormThetaStar_ξ_eq_zero_of_gmgComponent_four hn x h4
  rw [leeFormThetaStar_ξ_of_torseForming htf x] at hθ0
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  exact hfx ((mul_eq_zero.mp hθ0).resolve_left h2n)

end TorseForming
end Components

/-! ### 5. Nontrivial Lie-Group Witnesses on `SemidirectProdR` -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev idE2 : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2

/-- Positive witness for `IsInGMGClassSet ∅` (`𝓕₀`): `semidirectBMetric3 0` is cosymplectic. -/
theorem isInGMGClassSet_empty_semidirectBMetric3_zero :
    (semidirectBMetric3
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))).IsInGMGClassSet ∅ :=
  (isCosymplectic_iff_isInGMGClassSet_empty _).mp isCosymplectic_semidirectBMetric3_zero

/-- Negative witness for `IsInGMGClassSet ∅` (`𝓕₀`): `semidirectBMetric3 id` is not cosymplectic. -/
theorem not_isInGMGClassSet_empty_semidirectBMetric3_id :
    ¬ (semidirectBMetric3
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).IsInGMGClassSet ∅ := by
  rw [← isCosymplectic_iff_isInGMGClassSet_empty]
  exact not_isCosymplectic_semidirectBMetric3_id

private def idNablaProd : (E2 × ℝ) →ₗ[ℝ] (E2 × ℝ) →ₗ[ℝ] (E2 × ℝ) :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ (-q.2 • p.1, p.1 0 * q.1 0 - p.1 1 * q.1 1))
    (fun p₁ p₂ q ↦ by ext i <;> [fin_cases i; skip] <;> simp; ring)
    (fun r p q ↦ by ext i <;> [fin_cases i; skip] <;> simp <;> ring)
    (fun p q₁ q₂ ↦ by ext i <;> [fin_cases i; skip] <;> simp <;> ring)
    (fun r p q ↦ by ext i <;> [fin_cases i; skip] <;> simp <;> ring)

private theorem cov_semidirectBMetric3_id_mulInvariant
    (p q : E2 × ℝ) (y : TauCeti.SemidirectProdR idE2) :
    (semidirectBMetric3 idE2).cov
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd idE2 q)) y
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd idE2 p) y) =
      mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd idE2 (idNablaProd p q)) y :=
  TauCeti.SemidirectProdR.apply_mulInvariantVectorField_eq idE2 standardBMetricBilin21
    isBMetric_standardBMetricBilin21.isSymm isBMetric_standardBMetricBilin21.nondegenerate
    (cov := (semidirectBMetric3 idE2).cov)
    (semidirectBMetric3_metric_eq idE2 ▸ (semidirectBMetric3 idE2).isLeviCivitaConnection)
    (v₁ := p) (v₂ := q) (c := idNablaProd p q) (fun d ↦ by
      simp only [idNablaProd, LinearMap.mk₂_apply, standardBMetricBilin21_apply, idE2,
        ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring) y

private theorem tensorF_semidirectBMetric3_id (x : TauCeti.SemidirectProdR idE2)
    (u v w : TangentSpace 𝓘(ℝ, E2 × ℝ) x) :
    (semidirectBMetric3 idE2).tensorF x u v w =
      (1 : ℝ) * ((semidirectBMetric3 idE2).metric x u ((semidirectBMetric3 idE2).φ x v) *
          (semidirectBMetric3 idE2).η x w +
        (semidirectBMetric3 idE2).metric x u ((semidirectBMetric3 idE2).φ x w) *
          (semidirectBMetric3 idE2).η x v) := by
  have : ContMDiffMul 𝓘(ℝ, E2 × ℝ) 1 (TauCeti.SemidirectProdR idE2) :=
    ContMDiffMul.of_le (n := ∞) (by simp)
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  obtain ⟨d, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
  obtain ⟨p, rfl⟩ : ∃ p : E2 × ℝ, TauCeti.SemidirectProdR.ofProd idE2 p = a :=
    ⟨(TauCeti.SemidirectProdR.ofProd idE2).symm a,
      (TauCeti.SemidirectProdR.ofProd idE2).apply_symm_apply a⟩
  obtain ⟨q, rfl⟩ : ∃ q : E2 × ℝ, TauCeti.SemidirectProdR.ofProd idE2 q = c :=
    ⟨(TauCeti.SemidirectProdR.ofProd idE2).symm c,
      (TauCeti.SemidirectProdR.ofProd idE2).apply_symm_apply c⟩
  obtain ⟨r, rfl⟩ : ∃ r : E2 × ℝ, TauCeti.SemidirectProdR.ofProd idE2 r = d :=
    ⟨(TauCeti.SemidirectProdR.ofProd idE2).symm d,
      (TauCeti.SemidirectProdR.ofProd idE2).apply_symm_apply d⟩
  rw [semidirectBMetric3_tensorF_mulInvariant idE2 idNablaProd
      cov_semidirectBMetric3_id_mulInvariant p q r x,
    semidirectBMetric3_φ_mulInvariant idE2 q x, semidirectBMetric3_φ_mulInvariant idE2 r x,
    semidirectBMetric3_η_mulInvariant idE2 q x, semidirectBMetric3_η_mulInvariant idE2 r x,
    semidirectBMetric3_metric_mulInvariant idE2 p (standardAlmostContact21.φ q) x,
    semidirectBMetric3_metric_mulInvariant idE2 p (standardAlmostContact21.φ r) x]
  simp only [idNablaProd, LinearMap.mk₂_apply, standardAlmostContact21_φ_apply,
    standardBMetricBilin21_apply, Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.zero_apply, smul_eq_mul, neg_zero, zero_smul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Positive witness for `IsGMGBasicClass 4` (`𝓕₅`): `semidirectBMetric3 id` lies in `𝓕₅`. -/
theorem isGMGBasicClass_four_semidirectBMetric3_id :
    (semidirectBMetric3
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).IsGMGBasicClass 4 :=
  ((semidirectBMetric3 idE2).isGMGBasicClass_four_of_tensorF_eq
    (by rw [halfDim_semidirectBMetric3]) tensorF_semidirectBMetric3_id).1

/-- Positive witness for `IsF5`: `semidirectBMetric3 id` satisfies `IsF5`. -/
theorem isF5_semidirectBMetric3_id :
    (semidirectBMetric3
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).IsF5 :=
  ((semidirectBMetric3 idE2).isF5_iff_isGMGBasicClass_four
    (by rw [halfDim_semidirectBMetric3])).mpr isGMGBasicClass_four_semidirectBMetric3_id

/-- On `semidirectBMetric3 id`, `θ^*_x(ξ_x) = -2 ≠ 0` everywhere. -/
theorem leeFormThetaStar_ξ_semidirectBMetric3_id
    (x : TauCeti.SemidirectProdR (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :
    (semidirectBMetric3
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).leeFormThetaStar x
      ((semidirectBMetric3
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).ξ x) = -2 := by
  have h := ((semidirectBMetric3 idE2).isGMGBasicClass_four_of_tensorF_eq
    (by rw [halfDim_semidirectBMetric3]) tensorF_semidirectBMetric3_id).2 x
  rw [halfDim_semidirectBMetric3] at h; norm_num at h; exact h

/-- Separation witness: `semidirectBMetric3 id` lies in `𝓕₅` and NOT in `𝓕₄`
(`¬ IsGMGBasicClass 3`). -/
theorem not_isGMGBasicClass_three_semidirectBMetric3_id :
    ¬ (semidirectBMetric3
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).IsGMGBasicClass 3 := by
  intro h3
  have hempty : (semidirectBMetric3 idE2).IsInGMGClassSet ∅ := by
    have hi := h3.inter isGMGBasicClass_four_semidirectBMetric3_id
    simpa [show ({3} ∩ {4} : Finset (Fin 11)) = ∅ by decide] using hi
  exact not_isCosymplectic_semidirectBMetric3_id
    ((isCosymplectic_iff_isInGMGClassSet_empty _).mpr hempty)

/-- Separation witness: `semidirectBMetric3 id` does NOT satisfy `IsF4`. -/
theorem not_isF4_semidirectBMetric3_id :
    ¬ (semidirectBMetric3
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).IsF4 := by
  rw [isF4_iff_isGMGBasicClass_three _ (by rw [halfDim_semidirectBMetric3])]
  exact not_isGMGBasicClass_three_semidirectBMetric3_id

/-- Separation witness: `semidirectBMetric3 id` does NOT satisfy `IsF11`. -/
theorem not_isF11_semidirectBMetric3_id :
    ¬ (semidirectBMetric3
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).IsF11 := by
  rw [isF11_iff_isGMGBasicClass_ten]
  intro h10
  have hempty : (semidirectBMetric3 idE2).IsInGMGClassSet ∅ := by
    have hi := h10.inter isGMGBasicClass_four_semidirectBMetric3_id
    simpa [show ({10} ∩ {4} : Finset (Fin 11)) = ∅ by decide] using hi
  exact not_isCosymplectic_semidirectBMetric3_id
    ((isCosymplectic_iff_isInGMGClassSet_empty _).mpr hempty)

end Witnesses

end TauCeti.Manifold.AlmostContactBMetricStructure

end
