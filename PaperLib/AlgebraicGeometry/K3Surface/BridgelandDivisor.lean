module

public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import PaperLib.AlgebraicGeometry.K3Surface.Severi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Polarized Mukai Basis, Positive Mukai Vectors, and Bridgeland Divisors

This module develops the polarized Mukai basis vectors `h_v` and `D_{v, γ}`, the effective-cone
positivity predicate for Mukai vectors, and the real Bridgeland divisor map `ξ_{v, γ}(s, t)` on
algebraic Mukai spaces `K × L × K` and `ℝ × L × ℝ`, together with its duality and functoriality
under canonical Mukai isometries.

## Main declarations
* `AlgebraicGeometry.mukaiPolarizationVec`, `AlgebraicGeometry.mukaiSlopeDivisor`:
  the orthogonal polarization vector $h_v = (0, H, B(c_1, H)/r)$ and shifted slope divisor
  $D_{v, \gamma} = -r e^\gamma + s_\gamma(v) (0, 0, 1)$, with orthogonality, norm, and Gram
  identities.
* `AlgebraicGeometry.IsPositiveMukaiVector`: positivity of a Mukai vector $v = (r, c_1, s)$
  relative to an effective cone `Eff : Set L` ($r > 0$, or $r = 0$ with $c_1 \in \mathrm{Eff}
  \setminus \{0\}$, or $r = 0, c_1 = 0, s > 0$), plus Picard-rank-$1$ equivalence and
  `[Nontrivial]` witnesses on `ℤ × k3Lattice × ℤ`.
* `AlgebraicGeometry.mukaiExpRe`, `AlgebraicGeometry.mukaiExpIm`,
  `AlgebraicGeometry.bridgelandDivisor`: real/imaginary exponential parts and Bridgeland
  divisor $\xi_{v, \gamma}(s, t)$, with explicit `(h_v, D_{v, γ})`-basis expansion
  (`bridgelandDivisor_eq_linComb`), Mukai orthogonality, `mukaiDual` equivariance, and
  canonical-isometry functoriality (`map_bridgelandDivisor_of_canonical`).
-/
@[expose] public section

namespace AlgebraicGeometry

open TauCeti

section TempCheckStubs
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
/-- Temp. -/
def mukaiExp (B : LinearMap.BilinForm K L) (γ : L) : K × L × K := (1, γ, B γ γ / 2)

/-- Temp. -/
theorem mukaiExp_def (B : LinearMap.BilinForm K L) (γ : L) :
    mukaiExp B γ = (1, γ, B γ γ / 2) := rfl

/-- Temp. -/
def mukaiExpShift (B : LinearMap.BilinForm K L) (γ : L) : (K × L × K) →ₗ[K] (K × L × K) :=
  mukaiExpTwist B γ (B γ γ / 2)

/-- Temp. -/
@[simp] theorem mukaiExpShift_apply (B : LinearMap.BilinForm K L) (γ : L) (v : K × L × K) :
    mukaiExpShift B γ v =
      (v.1, v.2.1 + v.1 • γ, v.2.2 + B γ v.2.1 + v.1 * (B γ γ / 2)) := rfl

/-- Temp. -/
def mukaiDelta (γ : L) (v : K × L × K) : L := v.1⁻¹ • v.2.1 - γ

/-- Temp. -/
theorem mukaiDelta_def (γ : L) (v : K × L × K) : mukaiDelta γ v = v.1⁻¹ • v.2.1 - γ := rfl

/-- Temp. -/
def mukaiShiftedDegree (B : LinearMap.BilinForm K L) (γ : L) (v : K × L × K) : K :=
  v.2.2 - B v.2.1 γ + v.1 * (B γ γ / 2)

/-- Temp. -/
theorem mukaiShiftedDegree_def (B : LinearMap.BilinForm K L) (γ : L) (v : K × L × K) :
    mukaiShiftedDegree B γ v = v.2.2 - B v.2.1 γ + v.1 * (B γ γ / 2) := rfl

/-- Temp. -/
theorem mukaiBilinForm_mukaiExp_eq_neg_shiftedDegree {B : LinearMap.BilinForm K L} (hB : B.IsSymm)
    (γ : L) (v : K × L × K) :
    mukaiBilinForm B (mukaiExp B γ) v = -mukaiShiftedDegree B γ v := by
  simp only [mukaiBilinForm_apply, mukaiExp_def, mukaiShiftedDegree_def, hB.eq γ v.2.1]; ring

/-- Temp. -/
theorem mukaiBilinForm_mukaiExpShift [CharZero K] {B : LinearMap.BilinForm K L} (hB : B.IsSymm)
    (γ : L) (v w : K × L × K) :
    mukaiBilinForm B (mukaiExpShift B γ v) (mukaiExpShift B γ w) = mukaiBilinForm B v w :=
  mukaiBilinForm_mukaiExpTwist hB (by field_simp) v w

/-- Temp. -/
theorem mukaiExpShift_decomp [CharZero K] {B : LinearMap.BilinForm K L} (hB : B.IsSymm) (γ : L)
    {v : K × L × K} (hr : v.1 ≠ 0) :
    mukaiExpShift B γ (v.1, v.1 • mukaiDelta γ v, mukaiShiftedDegree B γ v) = v := by
  have hmid : v.1 • mukaiDelta γ v + v.1 • γ = v.2.1 := by
    rw [mukaiDelta_def, smul_sub, ← mul_smul, mul_inv_cancel₀ hr, one_smul, sub_add_cancel]
  refine Prod.ext rfl (Prod.ext hmid ?_)
  simp only [mukaiExpShift_apply, mukaiShiftedDegree_def, mukaiDelta_def, map_smul, map_sub,
    smul_eq_mul, hB.eq γ v.2.1]
  field_simp [hr]; ring
end TempCheckStubs

/-! ### 1. Polarized Mukai basis vectors -/

section PolarizedMukaiBasisBasic

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- The **orthogonal polarization Mukai vector** $h_v := (0, H, B(c_1, H)/r)$ associated with a
polarization class `H : L` and Mukai vector `v = (r, c_1, s)`. -/
def mukaiPolarizationVec (B : LinearMap.BilinForm K L) (H : L) (v : K × L × K) : K × L × K :=
  (0, H, B v.2.1 H / v.1)

/-- Definitional unfolding of `mukaiPolarizationVec`. -/
theorem mukaiPolarizationVec_def (B : LinearMap.BilinForm K L) (H : L) (v : K × L × K) :
    mukaiPolarizationVec B H v = (0, H, B v.2.1 H / v.1) := rfl

@[simp, grind =] theorem mukaiPolarizationVec_fst (B : LinearMap.BilinForm K L) (H : L)
    (v : K × L × K) : (mukaiPolarizationVec B H v).1 = 0 := rfl

@[simp, grind =] theorem mukaiPolarizationVec_snd_fst (B : LinearMap.BilinForm K L) (H : L)
    (v : K × L × K) : (mukaiPolarizationVec B H v).2.1 = H := rfl

@[simp, grind =] theorem mukaiPolarizationVec_snd_snd (B : LinearMap.BilinForm K L) (H : L)
    (v : K × L × K) : (mukaiPolarizationVec B H v).2.2 = B v.2.1 H / v.1 := rfl

/-- Shift representation $h_v = T_{r^{-1} c_1}(0, H, 0)$. -/
theorem mukaiPolarizationVec_eq_mukaiExpShift_slope (B : LinearMap.BilinForm K L)
    (H : L) (v : K × L × K) :
    mukaiPolarizationVec B H v = mukaiExpShift B (v.1⁻¹ • v.2.1) (0, H, 0) := by
  refine Prod.ext rfl (Prod.ext (by simp) ?_)
  simp only [mukaiPolarizationVec_snd_snd, mukaiExpShift_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, zero_add, zero_mul, add_zero, div_eq_inv_mul]

/-- Shift representation $h_v = T_\gamma(0, H, B(\delta_\gamma(v), H))$ for symmetric `B`. -/
theorem mukaiPolarizationVec_eq_mukaiExpShift {B : LinearMap.BilinForm K L} (hB : B.IsSymm)
    (H γ : L) (v : K × L × K) :
    mukaiPolarizationVec B H v = mukaiExpShift B γ (0, H, B (mukaiDelta γ v) H) := by
  refine Prod.ext rfl (Prod.ext (by simp) ?_)
  simp only [mukaiPolarizationVec_snd_snd, mukaiExpShift_apply, mukaiDelta_def, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul, add_zero, hB.eq γ H,
    div_eq_inv_mul]
  ring

/-- The **shifted slope divisor** $D_{v, \gamma} := -r e^\gamma + s_\gamma(v) (0, 0, 1)$
orthogonal to `v`. -/
def mukaiSlopeDivisor (B : LinearMap.BilinForm K L) (γ : L) (v : K × L × K) : K × L × K :=
  (-v.1) • mukaiExp B γ + mukaiShiftedDegree B γ v • (0, 0, 1)

/-- Definitional unfolding of `mukaiSlopeDivisor`. -/
theorem mukaiSlopeDivisor_def (B : LinearMap.BilinForm K L) (γ : L) (v : K × L × K) :
    mukaiSlopeDivisor B γ v = (-v.1) • mukaiExp B γ + mukaiShiftedDegree B γ v • (0, 0, 1) := rfl

/-- Shift representation $D_{v,\gamma} = T_\gamma(-r, 0, s_\gamma(v))$. -/
theorem mukaiSlopeDivisor_eq_mukaiExpShift (B : LinearMap.BilinForm K L) (γ : L)
    (v : K × L × K) :
    mukaiSlopeDivisor B γ v = mukaiExpShift B γ (-v.1, 0, mukaiShiftedDegree B γ v) := by
  refine Prod.ext (by simp [mukaiSlopeDivisor_def, mukaiExp_def])
    (Prod.ext (by simp [mukaiSlopeDivisor_def, mukaiExp_def]) ?_)
  simp only [mukaiSlopeDivisor_def, mukaiExp_def, mukaiExpShift_apply, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, mul_one, map_zero, add_zero]
  ring

/-- Orthogonality $\langle v, h_v \rangle_{\mathrm{Muk}, B} = 0$ when `v.1 ≠ 0`. -/
theorem mukaiBilinForm_self_mukaiPolarizationVec (B : LinearMap.BilinForm K L) (H : L)
    {v : K × L × K} (hr : v.1 ≠ 0) :
    mukaiBilinForm B v (mukaiPolarizationVec B H v) = 0 := by
  simp only [mukaiBilinForm_apply, mukaiPolarizationVec_def]
  field_simp [hr]
  ring

/-- Orthogonality $\langle v, D_{v,\gamma} \rangle_{\mathrm{Muk}, B} = 0$ when `B` is symmetric. -/
theorem mukaiBilinForm_self_mukaiSlopeDivisor {B : LinearMap.BilinForm K L} (hB : B.IsSymm)
    (γ : L) (v : K × L × K) :
    mukaiBilinForm B v (mukaiSlopeDivisor B γ v) = 0 := by
  rw [mukaiSlopeDivisor_def, map_add, map_smul, map_smul,
    ((isSymm_mukaiBilinForm_iff B).mpr hB).eq v (mukaiExp B γ),
    mukaiBilinForm_mukaiExp_eq_neg_shiftedDegree hB γ v]
  simp only [mukaiBilinForm_apply, smul_eq_mul, map_zero, mul_one, zero_mul, sub_zero, zero_sub]
  ring

/-- Quadratic norm $q_{\mathrm{Muk}, B}(h_v) = B(H, H)$. -/
theorem mukaiQuadNorm_mukaiPolarizationVec (B : LinearMap.BilinForm K L)
    (H : L) (v : K × L × K) :
    mukaiQuadNorm B (mukaiPolarizationVec B H v) = B H H := by
  simp [mukaiQuadNorm_apply, mukaiPolarizationVec_def]

/-- Pairing $h_v$ with the point class `(0, 0, 1)` vanishes. -/
theorem mukaiBilinForm_mukaiPolarizationVec_pointClass
    (B : LinearMap.BilinForm K L) (H : L) (v : K × L × K) :
    mukaiBilinForm B (mukaiPolarizationVec B H v) (0, 0, 1) = 0 := by
  simp [mukaiBilinForm_apply, mukaiPolarizationVec_def]

/-- Pairing $D_{v,\gamma}$ with the point class `(0, 0, 1)` equals `v.1`. -/
theorem mukaiBilinForm_mukaiSlopeDivisor_pointClass
    (B : LinearMap.BilinForm K L) (γ : L) (v : K × L × K) :
    mukaiBilinForm B (mukaiSlopeDivisor B γ v) (0, 0, 1) = v.1 := by
  simp [mukaiSlopeDivisor_def, mukaiExp_def, mukaiBilinForm_apply]

end PolarizedMukaiBasisBasic

section PolarizedMukaiBasisCharZero

variable {K L : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L]

/-- Gram pairing $\langle h_v, D_{v,\gamma} \rangle_{\mathrm{Muk}, B} = r B(\delta_\gamma(v), H)$
for symmetric `B`. -/
theorem mukaiBilinForm_mukaiPolarizationVec_mukaiSlopeDivisor {B : LinearMap.BilinForm K L}
    (hB : B.IsSymm) (H γ : L) (v : K × L × K) :
    mukaiBilinForm B (mukaiPolarizationVec B H v) (mukaiSlopeDivisor B γ v) =
      v.1 * B (mukaiDelta γ v) H := by
  rw [mukaiPolarizationVec_eq_mukaiExpShift hB H γ v, mukaiSlopeDivisor_eq_mukaiExpShift,
    mukaiBilinForm_mukaiExpShift hB γ]
  simp only [mukaiBilinForm_apply, map_zero, zero_mul, sub_zero]
  ring

/-- Quadratic norm $q_{\mathrm{Muk}, B}(D_{v,\gamma}) = 2 r s_\gamma(v)$ for symmetric `B`. -/
theorem mukaiQuadNorm_mukaiSlopeDivisor {B : LinearMap.BilinForm K L} (hB : B.IsSymm)
    (γ : L) (v : K × L × K) :
    mukaiQuadNorm B (mukaiSlopeDivisor B γ v) = 2 * v.1 * mukaiShiftedDegree B γ v := by
  rw [mukaiSlopeDivisor_eq_mukaiExpShift, mukaiQuadNorm_def, mukaiBilinForm_mukaiExpShift hB γ,
    ← mukaiQuadNorm_def, mukaiQuadNorm_apply]
  simp only [map_zero]
  ring

end PolarizedMukaiBasisCharZero

/-! ### 2. Positive Mukai vectors -/

section PositiveMukaiVector

variable {R L : Type*} [CommRing R] [PartialOrder R] [Zero L]

/-- A Mukai vector `v = (r, c_1, s)` is **positive** relative to an effective cone `Eff : Set L`
if either `r > 0`, or `r = 0` with `c_1 ≠ 0` and `c_1 ∈ Eff`, or `r = 0`, `c_1 = 0`, and `s > 0`.
Any quadratic-norm bound such as `-2 ≤ mukaiQuadNorm B v` is kept separate from positivity. -/
def IsPositiveMukaiVector (Eff : Set L) (v : R × L × R) : Prop :=
  0 < v.1 ∨ (v.1 = 0 ∧ v.2.1 ≠ 0 ∧ v.2.1 ∈ Eff) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < v.2.2)

/-- Definitional unfolding of `IsPositiveMukaiVector`. -/
theorem isPositiveMukaiVector_def (Eff : Set L) (v : R × L × R) :
    IsPositiveMukaiVector Eff v =
      (0 < v.1 ∨ (v.1 = 0 ∧ v.2.1 ≠ 0 ∧ v.2.1 ∈ Eff) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < v.2.2)) := rfl

@[simp, grind =] theorem isPositiveMukaiVector_iff (Eff : Set L) (v : R × L × R) :
    IsPositiveMukaiVector Eff v ↔
      0 < v.1 ∨ (v.1 = 0 ∧ v.2.1 ≠ 0 ∧ v.2.1 ∈ Eff) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < v.2.2) :=
  Iff.rfl

/-- Any Mukai vector of strictly positive rank is positive for every effective cone `Eff`. -/
theorem isPositiveMukaiVector_of_fst_pos (Eff : Set L) {v : R × L × R} (hr : 0 < v.1) :
    IsPositiveMukaiVector Eff v :=
  Or.inl hr

/-- The zero Mukai vector is never positive for any effective cone `Eff`. -/
theorem not_isPositiveMukaiVector_zero (Eff : Set L) :
    ¬ IsPositiveMukaiVector (R := R) Eff (0, 0, 0) := by
  simp

/-- Monotonicity of `IsPositiveMukaiVector` in the effective cone `Eff`. -/
theorem IsPositiveMukaiVector.mono {Eff₁ Eff₂ : Set L} (h : Eff₁ ⊆ Eff₂) {v : R × L × R}
    (hv : IsPositiveMukaiVector Eff₁ v) : IsPositiveMukaiVector Eff₂ v := by
  rcases hv with h1 | ⟨h0, hne, hmem⟩ | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h0, hne, h hmem⟩)
  · exact Or.inr (Or.inr h3)

/-- On a Picard-rank-$1$ lattice whose effective cone equals `{ξ | 0 < B ξ H}`, rank-$0$
positivity reduces to `0 < B v.2.1 H`. -/
theorem isPositiveMukaiVector_iff_pos_pairing_of_rankOne {L : Type*} [AddCommGroup L] [Module R L]
    (B : LinearMap.BilinForm R L) (H : L) {Eff : Set L}
    (hEff : ∀ ξ : L, ξ ∈ Eff ↔ 0 < B ξ H) (v : R × L × R) :
    IsPositiveMukaiVector Eff v ↔
      0 < v.1 ∨ (v.1 = 0 ∧ 0 < B v.2.1 H) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < v.2.2) := by
  simp only [isPositiveMukaiVector_iff, hEff]
  constructor
  · rintro (h1 | ⟨h0, _, hpos⟩ | h3)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h0, hpos⟩)
    · exact Or.inr (Or.inr h3)
  · rintro (h1 | ⟨h0, hpos⟩ | h3)
    · exact Or.inl h1
    · refine Or.inr (Or.inl ⟨h0, ?_, hpos⟩)
      rintro hzero
      rw [hzero, map_zero, LinearMap.zero_apply] at hpos
      exact lt_irrefl 0 hpos
    · exact Or.inr (Or.inr h3)

end PositiveMukaiVector

/-! ### 3. Bridgeland divisors -/

section BridgelandDivisor

variable {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- Real part of the complexified exponential $\mathrm{Re}(e^{\gamma + (s + i t) H})$ in
`ℝ × L × ℝ`. -/
noncomputable def mukaiExpRe (B : LinearMap.BilinForm ℝ L) (H γ : L) (s t : ℝ) : ℝ × L × ℝ :=
  (1, γ + s • H, (B (γ + s • H) (γ + s • H) - t ^ 2 * B H H) / 2)

/-- Definitional unfolding of `mukaiExpRe`. -/
theorem mukaiExpRe_def (B : LinearMap.BilinForm ℝ L) (H γ : L) (s t : ℝ) :
    mukaiExpRe B H γ s t =
      (1, γ + s • H, (B (γ + s • H) (γ + s • H) - t ^ 2 * B H H) / 2) := rfl

@[simp, grind =] theorem mukaiExpRe_fst (B : LinearMap.BilinForm ℝ L) (H γ : L) (s t : ℝ) :
    (mukaiExpRe B H γ s t).1 = 1 := rfl

@[simp, grind =] theorem mukaiExpRe_snd_fst (B : LinearMap.BilinForm ℝ L) (H γ : L) (s t : ℝ) :
    (mukaiExpRe B H γ s t).2.1 = γ + s • H := rfl

@[simp, grind =] theorem mukaiExpRe_snd_snd (B : LinearMap.BilinForm ℝ L) (H γ : L) (s t : ℝ) :
    (mukaiExpRe B H γ s t).2.2 = (B (γ + s • H) (γ + s • H) - t ^ 2 * B H H) / 2 := rfl

/-- Imaginary part of the complexified exponential $\mathrm{Im}(e^{\gamma + (s + i t) H})$ in
`ℝ × L × ℝ`. -/
def mukaiExpIm (B : LinearMap.BilinForm ℝ L) (H γ : L) (s t : ℝ) : ℝ × L × ℝ :=
  (0, t • H, t * B (γ + s • H) H)

/-- Definitional unfolding of `mukaiExpIm`. -/
theorem mukaiExpIm_def (B : LinearMap.BilinForm ℝ L) (H γ : L) (s t : ℝ) :
    mukaiExpIm B H γ s t = (0, t • H, t * B (γ + s • H) H) := rfl

@[simp, grind =] theorem mukaiExpIm_fst (B : LinearMap.BilinForm ℝ L) (H γ : L) (s t : ℝ) :
    (mukaiExpIm B H γ s t).1 = 0 := rfl

@[simp, grind =] theorem mukaiExpIm_snd_fst (B : LinearMap.BilinForm ℝ L) (H γ : L) (s t : ℝ) :
    (mukaiExpIm B H γ s t).2.1 = t • H := rfl

@[simp, grind =] theorem mukaiExpIm_snd_snd (B : LinearMap.BilinForm ℝ L) (H γ : L) (s t : ℝ) :
    (mukaiExpIm B H γ s t).2.2 = t * B (γ + s • H) H := rfl

/-- Shift expression for `mukaiExpRe`:
$\mathrm{Re}(e^{\gamma + (s + i t) H}) = T_\gamma\bigl(1,\, s H,\, (s^2 - t^2) B(H, H) / 2\bigr)$
when `B` is symmetric. -/
theorem mukaiExpRe_eq_mukaiExpShift {B : LinearMap.BilinForm ℝ L} (hB : B.IsSymm) (H γ : L)
    (s t : ℝ) :
    mukaiExpRe B H γ s t = mukaiExpShift B γ (1, s • H, (s ^ 2 - t ^ 2) * B H H / 2) := by
  refine Prod.ext rfl (Prod.ext (by simp [add_comm]) ?_)
  simp only [mukaiExpRe_snd_snd, mukaiExpShift_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hB.eq H γ]
  ring

/-- Shift expression for `mukaiExpIm`:
$\mathrm{Im}(e^{\gamma + (s + i t) H}) = T_\gamma\bigl(0,\, t H,\, s t B(H, H)\bigr)$. -/
theorem mukaiExpIm_eq_mukaiExpShift (B : LinearMap.BilinForm ℝ L) (H γ : L)
    (s t : ℝ) :
    mukaiExpIm B H γ s t = mukaiExpShift B γ (0, t • H, s * t * B H H) := by
  refine Prod.ext rfl (Prod.ext (by simp) ?_)
  simp only [mukaiExpIm_snd_snd, mukaiExpShift_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, zero_mul, add_zero]
  ring

/-- The **Bridgeland divisor map**
$\xi_{v, \gamma}(s, t) := t^{-1}(\langle \mathrm{Re}, v \rangle \mathrm{Im} -
\langle \mathrm{Im}, v \rangle \mathrm{Re})$
associated with stability parameters `(s, t)` on the $(H, \gamma)$-plane. -/
noncomputable def bridgelandDivisor (B : LinearMap.BilinForm ℝ L) (H γ : L) (v : ℝ × L × ℝ)
    (s t : ℝ) : ℝ × L × ℝ :=
  t⁻¹ • (mukaiBilinForm B (mukaiExpRe B H γ s t) v • mukaiExpIm B H γ s t -
    mukaiBilinForm B (mukaiExpIm B H γ s t) v • mukaiExpRe B H γ s t)

/-- Definitional unfolding of `bridgelandDivisor`. -/
theorem bridgelandDivisor_def (B : LinearMap.BilinForm ℝ L) (H γ : L) (v : ℝ × L × ℝ)
    (s t : ℝ) :
    bridgelandDivisor B H γ v s t =
      t⁻¹ • (mukaiBilinForm B (mukaiExpRe B H γ s t) v • mukaiExpIm B H γ s t -
        mukaiBilinForm B (mukaiExpIm B H γ s t) v • mukaiExpRe B H γ s t) := rfl

/-- Explicit linear combination formula expressing `bridgelandDivisor B H γ v s t` in the
orthogonal basis `(h_v, D_{v, γ})` for `v.1 ≠ 0` and `t ≠ 0`. -/
theorem bridgelandDivisor_eq_linComb {B : LinearMap.BilinForm ℝ L} (hB : B.IsSymm) (H γ : L)
    {v : ℝ × L × ℝ} (hr : v.1 ≠ 0) (s : ℝ) {t : ℝ} (ht : t ≠ 0) :
    bridgelandDivisor B H γ v s t =
      ((s ^ 2 + t ^ 2) * (v.1 * B H H / 2) - mukaiShiftedDegree B γ v) •
          mukaiPolarizationVec B H v +
        (B (mukaiDelta γ v) H - s * B H H) • mukaiSlopeDivisor B γ v := by
  have hRe_pair :
      mukaiBilinForm B (mukaiExpRe B H γ s t) v =
        s * (v.1 * B (mukaiDelta γ v) H) - mukaiShiftedDegree B γ v -
          v.1 * ((s ^ 2 - t ^ 2) * B H H / 2) := by
    have h1 := mukaiBilinForm_mukaiExpShift hB γ
      (1, s • H, (s ^ 2 - t ^ 2) * B H H / 2)
      (v.1, v.1 • mukaiDelta γ v, mukaiShiftedDegree B γ v)
    rw [← mukaiExpRe_eq_mukaiExpShift hB H γ s t, mukaiExpShift_decomp hB γ hr] at h1
    rw [h1, mukaiBilinForm_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hB.eq H]
    ring
  have hIm_pair :
      mukaiBilinForm B (mukaiExpIm B H γ s t) v =
        t * v.1 * (B (mukaiDelta γ v) H - s * B H H) := by
    have h1 := mukaiBilinForm_mukaiExpShift hB γ
      (0, t • H, s * t * B H H)
      (v.1, v.1 • mukaiDelta γ v, mukaiShiftedDegree B γ v)
    rw [← mukaiExpIm_eq_mukaiExpShift B H γ s t, mukaiExpShift_decomp hB γ hr] at h1
    rw [h1, mukaiBilinForm_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hB.eq H]
    ring
  rw [bridgelandDivisor_def, hRe_pair, hIm_pair,
    mukaiExpRe_eq_mukaiExpShift hB H γ s t, mukaiExpIm_eq_mukaiExpShift B H γ s t,
    mukaiPolarizationVec_eq_mukaiExpShift hB H γ v, mukaiSlopeDivisor_eq_mukaiExpShift,
    ← map_smul, ← map_smul, ← map_sub, ← map_smul, ← map_smul, ← map_smul, ← map_add]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.smul_fst, Prod.fst_sub, Prod.fst_add, smul_eq_mul]
    field_simp [ht]
    ring
  · simp only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add,
      smul_zero, add_zero, smul_smul, sub_eq_add_neg, ← neg_smul, ← add_smul]
    congr 1
    field_simp [ht]
    ring
  · simp only [Prod.smul_snd, Prod.snd_sub, Prod.snd_add, smul_eq_mul]
    field_simp [ht]
    ring

/-- The Bridgeland divisor $\xi_{v, \gamma}(s, t)$ is always Mukai-orthogonal to `v`. -/
theorem mukaiBilinForm_self_bridgelandDivisor {B : LinearMap.BilinForm ℝ L} (hB : B.IsSymm)
    (H γ : L) (v : ℝ × L × ℝ) (s t : ℝ) :
    mukaiBilinForm B v (bridgelandDivisor B H γ v s t) = 0 := by
  have hSymm : (mukaiBilinForm B).IsSymm := (isSymm_mukaiBilinForm_iff B).mpr hB
  rw [bridgelandDivisor_def, map_smul, map_sub, map_smul, map_smul,
    hSymm.eq v (mukaiExpIm B H γ s t), hSymm.eq v (mukaiExpRe B H γ s t)]
  simp only [smul_eq_mul]
  ring

/-- Action of `mukaiDual` on `bridgelandDivisor`:
$\xi_{v, \gamma}(s, t)^\vee = -\xi_{v^\vee, -\gamma}(-s, t)$. -/
theorem mukaiDual_bridgelandDivisor (B : LinearMap.BilinForm ℝ L) (H γ : L) (v : ℝ × L × ℝ)
    (s t : ℝ) :
    mukaiDual (bridgelandDivisor B H γ v s t) =
      -bridgelandDivisor B H (-γ) (mukaiDual v) (-s) t := by
  have hneg : -γ + (-s) • H = -(γ + s • H) := by
    rw [neg_smul, neg_add_rev, add_comm]
  have hRe : mukaiDual (mukaiExpRe B H γ s t) = mukaiExpRe B H (-γ) (-s) t := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change -(γ + s • H) = -γ + (-s) • H
      exact hneg.symm
    · change (B (γ + s • H) (γ + s • H) - t ^ 2 * B H H) / 2 =
        (B (-γ + (-s) • H) (-γ + (-s) • H) - t ^ 2 * B H H) / 2
      rw [hneg, LinearMap.BilinForm.neg_left, LinearMap.BilinForm.neg_right, neg_neg]
  have hIm : mukaiDual (mukaiExpIm B H γ s t) = -mukaiExpIm B H (-γ) (-s) t := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    change t * B (γ + s • H) H = -(t * B (-γ + (-s) • H) H)
    rw [hneg, LinearMap.BilinForm.neg_left, mul_neg, neg_neg]
  have hpRe : mukaiBilinForm B (mukaiExpRe B H γ s t) v =
      mukaiBilinForm B (mukaiExpRe B H (-γ) (-s) t) (mukaiDual v) := by
    rw [← mukaiBilinForm_mukaiDual B, hRe]
  have hpIm : mukaiBilinForm B (mukaiExpIm B H γ s t) v =
      -mukaiBilinForm B (mukaiExpIm B H (-γ) (-s) t) (mukaiDual v) := by
    rw [← mukaiBilinForm_mukaiDual B, hIm, LinearMap.BilinForm.neg_left]
  rw [bridgelandDivisor_def, bridgelandDivisor_def, map_smul, map_sub, map_smul, map_smul,
    hRe, hIm, hpRe, hpIm]
  module

/-- **Functoriality of Bridgeland divisors under canonical Mukai isometries.** Let `f` be a
real Mukai isometry with canonical factorization
$f(T_\gamma(x, \eta, y)) = T_{\gamma'}(y r_0, -\varphi(\eta), x / r_0)$. For `r₀ ≠ 0`, `t ≠ 0`,
and `B₁ H H ≠ 0`, setting $D := r_0 \frac{B_1(H, H)}{2} (s^2 + t^2)$,
$s' := -s / D$, and $t' := t / D$, we have
$f(\xi_{v, \gamma}(s, t)) = D \cdot \xi_{f(v), \gamma'}(s', t')$ with respect to `H' = isoL H`. -/
theorem map_bridgelandDivisor_of_canonical {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℝ L₁]
    [AddCommGroup L₂] [Module ℝ L₂] {B₁ : LinearMap.BilinForm ℝ L₁}
    {B₂ : LinearMap.BilinForm ℝ L₂} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (γ : L₁) (γ' : L₂) (isoL : B₁.IsometryEquiv B₂)
    (f : (mukaiBilinForm B₁).IsometryEquiv (mukaiBilinForm B₂))
    (hf : ∀ (x : ℝ) (η : L₁) (y : ℝ),
      f (mukaiExpShift B₁ γ (x, η, y)) = mukaiExpShift B₂ γ' (y * r₀, -(isoL η), x / r₀))
    (H : L₁) (v : ℝ × L₁ × ℝ) (s : ℝ) {t : ℝ} (ht : t ≠ 0) (hH : B₁ H H ≠ 0) :
    let D : ℝ := r₀ * (B₁ H H / 2) * (s ^ 2 + t ^ 2)
    f (bridgelandDivisor B₁ H γ v s t) =
      D • bridgelandDivisor B₂ (isoL H) γ' (f v) (-s / D) (t / D) := by
  intro D
  have hst : s ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hr₀ (div_ne_zero hH two_ne_zero)) hst
  let H' : L₂ := isoL H
  have hB₂H : B₂ H' H' = B₁ H H := isoL.map_app H H
  let s' : ℝ := -s / D
  let t' : ℝ := t / D
  let α : ℝ := r₀ * (B₁ H H / 2) * (s ^ 2 - t ^ 2)
  let β : ℝ := r₀ * B₁ H H * s * t
  have hαβ : α ^ 2 + β ^ 2 = D ^ 2 := by
    dsimp only [α, β, D]
    ring
  have hfRe : f (mukaiExpRe B₁ H γ s t) =
      α • mukaiExpRe B₂ H' γ' s' t' - β • mukaiExpIm B₂ H' γ' s' t' := by
    rw [mukaiExpRe_eq_mukaiExpShift hB₁ H γ s t, hf,
      mukaiExpRe_eq_mukaiExpShift hB₂ H' γ' s' t',
      mukaiExpIm_eq_mukaiExpShift B₂ H' γ' s' t',
      ← map_smul (mukaiExpShift B₂ γ'), ← map_smul (mukaiExpShift B₂ γ'),
      ← map_sub (mukaiExpShift B₂ γ')]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, mul_one, mul_zero, sub_zero, α]
      ring
    · simp only [Prod.smul_snd, Prod.snd_sub, Prod.smul_fst, Prod.fst_sub, map_smul,
        smul_smul, H']
      rw [← sub_smul, ← neg_smul]
      congr 1
      dsimp only [α, β, s', t', D]
      field_simp [hr₀, hH, hst]
      ring
    · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hB₂H]
      dsimp only [α, β, s', t', D]
      field_simp [hr₀, hH, hst]
      ring
  have hfIm : f (mukaiExpIm B₁ H γ s t) =
      β • mukaiExpRe B₂ H' γ' s' t' + α • mukaiExpIm B₂ H' γ' s' t' := by
    rw [mukaiExpIm_eq_mukaiExpShift B₁ H γ s t, hf,
      mukaiExpRe_eq_mukaiExpShift hB₂ H' γ' s' t',
      mukaiExpIm_eq_mukaiExpShift B₂ H' γ' s' t',
      ← map_smul (mukaiExpShift B₂ γ'), ← map_smul (mukaiExpShift B₂ γ'),
      ← map_add (mukaiExpShift B₂ γ')]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, mul_one, mul_zero, add_zero, β]
      ring
    · simp only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, map_smul,
        smul_smul, H']
      rw [← add_smul, ← neg_smul]
      congr 1
      dsimp only [α, β, s', t', D]
      field_simp [hr₀, hH, hst]
      ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hB₂H]
      dsimp only [α, β, s', t', D]
      field_simp [hr₀, hH, hst]
      ring
  have hpRe : mukaiBilinForm B₁ (mukaiExpRe B₁ H γ s t) v =
      α * mukaiBilinForm B₂ (mukaiExpRe B₂ H' γ' s' t') (f v) -
        β * mukaiBilinForm B₂ (mukaiExpIm B₂ H' γ' s' t') (f v) := by
    rw [← f.map_app v (mukaiExpRe B₁ H γ s t), hfRe]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hpIm : mukaiBilinForm B₁ (mukaiExpIm B₁ H γ s t) v =
      β * mukaiBilinForm B₂ (mukaiExpRe B₂ H' γ' s' t') (f v) +
        α * mukaiBilinForm B₂ (mukaiExpIm B₂ H' γ' s' t') (f v) := by
    rw [← f.map_app v (mukaiExpIm B₁ H γ s t), hfIm]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have hDet :
      mukaiBilinForm B₁ (mukaiExpRe B₁ H γ s t) v • f (mukaiExpIm B₁ H γ s t) -
        mukaiBilinForm B₁ (mukaiExpIm B₁ H γ s t) v • f (mukaiExpRe B₁ H γ s t) =
      D ^ 2 • (mukaiBilinForm B₂ (mukaiExpRe B₂ H' γ' s' t') (f v) •
          mukaiExpIm B₂ H' γ' s' t' -
        mukaiBilinForm B₂ (mukaiExpIm B₂ H' γ' s' t') (f v) •
          mukaiExpRe B₂ H' γ' s' t') := by
    rw [hpRe, hpIm, hfRe, hfIm, ← hαβ]
    module
  rw [bridgelandDivisor_def, bridgelandDivisor_def, map_smul, map_sub, map_smul, map_smul]
  change t⁻¹ • (mukaiBilinForm B₁ (mukaiExpRe B₁ H γ s t) v • f (mukaiExpIm B₁ H γ s t) -
      mukaiBilinForm B₁ (mukaiExpIm B₁ H γ s t) v • f (mukaiExpRe B₁ H γ s t)) =
    D • t'⁻¹ • (mukaiBilinForm B₂ (mukaiExpRe B₂ H' γ' s' t') (f v) •
        mukaiExpIm B₂ H' γ' s' t' -
      mukaiBilinForm B₂ (mukaiExpIm B₂ H' γ' s' t') (f v) •
        mukaiExpRe B₂ H' γ' s' t')
  rw [hDet, smul_smul, smul_smul]
  congr 1
  dsimp only [t']
  field_simp [ht, hD]

end BridgelandDivisor

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive and negative `[Nontrivial]` witnesses for `IsPositiveMukaiVector` on
`ℤ × k3Lattice × ℤ` for any effective cone `Eff`. -/
theorem exists_isPositiveMukaiVector_and_not (Eff : Set k3Lattice) :
    (∃ v : ℤ × k3Lattice × ℤ, IsPositiveMukaiVector Eff v) ∧
      (∃ v : ℤ × k3Lattice × ℤ, ¬ IsPositiveMukaiVector Eff v) :=
  ⟨⟨(1, 0, 1), isPositiveMukaiVector_of_fst_pos Eff (by decide)⟩,
    ⟨(0, 0, 0), not_isPositiveMukaiVector_zero Eff⟩⟩

/-- Concrete `[Nontrivial]` evaluation witness for `bridgelandDivisor` on `ℝ × ℝ × ℝ` with the
degree-`2` bilinear form `B(x, y) = 2 * x * y`, `H = 1`, `γ = 0`, `v = (1, 0, -1)`, `s = 0`,
`t = 1`: `bridgelandDivisor = (0, 2, 0)` and is orthogonal to `v`. -/
theorem bridgelandDivisor_witness_real :
    let B : LinearMap.BilinForm ℝ ℝ := (2 : ℝ) • LinearMap.mul ℝ ℝ
    bridgelandDivisor B (1 : ℝ) (0 : ℝ) ((1 : ℝ), (0 : ℝ), (-1 : ℝ)) 0 1 = (0, 2, 0) ∧
      mukaiBilinForm B (1, 0, -1) (bridgelandDivisor B 1 0 (1, 0, -1) 0 1) = 0 := by
  intro B
  have hB : B.IsSymm := LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ by
    simp only [B, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]; ring
  refine ⟨?_, mukaiBilinForm_self_bridgelandDivisor hB 1 0 (1, 0, -1) 0 1⟩
  rw [bridgelandDivisor_def, mukaiExpRe_def, mukaiExpIm_def, mukaiBilinForm_apply,
    mukaiBilinForm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [B]
  · simp [B]; norm_num
  · simp [B]

end Witnesses

end AlgebraicGeometry
