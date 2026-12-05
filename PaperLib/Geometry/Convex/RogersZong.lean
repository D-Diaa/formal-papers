module

public import PaperLib.Geometry.Convex.DifferenceBody
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Geometry.Convex.NonSymmetricJohn
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalProbability

/-!
# Rogers Covering Density, the Rogers–Zong Inequality, and Convex-Body $\varepsilon$-Nets

Homothetic $\varepsilon$-nets (`Convex.IsConvexBodyEpsNet`), the Rogers–Zong factor
`Convex.rogersZongFactor`, Rogers' (1957) periodic translative covering density theorem, the
Rogers–Zong (1997) translative covering bound via periodic averaging, and the explicit
`(5 / ε) ^ n` upper bound on convex-body $\varepsilon$-nets for `32 ≤ n`.

## Main declarations

- **$\varepsilon$-nets**: `IsConvexBodyEpsNet`, `isConvexBodyEpsNet_def`, `isConvexBodyEpsNet_iff`,
  `eps_pos`, `subset_biUnion`, `mono_net`, `mono_eps_of_zero_mem`,
  `isConvexBodyEpsNet_self_singleton_zero`, `inter_sub_smul`, `image_affineEquiv`,
  `isConvexBodyEpsNet_image_affineEquiv_iff`, `isConvexBodyEpsNet_vadd_iff`,
  `isConvexBodyEpsNet_symmUnitCube_one`, `isConvexBodyEpsNet_Icc_half`,
  `not_isConvexBodyEpsNet_empty`, `not_isConvexBodyEpsNet_of_nonpos`,
  `not_isConvexBodyEpsNet_symmUnitCube_singleton_half`.
- **Rogers–Zong factor & covering**: `rogersZongFactor`, `rogersZongFactor_def`,
  `rogersZongFactor_zero`, `rogersZongFactor_one`, `rogersZongFactor_pos`,
  `rogersZongFactor_nonneg`, `exists_periodic_cover_rogers`, `exists_finset_cover_rogers_zong`,
  `exists_finset_isConvexBodyEpsNet_rogers_zong`.
- **Asymptotic `(5 / ε) ^ n` bound**: `epsNetDimThreshold`, `epsNetDimThreshold_def`,
  `rogersZong_epsNet_bound_le_five_div_pow`, `exists_finset_isConvexBodyEpsNet_card_le`,
  `eventually_exists_finset_isConvexBodyEpsNet_card_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise ProbabilityTheory

namespace Convex

/-! ### Convex-body `ε`-nets -/

section EpsNet
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- A set `N ⊆ E` is a homothetic `ε`-net for `K ⊆ E` if `0 < ε` and the translates
`x +ᵥ (ε • K)` (`x ∈ N`) cover `K`. -/
def IsConvexBodyEpsNet (K : Set E) (ε : ℝ) (N : Set E) : Prop :=
  0 < ε ∧ K ⊆ ⋃ x ∈ N, (x +ᵥ (ε • K))

theorem isConvexBodyEpsNet_def (K : Set E) (ε : ℝ) (N : Set E) :
    IsConvexBodyEpsNet K ε N = (0 < ε ∧ K ⊆ ⋃ x ∈ N, (x +ᵥ (ε • K))) := rfl

@[simp, grind =]
theorem isConvexBodyEpsNet_iff {K : Set E} {ε : ℝ} {N : Set E} :
    IsConvexBodyEpsNet K ε N ↔ 0 < ε ∧ K ⊆ ⋃ x ∈ N, (x +ᵥ (ε • K)) := Iff.rfl

theorem IsConvexBodyEpsNet.eps_pos {K : Set E} {ε : ℝ} {N : Set E}
    (h : IsConvexBodyEpsNet K ε N) : 0 < ε := h.1

theorem IsConvexBodyEpsNet.subset_biUnion {K : Set E} {ε : ℝ} {N : Set E}
    (h : IsConvexBodyEpsNet K ε N) : K ⊆ ⋃ x ∈ N, (x +ᵥ (ε • K)) := h.2

theorem IsConvexBodyEpsNet.mono_net {K : Set E} {ε : ℝ} {N₁ N₂ : Set E}
    (h : IsConvexBodyEpsNet K ε N₁) (hsub : N₁ ⊆ N₂) : IsConvexBodyEpsNet K ε N₂ :=
  ⟨h.1, h.2.trans (biUnion_subset_biUnion_left hsub)⟩

/-- Increasing `ε` preserves `IsConvexBodyEpsNet` when `K` is convex and contains `0`. -/
theorem IsConvexBodyEpsNet.mono_eps_of_zero_mem {K : Set E} (hKc : Convex ℝ K)
    (h0 : (0 : E) ∈ K) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {N : Set E}
    (h : IsConvexBodyEpsNet K ε₁ N) : IsConvexBodyEpsNet K ε₂ N := by
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le h.1 hε
  refine ⟨hε₂, fun y hy ↦ ?_⟩
  obtain ⟨x, hxN, _, ⟨k, hk, rfl⟩, hyx⟩ := mem_iUnion₂.mp (h.2 hy)
  refine mem_iUnion₂.mpr ⟨x, hxN, ε₁ • k, ⟨(ε₁ / ε₂) • k + (1 - ε₁ / ε₂) • 0,
    hKc hk h0 (div_nonneg h.1.le hε₂.le) (sub_nonneg.mpr ((div_le_one hε₂).mpr hε))
      (add_sub_cancel _ _), ?_⟩, hyx⟩
  change ε₂ • ((ε₁ / ε₂) • k + (1 - ε₁ / ε₂) • 0) = ε₁ • k
  rw [smul_zero, add_zero, smul_smul, mul_div_cancel₀ _ hε₂.ne']

/-- `{0}` is always a `1`-net for any set `K`. -/
theorem isConvexBodyEpsNet_self_singleton_zero (K : Set E) :
    IsConvexBodyEpsNet K 1 ({0} : Set E) := ⟨zero_lt_one, fun _ hx ↦ by simp [hx]⟩

/-- Pruning `N` to `N ∩ (K - ε • K)` preserves `IsConvexBodyEpsNet`. -/
theorem IsConvexBodyEpsNet.inter_sub_smul {K : Set E} {ε : ℝ} {N : Set E}
    (h : IsConvexBodyEpsNet K ε N) : IsConvexBodyEpsNet K ε (N ∩ (K - ε • K)) := by
  refine ⟨h.1, fun y hy ↦ ?_⟩
  obtain ⟨x, hxN, _, ⟨k, hk, rfl⟩, hyx⟩ := mem_iUnion₂.mp (h.2 hy)
  exact mem_iUnion₂.mpr ⟨x, ⟨hxN, y, hy, ε • k, ⟨k, hk, rfl⟩,
    by dsimp only; rw [← show x + ε • k = y from hyx, add_sub_cancel_right]⟩,
    ⟨ε • k, ⟨k, hk, rfl⟩, hyx⟩⟩

private theorem affineEquiv_apply_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (u : E) : e u = e.linear u + e 0 := by
  simpa [vadd_eq_add] using e.map_vadd (0 : E) u

/-- An affine equivalence `e : E ≃ᵃ[ℝ] F` maps an `ε`-net `N` of `K` to
`(-(ε • e 0)) +ᵥ (e '' N)` for `e '' K`. -/
theorem IsConvexBodyEpsNet.image_affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set E} {ε : ℝ} {N : Set E} (h : IsConvexBodyEpsNet K ε N) (e : E ≃ᵃ[ℝ] F) :
    IsConvexBodyEpsNet (e '' K) ε ((-(ε • e 0)) +ᵥ (e '' N)) := by
  refine ⟨h.1, ?_⟩; rintro _ ⟨k, hk, rfl⟩
  obtain ⟨x, hxN, _, ⟨k', hk', rfl⟩, heq⟩ := mem_iUnion₂.mp (h.2 hk)
  refine mem_iUnion₂.mpr ⟨-(ε • e 0) + e x, ⟨e x, ⟨x, hxN, rfl⟩, rfl⟩,
    ε • e k', ⟨e k', ⟨k', hk', rfl⟩, rfl⟩, ?_⟩
  change -(ε • e 0) + e x + ε • e k' = e k
  rw [← show x + ε • k' = k from heq, affineEquiv_apply_eq e (x + ε • k'), map_add, map_smul,
    affineEquiv_apply_eq e x, affineEquiv_apply_eq e k', smul_add]; abel

/-- An affine equivalence preserves `IsConvexBodyEpsNet` bidirectionally. -/
@[grind =]
theorem isConvexBodyEpsNet_image_affineEquiv_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set E} {ε : ℝ} {N : Set E} (e : E ≃ᵃ[ℝ] F) :
    IsConvexBodyEpsNet (e '' K) ε ((-(ε • e 0)) +ᵥ (e '' N)) ↔
      IsConvexBodyEpsNet K ε N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineEquiv e⟩
  have hback := h.image_affineEquiv e.symm
  have he0 : e.symm.linear (e 0) = -e.symm 0 :=
    eq_neg_of_add_eq_zero_left (by rw [← affineEquiv_apply_eq, e.symm_apply_apply])
  have hpt (x : E) : -(ε • e.symm 0) + e.symm (-(ε • e 0) + e x) = x := by
    rw [affineEquiv_apply_eq e.symm (-(ε • e 0) + e x), map_add, map_neg, map_smul, he0,
      smul_neg, neg_neg, show -(ε • e.symm 0) + (ε • e.symm 0 + e.symm.linear (e x) + e.symm 0) =
      e.symm.linear (e x) + e.symm 0 by abel, ← affineEquiv_apply_eq, e.symm_apply_apply]
  have hN : (-(ε • e.symm 0)) +ᵥ (e.symm '' ((-(ε • e 0)) +ᵥ (e '' N))) = N := Set.ext fun u ↦
    ⟨fun ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, hu⟩ ↦
      (show x = u from (hpt x).symm.trans hu) ▸ hx,
     fun hu ↦ ⟨_, ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, hpt u⟩⟩
  rwa [show e.symm '' (e '' K) = K by ext u; simp, hN] at hback

/-- Translating `K` by `v` translates the net centers by `(1 - ε) • v`. -/
@[grind =]
theorem isConvexBodyEpsNet_vadd_iff {K : Set E} {ε : ℝ} {N : Set E} (v : E) :
    IsConvexBodyEpsNet (v +ᵥ K) ε (((1 - ε) • v) +ᵥ N) ↔ IsConvexBodyEpsNet K ε N := by
  let e := AffineEquiv.constVAdd ℝ E v
  have h := isConvexBodyEpsNet_image_affineEquiv_iff (K := K) (ε := ε) (N := N) e
  have hK : e '' K = v +ᵥ K := Set.ext fun _ ↦ by
    simp only [e, AffineEquiv.constVAdd_apply, mem_image, mem_vadd_set, vadd_eq_add]
  have hN : (-(ε • e 0)) +ᵥ (e '' N) = ((1 - ε) • v) +ᵥ N := Set.ext fun _ ↦ by
    simp only [e, AffineEquiv.constVAdd_apply, mem_vadd_set, mem_image, vadd_eq_add, sub_smul,
      one_smul]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, heq⟩ ↦ ⟨y, hy, by rw [← heq]; abel_nf⟩,
      fun ⟨y, hy, heq⟩ ↦ ⟨v + y, ⟨y, hy, rfl⟩, by rw [← heq]; abel_nf⟩⟩
  rwa [hK, hN] at h

/-- Negative witness: `∅` is never an `ε`-net for a nonempty set `K`. -/
theorem not_isConvexBodyEpsNet_empty {K : Set E} (hK : K.Nonempty) (ε : ℝ) :
    ¬ IsConvexBodyEpsNet K ε ∅ := fun ⟨_, hsub⟩ ↦ let ⟨_, hx⟩ := hK; by simpa using hsub hx

/-- Negative witness: no set is an `ε`-net when `ε ≤ 0`. -/
theorem not_isConvexBodyEpsNet_of_nonpos (K : Set E) {ε : ℝ} (hε : ε ≤ 0) (N : Set E) :
    ¬ IsConvexBodyEpsNet K ε N := fun h ↦ hε.not_gt h.1

/-- Positive witness: `{0}` is a `1`-net for the symmetric unit cube `symmUnitCube n`. -/
theorem isConvexBodyEpsNet_symmUnitCube_one (n : ℕ) :
    IsConvexBodyEpsNet (symmUnitCube n) 1 ({0} : Set (EuclideanSpace ℝ (Fin n))) :=
  isConvexBodyEpsNet_self_singleton_zero (symmUnitCube n)

/-- Positive witness: `{-1 / 2, 1 / 2}` is a `(1 / 2)`-net for `[-1, 1] ⊆ ℝ`. -/
theorem isConvexBodyEpsNet_Icc_half :
    IsConvexBodyEpsNet (Set.Icc (-1 : ℝ) 1) (1 / 2) ({-1 / 2, 1 / 2} : Set ℝ) := by
  refine ⟨by norm_num, fun x hx ↦ ?_⟩
  by_cases h0 : x ≤ 0
  · exact mem_iUnion₂.mpr ⟨-1 / 2, Or.inl rfl, x + 1 / 2,
      ⟨2 * x + 1, ⟨by linarith [hx.1], by linarith⟩, by norm_num; ring⟩, by dsimp; ring⟩
  · exact mem_iUnion₂.mpr ⟨1 / 2, Or.inr rfl, x - 1 / 2,
      ⟨2 * x - 1, ⟨by linarith, by linarith [hx.2]⟩, by norm_num; ring⟩, by dsimp; ring⟩

/-- Negative witness: in positive dimension (`[NeZero n]`), no singleton `{x}` is a `(1 / 2)`-net
for the symmetric unit cube `[-1, 1]^n`. -/
theorem not_isConvexBodyEpsNet_symmUnitCube_singleton_half (n : ℕ) [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) : ¬ IsConvexBodyEpsNet (symmUnitCube n) (1 / 2) {x} := by
  rintro ⟨_, hsub⟩; let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hmem (c : ℝ) (hc : |c| ≤ 1) : ∃ k ∈ symmUnitCube n, x i₀ + (1 / 2 : ℝ) * k i₀ = c := by
    obtain ⟨_, ⟨k, hk, rfl⟩, heq⟩ :
        WithLp.toLp 2 (fun _ ↦ c) ∈ x +ᵥ ((1 / 2 : ℝ) • symmUnitCube n) := by
      simpa using hsub (mem_symmUnitCube_iff.mpr (fun _ ↦ by simpa using hc) :
        WithLp.toLp 2 (fun _ ↦ c) ∈ _)
    exact ⟨k, hk, by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) heq⟩
  obtain ⟨k₁, hk₁, hc₁⟩ := hmem 1 (by norm_num); obtain ⟨k₂, hk₂, hc₂⟩ := hmem (-1) (by norm_num)
  linarith [(abs_le.mp (mem_symmUnitCube_iff.mp hk₁ i₀)).2,
    (abs_le.mp (mem_symmUnitCube_iff.mp hk₂ i₀)).1]
end EpsNet

/-! ### The Rogers–Zong factor and density parameter bounds -/

section RogersZongFactor
/-- The Rogers–Zong dimensional covering density factor
`θ(n) = n * log n + n * log (log n) + 5 * n`. -/
noncomputable def rogersZongFactor (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log n + (n : ℝ) * Real.log (Real.log n) + 5 * n

theorem rogersZongFactor_def (n : ℕ) :
    rogersZongFactor n = (n : ℝ) * Real.log n + (n : ℝ) * Real.log (Real.log n) + 5 * n := rfl

@[simp, grind =]
theorem rogersZongFactor_zero : rogersZongFactor 0 = 0 := by simp [rogersZongFactor]

@[simp, grind =]
theorem rogersZongFactor_one : rogersZongFactor 1 = 5 := by simp [rogersZongFactor]

private theorem log_log_two_gt : (-0.5 : ℝ) < Real.log (Real.log 2) := by
  have h2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle := Real.log_inv (Real.log 2) ▸
    Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < Real.log 2))
  linarith [inv_strictAnti₀ (by norm_num) h2, show (0.69 : ℝ)⁻¹ < 1.5 by norm_num]

/-- For every nonzero dimension `n`, `0 < rogersZongFactor n`. -/
theorem rogersZongFactor_pos {n : ℕ} (hn : n ≠ 0) : 0 < rogersZongFactor n := by
  rcases eq_or_ne n 1 with rfl | h1; · norm_num
  rcases eq_or_ne n 2 with rfl | h2
  · rw [rogersZongFactor_def]; push_cast; linarith [Real.log_two_gt_d9, log_log_two_gt]
  have hlog : 1 < Real.log n := lt_of_lt_of_le (by linarith [Real.log_three_gt_d9])
    (Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ n by omega)))
  rw [rogersZongFactor_def]; nlinarith [Real.log_pos hlog, show (0 : ℝ) < n by positivity]

/-- For every dimension `n`, `0 ≤ rogersZongFactor n`. -/
theorem rogersZongFactor_nonneg (n : ℕ) : 0 ≤ rogersZongFactor n :=
  if hn : n = 0 then by simp [hn] else (rogersZongFactor_pos hn).le

private theorem exists_rogers_density_param {n : ℕ} (hn : 2 ≤ n) :
    ∃ r ρ : ℝ, 0 < r ∧ r < 1 / 2 ∧ r * (n + 1 : ℝ) ≤ 1 ∧ 0 < ρ ∧
      ρ + r⁻¹ ^ n * Real.exp (-ρ * (1 - r) ^ n) < rogersZongFactor n := by
  suffices ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ r * (n + 1 : ℝ) ≤ 1 ∧
      (1 + (n : ℝ) * Real.log ((1 - r) / r)) / (1 - r) ^ n < rogersZongFactor n by
    obtain ⟨r, hr0, hr2, hrm, hlt⟩ := this; have h1r : 0 < 1 - r := by linarith
    refine ⟨r, (n : ℝ) * Real.log ((1 - r) / r) / (1 - r) ^ n, hr0, hr2, hrm,
      div_pos (mul_pos (by positivity) (Real.log_pos (by rw [one_lt_div hr0]; linarith)))
        (pow_pos h1r n), ?_⟩
    rw [show -((n : ℝ) * Real.log ((1 - r) / r) / (1 - r) ^ n) * (1 - r) ^ n =
        -Real.log (((1 - r) / r) ^ n) by rw [Real.log_pow]; field_simp [(pow_pos h1r n).ne'],
      Real.exp_neg, Real.exp_log (pow_pos (div_pos h1r hr0) n), div_pow, inv_div, inv_pow]
    rwa [show (n : ℝ) * Real.log ((1 - r) / r) / (1 - r) ^ n + (r ^ n)⁻¹ * (r ^ n / (1 - r) ^ n) =
      (1 + (n : ℝ) * Real.log ((1 - r) / r)) / (1 - r) ^ n by
      field_simp [(pow_pos hr0 n).ne', (pow_pos h1r n).ne']; ring]
  rcases eq_or_ne n 2 with rfl | h2
  · refine ⟨1 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [rogersZongFactor_def]; norm_num
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, log_log_two_gt]
  rcases eq_or_ne n 3 with rfl | h3
  · refine ⟨1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [rogersZongFactor_def]; norm_num
    linarith [Real.log_three_gt_d9, Real.log_three_lt_d9,
      Real.log_pos (by linarith [Real.log_three_gt_d9] : 1 < Real.log 3)]
  rcases eq_or_ne n 4 with rfl | h4
  · refine ⟨1 / 5, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [rogersZongFactor_def]; norm_num
    linarith [Real.log_four_eq, Real.log_two_gt_d9, Real.log_two_lt_d9,
      Real.log_pos (by linarith [Real.log_four_eq, Real.log_two_gt_d9] : 1 < Real.log 4)]
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  set L : ℝ := Real.log n
  have hL_gt : (3 / 2 : ℝ) < L :=
    lt_of_lt_of_le (by linarith [Real.log_five_gt_d9]) (Real.log_le_log (by norm_num) hn5)
  have hL_pos : 0 < L := by linarith
  set r : ℝ := 1 / ((n : ℝ) * L); have hr_pos : 0 < r := by positivity
  have hr2 : r < 1 / 2 := (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
  refine ⟨r, hr_pos, hr2, by
    rw [show r = ((n : ℝ) * L)⁻¹ from one_div _, inv_mul_le_iff₀ (by positivity)]; nlinarith, ?_⟩
  have hbern : 1 - 1 / L ≤ (1 - r) ^ n := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -r) n
    have : (n : ℝ) * (-r) = -(1 / L) := by simp only [r]; field_simp [hn_pos.ne', hL_pos.ne']
    linarith [show (1 + -r) ^ n = (1 - r) ^ n by ring]
  have hlog_ratio : Real.log ((1 - r) / r) < L + Real.log L := by
    have : (1 - r) / r = (n : ℝ) * L - 1 := by simp only [r]; field_simp [hn_pos.ne', hL_pos.ne']
    simpa [Real.log_mul hn_pos.ne' hL_pos.ne'] using
      Real.log_lt_log (div_pos (by linarith) hr_pos) (by linarith : (1 - r) / r < (n : ℝ) * L)
  have hll_div : Real.log L / L ≤ 10 / 27 := by
    have hlogL := Real.log_le_sub_one_of_pos (div_pos hL_pos (Real.exp_pos 1))
    rw [Real.log_div hL_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlogL
    have : (1 : ℝ) / Real.exp 1 < 10 / 27 :=
      (div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
    rw [div_le_iff₀ hL_pos]; nlinarith [show L * (1 / Real.exp 1) = L / Real.exp 1 by ring]
  have h5_div : 5 / L < 10 / 3 := (div_lt_div_iff₀ hL_pos (by norm_num)).mpr (by linarith)
  have h1_div : 1 / (n : ℝ) ≤ 1 / 5 := (div_le_div_iff₀ hn_pos (by norm_num)).mpr (by linarith)
  have hdiff : (1 - 1 / L) * rogersZongFactor n - (1 + (n : ℝ) * L + (n : ℝ) * Real.log L) =
      (n : ℝ) * (4 - 1 / n - Real.log L / L - 5 / L) := by
    rw [rogersZongFactor_def]; field_simp [hn_pos.ne', hL_pos.ne']; ring
  rw [div_lt_iff₀ (pow_pos (by linarith : 0 < 1 - r) n)]
  have := mul_pos hn_pos (by linarith : 0 < 4 - 1 / (n : ℝ) - Real.log L / L - 5 / L)
  nlinarith [mul_le_mul_of_nonneg_right hbern (rogersZongFactor_pos (by omega : n ≠ 0)).le]
end RogersZongFactor

/-! ### Periodic lattice tiling and averaging on `[0, L)^n` -/

section PeriodicTiling
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev latticeVec (n : ℕ) (L : ℝ) (z : Fin n → ℤ) : Euc n :=
  L • WithLp.toLp 2 (Int.cast ∘ z : Fin n → ℝ)

private theorem latticeVec_add {n : ℕ} (L : ℝ) (z₁ z₂ : Fin n → ℤ) :
    latticeVec n L (z₁ + z₂) = latticeVec n L z₁ + latticeVec n L z₂ := by ext i; simp [mul_add]

private theorem latticeVec_neg {n : ℕ} (L : ℝ) (z : Fin n → ℤ) :
    latticeVec n L (-z) = -latticeVec n L z := by ext i; simp

private theorem latticeVec_sub {n : ℕ} (L : ℝ) (z₁ z₂ : Fin n → ℤ) :
    latticeVec n L (z₁ - z₂) = latticeVec n L z₁ - latticeVec n L z₂ := by ext i; simp [mul_sub]

private theorem latticeVec_zero {n : ℕ} (L : ℝ) : latticeVec n L 0 = 0 := by ext i; simp

private def fundBox (n : ℕ) (L : ℝ) : Set (Euc n) := {x | ∀ i : Fin n, x i ∈ Set.Ico (0 : ℝ) L}

private theorem fundBox_eq_preimage (n : ℕ) (L : ℝ) :
    fundBox n L = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin n ↦ Set.Ico (0 : ℝ) L) := by
  ext x; simp only [fundBox, mem_ofPred_eq, mem_preimage, mem_univ_pi]; rfl

private theorem measurableSet_fundBox (n : ℕ) (L : ℝ) : MeasurableSet (fundBox n L) :=
  fundBox_eq_preimage n L ▸ (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

private theorem volume_fundBox (n : ℕ) (L : ℝ) : volume (fundBox n L) = ENNReal.ofReal L ^ n := by
  rw [fundBox_eq_preimage, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin n)).measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    volume_pi, Measure.pi_pi]; simp [Real.volume_Ico, sub_zero]

private theorem volumeReal_fundBox (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    volume.real (fundBox n L) = L ^ n := by
  rw [measureReal_def, volume_fundBox n L, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL]

private theorem volume_fundBox_ne_zero (n : ℕ) {L : ℝ} (hL : 0 < L) : volume (fundBox n L) ≠ 0 :=
  volume_fundBox n L ▸ pow_ne_zero n (ENNReal.ofReal_pos.mpr hL).ne'

private theorem volume_fundBox_ne_top (n : ℕ) (L : ℝ) : volume (fundBox n L) ≠ ∞ :=
  volume_fundBox n L ▸ ENNReal.pow_ne_top ENNReal.ofReal_ne_top

private theorem iUnion_vadd_fundBox {n : ℕ} {L : ℝ} (hL : 0 < L) :
    ⋃ z : Fin n → ℤ, (latticeVec n L z +ᵥ fundBox n L) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_; let z : Fin n → ℤ := fun i ↦ ⌊x i / L⌋
  refine Set.mem_iUnion.mpr ⟨z, x - latticeVec n L z, fun i ↦ ⟨?_, ?_⟩, by simp⟩
  · change 0 ≤ x i - L * (z i : ℝ); linarith [(le_div_iff₀' hL).mp (Int.floor_le (x i / L))]
  · change x i - L * (z i : ℝ) < L; linarith [(div_lt_iff₀' hL).mp (Int.lt_floor_add_one (x i / L))]

private theorem pairwise_disjoint_vadd_fundBox {n : ℕ} {L : ℝ} (hL : 0 < L) :
    Pairwise fun z₁ z₂ : Fin n → ℤ ↦
      Disjoint (latticeVec n L z₁ +ᵥ fundBox n L) (latticeVec n L z₂ +ᵥ fundBox n L) := by
  intro z₁ z₂ hne
  refine Set.disjoint_left.mpr fun _ ⟨q₁, hq₁, h1⟩ ⟨q₂, hq₂, h2⟩ ↦ hne (funext fun i ↦ ?_)
  have hi : L * (z₂ i : ℝ) + q₂ i = L * (z₁ i : ℝ) + q₁ i := by
    simpa using congr_arg (fun v : Euc n ↦ v i) (h2.trans h1.symm)
  have : (-1 : ℤ) < z₂ i - z₁ i ∧ z₂ i - z₁ i < 1 :=
    ⟨by exact_mod_cast (by push_cast; nlinarith [(hq₁ i).1, (hq₂ i).2] :
        (-1 : ℝ) < (z₂ i - z₁ i : ℤ)),
     by exact_mod_cast (by push_cast; nlinarith [(hq₁ i).2, (hq₂ i).1] :
        ((z₂ i - z₁ i : ℤ) : ℝ) < 1)⟩
  omega

private theorem lintegral_eq_lintegral_fundBox_tsum {n : ℕ} {L : ℝ} (hL : 0 < L)
    {f : Euc n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ q in fundBox n L, ∑' z : Fin n → ℤ, f (q + latticeVec n L z) := by
  have hmt (z : Fin n → ℤ) := (measurableSet_fundBox n L).const_vadd (latticeVec n L z)
  have h1 : ∫⁻ x, f x = ∑' z : Fin n → ℤ, ∫⁻ x in (latticeVec n L z +ᵥ fundBox n L), f x := by
    rw [← lintegral_iUnion hmt (pairwise_disjoint_vadd_fundBox hL), iUnion_vadd_fundBox hL,
      Measure.restrict_univ]
  rw [h1]; refine (tsum_congr fun z ↦ ?_).trans
    (lintegral_tsum fun _ ↦ (hf.comp (measurable_id.add measurable_const)).aemeasurable).symm
  rw [← lintegral_indicator (hmt z), ← lintegral_add_right_eq_self _ (latticeVec n L z),
    ← lintegral_indicator (measurableSet_fundBox n L)]
  refine lintegral_congr fun q ↦ ?_; by_cases hq : q ∈ fundBox n L
  · rw [indicator_of_mem hq, indicator_of_mem (⟨q, hq, by change latticeVec n L z + q = _; abel⟩ :
      q + latticeVec n L z ∈ latticeVec n L z +ᵥ fundBox n L)]; rfl
  · rw [indicator_of_notMem hq, indicator_of_notMem]; rintro ⟨q', hq', heq⟩
    exact hq (add_left_cancel (show latticeVec n L z + q' = latticeVec n L z + q from
      heq.trans (add_comm _ _)) ▸ hq')

private def perSet (n : ℕ) (L : ℝ) (A : Set (Euc n)) : Set (Euc n) :=
  ⋃ z : Fin n → ℤ, (latticeVec n L z +ᵥ A)

private theorem mem_perSet_iff {n : ℕ} {L : ℝ} {A : Set (Euc n)} {x : Euc n} :
    x ∈ perSet n L A ↔ ∃ z : Fin n → ℤ, x - latticeVec n L z ∈ A := by
  simp only [perSet, mem_iUnion, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨z, a, ha, h⟩ ↦ ⟨z, by rwa [← h, add_sub_cancel_left]⟩,
    fun ⟨z, ha⟩ ↦ ⟨z, x - latticeVec n L z, ha, add_sub_cancel _ _⟩⟩

private theorem measurableSet_perSet {n : ℕ} {L : ℝ} {A : Set (Euc n)} (hA : MeasurableSet A) :
    MeasurableSet (perSet n L A) := MeasurableSet.iUnion fun _ ↦ hA.const_vadd _

private theorem mem_perSet_vadd_symm {n : ℕ} {L : ℝ} {A : Set (Euc n)} (x y : Euc n) :
    x ∈ perSet n L (y +ᵥ A) ↔ y ∈ perSet n L (x +ᵥ (-A)) := by
  suffices ∀ {B : Set (Euc n)} {u v : Euc n},
      u ∈ perSet n L (v +ᵥ B) → v ∈ perSet n L (u +ᵥ (-B)) from
    ⟨this, fun h ↦ by simpa only [neg_neg] using this h⟩
  intro B u v h; obtain ⟨z, a, ha, heq⟩ := mem_perSet_iff.mp h
  exact mem_perSet_iff.mpr ⟨-z, -a, by simpa using ha, by
    change u + -a = v - latticeVec n L (-z)
    rw [latticeVec_neg, sub_neg_eq_add, eq_add_of_sub_eq (show u - latticeVec n L z = v + a from
      heq.symm)]; abel⟩

private theorem volume_fundBox_inter_perSet {n : ℕ} {L : ℝ} (hL : 0 < L) {A : Set (Euc n)}
    (hA : MeasurableSet A) (hdisj : ∀ a ∈ A, ∀ b ∈ A, ∀ i : Fin n, |a i - b i| < L) :
    volume (fundBox n L ∩ perSet n L A) = volume A := by
  have htile := lintegral_indicator_one hA ▸ lintegral_eq_lintegral_fundBox_tsum hL
    (f := A.indicator (1 : Euc n → ℝ≥0∞)) (measurable_const.indicator hA)
  rw [show volume (fundBox n L ∩ perSet n L A) =
      ∫⁻ q in fundBox n L, (perSet n L A).indicator (1 : Euc n → ℝ≥0∞) q by
        rw [lintegral_indicator_one (measurableSet_perSet hA),
          Measure.restrict_apply (measurableSet_perSet hA), inter_comm], htile]
  refine setLIntegral_congr_fun (measurableSet_fundBox n L) fun q _ ↦ ?_
  by_cases hmem : q ∈ perSet n L A
  · rw [indicator_of_mem hmem]; obtain ⟨z₀, hz₀⟩ := mem_perSet_iff.mp hmem
    have huniq (z : Fin n → ℤ) (hz : q + latticeVec n L z ∈ A) : z = -z₀ := funext fun i ↦ by
      have hbd := hdisj _ hz _ hz₀ i
      rw [show (q + latticeVec n L z) i - (q - latticeVec n L z₀) i = L * ((z i + z₀ i : ℤ) : ℝ) by
        change (q i + L * (z i : ℝ)) - (q i - L * (z₀ i : ℝ)) = _; push_cast; ring,
        abs_mul, abs_of_pos hL] at hbd
      have hlt := abs_lt.mp (by nlinarith : |((z i + z₀ i : ℤ) : ℝ)| < 1)
      have : (-1 : ℤ) < z i + z₀ i ∧ z i + z₀ i < 1 :=
        ⟨by exact_mod_cast hlt.1, by exact_mod_cast hlt.2⟩
      change z i = -(z₀ i); omega
    rw [tsum_congr fun z ↦ show A.indicator (1 : Euc n → ℝ≥0∞) (q + latticeVec n L z) =
      if z = -z₀ then 1 else 0 by
        split_ifs with hz
        · subst hz; rw [latticeVec_neg, ← sub_eq_add_neg, indicator_of_mem hz₀]; rfl
        · exact indicator_of_notMem (fun h ↦ hz (huniq z h)) _, tsum_ite_eq]; rfl
  · rw [indicator_of_notMem hmem]
    exact (tsum_eq_zero_iff.mpr fun z ↦ indicator_of_notMem (fun hz ↦
      hmem (mem_perSet_iff.mpr ⟨-z, by rwa [latticeVec_neg, sub_neg_eq_add]⟩)) _).symm

private theorem volume_fundBox_inter_perSet_vadd {n : ℕ} {L : ℝ} (hL : 0 < L) {A : Set (Euc n)}
    (hA : MeasurableSet A) (hdisj : ∀ a ∈ A, ∀ b ∈ A, ∀ i : Fin n, |a i - b i| < L) (p : Euc n) :
    volume (fundBox n L ∩ perSet n L (p +ᵥ A)) = volume A := by
  rw [volume_fundBox_inter_perSet hL (hA.const_vadd p) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ i
    simpa [vadd_eq_add] using hdisj a ha b hb i), measure_vadd]

private theorem exists_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} {c : ℝ≥0∞} (hf : Measurable f)
    (hc : c ≠ ∞) (hle : ∫⁻ a, f a ∂μ ≤ c) : ∃ a, f a ≤ c := by
  by_contra h; push Not at h
  have hsub : Measurable fun a ↦ f a - c := hf.sub measurable_const
  have hpos : 0 < ∫⁻ a, (f a - c) ∂μ := by
    rw [lintegral_pos_iff_support hsub, show Function.support (fun a ↦ f a - c) = Set.univ from
      Set.eq_univ_iff_forall.mpr fun a ↦ (tsub_pos_iff_lt.mpr (h a)).ne']; simp
  exact ((by rw [lintegral_congr fun a ↦ (add_tsub_cancel_of_le (h a).le).symm,
    lintegral_add_left measurable_const]; simp :
    ∫⁻ a, f a ∂μ = c + ∫⁻ a, (f a - c) ∂μ) ▸ ENNReal.lt_add_right hc hpos.ne').not_ge hle
end PeriodicTiling

/-! ### Rogers (1957) translative covering density theorem -/

section RogersDensity
private theorem exists_periodic_cover_rogers_one {K : Set (Euc 1)} (hK : IsConvexBody K) :
    ∃ L > 0, ∃ S : Finset (Euc 1),
      (∀ x : Euc 1, ∃ z : Fin 1 → ℤ, ∃ s ∈ S,
        x ∈ (s + L • WithLp.toLp 2 (Int.cast ∘ z : Fin 1 → ℝ)) +ᵥ K) ∧
      (S.card : ℝ) * volume.real K ≤ rogersZongFactor 1 * L ^ 1 := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1); let I : Set ℝ := p '' K
  have hIcpt : IsCompact I := hK.isCompact.image p.continuous
  let a := sInf I; let b := sSup I
  have ha := hIcpt.isClosed.csInf_mem (hK.nonempty.image _) hIcpt.isBounded.bddBelow
  have hb := hIcpt.isClosed.csSup_mem (hK.nonempty.image _) hIcpt.isBounded.bddAbove
  have hI_eq : I = Set.Icc a b := Set.ext fun _ ↦
    ⟨fun ht ↦ ⟨csInf_le hIcpt.isBounded.bddBelow ht, le_csSup hIcpt.isBounded.bddAbove ht⟩,
      fun ht ↦ (hK.convex.linear_image p.toLinearMap).ordConnected.out ha hb ht⟩
  have hK_eq : K = (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc a b) := Set.ext fun x ↦
    ⟨fun hx i _ ↦ (Subsingleton.elim i 0).symm ▸ hI_eq ▸ ⟨x, hx, rfl⟩, fun hx ↦ by
      obtain ⟨y, hy, hyx⟩ := hI_eq.symm ▸ hx 0 trivial
      exact (show y = x by ext i; rw [Subsingleton.elim i 0]; exact hyx) ▸ hy⟩
  have hvol : volume.real K = b - a := by
    rw [measureReal_def, hK_eq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 1)).measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      volume_pi, Measure.pi_pi]
    simpa [Real.volume_Icc] using
      ENNReal.toReal_ofReal (sub_nonneg.mpr (csInf_le hIcpt.isBounded.bddBelow hb))
  have hL : 0 < b - a := hvol ▸ hK.volumeReal_pos
  refine ⟨b - a, hL, {0}, fun x ↦ ?_, by simp [hvol, rogersZongFactor_one]; linarith⟩
  let z : Fin 1 → ℤ := fun _ ↦ ⌊(x 0 - a) / (b - a)⌋
  refine ⟨z, 0, Finset.mem_singleton_self 0, x - latticeVec 1 (b - a) z, ?_, by simp⟩
  rw [hK_eq]; intro i _; obtain rfl : i = 0 := Subsingleton.elim i 0
  exact ⟨by change a ≤ x 0 - (b - a) * (z 0 : ℝ)
            linarith [(le_div_iff₀' hL).mp (Int.floor_le ((x 0 - a) / (b - a)))],
         by change x 0 - (b - a) * (z 0 : ℝ) ≤ b
            linarith [(div_lt_iff₀' hL).mp (Int.lt_floor_add_one ((x 0 - a) / (b - a)))]⟩

private theorem exists_random_uncovered_le {n : ℕ} (m : ℕ) {L : ℝ} (hL : 0 < L)
    {B : Set (Euc n)} (hB : MeasurableSet B)
    (hdisj : ∀ a ∈ B, ∀ b ∈ B, ∀ i : Fin n, |a i - b i| < L) :
    ∃ y : Fin m → Euc n, volume.real (fundBox n L \ ⋃ i : Fin m, perSet n L (y i +ᵥ B)) ≤
      L ^ n * (1 - volume.real B / L ^ n) ^ m := by
  let Q := fundBox n L; let μ : Measure (Euc n) := volume[|Q]
  have hQ0 := volume_fundBox_ne_zero n hL; have hQtop := volume_fundBox_ne_top n L
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite hQ0 hQtop
  let μm : Measure (Fin m → Euc n) := Measure.pi fun _ : Fin m ↦ μ
  let E_unc : Set ((Fin m → Euc n) × Euc n) :=
    (Prod.snd ⁻¹' Q) ∩ ⋂ i : Fin m, {p | p.2 ∉ perSet n L (p.1 i +ᵥ B)}
  have hmeas_E : MeasurableSet E_unc := ((measurableSet_fundBox n L).preimage measurable_snd).inter
    (MeasurableSet.iInter fun (i : Fin m) ↦ by
      have heq : {p : (Fin m → Euc n) × Euc n | p.2 ∈ perSet n L (p.1 i +ᵥ B)} =
          ⋃ z : Fin n → ℤ, {p | p.2 - p.1 i - latticeVec n L z ∈ B} := Set.ext fun p ↦ by
        simp only [mem_ofPred_eq, mem_iUnion, mem_perSet_iff, mem_vadd_set, vadd_eq_add]
        exact ⟨fun ⟨z, a, ha, heq⟩ ↦ ⟨z, by rwa [show p.2 - p.1 i - latticeVec n L z = a by
            rw [eq_add_of_sub_eq heq.symm]; abel]⟩,
          fun ⟨z, hz⟩ ↦ ⟨z, p.2 - p.1 i - latticeVec n L z, hz, by abel⟩⟩
      exact (heq ▸ MeasurableSet.iUnion fun z ↦ hB.preimage
        ((measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst)).sub
          measurable_const)).compl)
  have hB_le : volume B ≤ volume Q :=
    volume_fundBox_inter_perSet hL hB hdisj ▸ measure_mono inter_subset_left
  have hfib_x (x : Euc n) : μm ((fun y ↦ (y, x)) ⁻¹' E_unc) =
      Q.indicator (fun _ ↦ (1 - (volume Q)⁻¹ * volume B) ^ m) x := by
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx, show (fun y ↦ (y, x)) ⁻¹' E_unc =
          Set.univ.pi (fun _ : Fin m ↦ (perSet n L (x +ᵥ (-B)))ᶜ) by
        ext y; simp only [E_unc, mem_preimage, mem_inter_iff, mem_iInter, mem_ofPred_eq, hx,
          true_and, mem_univ_pi, mem_compl_iff]
        exact forall_congr' fun i ↦ not_congr (mem_perSet_vadd_symm x (y i)), Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [prob_compl_eq_one_sub (measurableSet_perSet (hB.neg.const_vadd x)),
        cond_apply (measurableSet_fundBox n L), volume_fundBox_inter_perSet_vadd hL hB.neg
          (fun a ha b hb i ↦ by simpa [sub_eq_add_neg, add_comm] using hdisj (-b) hb (-a) ha i) x,
        show -B = (-1 : ℝ) • B by ext u; simp, Measure.addHaar_smul]; simp; rfl
    · simp [hx, show (fun y ↦ (y, x)) ⁻¹' E_unc = ∅ by ext y; simp [E_unc, hx]]
  set c : ℝ≥0∞ := (1 - (volume Q)⁻¹ * volume B) ^ m * volume Q
  have hc_top : c ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)) hQtop
  obtain ⟨y, hy⟩ := exists_le_of_lintegral_le (μ := μm)
    (f := fun y ↦ volume (Prod.mk y ⁻¹' E_unc)) (measurable_measure_prodMk_left hmeas_E) hc_top (by
      rw [← Measure.prod_apply hmeas_E, Measure.prod_apply_symm hmeas_E]
      simp_rw [hfib_x]; rw [lintegral_indicator_const (measurableSet_fundBox n L)])
  refine ⟨y, ?_⟩
  rw [show Prod.mk y ⁻¹' E_unc = Q \ ⋃ i : Fin m, perSet n L (y i +ᵥ B) by ext x; simp [E_unc]]
    at hy
  have hrat : (volume Q)⁻¹ * volume B ≤ 1 :=
    (mul_le_mul_of_nonneg_left hB_le bot_le).trans_eq (ENNReal.inv_mul_cancel hQ0 hQtop)
  exact (ENNReal.toReal_mono hc_top hy).trans_eq <| by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hrat ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      ← measureReal_def, volumeReal_fundBox n hL.le, mul_comm, inv_mul_eq_div]

private theorem exists_max_periodic_packing {n : ℕ} {L : ℝ} (hL : 0 < L)
    {A U S_unc : Set (Euc n)} (hA : MeasurableSet A) (hA_pos : 0 < volume.real A)
    (hU_fin : volume U ≠ ∞) (hA_disj : ∀ a ∈ A, ∀ b ∈ A, ∀ i : Fin n, |a i - b i| < L)
    (hsub_U : ∀ p ∈ S_unc, fundBox n L ∩ perSet n L (p +ᵥ A) ⊆ U) :
    ∃ P : Finset (Euc n), (P : Set (Euc n)) ⊆ S_unc ∧
      (P.card : ℝ) * volume.real A ≤ volume.real U ∧
      ∀ x ∈ S_unc, ∃ p ∈ P, (perSet n L (x +ᵥ A) ∩ perSet n L (p +ᵥ A)).Nonempty := by
  classical
  let IsPack (P : Finset (Euc n)) : Prop :=
    (P : Set (Euc n)) ⊆ S_unc ∧ (P : Set (Euc n)).PairwiseDisjoint (fun p ↦ perSet n L (p +ᵥ A))
  have hcard_le (P : Finset (Euc n)) (hP : IsPack P) :
      (P.card : ℝ) * volume.real A ≤ volume.real U := by
    simpa [measureReal_def] using ENNReal.toReal_mono hU_fin
      (show (P.card : ℝ≥0∞) * volume A ≤ volume U by
        rw [show (P.card : ℝ≥0∞) * volume A = ∑ p ∈ P, volume (fundBox n L ∩ perSet n L (p +ᵥ A))
            by simp [volume_fundBox_inter_perSet_vadd hL hA hA_disj],
          ← measure_biUnion_finset (fun p hp q hq hpq ↦
            (hP.2 hp hq hpq).mono inter_subset_right inter_subset_right)
            (fun p _ ↦ (measurableSet_fundBox n L).inter (measurableSet_perSet (hA.const_vadd p)))]
        exact measure_mono (iUnion₂_subset fun p hp ↦ hsub_U p (hP.1 hp)))
  let M := Nat.floor (volume.real U / volume.real A)
  obtain ⟨_, hk_mem, hk_max⟩ := Finset.exists_max_image ((Finset.range (M + 1)).filter
    fun k ↦ ∃ P : Finset (Euc n), IsPack P ∧ P.card = k) id ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos M), ∅, ⟨by simp, by simp⟩, rfl⟩⟩
  obtain ⟨P, hP, rfl⟩ := (Finset.mem_filter.mp hk_mem).2
  refine ⟨P, hP.1, hcard_le P hP, fun x hx ↦ ?_⟩
  by_cases hxP : x ∈ P
  · obtain ⟨a, ha⟩ : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hA_pos
    exact ⟨x, hxP, x + a, inter_self _ ▸
      mem_perSet_iff.mpr ⟨0, by rw [latticeVec_zero, sub_zero]; exact ⟨a, ha, rfl⟩⟩⟩
  · by_contra hno; push Not at hno
    have hP' : IsPack (insert x P) :=
      ⟨Finset.coe_insert x P ▸ Set.insert_subset_iff.mpr ⟨hx, hP.1⟩,
        Finset.coe_insert x P ▸ hP.2.insert fun p hp _ ↦
          Set.disjoint_iff_inter_eq_empty.mpr (hno p hp)⟩
    exact (show P.card < (insert x P).card by rw [Finset.card_insert_of_notMem hxP]; omega).not_ge
      (hk_max _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor ((le_div_iff₀ hA_pos).mpr (hcard_le _ hP')))), insert x P, hP', rfl⟩))

private theorem coord_diam_smul_lt {n : ℕ} {K : Set (Euc n)} {R L s : ℝ}
    (hK : ∀ u ∈ K, ∀ i : Fin n, |u i| ≤ R) (hs : |s| ≤ 1) (hL : 2 * R < L) :
    ∀ a ∈ s • K, ∀ b ∈ s • K, ∀ i : Fin n, |a i - b i| < L := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ i
  have hbd (u : Euc n) (hu : u ∈ K) : |(s • u) i| ≤ R := by
    change |s * u i| ≤ R; rw [abs_mul]; nlinarith [hK u hu i, abs_nonneg (u i), abs_nonneg s]
  exact (abs_sub _ _).trans_lt (by linarith [hbd a ha, hbd b hb])

private theorem mem_perSet_neg_smul {n : ℕ} {L r : ℝ} {K : Set (Euc n)} {p w : Euc n}
    (h : w ∈ perSet n L (p +ᵥ ((-r) • K))) :
    ∃ z : Fin n → ℤ, ∃ k ∈ K, w = p - r • k + latticeVec n L z := by
  obtain ⟨z, _, ⟨k, hk, rfl⟩, heq⟩ := mem_perSet_iff.mp h
  exact ⟨z, k, hk, eq_add_of_sub_eq (by simpa [neg_smul, sub_eq_add_neg] using heq.symm)⟩

private theorem rogers_asymmetry_diff_mem {n : ℕ} (hn : n ≠ 0) {K₀ : Set (Euc n)}
    (hconv : Convex ℝ K₀) (h0 : (0 : Euc n) ∈ K₀) (hneg : -(1 / (n : ℝ)) • K₀ ⊆ K₀)
    {r : ℝ} (hr0 : 0 ≤ r) (hrm : r * ((n : ℝ) + 1) ≤ 1) {k₁ k₂ : Euc n}
    (hk₁ : k₁ ∈ K₀) (hk₂ : k₂ ∈ K₀) : r • (k₁ - k₂) ∈ K₀ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let u : Euc n := (1 / ((n : ℝ) + 1)) • k₁ + ((n : ℝ) / ((n : ℝ) + 1)) • (-(1 / (n : ℝ)) • k₂)
  have hu : u ∈ K₀ := hconv hk₁ (hneg ⟨k₂, hk₂, rfl⟩) (by positivity) (by positivity)
    (by field_simp [hn1.ne']; ring)
  rw [show r • (k₁ - k₂) = (r * ((n : ℝ) + 1)) • u by
    simp only [u, smul_add, smul_smul, neg_smul, smul_neg, smul_sub]
    rw [show r * ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = r by field_simp [hn1.ne'], ← mul_assoc,
      show r * ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1)) * (1 / (n : ℝ)) = r by
        field_simp [hn1.ne', hn_pos.ne']]; abel]
  simpa using hconv hu h0 (by positivity) (sub_nonneg.mpr hrm) (add_sub_cancel _ _)

private theorem rogers_density_arith {n m p : ℕ} {L r ρ δ vK vU : ℝ}
    (hL : 0 < L) (hr : 0 < r) (h1r : 0 < 1 - r) (hvK : 0 < vK)
    (hρ_eq : ρ + r⁻¹ ^ n * Real.exp (-ρ * (1 - r) ^ n) + δ = rogersZongFactor n)
    (hL_vol : vK / L ^ n ≤ δ) (hm_ge : ρ * L ^ n / vK ≤ m) (hm_lt : (m : ℝ) < ρ * L ^ n / vK + 1)
    (hB_le : (1 - r) ^ n * vK ≤ L ^ n) (hU_bd : vU ≤ L ^ n * (1 - (1 - r) ^ n * vK / L ^ n) ^ m)
    (hP_vol : (p : ℝ) * (r ^ n * vK) ≤ vU) :
    ((m : ℝ) + (p : ℝ)) * vK ≤ rogersZongFactor n * L ^ n := by
  have hexp : (1 - (1 - r) ^ n * vK / L ^ n) ^ m ≤ Real.exp (-ρ * (1 - r) ^ n) := by
    have h1 := pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one (pow_pos hL n)).mpr hB_le))
      (by linarith [Real.add_one_le_exp (-((1 - r) ^ n * vK / L ^ n))] :
        1 - (1 - r) ^ n * vK / L ^ n ≤ Real.exp (-((1 - r) ^ n * vK / L ^ n))) m
    rw [← Real.exp_nat_mul] at h1; refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hm' := (div_le_iff₀ hvK).mp hm_ge
    have : ρ * (1 - r) ^ n ≤ (m : ℝ) * ((1 - r) ^ n * vK / L ^ n) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hL n)]; nlinarith [pow_nonneg h1r.le n]
    linarith
  have hP_bd : (p : ℝ) * vK ≤ L ^ n * (r⁻¹ ^ n * Real.exp (-ρ * (1 - r) ^ n)) :=
    (((le_div_iff₀ (pow_pos hr n)).mpr (by linarith : (p : ℝ) * vK * r ^ n ≤ vU)).trans
      (div_le_div_of_nonneg_right hU_bd (pow_nonneg hr.le n))).trans <|
      (show L ^ n * (1 - (1 - r) ^ n * vK / L ^ n) ^ m / r ^ n =
        L ^ n * (r⁻¹ ^ n * (1 - (1 - r) ^ n * vK / L ^ n) ^ m) by rw [inv_pow]; ring) ▸ by gcongr
  have hm_vol : (m : ℝ) * vK ≤ (ρ + δ) * L ^ n := by
    have h1 := mul_lt_mul_of_pos_right hm_lt hvK
    rw [add_mul, one_mul, div_mul_cancel₀ _ hvK.ne'] at h1
    linarith [(div_le_iff₀ (pow_pos hL n)).mp hL_vol]
  rw [add_mul]; exact (add_le_add hm_vol hP_bd).trans_eq (by rw [← hρ_eq]; ring)

private theorem exists_periodic_cover_rogers_density_step {n : ℕ} (hn : 2 ≤ n)
    {K₀ : Set (Euc n)} (hK₀ : IsConvexBody K₀) (h0 : (0 : Euc n) ∈ K₀)
    (hneg_sub : -(1 / (n : ℝ)) • K₀ ⊆ K₀) :
    ∃ L > 0, ∃ S₀ : Finset (Euc n),
      (∀ q ∈ fundBox n L, ∃ z : Fin n → ℤ, ∃ s ∈ S₀, q ∈ (s + latticeVec n L z) +ᵥ K₀) ∧
      (S₀.card : ℝ) * volume.real K₀ ≤ rogersZongFactor n * L ^ n := by
  classical
  obtain ⟨R, hR_sub⟩ := hK₀.isBounded.subset_closedBall (0 : Euc n); set R' : ℝ := max R 1
  have hK₀_bd (u : Euc n) (hu : u ∈ K₀) (i : Fin n) : |u i| ≤ R' :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u i).trans
      ((by simpa [Metric.mem_closedBall] using hR_sub hu : ‖u‖ ≤ R).trans (le_max_left R 1))
  obtain ⟨r, ρ, hr_pos, hr_half, hr_mul, hρ_pos, hdens_lt⟩ := exists_rogers_density_param hn
  have h1r_pos : 0 < 1 - r := by linarith
  set δ : ℝ := rogersZongFactor n - (ρ + r⁻¹ ^ n * Real.exp (-ρ * (1 - r) ^ n))
  have hδ_pos : 0 < δ := sub_pos.mpr hdens_lt
  set L : ℝ := max (4 * R') (max 1 (volume.real K₀ / δ))
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hL_gt : 2 * R' < L := by linarith [le_max_left (4 * R') (max 1 (volume.real K₀ / δ))]
  have hL_vol : volume.real K₀ / L ^ n ≤ δ := by
    have hLn_ge : L ≤ L ^ n := by
      simpa using pow_le_pow_right₀ ((le_max_left _ _).trans (le_max_right _ _)) (by omega : 1 ≤ n)
    rw [div_le_iff₀ (pow_pos hL_pos n)]
    nlinarith [(div_le_iff₀' hδ_pos).mp ((le_max_right _ _).trans (le_max_right _ _) :
      volume.real K₀ / δ ≤ L)]
  let m : ℕ := ⌈ρ * L ^ n / volume.real K₀⌉₊
  let B : Set (Euc n) := (1 - r) • K₀; let A : Set (Euc n) := (-r) • K₀
  have hB_body := hK₀.smul h1r_pos.ne'; have hA_body := hK₀.smul (neg_ne_zero.mpr hr_pos.ne')
  have hB_disj := coord_diam_smul_lt hK₀_bd
    (abs_le.mpr ⟨by linarith, by linarith⟩) hL_gt (s := 1 - r)
  have hA_disj := coord_diam_smul_lt hK₀_bd (abs_le.mpr ⟨by linarith, by linarith⟩) hL_gt (s := -r)
  obtain ⟨y, hy_vol⟩ := exists_random_uncovered_le m hL_pos hB_body.measurableSet hB_disj
  let U : Set (Euc n) := fundBox n L \ ⋃ i : Fin m, perSet n L (y i +ᵥ B)
  let S_unc : Set (Euc n) := fundBox n L \ ⋃ i : Fin m, perSet n L (y i +ᵥ K₀)
  have hsub_U (p : Euc n) (hp : p ∈ S_unc) : fundBox n L ∩ perSet n L (p +ᵥ A) ⊆ U := by
    rintro w ⟨hwQ, hwA⟩; refine ⟨hwQ, fun hwB ↦ hp.2 ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hwB; obtain ⟨z₁, k₁, hk₁, rfl⟩ := mem_perSet_neg_smul hwA
    obtain ⟨z₂, _, ⟨k₂, hk₂, rfl⟩, heq₂⟩ := mem_perSet_iff.mp hi
    exact mem_iUnion.mpr ⟨i, mem_perSet_iff.mpr ⟨z₂ - z₁, (1 - r) • k₂ + r • k₁,
      hK₀.convex hk₂ hk₁ h1r_pos.le hr_pos.le (sub_add_cancel 1 r), by
        change y i + ((1 - r) • k₂ + r • k₁) = p - latticeVec n L (z₂ - z₁)
        rw [latticeVec_sub, ← add_assoc, show y i + (1 - r) • k₂ = p - r • k₁ +
          latticeVec n L z₁ - latticeVec n L z₂ from heq₂]; abel⟩⟩
  obtain ⟨P, _, hP_vol, hP_max⟩ := exists_max_periodic_packing hL_pos hA_body.measurableSet
    hA_body.volumeReal_pos
    (ne_top_of_le_ne_top (volume_fundBox_ne_top n L) (measure_mono sdiff_subset)) hA_disj hsub_U
  let S₀ : Finset (Euc n) := (Finset.univ.image y) ∪ P
  refine ⟨L, hL_pos, S₀, fun q hq ↦ ?_, ?_⟩
  · by_cases hq' : q ∈ ⋃ i : Fin m, perSet n L (y i +ᵥ K₀)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hq'; obtain ⟨z, k, hk, heq⟩ := mem_perSet_iff.mp hi
      exact ⟨z, y i, Finset.mem_union_left P (Finset.mem_image_of_mem y (Finset.mem_univ i)), k, hk,
        by change y i + latticeVec n L z + k = q
           rw [eq_add_of_sub_eq (show q - latticeVec n L z = y i + k from heq.symm)]; abel⟩
    · obtain ⟨p, hpP, w, hw₁, hw₂⟩ := hP_max q ⟨hq, hq'⟩
      obtain ⟨z₁, k₁, hk₁, rfl⟩ := mem_perSet_neg_smul hw₁
      obtain ⟨z₂, k₂, hk₂, h2⟩ := mem_perSet_neg_smul hw₂
      exact ⟨z₂ - z₁, p, Finset.mem_union_right _ hpP, r • (k₁ - k₂),
        rogers_asymmetry_diff_mem (by omega) hK₀.convex h0 hneg_sub hr_pos.le hr_mul hk₁ hk₂, by
          change p + latticeVec n L (z₂ - z₁) + r • (k₁ - k₂) = q
          rw [latticeVec_sub, smul_sub, show q = p - r • k₂ + latticeVec n L z₂ -
            latticeVec n L z₁ + r • k₁ from eq_add_of_sub_eq (eq_sub_of_add_eq h2)]; abel⟩
  · have hA_vol : volume.real A = r ^ n * volume.real K₀ := by
      rw [show A = -(r • K₀) by ext u; simp [A, neg_smul_set], volumeReal_neg,
        volumeReal_smul_nonneg hr_pos.le, finrank_euclideanSpace_fin]
    have hB_vol : volume.real B = (1 - r) ^ n * volume.real K₀ := by
      rw [volumeReal_smul_nonneg h1r_pos.le, finrank_euclideanSpace_fin]
    have hB_le : (1 - r) ^ n * volume.real K₀ ≤ L ^ n := hB_vol ▸ volumeReal_fundBox n hL_pos.le ▸
      ENNReal.toReal_mono (volume_fundBox_ne_top n L)
        (volume_fundBox_inter_perSet hL_pos hB_body.measurableSet hB_disj ▸
          measure_mono inter_subset_left)
    have hcard : (S₀.card : ℝ) ≤ (m : ℝ) + (P.card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) _)
    exact (mul_le_mul_of_nonneg_right hcard hK₀.volumeReal_pos.le).trans
      (rogers_density_arith hL_pos hr_pos h1r_pos hK₀.volumeReal_pos (by simp [δ]) hL_vol
        (Nat.le_ceil _) (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hρ_pos.le
          (pow_nonneg hL_pos.le n)) hK₀.volumeReal_pos.le))
        hB_le (hB_vol ▸ hy_vol) (hA_vol ▸ hP_vol))

/-- **Rogers' (1957) Periodic Translative Covering Density Theorem.** For every convex body `K` in
`EuclideanSpace ℝ (Fin n)` (`[NeZero n]`), there exist a period `L > 0` and a finite set `S` of
translation vectors such that `S + L ℤ^n + K = ℝ^n` and
`|S| * volume.real K ≤ rogersZongFactor n * L ^ n`. -/
theorem exists_periodic_cover_rogers {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) :
    ∃ L > 0, ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ x : EuclideanSpace ℝ (Fin n), ∃ z : Fin n → ℤ, ∃ s ∈ S,
        x ∈ (s + L • WithLp.toLp 2 (Int.cast ∘ z : Fin n → ℝ)) +ᵥ K) ∧
      (S.card : ℝ) * volume.real K ≤ rogersZongFactor n * L ^ n := by
  classical
  rcases eq_or_ne n 1 with rfl | hn1; · exact exists_periodic_cover_rogers_one hK
  have : Nontrivial (Euc n) := ⟨⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦ by
    have := congr_arg (fun v : Euc n ↦ v ⟨0, NeZero.pos n⟩) h; norm_num at this⟩⟩
  obtain ⟨c, hc_int, hneg_sub⟩ := exists_mem_interior_neg_inv_finrank_smul_subset
    hK.convex hK.isCompact hK.nonempty_interior
  rw [finrank_euclideanSpace_fin] at hneg_sub
  obtain ⟨L, hL, S₀, hcov₀, hdens₀⟩ := exists_periodic_cover_rogers_density_step
    (by have := NeZero.pos n; omega) (hK.vadd (-c)) ⟨c, interior_subset hc_int, by simp⟩ hneg_sub
  refine ⟨L, hL, S₀.image (· - c), fun x ↦ ?_,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) measureReal_nonneg).trans
      ((by simp [measureReal_def, measure_vadd] : volume.real ((-c) +ᵥ K) = volume.real K) ▸
        hdens₀)⟩
  obtain ⟨z₀, q, hq, rfl⟩ := by
    simpa only [mem_iUnion, mem_vadd_set] using
      (iUnion_vadd_fundBox hL ▸ Set.mem_univ x : x ∈ ⋃ z, latticeVec n L z +ᵥ fundBox n L)
  obtain ⟨z₁, s, hs, _, ⟨k, hk, rfl⟩, hq_eq⟩ := hcov₀ q hq
  exact ⟨z₀ + z₁, s - c, Finset.mem_image_of_mem _ hs, k, hk, by
    change s - c + latticeVec n L (z₀ + z₁) + k = latticeVec n L z₀ + q
    rw [latticeVec_add, ← show s + latticeVec n L z₁ + (-c + k) = q from hq_eq]; abel⟩
end RogersDensity

/-! ### Rogers–Zong (1997) translative covering theorem and homothetic `ε`-nets -/

section RogersZong
/-- **Rogers–Zong (1997) Translative Covering Theorem.** For full-dimensional convex bodies
`K₁, K₂ ⊆ EuclideanSpace ℝ (Fin n)` (`[NeZero n]`), `K₁` can be covered by a finite set `X` of
translates of `K₂` with
`(X.card : ℝ) ≤ rogersZongFactor n * (volume.real (K₁ - K₂) / volume.real K₂)`. -/
theorem exists_finset_cover_rogers_zong {n : ℕ} [NeZero n]
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin n)),
      K₁ ⊆ ⋃ x ∈ X, (x +ᵥ K₂) ∧
      (X.card : ℝ) ≤ rogersZongFactor n * (volume.real (K₁ - K₂) / volume.real K₂) := by
  classical
  obtain ⟨L, hL, S, hcov, hdens⟩ := exists_periodic_cover_rogers hK₂
  let D : Set (Euc n) := K₁ - K₂
  have hD_body : IsConvexBody D :=
    (show D = K₁ + (-K₂) from sub_eq_add_neg K₁ K₂) ▸ hK₁.add hK₂.neg
  have hD_meas := hD_body.measurableSet; let indD : Euc n → ℝ≥0∞ := D.indicator 1
  let f : Euc n → ℝ≥0∞ := fun z ↦ ∑ s ∈ S, ∑' g : Fin n → ℤ, indD (s + latticeVec n L g + z)
  have hmt (s : Euc n) : Measurable fun z ↦ ∑' g : Fin n → ℤ, indD (s + latticeVec n L g + z) := by
    simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun F ↦ F.measurable_fun_sum fun g _ ↦
      (measurable_const.indicator hD_meas).comp (measurable_const.add measurable_id)
  have hint_Q : ∫⁻ z in fundBox n L, f z = (S.card : ℝ≥0∞) * volume D := by
    rw [lintegral_finsetSum S fun s _ ↦ hmt s, Finset.sum_congr rfl fun s _ ↦ show
        ∫⁻ z in fundBox n L, ∑' g : Fin n → ℤ, indD (s + latticeVec n L g + z) = volume D from by
      have h1 := lintegral_eq_lintegral_fundBox_tsum hL (f := fun x ↦ indD (x + s))
        ((measurable_const.indicator hD_meas).comp (measurable_id.add measurable_const))
      rw [lintegral_add_right_eq_self _ s, lintegral_indicator_one hD_meas] at h1
      exact (setLIntegral_congr_fun (measurableSet_fundBox n L) fun z _ ↦
        tsum_congr fun g ↦ congr_arg indD (by abel)).trans h1.symm]; simp
  let Q := fundBox n L; have hQ0 := volume_fundBox_ne_zero n hL
  have : IsProbabilityMeasure (volume[|Q]) :=
    cond_isProbabilityMeasure_of_finite hQ0 (volume_fundBox_ne_top n L)
  set c : ℝ≥0∞ := (volume Q)⁻¹ * ((S.card : ℝ≥0∞) * volume D)
  have hc_top : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hQ0)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hD_body.volume_ne_top)
  obtain ⟨z₀, hz₀⟩ := exists_le_of_lintegral_le (μ := volume[|Q])
    (Finset.measurable_sum S fun s _ ↦ hmt s) hc_top (by
      simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]; rw [hint_Q])
  obtain ⟨R, hR⟩ := hD_body.isBounded.subset_closedBall (0 : Euc n)
  have hfin (s : Euc n) : {g : Fin n → ℤ | s + latticeVec n L g + z₀ ∈ D}.Finite := by
    refine (Set.Finite.pi fun i : Fin n ↦ Set.finite_Icc
      (⌈(-R - s i - z₀ i) / L⌉) (⌊(R - s i - z₀ i) / L⌋)).subset fun g hg i _ ↦ ?_
    have hbd : |s i + L * (g i : ℝ) + z₀ i| ≤ R :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s + latticeVec n L g + z₀) i).trans
        (by simpa [Metric.mem_closedBall] using hR hg)
    rw [abs_le] at hbd
    exact ⟨Int.ceil_le.mpr ((div_le_iff₀' hL).mpr (by linarith)),
      Int.le_floor.mpr ((le_div_iff₀' hL).mpr (by linarith))⟩
  let X : Finset (Euc n) :=
    S.biUnion fun s ↦ (hfin s).toFinset.image fun g ↦ s + latticeVec n L g + z₀
  refine ⟨X, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨g, s, hs, k₂, hk₂, heq⟩ := hcov (p - z₀)
    have hp_eq : p = s + latticeVec n L g + k₂ + z₀ :=
      eq_add_of_sub_eq (show p - z₀ = s + latticeVec n L g + k₂ from heq.symm)
    refine mem_iUnion₂.mpr ⟨s + latticeVec n L g + z₀, Finset.mem_biUnion.mpr ⟨s, hs,
      Finset.mem_image_of_mem _ ((hfin s).mem_toFinset.mpr
        ⟨p, hp, k₂, hk₂, by change p - k₂ = _; rw [hp_eq]; abel_nf⟩)⟩,
      k₂, hk₂, by change s + latticeVec n L g + z₀ + k₂ = p; rw [hp_eq]; abel⟩
  · have hcard_enn : (X.card : ℝ≥0∞) ≤ f z₀ :=
      (Nat.cast_le.mpr (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))).trans_eq <| by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun s _ ↦ Eq.symm ?_
      rw [tsum_eq_sum fun g hg ↦ indicator_of_notMem (show s + latticeVec n L g + z₀ ∉ D from
            fun h ↦ hg ((hfin s).mem_toFinset.mpr h)) _,
        Finset.sum_congr rfl fun g hg ↦ indicator_of_mem (show s + latticeVec n L g + z₀ ∈ D from
          (hfin s).mem_toFinset.mp hg) _]
      simp [Finset.sum_const]
    have hreal : (X.card : ℝ) ≤ (S.card : ℝ) / L ^ n * volume.real D := by
      simpa [c, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        show (volume Q).toReal = L ^ n from volumeReal_fundBox n hL.le, inv_mul_eq_div,
        mul_div_right_comm] using ENNReal.toReal_mono hc_top (hcard_enn.trans hz₀)
    exact hreal.trans <| (mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (pow_pos hL n) hK₂.volumeReal_pos).mpr hdens) measureReal_nonneg).trans_eq
      (by rw [div_mul_eq_mul_div, mul_div_assoc])

/-- Homothetic `ε`-net corollary of the Rogers–Zong theorem: for every convex body `K` in
`EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) and every `ε > 0`, there exists a finite `ε`-net
`N ⊆ K - ε • K` with
`(N.card : ℝ) ≤ rogersZongFactor n * (volume.real (K - ε • K) / volume.real (ε • K))`. -/
theorem exists_finset_isConvexBodyEpsNet_rogers_zong {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      IsConvexBodyEpsNet K ε (N : Set (EuclideanSpace ℝ (Fin n))) ∧
      (N : Set (EuclideanSpace ℝ (Fin n))) ⊆ K - ε • K ∧
      (N.card : ℝ) ≤ rogersZongFactor n * (volume.real (K - ε • K) / volume.real (ε • K)) := by
  classical
  obtain ⟨X, hcov, hcard⟩ := exists_finset_cover_rogers_zong hK (hK.smul hε.ne')
  let N : Finset (Euc n) := X.filter (· ∈ K - ε • K)
  have hN : (N : Set (Euc n)) = (X : Set (Euc n)) ∩ (K - ε • K) := by ext x; simp [N]
  exact ⟨N, hN ▸ (show IsConvexBodyEpsNet K ε (X : Set (Euc n)) from ⟨hε, hcov⟩).inter_sub_smul,
    hN ▸ inter_subset_right, (Nat.cast_le.mpr (Finset.card_filter_le X _)).trans hcard⟩
end RogersZong

/-! ### Explicit `(5 / ε) ^ n` convex-body `ε`-net bound -/

section FiveDivEpsBound
/-- Dimension threshold `32` above which the Rogers–Zong covering factor combined with the
Rogers–Shephard bound yields `(5 / ε) ^ n` for every `ε ∈ (0, 1]`. -/
def epsNetDimThreshold : ℕ := 32

theorem epsNetDimThreshold_def : epsNetDimThreshold = 32 := rfl

private theorem poly_le_five_div_four_pow {n : ℕ} (hn : 32 ≤ n) :
    (n : ℝ) * ((n : ℝ) / 4 + 7) ≤ (5 / 4 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : (32 : ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ']
    exact (by push_cast; nlinarith : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / 4 + 7) ≤
      (5 / 4 : ℝ) * ((k : ℝ) * ((k : ℝ) / 4 + 7))).trans (by gcongr)

/-- Elementary numerical bound: for `n ≥ epsNetDimThreshold` (`= 32`) and `ε ∈ (0, 1]`,
`rogersZongFactor n * ((1 + ε) ^ n * (4 ^ n / √(π * n)) / (2 ^ n * ε ^ n)) ≤ (5 / ε) ^ n`. -/
theorem rogersZong_epsNet_bound_le_five_div_pow {n : ℕ} (hn : epsNetDimThreshold ≤ n)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    rogersZongFactor n * ((1 + ε) ^ n * (4 ^ n / Real.sqrt (Real.pi * n)) / (2 ^ n * ε ^ n)) ≤
      (5 / ε) ^ n := by
  have hn32 : 32 ≤ n := hn; have hε_pos : 0 < ε := hε.1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_le : Real.log n ≤ (n : ℝ) / 8 + 1.1 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 8 by positivity)
    rw [Real.log_div hn_pos.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith [Real.log_two_lt_d9]
  have hll_le : Real.log (Real.log n) ≤ (n : ℝ) / 8 + 0.1 :=
    (Real.log_le_sub_one_of_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))).trans
      (by linarith)
  have hrz_le : rogersZongFactor n ≤ (5 / 4 : ℝ) ^ n :=
    (by rw [rogersZongFactor_def]; nlinarith : _ ≤ (n : ℝ) * ((n : ℝ) / 4 + 7)).trans
      (poly_le_five_div_four_pow hn32)
  have hsqrt_ge : 1 ≤ Real.sqrt (Real.pi * n) := Real.one_le_sqrt.mpr <| by
    have : (32 : ℝ) ≤ n := by exact_mod_cast hn32
    nlinarith [Real.pi_gt_three]
  rw [show rogersZongFactor n *
      ((1 + ε) ^ n * (4 ^ n / Real.sqrt (Real.pi * n)) / (2 ^ n * ε ^ n)) =
      (rogersZongFactor n / Real.sqrt (Real.pi * n)) * ((1 + ε) / 2) ^ n * (4 / ε) ^ n by
    rw [div_pow, div_pow]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) n).ne',
      (pow_pos hε_pos n).ne', (lt_of_lt_of_le zero_lt_one hsqrt_ge).ne']]
  have hfac : rogersZongFactor n / Real.sqrt (Real.pi * n) * ((1 + ε) / 2) ^ n ≤ (5 / 4 : ℝ) ^ n :=
    (mul_le_mul (div_le_self (rogersZongFactor_nonneg n) hsqrt_ge)
      (pow_le_one₀ (by positivity) (by linarith [hε.2])) (by positivity)
      (rogersZongFactor_nonneg n)).trans (by simpa using hrz_le)
  exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans_eq
    (by rw [← mul_pow]; congr 1; field_simp [hε_pos.ne'])

/-- For every dimension `n ≥ epsNetDimThreshold` (`= 32`), every convex body
`K ⊆ EuclideanSpace ℝ (Fin n)`, and every `ε ∈ (0, 1]`, there exists a finite `ε`-net
`N ⊆ K - ε • K` of cardinality at most `(5 / ε) ^ n`. -/
theorem exists_finset_isConvexBodyEpsNet_card_le {n : ℕ} (hn : epsNetDimThreshold ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      IsConvexBodyEpsNet K ε (N : Set (EuclideanSpace ℝ (Fin n))) ∧
      (N : Set (EuclideanSpace ℝ (Fin n))) ⊆ K - ε • K ∧ (N.card : ℝ) ≤ (5 / ε) ^ n := by
  have : NeZero n := ⟨by have : 32 ≤ n := hn; omega⟩
  obtain ⟨N, hnet, hsub, hcard⟩ := exists_finset_isConvexBodyEpsNet_rogers_zong hK hε.1
  have hasym := volumeReal_sub_smul_le hK.convex hK.isCompact hε.1.le
  have hrs := volumeReal_sub_self_le_four_pow_div_sqrt_mul (E := Euc n)
    (by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n) hK.convex hK.isCompact
  rw [finrank_euclideanSpace_fin] at hasym hrs
  refine ⟨N, hnet, hsub, hcard.trans <| (mul_le_mul_of_nonneg_left ?_
    (rogersZongFactor_nonneg n)).trans (rogersZong_epsNet_bound_le_five_div_pow hn hε)⟩
  rw [volumeReal_smul_nonneg hε.1.le, finrank_euclideanSpace_fin]
  exact (div_le_div_of_nonneg_right (hasym.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hrs (by positivity)) (pow_nonneg (by linarith [hε.1]) n)))
    (mul_nonneg (pow_nonneg hε.1.le n) hK.volumeReal_pos.le)).trans_eq (by
      field_simp [hK.volumeReal_pos.ne', (pow_pos hε.1 n).ne',
        (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne'])

/-- Asymptotic form of the convex-body `ε`-net cardinality bound: for all sufficiently large
dimensions `n`, every convex body `K ⊆ EuclideanSpace ℝ (Fin n)` and every `ε ∈ (0, 1]` admits
a finite `ε`-net `N ⊆ K - ε • K` with `(N.card : ℝ) ≤ (5 / ε) ^ n`. -/
theorem eventually_exists_finset_isConvexBodyEpsNet_card_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))), IsConvexBody K →
        ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
          ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
            IsConvexBodyEpsNet K ε (N : Set (EuclideanSpace ℝ (Fin n))) ∧
            (N : Set (EuclideanSpace ℝ (Fin n))) ⊆ K - ε • K ∧ (N.card : ℝ) ≤ (5 / ε) ^ n :=
  Filter.eventually_atTop.mpr ⟨epsNetDimThreshold, fun _ hn _ hK _ hε ↦
    exists_finset_isConvexBodyEpsNet_card_le hn hK hε⟩
end FiveDivEpsBound

end Convex
