module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Dual

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Non-Separable Lattices and Lattice Width

Let $E$ be a finite-dimensional real inner product space of dimension $n = \dim_{\mathbb{R}} E$
with Lebesgue measure $\mathrm{vol}$. Given a full discrete lattice $L \subseteq E$ (with
covolume $\mathrm{covol}(L)$ and dual lattice
$L^\vee = \{ y \in E : \forall x \in L,\; \langle y, x \rangle \in \mathbb{Z} \}$)
and a convex body $K \subseteq E$, the lattice of translates $L + K$ is *non-separable* if
no affine hyperplane in $E$ avoids all translates $x + K$ ($x \in L$). This module develops the
duality between non-separability and lattice width, proves Makai's 1974 criterion
($L + K$ is non-separable if and only if $\omega(K, L) \ge 1$), and establishes linear and
translation invariance of the minimal non-separable density $d_{n, n-1}(K)$.

## Main declarations

- **Core definitions**: `ZLattice.IsNonSeparable`, `ZLattice.isNonSeparable_def`,
  `ZLattice.isNonSeparable_iff`, `ZLattice.isNonSeparable_iff_affineSubspace`,
  `ZLattice.latticeTranslateDensity`, `ZLattice.latticeTranslateDensity_def`,
  `ZLattice.minNonSeparableDensity`, `ZLattice.minNonSeparableDensity_def`,
  `ZLattice.directionalWidth`, `ZLattice.directionalWidth_def`,
  `ZLattice.latticeWidth`, `ZLattice.latticeWidth_def`,
  `ZLattice.intLatticeWidth`, `ZLattice.intLatticeWidth_def`,
  `ZLattice.intLatticeWidth_eq_latticeWidth`.
- **Scaling and symmetrization**: `ZLattice.directionalWidth_smul_of_pos`,
  `ZLattice.latticeWidth_smul_of_pos`, `ZLattice.intLatticeWidth_smul_of_pos`,
  `ZLattice.directionalWidth_half_sub_self`, `ZLattice.latticeWidth_half_sub_self`,
  `ZLattice.directionalWidth_closedBall_zero_one`.
- **Makai's 1974 non-separability criterion**:
  `ZLattice.exists_ne_zero_mem_dual`,
  `ZLattice.exists_latticeWidth_eq_directionalWidth`, `ZLattice.latticeWidth_pos`,
  `ZLattice.isNonSeparable_iff_one_le_latticeWidth`,
  `ZLattice.isNonSeparable_stdEuclideanLattice_iff_one_le_intLatticeWidth`,
  `ZLattice.isNonSeparable_half_sub_self_iff`,
  `ZLattice.exists_isNonSeparable`, `ZLattice.minNonSeparableDensity_nonneg`,
  `ZLattice.isNonSeparable_comap_continuousLinearEquiv`,
  `ZLattice.latticeTranslateDensity_comap_continuousLinearEquiv`,
  `ZLattice.minNonSeparableDensity_image_continuousLinearEquiv`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set Submodule
open scoped Pointwise RealInnerProductSpace Topology

namespace ZLattice

/-! ### 1. Non-Separability, Density, and Lattice Width -/

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A lattice-translate family `L + K` in a real inner product space `E` is *non-separable* if
every affine hyperplane `{ y ∈ E | ⟪v, y⟫ = t }` (`v ≠ 0`, `t : ℝ`) meets `x + K` for some
`x ∈ L`. -/
def IsNonSeparable (L : Submodule ℤ E) (K : Set E) : Prop :=
  ∀ v : E, v ≠ 0 → ∀ t : ℝ, ∃ x ∈ L, ∃ y ∈ K, ⟪v, (x : E) + y⟫ = t

/-- Definitional unfolding of `ZLattice.IsNonSeparable`. -/
theorem isNonSeparable_def (L : Submodule ℤ E) (K : Set E) :
    IsNonSeparable L K =
      (∀ v : E, v ≠ 0 → ∀ t : ℝ, ∃ x ∈ L, ∃ y ∈ K, ⟪v, (x : E) + y⟫ = t) :=
  rfl

/-- Unfolded membership characterization of `ZLattice.IsNonSeparable`. -/
@[simp, grind =]
theorem isNonSeparable_iff {L : Submodule ℤ E} {K : Set E} :
    IsNonSeparable L K ↔
      ∀ v : E, v ≠ 0 → ∀ t : ℝ, ∃ x ∈ L, ∃ y ∈ K, ⟪v, (x : E) + y⟫ = t :=
  Iff.rfl

/-- Enlarging the lattice preserves non-separability. -/
theorem IsNonSeparable.mono_left {L₁ L₂ : Submodule ℤ E} {K : Set E} (hL : L₁ ≤ L₂)
    (h : IsNonSeparable L₁ K) : IsNonSeparable L₂ K := fun v hv t ↦
  let ⟨x, hx, y, hy, hxy⟩ := h v hv t
  ⟨x, hL hx, y, hy, hxy⟩

/-- Enlarging the set `K` preserves non-separability. -/
theorem IsNonSeparable.mono_right {L : Submodule ℤ E} {K₁ K₂ : Set E} (hK : K₁ ⊆ K₂)
    (h : IsNonSeparable L K₁) : IsNonSeparable L K₂ := fun v hv t ↦
  let ⟨x, hx, y, hy, hxy⟩ := h v hv t
  ⟨x, hx, y, hK hy, hxy⟩

/-- Translating `K` preserves non-separability of `L + K`. -/
theorem isNonSeparable_vadd (L : Submodule ℤ E) (K : Set E) (a : E) :
    IsNonSeparable L (a +ᵥ K) ↔ IsNonSeparable L K := by
  refine ⟨fun h v hv t ↦ ?_, fun h v hv t ↦ ?_⟩
  · obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, hxy⟩ := h v hv (t + ⟪v, a⟫)
    simp only [vadd_eq_add] at hxy
    rw [add_left_comm, inner_add_right] at hxy
    exact ⟨x, hx, y, hy, by linarith⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := h v hv (t - ⟪v, a⟫)
    refine ⟨x, hx, a +ᵥ y, vadd_mem_vadd_set hy, ?_⟩
    rw [vadd_eq_add, add_left_comm, inner_add_right, hxy]; ring

/-- In finite dimension, `L + K` is non-separable if and only if every nonempty affine
subspace of codimension `1` meets `x + K` for some `x ∈ L`. -/
theorem isNonSeparable_iff_affineSubspace [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) (K : Set E) :
    IsNonSeparable L K ↔
      ∀ H : AffineSubspace ℝ E, (H : Set E).Nonempty →
        Module.finrank ℝ H.direction + 1 = Module.finrank ℝ E →
        ∃ x ∈ L, ((x +ᵥ K) ∩ (H : Set E)).Nonempty := by
  constructor
  · intro hns H ⟨p₀, hp₀⟩ hcodim
    have horth : Module.finrank ℝ H.directionᗮ = 1 := by
      have := Submodule.finrank_add_finrank_orthogonal H.direction; omega
    have hnt : Nontrivial H.directionᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : H.directionᗮ)
    have hspan : Submodule.span ℝ {(⟨v, hv⟩ : H.directionᗮ)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv0).trans horth.symm)
    obtain ⟨x, hx, y, hy, hxy⟩ := hns v (fun h ↦ hv0 (Subtype.ext h)) ⟪v, p₀⟫
    refine ⟨x, hx, x + y, vadd_mem_vadd_set hy, ?_⟩
    have hmem_orth : x + y - p₀ ∈ H.directionᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (hspan ▸ Submodule.mem_top : (⟨w, hw⟩ : H.directionᗮ) ∈ _)
      have hcw : c • v = w := congrArg Subtype.val hc
      rw [← hcw, inner_smul_left, RCLike.conj_to_real, inner_sub_right, hxy, sub_self, mul_zero]
    rw [Submodule.orthogonal_orthogonal] at hmem_orth
    simpa [vadd_eq_add] using
      (AffineSubspace.vadd_mem_iff_mem_direction (x + y - p₀) hp₀).mpr hmem_orth
  · intro haff v hv t
    let f : E →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
    have hf0 : f ≠ 0 := fun h0 ↦ hv (by
      have hv0 : f v = 0 := by simp [h0]
      simpa [f, inner_self_eq_zero] using hv0)
    let p₀ : E := (t / ⟪v, v⟫) • v
    let H : AffineSubspace ℝ E := AffineSubspace.mk' p₀ (LinearMap.ker f)
    have hp₀_inner : ⟪v, p₀⟫ = t := by
      dsimp [p₀]
      rw [inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hv)]
    have hH_codim : Module.finrank ℝ H.direction + 1 = Module.finrank ℝ E := by
      rw [AffineSubspace.direction_mk']
      exact Module.Dual.finrank_ker_add_one_of_ne_zero hf0
    obtain ⟨x, hx, z, ⟨y, hy, rfl⟩, hzH⟩ := haff H ⟨p₀, AffineSubspace.self_mem_mk' p₀ _⟩ hH_codim
    refine ⟨x, hx, y, hy, ?_⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker] at hzH
    simp only [vadd_eq_add, f, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      vsub_eq_sub, inner_sub_right, hp₀_inner] at hzH
    linarith

/-- For `u ∈ E`, the *directional width* of `K ⊆ E` along `u` is
`sup { ⟪u, x - y⟫ | x ∈ K, y ∈ K }`. -/
noncomputable def directionalWidth (K : Set E) (u : E) : ℝ :=
  sSup { r : ℝ | ∃ x ∈ K, ∃ y ∈ K, r = ⟪u, x - y⟫ }

/-- Definitional unfolding of `ZLattice.directionalWidth`. -/
theorem directionalWidth_def (K : Set E) (u : E) :
    directionalWidth K u = sSup { r : ℝ | ∃ x ∈ K, ∃ y ∈ K, r = ⟪u, x - y⟫ } :=
  rfl

/-- The directional width of the empty set is `0`. -/
@[simp]
theorem directionalWidth_empty (u : E) : directionalWidth (∅ : Set E) u = 0 := by
  simp [directionalWidth_def]

/-- The directional width along `0` is `0` for any nonempty set `K`. -/
@[simp]
theorem directionalWidth_zero_right {K : Set E} (hK : K.Nonempty) :
    directionalWidth K 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := hK
  have hset : { r : ℝ | ∃ x ∈ K, ∃ y ∈ K, r = ⟪(0 : E), x - y⟫ } = {0} := by
    ext r; simp only [mem_ofPred_eq, inner_zero_left, mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, _, hr⟩ ↦ hr, fun hr ↦ ⟨x₀, hx₀, x₀, hx₀, hr⟩⟩
  rw [directionalWidth_def, hset, csSup_singleton]

/-- Negating the direction preserves directional width. -/
@[simp]
theorem directionalWidth_neg (K : Set E) (u : E) :
    directionalWidth K (-u) = directionalWidth K u := by
  rw [directionalWidth_def, directionalWidth_def]
  congr 1; ext r
  simp only [mem_ofPred_eq, inner_neg_left]
  refine ⟨fun ⟨x, hx, y, hy, hr⟩ ↦ ⟨y, hy, x, hx, ?_⟩,
    fun ⟨x, hx, y, hy, hr⟩ ↦ ⟨y, hy, x, hx, ?_⟩⟩ <;> rw [hr, ← inner_neg_right, neg_sub]

/-- Translating `K` preserves directional width. -/
@[simp]
theorem directionalWidth_vadd (K : Set E) (a u : E) :
    directionalWidth (a +ᵥ K) u = directionalWidth K u := by
  rw [directionalWidth_def, directionalWidth_def]
  congr 1; ext r
  simp only [mem_ofPred_eq, mem_vadd_set, vadd_eq_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hr⟩
    exact ⟨x, hx, y, hy, by simpa [add_sub_add_left_eq_sub] using hr⟩
  · rintro ⟨x, hx, y, hy, hr⟩
    exact ⟨a + x, ⟨x, hx, rfl⟩, a + y, ⟨y, hy, rfl⟩, by simpa [add_sub_add_left_eq_sub] using hr⟩

/-- Positive scalar multiplication scales directional width homogeneously. -/
theorem directionalWidth_smul_of_pos {K : Set E} {c : ℝ} (hc : 0 < c) (u : E) :
    directionalWidth (c • K) u = c * directionalWidth K u := by
  rw [directionalWidth_def, directionalWidth_def, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hc.le]
  congr 1; ext r
  simp only [mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨⟪u, x - y⟫, ⟨x, hx, y, hy, rfl⟩, by rw [← smul_sub, inner_smul_right]⟩
  · rintro ⟨s, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨c • x, ⟨x, hx, rfl⟩, c • y, ⟨y, hy, rfl⟩, by rw [← smul_sub, inner_smul_right]⟩

/-- Directional width is nonnegative for every nonempty set `K`. -/
theorem directionalWidth_nonneg {K : Set E} (hK : K.Nonempty) (u : E) :
    0 ≤ directionalWidth K u := by
  rcases hK with ⟨x₀, hx₀⟩
  by_cases hbdd : BddAbove { r : ℝ | ∃ x ∈ K, ∃ y ∈ K, r = ⟪u, x - y⟫ }
  · exact le_csSup hbdd ⟨x₀, hx₀, x₀, hx₀, by simp⟩
  · rw [directionalWidth_def, Real.sSup_of_not_bddAbove hbdd]

private theorem bddAbove_inner_sub_set {K : Set E} (hK : IsCompact K) (u : E) :
    BddAbove { r : ℝ | ∃ x ∈ K, ∃ y ∈ K, r = ⟪u, x - y⟫ } := by
  have heq : { r : ℝ | ∃ x ∈ K, ∃ y ∈ K, r = ⟪u, x - y⟫ } =
      (fun p : E × E ↦ ⟪u, p.1 - p.2⟫) '' (K ×ˢ K) := by
    ext r; simp only [mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
    exact ⟨fun ⟨x, hx, y, hy, hr⟩ ↦ ⟨x, y, ⟨hx, hy⟩, hr.symm⟩,
      fun ⟨x, y, ⟨hx, hy⟩, hr⟩ ↦ ⟨x, hx, y, hy, hr.symm⟩⟩
  rw [heq]; exact ((hK.prod hK).image (by fun_prop)).bddAbove

private theorem exists_inner_sSup_sInf {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (u : E) :
    ∃ x₁ ∈ K, ∃ x₂ ∈ K,
      sSup ((fun x : E ↦ ⟪u, x⟫) '' K) = ⟪u, x₁⟫ ∧
      sInf ((fun x : E ↦ ⟪u, x⟫) '' K) = ⟪u, x₂⟫ ∧
      (∀ x ∈ K, ⟪u, x₂⟫ ≤ ⟪u, x⟫ ∧ ⟪u, x⟫ ≤ ⟪u, x₁⟫) := by
  have hcont : Continuous (fun x : E ↦ ⟪u, x⟫) := by fun_prop
  have himg_cpt : IsCompact ((fun x : E ↦ ⟪u, x⟫) '' K) := hK.image hcont
  have himg_ne : ((fun x : E ↦ ⟪u, x⟫) '' K).Nonempty := hne.image _
  obtain ⟨x₁, hx₁, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  obtain ⟨x₂, hx₂, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  exact ⟨x₁, hx₁, x₂, hx₂,
    le_antisymm (csSup_le himg_ne (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))
      (le_csSup himg_cpt.bddAbove ⟨x₁, hx₁, rfl⟩),
    le_antisymm (csInf_le himg_cpt.bddBelow ⟨x₂, hx₂, rfl⟩)
      (le_csInf himg_ne (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)),
    fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

/-- For a nonempty compact set `K`, `directionalWidth K u` equals
`sup_{x ∈ K} ⟪u, x⟫ - inf_{x ∈ K} ⟪u, x⟫`. -/
theorem directionalWidth_eq_sSup_sub_sInf {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (u : E) :
    directionalWidth K u =
      sSup ((fun x : E ↦ ⟪u, x⟫) '' K) - sInf ((fun x : E ↦ ⟪u, x⟫) '' K) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hsup, hinf, hbnds⟩ := exists_inner_sSup_sInf hK hne u
  rw [hsup, hinf, directionalWidth_def]
  refine le_antisymm (csSup_le ⟨⟪u, x₁ - x₂⟫, x₁, hx₁, x₂, hx₂, rfl⟩ ?_) ?_
  · rintro r ⟨x, hx, y, hy, rfl⟩
    rw [inner_sub_right]; exact sub_le_sub (hbnds x hx).2 (hbnds y hy).1
  · rw [← inner_sub_right]
    exact le_csSup (bddAbove_inner_sub_set hK u) ⟨x₁, hx₁, x₂, hx₂, rfl⟩

private theorem image_inner_eq_Icc {K : Set E} (hKc : Convex ℝ K) (hK : IsCompact K)
    (hne : K.Nonempty) (u : E) :
    (fun x : E ↦ ⟪u, x⟫) '' K =
      Set.Icc (sInf ((fun x : E ↦ ⟪u, x⟫) '' K)) (sSup ((fun x : E ↦ ⟪u, x⟫) '' K)) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hsup, hinf, hbnds⟩ := exists_inner_sSup_sInf hK hne u
  rw [hsup, hinf]; ext s
  refine ⟨fun ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hbnds y hy, ?_⟩
  rintro ⟨hs_lo, hs_hi⟩
  rcases eq_or_lt_of_le (hs_lo.trans hs_hi) with heq | hlt
  · exact ⟨x₂, hx₂, by linarith⟩
  · set θ : ℝ := (s - ⟪u, x₂⟫) / (⟪u, x₁⟫ - ⟪u, x₂⟫)
    have hdenom : 0 < ⟪u, x₁⟫ - ⟪u, x₂⟫ := sub_pos.mpr hlt
    refine ⟨(1 - θ) • x₂ + θ • x₁,
      hKc hx₂ hx₁ (sub_nonneg.mpr ((div_le_one hdenom).mpr (sub_le_sub_right hs_hi _)))
        (div_nonneg (sub_nonneg.mpr hs_lo) hdenom.le) (by ring), ?_⟩
    dsimp only; rw [inner_add_right, inner_smul_right, inner_smul_right]
    simp only [θ]; field_simp [hdenom.ne']; ring

private theorem isCompact_half_sub_self {K : Set E} (hK : IsCompact K) :
    IsCompact ((1 / 2 : ℝ) • (K - K)) := by
  have hsub : K - K = (fun p : E × E ↦ p.1 - p.2) '' (K ×ˢ K) := by ext x; simp [Set.mem_sub]
  rw [← Set.image_smul, hsub]; exact ((hK.prod hK).image (by fun_prop)).image (by fun_prop)

/-- Central symmetrization `(1 / 2) • (K - K)` preserves directional width for any nonempty
compact set `K`. -/
theorem directionalWidth_half_sub_self {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (u : E) :
    directionalWidth ((1 / 2 : ℝ) • (K - K)) u = directionalWidth K u := by
  have hbddK := bddAbove_inner_sub_set hK u
  have hbddC := bddAbove_inner_sub_set (isCompact_half_sub_self hK) u
  obtain ⟨x₀, hx₀⟩ := hne
  let c₀ : E := (1 / 2 : ℝ) • (x₀ - x₀)
  have hc₀ : c₀ ∈ (1 / 2 : ℝ) • (K - K) := smul_mem_smul_set (sub_mem_sub hx₀ hx₀)
  refine le_antisymm ?_ ?_
  · rw [directionalWidth_def]
    refine csSup_le ⟨0, c₀, hc₀, c₀, hc₀, by simp⟩ ?_
    rintro r ⟨_, ⟨_, ⟨x₁, hx₁, y₁, hy₁, rfl⟩, rfl⟩, _, ⟨_, ⟨x₂, hx₂, y₂, hy₂, rfl⟩, rfl⟩, rfl⟩
    have h1 : ⟪u, x₁ - y₁⟫ ≤ directionalWidth K u := le_csSup hbddK ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    have h2 : ⟪u, y₂ - x₂⟫ ≤ directionalWidth K u := le_csSup hbddK ⟨y₂, hy₂, x₂, hx₂, rfl⟩
    have hsub : (x₁ - y₁) - (x₂ - y₂) = (x₁ - y₁) + (y₂ - x₂) := by abel
    rw [← smul_sub, inner_smul_right, hsub, inner_add_right]
    linarith
  · rw [directionalWidth_def]
    refine csSup_le ⟨0, x₀, hx₀, x₀, hx₀, by simp⟩ ?_
    rintro r ⟨x, hx, y, hy, rfl⟩
    have hid : (1 / 2 : ℝ) • (x - y) - (1 / 2 : ℝ) • (y - x) = x - y := by
      rw [← smul_sub, show (x - y) - (y - x) = (2 : ℝ) • (x - y) by module, smul_smul]; norm_num
    exact le_csSup hbddC ⟨_, smul_mem_smul_set (sub_mem_sub hx hy),
      _, smul_mem_smul_set (sub_mem_sub hy hx), by rw [hid]⟩

/-- The directional width of the unit closed ball `Metric.closedBall (0 : E) 1` along `u` is
`2 * ‖u‖`. -/
theorem directionalWidth_closedBall_zero_one (u : E) :
    directionalWidth (Metric.closedBall (0 : E) 1) u = 2 * ‖u‖ := by
  have hupper : ∀ r ∈ { r : ℝ | ∃ x ∈ Metric.closedBall (0 : E) 1,
      ∃ y ∈ Metric.closedBall (0 : E) 1, r = ⟪u, x - y⟫ }, r ≤ 2 * ‖u‖ := by
    rintro r ⟨x, hx, y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    calc ⟪u, x - y⟫ ≤ ‖u‖ * ‖x - y‖ := real_inner_le_norm u (x - y)
      _ ≤ ‖u‖ * (‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_left (norm_sub_le x y) (norm_nonneg u)
      _ ≤ ‖u‖ * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hx hy) (norm_nonneg u)
      _ = 2 * ‖u‖ := by ring
  refine le_antisymm (csSup_le ⟨0, 0, Metric.mem_closedBall_self zero_le_one,
    0, Metric.mem_closedBall_self zero_le_one, by simp⟩ hupper) ?_
  rcases eq_or_ne u 0 with rfl | hu
  · simp [directionalWidth_zero_right (Metric.nonempty_closedBall.mpr zero_le_one)]
  · set x : E := ‖u‖⁻¹ • u
    have hx : x ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    have hnx : -x ∈ Metric.closedBall (0 : E) 1 := by
      rwa [Metric.mem_closedBall, dist_zero_right, norm_neg, ← dist_zero_right,
        ← Metric.mem_closedBall]
    refine le_csSup ⟨2 * ‖u‖, hupper⟩ ⟨x, hx, -x, hnx, ?_⟩
    rw [show x - -x = (2 * ‖u‖⁻¹) • u by simp only [x]; module,
      inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hu]

/-- The *lattice width* of `K ⊆ E` with respect to `L ⊆ E` is the infimum of `directionalWidth K u`
over nonzero dual vectors `u ∈ ZLattice.dual L`. -/
noncomputable def latticeWidth (K : Set E) (L : Submodule ℤ E) : ℝ :=
  sInf { w : ℝ | ∃ u ∈ ZLattice.dual L, u ≠ 0 ∧ w = directionalWidth K u }

/-- Definitional unfolding of `ZLattice.latticeWidth`. -/
theorem latticeWidth_def (K : Set E) (L : Submodule ℤ E) :
    latticeWidth K L =
      sInf { w : ℝ | ∃ u ∈ ZLattice.dual L, u ≠ 0 ∧ w = directionalWidth K u } :=
  rfl

/-- Lattice width is nonnegative for every nonempty set `K`. -/
theorem latticeWidth_nonneg {K : Set E} (hK : K.Nonempty) (L : Submodule ℤ E) :
    0 ≤ latticeWidth K L :=
  Real.sInf_nonneg fun _ ⟨u, _, _, hw⟩ ↦ hw ▸ directionalWidth_nonneg hK u

/-- Every nonzero dual vector `u ∈ ZLattice.dual L` bounds `latticeWidth K L` from above. -/
theorem latticeWidth_le_directionalWidth {K : Set E} (hK : K.Nonempty) {L : Submodule ℤ E}
    {u : E} (hu : u ∈ ZLattice.dual L) (hu0 : u ≠ 0) :
    latticeWidth K L ≤ directionalWidth K u :=
  csInf_le ⟨0, fun _ ⟨v, _, _, hw⟩ ↦ hw ▸ directionalWidth_nonneg hK v⟩ ⟨u, hu, hu0, rfl⟩

/-- Translating `K` preserves lattice width. -/
@[simp]
theorem latticeWidth_vadd (K : Set E) (a : E) (L : Submodule ℤ E) :
    latticeWidth (a +ᵥ K) L = latticeWidth K L := by
  simp only [latticeWidth_def, directionalWidth_vadd]

/-- Positive scalar multiplication scales lattice width homogeneously. -/
theorem latticeWidth_smul_of_pos {K : Set E} {c : ℝ} (hc : 0 < c) (L : Submodule ℤ E) :
    latticeWidth (c • K) L = c * latticeWidth K L := by
  rw [latticeWidth_def, latticeWidth_def, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hc.le]
  congr 1; ext r
  simp only [mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hu0, rfl⟩
    exact ⟨directionalWidth K u, ⟨u, hu, hu0, rfl⟩, (directionalWidth_smul_of_pos hc u).symm⟩
  · rintro ⟨w, ⟨u, hu, hu0, rfl⟩, rfl⟩
    exact ⟨u, hu, hu0, (directionalWidth_smul_of_pos hc u).symm⟩

/-- Central symmetrization `(1 / 2) • (K - K)` preserves lattice width for nonempty compact `K`. -/
theorem latticeWidth_half_sub_self {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (L : Submodule ℤ E) :
    latticeWidth ((1 / 2 : ℝ) • (K - K)) L = latticeWidth K L := by
  simp only [latticeWidth_def, directionalWidth_half_sub_self hK hne]

end CoreDefs

section DensityDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The *lattice translate density* of `L` and `K` is `volume.real K / ZLattice.covolume L`. -/
noncomputable def latticeTranslateDensity (L : Submodule ℤ E) (K : Set E) : ℝ :=
  volume.real K / ZLattice.covolume L

/-- Definitional unfolding of `ZLattice.latticeTranslateDensity`. -/
theorem latticeTranslateDensity_def (L : Submodule ℤ E) (K : Set E) :
    latticeTranslateDensity L K = volume.real K / ZLattice.covolume L :=
  rfl

/-- Lattice translate density is nonnegative. -/
theorem latticeTranslateDensity_nonneg (L : Submodule ℤ E) (K : Set E) :
    0 ≤ latticeTranslateDensity L K :=
  div_nonneg measureReal_nonneg ENNReal.toReal_nonneg

/-- Translating `K` preserves lattice translate density. -/
@[simp]
theorem latticeTranslateDensity_vadd (L : Submodule ℤ E) (K : Set E) (a : E) :
    latticeTranslateDensity L (a +ᵥ K) = latticeTranslateDensity L K := by
  rw [latticeTranslateDensity_def, latticeTranslateDensity_def, measureReal_def,
    measure_vadd, ← measureReal_def]

/-- The *minimal non-separable density* `d_{n, n - 1}(K)` is the infimum of
`latticeTranslateDensity L K` over all full discrete lattices `L ⊆ E` with `L + K`
non-separable. -/
noncomputable def minNonSeparableDensity (K : Set E) : ℝ :=
  sInf { d : ℝ | ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
    IsNonSeparable L K ∧ d = latticeTranslateDensity L K }

/-- Definitional unfolding of `ZLattice.minNonSeparableDensity`. -/
theorem minNonSeparableDensity_def (K : Set E) :
    minNonSeparableDensity K =
      sInf { d : ℝ | ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
        IsNonSeparable L K ∧ d = latticeTranslateDensity L K } :=
  rfl

/-- The minimal non-separable density is nonnegative. -/
theorem minNonSeparableDensity_nonneg (K : Set E) :
    0 ≤ minNonSeparableDensity K :=
  Real.sInf_nonneg fun _ ⟨L, _, _, _, hd⟩ ↦ hd ▸ latticeTranslateDensity_nonneg L K

/-- Any non-separable full discrete lattice gives an upper bound on `minNonSeparableDensity K`. -/
theorem minNonSeparableDensity_le_latticeTranslateDensity (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {K : Set E} (hns : IsNonSeparable L K) :
    minNonSeparableDensity K ≤ latticeTranslateDensity L K :=
  csInf_le ⟨0, fun _ ⟨L', _, _, _, hd⟩ ↦ hd ▸ latticeTranslateDensity_nonneg L' K⟩
    ⟨L, inferInstance, inferInstance, hns, rfl⟩

/-- Translating `K` preserves `minNonSeparableDensity K`. -/
@[simp]
theorem minNonSeparableDensity_vadd (K : Set E) (a : E) :
    minNonSeparableDensity (a +ᵥ K) = minNonSeparableDensity K := by
  simp only [minNonSeparableDensity_def, isNonSeparable_vadd, latticeTranslateDensity_vadd]

end DensityDefs

section EuclideanIntSpecialization

/-- The standard Euclidean lattice `ℤⁿ` is self-dual. -/
@[simp]
theorem dual_stdEuclideanLattice (n : ℕ) :
    ZLattice.dual (stdEuclideanLattice n) = stdEuclideanLattice n := by
  rw [stdEuclideanLattice_def, ZLattice.dual_span_orthonormalBasis]

/-- Elements of `stdEuclideanLattice n` are precisely integer coordinate vectors
`WithLp.toLp 2 (fun i ↦ (u i : ℝ))` for `u : Fin n → ℤ`. -/
theorem mem_stdEuclideanLattice_iff_exists_intVec {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ stdEuclideanLattice n ↔ ∃ u : Fin n → ℤ, WithLp.toLp 2 (fun i ↦ (u i : ℝ)) = x := by
  rw [mem_stdEuclideanLattice_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · choose u hu using h; exact ⟨u, by ext i; exact (hu i).symm⟩
  · rintro ⟨u, rfl⟩ i; exact ⟨u i, rfl⟩

/-- Coordinate characterization of non-separability for `ℤⁿ` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isNonSeparable_stdEuclideanLattice_iff {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsNonSeparable (stdEuclideanLattice n) K ↔
      ∀ v : Fin n → ℝ, v ≠ 0 → ∀ t : ℝ,
        ∃ u : Fin n → ℤ, ∃ y ∈ K, (∑ i : Fin n, v i * ((u i : ℝ) + y i)) = t := by
  constructor
  · intro hns v hv t
    have hv' : WithLp.toLp 2 v ≠ 0 :=
      fun h ↦ hv (funext fun i ↦ congrFun (congrArg WithLp.ofLp h) i)
    obtain ⟨x, hxL, y, hyK, hxy⟩ := hns (WithLp.toLp 2 v) hv' t
    obtain ⟨u, rfl⟩ := mem_stdEuclideanLattice_iff_exists_intVec.mp hxL
    exact ⟨u, y, hyK, by simpa [PiLp.inner_apply, mul_comm] using hxy⟩
  · intro h v hv t
    obtain ⟨u, y, hyK, hxy⟩ := h (WithLp.ofLp v)
      (fun h0 ↦ hv (by ext i; exact congrFun h0 i)) t
    exact ⟨WithLp.toLp 2 (fun i ↦ (u i : ℝ)),
      mem_stdEuclideanLattice_iff_exists_intVec.mpr ⟨u, rfl⟩, y, hyK,
      by simpa [PiLp.inner_apply, mul_comm] using hxy⟩

/-- Coordinate characterization of non-separability for `ℤⁿ` on subsets of `Fin n → ℝ`. -/
theorem isNonSeparable_stdEuclideanLattice_pi_iff {n : ℕ} (K : Set (Fin n → ℝ)) :
    IsNonSeparable (stdEuclideanLattice n) (WithLp.toLp 2 '' K) ↔
      ∀ v : Fin n → ℝ, v ≠ 0 → ∀ t : ℝ,
        ∃ u : Fin n → ℤ, ∃ y ∈ K, v ⬝ᵥ ((fun i ↦ (u i : ℝ)) + y) = t := by
  rw [isNonSeparable_stdEuclideanLattice_iff]
  refine forall₃_congr fun v _ t ↦ exists_congr fun u ↦ ?_
  simp only [mem_image, exists_exists_and_eq_and, dotProduct, Pi.add_apply]

/-- The *integer lattice width* `ω(K, ℤⁿ)` of `K ⊆ EuclideanSpace ℝ (Fin n)` is the infimum of
`directionalWidth K u` over nonzero integer vectors `u : Fin n → ℤ`. -/
noncomputable def intLatticeWidth {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf { w : ℝ | ∃ u : Fin n → ℤ, u ≠ 0 ∧
    w = directionalWidth K (WithLp.toLp 2 (fun i ↦ (u i : ℝ))) }

/-- Definitional unfolding of `ZLattice.intLatticeWidth`. -/
theorem intLatticeWidth_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    intLatticeWidth K =
      sInf { w : ℝ | ∃ u : Fin n → ℤ, u ≠ 0 ∧
        w = directionalWidth K (WithLp.toLp 2 (fun i ↦ (u i : ℝ))) } :=
  rfl

/-- `intLatticeWidth K` agrees with `latticeWidth K (stdEuclideanLattice n)`. -/
theorem intLatticeWidth_eq_latticeWidth {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    intLatticeWidth K = latticeWidth K (stdEuclideanLattice n) := by
  rw [intLatticeWidth_def, latticeWidth_def, dual_stdEuclideanLattice]
  congr 1; ext w
  simp only [mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu0, rfl⟩
    refine ⟨WithLp.toLp 2 (fun i ↦ (u i : ℝ)),
      mem_stdEuclideanLattice_iff_exists_intVec.mpr ⟨u, rfl⟩, fun h0 ↦ hu0 ?_, rfl⟩
    ext i; exact Int.cast_eq_zero.mp (congrFun (congrArg WithLp.ofLp h0) i)
  · rintro ⟨x, hxL, hx0, rfl⟩
    obtain ⟨u, rfl⟩ := mem_stdEuclideanLattice_iff_exists_intVec.mp hxL
    exact ⟨u, fun hu0 ↦ hx0 (by ext i; simp [hu0]), rfl⟩

/-- Positive scalar multiplication scales integer lattice width homogeneously. -/
theorem intLatticeWidth_smul_of_pos {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ}
    (hc : 0 < c) :
    intLatticeWidth (c • K) = c * intLatticeWidth K := by
  rw [intLatticeWidth_eq_latticeWidth, intLatticeWidth_eq_latticeWidth,
    latticeWidth_smul_of_pos hc]

end EuclideanIntSpecialization

/-! ### 2. Makai's 1974 Non-Separability Criterion -/

section MakaiCriterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem exists_radius_mul_norm_le_directionalWidth {K : Set E}
    (hK : Convex.IsConvexBody K) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : E, r * ‖u‖ ≤ directionalWidth K u := by
  obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hsub : Metric.closedBall (0 : E) r ⊆ K - K := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact ⟨p₀ + z, interior_subset (hball (by
      rw [Metric.mem_ball, dist_self_add_left]; exact hz.trans_lt (half_lt_self hε))),
      p₀, interior_subset hp₀, add_sub_cancel_left p₀ z⟩
  refine ⟨r, hr, fun u ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp [directionalWidth_zero_right hK.nonempty]
  · set z : E := (r / ‖u‖) • u
    have hz_ball : z ∈ Metric.closedBall (0 : E) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg u)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
    obtain ⟨x, hx, y, hy, hxy⟩ := hsub hz_ball
    dsimp only at hxy
    refine (le_csSup (bddAbove_inner_sub_set hK.isCompact u) ⟨x, hx, y, hy, rfl⟩).trans_eq' ?_
    rw [hxy, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hu]

/-- Every full discrete lattice in a nontrivial finite-dimensional real inner product space has a
nonzero dual lattice vector. -/
theorem exists_ne_zero_mem_dual [Nontrivial E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ u ∈ ZLattice.dual L, u ≠ 0 := by
  by_contra! hall
  have hbot : (ZLattice.dual L : Submodule ℤ E) = ⊥ := by
    ext u; simp only [Submodule.mem_bot]
    exact ⟨fun hu ↦ hall u hu, fun h ↦ h ▸ (ZLattice.dual L).zero_mem⟩
  have hspan : Submodule.span ℝ (ZLattice.dual L : Set E) = ⊤ :=
    IsZLattice.span_top (K := ℝ) (L := ZLattice.dual L)
  rw [hbot] at hspan
  exact bot_ne_top (le_antisymm
    (Submodule.span_le.mpr fun x hx ↦ by simp at hx; simp [hx]) bot_le |>.symm.trans hspan)

/-- **Attainment of lattice width**: for a convex body `K` and a full discrete lattice `L` in a
nontrivial finite-dimensional real inner product space, `latticeWidth K L` is attained at some
nonzero dual vector `u ∈ ZLattice.dual L`. -/
theorem exists_latticeWidth_eq_directionalWidth [Nontrivial E] {K : Set E}
    (hK : Convex.IsConvexBody K) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ u ∈ ZLattice.dual L, u ≠ 0 ∧ latticeWidth K L = directionalWidth K u := by
  obtain ⟨r, hr, hwidth⟩ := exists_radius_mul_norm_le_directionalWidth hK
  obtain ⟨u₀, hu₀, hu₀_ne⟩ := exists_ne_zero_mem_dual L
  set W₀ : ℝ := directionalWidth K u₀
  set S : Set E := { u : E | u ∈ ZLattice.dual L ∧ u ≠ 0 ∧ directionalWidth K u ≤ W₀ }
  have hS_sub : S ⊆ Metric.closedBall (0 : E) (W₀ / r) ∩ (ZLattice.dual L : Set E) := by
    intro u ⟨huL, _, huW⟩
    refine ⟨?_, huL⟩
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hr, mul_comm]
    exact (hwidth u).trans huW
  have : DiscreteTopology (ZLattice.dual L).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (ZLattice.dual L))
  obtain ⟨u_min, hu_min, hmin⟩ := Set.exists_min_image S (fun u ↦ directionalWidth K u)
    (((ZLattice.dual L).toAddSubgroup.finite_inter Metric.isBounded_closedBall).subset hS_sub)
    ⟨u₀, hu₀, hu₀_ne, le_rfl⟩
  refine ⟨u_min, hu_min.1, hu_min.2.1,
    le_antisymm (latticeWidth_le_directionalWidth hK.nonempty hu_min.1 hu_min.2.1)
      (le_csInf ⟨W₀, u₀, hu₀, hu₀_ne, rfl⟩ ?_)⟩
  rintro w ⟨u, huL, hu0, rfl⟩
  by_cases huS : directionalWidth K u ≤ W₀
  · exact hmin u ⟨huL, hu0, huS⟩
  · exact hu_min.2.2.trans (le_of_not_ge huS)

/-- **Positivity of lattice width**: for a convex body `K` and a full discrete lattice `L` in a
nontrivial finite-dimensional real inner product space, `0 < latticeWidth K L`. -/
theorem latticeWidth_pos [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 < latticeWidth K L := by
  obtain ⟨r, hr, hwidth⟩ := exists_radius_mul_norm_le_directionalWidth hK
  obtain ⟨u, _, hu0, hmin⟩ := exists_latticeWidth_eq_directionalWidth hK L
  rw [hmin]
  exact lt_of_lt_of_le (mul_pos hr (norm_pos_iff.mpr hu0)) (hwidth u)

/-- **Makai's Non-Separability Criterion (1974)**: for a convex body `K` and a full discrete
lattice `L` in a nontrivial finite-dimensional real inner product space, `L + K` is non-separable
if and only if `1 ≤ latticeWidth K L`. -/
theorem isNonSeparable_iff_one_le_latticeWidth [Nontrivial E] {K : Set E}
    (hK : Convex.IsConvexBody K) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsNonSeparable L K ↔ 1 ≤ latticeWidth K L := by
  constructor
  · intro hns
    obtain ⟨u₀, hu₀, hu₀_ne⟩ := exists_ne_zero_mem_dual L
    refine le_csInf ⟨directionalWidth K u₀, u₀, hu₀, hu₀_ne, rfl⟩ ?_
    rintro w ⟨u, huL, hu0, rfl⟩
    set m : ℝ := sInf ((fun y : E ↦ ⟪u, y⟫) '' K)
    set M : ℝ := sSup ((fun y : E ↦ ⟪u, y⟫) '' K)
    have hwidth : directionalWidth K u = M - m :=
      directionalWidth_eq_sSup_sub_sInf hK.isCompact hK.nonempty u
    have himg : (fun y : E ↦ ⟪u, y⟫) '' K = Set.Icc m M :=
      image_inner_eq_Icc hK.convex hK.isCompact hK.nonempty u
    by_contra! hlt
    rw [hwidth] at hlt
    obtain ⟨x, hxL, y, hyK, hxy⟩ := hns u hu0 ((m + M + 1) / 2)
    obtain ⟨k, hk⟩ := ZLattice.mem_dual.mp huL x hxL
    have hy_mem : ⟪u, y⟫ ∈ Set.Icc m M := himg ▸ ⟨y, hyK, rfl⟩
    rw [inner_add_right, hk] at hxy
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [hy_mem.2]
    have hk_lt_one : (k : ℝ) < 1 := by linarith [hy_mem.1]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_pos.mp hk_pos)
    linarith
  · intro hw v hv t
    let φ : E →+ ℝ := (innerSL ℝ v).toAddMonoidHom
    let S : AddSubgroup ℝ := AddSubgroup.map φ L.toAddSubgroup
    rcases S.dense_or_isCyclic with hdense | hcyc
    · obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
      set δ : ℝ := (r / 2) * ‖v‖
      have hδ : 0 < δ := mul_pos (half_pos hr) (norm_pos_iff.mpr hv)
      obtain ⟨s, hsS, hs_lo, hs_hi⟩ :=
        hdense.exists_between (by linarith : t - (⟪v, p₀⟫ + δ) < t - (⟪v, p₀⟫ - δ))
      obtain ⟨x, hxL, hxs⟩ := AddSubgroup.mem_map.mp hsS
      have hxs' : ⟪v, x⟫ = s := hxs
      set c : ℝ := t - s
      have hc_diff : |c - ⟪v, p₀⟫| < δ := by rw [abs_lt]; constructor <;> linarith
      set y : E := p₀ + ((c - ⟪v, p₀⟫) / ‖v‖ ^ 2) • v
      have hyK : y ∈ K := by
        apply interior_subset; apply hball
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, norm_div, Real.norm_of_nonneg
          (sq_nonneg ‖v‖)]
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        calc |c - ⟪v, p₀⟫| / ‖v‖ ^ 2 * ‖v‖ = |c - ⟪v, p₀⟫| / ‖v‖ := by field_simp [hv_pos.ne']
          _ < δ / ‖v‖ := div_lt_div_of_pos_right hc_diff hv_pos
          _ = r / 2 := by simp only [δ]; field_simp [hv_pos.ne']
          _ < r := half_lt_self hr
      refine ⟨x, hxL, y, hyK, ?_⟩
      have hvy : ⟪v, y⟫ = c := by
        simp only [y, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hv]; ring
      rw [inner_add_right, hxs', hvy]; simp [c]
    · obtain ⟨⟨g, hgS⟩, hg⟩ := hcyc
      have hg0 : g ≠ 0 := by
        rintro rfl
        have hker : Submodule.span ℝ (L : Set E) ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
          rw [Submodule.span_le]; intro x hx
          obtain ⟨m, hm⟩ := hg ⟨φ x, AddSubgroup.mem_map.mpr ⟨x, hx, rfl⟩⟩
          have hm' : m • (0 : ℝ) = ⟪v, x⟫ := congrArg Subtype.val hm
          simpa using hm'.symm
        have hvmem : v ∈ Submodule.span ℝ (L : Set E) := by
          rw [IsZLattice.span_top (K := ℝ) (L := L)]; exact Submodule.mem_top
        have hv0 : ⟪v, v⟫ = 0 := hker hvmem
        exact hv (inner_self_eq_zero.mp hv0)
      set u : E := g⁻¹ • v
      have huL : u ∈ ZLattice.dual L := by
        rw [ZLattice.mem_dual]; intro x hxL
        obtain ⟨m, hm⟩ := hg ⟨φ x, AddSubgroup.mem_map.mpr ⟨x, hxL, rfl⟩⟩
        refine ⟨m, ?_⟩
        simp only [u, inner_smul_left, RCLike.conj_to_real]
        have hm' : (m : ℝ) * g = ⟪v, x⟫ := by
          simpa [φ, zsmul_eq_mul] using congrArg Subtype.val hm
        rw [← hm', mul_left_comm, inv_mul_cancel₀ hg0, mul_one]
      have hwu : 1 ≤ directionalWidth K u :=
        hw.trans (latticeWidth_le_directionalWidth hK.nonempty huL
          (smul_ne_zero (inv_ne_zero hg0) hv))
      set m : ℝ := sInf ((fun y : E ↦ ⟪u, y⟫) '' K)
      set M : ℝ := sSup ((fun y : E ↦ ⟪u, y⟫) '' K)
      have hMm : 1 ≤ M - m := by
        rwa [← directionalWidth_eq_sSup_sub_sInf hK.isCompact hK.nonempty u]
      have himg : (fun y : E ↦ ⟪u, y⟫) '' K = Set.Icc m M :=
        image_inner_eq_Icc hK.convex hK.isCompact hK.nonempty u
      let k : ℤ := ⌈g⁻¹ * t - M⌉
      have hk_lo : g⁻¹ * t - M ≤ (k : ℝ) := Int.le_ceil _
      have hk_hi : (k : ℝ) ≤ g⁻¹ * t - m := (Int.ceil_lt_add_one _).le.trans (by linarith)
      obtain ⟨x₁, hx₁L, hx₁⟩ := AddSubgroup.mem_map.mp hgS
      have hx₁' : ⟪v, x₁⟫ = g := hx₁
      obtain ⟨y, hyK, hyu⟩ :=
        (himg ▸ ⟨by linarith, by linarith⟩ : g⁻¹ * t - (k : ℝ) ∈ (fun y : E ↦ ⟪u, y⟫) '' K)
      refine ⟨k • x₁, L.smul_mem k hx₁L, y, hyK, ?_⟩
      have hvy : ⟪v, y⟫ = t - (k : ℝ) * g := by
        have hyu' : g⁻¹ * ⟪v, y⟫ = g⁻¹ * t - (k : ℝ) := by
          simpa [u, inner_smul_left, RCLike.conj_to_real] using hyu
        have hmul := congrArg (g * ·) hyu'
        simp only [mul_inv_cancel_left₀ hg0, mul_sub] at hmul; linarith
      rw [inner_add_right, ← Int.cast_smul_eq_zsmul ℝ k x₁, inner_smul_right, hx₁', hvy]; ring

/-- Coordinate form of Makai's criterion for `ℤⁿ` in `EuclideanSpace ℝ (Fin n)` (`0 < n`). -/
theorem isNonSeparable_stdEuclideanLattice_iff_one_le_intLatticeWidth {n : ℕ} (hn : 0 < n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsConvexBody K) :
    IsNonSeparable (stdEuclideanLattice n) K ↔ 1 ≤ intLatticeWidth K := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hn])
  rw [intLatticeWidth_eq_latticeWidth, isNonSeparable_iff_one_le_latticeWidth hK]

/-- Central symmetrization `(1 / 2) • (K - K)` preserves non-separability for convex bodies `K`. -/
theorem isNonSeparable_half_sub_self_iff [Nontrivial E] {K : Set E}
    (hK : Convex.IsConvexBody K) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsNonSeparable L ((1 / 2 : ℝ) • (K - K)) ↔ IsNonSeparable L K := by
  have hK' : Convex.IsConvexBody ((1 / 2 : ℝ) • (K - K)) :=
    hK.differenceBody.smul (by norm_num)
  rw [isNonSeparable_iff_one_le_latticeWidth hK',
    isNonSeparable_iff_one_le_latticeWidth hK,
    latticeWidth_half_sub_self hK.isCompact hK.nonempty]

/-- Every convex body `K ⊆ E` admits a full discrete lattice `L ⊆ E` such that `L + K` is
non-separable. -/
theorem exists_isNonSeparable {K : Set E} (hK : Convex.IsConvexBody K) :
    ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      IsNonSeparable L K := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨⊥, inferInstance, ⟨Subsingleton.elim _ _⟩,
      fun v hv ↦ absurd (Subsingleton.elim v 0) hv⟩
  · obtain ⟨r, hr, hwidth⟩ := exists_radius_mul_norm_le_directionalWidth hK
    obtain ⟨M, hMd, hMz, hM⟩ := ZLattice.exists_forall_ne_zero_lt_norm (E := E) (1 / r)
    refine ⟨ZLattice.dual M, inferInstance, inferInstance, ?_⟩
    rw [isNonSeparable_iff_one_le_latticeWidth hK]
    obtain ⟨u₀, hu₀, hu₀_ne⟩ := exists_ne_zero_mem_dual (ZLattice.dual M)
    refine le_csInf ⟨directionalWidth K u₀, u₀, hu₀, hu₀_ne, rfl⟩ ?_
    rintro w ⟨u, huL, hu0, rfl⟩
    rw [ZLattice.dual_dual] at huL
    calc (1 : ℝ) = r * (1 / r) := (mul_one_div_cancel hr.ne').symm
      _ ≤ r * ‖u‖ := mul_le_mul_of_nonneg_left (hM u huL hu0).le hr.le
      _ ≤ directionalWidth K u := hwidth u

/-- Continuous linear automorphisms preserve non-separability equivariantly. -/
theorem isNonSeparable_comap_continuousLinearEquiv (L : Submodule ℤ E) (K : Set E)
    (A : E ≃L[ℝ] E) :
    IsNonSeparable (ZLattice.comap ℝ L A.symm.toLinearMap) (A '' K) ↔ IsNonSeparable L K := by
  let Adj : E →L[ℝ] E := ContinuousLinearMap.adjoint (A : E →L[ℝ] E)
  let AdjSymm : E →L[ℝ] E := ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)
  have hAdj_left : ∀ v : E, AdjSymm (Adj v) = v := fun v ↦ by
    apply ext_inner_right ℝ; intro w
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]; simp
  have hAdj_right : ∀ v : E, Adj (AdjSymm v) = v := fun v ↦ by
    apply ext_inner_right ℝ; intro w
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]; simp
  have hAdj_ne : ∀ v : E, Adj v ≠ 0 ↔ v ≠ 0 := fun v ↦
    ⟨fun h hv ↦ h (by simp [hv]), fun hv h ↦ hv (by simpa [hAdj_left] using congrArg AdjSymm h)⟩
  constructor
  · intro h v hv t
    obtain ⟨x', hx', _, ⟨y, hyK, rfl⟩, hxy⟩ := h (AdjSymm v) (by
      intro h0; exact hv (by simpa [hAdj_right] using congrArg Adj h0)) t
    rw [ZLattice.mem_comap] at hx'
    refine ⟨A.symm x', hx', y, hyK, ?_⟩
    calc ⟪v, A.symm x' + y⟫ = ⟪Adj (AdjSymm v), A.symm x' + y⟫ := by rw [hAdj_right]
      _ = ⟪AdjSymm v, A (A.symm x' + y)⟫ := ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪AdjSymm v, x' + A y⟫ := by rw [map_add, A.apply_symm_apply x']
      _ = t := hxy
  · intro h v hv t
    obtain ⟨x, hxL, y, hyK, hxy⟩ := h (Adj v) ((hAdj_ne v).mpr hv) t
    refine ⟨A x, ?_, A y, ⟨y, hyK, rfl⟩, ?_⟩
    · rw [ZLattice.mem_comap]; simpa using hxL
    · calc ⟪v, A x + A y⟫ = ⟪v, A (x + y)⟫ := by rw [map_add]
        _ = ⟪(A : E →L[ℝ] E).adjoint v, x + y⟫ :=
            (ContinuousLinearMap.adjoint_inner_left (A : E →L[ℝ] E) (x + y) v).symm
        _ = t := hxy

/-- Continuous linear automorphisms preserve lattice translate density. -/
theorem latticeTranslateDensity_comap_continuousLinearEquiv [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (K : Set E) (A : E ≃L[ℝ] E) :
    latticeTranslateDensity (ZLattice.comap ℝ L A.symm.toLinearMap) (A '' K) =
      latticeTranslateDensity L K := by
  rw [latticeTranslateDensity_def, latticeTranslateDensity_def, measureReal_def,
    Measure.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def,
    ZLattice.covolume_comap_continuousLinearEquiv L A.symm volume,
    ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.det_coe_symm, abs_inv, inv_inv]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr (IsUnit.ne_zero A.toLinearEquiv.isUnit_det'))

/-- Continuous linear automorphisms preserve minimal non-separable density. -/
theorem minNonSeparableDensity_image_continuousLinearEquiv [MeasurableSpace E] [BorelSpace E]
    (K : Set E) (A : E ≃L[ℝ] E) :
    minNonSeparableDensity (A '' K) = minNonSeparableDensity K := by
  rw [minNonSeparableDensity_def, minNonSeparableDensity_def]
  congr 1; ext d
  simp only [mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨L', hL'd, hL'z, hns', rfl⟩
    let L : Submodule ℤ E := ZLattice.comap ℝ L' A.toLinearMap
    have hL'_eq : L' = ZLattice.comap ℝ L A.symm.toLinearMap := by
      ext x; simp [L, ZLattice.mem_comap]
    refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
    · rwa [← isNonSeparable_comap_continuousLinearEquiv L K A, ← hL'_eq]
    · rw [← latticeTranslateDensity_comap_continuousLinearEquiv L K A, ← hL'_eq]
  · rintro ⟨L, hLd, hLz, hns, rfl⟩
    refine ⟨ZLattice.comap ℝ L A.symm.toLinearMap, inferInstance, inferInstance,
      (isNonSeparable_comap_continuousLinearEquiv L K A).mpr hns,
      (latticeTranslateDensity_comap_continuousLinearEquiv L K A).symm⟩

end MakaiCriterion

end ZLattice
