module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Configuration
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Projective Correlations, Duality, and Affine Cross-Ratios

This module develops linear correlations, projective duality, and one-dimensional affine/projective
invariants following W. M. Goldman, *Geometric Structures on Manifolds* (AMS GSM 227, 2022),
Chapters 2–3, proved under standard Lean axioms:

- **Linear correlations and projective duality**: over any field `K`, a linear correlation of
  `ℙ K W` is a map `ℙ K W → ℙ K (Module.Dual K W)` induced by a linear isomorphism
  `W ≃ₗ[K] Module.Dual K W` (`PaperLib.Projectivization.LinearCorrelation`). We prove that two
  injective linear maps induce the same projective map if and only if they differ by a nonzero
  scalar (`PaperLib.Projectivization.map_eq_map_iff`), and establish canonical identifications of
  linear correlations with projective equivalence classes of linear isomorphisms
  `W ≃ₗ[K] Module.Dual K W` and of nondegenerate bilinear forms on `W`
  (`PaperLib.Projectivization.linearCorrelation_identifications`).
- **Correlation matrix inverse and synthetic duality**: the matrix of the inverse correlation
  `C_B⁻¹ : V* → V` with respect to dual bases equals `(toMatrix 𝓑 B)⁻¹`
  (`PaperLib.LinearMap.BilinForm.toMatrix_toDual_symm_eq_inv`), and for any incidence-reversing
  correlation between projective planes, `(ℓ ∩ m)* = \overleftrightarrow{pq}`
  (`PaperLib.Configuration.ProjectivePlane.correlation_inter_eq_mkLine`).
- **Affine cross-ratio and relative midpoints**: the three-point affine cross-ratio
  `[x, y, w, ∞] = (x - w) / (y - w)` (`PaperLib.Projectivization.crossRatioInf`) characterizes
  orbits of ordered triples under the affine group `Aff(A¹(K))`
  (`PaperLib.Projectivization.crossRatioInf_eq_iff_exists_affLine`), and the projective relative
  midpoint `R_{[a,b]}(x) ∈ ℝℙ¹ ≅ OnePoint ℝ` (`PaperLib.Projectivization.relativeMidpoint`)
  satisfies `T(R_{[a,b]}(x)) = ∞ → T(x) = (T(a) + T(b)) / 2` for every `T ∈ GL(2, ℝ)`
  (`PaperLib.Projectivization.relative_midpoint_rp1`).

## Main definitions

- `PaperLib.Projectivization.LinearCorrelation`, `PaperLib.Projectivization.toLinearCorrelation`,
  `PaperLib.Projectivization.projEquivLinearIso`,
  `PaperLib.Projectivization.projEquivNondegenBilinForm`,
  `PaperLib.Projectivization.equivQuotLinearIso`,
  `PaperLib.Projectivization.nondegenBilinFormEquivLinearIso`,
  `PaperLib.Projectivization.equivQuotBilinForm`
- `PaperLib.Projectivization.crossRatioInf`, `PaperLib.Projectivization.AffLine`,
  `PaperLib.Projectivization.relativeMidpoint`

## Main results

- `PaperLib.Projectivization.map_eq_map_iff`,
  `PaperLib.Projectivization.linearCorrelation_identifications`
- `PaperLib.Projectivization.crossRatioInf_eq_iff_exists_affLine`,
  `PaperLib.Projectivization.relative_midpoint_rp1`
- `PaperLib.LinearMap.BilinForm.toMatrix_toDual_symm_eq_inv`
- `PaperLib.Configuration.ProjectivePlane.correlation_inter_eq_mkLine`

## References

- W. M. Goldman, *Geometric Structures on Manifolds*, Graduate Studies in Mathematics 227,
  American Mathematical Society, 2022, Chapters 2–3.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace PaperLib.Projectivization

open _root_.Projectivization

/-! ### Linear correlations of projective spaces -/

section LinearCorrelations

/-- A linear correlation of `ℙ K W` is a map `ℙ K W → ℙ K (Module.Dual K W)` induced by a linear
isomorphism `W ≃ₗ[K] Module.Dual K W`. -/
@[expose] def LinearCorrelation (K W : Type*) [Field K] [AddCommGroup W] [Module K W] : Type _ :=
  Set.range
    (fun T : W ≃ₗ[K] Module.Dual K W ↦ _root_.Projectivization.map T.toLinearMap T.injective)

/-- The canonical map sending a linear isomorphism `W ≃ₗ[K] Module.Dual K W` to the linear
correlation of `ℙ K W` it induces. -/
def toLinearCorrelation {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (T : W ≃ₗ[K] Module.Dual K W) : LinearCorrelation K W :=
  ⟨_root_.Projectivization.map T.toLinearMap T.injective, T, rfl⟩

/-- Definitional unfolding of `PaperLib.Projectivization.toLinearCorrelation`. -/
theorem toLinearCorrelation_val {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (T : W ≃ₗ[K] Module.Dual K W) :
    (toLinearCorrelation T).val = _root_.Projectivization.map T.toLinearMap T.injective := by
  rfl

/-- Projective equivalence on linear isomorphisms `W ≃ₗ[K] Module.Dual K W`, defined as equality
up to multiplication by a nonzero scalar in `Kˣ`. -/
@[expose] def projEquivLinearIso (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :
    Setoid (W ≃ₗ[K] Module.Dual K W) :=
  (MulAction.orbitRel Kˣ (W →ₗ[K] Module.Dual K W)).comap LinearEquiv.toLinearMap

/-- Projective equivalence on nondegenerate bilinear forms `W × W → K`, defined as equality up to
multiplication by a nonzero scalar in `Kˣ`. -/
@[expose] def projEquivNondegenBilinForm (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :
    Setoid {B : LinearMap.BilinForm K W // B.Nondegenerate} :=
  (MulAction.orbitRel Kˣ (LinearMap.BilinForm K W)).comap Subtype.val

/-- Two injective linear maps `f, g : W →ₗ[K] V` induce the same projective map `ℙ K W → ℙ K V`
if and only if they differ by a nonzero scalar multiple. -/
theorem map_eq_map_iff {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V]
    (f g : W →ₗ[K] V) (hf : Function.Injective f) (hg : Function.Injective g) :
    _root_.Projectivization.map f hf = _root_.Projectivization.map g hg ↔
      ∃ c : Kˣ, c • g = f := by
  constructor
  · intro h
    have hpt : ∀ u : W, u ≠ 0 → ∃ c : Kˣ, c • g u = f u := by
      intro u hu
      have hu' := congr_fun h (mk K u hu)
      simp only [map_mk, mk_eq_mk_iff] at hu'
      exact hu'
    rcases subsingleton_or_nontrivial W with hW | hW
    · refine ⟨1, ?_⟩
      ext x
      simp only [one_smul, Subsingleton.elim x 0, map_zero]
    · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : W)
      obtain ⟨c₀, hc₀⟩ := hpt u₀ hu₀
      refine ⟨c₀, ?_⟩
      ext u
      change (c₀ : K) • g u = f u
      have hc₀' : (c₀ : K) • g u₀ = f u₀ := hc₀
      by_cases hdep : ∃ a : K, u = a • u₀
      · obtain ⟨a, rfl⟩ := hdep
        rw [map_smul, map_smul, smul_comm (c₀ : K) a (g u₀), hc₀']
      · have hu : u ≠ 0 := by
          rintro rfl
          exact hdep ⟨0, (zero_smul K u₀).symm⟩
        have huu₀ : u + u₀ ≠ 0 := by
          intro hsum
          apply hdep
          refine ⟨-1, ?_⟩
          rw [neg_one_smul, eq_neg_iff_add_eq_zero]
          exact hsum
        obtain ⟨cu, hcu⟩ := hpt u hu
        obtain ⟨c₁, hc₁⟩ := hpt (u + u₀) huu₀
        have hcu' : (cu : K) • g u = f u := hcu
        have hc₁' : (c₁ : K) • g (u + u₀) = f (u + u₀) := hc₁
        have hlin : ((cu : K) - (c₁ : K)) • u + ((c₀ : K) - (c₁ : K)) • u₀ = 0 := by
          apply hg
          rw [map_add, map_smul, map_smul, map_zero, sub_smul, sub_smul,
            hcu', hc₀', sub_add_sub_comm, ← map_add f, ← smul_add, ← map_add g, hc₁', sub_self]
        have hcu_eq : (cu : K) - (c₁ : K) = 0 := by
          by_contra hne
          apply hdep
          have h1 : ((cu : K) - (c₁ : K)) • u = -(((c₀ : K) - (c₁ : K)) • u₀) :=
            eq_neg_of_add_eq_zero_left hlin
          have h2 := congr_arg (fun x ↦ ((cu : K) - (c₁ : K))⁻¹ • x) h1
          simp only [← neg_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
          exact ⟨((cu : K) - (c₁ : K))⁻¹ * -((c₀ : K) - (c₁ : K)), h2⟩
        rw [hcu_eq, zero_smul, zero_add, smul_eq_zero] at hlin
        have hc₀_eq : (c₀ : K) - (c₁ : K) = 0 := hlin.resolve_right hu₀
        have h_eq : (c₀ : K) = (cu : K) := by
          calc (c₀ : K) = (c₁ : K) := sub_eq_zero.mp hc₀_eq
            _ = (cu : K) := (sub_eq_zero.mp hcu_eq).symm
        rw [h_eq, hcu']
  · rintro ⟨c, rfl⟩
    ext x
    induction x using _root_.Projectivization.ind with | h u hu =>
    simp only [map_mk, mk_eq_mk_iff]
    exact ⟨c, rfl⟩

/-- Two linear isomorphisms induce the same linear correlation iff they are projectively
equivalent. -/
@[simp, grind =]
theorem toLinearCorrelation_eq_iff {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (T₁ T₂ : W ≃ₗ[K] Module.Dual K W) :
    toLinearCorrelation T₁ = toLinearCorrelation T₂ ↔ (projEquivLinearIso K W).r T₁ T₂ :=
  Subtype.ext_iff.trans (map_eq_map_iff T₁.toLinearMap T₂.toLinearMap T₁.injective T₂.injective)

/-- Canonical bijection between projective equivalence classes of linear isomorphisms
`W ≃ₗ[K] Module.Dual K W` and linear correlations of `ℙ K W`. -/
noncomputable def equivQuotLinearIso (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :
    Quotient (projEquivLinearIso K W) ≃ LinearCorrelation K W :=
  Equiv.ofBijective
    (Quotient.lift toLinearCorrelation fun _ _ h ↦ (toLinearCorrelation_eq_iff _ _).mpr h)
    ⟨Quotient.ind₂ fun _ _ h ↦ Quotient.sound ((toLinearCorrelation_eq_iff _ _).mp h),
     fun ⟨_, T, hT⟩ ↦ ⟨Quotient.mk _ T, Subtype.ext hT⟩⟩

/-- Evaluation of `PaperLib.Projectivization.equivQuotLinearIso` on a quotient representative. -/
@[simp]
theorem equivQuotLinearIso_mk {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (T : W ≃ₗ[K] Module.Dual K W) :
    equivQuotLinearIso K W (Quotient.mk _ T) = toLinearCorrelation T := by rfl

/-- Evaluation of the inverse of `PaperLib.Projectivization.equivQuotLinearIso` on a linear
correlation. -/
@[simp]
theorem equivQuotLinearIso_symm_apply {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (T : W ≃ₗ[K] Module.Dual K W) :
    (equivQuotLinearIso K W).symm (toLinearCorrelation T) = Quotient.mk _ T := by
  apply (equivQuotLinearIso K W).injective
  rw [Equiv.apply_symm_apply, equivQuotLinearIso_mk]

/-- Canonical bijection between nondegenerate bilinear forms on a finite-dimensional space `W`
and linear isomorphisms `W ≃ₗ[K] Module.Dual K W`. -/
noncomputable def nondegenBilinFormEquivLinearIso (K W : Type*) [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] :
    {B : LinearMap.BilinForm K W // B.Nondegenerate} ≃ (W ≃ₗ[K] Module.Dual K W) where
  toFun B := B.1.toDual B.2
  invFun T := ⟨T.toLinearMap, LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr T.ker⟩
  left_inv _ := by ext x y; rfl
  right_inv _ := by ext x y; rfl

/-- Evaluation of `PaperLib.Projectivization.nondegenBilinFormEquivLinearIso`. -/
@[simp]
theorem nondegenBilinFormEquivLinearIso_apply {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (B : {B : LinearMap.BilinForm K W // B.Nondegenerate}) :
    nondegenBilinFormEquivLinearIso K W B = B.1.toDual B.2 := by rfl

/-- Evaluation of the inverse of `PaperLib.Projectivization.nondegenBilinFormEquivLinearIso`. -/
@[simp]
theorem nondegenBilinFormEquivLinearIso_symm_apply {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (T : W ≃ₗ[K] Module.Dual K W) :
    (nondegenBilinFormEquivLinearIso K W).symm T =
      ⟨T.toLinearMap, LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr T.ker⟩ := by rfl

/-- Induced bijection on projective equivalence classes between nondegenerate bilinear forms and
linear isomorphisms `W ≃ₗ[K] Module.Dual K W`. -/
noncomputable def equivQuotBilinForm (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] :
    Quotient (projEquivNondegenBilinForm K W) ≃ Quotient (projEquivLinearIso K W) :=
  Quotient.congr (nondegenBilinFormEquivLinearIso K W) fun _ _ ↦ Iff.rfl

/-- Evaluation of `PaperLib.Projectivization.equivQuotBilinForm` on a quotient representative. -/
@[simp]
theorem equivQuotBilinForm_apply {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (B : {B : LinearMap.BilinForm K W // B.Nondegenerate}) :
    equivQuotBilinForm K W (Quotient.mk _ B) = Quotient.mk _ (B.1.toDual B.2) := by rfl

/-- Evaluation of the inverse of `PaperLib.Projectivization.equivQuotBilinForm` on a quotient
representative. -/
@[simp]
theorem equivQuotBilinForm_symm_apply {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (T : W ≃ₗ[K] Module.Dual K W) :
    (equivQuotBilinForm K W).symm (Quotient.mk _ T) =
      Quotient.mk _ ⟨T.toLinearMap,
        LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr T.ker⟩ := by
  rfl

/-- Linear correlations of `ℙ K W` are canonically identified with projective equivalence classes
of nondegenerate bilinear forms on `W`, and equivalently with projective equivalence classes of
linear isomorphisms `W ≃ₗ[K] Module.Dual K W`. -/
theorem linearCorrelation_identifications (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] :
    ∃ (e₁ : LinearCorrelation K W ≃ Quotient (projEquivNondegenBilinForm K W))
      (e₂ : LinearCorrelation K W ≃ Quotient (projEquivLinearIso K W)),
      (∀ B : {B : LinearMap.BilinForm K W // B.Nondegenerate},
        e₁ (toLinearCorrelation (B.1.toDual B.2)) = Quotient.mk _ B) ∧
      (∀ T : W ≃ₗ[K] Module.Dual K W,
        e₂ (toLinearCorrelation T) = Quotient.mk _ T) := by
  let e₂ := (equivQuotLinearIso K W).symm
  let e₁ := e₂.trans (equivQuotBilinForm K W).symm
  have he₂ : ∀ T : W ≃ₗ[K] Module.Dual K W, e₂ (toLinearCorrelation T) = Quotient.mk _ T := by
    intro T
    apply (equivQuotLinearIso K W).injective
    exact (equivQuotLinearIso K W).apply_symm_apply (toLinearCorrelation T)
  refine ⟨e₁, e₂, ?_, he₂⟩
  intro B
  simp only [e₁, Equiv.trans_apply, he₂]
  rfl

end LinearCorrelations

/-! ### Affine cross-ratio `[x, y, w, ∞]` and projective relative midpoints -/

section AffineCrossRatioAndMidpoint

/-- For `z = ∞`, the simplified affine cross-ratio `[x, y, w, ∞] := (x - w) / (y - w)` on the
affine line `A¹(K)` over a field `K`. -/
def crossRatioInf {K : Type*} [Field K] (x y w : K) : K :=
  (x - w) / (y - w)

/-- Definitional unfolding of `PaperLib.Projectivization.crossRatioInf`. -/
theorem crossRatioInf_def {K : Type*} [Field K] (x y w : K) :
    crossRatioInf x y w = (x - w) / (y - w) := by rfl

/-- The affine group `Aff(A¹(K))` of transformations `t ↦ a * t + b` with `a ≠ 0`. -/
def AffLine (K : Type*) [Field K] : Set (K → K) :=
  {g | ∃ a b : K, a ≠ 0 ∧ ∀ t : K, g t = a * t + b}

/-- Membership characterization for `PaperLib.Projectivization.AffLine`. -/
@[grind =]
theorem mem_affLine_iff {K : Type*} [Field K] (g : K → K) :
    g ∈ AffLine K ↔ ∃ a b : K, a ≠ 0 ∧ ∀ t : K, g t = a * t + b := Iff.rfl

/-- Two ordered triples `(x, y, w)` and `(x', y', w')` in `A¹(K)` with `y ≠ w` and `y' ≠ w'`
have equal affine cross-ratio `[x, y, w, ∞] = [x', y', w', ∞]` if and only if there exists an
affine transformation `g ∈ Aff(A¹(K))` mapping `(x, y, w)` to `(x', y', w')`. -/
theorem crossRatioInf_eq_iff_exists_affLine {K : Type*} [Field K]
    (x y w x' y' w' : K) (hyw : y ≠ w) (hyw' : y' ≠ w') :
    crossRatioInf x y w = crossRatioInf x' y' w' ↔
      ∃ g ∈ AffLine K, x' = g x ∧ y' = g y ∧ w' = g w := by
  have hyw_sub : y - w ≠ 0 := sub_ne_zero.mpr hyw
  have hyw'_sub : y' - w' ≠ 0 := sub_ne_zero.mpr hyw'
  constructor
  · intro h
    rw [crossRatioInf_def, crossRatioInf_def] at h
    let a := (y' - w') / (y - w)
    let b := w' - a * w
    refine ⟨fun t ↦ a * t + b, ⟨a, b, div_ne_zero hyw'_sub hyw_sub, fun _ ↦ rfl⟩, ?_, ?_, ?_⟩
    · dsimp [a, b]
      have h1 : (y' - w') / (y - w) * (x - w) = x' - w' := by
        calc (y' - w') / (y - w) * (x - w)
            = (y' - w') * ((x - w) / (y - w)) := by ring
          _ = (y' - w') * ((x' - w') / (y' - w')) := by rw [h]
          _ = x' - w' := mul_div_cancel₀ _ hyw'_sub
      linear_combination -h1
    · dsimp [a, b]
      have h1 : (y' - w') / (y - w) * (y - w) = y' - w' := div_mul_cancel₀ _ hyw_sub
      linear_combination -h1
    · dsimp [a, b]
      ring
  · rintro ⟨g, ⟨a, b, ha, hg⟩, rfl, rfl, rfl⟩
    rw [crossRatioInf_def, crossRatioInf_def, hg x, hg y, hg w]
    have h1 : a * x + b - (a * w + b) = a * (x - w) := by ring
    have h2 : a * y + b - (a * w + b) = a * (y - w) := by ring
    rw [h1, h2, mul_div_mul_left _ _ ha]

/-- The projective point `R_{[a,b]}(x) ∈ ℝℙ¹ ≅ OnePoint ℝ` relative to which `x` is the midpoint
of `[a, b]`: namely `∞` if `2x = a + b`, and `((a + b)x - 2ab) / (2x - (a + b))` otherwise. -/
noncomputable def relativeMidpoint (a b x : ℝ) : OnePoint ℝ :=
  if 2 * x = a + b then OnePoint.infty
  else ↑(((a + b) * x - 2 * a * b) / (2 * x - (a + b)))

/-- Definitional unfolding of `PaperLib.Projectivization.relativeMidpoint`. -/
theorem relativeMidpoint_def (a b x : ℝ) :
    relativeMidpoint a b x =
      if 2 * x = a + b then OnePoint.infty
      else ↑(((a + b) * x - 2 * a * b) / (2 * x - (a + b))) := by rfl

/-- If `a < x < b` and `T ∈ GL(2, ℝ)` sends the harmonic point `H = relativeMidpoint a b x` to
`∞`, then `T(a)` and `T(b)` are finite real numbers and `T(x) = (T(a) + T(b)) / 2`. -/
theorem relative_midpoint_rp1 (a b x : ℝ) (ha : a < x) (hb : x < b)
    (T : GL (Fin 2) ℝ) (hT : T • relativeMidpoint a b x = OnePoint.infty) :
    ∃ ta tb : ℝ, T • (a : OnePoint ℝ) = ↑ta ∧ T • (b : OnePoint ℝ) = ↑tb ∧
      T • (x : OnePoint ℝ) = ↑((ta + tb) / 2) := by
  have hdet : T 0 0 * T 1 1 - T 0 1 * T 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using T.det_ne_zero
  have ⟨hrel, hda, hdb, hdx⟩ :
      T 1 0 * ((a + b) * x - 2 * a * b) + T 1 1 * (2 * x - (a + b)) = 0 ∧
      T 1 0 * a + T 1 1 ≠ 0 ∧
      T 1 0 * b + T 1 1 ≠ 0 ∧
      T 1 0 * x + T 1 1 ≠ 0 := by
    rw [relativeMidpoint_def] at hT
    split_ifs at hT with h2x
    · rw [OnePoint.smul_infty_eq_self_iff] at hT
      refine ⟨by grind, by grind, by grind, by grind⟩
    · rw [OnePoint.smul_some_eq_ite] at hT
      split_ifs at hT with hden
      · refine ⟨by grind, ?_, ?_, ?_⟩
        · intro h0
          have : (x - a) * (b - a) ≠ 0 := ne_of_gt (mul_pos (by linarith) (by linarith))
          grind
        · intro h0
          have : (b - x) * (b - a) ≠ 0 := ne_of_gt (mul_pos (by linarith) (by linarith))
          grind
        · intro h0
          have : (x - a) * (b - x) ≠ 0 := ne_of_gt (mul_pos (by linarith) (by linarith))
          grind
      · exact (OnePoint.coe_ne_infty _ hT).elim
  refine ⟨(T 0 0 * a + T 0 1) / (T 1 0 * a + T 1 1),
          (T 0 0 * b + T 0 1) / (T 1 0 * b + T 1 1), ?_, ?_, ?_⟩
  · simp [OnePoint.smul_some_eq_ite, hda]
  · simp [OnePoint.smul_some_eq_ite, hdb]
  · rw [OnePoint.smul_some_eq_ite, ite_eq_right hdx, OnePoint.coe_eq_coe]
    grind

/-- Positive witness for `AffLine ℝ`: scaling by `2` and shifting by `1` lies in `AffLine ℝ`. -/
theorem exists_mem_affLine_real : ∃ g : ℝ → ℝ, g ∈ AffLine ℝ :=
  ⟨fun t ↦ 2 * t + 1, 2, 1, two_ne_zero, fun _ ↦ rfl⟩

/-- Negative witness for `AffLine ℝ`: the squaring map `t ↦ t^2` does not belong to `AffLine ℝ`. -/
theorem exists_not_mem_affLine_real : ∃ g : ℝ → ℝ, g ∉ AffLine ℝ := by
  refine ⟨fun t ↦ t ^ 2, ?_⟩
  rintro ⟨a, b, _, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num at h0 h1 h2
  linarith

end AffineCrossRatioAndMidpoint

end PaperLib.Projectivization

/-! ### Bilinear correlation matrix inverse and synthetic projective plane duality -/

namespace PaperLib.LinearMap.BilinForm

/-- Let `B : V × V → F` be a nondegenerate bilinear form on a finite-dimensional vector space `V`
with basis `𝓑`. The matrix of the inverse correlation `C_B⁻¹ : V* → V` (where `C_B(v) = B(·, v)`)
with respect to the dual basis `𝓑.dualBasis` and `𝓑` is the inverse of the matrix of `B`. -/
theorem toMatrix_toDual_symm_eq_inv {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype ι] [DecidableEq ι]
    (𝓑 : Module.Basis ι F V) (B : _root_.LinearMap.BilinForm F V) (hB : B.Nondegenerate) :
    let C_B : V ≃ₗ[F] Module.Dual F V := B.flip.toDual hB.flip
    _root_.LinearMap.toMatrix 𝓑.dualBasis 𝓑 C_B.symm.toLinearMap =
      (_root_.LinearMap.BilinForm.toMatrix 𝓑 B)⁻¹ := by
  intro C_B
  have h1 :
      _root_.LinearMap.BilinForm.toMatrix 𝓑 B =
        _root_.LinearMap.toMatrix 𝓑 𝓑.dualBasis C_B.toLinearMap := by
    ext i j
    rw [_root_.LinearMap.toMatrix_apply, _root_.LinearMap.BilinForm.toMatrix_apply]
    simp only [_root_.LinearMap.BilinForm.toDual, LinearEquiv.coe_coe,
      _root_.LinearMap.linearEquivOfInjective_apply, Module.Basis.dualBasis_repr,
      _root_.LinearMap.BilinForm.flip_apply, C_B]
  rw [h1]
  symm
  apply Matrix.inv_eq_left_inv
  rw [← _root_.LinearMap.toMatrix_comp]
  simp only [LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
    _root_.LinearMap.toMatrix_id_eq_basis_toMatrix, Module.Basis.toMatrix_self]

end PaperLib.LinearMap.BilinForm

namespace PaperLib.Configuration.ProjectivePlane

/-- Let `(starPt, starLine)` be a correlation (incidence-reversing bijection between points and
lines) between projective planes `(P₁, L₁)` and `(P₂, L₂)`. If `ℓ = starPt p` and `m = starPt q`
are distinct lines in `L₂`, then the inverse correlation sends their intersection `ℓ ∩ m` to the
unique line joining `p` and `q`. -/
theorem correlation_inter_eq_mkLine
    {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [_root_.Configuration.ProjectivePlane P₁ L₁] [_root_.Configuration.ProjectivePlane P₂ L₂]
    (starPt : P₁ ≃ L₂) (starLine : L₁ ≃ P₂)
    (h_inc : ∀ (p : P₁) (l : L₁), p ∈ l ↔ starLine l ∈ starPt p)
    {p q : P₁} {ℓ m : L₂} (hℓm : ℓ ≠ m)
    (hℓ : ℓ = starPt p) (hm : m = starPt q)
    (hpq : p ≠ q := fun h ↦ hℓm (hℓ.trans ((congrArg starPt h).trans hm.symm))) :
    starLine.symm (_root_.Configuration.HasPoints.mkPoint hℓm) =
      _root_.Configuration.HasLines.mkLine hpq := by
  have hp1 : p ∈ starLine.symm (_root_.Configuration.HasPoints.mkPoint hℓm) := by
    rw [h_inc, Equiv.apply_symm_apply, ← hℓ]
    exact (_root_.Configuration.HasPoints.mkPoint_ax hℓm).1
  have hq1 : q ∈ starLine.symm (_root_.Configuration.HasPoints.mkPoint hℓm) := by
    rw [h_inc, Equiv.apply_symm_apply, ← hm]
    exact (_root_.Configuration.HasPoints.mkPoint_ax hℓm).2
  have h2 := _root_.Configuration.HasLines.mkLine_ax (L := L₁) hpq
  exact (_root_.Configuration.Nondegenerate.eq_or_eq hp1 hq1 h2.1 h2.2).resolve_left hpq

end PaperLib.Configuration.ProjectivePlane
