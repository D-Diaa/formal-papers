module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Cartan--Dieudonné Orthogonal Reflections, Projective Dwork Point Counts, and Moduli Bridging

This module links orthogonal Picard--Lefschetz reflections, exact finite-field projective Dwork
hypersurface point counts, and twisted self-dual intertwiner moduli under standard Lean axioms:
1. **Orthogonal groups and Cartan--Dieudonné**: `OrthogonalAut B`, `SpecialOrthogonalAut B`,
   `(orthogonalDetHom B g) ^ 2 = 1`, `[O(V, B) : SO(V, B)] = 2`, and `reflectionSubgroup_eq_top`.
2. **Projective Dwork point counts (`X_t(𝔽_q)`)**: free `𝔽_qˣ` scaling divisibility, **Theorem A**
   (coprime Fermat hyperplane bijection at `t = 0`), and **Theorem B** (`N = 2` quadric point count
   `1 + quadraticChar Fq (t ^ 2 - 1)` in odd characteristic).
3. **Self-dual intertwiner torsors and sharpness**: centralizer torsors and subgroup trivialization
   for `SymplecticIntertwinerSet` / `OrthogonalIntertwinerSet`, plus `ZMod 7` (`N = 3`) and
   isotropic `ZMod 5` sharpness counterexamples.

## Main declarations

* `OrthogonalDworkBridge.OrthogonalAut`, `OrthogonalDworkBridge.SpecialOrthogonalAut`
* `OrthogonalDworkBridge.orthReflection`, `OrthogonalDworkBridge.reflectionSubgroup_eq_top`
* `OrthogonalDworkBridge.dworkPointCount_zero_of_coprime`
* `OrthogonalDworkBridge.dworkPointCount_two_eq_one_add_quadraticChar`
* `OrthogonalDworkBridge.SymplecticIntertwinerSet`
* `OrthogonalDworkBridge.dworkPointCount_three_zero_zmod7`
* `OrthogonalDworkBridge.not_isCompl_span_orthogonal_of_isotropic`
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.OrthogonalDworkBridge

/-! ### 1. Orthogonal and Special Orthogonal Automorphism Groups -/

section RingOrthogonalGroup
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The orthogonal automorphism subgroup `O(M, B) ≤ (M ≃ₗ[R] M)` preserving a bilinear form `B`. -/
def OrthogonalAut (B : LinearMap.BilinForm R M) : Subgroup (M ≃ₗ[R] M) where
  carrier := {g : M ≃ₗ[R] M | ∀ x y : M, B (g x) (g y) = B x y}
  one_mem' _ _ := rfl
  mul_mem' {f g} hf hg x y := (hf (g x) (g y)).trans (hg x y)
  inv_mem' {f} hf x y := by
    have hx : f ((f⁻¹ : M ≃ₗ[R] M) x) = x := LinearEquiv.congr_fun (mul_inv_cancel f) x
    have hy : f ((f⁻¹ : M ≃ₗ[R] M) y) = y := LinearEquiv.congr_fun (mul_inv_cancel f) y
    rw [← hf, hx, hy]

/-- Membership criterion for `OrthogonalAut B`. -/
theorem mem_orthogonalAut_iff {B : LinearMap.BilinForm R M} {g : M ≃ₗ[R] M} :
    g ∈ OrthogonalAut B ↔ ∀ x y : M, B (g x) (g y) = B x y := Iff.rfl

/-- An orthogonal automorphism preserves diagonal self-pairings `B x x`. -/
theorem orthogonalAut_apply_self {B : LinearMap.BilinForm R M} {g : M ≃ₗ[R] M}
    (hg : g ∈ OrthogonalAut B) (x : M) : B (g x) (g x) = B x x := hg x x

/-- An orthogonal automorphism satisfies `B.comp ↑g ↑g = B` as bilinear forms. -/
theorem orthogonalAut_comp_eq {B : LinearMap.BilinForm R M} {g : M ≃ₗ[R] M}
    (hg : g ∈ OrthogonalAut B) : B.comp (g : M →ₗ[R] M) (g : M →ₗ[R] M) = B := by
  ext x y
  exact hg x y

/-- The determinant homomorphism `det : O(M, B) →* Rˣ` obtained by restricting `LinearEquiv.det`. -/
noncomputable def orthogonalDetHom (B : LinearMap.BilinForm R M) : OrthogonalAut B →* Rˣ :=
  LinearEquiv.det.comp (OrthogonalAut B).subtype

@[scoped simp] theorem orthogonalDetHom_apply (B : LinearMap.BilinForm R M) (g : OrthogonalAut B) :
    orthogonalDetHom B g = LinearEquiv.det g.1 := rfl

/-- The special orthogonal subgroup `SO(M, B)` inside `O(M, B)`, defined as `ker(det)`. -/
noncomputable def SpecialOrthogonalAut (B : LinearMap.BilinForm R M) : Subgroup (OrthogonalAut B) :=
  (orthogonalDetHom B).ker

/-- Membership in `SpecialOrthogonalAut B` holds if and only if `LinearEquiv.det g.1 = 1`. -/
theorem mem_specialOrthogonalAut_iff {B : LinearMap.BilinForm R M} {g : OrthogonalAut B} :
    g ∈ SpecialOrthogonalAut B ↔ LinearEquiv.det g.1 = 1 := Iff.rfl

/-- Polarization identity `4 B(x, y) = B(x + y, x + y) - B(x - y, x - y)` for symmetric `B`. -/
theorem four_mul_apply_eq_sub {B : LinearMap.BilinForm R M} (hSymm : B.IsSymm) (x y : M) :
    (4 : R) * B x y = B (x + y) (x + y) - B (x - y) (x - y) := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hSymm.eq y x]
  ring

/-- Parallelogram identity `B(v - e, v - e) + B(v + e, v + e) = 2 B(v, v) + 2 B(e, e)`. -/
theorem parallelogram_bilinForm {B : LinearMap.BilinForm R M} (hSymm : B.IsSymm) (v e : M) :
    B (v - e) (v - e) + B (v + e) (v + e) = (2 : R) * B v v + (2 : R) * B e e := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hSymm.eq e v]
  ring
end RingOrthogonalGroup

/-! ### 2. Determinant Dichotomy, Anisotropic Bases, and Picard--Lefschetz Reflections -/

section FieldOrthogonalReflections
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field with `(2 : K) ≠ 0`, every nontrivial nondegenerate symmetric bilinear space admits
an anisotropic vector `δ` (`B δ δ ≠ 0`). -/
theorem exists_anisotropic_of_nontrivial [Nontrivial V] {B : LinearMap.BilinForm K V}
    (hChar : (2 : K) ≠ 0) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate) :
    ∃ δ : V, B δ δ ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨y, hy⟩ := Classical.not_forall.mp (mt (hNondegen.1 x) hx)
  by_contra hIso
  push Not at hIso
  have hFour : (4 : K) * B x y = 0 := by
    rw [four_mul_apply_eq_sub hSymm x y, hIso (x + y), hIso (x - y), sub_self]
  have hFourNe : (4 : K) ≠ 0 := by
    rw [show (4 : K) = (2 : K) * (2 : K) by norm_num]
    exact mul_ne_zero hChar hChar
  exact hy ((mul_eq_zero.mp hFour).resolve_left hFourNe)

/-- Underlying map of the Picard--Lefschetz reflection: `v ↦ v - (2 B(v, δ) / B(δ, δ)) • δ`. -/
noncomputable def orthReflectionFun (B : LinearMap.BilinForm K V) (δ v : V) : V :=
  v - (2 * B v δ / B δ δ) • δ

@[simp] theorem orthReflectionFun_zero (B : LinearMap.BilinForm K V) (δ : V) :
    orthReflectionFun B δ 0 = 0 := by simp [orthReflectionFun]

/-- Applying `orthReflectionFun B δ` to an anisotropic root `δ` negates `δ`. -/
theorem orthReflectionFun_self {B : LinearMap.BilinForm K V} {δ : V} (hδ : B δ δ ≠ 0) :
    orthReflectionFun B δ δ = -δ := by
  unfold orthReflectionFun
  rw [mul_div_cancel_right₀ (2 : K) hδ]
  calc
    δ - (2 : K) • δ = (1 : K) • δ - (2 : K) • δ := by rw [one_smul]
    _ = ((1 : K) - 2) • δ := (sub_smul (1 : K) (2 : K) δ).symm
    _ = (-1 : K) • δ := by norm_num
    _ = -δ := neg_one_smul K δ

/-- Any vector `v` satisfying `B v δ = 0` is fixed by `orthReflectionFun B δ`. -/
theorem orthReflectionFun_of_ortho {B : LinearMap.BilinForm K V} {δ v : V} (hv : B v δ = 0) :
    orthReflectionFun B δ v = v := by simp [orthReflectionFun, hv]

/-- For an anisotropic vector `δ` (`B δ δ ≠ 0`), `orthReflectionFun B δ` is involutive. -/
theorem orthReflectionFun_involutive {B : LinearMap.BilinForm K V} {δ : V} (hδ : B δ δ ≠ 0) :
    Function.Involutive (orthReflectionFun B δ) := by
  intro v
  unfold orthReflectionFun
  set c : K := 2 * B v δ / B δ δ
  have hPair : B (v - c • δ) δ = -B v δ := by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ (2 * B v δ) hδ]
    ring
  have hCoeff : 2 * B (v - c • δ) δ / B δ δ = -c := by
    rw [hPair]
    simp only [c]
    ring
  rw [hCoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Linear map packaging of `orthReflectionFun B δ`. -/
noncomputable def orthReflectionLinearMap (B : LinearMap.BilinForm K V) (δ : V) : V →ₗ[K] V where
  toFun := orthReflectionFun B δ
  map_add' x y := by
    unfold orthReflectionFun
    rw [map_add, LinearMap.add_apply, mul_add, add_div, add_smul]
    abel
  map_smul' r x := by
    unfold orthReflectionFun
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      show 2 * (r * B x δ) / B δ δ = r * (2 * B x δ / B δ δ) by ring, mul_smul, smul_sub]

/-- Picard--Lefschetz orthogonal reflection `R_δ : V ≃ₗ[K] V` along an anisotropic root `δ`. -/
noncomputable def orthReflection (B : LinearMap.BilinForm K V) (δ : V) (hδ : B δ δ ≠ 0) :
    V ≃ₗ[K] V :=
  LinearEquiv.ofInvolutive (orthReflectionLinearMap B δ) (orthReflectionFun_involutive hδ)

/-- Pointwise formula for `orthReflection B δ hδ`. -/
theorem orthReflection_apply (B : LinearMap.BilinForm K V) (δ : V) (hδ : B δ δ ≠ 0) (v : V) :
    orthReflection B δ hδ v = v - (2 * B v δ / B δ δ) • δ := rfl

/-- An anisotropic reflection sends its root `δ` to `-δ`. -/
theorem orthReflection_self {B : LinearMap.BilinForm K V} {δ : V} (hδ : B δ δ ≠ 0) :
    orthReflection B δ hδ δ = -δ := orthReflectionFun_self hδ

/-- For symmetric `B`, an anisotropic reflection fixes `(K ∙ δ)ᗮ` pointwise. -/
theorem orthReflection_of_mem_orthogonal {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm)
    {δ w : V} (hδ : B δ δ ≠ 0) (hw : w ∈ B.orthogonal (K ∙ δ)) : orthReflection B δ hδ w = w :=
  orthReflectionFun_of_ortho ((hSymm.eq w δ).trans (hw δ (Submodule.mem_span_singleton_self δ)))

/-- An anisotropic reflection is involutive in `(V ≃ₗ[K] V)`. -/
theorem orthReflection_mul_self {B : LinearMap.BilinForm K V} {δ : V} (hδ : B δ δ ≠ 0) :
    orthReflection B δ hδ * orthReflection B δ hδ = 1 := by
  ext v
  exact orthReflectionFun_involutive hδ v

/-- Every anisotropic reflection `orthReflection B δ hδ` preserves any symmetric form `B`. -/
theorem orthReflection_mem_orthogonalAut {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm)
    {δ : V} (hδ : B δ δ ≠ 0) : orthReflection B δ hδ ∈ OrthogonalAut B := by
  intro x y
  simp only [orthReflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hSymm.eq δ y]
  field_simp [hδ]
  ring

/-- Bundled element of `OrthogonalAut B` attached to an anisotropic root `δ`. -/
noncomputable def orthReflectionAut (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm)
    (δ : V) (hδ : B δ δ ≠ 0) : OrthogonalAut B :=
  ⟨orthReflection B δ hδ, orthReflection_mem_orthogonalAut hSymm hδ⟩

/-- Generating set of `OrthogonalAut B` consisting of all anisotropic reflections. -/
def reflectionSet (B : LinearMap.BilinForm K V) : Set (OrthogonalAut B) :=
  {r : OrthogonalAut B | ∃ (δ : V) (hδ : B δ δ ≠ 0), r.1 = orthReflection B δ hδ}

/-- Subgroup of `OrthogonalAut B` generated by anisotropic Picard--Lefschetz reflections. -/
def reflectionSubgroup (B : LinearMap.BilinForm K V) : Subgroup (OrthogonalAut B) :=
  Subgroup.closure (reflectionSet B)

/-- Every bundled anisotropic reflection belongs to `reflectionSubgroup B`. -/
theorem orthReflectionAut_mem_reflectionSubgroup {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm)
    {δ : V} (hδ : B δ δ ≠ 0) : orthReflectionAut B hSymm δ hδ ∈ reflectionSubgroup B :=
  Subgroup.subset_closure ⟨δ, hδ, rfl⟩

/-- If `B v v = B e e` and `v - e` is anisotropic, `R_{v - e}` maps `v` to `e`. -/
theorem orthReflection_sub_eq_of_norm_eq {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm)
    {v e : V} (hNorm : B v v = B e e) (hSub : B (v - e) (v - e) ≠ 0) :
    orthReflection B (v - e) hSub v = e := by
  rw [orthReflection_apply]
  have hNum : 2 * B v (v - e) = B (v - e) (v - e) := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hSymm.eq e v, hNorm]
    ring
  rw [hNum, div_self hSub, one_smul, sub_sub_cancel]

/-- If `B v v = B e e` and `v + e` is anisotropic, `R_{v + e}` maps `v` to `-e`. -/
theorem orthReflection_add_eq_neg_of_norm_eq {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm)
    {v e : V} (hNorm : B v v = B e e) (hAdd : B (v + e) (v + e) ≠ 0) :
    orthReflection B (v + e) hAdd v = -e := by
  rw [orthReflection_apply]
  have hNum : 2 * B v (v + e) = B (v + e) (v + e) := by
    simp only [map_add, LinearMap.add_apply]
    rw [hSymm.eq e v, hNorm]
    ring
  rw [hNum, div_self hAdd, one_smul]
  abel

/-- Over a field with `(2 : K) ≠ 0`, if `B e e ≠ 0` and `B v v = B e e`, then `v - e` or `v + e`
is anisotropic. -/
theorem sub_or_add_anisotropic_of_norm_eq {B : LinearMap.BilinForm K V} (hChar : (2 : K) ≠ 0)
    (hSymm : B.IsSymm) {v e : V} (he : B e e ≠ 0) (hNorm : B v v = B e e) :
    B (v - e) (v - e) ≠ 0 ∨ B (v + e) (v + e) ≠ 0 := by
  by_contra hBoth
  push Not at hBoth
  have hSum := parallelogram_bilinForm hSymm v e
  rw [hBoth.1, hBoth.2, hNorm, add_zero] at hSum
  have hFour : (4 : K) * B e e = 0 := by linear_combination -hSum
  have hFourNe : (4 : K) ≠ 0 := by
    rw [show (4 : K) = (2 : K) * (2 : K) by norm_num]
    exact mul_ne_zero hChar hChar
  exact he ((mul_eq_zero.mp hFour).resolve_left hFourNe)
end FieldOrthogonalReflections

/-! ### 3. Finite-Dimensional Determinant, Index Two, and the Cartan--Dieudonné Theorem -/

section FiniteDimensionalOrthogonal
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On a finite-dimensional nondegenerate bilinear space `(V, B)`, every `g ∈ OrthogonalAut B`
satisfies `(LinearEquiv.det g) ^ 2 = 1`. -/
theorem det_sq_eq_one_of_mem_orthogonalAut {B : LinearMap.BilinForm K V}
    (hNondegen : B.Nondegenerate) {g : V ≃ₗ[K] V} (hg : g ∈ OrthogonalAut B) :
    LinearEquiv.det g ^ 2 = 1 := by
  let b := Module.finBasis K V
  have hDetB : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hNondegen
  let Mg := LinearMap.toMatrix b b (g : V →ₗ[K] V)
  have hMatEq : Mg.transpose * LinearMap.BilinForm.toMatrix b B * Mg =
      LinearMap.BilinForm.toMatrix b B := by
    rw [← LinearMap.BilinForm.toMatrix_comp b b B (g : V →ₗ[K] V) (g : V →ₗ[K] V),
      orthogonalAut_comp_eq hg]
  have hDetEq := congr_arg Matrix.det hMatEq
  have hDetMg : Mg.det = LinearMap.det (g : V →ₗ[K] V) := LinearMap.det_toMatrix b (g : V →ₗ[K] V)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hDetMg] at hDetEq
  have hZero : ((LinearEquiv.det g : K) ^ 2 - 1) * (LinearMap.BilinForm.toMatrix b B).det = 0 := by
    rw [LinearEquiv.coe_det]
    linear_combination hDetEq
  apply Units.ext
  simpa [Units.val_pow_eq_pow_val] using
    sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_right hDetB)

/-- For `g : OrthogonalAut B` on a finite-dimensional nondegenerate space,
`(orthogonalDetHom B g) ^ 2 = 1`. -/
theorem orthogonalDetHom_sq_eq_one {B : LinearMap.BilinForm K V}
    (hNondegen : B.Nondegenerate) (g : OrthogonalAut B) : orthogonalDetHom B g ^ 2 = 1 :=
  det_sq_eq_one_of_mem_orthogonalAut hNondegen g.2

/-- Every orthogonal automorphism on a finite-dimensional nondegenerate space has determinant
`1` or `-1` in `Kˣ`. -/
theorem orthogonalDetHom_eq_one_or_neg_one {B : LinearMap.BilinForm K V}
    (hNondegen : B.Nondegenerate) (g : OrthogonalAut B) :
    orthogonalDetHom B g = 1 ∨ orthogonalDetHom B g = -1 := by
  have hSqK : ((orthogonalDetHom B g : Kˣ) : K) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, orthogonalDetHom_sq_eq_one hNondegen g, Units.val_one]
  rcases sq_eq_one_iff.mp hSqK with hPos | hNeg
  · exact Or.inl (Units.ext hPos)
  · exact Or.inr (Units.ext hNeg)

/-- Existence of an orthogonal basis of anisotropic vectors for a nondegenerate symmetric
bilinear form on a finite-dimensional space over a field with `(2 : K) ≠ 0`. -/
theorem exists_orthogonal_basis_nondegenerate {B : LinearMap.BilinForm K V}
    (hChar : (2 : K) ≠ 0) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate) :
    ∃ v : Module.Basis (Fin (Module.finrank K V)) K V,
      B.iIsOrtho v ∧ ∀ i, B (v i) (v i) ≠ 0 := by
  let hInv2 : Invertible (2 : K) := invertibleOfNonzero hChar
  obtain ⟨v, hvOrtho⟩ := B.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hSymm)
  have hvBilin : B.iIsOrtho v := hvOrtho
  exact ⟨v, hvBilin, fun i ↦ hvBilin.not_isOrtho_basis_self_of_nondegenerate hNondegen i⟩

/-- Every Picard--Lefschetz orthogonal reflection `orthReflection B δ hδ` on a finite-dimensional
symmetric bilinear space has determinant `-1`. -/
theorem det_orthReflection {B : LinearMap.BilinForm K V} (hSymm : B.IsSymm)
    {δ : V} (hδ : B δ δ ≠ 0) : LinearEquiv.det (orthReflection B δ hδ) = -1 := by
  let p : Submodule K V := K ∙ δ
  let q : Submodule K V := B.orthogonal p
  let e : (p × q) ≃ₗ[K] V :=
    Submodule.prodEquivOfIsCompl p q (B.isCompl_span_singleton_orthogonal hδ)
  let f : Module.End K (p × q) := LinearMap.prodMap (-LinearMap.id) LinearMap.id
  have hConj : (orthReflection B δ hδ : V →ₗ[K] V) =
      (e : (p × q) →ₗ[K] V) ∘ₗ f ∘ₗ (e.symm : V →ₗ[K] (p × q)) := by
    apply LinearMap.ext
    intro v
    rcases hPair : e.symm v with ⟨u, w⟩
    rw [show v = e (u, w) by rw [← hPair, e.apply_symm_apply]]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    change orthReflection B δ hδ ((u : V) + (w : V)) = -(u : V) + (w : V)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp u.2
    rw [map_add, ← hc, map_smul, orthReflection_self hδ, smul_neg,
      orthReflection_of_mem_orthogonal hSymm hδ w.2]
  have hDetLin : LinearMap.det (orthReflection B δ hδ : V →ₗ[K] V) = -1 := by
    rw [hConj, LinearMap.det_conj f e]
    unfold f
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one,
      show (-LinearMap.id : Module.End K p) = (-1 : K) • LinearMap.id from
        (neg_one_smul K LinearMap.id).symm,
      LinearMap.det_smul, LinearMap.det_id,
      finrank_span_singleton (B.ne_zero_of_not_isOrtho_self δ hδ), pow_one, mul_one]
  apply Units.ext
  simpa [LinearEquiv.coe_det] using hDetLin

/-- On a nontrivial finite-dimensional nondegenerate symmetric bilinear space in characteristic
not `2`, `[O(V, B) : SO(V, B)] = 2`. -/
theorem specialOrthogonalAut_index_eq_two [Nontrivial V] {B : LinearMap.BilinForm K V}
    (hChar : (2 : K) ≠ 0) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate) :
    (SpecialOrthogonalAut B).index = 2 := by
  classical
  rw [SpecialOrthogonalAut, Subgroup.index_ker]
  obtain ⟨δ, hδ⟩ := exists_anisotropic_of_nontrivial hChar hSymm hNondegen
  have hOneMem : (1 : Kˣ) ∈ (orthogonalDetHom B).range := ⟨1, map_one (orthogonalDetHom B)⟩
  have hNegOneMem : (-1 : Kˣ) ∈ (orthogonalDetHom B).range :=
    ⟨orthReflectionAut B hSymm δ hδ, det_orthReflection hSymm hδ⟩
  have hNe : (1 : Kˣ) ≠ (-1 : Kˣ) := by
    intro hEq
    have hVal : (1 : K) = -1 := congr_arg Units.val hEq
    exact hChar (by linear_combination hVal)
  let eBool : Bool ≃ ↥(orthogonalDetHom B).range :=
    { toFun := fun b ↦ if b then ⟨1, hOneMem⟩ else ⟨-1, hNegOneMem⟩
      invFun := fun u ↦ decide (u.1 = 1)
      left_inv := fun b ↦ by
        cases b
        · simp [hNe.symm]
        · simp
      right_inv := by
        rintro ⟨u, g, rfl⟩
        rcases orthogonalDetHom_eq_one_or_neg_one hNondegen g with h1 | h2
        · simp [h1]
        · simp [h2, hNe.symm] }
  exact (Nat.card_congr eBool.symm).trans (by simp)
end FiniteDimensionalOrthogonal

section CartanDieudonneHelpers
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private lemma exists_ortho_decomp {B : LinearMap.BilinForm K V} {e : V} (he : B e e ≠ 0) (v : V) :
    ∃ (u : K ∙ e) (w : B.orthogonal (K ∙ e)), v = (u : V) + (w : V) := by
  let d := Submodule.prodEquivOfIsCompl (K ∙ e) (B.orthogonal (K ∙ e))
    (B.isCompl_span_singleton_orthogonal he)
  rcases hd : d.symm v with ⟨u, w⟩
  refine ⟨u, w, ?_⟩
  rw [← d.apply_symm_apply v, hd, Submodule.coe_prodEquivOfIsCompl']

private noncomputable def liftOrthogonalEquiv {B : LinearMap.BilinForm K V}
    {e : V} (he : B e e ≠ 0) (f : B.orthogonal (K ∙ e) ≃ₗ[K] B.orthogonal (K ∙ e)) : V ≃ₗ[K] V :=
  let d := Submodule.prodEquivOfIsCompl (K ∙ e) (B.orthogonal (K ∙ e))
    (B.isCompl_span_singleton_orthogonal he)
  d.symm.trans (((LinearEquiv.refl K (K ∙ e)).prodCongr f).trans d)

private lemma liftOrthogonalEquiv_span {B : LinearMap.BilinForm K V}
    {e : V} (he : B e e ≠ 0) (f : B.orthogonal (K ∙ e) ≃ₗ[K] B.orthogonal (K ∙ e)) (u : K ∙ e) :
    liftOrthogonalEquiv he f (u : V) = (u : V) := by
  unfold liftOrthogonalEquiv
  let hCompl := B.isCompl_span_singleton_orthogonal he
  simp only [LinearEquiv.trans_apply]
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left (K ∙ e) (B.orthogonal (K ∙ e)) hCompl u]
  simp [LinearEquiv.prodCongr_apply]

private lemma liftOrthogonalEquiv_ortho {B : LinearMap.BilinForm K V}
    {e : V} (he : B e e ≠ 0) (f : B.orthogonal (K ∙ e) ≃ₗ[K] B.orthogonal (K ∙ e))
    (w : B.orthogonal (K ∙ e)) : liftOrthogonalEquiv he f (w : V) = (f w : V) := by
  unfold liftOrthogonalEquiv
  let hCompl := B.isCompl_span_singleton_orthogonal he
  simp only [LinearEquiv.trans_apply]
  rw [Submodule.prodEquivOfIsCompl_symm_apply_right (K ∙ e) (B.orthogonal (K ∙ e)) hCompl w]
  simp [LinearEquiv.prodCongr_apply]

private lemma liftOrthogonalEquiv_mem_orthogonalAut {B : LinearMap.BilinForm K V}
    (hSymm : B.IsSymm) {e : V} (he : B e e ≠ 0)
    (f : OrthogonalAut (B.restrict (B.orthogonal (K ∙ e)))) :
    liftOrthogonalEquiv he f.1 ∈ OrthogonalAut B := by
  intro x y
  obtain ⟨ux, wx, rfl⟩ := exists_ortho_decomp he x
  obtain ⟨uy, wy, rfl⟩ := exists_ortho_decomp he y
  rw [(liftOrthogonalEquiv he f.1).map_add, (liftOrthogonalEquiv he f.1).map_add,
    liftOrthogonalEquiv_span he f.1 ux, liftOrthogonalEquiv_ortho he f.1 wx,
    liftOrthogonalEquiv_span he f.1 uy, liftOrthogonalEquiv_ortho he f.1 wy]
  have h1 : B (ux : V) (wy : V) = 0 := wy.2 ux ux.2
  have h2 : B (wx : V) (uy : V) = 0 := (hSymm.eq wx uy).trans (wx.2 uy uy.2)
  have h3 : B (ux : V) (f.1 wy : V) = 0 := (f.1 wy).2 ux ux.2
  have h4 : B (f.1 wx : V) (uy : V) = 0 := (hSymm.eq (f.1 wx) uy).trans ((f.1 wx).2 uy uy.2)
  have hSub : B (f.1 wx : V) (f.1 wy : V) = B (wx : V) (wy : V) := f.2 wx wy
  simp only [map_add, LinearMap.add_apply, h1, h2, h3, h4, hSub, add_zero, zero_add]

private noncomputable def liftOrthogonalHom {B : LinearMap.BilinForm K V}
    (hSymm : B.IsSymm) {e : V} (he : B e e ≠ 0) :
    OrthogonalAut (B.restrict (B.orthogonal (K ∙ e))) →* OrthogonalAut B where
  toFun f := ⟨liftOrthogonalEquiv he f.1, liftOrthogonalEquiv_mem_orthogonalAut hSymm he f⟩
  map_one' := by
    ext v
    obtain ⟨u, w, rfl⟩ := exists_ortho_decomp he v
    change liftOrthogonalEquiv he 1 ((u : V) + (w : V)) = (u : V) + (w : V)
    rw [(liftOrthogonalEquiv he 1).map_add,
      liftOrthogonalEquiv_span he 1 u, liftOrthogonalEquiv_ortho he 1 w]
    rfl
  map_mul' f g := by
    ext v
    obtain ⟨u, w, rfl⟩ := exists_ortho_decomp he v
    change liftOrthogonalEquiv he (f.1 * g.1) ((u : V) + (w : V)) =
      liftOrthogonalEquiv he f.1 (liftOrthogonalEquiv he g.1 ((u : V) + (w : V)))
    rw [(liftOrthogonalEquiv he (f.1 * g.1)).map_add, (liftOrthogonalEquiv he g.1).map_add,
      liftOrthogonalEquiv_span he (f.1 * g.1) u, liftOrthogonalEquiv_ortho he (f.1 * g.1) w,
      liftOrthogonalEquiv_span he g.1 u, liftOrthogonalEquiv_ortho he g.1 w,
      (liftOrthogonalEquiv he f.1).map_add,
      liftOrthogonalEquiv_span he f.1 u, liftOrthogonalEquiv_ortho he f.1 (g.1 w)]
    rfl

private lemma liftOrthogonalHom_reflection {B : LinearMap.BilinForm K V}
    (hSymm : B.IsSymm) {e : V} (he : B e e ≠ 0) (δ : B.orthogonal (K ∙ e))
    (hδ : (B.restrict (B.orthogonal (K ∙ e))) δ δ ≠ 0) : liftOrthogonalHom hSymm he
        (orthReflectionAut (B.restrict (B.orthogonal (K ∙ e)))
          (hSymm.restrict (B.orthogonal (K ∙ e))) δ hδ) =
      orthReflectionAut B hSymm (δ : V) hδ := by
  have hδV : B (δ : V) (δ : V) ≠ 0 := hδ
  ext v
  obtain ⟨u, w, rfl⟩ := exists_ortho_decomp he v
  change liftOrthogonalEquiv he (orthReflection (B.restrict (B.orthogonal (K ∙ e))) δ hδ)
      ((u : V) + (w : V)) = orthReflection B (δ : V) hδV ((u : V) + (w : V))
  rw [(liftOrthogonalEquiv he _).map_add, (orthReflection B (δ : V) hδV).map_add,
    liftOrthogonalEquiv_span he _ u, liftOrthogonalEquiv_ortho he _ w]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp u.2
  have heOrtho : B e (δ : V) = 0 := δ.2 e (Submodule.mem_span_singleton_self e)
  have huRefl : orthReflection B (δ : V) hδV (u : V) = (u : V) := by
    rw [← hc, (orthReflection B (δ : V) hδV).map_smul, orthReflection_apply, heOrtho,
      mul_zero, zero_div, zero_smul, sub_zero]
  rw [huRefl]
  rfl

private lemma liftOrthogonalHom_maps_reflectionSubgroup {B : LinearMap.BilinForm K V}
    (hSymm : B.IsSymm) {e : V} (he : B e e ≠ 0)
    {f : OrthogonalAut (B.restrict (B.orthogonal (K ∙ e)))}
    (hf : f ∈ reflectionSubgroup (B.restrict (B.orthogonal (K ∙ e)))) :
    liftOrthogonalHom hSymm he f ∈ reflectionSubgroup B := by
  have hSub : reflectionSubgroup (B.restrict (B.orthogonal (K ∙ e))) ≤
      (reflectionSubgroup B).comap (liftOrthogonalHom hSymm he) := by
    rw [reflectionSubgroup, Subgroup.closure_le]
    rintro r ⟨δ, hδ, hr⟩
    have hrEq : r = orthReflectionAut (B.restrict (B.orthogonal (K ∙ e)))
        (hSymm.restrict (B.orthogonal (K ∙ e))) δ hδ := Subtype.ext hr
    change liftOrthogonalHom hSymm he r ∈ reflectionSubgroup B
    rw [hrEq, liftOrthogonalHom_reflection hSymm he δ hδ]
    exact orthReflectionAut_mem_reflectionSubgroup hSymm hδ
  exact hSub hf

private lemma exists_liftOrthogonalHom_of_fix {B : LinearMap.BilinForm K V}
    (hSymm : B.IsSymm) {e : V} (he : B e e ≠ 0) (g : OrthogonalAut B) (hFix : g.1 e = e) :
    ∃ f : OrthogonalAut (B.restrict (B.orthogonal (K ∙ e))),
      liftOrthogonalHom hSymm he f = g := by
  let q : Submodule K V := B.orthogonal (K ∙ e)
  have hPres : ∀ (h : OrthogonalAut B), h.1 e = e → ∀ w ∈ q, h.1 w ∈ q := by
    intro h hh w hw y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hh, h.2 e w,
      hw e (Submodule.mem_span_singleton_self e), mul_zero]
  have hFixInv : (g⁻¹ : OrthogonalAut B).1 e = e := g.1.symm_apply_eq.mpr hFix.symm
  let fEquiv : q ≃ₗ[K] q :=
    { toFun := fun w ↦ ⟨g.1 w.1, hPres g hFix w.1 w.2⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (map_add g.1 w₁.1 w₂.1)
      map_smul' := fun c w ↦ Subtype.ext (map_smul g.1 c w.1)
      invFun := fun w ↦ ⟨g.1.symm w.1, hPres g⁻¹ hFixInv w.1 w.2⟩
      left_inv := fun w ↦ Subtype.ext (g.1.symm_apply_apply w.1)
      right_inv := fun w ↦ Subtype.ext (g.1.apply_symm_apply w.1) }
  refine ⟨⟨fEquiv, fun w₁ w₂ ↦ g.2 w₁.1 w₂.1⟩, ?_⟩
  ext v
  obtain ⟨u, w, rfl⟩ := exists_ortho_decomp he v
  change liftOrthogonalEquiv he fEquiv ((u : V) + (w : V)) = g.1 ((u : V) + (w : V))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp u.2
  rw [(liftOrthogonalEquiv he fEquiv).map_add, g.1.map_add,
    liftOrthogonalEquiv_span he fEquiv u, liftOrthogonalEquiv_ortho he fEquiv w,
    ← hc, g.1.map_smul, hFix]
  rfl

private lemma list_reverse_prod_inv {B : LinearMap.BilinForm K V}
    (L : List (OrthogonalAut B)) (hL : ∀ r ∈ L, r ∈ reflectionSet B) :
    L.reverse.prod = L.prod⁻¹ := by
  induction L with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨δ, hδ, hrEq⟩ := hL r List.mem_cons_self
    have hSq : r * r = 1 := by
      ext w
      change (r.1 * r.1) w = w
      rw [hrEq, orthReflection_mul_self hδ]
      rfl
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      mul_inv_rev, ih (fun u hu ↦ hL u (List.mem_cons_of_mem r hu)),
      inv_eq_of_mul_eq_one_right hSq]
end CartanDieudonneHelpers

section CartanDieudonneMain
private theorem cartan_dieudonne_aux :
    ∀ (n : ℕ) {K : Type*} [Field K] (V : Type*) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (B : LinearMap.BilinForm K V),
      (2 : K) ≠ 0 → B.IsSymm → B.Nondegenerate → Module.finrank K V = n →
      reflectionSubgroup B = ⊤
  | 0, _, _, V, _, _, _, B, _, _, _, hn => by
    have hSub : Subsingleton V := Module.finrank_zero_iff.mp hn
    rw [eq_top_iff]
    intro g _
    have hgOne : g = 1 := by
      ext v
      exact Subsingleton.elim (g.1 v) v
    rw [hgOne]
    exact Subgroup.one_mem (reflectionSubgroup B)
  | n + 1, K, _, V, _, _, _, B, hChar, hSymm, hNondegen, hn => by
    have hPos : 0 < Module.finrank K V := by lia
    have hNontriv : Nontrivial V := Module.nontrivial_of_finrank_pos hPos
    obtain ⟨e, he⟩ := exists_anisotropic_of_nontrivial hChar hSymm hNondegen
    let q : Submodule K V := B.orthogonal (K ∙ e)
    have hRankQ : Module.finrank K q = n := by
      have h1 := B.finrank_orthogonal hNondegen (K ∙ e)
      have h2 : Module.finrank K (K ∙ e) = 1 :=
        finrank_span_singleton (B.ne_zero_of_not_isOrtho_self e he)
      change Module.finrank K (B.orthogonal (K ∙ e)) = n
      rw [h1, hn, h2]
      lia
    have ihQ : reflectionSubgroup (B.restrict q) = ⊤ :=
      cartan_dieudonne_aux n q (B.restrict q) hChar (hSymm.restrict q)
        (B.restrict_nondegenerate_orthogonal_spanSingleton hNondegen hSymm.isRefl he) hRankQ
    have hOfFix : ∀ h : OrthogonalAut B, h.1 e = e → h ∈ reflectionSubgroup B := by
      intro h hFix
      obtain ⟨f, rfl⟩ := exists_liftOrthogonalHom_of_fix hSymm he h hFix
      apply liftOrthogonalHom_maps_reflectionSubgroup hSymm he
      rw [ihQ]
      exact Subgroup.mem_top f
    rw [eq_top_iff]
    intro g _
    have hNorm : B (g.1 e) (g.1 e) = B e e := g.2 e e
    rcases sub_or_add_anisotropic_of_norm_eq hChar hSymm he hNorm with hSub | hAdd
    · let r₁ : OrthogonalAut B := orthReflectionAut B hSymm (g.1 e - e) hSub
      have hProd : r₁ * g ∈ reflectionSubgroup B :=
        hOfFix (r₁ * g) (orthReflection_sub_eq_of_norm_eq hSymm hNorm hSub)
      rw [show g = r₁⁻¹ * (r₁ * g) by group]
      exact Subgroup.mul_mem _
        (Subgroup.inv_mem _ (orthReflectionAut_mem_reflectionSubgroup hSymm hSub)) hProd
    · let r₁ : OrthogonalAut B := orthReflectionAut B hSymm (g.1 e + e) hAdd
      let r₂ : OrthogonalAut B := orthReflectionAut B hSymm e he
      have hFix₂ : (r₂ * (r₁ * g)).1 e = e := by
        change orthReflection B e he (r₁.1 (g.1 e)) = e
        rw [show r₁.1 (g.1 e) = -e from orthReflection_add_eq_neg_of_norm_eq hSymm hNorm hAdd,
          map_neg, orthReflection_self he, neg_neg]
      rw [show g = r₁⁻¹ * (r₂⁻¹ * (r₂ * (r₁ * g))) by group]
      exact Subgroup.mul_mem _
        (Subgroup.inv_mem _ (orthReflectionAut_mem_reflectionSubgroup hSymm hAdd))
        (Subgroup.mul_mem _
          (Subgroup.inv_mem _ (orthReflectionAut_mem_reflectionSubgroup hSymm he))
          (hOfFix (r₂ * (r₁ * g)) hFix₂))

/-- **Cartan--Dieudonné Theorem**: over any field `K` with `(2 : K) ≠ 0`, on a finite-dimensional
vector space `V` equipped with a nondegenerate symmetric bilinear form `B`, every orthogonal
transformation `g ∈ OrthogonalAut B` belongs to the subgroup generated by anisotropic
Picard--Lefschetz reflections. -/
theorem reflectionSubgroup_eq_top {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hChar : (2 : K) ≠ 0) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate) :
    reflectionSubgroup B = ⊤ :=
  cartan_dieudonne_aux (Module.finrank K V) V B hChar hSymm hNondegen rfl

/-- Explicit reflection factorization corollary of the Cartan--Dieudonné theorem: every
`g : OrthogonalAut B` is the product of a finite list of anisotropic reflections. -/
theorem exists_list_reflections_prod_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hChar : (2 : K) ≠ 0) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate) (g : OrthogonalAut B) :
    ∃ L : List (OrthogonalAut B), (∀ r ∈ L, r ∈ reflectionSet B) ∧ L.prod = g := by
  have hgMem : g ∈ reflectionSubgroup B := by
    rw [reflectionSubgroup_eq_top hChar hSymm hNondegen]
    exact Subgroup.mem_top g
  refine Subgroup.closure_induction (k := reflectionSet B)
      (p := fun x _ ↦ ∃ L : List (OrthogonalAut B), (∀ r ∈ L, r ∈ reflectionSet B) ∧ L.prod = x)
      (fun r hr ↦ ⟨[r], by simp [hr], List.prod_singleton⟩)
      ⟨[], by simp, List.prod_nil⟩
      (fun _ _ _ _ ⟨Lx, hLx, hPx⟩ ⟨Ly, hLy, hPy⟩ ↦
        ⟨Lx ++ Ly, fun r hr ↦ (List.mem_append.mp hr).elim (hLx r) (hLy r),
          by rw [List.prod_append, hPx, hPy]⟩)
      (fun _ _ ⟨Lx, hLx, hPx⟩ ↦
        ⟨Lx.reverse, fun r hr ↦ hLx r (List.mem_reverse.mp hr),
          by rw [← hPx, list_reverse_prod_inv Lx hLx]⟩)
      hgMem
end CartanDieudonneMain

/-! ### 4. Projective Dwork Hypersurface Point Counts over `𝔽_q` and Theorem A -/

section DworkHypersurfaceDefs
/-- Homogeneous degree-`N` Dwork polynomial `(∑ i, x i ^ N) - N * t * ∏ i, x i`. -/
def dworkPoly (N : ℕ) {R : Type*} [CommRing R] (t : R) (x : Fin N → R) : R :=
  (∑ i, x i ^ N) - (N : R) * t * ∏ i, x i

@[simp] theorem dworkPoly_zero_param (N : ℕ) {R : Type*} [CommRing R] (x : Fin N → R) :
    dworkPoly N (0 : R) x = ∑ i, x i ^ N := by simp [dworkPoly]

@[simp] theorem dworkPoly_smul (N : ℕ) {R : Type*} [CommRing R] (t c : R) (x : Fin N → R) :
    dworkPoly N t (c • x) = c ^ N * dworkPoly N t x := by
  unfold dworkPoly
  have hSum : (∑ i : Fin N, (c * x i) ^ N) = c ^ N * ∑ i : Fin N, x i ^ N := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  have hProd : (∏ i : Fin N, (c * x i)) = c ^ N * ∏ i : Fin N, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Pi.smul_apply, smul_eq_mul, hSum, hProd]
  ring

/-- Vanishing criterion for `dworkPoly N t x`. -/
theorem dworkPoly_eq_zero_iff (N : ℕ) {R : Type*} [CommRing R] (t : R) (x : Fin N → R) :
    dworkPoly N t x = 0 ↔ (∑ i, x i ^ N) = (N : R) * t * ∏ i, x i := sub_eq_zero

/-- Punctured affine cone `{x : Fin N → Fq | x ≠ 0 ∧ ∑ x_i^N = N t ∏ x_i}` of the Dwork pencil. -/
def dworkConeFinset (N : ℕ) {Fq : Type*} [CommRing Fq] [Fintype Fq] [DecidableEq Fq]
    (t : Fq) : Finset (Fin N → Fq) :=
  Finset.univ.filter fun x ↦ x ≠ 0 ∧ (∑ i, x i ^ N) = (N : Fq) * t * ∏ i, x i

/-- Membership criterion for `dworkConeFinset N t`. -/
theorem mem_dworkConeFinset_iff (N : ℕ) {Fq : Type*} [CommRing Fq] [Fintype Fq] [DecidableEq Fq]
    (t : Fq) (x : Fin N → Fq) :
    x ∈ dworkConeFinset N t ↔ x ≠ 0 ∧ (∑ i, x i ^ N) = (N : Fq) * t * ∏ i, x i := by
  simp [dworkConeFinset]

/-- Projective point count `|X_t(𝔽_q)| := #(dworkConeFinset N t) / (q - 1)` in `ℙ^{N-1}(𝔽_q)`. -/
def dworkPointCount (N : ℕ) {Fq : Type*} [CommRing Fq] [Fintype Fq] [DecidableEq Fq] (t : Fq) : ℕ :=
  (dworkConeFinset N t).card / (Fintype.card Fq - 1)

/-- Primitive middle Frobenius trace `|X_t(𝔽_q)| - ∑_{k=0}^{N-2} q^k` in `ℤ`. -/
def dworkPrimitiveTrace (N : ℕ) {Fq : Type*} [CommRing Fq] [Fintype Fq] [DecidableEq Fq]
    (t : Fq) : ℤ :=
  (dworkPointCount N t : ℤ) - ∑ k ∈ Finset.range (N - 1), (Fintype.card Fq : ℤ) ^ k
end DworkHypersurfaceDefs

section DworkScalingAndCoprimeFermat
private def firstNonzeroCoord {Fq : Type*} [Zero Fq] [DecidableEq Fq] : ∀ {N : ℕ}, (Fin N → Fq) → Fq
  | 0, _ => 0
  | _ + 1, x => if x 0 ≠ 0 then x 0 else firstNonzeroCoord (fun j ↦ x j.succ)

private lemma firstNonzeroCoord_ne_zero {Fq : Type*} [Zero Fq] [DecidableEq Fq] :
    ∀ {N : ℕ} {x : Fin N → Fq}, x ≠ 0 → firstNonzeroCoord x ≠ 0
  | 0, x, hx => (hx (Subsingleton.elim x 0)).elim
  | _ + 1, x, hx => by
    unfold firstNonzeroCoord
    split_ifs with h0
    · exact h0
    · push Not at h0
      refine firstNonzeroCoord_ne_zero fun hTail ↦ hx (funext fun i ↦ ?_)
      exact Fin.cases h0 (fun j ↦ congr_fun hTail j) i

private lemma firstNonzeroCoord_smul {Fq : Type*} [Field Fq] [DecidableEq Fq] {c : Fq}
    (hc : c ≠ 0) : ∀ {N : ℕ} (x : Fin N → Fq), firstNonzeroCoord (c • x) = c * firstNonzeroCoord x
  | 0, _ => by simp [firstNonzeroCoord]
  | _ + 1, x => by
    unfold firstNonzeroCoord
    by_cases h0 : x 0 = 0
    · simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero, ne_eq, not_true_eq_false, ↓reduceIte]
      exact firstNonzeroCoord_smul hc (fun j ↦ x j.succ)
    · have hc0 : c * x 0 ≠ 0 := mul_ne_zero hc h0
      simp only [Pi.smul_apply, smul_eq_mul, h0, hc0, ne_eq, not_false_eq_true, ↓reduceIte]

/-- Scaling by any unit `u : Fqˣ` preserves `dworkConeFinset N t`. -/
theorem units_smul_mem_dworkConeFinset_iff (N : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (t : Fq) (u : Fqˣ) (x : Fin N → Fq) :
    (u : Fq) • x ∈ dworkConeFinset N t ↔ x ∈ dworkConeFinset N t := by
  rw [mem_dworkConeFinset_iff, mem_dworkConeFinset_iff,
    ← dworkPoly_eq_zero_iff, ← dworkPoly_eq_zero_iff, dworkPoly_smul]
  have huPow : (u : Fq) ^ N ≠ 0 := pow_ne_zero N u.ne_zero
  refine ⟨fun ⟨hNe, hP⟩ ↦ ⟨fun hx0 ↦ hNe (by simp [hx0]), (mul_eq_zero.mp hP).resolve_left huPow⟩,
    fun ⟨hNe, hP⟩ ↦ ⟨fun h0 ↦ hNe ?_, by rw [hP, mul_zero]⟩⟩
  calc
    x = ((u⁻¹ : Fqˣ) : Fq) • ((u : Fq) • x) := by simp [smul_smul]
    _ = 0 := by rw [h0, smul_zero]

/-- The scaling action of `Fqˣ` on nonzero tuples `x : Fin N → Fq` is free. -/
theorem units_smul_eq_self_iff_of_ne_zero {N : ℕ} {Fq : Type*} [Field Fq]
    (u : Fqˣ) {x : Fin N → Fq} (hx : x ≠ 0) : (u : Fq) • x = x ↔ u = 1 := by
  refine ⟨fun hEq ↦ ?_, fun h1 ↦ by rw [h1, Units.val_one, one_smul]⟩
  obtain ⟨i, hi⟩ := Classical.not_forall.mp (mt funext hx)
  exact Units.ext (mul_right_cancel₀ hi (by simpa [one_mul] using congr_fun hEq i))

private lemma card_dworkConeFinset_eq_norm_mul (N : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (t : Fq) : (dworkConeFinset N t).card =
      ((dworkConeFinset N t).filter fun y ↦ firstNonzeroCoord y = 1).card *
        (Fintype.card Fq - 1) := by
  let normSet := (dworkConeFinset N t).filter fun y ↦ firstNonzeroCoord y = 1
  have hBij : (dworkConeFinset N t).card = (normSet ×ˢ (Finset.univ : Finset Fqˣ)).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (p.2 : Fq) • p.1)
      (fun ⟨y, u⟩ hp ↦ (units_smul_mem_dworkConeFinset_iff N t u y).mpr
        (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1) ?hInj ?hSurj
    · rintro ⟨y₁, u₁⟩ hp₁ ⟨y₂, u₂⟩ hp₂ hEq
      have hy₁ : firstNonzeroCoord y₁ = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      have hy₂ : firstNonzeroCoord y₂ = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
      have hLead := congr_arg firstNonzeroCoord hEq
      rw [firstNonzeroCoord_smul u₁.ne_zero, firstNonzeroCoord_smul u₂.ne_zero,
        hy₁, hy₂, mul_one, mul_one] at hLead
      have huEq : u₁ = u₂ := Units.ext hLead
      subst huEq
      have hyEq : y₁ = y₂ := by
        calc
          y₁ = ((u₁⁻¹ : Fqˣ) : Fq) • ((u₁ : Fq) • y₁) := by simp [smul_smul]
          _ = ((u₁⁻¹ : Fqˣ) : Fq) • ((u₁ : Fq) • y₂) := by rw [hEq]
          _ = y₂ := by simp [smul_smul]
      exact Prod.ext hyEq rfl
    · intro x hx
      have hcNe : firstNonzeroCoord x ≠ 0 :=
        firstNonzeroCoord_ne_zero ((mem_dworkConeFinset_iff N t x).mp hx).1
      let u : Fqˣ := Units.mk0 (firstNonzeroCoord x) hcNe
      let y : Fin N → Fq := ((u⁻¹ : Fqˣ) : Fq) • x
      have hyNorm : firstNonzeroCoord y = 1 := by
        rw [firstNonzeroCoord_smul (u⁻¹).ne_zero]
        exact inv_mul_cancel₀ hcNe
      refine ⟨(y, u), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨(units_smul_mem_dworkConeFinset_iff N t u⁻¹ x).mpr hx, hyNorm⟩,
        Finset.mem_univ u⟩, ?_⟩
      change (u : Fq) • (((u⁻¹ : Fqˣ) : Fq) • x) = x
      simp [smul_smul]
  rw [hBij, Finset.card_product, Finset.card_univ, Fintype.card_units]

/-- Over any finite field `Fq`, `(Fintype.card Fq - 1)` divides `(dworkConeFinset N t).card`. -/
theorem card_sub_one_dvd_card_dworkConeFinset (N : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (t : Fq) : (Fintype.card Fq - 1) ∣ (dworkConeFinset N t).card := by
  rw [card_dworkConeFinset_eq_norm_mul N t]
  exact Nat.dvd_mul_left (Fintype.card Fq - 1) _

/-- Exact division identity `dworkPointCount N t * (q - 1) = #(dworkConeFinset N t)`. -/
theorem dworkPointCount_mul_card_sub_one (N : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (t : Fq) :
    dworkPointCount N t * (Fintype.card Fq - 1) = (dworkConeFinset N t).card :=
  Nat.div_mul_cancel (card_sub_one_dvd_card_dworkConeFinset N t)

/-- When `1 ≤ N` and `Nat.Coprime N (Fintype.card Fq - 1)`, `x ↦ x ^ N` on `Fq` is bijective. -/
theorem pow_bijective_of_coprime {N : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hN : 1 ≤ N) (hCop : Nat.Coprime N (Fintype.card Fq - 1)) :
    Function.Bijective (fun x : Fq ↦ x ^ N) := by
  have hNNe : N ≠ 0 := by lia
  refine Finite.injective_iff_bijective.mp fun x y (hxy : x ^ N = y ^ N) ↦ ?_
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow hNNe] at hxy
    exact (eq_zero_of_pow_eq_zero hxy.symm).symm
  · by_cases hy : y = 0
    · subst hy
      rw [zero_pow hNNe] at hxy
      exact eq_zero_of_pow_eq_zero hxy
    · let u : Fqˣ := Units.mk0 x hx * (Units.mk0 y hy)⁻¹
      have huN : u ^ N = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_mk0, Units.val_mk0, mul_pow, inv_pow, hxy,
          mul_inv_cancel₀ (pow_ne_zero N hy), Units.val_one]
      have huQ : u ^ (Fintype.card Fq - 1) = 1 := by
        classical
        rw [← Fintype.card_units]
        exact pow_card_eq_one
      have hOrd : orderOf u ∣ Nat.gcd N (Fintype.card Fq - 1) :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one huN) (orderOf_dvd_of_pow_eq_one huQ)
      rw [hCop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hOrd
      exact congr_arg Units.val (mul_inv_eq_one.mp hOrd)

/-- Bundled equivalence `Fq ≃ Fq` given by `x ↦ x ^ N` when `gcd(N, q - 1) = 1` and `1 ≤ N`. -/
noncomputable def powEquivOfCoprime {N : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hN : 1 ≤ N) (hCop : Nat.Coprime N (Fintype.card Fq - 1)) : Fq ≃ Fq :=
  Equiv.ofBijective (fun x : Fq ↦ x ^ N) (pow_bijective_of_coprime hN hCop)

private lemma card_hyperplaneCone_eq {N : ℕ} {Fq : Type*} [CommRing Fq] [Fintype Fq]
    [DecidableEq Fq] (hN : 1 ≤ N) :
    (Finset.univ.filter fun y : Fin N → Fq ↦ y ≠ 0 ∧ ∑ i, y i = 0).card =
      Fintype.card Fq ^ (N - 1) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : N ≠ 0)
  rw [Nat.succ_sub_one]
  let zeroSumSet : Finset (Fin (m + 1) → Fq) := Finset.univ.filter fun y ↦ ∑ i, y i = 0
  have hErase : (Finset.univ.filter fun y : Fin (m + 1) → Fq ↦ y ≠ 0 ∧ ∑ i, y i = 0) =
      zeroSumSet.erase 0 := by
    ext y
    simp [zeroSumSet, and_comm]
  have hZeroMem : (0 : Fin (m + 1) → Fq) ∈ zeroSumSet := by simp [zeroSumSet]
  have hCardZeroSum : zeroSumSet.card = Fintype.card Fq ^ m := by
    have hBij : zeroSumSet.card = (Finset.univ : Finset (Fin m → Fq)).card := by
      symm
      refine Finset.card_bij (fun z _ ↦ Fin.cons (-∑ j, z j) z)
        (fun z _ ↦ by simp [zeroSumSet, Fin.sum_univ_succ])
        (fun z₁ _ z₂ _ hEq ↦ funext fun j ↦ by simpa using congr_fun hEq j.succ) ?_
      intro y hy
      have hSum : ∑ i, y i = 0 := (Finset.mem_filter.mp hy).2
      rw [Fin.sum_univ_succ] at hSum
      refine ⟨fun j ↦ y j.succ, Finset.mem_univ _, ?_⟩
      rw [← eq_neg_of_add_eq_zero_left hSum]
      exact Fin.cons_self_tail y
    rw [hBij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [hErase, Finset.card_erase_of_mem hZeroMem, hCardZeroSum]

private lemma geom_sum_mul_sub_one (q m : ℕ) (hq : 1 ≤ q) :
    (∑ k ∈ Finset.range m, q ^ k) * (q - 1) = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.mul_sub_one, pow_succ]
    have hqm : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have hqmLe : q ^ m ≤ q ^ m * q := Nat.le_mul_of_pos_right (q ^ m) hq
    lia

/-- **Theorem A (Coprime Fermat Hyperplane Bijection)**: when `2 ≤ N` and
`Nat.Coprime N (Fintype.card Fq - 1)`, `|X_0(𝔽_q)| = ∑_{k=0}^{N-2} q^k`. -/
theorem dworkPointCount_zero_of_coprime {N : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hN : 2 ≤ N) (hCop : Nat.Coprime N (Fintype.card Fq - 1)) :
    dworkPointCount N (0 : Fq) = ∑ k ∈ Finset.range (N - 1), Fintype.card Fq ^ k := by
  have hN1 : 1 ≤ N := by lia
  let e : Fq ≃ Fq := powEquivOfCoprime hN1 hCop
  have heZero : e 0 = 0 := zero_pow (by lia : N ≠ 0)
  have hConeEq : (dworkConeFinset N (0 : Fq)).card =
      (Finset.univ.filter fun y : Fin N → Fq ↦ y ≠ 0 ∧ ∑ i, y i = 0).card := by
    refine Finset.card_bij (fun x _ i ↦ e (x i)) ?hi
      (fun x₁ _ x₂ _ hEq ↦ funext fun i ↦ e.injective (congr_fun hEq i)) ?hSurj
    · intro x hx
      rcases (mem_dworkConeFinset_iff N (0 : Fq) x).mp hx with ⟨hxNe, hxSum⟩
      rw [mul_zero, zero_mul] at hxSum
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hxNe ?_, hxSum⟩
      ext i
      exact e.injective (by simpa [heZero] using congr_fun h0 i)
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hyNe, hySum⟩
      refine ⟨fun i ↦ e.symm (y i), ?_, funext fun i ↦ e.apply_symm_apply (y i)⟩
      rw [mem_dworkConeFinset_iff, mul_zero, zero_mul]
      refine ⟨fun hPre0 ↦ hyNe (funext fun i ↦ ?_), ?_⟩
      · simpa [heZero] using congr_arg e (congr_fun hPre0 i)
      · simp_rw [show ∀ i, (e.symm (y i)) ^ N = e (e.symm (y i)) from fun _ ↦ rfl,
          e.apply_symm_apply, hySum]
  have hqGt1 : 1 < Fintype.card Fq := Fintype.one_lt_card
  unfold dworkPointCount
  rw [hConeEq, card_hyperplaneCone_eq hN1,
    ← geom_sum_mul_sub_one (Fintype.card Fq) (N - 1) (by lia),
    Nat.mul_div_cancel _ (by lia : 0 < Fintype.card Fq - 1)]

/-- If `2 ≤ N` and `Nat.Coprime N (Fintype.card Fq - 1)`, `dworkPrimitiveTrace N (0 : Fq) = 0`. -/
theorem dworkPrimitiveTrace_zero_of_coprime {N : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hN : 2 ≤ N) (hCop : Nat.Coprime N (Fintype.card Fq - 1)) :
    dworkPrimitiveTrace N (0 : Fq) = 0 := by
  unfold dworkPrimitiveTrace
  rw [dworkPointCount_zero_of_coprime hN hCop]
  push_cast
  exact sub_self _
end DworkScalingAndCoprimeFermat

/-! ### 5. Theorem B: `N = 2` Quadric Dwork Pencil and Orthogonal Reflection Character -/

section QuadricDworkPencil
/-- Completing-the-square equivalence `x₀² + x₁² = 2 t x₀ x₁ ↔ (x₀ - t x₁)² = (t² - 1) x₁²`. -/
theorem dworkQuadric_complete_square {R : Type*} [CommRing R] (t : R) (x : Fin 2 → R) :
    (∑ i : Fin 2, x i ^ 2) = ((2 : ℕ) : R) * t * (∏ i : Fin 2, x i) ↔
      (x 0 - t * x 1) ^ 2 = (t ^ 2 - 1) * x 1 ^ 2 := by
  rw [Fin.sum_univ_two, Fin.prod_univ_two, Nat.cast_two]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Over any finite field `Fq`, `dworkPointCount 2 t` equals the number of square roots of
`t ^ 2 - 1` in `Fq`. -/
theorem dworkPointCount_two_eq_card_sqrts {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (t : Fq) : dworkPointCount 2 t = (Finset.univ.filter fun u : Fq ↦ u ^ 2 = t ^ 2 - 1).card := by
  let sqrtsSet := Finset.univ.filter fun u : Fq ↦ u ^ 2 = t ^ 2 - 1
  have hMemChar : ∀ x : Fin 2 → Fq,
      x ∈ dworkConeFinset 2 t ↔ x 1 ≠ 0 ∧ (x 0 - t * x 1) ^ 2 = (t ^ 2 - 1) * x 1 ^ 2 := by
    intro x
    rw [mem_dworkConeFinset_iff, dworkQuadric_complete_square]
    refine ⟨fun ⟨hxNe, hEq⟩ ↦ ⟨fun hx1 ↦ hxNe ?_, hEq⟩,
      fun ⟨hx1, hEq⟩ ↦ ⟨fun h0 ↦ hx1 (congr_fun h0 1), hEq⟩⟩
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by simpa [hx1] using hEq)
    exact funext fun i ↦ Fin.cases hx0 (fun j ↦ Fin.cases hx1 (fun k ↦ k.elim0) j) i
  have hConeCard : (dworkConeFinset 2 t).card = sqrtsSet.card * (Fintype.card Fq - 1) := by
    rw [← Fintype.card_units, ← Finset.card_univ (α := Fqˣ), ← Finset.card_product]
    symm
    refine Finset.card_bij (fun p _ i ↦ if i = 0 then (p.1 + t) * (p.2 : Fq) else (p.2 : Fq))
      ?hi ?hInj ?hSurj
    · rintro ⟨u, c⟩ hp
      have hu : u ^ 2 = t ^ 2 - 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      rw [hMemChar]
      refine ⟨by simp, ?_⟩
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      calc
        ((u + t) * (c : Fq) - t * (c : Fq)) ^ 2 = u ^ 2 * (c : Fq) ^ 2 := by ring
        _ = (t ^ 2 - 1) * (c : Fq) ^ 2 := by rw [hu]
    · rintro ⟨u₁, c₁⟩ _ ⟨u₂, c₂⟩ _ hEq
      have hcEq : c₁ = c₂ := Units.ext (by simpa using congr_fun hEq 1)
      subst hcEq
      have h0Eq : (u₁ + t) * (c₁ : Fq) = (u₂ + t) * (c₁ : Fq) := by simpa using congr_fun hEq 0
      exact Prod.ext (add_right_cancel (mul_right_cancel₀ c₁.ne_zero h0Eq)) rfl
    · intro x hx
      rcases (hMemChar x).mp hx with ⟨hx1, hEq⟩
      let c : Fqˣ := Units.mk0 (x 1) hx1
      let u : Fq := (x 0 - t * x 1) / x 1
      have huSq : u ^ 2 = t ^ 2 - 1 := by
        unfold u
        rw [div_pow, hEq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hx1)]
      refine ⟨(u, c), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, huSq⟩,
        Finset.mem_univ c⟩, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, c, u, Units.val_mk0]
        field_simp [hx1]
        ring
      · simp [c]
  have hqGt1 : 1 < Fintype.card Fq := Fintype.one_lt_card
  unfold dworkPointCount
  rw [hConeCard, Nat.mul_div_cancel _ (by lia : 0 < Fintype.card Fq - 1)]

/-- **Theorem B (`N = 2` Quadric Dwork Pencil & Orthogonal Reflection Character)**: over any
finite field `Fq` of odd characteristic, `|X_t(𝔽_q)| = 1 + quadraticChar Fq (t ^ 2 - 1)`. -/
theorem dworkPointCount_two_eq_one_add_quadraticChar {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hChar : ringChar Fq ≠ 2) (t : Fq) :
    (dworkPointCount 2 t : ℤ) = 1 + quadraticChar Fq (t ^ 2 - 1) := by
  have hFinsetEq : (Finset.univ.filter fun u : Fq ↦ u ^ 2 = t ^ 2 - 1) =
      {u : Fq | u ^ 2 = t ^ 2 - 1}.toFinset := by
    ext u
    simp
  rw [dworkPointCount_two_eq_card_sqrts t, hFinsetEq,
    quadraticChar_card_sqrts hChar (t ^ 2 - 1), add_comm]

/-- For `N = 2` in odd characteristic, `dworkPrimitiveTrace 2 t = quadraticChar Fq (t ^ 2 - 1)`. -/
theorem dworkPrimitiveTrace_two_eq_quadraticChar {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hChar : ringChar Fq ≠ 2) (t : Fq) :
    dworkPrimitiveTrace 2 t = quadraticChar Fq (t ^ 2 - 1) := by
  unfold dworkPrimitiveTrace
  rw [dworkPointCount_two_eq_one_add_quadraticChar hChar t]
  simp

/-- Smooth split quadric regime (`t ^ 2 - 1 ≠ 0` square): `dworkPointCount 2 t = 2`. -/
theorem dworkPointCount_two_of_isSquare_ne_zero {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hChar : ringChar Fq ≠ 2) {t : Fq}
    (ht : t ^ 2 - 1 ≠ 0) (hSq : IsSquare (t ^ 2 - 1)) : dworkPointCount 2 t = 2 := by
  have hZ := dworkPointCount_two_eq_one_add_quadraticChar hChar t
  rw [(quadraticChar_one_iff_isSquare ht).mpr hSq] at hZ
  lia

/-- Conifold node at `t = 1`: `dworkPointCount 2 (1 : Fq) = 1` in odd characteristic. -/
theorem dworkPointCount_two_one {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hChar : ringChar Fq ≠ 2) : dworkPointCount 2 (1 : Fq) = 1 := by
  have hZ := dworkPointCount_two_eq_one_add_quadraticChar hChar (1 : Fq)
  simp at hZ
  lia

/-- Conifold node at `t = -1`: `dworkPointCount 2 (-1 : Fq) = 1` in odd characteristic. -/
theorem dworkPointCount_two_neg_one {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hChar : ringChar Fq ≠ 2) : dworkPointCount 2 (-1 : Fq) = 1 := by
  have hZ := dworkPointCount_two_eq_one_add_quadraticChar hChar (-1 : Fq)
  simp at hZ
  lia

/-- Smooth nonsplit quadric regime (`¬IsSquare (t ^ 2 - 1)`): `dworkPointCount 2 t = 0`. -/
theorem dworkPointCount_two_of_not_isSquare {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hChar : ringChar Fq ≠ 2) {t : Fq} (hNotSq : ¬IsSquare (t ^ 2 - 1)) :
    dworkPointCount 2 t = 0 := by
  have hZ := dworkPointCount_two_eq_one_add_quadraticChar hChar t
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hNotSq] at hZ
  lia
end QuadricDworkPencil

/-! ### 6. Symplectic/Orthogonal Intertwiner Torsors and Sharpness Counterexamples -/

section SelfDualIntertwinerTorsors
variable {R M G : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Group G]

/-- Automorphism group `Sp(M, ω) ≤ (M ≃ₗ[R] M)` preserving a bilinear form `ω`. -/
def SymplecticAut (ω : LinearMap.BilinForm R M) : Subgroup (M ≃ₗ[R] M) := OrthogonalAut ω

/-- Centralizer subgroup `Z_{Sp(ω)}(ρ)` of a representation `ρ : G →* SymplecticAut ω`. -/
def SymplecticCentralizer (ω : LinearMap.BilinForm R M) (ρ : G →* SymplecticAut ω) :
    Subgroup (SymplecticAut ω) where
  carrier := {C : SymplecticAut ω | ∀ g : G, C * ρ g = ρ g * C}
  one_mem' _ := by simp
  mul_mem' {C₁ C₂} h₁ h₂ g := by rw [mul_assoc, h₂ g, ← mul_assoc, h₁ g, mul_assoc]
  inv_mem' {C} hC g := by
    calc
      C⁻¹ * ρ g = C⁻¹ * (ρ g * C) * C⁻¹ := by group
      _ = C⁻¹ * (C * ρ g) * C⁻¹ := by rw [← hC g]
      _ = ρ g * C⁻¹ := by group

/-- Twisted conjugation scheme `{A ∈ Sp(ω) | ∀ g v, A (ρ₁(g) v) = ρ₂(g) (A v)}`. -/
def SymplecticIntertwinerSet {ω : LinearMap.BilinForm R M}
    (ρ₁ ρ₂ : G →* SymplecticAut ω) : Set (SymplecticAut ω) :=
  {A : SymplecticAut ω | ∀ (g : G) (v : M), A.1 ((ρ₁ g).1 v) = (ρ₂ g).1 (A.1 v)}

/-- Group-level characterization `A ∈ SymplecticIntertwinerSet ρ₁ ρ₂ ↔ ∀ g, A * ρ₁ g = ρ₂ g * A`. -/
theorem mem_symplecticIntertwinerSet_iff_mul {ω : LinearMap.BilinForm R M}
    {ρ₁ ρ₂ : G →* SymplecticAut ω} {A : SymplecticAut ω} :
    A ∈ SymplecticIntertwinerSet ρ₁ ρ₂ ↔ ∀ g : G, A * ρ₁ g = ρ₂ g * A := by
  refine ⟨fun hA g ↦ ?_,
    fun hA g v ↦ congr_fun (congr_arg (fun u : SymplecticAut ω ↦ (u.1 : M → M)) (hA g)) v⟩
  ext v
  exact hA g v

/-- Twisted conjugation action `(g, A) ↦ ρ₂(g) * A * ρ₁(g)⁻¹` of `G` on `SymplecticAut ω`. -/
def twistedSymplecticConj {ω : LinearMap.BilinForm R M}
    (ρ₁ ρ₂ : G →* SymplecticAut ω) (g : G) (A : SymplecticAut ω) : SymplecticAut ω :=
  ρ₂ g * A * (ρ₁ g)⁻¹

@[simp] theorem twistedSymplecticConj_one {ω : LinearMap.BilinForm R M}
    (ρ₁ ρ₂ : G →* SymplecticAut ω) (A : SymplecticAut ω) :
    twistedSymplecticConj ρ₁ ρ₂ 1 A = A := by simp [twistedSymplecticConj]

@[simp] theorem twistedSymplecticConj_mul {ω : LinearMap.BilinForm R M}
    (ρ₁ ρ₂ : G →* SymplecticAut ω) (g₁ g₂ : G) (A : SymplecticAut ω) :
    twistedSymplecticConj ρ₁ ρ₂ (g₁ * g₂) A =
      twistedSymplecticConj ρ₁ ρ₂ g₁ (twistedSymplecticConj ρ₁ ρ₂ g₂ A) := by
  simp only [twistedSymplecticConj, map_mul]
  group

/-- The `G`-fixed points of `twistedSymplecticConj ρ₁ ρ₂` equal `SymplecticIntertwinerSet ρ₁ ρ₂`. -/
theorem mem_symplecticIntertwinerSet_iff_twistedConj_fixed {ω : LinearMap.BilinForm R M}
    {ρ₁ ρ₂ : G →* SymplecticAut ω} {A : SymplecticAut ω} :
    A ∈ SymplecticIntertwinerSet ρ₁ ρ₂ ↔ ∀ g : G, twistedSymplecticConj ρ₁ ρ₂ g A = A := by
  rw [mem_symplecticIntertwinerSet_iff_mul]
  refine forall_congr' fun g ↦ ⟨fun hEq ↦ ?_, fun hFix ↦ ?_⟩
  · unfold twistedSymplecticConj
    rw [← hEq]
    group
  · unfold twistedSymplecticConj at hFix
    calc
      A * ρ₁ g = (ρ₂ g * A * (ρ₁ g)⁻¹) * ρ₁ g := by rw [hFix]
      _ = ρ₂ g * A := by group

/-- `SymplecticIntertwinerSet ρ₁ ρ₂` is nonempty iff `ρ₁` and `ρ₂` are symplectically conjugate. -/
theorem symplecticIntertwinerSet_nonempty_iff {ω : LinearMap.BilinForm R M}
    (ρ₁ ρ₂ : G →* SymplecticAut ω) : (SymplecticIntertwinerSet ρ₁ ρ₂).Nonempty ↔
      ∃ A : SymplecticAut ω, ∀ g : G, ρ₂ g = A * ρ₁ g * A⁻¹ := by
  refine ⟨fun ⟨A, hA⟩ ↦ ⟨A, fun g ↦ ?_⟩, fun ⟨A, hConj⟩ ↦ ⟨A, ?_⟩⟩
  · have hMul := mem_symplecticIntertwinerSet_iff_mul.mp hA g
    calc
      ρ₂ g = (ρ₂ g * A) * A⁻¹ := by group
      _ = A * ρ₁ g * A⁻¹ := by rw [← hMul, mul_assoc]
  · refine mem_symplecticIntertwinerSet_iff_mul.mpr fun g ↦ ?_
    rw [hConj g]
    group

/-- **Symplectic Intertwiner Torsor Theorem**: any basepoint `A₀ ∈ SymplecticIntertwinerSet ρ₁ ρ₂`
identifies `SymplecticCentralizer ω ρ₁` bijectively with `SymplecticIntertwinerSet ρ₁ ρ₂`. -/
def symplecticIntertwinerEquivCentralizer {ω : LinearMap.BilinForm R M}
    {ρ₁ ρ₂ : G →* SymplecticAut ω} (A₀ : SymplecticAut ω)
    (hA₀ : A₀ ∈ SymplecticIntertwinerSet ρ₁ ρ₂) :
    SymplecticCentralizer ω ρ₁ ≃ SymplecticIntertwinerSet ρ₁ ρ₂ where
  toFun C := ⟨A₀ * C.1, mem_symplecticIntertwinerSet_iff_mul.mpr fun g ↦ by
    rw [mul_assoc, C.2 g, ← mul_assoc, mem_symplecticIntertwinerSet_iff_mul.mp hA₀ g, mul_assoc]⟩
  invFun B := ⟨A₀⁻¹ * B.1, fun g ↦ by
    have h0 := mem_symplecticIntertwinerSet_iff_mul.mp hA₀ g
    have hB := mem_symplecticIntertwinerSet_iff_mul.mp B.2 g
    have hρ₂ : ρ₂ g = A₀ * ρ₁ g * A₀⁻¹ := by
      calc
        ρ₂ g = (ρ₂ g * A₀) * A₀⁻¹ := by group
        _ = A₀ * ρ₁ g * A₀⁻¹ := by rw [← h0, mul_assoc]
    calc
      (A₀⁻¹ * B.1) * ρ₁ g = A₀⁻¹ * (ρ₂ g * B.1) := by rw [mul_assoc, hB]
      _ = A₀⁻¹ * ((A₀ * ρ₁ g * A₀⁻¹) * B.1) := by rw [hρ₂]
      _ = ρ₁ g * (A₀⁻¹ * B.1) := by group⟩
  left_inv C := Subtype.ext (by group)
  right_inv B := Subtype.ext (by group)

/-- Stabilizer subgroup `{g : G | twistedSymplecticConj ρ₁ ρ₂ g A = A}` of `A : SymplecticAut ω`. -/
def twistedStabilizerSubgroup {ω : LinearMap.BilinForm R M}
    (ρ₁ ρ₂ : G →* SymplecticAut ω) (A : SymplecticAut ω) : Subgroup G where
  carrier := {g : G | twistedSymplecticConj ρ₁ ρ₂ g A = A}
  one_mem' := twistedSymplecticConj_one ρ₁ ρ₂ A
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change twistedSymplecticConj ρ₁ ρ₂ (g₁ * g₂) A = A
    rw [twistedSymplecticConj_mul, h₂, h₁]
  inv_mem' {g} hg := by
    change twistedSymplecticConj ρ₁ ρ₂ g⁻¹ A = A
    have hStep : twistedSymplecticConj ρ₁ ρ₂ g⁻¹ (twistedSymplecticConj ρ₁ ρ₂ g A) = A := by
      rw [← twistedSymplecticConj_mul, inv_mul_cancel, twistedSymplecticConj_one]
    rwa [hg] at hStep

/-- `G' ≤ twistedStabilizerSubgroup ρ₁ ρ₂ A` iff `A` lies in the `G'`-restricted intertwiner set. -/
theorem stabilizer_le_iff_mem_restricted_intertwiner {ω : LinearMap.BilinForm R M}
    (ρ₁ ρ₂ : G →* SymplecticAut ω) (A : SymplecticAut ω) (G' : Subgroup G) :
    G' ≤ twistedStabilizerSubgroup ρ₁ ρ₂ A ↔
      A ∈ SymplecticIntertwinerSet (ρ₁.comp G'.subtype) (ρ₂.comp G'.subtype) := by
  rw [mem_symplecticIntertwinerSet_iff_twistedConj_fixed]
  exact ⟨fun hLe g' ↦ hLe g'.2, fun hFixed g hg ↦ hFixed ⟨g, hg⟩⟩

/-- **Subgroup Trivialization**: over `G' ≤ twistedStabilizerSubgroup ρ₁ ρ₂ A`, left multiplication
by `A` intertwines untwisted `ρ₁`-conjugation with `twistedSymplecticConj ρ₁ ρ₂`, and when
`G' ≤ ρ₁.ker ⊓ ρ₂.ker` the restricted intertwiner set equals `Set.univ`. -/
theorem twistedSymplecticConj_trivialization {ω : LinearMap.BilinForm R M}
    (ρ₁ ρ₂ : G →* SymplecticAut ω) (A : SymplecticAut ω) {G' : Subgroup G}
    (hStab : G' ≤ twistedStabilizerSubgroup ρ₁ ρ₂ A) : (∀ g ∈ G', ∀ C : SymplecticAut ω,
      twistedSymplecticConj ρ₁ ρ₂ g (A * C) = A * twistedSymplecticConj ρ₁ ρ₁ g C) ∧
    (G' ≤ ρ₁.ker ⊓ ρ₂.ker →
      SymplecticIntertwinerSet (ρ₁.comp G'.subtype) (ρ₂.comp G'.subtype) = Set.univ) := by
  refine ⟨fun g hg C ↦ ?_, fun hKer ↦ ?_⟩
  · have hFix : ρ₂ g * A * (ρ₁ g)⁻¹ = A := hStab hg
    unfold twistedSymplecticConj
    calc
      ρ₂ g * (A * C) * (ρ₁ g)⁻¹ = (ρ₂ g * A * (ρ₁ g)⁻¹) * (ρ₁ g * C * (ρ₁ g)⁻¹) := by group
      _ = A * (ρ₁ g * C * (ρ₁ g)⁻¹) := by rw [hFix]
  · ext B
    simp only [Set.mem_univ, iff_true, mem_symplecticIntertwinerSet_iff_twistedConj_fixed]
    intro g'
    rcases hKer g'.2 with ⟨h1, h2⟩
    change ρ₂ g'.1 * B * (ρ₁ g'.1)⁻¹ = B
    rw [h1, h2]
    group

/-- Centralizer subgroup `Z_{O(B)}(ρ)` of an orthogonal representation
`ρ : G →* OrthogonalAut B`. -/
def OrthogonalCentralizer (B : LinearMap.BilinForm R M) (ρ : G →* OrthogonalAut B) :
    Subgroup (OrthogonalAut B) := SymplecticCentralizer B ρ

/-- Orthogonal intertwiner set `{A ∈ O(B) | ∀ g v, A (ρ₁(g) v) = ρ₂(g) (A v)}`. -/
def OrthogonalIntertwinerSet {B : LinearMap.BilinForm R M}
    (ρ₁ ρ₂ : G →* OrthogonalAut B) : Set (OrthogonalAut B) := SymplecticIntertwinerSet ρ₁ ρ₂

/-- Orthogonal intertwiner torsor equivalence `OrthogonalCentralizer B ρ₁ ≃ OrthogonalIntertwinerSet
ρ₁ ρ₂` induced by any basepoint `A₀ ∈ OrthogonalIntertwinerSet ρ₁ ρ₂`. -/
def orthogonalIntertwinerEquivCentralizer {B : LinearMap.BilinForm R M}
    {ρ₁ ρ₂ : G →* OrthogonalAut B} (A₀ : OrthogonalAut B)
    (hA₀ : A₀ ∈ OrthogonalIntertwinerSet ρ₁ ρ₂) :
    OrthogonalCentralizer B ρ₁ ≃ OrthogonalIntertwinerSet ρ₁ ρ₂ :=
  symplecticIntertwinerEquivCentralizer A₀ hA₀
end SelfDualIntertwinerTorsors

section SharpnessCounterexamples
/-- Hypothesis sharpness for Theorem A (`N = 3`, `Fq = ZMod 7`): `3 ∣ (7 - 1)` and not coprime. -/
theorem not_coprime_three_card_zmod7_sub_one :
    3 ∣ (Fintype.card (ZMod 7) - 1) ∧ ¬Nat.Coprime 3 (Fintype.card (ZMod 7) - 1) := by
  rw [ZMod.card 7]
  decide

/-- **Sharpness Counterexample (i) (`N = 3`, `Fq = ZMod 7`)**: when `3 ∣ (7 - 1)`, the cubic
Fermat hypersurface `X_0(𝔽_7)` has `|X_0(𝔽_7)| = 9 ≠ 8 = 1 + 7`. -/
theorem dworkPointCount_three_zero_zmod7 : dworkPointCount 3 (0 : ZMod 7) = 9 ∧
      dworkPointCount 3 (0 : ZMod 7) ≠ ∑ k ∈ Finset.range (3 - 1), Fintype.card (ZMod 7) ^ k := by
  have hCone : (dworkConeFinset 3 (0 : ZMod 7)).card = 54 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin 3 → ZMod 7 ↦ x 0)
      (t := (Finset.univ : Finset (ZMod 7))) (fun _ _ ↦ Finset.mem_univ _)]
    have hFib : ∀ a : ZMod 7, ((dworkConeFinset 3 (0 : ZMod 7)).filter fun x ↦ x 0 = a).card =
        ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter fun p ↦
          ¬(a = 0 ∧ p.1 = 0 ∧ p.2 = 0) ∧ a ^ 3 + p.1 ^ 3 + p.2 ^ 3 = 0).card := fun a ↦ by
      refine Finset.card_bij (fun x _ ↦ (x 1, x 2)) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxCone, rfl⟩
        rcases (mem_dworkConeFinset_iff 3 (0 : ZMod 7) x).mp hxCone with ⟨hxNe, hxSum⟩
        rw [Fin.sum_univ_three, mul_zero, zero_mul] at hxSum
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun ⟨h0, h1, h2⟩ ↦ hxNe ?_, hxSum⟩⟩
        exact funext fun i ↦
          Fin.cases h0 (fun j ↦ Fin.cases h1 (fun k ↦ Fin.cases h2 (fun l ↦ l.elim0) k) j) i
      · intro x₁ hx₁ x₂ hx₂ hPair
        have h0Eq := (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
        exact funext fun i ↦ Fin.cases h0Eq (fun j ↦ Fin.cases (congr_arg Prod.fst hPair)
          (fun k ↦ Fin.cases (congr_arg Prod.snd hPair) (fun l ↦ l.elim0) k) j) i
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hpNe, hpSum⟩
        refine ⟨fun i ↦ if i = 0 then a else if i = 1 then p.1 else p.2,
          Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
        rw [mem_dworkConeFinset_iff, Fin.sum_univ_three, mul_zero, zero_mul]
        exact ⟨fun hx0 ↦ hpNe ⟨congr_fun hx0 0, congr_fun hx0 1, congr_fun hx0 2⟩, hpSum⟩
    simp_rw [hFib]
    decide
  have hCount : dworkPointCount 3 (0 : ZMod 7) = 9 := by
    unfold dworkPointCount
    rw [hCone, ZMod.card 7]
  refine ⟨hCount, ?_⟩
  rw [hCount, ZMod.card 7]
  decide

/-- At `N = 3` over `ZMod 7`, `dworkPrimitiveTrace 3 (0 : ZMod 7) = 1 ≠ 0`. -/
theorem dworkPrimitiveTrace_three_zero_zmod7 : dworkPrimitiveTrace 3 (0 : ZMod 7) = 1 := by
  unfold dworkPrimitiveTrace
  rw [dworkPointCount_three_zero_zmod7.1, ZMod.card 7]
  decide

/-- **Sharpness Counterexample (ii) — General Isotropic Complement Obstruction**: for any nonzero
isotropic vector `δ` (`B δ δ = 0`), `(R ∙ δ)` is not complementary to `(R ∙ δ)ᗮ`. -/
theorem not_isCompl_span_orthogonal_of_isotropic {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {B : LinearMap.BilinForm R M} {δ : M} (hδNe : δ ≠ 0) (hIso : B δ δ = 0) :
    ¬IsCompl (R ∙ δ) (B.orthogonal (R ∙ δ)) := by
  intro hCompl
  have hMemOrtho : δ ∈ B.orthogonal (R ∙ δ) := by
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hIso, mul_zero]
  have hBot : δ ∈ (⊥ : Submodule R M) := by
    rw [← hCompl.inf_eq_bot]
    exact ⟨Submodule.mem_span_singleton_self δ, hMemOrtho⟩
  exact hδNe ((Submodule.mem_bot R).mp hBot)

/-- **Sharpness Counterexample (ii) — General Isotropic Reflection Obstruction**: over a field `K`
with `(2 : K) ≠ 0`, on a nondegenerate symmetric bilinear space `(V, B)`, if `δ ≠ 0` is isotropic
(`B δ δ = 0`), every `r : OrthogonalAut B` with `∀ v, r.1 v - v ∈ K ∙ δ` equals `1`. -/
theorem eq_one_of_mem_orthogonalAut_sub_mem_span_isotropic {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
    (hChar : (2 : K) ≠ 0) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {δ : V} (hδNe : δ ≠ 0) (hIso : B δ δ = 0)
    (r : OrthogonalAut B) (hSpan : ∀ v : V, r.1 v - v ∈ K ∙ δ) : r = 1 := by
  have hOrthStep : ∀ v : V, B v δ ≠ 0 → r.1 v = v := by
    intro v hvδ
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSpan v)
    have hRv : r.1 v = v + c • δ := by rw [sub_eq_iff_eq_add.mp hc.symm, add_comm]
    have hNorm : B (v + c • δ) (v + c • δ) = B v v := by
      rw [← hRv]
      exact r.2 v v
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hNorm
    rw [hSymm.eq δ v, hIso] at hNorm
    have hTwoC : (2 * c) * B v δ = 0 := by linear_combination hNorm
    have hcZero : c = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hTwoC).resolve_right hvδ)).resolve_left hChar
    rw [hRv, hcZero, zero_smul, add_zero]
  obtain ⟨w, hw⟩ := Classical.not_forall.mp (mt (hNondegen.2 δ) hδNe)
  ext v
  by_cases hv : B v δ ≠ 0
  · exact hOrthStep v hv
  · push Not at hv
    have hwv : B (w + v) δ ≠ 0 := by
      rw [map_add, LinearMap.add_apply, hv, add_zero]
      exact hw
    have hFixWV : r.1 (w + v) = w + v := hOrthStep (w + v) hwv
    rw [map_add, hOrthStep w hw] at hFixWV
    exact add_left_cancel hFixWV

/-- Standard symmetric nondegenerate dot-product bilinear form `(x, y) ↦ ∑ i, x i * y i`. -/
def stdDotBilin (n : ℕ) (R : Type*) [CommRing R] : LinearMap.BilinForm R (Fin n → R) where
  toFun x :=
    { toFun := fun y ↦ ∑ i : Fin n, x i * y i
      map_add' := fun y₁ y₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    change (∑ i : Fin n, (x₁ + x₂) i * y i) =
      (∑ i : Fin n, x₁ i * y i) + ∑ i : Fin n, x₂ i * y i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change (∑ i : Fin n, (c • x) i * y i) = c * ∑ i : Fin n, x i * y i
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- `stdDotBilin n R` is symmetric and nondegenerate over every commutative ring `R`. -/
theorem stdDotBilin_isSymm_and_nondegenerate (n : ℕ) (R : Type*) [CommRing R] :
    (stdDotBilin n R).IsSymm ∧ (stdDotBilin n R).Nondegenerate := by
  have hSymm : (stdDotBilin n R).IsSymm := ⟨fun x y ↦ by
    change (∑ i : Fin n, x i * y i) = ∑ i : Fin n, y i * x i
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (y i)⟩
  refine ⟨hSymm, ⟨?_, ?_⟩⟩
  · intro x hx
    ext i
    simpa [stdDotBilin, Pi.single_apply] using hx (Pi.single i 1)
  · intro y hy
    ext i
    simpa [stdDotBilin, Pi.single_apply] using hy (Pi.single i 1)

/-- Concrete nonzero isotropic vector `(1, 2)` in `Fin 2 → ZMod 5` satisfying `1² + 2² = 5 ≡ 0`. -/
def zmod5IsotropicVec : Fin 2 → ZMod 5 := fun i ↦ if i = 0 then 1 else 2

/-- Over `ZMod 5`, `zmod5IsotropicVec = (1, 2)` is nonzero, isotropic, and violates orthogonal
direct-sum decomposition. -/
theorem zmod5_not_isCompl_isotropic_span : zmod5IsotropicVec ≠ 0 ∧
      stdDotBilin 2 (ZMod 5) zmod5IsotropicVec zmod5IsotropicVec = 0 ∧
      ¬IsCompl (ZMod 5 ∙ zmod5IsotropicVec)
        ((stdDotBilin 2 (ZMod 5)).orthogonal (ZMod 5 ∙ zmod5IsotropicVec)) := by
  have hNe : zmod5IsotropicVec ≠ 0 := fun h0 ↦
    (by decide : (1 : ZMod 5) ≠ 0) (congr_fun h0 0)
  have hIso : stdDotBilin 2 (ZMod 5) zmod5IsotropicVec zmod5IsotropicVec = 0 := by
    change (∑ i : Fin 2, zmod5IsotropicVec i * zmod5IsotropicVec i) = 0
    rw [Fin.sum_univ_two]
    decide
  exact ⟨hNe, hIso, not_isCompl_span_orthogonal_of_isotropic hNe hIso⟩

section ZMod5PrivateHelper
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma zmod5_reflection_aux (r : OrthogonalAut (stdDotBilin 2 (ZMod 5)))
    (hSpan : ∀ v : Fin 2 → ZMod 5, r.1 v - v ∈ ZMod 5 ∙ zmod5IsotropicVec) : r = 1 :=
  eq_one_of_mem_orthogonalAut_sub_mem_span_isotropic (by decide : (2 : ZMod 5) ≠ 0)
    (stdDotBilin_isSymm_and_nondegenerate 2 (ZMod 5)).1
    (stdDotBilin_isSymm_and_nondegenerate 2 (ZMod 5)).2
    zmod5_not_isCompl_isotropic_span.1 zmod5_not_isCompl_isotropic_span.2.1 r hSpan
end ZMod5PrivateHelper

/-- Concrete `ZMod 5` reflection obstruction: every `r ∈ OrthogonalAut (stdDotBilin 2 (ZMod 5))`
whose displacement lies in `ZMod 5 ∙ zmod5IsotropicVec` is trivial (`r = 1`). -/
theorem zmod5_eq_one_of_sub_mem_isotropic_span (r : OrthogonalAut (stdDotBilin 2 (ZMod 5)))
    (hSpan : ∀ v : Fin 2 → ZMod 5, r.1 v - v ∈ ZMod 5 ∙ zmod5IsotropicVec) : r = 1 :=
  zmod5_reflection_aux r hSpan
end SharpnessCounterexamples
end NumberTheory.GaloisRepresentations.OrthogonalDworkBridge
