module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.NumberTheory.HilbertSymbol.Archimedean
/-!
# Kudla's Canonical Metaplectic Splittings for Unitary Dual Pairs
Formalizes Kudla's local splitting homomorphisms
$s_{V, W, \chi} \colon \mathrm{U}(V) \times \mathrm{U}(W) \to \mathrm{Mp}(V \otimes_E W)$
for dual reductive pairs of unitary and skew-unitary groups over quadratic extensions $E/F$ in
general rank ($\dim_E V = n \ge 2$, $\dim_E W = m \ge 2$), following S. S. Kudla, *Israel J. Math.*
**87** (1994), 361–406 (Theorem 3.1, Corollary 4.4), and M. Harris, S. S. Kudla, and W. J. Sweet,
*J. Amer. Math. Soc.* **9** (1996), 941–1004 (Section 1).
-/
@[expose] public section
open scoped Matrix Kronecker
namespace RepresentationTheory.ClassicalGroups.DoublingMetaplecticSplitting
/-! ### Section 1: Quadratic Star-Extensions, Norm-One Torus, and Hilbert-90 Cayley Cocycle -/
/-- Canonical embedding of quadratic signs `ℤˣ = {±1}` into `ℂˣ`. -/
def quadSignToComplex : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom
/-- `quadSignToComplex` sends `-1` to `-1`. -/
@[scoped simp] theorem quadSignToComplex_neg_one : quadSignToComplex (-1) = -1 :=
  Units.ext (by simp [quadSignToComplex])
/-- `quadSignToComplex` is injective on `ℤˣ`. -/
theorem quadSignToComplex_injective : Function.Injective quadSignToComplex := by
  intro a b hab
  have hval := congrArg (fun u : ℂˣ => (u : ℂ)) hab
  rcases Int.units_eq_one_or a with rfl | rfl
  · rcases Int.units_eq_one_or b with rfl | rfl
    · rfl
    · norm_num [quadSignToComplex] at hval
  · rcases Int.units_eq_one_or b with rfl | rfl
    · norm_num [quadSignToComplex] at hval
    · rfl
/-- Basis and square relation `delta^2 = d` and `E = F ⊕ F · delta` for `E / F`. -/
def IsQuadBasisGen {F E : Type*} [Field F] [Field E] [Algebra F E] (d : Fˣ) (delta : Eˣ) : Prop :=
  (delta : E) ^ 2 = algebraMap F E (d : F) ∧
    ∀ z : E, ∃ a b : F, z = algebraMap F E a + algebraMap F E b * (delta : E)
/-- Trace-zero quadratic star-extension generator `delta ∈ Eˣ` over `F` (`char F ≠ 2`, `star` fixes
`F`, `star delta = -delta`, and `IsQuadBasisGen d delta`). -/
def IsQuadraticStarGen {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E] (d : Fˣ)
    (delta : Eˣ) : Prop :=
  (2 : F) ≠ 0 ∧ (∀ a : F, star (algebraMap F E a) = algebraMap F E a) ∧
    star (delta : E) = -(delta : E) ∧ IsQuadBasisGen d delta
/-- Imaginary unit `i` packaged as an element of `ℂˣ`. -/
noncomputable def complexImagUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
/-- Scaled imaginary unit `2i` packaged as an element of `ℂˣ`. -/
noncomputable def complexDoubleImagUnit : ℂˣ :=
  Units.mk0 (2 * Complex.I) (mul_ne_zero two_ne_zero Complex.I_ne_zero)
/-- Archimedean instantiation 1 of `IsQuadraticStarGen` for `ℂ / ℝ` (`d = -1`, `delta = i`). -/
theorem isQuadraticStarGen_complex : IsQuadraticStarGen (-1 : ℝˣ) complexImagUnit :=
  ⟨by norm_num, Complex.conj_ofReal, Complex.conj_I, by simp [complexImagUnit, Complex.I_sq],
    fun z => ⟨z.re, z.im, (Complex.re_add_im z).symm⟩⟩
/-- Archimedean instantiation 2 of `IsQuadraticStarGen` for `ℂ / ℝ` (`d = -4`, `delta = 2i`). -/
theorem isQuadStarGen_complexFour :
    IsQuadraticStarGen (Units.mk0 (-4 : ℝ) (by norm_num)) complexDoubleImagUnit ∧
      IsQuadBasisGen (-1 : ℝˣ) complexImagUnit :=
  ⟨⟨by norm_num, Complex.conj_ofReal, by simp [complexDoubleImagUnit, Complex.conj_I], by
    change (2 * Complex.I) ^ 2 = ((-4 : ℝ) : ℂ)
    rw [mul_pow, Complex.I_sq]
    norm_num, fun z => ⟨z.re, z.im / 2, Complex.ext (by simp [complexDoubleImagUnit]) (by
      simp [complexDoubleImagUnit])⟩⟩, isQuadraticStarGen_complex.2.2.2⟩
section QuadraticExt
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E] {d : Fˣ} {delta : Eˣ}
/-- Every `star`-fixed element of `E` lies in the image of `algebraMap F E`. -/
theorem exists_algMap_of_star_eq (hgen : IsQuadraticStarGen d delta) {z : E} (hz : star z =
    z) : ∃ a : F, algebraMap F E a = z := by
  obtain ⟨a, b, rfl⟩ := hgen.2.2.2.2 z
  have h2E : (2 : E) ≠ 0 := by
    have h2F := (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hgen.1
    rwa [map_ofNat] at h2F
  have hdiff : (2 : E) * (algebraMap F E b * (delta : E)) = 0 := by
    rw [star_add, star_mul, hgen.2.1 a, hgen.2.1 b, hgen.2.2.1] at hz
    linear_combination -hz
  exact ⟨a, by simp [(mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2E)).resolve_right
    delta.ne_zero]⟩
/-- Retracts a `star`-fixed unit `z ∈ Eˣ` into `Fˣ`. -/
noncomputable def starFixedToBaseUnit (hgen : IsQuadraticStarGen d delta) (z : Eˣ) (hz : star (z :
    E) = (z : E)) : Fˣ :=
  Units.mk0 (Classical.choose (exists_algMap_of_star_eq hgen hz)) fun h0 =>
    z.ne_zero (by rw [← Classical.choose_spec (exists_algMap_of_star_eq hgen hz), h0,
      map_zero])
/-- `Units.map (algebraMap F E)` recovers `z` from `starFixedToBaseUnit`. -/
@[scoped simp] theorem map_starFixedToBaseUnit (hgen : IsQuadraticStarGen d delta) (z : Eˣ) (hz :
    star (z : E) = (z : E)) : Units.map (algebraMap F E).toMonoidHom (starFixedToBaseUnit hgen z hz)
    = z :=
  Units.ext (Classical.choose_spec (exists_algMap_of_star_eq hgen hz))
/-- Quadratic trace `Tr_{E/F}(z) = z + star z` retracted into `F`. -/
noncomputable def quadTrace (hgen : IsQuadraticStarGen d delta) (z : E) : F :=
  Classical.choose (exists_algMap_of_star_eq hgen (z := z + star z)
    (by rw [star_add, star_star, add_comm]))
/-- `algebraMap F E (quadTrace hgen z) = z + star z`. -/
@[scoped simp] theorem algebraMap_quadTrace (hgen : IsQuadraticStarGen d delta) (z : E) : algebraMap
    F E (quadTrace hgen z) = z + star z :=
  Classical.choose_spec (exists_algMap_of_star_eq hgen (z := z + star z)
    (by rw [star_add, star_star, add_comm]))
end QuadraticExt
/-- The norm-one subgroup $E^1 = \{u \in E^\times : u \cdot \bar{u} = 1\}$. -/
def normOneSubgroup (E : Type*) [Field E] [StarRing E] : Subgroup Eˣ :=
  ⟨⟨⟨{u : Eˣ | (u : E) * star (u : E) = 1}, fun {a b} ha hb => by
      change ((a : E) * (b : E)) * star ((a : E) * (b : E)) = 1
      rw [star_mul, show (a : E) * (b : E) * (star (b : E) * star (a : E)) =
        (a : E) * ((b : E) * star (b : E)) * star (a : E) by ring, hb, mul_one, ha]⟩,
    by simp⟩,
    fun {a} ha => by
      change (↑a⁻¹ : E) * star (↑a⁻¹ : E) = 1
      rw [Units.val_inv_eq_inv_val, star_inv₀, ← mul_inv, ha, inv_one]⟩
/-- `-1` packaged as an element of `normOneSubgroup E`. -/
def normOneNegOne (E : Type*) [Field E] [StarRing E] : normOneSubgroup E :=
  ⟨-1, by simp [normOneSubgroup]⟩
/-- Hilbert-90 ratio homomorphism `Eˣ →* E¹` sending `z` to `z * (star z)⁻¹`. -/
def hilbertRatioHom (E : Type*) [Field E] [StarRing E] : Eˣ →* normOneSubgroup E where
  toFun z := ⟨Units.mk0 ((z : E) * (star (z : E))⁻¹)
      (mul_ne_zero z.ne_zero (inv_ne_zero (star_ne_zero.mpr z.ne_zero))), by
    change ((z : E) * (star (z : E))⁻¹) * star ((z : E) * (star (z : E))⁻¹) = 1
    rw [star_mul, star_inv₀, star_star]
    field_simp [z.ne_zero, star_ne_zero.mpr z.ne_zero]⟩
  map_one' := Subtype.ext (Units.ext (by simp))
  map_mul' z₁ z₂ := Subtype.ext (Units.ext (by
    change ((z₁ : E) * (z₂ : E)) * (star ((z₁ : E) * (z₂ : E)))⁻¹ =
      ((z₁ : E) * (star (z₁ : E))⁻¹) * ((z₂ : E) * (star (z₂ : E))⁻¹)
    rw [star_mul, mul_inv]
    ring))
/-- Normalized Hilbert-90 Cayley section `σ_delta : E¹ → Eˣ` (`1 ↦ 1`, `-1 ↦ delta`, `u ↦ 1 + u` for
`u ∉ {1, -1}` with explicit nonvanishing guard). -/
noncomputable def hilbertSection {E : Type*} [Field E] [StarRing E] (delta : Eˣ) (u :
    normOneSubgroup E) : Eˣ := by
  classical
  exact if u = 1 then 1 else if hneg : u = normOneNegOne E then delta else
    Units.mk0 (1 + ((u : Eˣ) : E)) fun h0 => hneg (Subtype.ext (Units.ext
      (by simpa [normOneNegOne] using (by linear_combination h0 : ((u : Eˣ) : E) = -1))))
/-- `hilbertSection` sends `1` to `1`. -/
@[scoped simp] theorem hilbertSection_one {E : Type*} [Field E] [StarRing E] (delta : Eˣ) :
    hilbertSection delta 1 = 1 := by
  classical
  simp [hilbertSection]
/-- **Hilbert's Theorem 90 Section Identity**: `hilbertSection delta` is a right-inverse to
`hilbertRatioHom E` whenever `star delta = -delta`. -/
theorem hilbertRatio_hilbertSection {E : Type*} [Field E] [StarRing E] {delta : Eˣ} (hdel : star
    (delta : E) = -(delta : E)) (u : normOneSubgroup E) : hilbertRatioHom E (hilbertSection delta u)
    = u := by
  classical
  by_cases hu1 : u = 1
  · subst hu1
    simp
  · by_cases huneg : u = normOneNegOne E
    · subst huneg
      rw [show hilbertSection delta (normOneNegOne E) = delta by simp [hilbertSection, hu1]]
      refine Subtype.ext (Units.ext ?_)
      change (delta : E) * (star (delta : E))⁻¹ = -1
      rw [hdel]
      field_simp [delta.ne_zero]
    · refine Subtype.ext (Units.ext ?_)
      change (hilbertSection delta u : E) * (star (hilbertSection delta u : E))⁻¹ = ((u : Eˣ) : E)
      rw [show (hilbertSection delta u : E) = 1 + ((u : Eˣ) : E) by simp [hilbertSection, hu1,
        huneg]]
      have h1u : (1 : E) + ((u : Eˣ) : E) ≠ 0 := fun h0 => huneg (Subtype.ext (Units.ext
        (by simpa [normOneNegOne] using (by linear_combination h0 : ((u : Eˣ) : E) = -1))))
      have hu0 : ((u : Eˣ) : E) ≠ 0 := (u : Eˣ).ne_zero
      rw [star_add, star_one, mul_left_cancel₀ hu0 (by rw [u.2, mul_inv_cancel₀ hu0] : ((u : Eˣ) :
        E) * star ((u : Eˣ) : E) = ((u : Eˣ) : E) * (((u : Eˣ) : E))⁻¹), show (1 : E) + (((u : Eˣ) :
        E))⁻¹ = (((u : Eˣ) : E))⁻¹ * (1 + ((u : Eˣ) : E)) by
          field_simp [hu0]
          ring]
      field_simp [h1u, hu0]
/-- Kernel characterization of `hilbertRatioHom`: `z / star z = 1` iff `star z = z`. -/
theorem hilbertRatioHom_eq_one_iff {E : Type*} [Field E] [StarRing E] (z : Eˣ) : hilbertRatioHom E z
    = 1 ↔ star (z : E) = (z : E) :=
  ⟨fun hz => ((mul_inv_eq_one₀ (star_ne_zero.mpr z.ne_zero)).mp
    (congrArg (fun x : normOneSubgroup E => ((x : Eˣ) : E)) hz)).symm, fun hz =>
    Subtype.ext (Units.ext (by
      change (z : E) * (star (z : E))⁻¹ = 1
      rw [hz, mul_inv_cancel₀ z.ne_zero]))⟩
section HilbertCocycle
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E] {d : Fˣ} {delta : Eˣ}
/-- Retracted `Fˣ`-valued Hilbert-90 2-cocycle `a_delta(u₁, u₂) ∈ Fˣ`. -/
noncomputable def hilbertCocycleBase (hgen : IsQuadraticStarGen d delta) (u₁ u₂ : normOneSubgroup E)
    : Fˣ :=
  starFixedToBaseUnit hgen
    (hilbertSection delta (u₁ * u₂) * (hilbertSection delta u₁)⁻¹ * (hilbertSection delta u₂)⁻¹)
    (by
      rw [← hilbertRatioHom_eq_one_iff]
      simp [map_mul, map_inv, hilbertRatio_hilbertSection hgen.2.2.1, mul_assoc])
/-- `Units.map (algebraMap F E)` expands `hilbertCocycleBase` in `Eˣ`. -/
@[scoped simp]
theorem map_hilbertCocycleBase (hgen : IsQuadraticStarGen d delta) (u₁ u₂ : normOneSubgroup E) :
    Units.map (algebraMap F E).toMonoidHom (hilbertCocycleBase hgen u₁ u₂) = hilbertSection delta
    (u₁ * u₂) * (hilbertSection delta u₁)⁻¹ * (hilbertSection delta u₂)⁻¹ := map_starFixedToBaseUnit
    hgen _ _
/-- Left normalization of `hilbertCocycleBase`. -/
@[scoped simp] theorem hilbertCocycleBase_one_left (hgen : IsQuadraticStarGen d delta) (u :
    normOneSubgroup E) : hilbertCocycleBase hgen 1 u = 1 := by
  apply Units.map_injective (f := (algebraMap F E).toMonoidHom) (algebraMap F E).injective
  rw [map_hilbertCocycleBase, map_one]
  simp
/-- Right normalization of `hilbertCocycleBase`. -/
@[scoped simp] theorem hilbertCocycle_one_right (hgen : IsQuadraticStarGen d delta) (u :
    normOneSubgroup E) : hilbertCocycleBase hgen u 1 = 1 := by
  apply Units.map_injective (f := (algebraMap F E).toMonoidHom) (algebraMap F E).injective
  rw [map_hilbertCocycleBase, map_one]
  simp
/-- **2-Cocycle Law for `hilbertCocycleBase`** in `Fˣ`. -/
theorem hilbertCocycle_twoCocycle (hgen : IsQuadraticStarGen d delta) (u₁ u₂ u₃ :
    normOneSubgroup E) : hilbertCocycleBase hgen u₁ u₂ * hilbertCocycleBase hgen (u₁ * u₂) u₃ =
    hilbertCocycleBase hgen u₁ (u₂ * u₃) * hilbertCocycleBase hgen u₂ u₃ := by
  apply Units.map_injective (f := (algebraMap F E).toMonoidHom) (algebraMap F E).injective
  simp only [map_mul, map_hilbertCocycleBase, mul_assoc]
  ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp [(hilbertSection delta (u₁ * u₂)).ne_zero, (hilbertSection delta (u₂ * u₃)).ne_zero]
/-- Explicit evaluation of `hilbertCocycleBase` at `(-1, -1)`: equals `d⁻¹ ∈ Fˣ`. -/
theorem hilbertCocycle_neg_one_self (hgen : IsQuadraticStarGen d delta) : hilbertCocycleBase
    hgen (normOneNegOne E) (normOneNegOne E) = d⁻¹ := by
  classical
  apply Units.map_injective (f := (algebraMap F E).toMonoidHom) (algebraMap F E).injective
  have hsq : normOneNegOne E * normOneNegOne E = 1 := Subtype.ext (Units.ext (by
    simp [normOneNegOne]))
  have hne : normOneNegOne E ≠ 1 := fun h => by
    have h2F := (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hgen.1
    rw [map_ofNat] at h2F
    have hval := congrArg (fun x : normOneSubgroup E => ((x : Eˣ) : E)) h
    simp only [normOneNegOne, Subgroup.coe_one, Units.val_neg, Units.val_one] at hval
    exact h2F (by linear_combination -hval)
  rw [map_hilbertCocycleBase, hsq, hilbertSection_one, show hilbertSection delta (normOneNegOne E) =
    delta by simp [hilbertSection, hne], one_mul]
  refine Units.ext ?_
  change (↑delta⁻¹ : E) * (↑delta⁻¹ : E) = algebraMap F E (↑d⁻¹ : F)
  apply mul_left_cancel₀ (pow_ne_zero 2 delta.ne_zero)
  rw [show (delta : E) ^ 2 * ((↑delta⁻¹ : E) * (↑delta⁻¹ : E)) = ((delta : E) * (↑delta⁻¹ : E)) *
    ((delta : E) * (↑delta⁻¹ : E)) by ring, Units.mul_inv, mul_one, hgen.2.2.2.1, ← map_mul,
    Units.mul_inv, map_one]
/-- Retracted `Fˣ`-valued tensor-determinant comparison element `t_delta(n, m, u, v) ∈ Fˣ`. -/
noncomputable def hilbertTensorRatio (hgen : IsQuadraticStarGen d delta) (n m : ℕ) (u v :
    normOneSubgroup E) : Fˣ :=
  starFixedToBaseUnit hgen
    (hilbertSection delta (u ^ m * v ^ n) * (hilbertSection delta u ^ m)⁻¹ *
      (hilbertSection delta v ^ n)⁻¹)
    (by
      rw [← hilbertRatioHom_eq_one_iff]
      simp [map_mul, map_inv, map_pow, hilbertRatio_hilbertSection hgen.2.2.1, mul_assoc])
/-- `Units.map (algebraMap F E)` expands `hilbertTensorRatio` in `Eˣ`. -/
@[scoped simp] theorem map_hilbertTensorRatio (hgen : IsQuadraticStarGen d delta) (n m : ℕ) (u v :
    normOneSubgroup E) : Units.map (algebraMap F E).toMonoidHom (hilbertTensorRatio hgen n m u v) =
    hilbertSection delta (u ^ m * v ^ n) * (hilbertSection delta u ^ m)⁻¹ * (hilbertSection delta v
    ^ n)⁻¹ := map_starFixedToBaseUnit hgen _ _
/-- Normalization of `hilbertTensorRatio` at `(1, 1)`. -/
@[scoped simp] theorem hilbertTensorRatio_one (hgen : IsQuadraticStarGen d delta) (n m : ℕ) :
    hilbertTensorRatio hgen n m 1 1 = 1 := by
  apply Units.map_injective (f := (algebraMap F E).toMonoidHom) (algebraMap F E).injective
  rw [map_hilbertTensorRatio, map_one]
  simp
/-- Multiplicative coboundary decomposition relating `hilbertCocycleBase` on `(u^m * v^n)` to
`hilbertCocycleBase u₁ u₂ ^ m * hilbertCocycleBase v₁ v₂ ^ n` and `hilbertTensorRatio`. -/
theorem hilbertCocycle_tensor (hgen : IsQuadraticStarGen d delta) (n m : ℕ) (u₁ u₂ v₁ v₂
    : normOneSubgroup E) : hilbertCocycleBase hgen (u₁ ^ m * v₁ ^ n) (u₂ ^ m * v₂ ^ n) =
    hilbertTensorRatio hgen n m (u₁ * u₂) (v₁ * v₂) * (hilbertTensorRatio hgen n m u₁ v₁)⁻¹ *
    (hilbertTensorRatio hgen n m u₂ v₂)⁻¹ * hilbertCocycleBase hgen u₁ u₂ ^ m * hilbertCocycleBase
    hgen v₁ v₂ ^ n := by
  apply Units.map_injective (f := (algebraMap F E).toMonoidHom) (algebraMap F E).injective
  have hmul_pow : (u₁ ^ m * v₁ ^ n) * (u₂ ^ m * v₂ ^ n) = (u₁ * u₂) ^ m * (v₁ * v₂) ^ n := by
    rw [mul_pow, mul_pow]
    exact mul_mul_mul_comm (u₁ ^ m) (v₁ ^ n) (u₂ ^ m) (v₂ ^ n)
  simp only [map_mul, map_inv, map_pow, map_hilbertCocycleBase, map_hilbertTensorRatio, hmul_pow]
  ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, mul_pow, inv_pow]
  field_simp [(hilbertSection delta u₁).ne_zero, (hilbertSection delta u₂).ne_zero,
    (hilbertSection delta v₁).ne_zero, (hilbertSection delta v₂).ne_zero,
    (hilbertSection delta (u₁ * u₂)).ne_zero, (hilbertSection delta (v₁ * v₂)).ne_zero,
    (hilbertSection delta (u₁ ^ m * v₁ ^ n)).ne_zero,
    (hilbertSection delta (u₂ ^ m * v₂ ^ n)).ne_zero]
end HilbertCocycle
/-! ### Section 2: Hermitian/Skew-Hermitian Unitary Groups and Symplectic Dual-Pair Embedding -/
/-- Sesquilinear pairing $\langle u, v \rangle_\Phi = u^* \Phi v$ on `ι → E`. -/
def sesqForm {ι E : Type*} [Fintype ι] [CommRing E] [StarRing E] (Phi : Matrix ι ι E) (u v : ι → E)
    : E := dotProduct (star u) (Phi.mulVec v)
/-- Matrix characterization of sesquilinear isometries: `g` preserves `sesqForm Phi` iff `gᴴ * Phi *
g = Phi`. -/
theorem forall_sesqForm_mulVec_iff {ι E : Type*} [Fintype ι] [CommRing E] [StarRing E] (Phi g :
    Matrix ι ι E) : (∀ u v : ι → E, sesqForm Phi (g.mulVec u) (g.mulVec v) = sesqForm Phi u v) ↔ gᴴ
    * Phi * g = Phi := by
  classical
  have hmv (u v : ι → E) :
      sesqForm Phi (g.mulVec u) (g.mulVec v) = sesqForm (gᴴ * Phi * g) u v := by
    rw [sesqForm, sesqForm, Matrix.star_mulVec, Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec
      (star u) gᴴ ((Phi * g).mulVec v), Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨fun h => ?_, fun h u v => by rw [hmv, h]⟩
  ext i j
  have hij := h (Pi.single i 1) (Pi.single j 1)
  rw [hmv] at hij
  simpa [sesqForm, Matrix.mulVec_single_one] using hij
/-- Predicate for a non-degenerate Hermitian Gram matrix on `Fin n → E` of rank `n ≥ 2`. -/
def IsNondegenHermitianForm {E : Type*} [Field E] [StarRing E] {n : ℕ} (Phi : Matrix (Fin n) (Fin n)
    E) : Prop := 2 ≤ n ∧ Phiᴴ = Phi ∧ Phi.det ≠ 0
/-- Predicate for a non-degenerate skew-Hermitian Gram matrix on `Fin m → E` of rank `m ≥ 2`. -/
def IsNondegenSkewHermitianForm {E : Type*} [Field E] [StarRing E] {m : ℕ} (Psi : Matrix (Fin m)
    (Fin m) E) : Prop := 2 ≤ m ∧ Psiᴴ = -Psi ∧ Psi.det ≠ 0
/-- Rank-2 definite Hermitian Gram matrix `I₂` over `ℂ` satisfies `IsNondegenHermitianForm`. -/
theorem isNondegHerm_complexIdTwo : IsNondegenHermitianForm (1 : Matrix (Fin 2) (Fin 2)
    ℂ) :=
  ⟨le_rfl, Matrix.conjTranspose_one, by simp⟩
/-- Rank-3 definite Hermitian Gram matrix `I₃` over `ℂ` satisfies `IsNondegenHermitianForm`. -/
theorem isNondegHerm_complexIdThree : IsNondegenHermitianForm (1 : Matrix (Fin 3) (Fin 3)
    ℂ) :=
  ⟨by norm_num, Matrix.conjTranspose_one, by simp⟩
/-- Skew-Hermitian matrix `i I_m` over `ℂ` satisfies `IsNondegenSkewHermitianForm` (`m ≥ 2`). -/
theorem isNondegSkew_complexPosI {m : ℕ} (hm : 2 ≤ m) : IsNondegenSkewHermitianForm
    (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  refine ⟨hm, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp [Complex.conj_I]
  · rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero m Complex.I_ne_zero) one_ne_zero
/-- Closed ground instantiation of `IsNondegenSkewHermitianForm` at rank `3`. -/
theorem isNondegSkew_complexPosI3 : IsNondegenSkewHermitianForm (Complex.I • (1 :
    Matrix (Fin 3) (Fin 3) ℂ)) :=
  isNondegSkew_complexPosI (by norm_num)
/-- Closed ground instantiation of `IsNondegenSkewHermitianForm` at rank `2`. -/
theorem isNondegSkew_complexPosI2 : IsNondegenSkewHermitianForm (Complex.I • (1 :
    Matrix (Fin 2) (Fin 2) ℂ)) :=
  isNondegSkew_complexPosI le_rfl
/-- Subgroup `U(Phi) ≤ GL_ι(E)` of invertible matrices preserving a Gram matrix `Phi`. -/
def formUnitarySubgroup {ι E : Type*} [Fintype ι] [DecidableEq ι] [CommRing E] [StarRing E] (Phi :
    Matrix ι ι E) : Subgroup (Matrix.GeneralLinearGroup ι E) :=
  ⟨⟨⟨{g : Matrix.GeneralLinearGroup ι E | (g : Matrix ι ι E)ᴴ * Phi * (g : Matrix ι ι E) = Phi},
    fun {g₁ g₂} hg₁ hg₂ => by
      have h₁ : (g₁ : Matrix ι ι E)ᴴ * Phi * (g₁ : Matrix ι ι E) = Phi := hg₁
      have h₂ : (g₂ : Matrix ι ι E)ᴴ * Phi * (g₂ : Matrix ι ι E) = Phi := hg₂
      change ((g₁ : Matrix ι ι E) * (g₂ : Matrix ι ι E))ᴴ * Phi *
        ((g₁ : Matrix ι ι E) * (g₂ : Matrix ι ι E)) = Phi
      calc
        ((g₁ : Matrix ι ι E) * (g₂ : Matrix ι ι E))ᴴ * Phi *
            ((g₁ : Matrix ι ι E) * (g₂ : Matrix ι ι E))
            = (g₂ : Matrix ι ι E)ᴴ * ((g₁ : Matrix ι ι E)ᴴ * Phi * (g₁ : Matrix ι ι E)) *
                (g₂ : Matrix ι ι E) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Phi := by rw [h₁, h₂]⟩,
    by simp⟩,
    fun {g} hg => by
      have hAB : (g : Matrix ι ι E) * (↑g⁻¹ : Matrix ι ι E) = 1 := Units.mul_inv g
      have hBA : (↑g⁻¹ : Matrix ι ι E)ᴴ * (g : Matrix ι ι E)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hAB, Matrix.conjTranspose_one]
      change (↑g⁻¹ : Matrix ι ι E)ᴴ * Phi * (↑g⁻¹ : Matrix ι ι E) = Phi
      calc
        (↑g⁻¹ : Matrix ι ι E)ᴴ * Phi * (↑g⁻¹ : Matrix ι ι E)
            = ((↑g⁻¹ : Matrix ι ι E)ᴴ * (g : Matrix ι ι E)ᴴ) * Phi *
                ((g : Matrix ι ι E) * (↑g⁻¹ : Matrix ι ι E)) := by
              conv_lhs => rw [← hg]
              simp only [Matrix.mul_assoc]
        _ = Phi := by rw [hBA, hAB, Matrix.one_mul, Matrix.mul_one]⟩
/-- Scaling `Phi` by any nonzero scalar `c ∈ Eˣ` leaves `formUnitarySubgroup` unchanged. -/
theorem formUnitary_smul_unit {ι E : Type*} [Fintype ι] [DecidableEq ι] [Field E] [StarRing
    E] (c : Eˣ) (Phi : Matrix ι ι E) : formUnitarySubgroup ((c : E) • Phi) = formUnitarySubgroup Phi
    := by
  ext g
  change (g : Matrix ι ι E)ᴴ * ((c : E) • Phi) * (g : Matrix ι ι E) = (c : E) • Phi ↔
    (g : Matrix ι ι E)ᴴ * Phi * (g : Matrix ι ι E) = Phi
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨fun h => by simpa [smul_smul, Units.inv_mul] using congrArg ((↑c⁻¹ : E) • ·) h,
    fun h => congrArg ((c : E) • ·) h⟩
/-- Unitary determinant homomorphism `det_E : U(Phi) →* E¹`. -/
def unitaryDetHom {ι E : Type*} [Fintype ι] [DecidableEq ι] [Field E] [StarRing E] {Phi : Matrix ι ι
    E} (hPhi : Phi.det ≠ 0) : formUnitarySubgroup Phi →* normOneSubgroup E where
  toFun g := ⟨Matrix.GeneralLinearGroup.det g.1, by
    change ((Matrix.GeneralLinearGroup.det g.1 : Eˣ) : E) *
      star ((Matrix.GeneralLinearGroup.det g.1 : Eˣ) : E) = 1
    have hdet := congrArg Matrix.det g.2
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hdet
    apply mul_right_cancel₀ hPhi
    rw [one_mul]
    conv_rhs => rw [← hdet]
    simp only [Matrix.GeneralLinearGroup.val_det_apply]
    ring⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g₁ g₂ := Subtype.ext (by simp [map_mul])
/-- Central scalar unitary embedding `u ↦ u • I` from `normOneSubgroup E` into `U(Phi)`. -/
def unitaryScalarHom {ι E : Type*} [Fintype ι] [DecidableEq ι] [Field E] [StarRing E] (Phi : Matrix
    ι ι E) : normOneSubgroup E →* formUnitarySubgroup Phi where
  toFun u := ⟨{ val := ((u : Eˣ) : E) • (1 : Matrix ι ι E)
                inv := ((↑(u : Eˣ)⁻¹ : E)) • (1 : Matrix ι ι E)
                val_inv := by simp [smul_smul]
                inv_val := by simp [smul_smul] }, by
    change (((u : Eˣ) : E) • (1 : Matrix ι ι E))ᴴ * Phi *
      (((u : Eˣ) : E) • (1 : Matrix ι ι E)) = Phi
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, u.2, one_smul]⟩
  map_one' := Subtype.ext (Units.ext (by simp))
  map_mul' u₁ u₂ := Subtype.ext (Units.ext (by
    change (((u₁ : Eˣ) : E) * ((u₂ : Eˣ) : E)) • (1 : Matrix ι ι E) =
      (((u₁ : Eˣ) : E) • (1 : Matrix ι ι E)) * (((u₂ : Eˣ) : E) • (1 : Matrix ι ι E))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]))
/-- Every scalar unitary `unitaryScalarHom Phi u` commutes with all elements of `U(Phi)`. -/
theorem unitaryScalarHom_comm {ι E : Type*} [Fintype ι] [DecidableEq ι] [Field E] [StarRing E] (Phi
    : Matrix ι ι E) (u : normOneSubgroup E) (g : formUnitarySubgroup Phi) : Commute
    (unitaryScalarHom Phi u) g := by
  rw [commute_iff_eq]
  exact Subtype.ext (Units.ext (Matrix.ext fun i j => by
    simp [unitaryScalarHom, Subgroup.coe_mul, Units.val_mul]))
/-- Determinant of `unitaryScalarHom Phi u` on `Fin n` equals `u ^ n`. -/
@[scoped simp] theorem unitaryDet_unitaryScalarHom {E : Type*} [Field E] [StarRing E] {n : ℕ}
    {Phi : Matrix (Fin n) (Fin n) E} (hPhi : Phi.det ≠ 0) (u : normOneSubgroup E) : unitaryDetHom
    hPhi (unitaryScalarHom Phi u) = u ^ n :=
  Subtype.ext (Units.ext (by simp [unitaryDetHom, unitaryScalarHom]))
/-- Skew-Hermitian property of `Phi ⊗ₖ Psi` for Hermitian `Phi` and skew-Hermitian `Psi`. -/
theorem conjTrans_kronecker_herm {E : Type*} [Field E] [StarRing E] {n m : ℕ} {Phi : Matrix
    (Fin n) (Fin n) E} {Psi : Matrix (Fin m) (Fin m) E} (hPhi : IsNondegenHermitianForm Phi) (hPsi :
    IsNondegenSkewHermitianForm Psi) : (Phi ⊗ₖ Psi)ᴴ = -(Phi ⊗ₖ Psi) := by
  rw [Matrix.conjTranspose_kronecker, hPhi.2.1, hPsi.2.1]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply]
/-- Nonsingularity of `Phi ⊗ₖ Psi`. -/
theorem det_kronecker_ne_zero {E : Type*} [Field E] {n m : ℕ} {Phi : Matrix (Fin n) (Fin n) E} {Psi
    : Matrix (Fin m) (Fin m) E} (hPhi : Phi.det ≠ 0) (hPsi : Psi.det ≠ 0) : (Phi ⊗ₖ Psi).det ≠ 0 :=
    by
  rw [Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero m hPhi) (pow_ne_zero n hPsi)
/-- Kronecker dual-pair group homomorphism `U(Phi) × U(Psi) →* U(Phi ⊗ₖ Psi)`. -/
def dualPairTensorHom {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Field
    E] [StarRing E] (Phi : Matrix ι ι E) (Psi : Matrix κ κ E) : formUnitarySubgroup Phi ×
    formUnitarySubgroup Psi →* formUnitarySubgroup (Phi ⊗ₖ Psi) where
  toFun gh :=
    ⟨{ val := (gh.1.1 : Matrix ι ι E) ⊗ₖ (gh.2.1 : Matrix κ κ E)
       inv := (↑gh.1.1⁻¹ : Matrix ι ι E) ⊗ₖ (↑gh.2.1⁻¹ : Matrix κ κ E)
       val_inv := by rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Units.mul_inv,
         Matrix.one_kronecker_one]
       inv_val := by rw [← Matrix.mul_kronecker_mul, Units.inv_mul, Units.inv_mul,
         Matrix.one_kronecker_one] }, by
      change ((gh.1.1 : Matrix ι ι E) ⊗ₖ (gh.2.1 : Matrix κ κ E))ᴴ * (Phi ⊗ₖ Psi) *
        ((gh.1.1 : Matrix ι ι E) ⊗ₖ (gh.2.1 : Matrix κ κ E)) = Phi ⊗ₖ Psi
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        gh.1.2, gh.2.2]⟩
  map_one' := Subtype.ext (Units.ext Matrix.one_kronecker_one)
  map_mul' x y := Subtype.ext (Units.ext (by
    simpa [Subgroup.coe_mul, Units.val_mul] using
      Matrix.mul_kronecker_mul (x.1.1 : Matrix ι ι E) (y.1.1 : Matrix ι ι E)
        (x.2.1 : Matrix κ κ E) (y.2.1 : Matrix κ κ E)))
/-- Underlying Kronecker matrix of `dualPairTensorHom`. -/
@[scoped simp] theorem coe_dualPairTensorHom {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [Field E] [StarRing E] (Phi : Matrix ι ι E) (Psi : Matrix κ κ E) (x :
    formUnitarySubgroup Phi × formUnitarySubgroup Psi) : ((dualPairTensorHom Phi Psi x).1 : Matrix
    (ι × κ) (ι × κ) E) = (x.1.1 : Matrix ι ι E) ⊗ₖ (x.2.1 : Matrix κ κ E) := by simp
    [dualPairTensorHom]
/-- Unitary determinant of `dualPairTensorHom Phi Psi (g, h)` equals `(det g)^m * (det h)^n`. -/
@[scoped simp] theorem unitaryDet_dualPairTensor {E : Type*} [Field E] [StarRing E] {n m : ℕ}
    {Phi : Matrix (Fin n) (Fin n) E} {Psi : Matrix (Fin m) (Fin m) E} (hPhi : Phi.det ≠ 0) (hPsi :
    Psi.det ≠ 0) (g : formUnitarySubgroup Phi) (h : formUnitarySubgroup Psi) : unitaryDetHom
    (det_kronecker_ne_zero hPhi hPsi) (dualPairTensorHom Phi Psi (g, h)) = unitaryDetHom hPhi g ^ m
    * unitaryDetHom hPsi h ^ n :=
  Subtype.ext (Units.ext (by simp [unitaryDetHom, dualPairTensorHom, Matrix.det_kronecker]))
/-- Trace-restricted `F`-valued symplectic form $\langle x, y \rangle_{\Theta, F} =
\mathrm{Tr}_{E/F}(x^* \Theta y)$ on `ι → E`. -/
noncomputable def restrictedSymplecticForm {F E ι : Type*} [Fintype ι] [Field F] [Field E] [Algebra
    F E] [StarRing E] {d : Fˣ} {delta : Eˣ} (hgen : IsQuadraticStarGen d delta) (Theta : Matrix ι ι
    E) (x y : ι → E) : F := quadTrace hgen (sesqForm Theta x y)
/-- **Symplectic Restriction & Dual-Pair Isometry Theorem**: for non-degenerate Hermitian `Phi` and
skew-Hermitian `Psi` over `E/F`, `restrictedSymplecticForm` on `Phi ⊗ₖ Psi` is skew-symmetric,
alternating, non-degenerate over `F`, and preserved by `dualPairTensorHom Phi Psi`. -/
theorem dualPair_sympRestr_isometry {F E : Type*} [Field F] [Field E] [Algebra F E]
    [StarRing E] {d : Fˣ} {delta : Eˣ} (hgen : IsQuadraticStarGen d delta) {n m : ℕ} {Phi : Matrix
    (Fin n) (Fin n) E} (hPhi : IsNondegenHermitianForm Phi) {Psi : Matrix (Fin m) (Fin m) E} (hPsi :
    IsNondegenSkewHermitianForm Psi) : (∀ x y : Fin n × Fin m → E, restrictedSymplecticForm hgen
    (Phi ⊗ₖ Psi) y x = -restrictedSymplecticForm hgen (Phi ⊗ₖ Psi) x y) ∧ (∀ x : Fin n × Fin m → E,
    restrictedSymplecticForm hgen (Phi ⊗ₖ Psi) x x = 0) ∧ (∀ x : Fin n × Fin m → E, (∀ y : Fin n ×
    Fin m → E, restrictedSymplecticForm hgen (Phi ⊗ₖ Psi) x y = 0) → x = 0) ∧ (∀ (gh :
    formUnitarySubgroup Phi × formUnitarySubgroup Psi) (x y : Fin n × Fin m → E),
    restrictedSymplecticForm hgen (Phi ⊗ₖ Psi) (((dualPairTensorHom Phi Psi gh).1 : Matrix _ _
    E).mulVec x) (((dualPairTensorHom Phi Psi gh).1 : Matrix _ _ E).mulVec y) =
    restrictedSymplecticForm hgen (Phi ⊗ₖ Psi) x y) := by
  let Theta := Phi ⊗ₖ Psi
  have hSkew : Thetaᴴ = -Theta := conjTrans_kronecker_herm hPhi hPsi
  have hDet : Theta.det ≠ 0 := det_kronecker_ne_zero hPhi.2.2 hPsi.2.2
  have hstar_dp (a b : Fin n × Fin m → E) :
      star (dotProduct a b) = dotProduct (star a) (star b) := by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply, mul_comm]
  have hsp (x y : Fin n × Fin m → E) : sesqForm Theta y x = -star (sesqForm Theta x y) := by
    rw [sesqForm, ← star_star (dotProduct (star y) (Theta.mulVec x)), hstar_dp, star_star,
      dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hSkew, Matrix.neg_mulVec,
      dotProduct_neg, star_neg, sesqForm]
  have hasym (x y : Fin n × Fin m → E) :
      restrictedSymplecticForm hgen Theta y x = -restrictedSymplecticForm hgen Theta x y :=
    (algebraMap F E).injective (by
      rw [map_neg, restrictedSymplecticForm, restrictedSymplecticForm, algebraMap_quadTrace,
        algebraMap_quadTrace, hsp, star_neg, star_star]
      ring)
  refine ⟨hasym, fun x => mul_left_cancel₀ hgen.1
      (show (2 : F) * restrictedSymplecticForm hgen Theta x x = (2 : F) * 0 by
        linear_combination hasym x x),
    fun x hx => ?_, fun gh x y => by
      rw [restrictedSymplecticForm, (forall_sesqForm_mulVec_iff Theta _).mpr (dualPairTensorHom
        Phi Psi gh).2, ← restrictedSymplecticForm]⟩
  have h2E : (2 : E) ≠ 0 := by
    have h2F := (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hgen.1
    rwa [map_ofNat] at h2F
  have hsesq (y : Fin n × Fin m → E) : sesqForm Theta x y = 0 := by
    have h1 : sesqForm Theta x y + star (sesqForm Theta x y) = 0 := by
      simpa [restrictedSymplecticForm] using congrArg (algebraMap F E) (hx y)
    have h2 : sesqForm Theta x ((delta : E) • y) +
        star (sesqForm Theta x ((delta : E) • y)) = 0 := by
      simpa [restrictedSymplecticForm] using congrArg (algebraMap F E) (hx ((delta : E) • y))
    rw [show sesqForm Theta x ((delta : E) • y) = (delta : E) * sesqForm Theta x y by simp
      [sesqForm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul], star_mul, hgen.2.2.1] at h2
    have hdiff : sesqForm Theta x y - star (sesqForm Theta x y) = 0 :=
      (mul_eq_zero.mp (by linear_combination h2 :
        (delta : E) * (sesqForm Theta x y - star (sesqForm Theta x y)) = 0)).resolve_left
          delta.ne_zero
    exact mul_left_cancel₀ h2E (by linear_combination h1 + hdiff)
  ext i
  have hi := hsesq (Theta⁻¹.mulVec (Pi.single i 1))
  rw [sesqForm, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Theta (isUnit_iff_ne_zero.mpr hDet),
    Matrix.one_mulVec, dotProduct_single, mul_one, Pi.star_apply, star_eq_zero] at hi
  exact hi
/-! ### Section 3: Meyer/Rao Bruhat-Hasse Metaplectic 2-Cocycle and Central Extension `Mp` -/
/-- Meyer/Rao Cayley-Bruhat defect rank `rank_E(I - M)` of a matrix `M`. -/
noncomputable def bruhatDefectRank {ι E : Type*} [Fintype ι] [DecidableEq ι] [Field E] (M : Matrix ι
    ι E) : ℕ := (1 - M).rank
/-- `bruhatDefectRank` vanishes at the identity matrix. -/
@[scoped simp] theorem bruhatDefectRank_one {ι E : Type*} [Fintype ι] [DecidableEq ι] [Field E] :
    bruhatDefectRank (1 : Matrix ι ι E) = 0 := by simp [bruhatDefectRank]
/-- `bruhatDefectRank` is invariant under simultaneous row/column index equivalence. -/
theorem bruhatDefectRank_reindex {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [Field E] (e : ι ≃ κ) (M : Matrix ι ι E) : bruhatDefectRank (M.reindex e e) =
    bruhatDefectRank M := by
  rw [bruhatDefectRank, show (1 : Matrix κ κ E) - M.reindex e e = (1 - M).reindex e e by
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply], Matrix.rank_reindex, bruhatDefectRank]
/-- `bruhatDefectRank` of a diagonal matrix equals the count of entries distinct from `1`. -/
theorem bruhatDefectRank_diagonal {ι E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E] [Field
    E] (w : ι → E) : bruhatDefectRank (Matrix.diagonal w) = Fintype.card {i : ι // 1 - w i ≠ 0} :=
    by
  rw [bruhatDefectRank, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.rank_diagonal]
/-- Predicate for a normalized `ℂˣ`-valued group 2-cocycle on `G`. -/
def IsNormalizedTwoCocycle {G : Type*} [Group G] (c : G → G → ℂˣ) : Prop :=
  (∀ g : G, c 1 g = 1) ∧ (∀ g : G, c g 1 = 1) ∧
    (∀ g₁ g₂ g₃ : G, c g₁ g₂ * c (g₁ * g₂) g₃ = c g₁ (g₂ * g₃) * c g₂ g₃)
section RaoCocycleSection
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E] {d : Fˣ} {delta : Eˣ}
  {n m : ℕ} {Phi : Matrix (Fin n) (Fin n) E} {Psi : Matrix (Fin m) (Fin m) E}
/-- Signed Gram discriminant `(-1)^(((n : ℤ) * ((n : ℤ) - 1)) / 2) * det_F(Phi) ∈ Fˣ`. -/
noncomputable def hermGramDisc (hgen : IsQuadraticStarGen d delta) (hSym : Phiᴴ = Phi) (hDet :
    Phi.det ≠ 0) : Fˣ :=
  ((-1 : Fˣ) ^ (((n : ℤ) * ((n : ℤ) - 1)) / 2)) *
    starFixedToBaseUnit hgen (Units.mk0 Phi.det hDet) (by
      change star Phi.det = Phi.det
      rw [← Matrix.det_conjTranspose, hSym])
/-- If `Psi` is skew-Hermitian and `hgen : IsQuadraticStarGen d delta`, then `(delta⁻¹) • Psi` is
Hermitian. -/
theorem conjTrans_inv_delta_skew {ι : Type*} (hgen : IsQuadraticStarGen d delta) {Theta :
    Matrix ι ι E} (hTheta : Thetaᴴ = -Theta) : ((↑delta⁻¹ : E) • Theta)ᴴ = (↑delta⁻¹ : E) • Theta :=
    by
  rw [Matrix.conjTranspose_smul, show star (↑delta⁻¹ : E) = -(↑delta⁻¹ : E) by
    rw [Units.val_inv_eq_inv_val, star_inv₀, hgen.2.2.1, inv_neg],
    hTheta, neg_smul, smul_neg, neg_neg]
/-- Signed Gram discriminant `(-1)^(((m : ℤ) * ((m : ℤ) - 1)) / 2) * det_F(delta⁻¹ • Psi) ∈ Fˣ`. -/
noncomputable def skewGramDisc (hgen : IsQuadraticStarGen d delta) (hSkew : Psiᴴ = -Psi) (hDet :
    Psi.det ≠ 0) : Fˣ :=
  hermGramDisc hgen (conjTrans_inv_delta_skew hgen hSkew) (by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero m delta⁻¹.ne_zero) hDet)
/-- Local Hasse/discriminant quadratic-character sign `ε(Phi) * ε(Psi) ∈ ℤˣ`. -/
noncomputable def dualPairHasseSign (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ) (hSym :
    Phiᴴ = Phi) (hDetPhi : Phi.det ≠ 0) (hSkew : Psiᴴ = -Psi) (hDetPsi : Psi.det ≠ 0) : ℤˣ := eta
    (hermGramDisc hgen hSym hDetPhi) * eta (skewGramDisc hgen hSkew hDetPsi)
/-- Explicit Rao-type metaplectic 2-cocycle `c_Rao` on `U(Phi ⊗ₖ Psi)` combining the Hilbert-90
Cayley determinant 2-cocycle and the Meyer/Rao Bruhat-rank Hasse-invariant factor. -/
noncomputable def raoCocycle (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ) (hSym : Phiᴴ =
    Phi) (hDetPhi : Phi.det ≠ 0) (hSkew : Psiᴴ = -Psi) (hDetPsi : Psi.det ≠ 0) (M₁ M₂ :
    formUnitarySubgroup (Phi ⊗ₖ Psi)) : ℂˣ :=
  quadSignToComplex
    (eta (hilbertCocycleBase hgen (unitaryDetHom (det_kronecker_ne_zero hDetPhi hDetPsi) M₁)
      (unitaryDetHom (det_kronecker_ne_zero hDetPhi hDetPsi) M₂)) *
      dualPairHasseSign hgen eta hSym hDetPhi hSkew hDetPsi ^
        ((bruhatDefectRank ((M₁ * M₂).1 : Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ) -
          (bruhatDefectRank (M₁.1 : Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ) -
          (bruhatDefectRank (M₂.1 : Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ)))
/-- **Normalized 2-Cocycle Theorem for `raoCocycle`**. -/
theorem isNormTwoCocycle_raoCocycle (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ) (hSym
    : Phiᴴ = Phi) (hDetPhi : Phi.det ≠ 0) (hSkew : Psiᴴ = -Psi) (hDetPsi : Psi.det ≠ 0) :
    IsNormalizedTwoCocycle (raoCocycle hgen eta hSym hDetPhi hSkew hDetPsi) := by
  refine ⟨fun M => by simp [raoCocycle], fun M => by simp [raoCocycle], fun M₁ M₂ M₃ => ?_⟩
  dsimp only [raoCocycle]
  rw [← map_mul, ← map_mul]
  congr 1
  set hDetT := det_kronecker_ne_zero hDetPhi hDetPsi
  set eps := dualPairHasseSign hgen eta hSym hDetPhi hSkew hDetPsi
  set r1 : ℤ := (bruhatDefectRank (M₁.1 : Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ)
  set r2 : ℤ := (bruhatDefectRank (M₂.1 : Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ)
  set r3 : ℤ := (bruhatDefectRank (M₃.1 : Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ)
  set r12 : ℤ := (bruhatDefectRank ((M₁ * M₂).1 : Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ)
  set r23 : ℤ := (bruhatDefectRank ((M₂ * M₃).1 : Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ)
  set r123 : ℤ :=
    (bruhatDefectRank ((M₁ * M₂ * M₃).1 : Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ)
  rw [show (bruhatDefectRank ((M₁ * (M₂ * M₃)).1 : Matrix (Fin n × Fin m) (Fin n × Fin m) E) :
    ℤ) = r123 by rw [← mul_assoc]]
  have heta :
      eta (hilbertCocycleBase hgen (unitaryDetHom hDetT M₁) (unitaryDetHom hDetT M₂)) *
          eta (hilbertCocycleBase hgen (unitaryDetHom hDetT (M₁ * M₂)) (unitaryDetHom hDetT M₃)) =
        eta (hilbertCocycleBase hgen (unitaryDetHom hDetT M₁) (unitaryDetHom hDetT (M₂ * M₃))) *
          eta (hilbertCocycleBase hgen (unitaryDetHom hDetT M₂) (unitaryDetHom hDetT M₃)) := by
    rw [map_mul (unitaryDetHom hDetT), map_mul (unitaryDetHom hDetT), ← map_mul eta,
      ← map_mul eta, hilbertCocycle_twoCocycle hgen]
  have hexp : eps ^ (r12 - r1 - r2) * eps ^ (r123 - r12 - r3) =
      eps ^ (r123 - r1 - r23) * eps ^ (r23 - r2 - r3) := by
    rw [← zpow_add, ← zpow_add]
    congr 1
    ring
  rw [mul_mul_mul_comm, heta, hexp, mul_mul_mul_comm]
end RaoCocycleSection
/-- Element of the metaplectic central extension `Mp_c(G)` (`base : G`, `phase : ℂˣ`). -/
structure MetaplecticCover (G : Type*) where
  /-- Underlying symplectic or unitary-tensor group element. -/
  base : G
  /-- Central phase multiplier in `ℂˣ`. -/
  phase : ℂˣ
/-- Extensionality for `MetaplecticCover`. -/
@[scoped ext] theorem metaplecticCover_ext {G : Type*} {x y : MetaplecticCover G} (hbase : x.base =
    y.base) (hphase : x.phase = y.phase) : x = y :=
  congrArg₂ MetaplecticCover.mk hbase hphase
/-- Identity element `(1, 1)` of `MetaplecticCover G`. -/
def mpOne {G : Type*} [One G] : MetaplecticCover G := ⟨1, 1⟩
/-- Central extension multiplication `(g₁, ζ₁) * (g₂, ζ₂) = (g₁ g₂, ζ₁ ζ₂ c(g₁, g₂))`. -/
def mpMul {G : Type*} [Mul G] (c : G → G → ℂˣ) (x y : MetaplecticCover G) : MetaplecticCover G :=
  ⟨x.base * y.base, x.phase * y.phase * c x.base y.base⟩
/-- Central extension inversion `(g, ζ)⁻¹ = (g⁻¹, (ζ * c(g, g⁻¹))⁻¹)`. -/
def mpInv {G : Type*} [Group G] (c : G → G → ℂˣ) (x : MetaplecticCover G) : MetaplecticCover G :=
  ⟨x.base⁻¹, (x.phase * c x.base x.base⁻¹)⁻¹⟩
/-- Central subgroup embedding `ζ ↦ (1, ζ)` of `ℂˣ` into `MetaplecticCover G`. -/
def mpCentralEmbed {G : Type*} [One G] (zeta : ℂˣ) : MetaplecticCover G := ⟨1, zeta⟩
/-- `mpCentralEmbed` sends `1` to `mpOne`. -/
@[scoped simp]
theorem mpCentralEmbed_one {G : Type*} [One G] : mpCentralEmbed (G := G) 1 = mpOne := rfl
/-- `mpCentralEmbed` intertwines `ℂˣ` multiplication with `mpMul` for normalized 2-cocycles. -/
@[scoped simp]
theorem mpMul_mpCentralEmbed {G : Type*} [Group G] {c : G → G → ℂˣ} (hc : IsNormalizedTwoCocycle c)
    (z₁ z₂ : ℂˣ) : mpMul c (mpCentralEmbed z₁) (mpCentralEmbed z₂) = mpCentralEmbed (z₁ * z₂) :=
  metaplecticCover_ext (one_mul 1) (by simp [mpMul, mpCentralEmbed, hc.1 1])
/-- Equivalence between associativity of `mpMul c` and the 2-cocycle identity for `c`. -/
theorem mpMul_assoc_iff_twoCocycle {G : Type*} [Group G] (c : G → G → ℂˣ) : (∀ x y z :
    MetaplecticCover G, mpMul c (mpMul c x y) z = mpMul c x (mpMul c y z)) ↔ (∀ g₁ g₂ g₃ : G, c g₁
    g₂ * c (g₁ * g₂) g₃ = c g₁ (g₂ * g₃) * c g₂ g₃) := by
  refine ⟨fun hassoc g₁ g₂ g₃ => ?_, fun hcoc x y z =>
    metaplecticCover_ext (mul_assoc x.base y.base z.base) ?_⟩
  · have h := congrArg MetaplecticCover.phase (hassoc ⟨g₁, 1⟩ ⟨g₂, 1⟩ ⟨g₃, 1⟩)
    simp only [mpMul, one_mul, mul_one] at h
    rwa [mul_comm (c g₂ g₃)] at h
  · dsimp only [mpMul]
    rw [show x.phase * y.phase * c x.base y.base * z.phase * c (x.base * y.base) z.base =
      x.phase * y.phase * z.phase * (c x.base y.base * c (x.base * y.base) z.base) by
        exact Units.ext (by simp only [Units.val_mul]
                            ring), hcoc]
    exact Units.ext (by simp only [Units.val_mul]
                        ring)
/-- Identity and two-sided inverse group laws on `Mp_c(G)` for a normalized 2-cocycle `c`. -/
theorem metaplectic_mul_one_inv {G : Type*} [Group G] {c : G → G → ℂˣ}
    (hc : IsNormalizedTwoCocycle c) :
    (∀ x : MetaplecticCover G, mpMul c mpOne x = x) ∧
      (∀ x : MetaplecticCover G, mpMul c x mpOne = x) ∧
      (∀ x : MetaplecticCover G, mpMul c x (mpInv c x) = mpOne) ∧
      (∀ x : MetaplecticCover G, mpMul c (mpInv c x) x = mpOne) :=
  ⟨fun x => metaplecticCover_ext (one_mul x.base) (by simp [mpMul, mpOne, hc.1 x.base]),
   fun x => metaplecticCover_ext (mul_one x.base) (by simp [mpMul, mpOne, hc.2.1 x.base]),
   fun x => metaplecticCover_ext (mul_inv_cancel x.base) (by
     dsimp only [mpMul, mpInv, mpOne]
     rw [mul_right_comm x.phase _ (c x.base x.base⁻¹), mul_inv_cancel]),
   fun x => metaplecticCover_ext (inv_mul_cancel x.base) (by
     have hsymm : c x.base⁻¹ x.base = c x.base x.base⁻¹ := by
       simpa only [inv_mul_cancel, mul_inv_cancel, hc.1 x.base⁻¹, hc.2.1 x.base⁻¹, mul_one,
         one_mul] using hc.2.2 x.base⁻¹ x.base x.base⁻¹
     dsimp only [mpMul, mpInv, mpOne]
     rw [hsymm, mul_assoc, inv_mul_cancel])⟩
/-- Centrality and short exactness of `1 → ℂˣ → Mp_c(G) → G → 1`. -/
theorem metaplectic_short_exact {G : Type*} [Group G] {c : G → G → ℂˣ}
    (hc : IsNormalizedTwoCocycle c) :
    Function.Injective (mpCentralEmbed (G := G)) ∧
      Function.Surjective (MetaplecticCover.base (G := G)) ∧
      (∀ (z : ℂˣ) (x : MetaplecticCover G),
        mpMul c (mpCentralEmbed z) x = mpMul c x (mpCentralEmbed z)) ∧
      (∀ x : MetaplecticCover G, x.base = 1 ↔ ∃ z : ℂˣ, x = mpCentralEmbed z) := by
  refine ⟨fun _ _ hz => congrArg MetaplecticCover.phase hz, fun g => ⟨⟨g, 1⟩, rfl⟩,
    fun z x => metaplecticCover_ext (by simp [mpMul, mpCentralEmbed])
      (by simp [mpMul, mpCentralEmbed, hc.1 x.base, hc.2.1 x.base, mul_comm]),
    fun x => ⟨fun hx => ⟨x.phase, metaplecticCover_ext hx rfl⟩, ?_⟩⟩
  rintro ⟨z, rfl⟩
  rfl
/-! ### Section 4: Kudla Splitting Characters, Coboundary Trivialization, and Homomorphism -/
/-- Pair of multiplicative characters `(chiV, chiW)` of `Eˣ` valued in `ℂˣ`. -/
structure KudlaCharacterPair (E : Type*) [Field E] where
  /-- Splitting character `χ_V : Eˣ →* ℂˣ` attached to the first unitary space `V`. -/
  chiV : Eˣ →* ℂˣ
  /-- Splitting character `χ_W : Eˣ →* ℂˣ` attached to the second unitary space `W`. -/
  chiW : Eˣ →* ℂˣ
/-- Extensionality for `KudlaCharacterPair`. -/
@[scoped ext] theorem kudlaPair_ext {E : Type*} [Field E] {p q : KudlaCharacterPair E} (hV
    : p.chiV = q.chiV) (hW : p.chiW = q.chiW) : p = q :=
  congrArg₂ KudlaCharacterPair.mk hV hW
/-- Admissibility of a Kudla splitting character pair `(χ_V, χ_W)` at general ranks `n ≥ 2, m ≥ 2`:
`χ_V|_{Fˣ} = η^m` and `χ_W|_{Fˣ} = η^n` (using `zpow` on units `ℤˣ`). -/
def IsAdmissibleKudlaPair {F E : Type*} [Field F] [Field E] [Algebra F E] (eta : Fˣ →* ℤˣ) (n m : ℕ)
    (chi : KudlaCharacterPair E) : Prop :=
  2 ≤ n ∧ 2 ≤ m ∧
    (∀ a : Fˣ, chi.chiV (Units.map (algebraMap F E).toMonoidHom a) =
      quadSignToComplex (eta a ^ (m : ℤ))) ∧
    (∀ a : Fˣ, chi.chiW (Units.map (algebraMap F E).toMonoidHom a) =
      quadSignToComplex (eta a ^ (n : ℤ)))
/-- Archimedean quadratic character `η_{ℂ/ℝ}(x) = (x, -1)_ℝ = sgn(x) ∈ ℤˣ`. -/
noncomputable def realQuadChar : ℝˣ →* ℤˣ where
  toFun a := TauCeti.hilbertSymbol a (-1 : ℝˣ)
  map_one' := TauCeti.hilbertSymbol_one_left (-1 : ℝˣ)
  map_mul' a b := TauCeti.hilbertSymbol_real_mul_left a b (-1 : ℝˣ)
/-- `realQuadChar (-1) = -1`. -/
@[scoped simp] theorem realQuadChar_neg_one : realQuadChar (-1 : ℝˣ) = -1 :=
  (TauCeti.hilbertSymbol_real_eq_neg_one_iff (-1 : ℝˣ) (-1 : ℝˣ)).mpr ⟨by norm_num, by norm_num⟩
/-- Concrete archimedean instantiation 1 of `IsNormalizedTwoCocycle` at rank `(2, 3)`. -/
theorem isNormCocycle_complex23 : IsNormalizedTwoCocycle (raoCocycle
    isQuadraticStarGen_complex realQuadChar isNondegHerm_complexIdTwo.2.1
    isNondegHerm_complexIdTwo.2.2 isNondegSkew_complexPosI3.2.1
    isNondegSkew_complexPosI3.2.2) :=
  isNormTwoCocycle_raoCocycle isQuadraticStarGen_complex realQuadChar _ _ _ _
/-- Concrete archimedean instantiation 2 of `IsNormalizedTwoCocycle` at rank `(2, 2)`. -/
theorem isNormCocycle_complex22 : IsNormalizedTwoCocycle (raoCocycle
    isQuadraticStarGen_complex realQuadChar isNondegHerm_complexIdTwo.2.1
    isNondegHerm_complexIdTwo.2.2 isNondegSkew_complexPosI2.2.1
    isNondegSkew_complexPosI2.2.2) :=
  isNormTwoCocycle_raoCocycle isQuadraticStarGen_complex realQuadChar _ _ _ _
/-- Canonical unit-circle phase character `z ↦ z / ‖z‖` on `ℂˣ` (with explicit nonzero guard). -/
noncomputable def complexPhaseChar : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 ((z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ))
    (div_ne_zero z.ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)))
  map_one' := Units.ext (by simp)
  map_mul' z₁ z₂ := Units.ext (by simp [Complex.ofReal_mul, div_mul_div_comm])
/-- `complexPhaseChar (-1) = -1`. -/
@[scoped simp] theorem complexPhaseChar_neg_one : complexPhaseChar (-1 : ℂˣ) = -1 :=
  Units.ext (by simp [complexPhaseChar])
/-- Integer-weight archimedean Kudla splitting character `z ↦ (z / ‖z‖)^k` on `ℂˣ`. -/
noncomputable def complexWeightChar (k : ℤ) : ℂˣ →* ℂˣ where
  toFun z := complexPhaseChar z ^ k
  map_one' := by rw [map_one, one_zpow]
  map_mul' z₁ z₂ := by rw [map_mul, mul_zpow]
/-- On `ℝˣ`, `complexWeightChar k` restricts to `η_{ℂ/ℝ}^k`. -/
theorem complexWeightChar_real (k : ℤ) (a : ℝˣ) : complexWeightChar k (Units.map (algebraMap ℝ
    ℂ).toMonoidHom a) = quadSignToComplex (realQuadChar a ^ k) := by
  have hphase : complexPhaseChar (Units.map (algebraMap ℝ ℂ).toMonoidHom a) =
      quadSignToComplex (realQuadChar a) := by
    have ha_ne : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.ne_zero
    rw [show realQuadChar a = TauCeti.hilbertSymbol a (-1 : ℝˣ) from rfl]
    rcases lt_trichotomy (a : ℝ) 0 with ha | ha0 | ha
    · rw [(TauCeti.hilbertSymbol_real_eq_neg_one_iff a (-1 : ℝˣ)).mpr ⟨ha, by norm_num⟩,
        quadSignToComplex_neg_one]
      ext
      change ((a : ℝ) : ℂ) / ((‖((a : ℝ) : ℂ)‖ : ℝ) : ℂ) = -1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ha, Complex.ofReal_neg, div_neg,
        div_self ha_ne]
    · exact False.elim (a.ne_zero ha0)
    · rw [(TauCeti.hilbertSymbol_real_eq_one_iff a (-1 : ℝˣ)).mpr (Or.inl ha), map_one]
      ext
      change ((a : ℝ) : ℂ) / ((‖((a : ℝ) : ℂ)‖ : ℝ) : ℂ) = 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_self ha_ne]
  change complexPhaseChar (Units.map (algebraMap ℝ ℂ).toMonoidHom a) ^ k = _
  rw [hphase, map_zpow]
/-- Closed ground producer 1 for `KudlaCharacterPair`: canonical rank-`(2, 3)` pair over `ℂ`. -/
noncomputable def complexKudlaPairTwoThree : KudlaCharacterPair ℂ :=
  ⟨complexWeightChar 3, complexWeightChar 2⟩
/-- Closed ground producer 2 for `KudlaCharacterPair`: twisted rank-`(2, 3)` pair over `ℂ`. -/
noncomputable def complexTwistedPairTwoThree : KudlaCharacterPair ℂ :=
  ⟨complexWeightChar 5, complexWeightChar 4⟩
/-- Closed ground producer 3 for `KudlaCharacterPair`: canonical rank-`(2, 2)` pair over `ℂ`. -/
noncomputable def complexKudlaPairTwoTwo : KudlaCharacterPair ℂ :=
  ⟨complexWeightChar 2, complexWeightChar 4⟩
/-- Ground instantiation 1 of `IsAdmissibleKudlaPair` at rank `(2, 3)`. -/
theorem isAdmissiblePair_complex23 : IsAdmissibleKudlaPair realQuadChar 2 3
    complexKudlaPairTwoThree ∧ IsAdmissibleKudlaPair realQuadChar 2 3
    complexTwistedPairTwoThree :=
  ⟨⟨le_rfl, by norm_num, complexWeightChar_real 3, complexWeightChar_real 2⟩,
   ⟨le_rfl, by norm_num, fun a => by
      rw [show complexTwistedPairTwoThree.chiV = complexWeightChar 5 from rfl,
        complexWeightChar_real]
      exact (Int.units_eq_one_or (realQuadChar a)).elim (fun h => by simp [h])
        (fun h => h ▸ congrArg quadSignToComplex (Units.ext (by norm_num))),
    fun a => by
      rw [show complexTwistedPairTwoThree.chiW = complexWeightChar 4 from rfl,
        complexWeightChar_real]
      exact (Int.units_eq_one_or (realQuadChar a)).elim (fun h => by simp [h])
        (fun h => h ▸ congrArg quadSignToComplex (Units.ext (by norm_num)))⟩⟩
/-- Ground instantiation 2 of `IsAdmissibleKudlaPair` at rank `(2, 2)`. -/
theorem isAdmissiblePair_complex22 : IsAdmissibleKudlaPair realQuadChar 2 2
    complexKudlaPairTwoTwo :=
  ⟨le_rfl, le_rfl, complexWeightChar_real 2, fun a => by
    rw [show complexKudlaPairTwoTwo.chiW = complexWeightChar 4 from rfl, complexWeightChar_real]
    exact (Int.units_eq_one_or (realQuadChar a)).elim (fun h => by simp [h])
      (fun h => h ▸ congrArg quadSignToComplex (Units.ext (by norm_num)))⟩
section KudlaSplittingSection
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E] {d : Fˣ} {delta : Eˣ}
  {n m : ℕ} {Phi : Matrix (Fin n) (Fin n) E} {Psi : Matrix (Fin m) (Fin m) E}
/-- Kudla's determinant-weighted Hasse coboundary trivialization $\beta_{\Phi, \Psi, \chi}(g, h) \in
\mathbb{C}^\times$ (Kudla 1994, Theorem 3.1). -/
noncomputable def kudlaCoboundary (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ) (hSym : Phiᴴ
    = Phi) (hDetPhi : Phi.det ≠ 0) (hSkew : Psiᴴ = -Psi) (hDetPsi : Psi.det ≠ 0) (chi :
    KudlaCharacterPair E) (x : formUnitarySubgroup Phi × formUnitarySubgroup Psi) : ℂˣ :=
  chi.chiV (hilbertSection delta (unitaryDetHom hDetPhi x.1)) *
    chi.chiW (hilbertSection delta (unitaryDetHom hDetPsi x.2)) *
    quadSignToComplex (eta (hilbertTensorRatio hgen n m (unitaryDetHom hDetPhi x.1)
      (unitaryDetHom hDetPsi x.2)) * dualPairHasseSign hgen eta hSym hDetPhi hSkew hDetPsi ^
      (bruhatDefectRank ((dualPairTensorHom Phi Psi x).1 :
        Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ))
/-- Universal coboundary discrepancy formula for arbitrary character pairs `chi`: isolates the exact
`Fˣ`-restriction obstruction. -/
theorem kudlaCoboundary_discrepancy (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ) (hSym :
    Phiᴴ = Phi) (hDetPhi : Phi.det ≠ 0) (hSkew : Psiᴴ = -Psi) (hDetPsi : Psi.det ≠ 0) (chi :
    KudlaCharacterPair E) (x₁ x₂ : formUnitarySubgroup Phi × formUnitarySubgroup Psi) :
    kudlaCoboundary hgen eta hSym hDetPhi hSkew hDetPsi chi (x₁ * x₂) * (kudlaCoboundary hgen eta
    hSym hDetPhi hSkew hDetPsi chi x₁)⁻¹ * (kudlaCoboundary hgen eta hSym hDetPhi hSkew hDetPsi chi
    x₂)⁻¹ = raoCocycle hgen eta hSym hDetPhi hSkew hDetPsi (dualPairTensorHom Phi Psi x₁)
    (dualPairTensorHom Phi Psi x₂) * (chi.chiV (Units.map (algebraMap F E).toMonoidHom
    (hilbertCocycleBase hgen (unitaryDetHom hDetPhi x₁.1) (unitaryDetHom hDetPhi x₂.1))) *
    (quadSignToComplex (eta (hilbertCocycleBase hgen (unitaryDetHom hDetPhi x₁.1) (unitaryDetHom
    hDetPhi x₂.1)) ^ (m : ℤ)))⁻¹) * (chi.chiW (Units.map (algebraMap F E).toMonoidHom
    (hilbertCocycleBase hgen (unitaryDetHom hDetPsi x₁.2) (unitaryDetHom hDetPsi x₂.2))) *
    (quadSignToComplex (eta (hilbertCocycleBase hgen (unitaryDetHom hDetPsi x₁.2) (unitaryDetHom
    hDetPsi x₂.2)) ^ (n : ℤ)))⁻¹) := by
  set aU := hilbertCocycleBase hgen (unitaryDetHom hDetPhi x₁.1) (unitaryDetHom hDetPhi x₂.1)
  set aV := hilbertCocycleBase hgen (unitaryDetHom hDetPsi x₁.2) (unitaryDetHom hDetPsi x₂.2)
  set u₁ := unitaryDetHom hDetPhi x₁.1
  set u₂ := unitaryDetHom hDetPhi x₂.1
  set v₁ := unitaryDetHom hDetPsi x₁.2
  set v₂ := unitaryDetHom hDetPsi x₂.2
  have hchiV : chi.chiV (hilbertSection delta (u₁ * u₂)) *
      (chi.chiV (hilbertSection delta u₁))⁻¹ * (chi.chiV (hilbertSection delta u₂))⁻¹ =
      chi.chiV (Units.map (algebraMap F E).toMonoidHom aU) := by
    rw [map_hilbertCocycleBase, map_mul, map_mul, map_inv, map_inv]
  have hchiW : chi.chiW (hilbertSection delta (v₁ * v₂)) *
      (chi.chiW (hilbertSection delta v₁))⁻¹ * (chi.chiW (hilbertSection delta v₂))⁻¹ =
      chi.chiW (Units.map (algebraMap F E).toMonoidHom aV) := by
    rw [map_hilbertCocycleBase, map_mul, map_mul, map_inv, map_inv]
  have hcoc_eta :
      quadSignToComplex (eta (hilbertCocycleBase hgen
        (unitaryDetHom (det_kronecker_ne_zero hDetPhi hDetPsi) (dualPairTensorHom Phi Psi x₁))
        (unitaryDetHom (det_kronecker_ne_zero hDetPhi hDetPsi) (dualPairTensorHom Phi Psi x₂)))) =
        quadSignToComplex (eta (hilbertTensorRatio hgen n m (u₁ * u₂) (v₁ * v₂))) *
          (quadSignToComplex (eta (hilbertTensorRatio hgen n m u₁ v₁)))⁻¹ *
          (quadSignToComplex (eta (hilbertTensorRatio hgen n m u₂ v₂)))⁻¹ *
          quadSignToComplex (eta aU ^ (m : ℤ)) * quadSignToComplex (eta aV ^ (n : ℤ)) := by
    rw [unitaryDet_dualPairTensor hDetPhi hDetPsi x₁.1 x₁.2,
      unitaryDet_dualPairTensor hDetPhi hDetPsi x₂.1 x₂.2,
      hilbertCocycle_tensor hgen n m u₁ u₂ v₁ v₂]
    simp only [aU, aV, u₁, u₂, v₁, v₂, map_mul, map_inv, map_pow, zpow_natCast]
  set eps := dualPairHasseSign hgen eta hSym hDetPhi hSkew hDetPsi
  set r1 : ℤ := (bruhatDefectRank ((dualPairTensorHom Phi Psi x₁).1 :
    Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ)
  set r2 : ℤ := (bruhatDefectRank ((dualPairTensorHom Phi Psi x₂).1 :
    Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ)
  set r12 : ℤ := (bruhatDefectRank
    (((dualPairTensorHom Phi Psi x₁ * dualPairTensorHom Phi Psi x₂)).1 :
      Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ)
  have heps : quadSignToComplex (eps ^ (r12 - r1 - r2)) =
      quadSignToComplex (eps ^ r12) * (quadSignToComplex (eps ^ r1))⁻¹ *
        (quadSignToComplex (eps ^ r2))⁻¹ := by
    rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add, zpow_add, zpow_neg, zpow_neg,
      map_mul, map_mul, map_inv, map_inv]
  dsimp only [kudlaCoboundary, raoCocycle]
  rw [Prod.fst_mul, Prod.snd_mul, map_mul (unitaryDetHom hDetPhi), map_mul (unitaryDetHom hDetPsi),
    map_mul (dualPairTensorHom Phi Psi)]
  change chi.chiV (hilbertSection delta (u₁ * u₂)) *
        chi.chiW (hilbertSection delta (v₁ * v₂)) *
        quadSignToComplex (eta (hilbertTensorRatio hgen n m (u₁ * u₂) (v₁ * v₂)) * eps ^ r12) *
      (chi.chiV (hilbertSection delta u₁) * chi.chiW (hilbertSection delta v₁) *
        quadSignToComplex (eta (hilbertTensorRatio hgen n m u₁ v₁) * eps ^ r1))⁻¹ *
      (chi.chiV (hilbertSection delta u₂) * chi.chiW (hilbertSection delta v₂) *
        quadSignToComplex (eta (hilbertTensorRatio hgen n m u₂ v₂) * eps ^ r2))⁻¹ = _
  rw [map_mul quadSignToComplex, map_mul quadSignToComplex, map_mul quadSignToComplex,
    map_mul quadSignToComplex, hcoc_eta, heps, ← hchiV, ← hchiW]
  ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv]
  field_simp [(quadSignToComplex (eta aU ^ (m : ℤ))).ne_zero,
    (quadSignToComplex (eta aV ^ (n : ℤ))).ne_zero]
/-- **Kudla's Metaplectic Coboundary Theorem (Kudla 1994, Theorem 3.1)**: for any admissible
character pair `(χ_V, χ_W)` at general rank `n ≥ 2, m ≥ 2`, `kudlaCoboundary` trivializes
`raoCocycle`. -/
theorem kudlaCoboundary_triv_rao (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ)
    (hPhi : IsNondegenHermitianForm Phi) (hPsi : IsNondegenSkewHermitianForm Psi) {chi :
    KudlaCharacterPair E} (hchi : IsAdmissibleKudlaPair eta n m chi) (x₁ x₂ : formUnitarySubgroup
    Phi × formUnitarySubgroup Psi) : kudlaCoboundary hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2
    chi (x₁ * x₂) * (kudlaCoboundary hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x₁)⁻¹ *
    (kudlaCoboundary hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x₂)⁻¹ = raoCocycle hgen eta
    hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 (dualPairTensorHom Phi Psi x₁) (dualPairTensorHom Phi Psi
    x₂) := by
  rw [kudlaCoboundary_discrepancy hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x₁ x₂,
    hchi.2.2.1, hchi.2.2.2, mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
/-- **Kudla's Canonical Local Metaplectic Splitting** $s_{\Phi, \Psi, \chi} \colon \mathrm{U}(\Phi)
\times \mathrm{U}(\Psi) \to \mathrm{Mp}(\Phi \otimes_E \Psi)$. -/
noncomputable def kudlaSplitting (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ) (hSym : Phiᴴ =
    Phi) (hDetPhi : Phi.det ≠ 0) (hSkew : Psiᴴ = -Psi) (hDetPsi : Psi.det ≠ 0) (chi :
    KudlaCharacterPair E) (x : formUnitarySubgroup Phi × formUnitarySubgroup Psi) : MetaplecticCover
    (formUnitarySubgroup (Phi ⊗ₖ Psi)) :=
  ⟨dualPairTensorHom Phi Psi x, kudlaCoboundary hgen eta hSym hDetPhi hSkew hDetPsi chi x⟩
/-- `kudlaSplitting` lifts `dualPairTensorHom`. -/
@[scoped simp] theorem kudlaSplitting_base (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ)
    (hSym : Phiᴴ = Phi) (hDetPhi : Phi.det ≠ 0) (hSkew : Psiᴴ = -Psi) (hDetPsi : Psi.det ≠ 0) (chi :
    KudlaCharacterPair E) (x : formUnitarySubgroup Phi × formUnitarySubgroup Psi) : (kudlaSplitting
    hgen eta hSym hDetPhi hSkew hDetPsi chi x).base = dualPairTensorHom Phi Psi x := rfl
/-- `kudlaSplitting` preserves the identity element. -/
@[scoped simp] theorem kudlaSplitting_one (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ) (hSym
    : Phiᴴ = Phi) (hDetPhi : Phi.det ≠ 0) (hSkew : Psiᴴ = -Psi) (hDetPsi : Psi.det ≠ 0) (chi :
    KudlaCharacterPair E) : kudlaSplitting hgen eta hSym hDetPhi hSkew hDetPsi chi 1 = mpOne :=
  metaplecticCover_ext (map_one (dualPairTensorHom Phi Psi))
    (by simp [kudlaSplitting, kudlaCoboundary, mpOne])
/-- **Kudla's Splitting Homomorphism Theorem (Kudla 1994, Theorem 3.1)**: for any admissible pair
`chi` at rank `n ≥ 2, m ≥ 2`, `kudlaSplitting` is a group homomorphism into `Mp`. -/
theorem kudlaSplitting_mul (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ) (hPhi :
    IsNondegenHermitianForm Phi) (hPsi : IsNondegenSkewHermitianForm Psi) {chi : KudlaCharacterPair
    E} (hchi : IsAdmissibleKudlaPair eta n m chi) (x₁ x₂ : formUnitarySubgroup Phi ×
    formUnitarySubgroup Psi) : mpMul (raoCocycle hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2)
    (kudlaSplitting hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x₁) (kudlaSplitting hgen eta
    hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x₂) = kudlaSplitting hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1
    hPsi.2.2 chi (x₁ * x₂) := by
  refine metaplecticCover_ext (map_mul (dualPairTensorHom Phi Psi) x₁ x₂).symm ?_
  dsimp only [mpMul, kudlaSplitting]
  rw [← kudlaCoboundary_triv_rao hgen eta hPhi hPsi hchi x₁ x₂]
  ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp [(kudlaCoboundary hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x₁).ne_zero,
    (kudlaCoboundary hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x₂).ne_zero]
end KudlaSplittingSection
/-- Closed ground producer 1 for `MetaplecticCover`: rank-`(2, 3)` central lift of `(-I₂, I₃)`. -/
noncomputable def complexMpCentralNegTwoThree : MetaplecticCover (formUnitarySubgroup ((1 : Matrix
    (Fin 2) (Fin 2) ℂ) ⊗ₖ (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)))) :=
  kudlaSplitting isQuadraticStarGen_complex realQuadChar isNondegHerm_complexIdTwo.2.1
    isNondegHerm_complexIdTwo.2.2 isNondegSkew_complexPosI3.2.1
    isNondegSkew_complexPosI3.2.2 complexKudlaPairTwoThree
    (unitaryScalarHom _ (normOneNegOne ℂ), 1)
/-- Closed ground producer 2 for `MetaplecticCover`: rank-`(2, 2)` central lift of `(I₂, -I₂)`. -/
noncomputable def complexMpCentralNegTwoTwo : MetaplecticCover (formUnitarySubgroup ((1 : Matrix
    (Fin 2) (Fin 2) ℂ) ⊗ₖ (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))) :=
  kudlaSplitting isQuadraticStarGen_complex realQuadChar isNondegHerm_complexIdTwo.2.1
    isNondegHerm_complexIdTwo.2.2 isNondegSkew_complexPosI2.2.1
    isNondegSkew_complexPosI2.2.2 complexKudlaPairTwoTwo
    (1, unitaryScalarHom _ (normOneNegOne ℂ))
/-- Both archimedean `MetaplecticCover` ground lifts square to `mpOne` in `Mp`. -/
theorem complexMpNeg_sq_eq_mpOne : mpMul (raoCocycle isQuadraticStarGen_complex realQuadChar
    isNondegHerm_complexIdTwo.2.1 isNondegHerm_complexIdTwo.2.2
    isNondegSkew_complexPosI3.2.1
    isNondegSkew_complexPosI3.2.2) complexMpCentralNegTwoThree
    complexMpCentralNegTwoThree = mpOne ∧ mpMul (raoCocycle isQuadraticStarGen_complex realQuadChar
    isNondegHerm_complexIdTwo.2.1 isNondegHerm_complexIdTwo.2.2
    isNondegSkew_complexPosI2.2.1 isNondegSkew_complexPosI2.2.2)
    complexMpCentralNegTwoTwo complexMpCentralNegTwoTwo = mpOne := by
  have hneg_sq : normOneNegOne ℂ * normOneNegOne ℂ = 1 :=
    Subtype.ext (Units.ext (by simp [normOneNegOne]))
  refine ⟨?_, ?_⟩
  · dsimp only [complexMpCentralNegTwoThree]
    rw [kudlaSplitting_mul isQuadraticStarGen_complex realQuadChar
      isNondegHerm_complexIdTwo isNondegSkew_complexPosI3
      isAdmissiblePair_complex23.1,
      show ((unitaryScalarHom _ (normOneNegOne ℂ), (1 : formUnitarySubgroup _)) *
        (unitaryScalarHom _ (normOneNegOne ℂ), 1)) = 1 from
        Prod.ext (by simp [← map_mul, hneg_sq]) (by simp),
      kudlaSplitting_one]
  · dsimp only [complexMpCentralNegTwoTwo]
    rw [kudlaSplitting_mul isQuadraticStarGen_complex realQuadChar
      isNondegHerm_complexIdTwo isNondegSkew_complexPosI2
      isAdmissiblePair_complex22,
      show (((1 : formUnitarySubgroup _), unitaryScalarHom _ (normOneNegOne ℂ)) *
        (1, unitaryScalarHom _ (normOneNegOne ℂ))) = 1 from
        Prod.ext (by simp) (by simp [← map_mul, hneg_sq]),
      kudlaSplitting_one]
/-! ### Section 5: Character-Twist Equivariance, Scalar Center Evaluation, and Swap Symmetry -/
/-- Predicate for a multiplicative character `μ : Eˣ →* ℂˣ` trivial on `Fˣ`. -/
def IsBaseTrivialChar (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] (mu : Eˣ →* ℂˣ) :
    Prop := ∀ a : Fˣ, mu (Units.map (algebraMap F E).toMonoidHom a) = 1
/-- Ground instantiation 1 of `IsBaseTrivialChar`: `complexWeightChar 2` is trivial on `ℝˣ`. -/
theorem isBaseTriv_complexSqPhase : IsBaseTrivialChar ℝ (complexWeightChar 2) := fun a => by
  rw [complexWeightChar_real 2 a]
  exact (Int.units_eq_one_or (realQuadChar a)).elim (fun h => by simp [h]) (fun h => by simp [h])
/-- Ground instantiation 2 of `IsBaseTrivialChar`: `complexWeightChar 4` is trivial on `ℝˣ`. -/
theorem isBaseTriv_complexFourth : IsBaseTrivialChar ℝ (complexWeightChar 4) :=
  fun a => by
    rw [complexWeightChar_real 4 a]
    rcases Int.units_eq_one_or (realQuadChar a) with h | h
    · simp [h]
    · rw [h, show (-1 : ℤˣ) ^ (4 : ℤ) = 1 from Units.ext (by norm_num), map_one]
/-- Twists a `KudlaCharacterPair` by `(mu₁, mu₂)`. -/
def twistKudlaPair {E : Type*} [Field E] (chi : KudlaCharacterPair E) (mu₁ mu₂ : Eˣ →* ℂˣ) :
    KudlaCharacterPair E := ⟨chi.chiV * mu₁, chi.chiW * mu₂⟩
/-- Twisting an admissible Kudla character pair by base-trivial characters preserves
`IsAdmissibleKudlaPair`. -/
theorem isAdmissibleKudlaPair_twist {F E : Type*} [Field F] [Field E] [Algebra F E] {eta : Fˣ →* ℤˣ}
    {n m : ℕ} {chi : KudlaCharacterPair E} (hchi : IsAdmissibleKudlaPair eta n m chi) {mu₁ mu₂ : Eˣ
    →* ℂˣ} (hmu₁ : IsBaseTrivialChar F mu₁) (hmu₂ : IsBaseTrivialChar F mu₂) : IsAdmissibleKudlaPair
    eta n m (twistKudlaPair chi mu₁ mu₂) :=
  ⟨hchi.1, hchi.2.1,
    fun a => by rw [show (twistKudlaPair chi mu₁ mu₂).chiV = chi.chiV * mu₁ from rfl,
      MonoidHom.mul_apply, hchi.2.2.1 a, hmu₁ a, mul_one],
    fun a => by rw [show (twistKudlaPair chi mu₁ mu₂).chiW = chi.chiW * mu₂ from rfl,
      MonoidHom.mul_apply, hchi.2.2.2 a, hmu₂ a, mul_one]⟩
/-- Swaps the two factors of a `KudlaCharacterPair`. -/
def swapKudlaPair {E : Type*} [Field E] (chi : KudlaCharacterPair E) : KudlaCharacterPair E :=
  ⟨chi.chiW, chi.chiV⟩
/-- `IsAdmissibleKudlaPair` is symmetric under swapping `(n, m)` and `swapKudlaPair`. -/
theorem isAdmissiblePair_swap_iff {F E : Type*} [Field F] [Field E] [Algebra F E] (eta : Fˣ →*
    ℤˣ) (n m : ℕ) (chi : KudlaCharacterPair E) : IsAdmissibleKudlaPair eta m n (swapKudlaPair chi) ↔
    IsAdmissibleKudlaPair eta n m chi :=
  ⟨fun h => ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩, fun h => ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩⟩
section EquivarianceAndSymmetry
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E] {d : Fˣ} {delta : Eˣ}
  {n m : ℕ} {Phi : Matrix (Fin n) (Fin n) E} {Psi : Matrix (Fin m) (Fin m) E}
/-- Hilbert-90 descended character `μ̃ : E¹ →* ℂˣ` (`μ̃(z / z̄) = μ(z)`, HKS 1996, eq. (1.13)). -/
noncomputable def descendNormOneChar (hgen : IsQuadraticStarGen d delta) {mu : Eˣ →* ℂˣ} (hmu :
    IsBaseTrivialChar F mu) : normOneSubgroup E →* ℂˣ where
  toFun u := mu (hilbertSection delta u)
  map_one' := by simp
  map_mul' u₁ u₂ := by
    have hcoc : hilbertSection delta (u₁ * u₂) =
        Units.map (algebraMap F E).toMonoidHom (hilbertCocycleBase hgen u₁ u₂) *
          hilbertSection delta u₁ * hilbertSection delta u₂ := by
      rw [map_hilbertCocycleBase]
      ext
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp [(hilbertSection delta u₁).ne_zero, (hilbertSection delta u₂).ne_zero]
    rw [hcoc, map_mul, map_mul, hmu (hilbertCocycleBase hgen u₁ u₂), one_mul]
/-- Defining Hilbert-90 descent property `μ̃(z / z̄) = μ(z)` for all `z ∈ Eˣ`. -/
theorem descendNormOne_hilbertRatio (hgen : IsQuadraticStarGen d delta) {mu : Eˣ →* ℂˣ} (hmu
    : IsBaseTrivialChar F mu) (z : Eˣ) : descendNormOneChar hgen hmu (hilbertRatioHom E z) = mu z :=
    by
  let w := z * (hilbertSection delta (hilbertRatioHom E z))⁻¹
  have hw_star : star (w : E) = (w : E) := by
    rw [← hilbertRatioHom_eq_one_iff]
    simp [w, map_mul, map_inv, hilbertRatio_hilbertSection hgen.2.2.1]
  conv_rhs =>
    rw [show z = Units.map (algebraMap F E).toMonoidHom (starFixedToBaseUnit hgen w hw_star) *
      hilbertSection delta (hilbertRatioHom E z) by
        rw [map_starFixedToBaseUnit]
        simp [w, mul_assoc],
      map_mul, hmu (starFixedToBaseUnit hgen w hw_star), one_mul]
  rfl
/-- **Kudla's Character-Twist Equivariance Formula (Kudla 1994, Corollary 4.4, HKS 1996, §1)**:
twisting `(χ_V, χ_W) ↦ (χ_V μ₁, χ_W μ₂)` multiplies `kudlaSplitting` centrally by `μ̃₁(det_E g) *
μ̃₂(det_E h)`. -/
theorem kudlaSplitting_twist_ratio (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ) (hSym : Phiᴴ
    = Phi) (hDetPhi : Phi.det ≠ 0) (hSkew : Psiᴴ = -Psi) (hDetPsi : Psi.det ≠ 0) (chi :
    KudlaCharacterPair E) {mu₁ mu₂ : Eˣ →* ℂˣ} (hmu₁ : IsBaseTrivialChar F mu₁) (hmu₂ :
    IsBaseTrivialChar F mu₂) (x : formUnitarySubgroup Phi × formUnitarySubgroup Psi) : mpMul
    (raoCocycle hgen eta hSym hDetPhi hSkew hDetPsi) (kudlaSplitting hgen eta hSym hDetPhi hSkew
    hDetPsi (twistKudlaPair chi mu₁ mu₂) x) (mpInv (raoCocycle hgen eta hSym hDetPhi hSkew hDetPsi)
    (kudlaSplitting hgen eta hSym hDetPhi hSkew hDetPsi chi x)) = mpCentralEmbed (descendNormOneChar
    hgen hmu₁ (unitaryDetHom hDetPhi x.1) * descendNormOneChar hgen hmu₂ (unitaryDetHom hDetPsi
    x.2)) := by
  set c := raoCocycle hgen eta hSym hDetPhi hSkew hDetPsi
  set gT := dualPairTensorHom Phi Psi x
  refine metaplecticCover_ext (mul_inv_cancel gT) ?_
  dsimp only [mpMul, mpInv, mpCentralEmbed, kudlaSplitting, kudlaCoboundary, twistKudlaPair,
    descendNormOneChar]
  simp only [MonoidHom.mul_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv]
  field_simp [(chi.chiV (hilbertSection delta (unitaryDetHom hDetPhi x.1))).ne_zero,
    (chi.chiW (hilbertSection delta (unitaryDetHom hDetPsi x.2))).ne_zero,
    (quadSignToComplex
      (eta (hilbertTensorRatio hgen n m (unitaryDetHom hDetPhi x.1) (unitaryDetHom hDetPsi x.2)) *
        dualPairHasseSign hgen eta hSym hDetPhi hSkew hDetPsi ^
          (bruhatDefectRank (gT.1 : Matrix (Fin n × Fin m) (Fin n × Fin m) E) : ℤ))).ne_zero,
    (c gT gT⁻¹).ne_zero]
/-- Scalar-center evaluation of Kudla's twist equivariance on `(u I_n, v I_m)` in `Z(U(V)) ×
Z(U(W))` for arbitrary ranks `n, m : ℕ`: evaluates to `μ̃₁(u)^n * μ̃₂(v)^m`. -/
theorem kudlaSplitting_twist_center (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ)
    (hSym : Phiᴴ = Phi) (hDetPhi : Phi.det ≠ 0) (hSkew : Psiᴴ = -Psi) (hDetPsi : Psi.det ≠ 0) (chi :
    KudlaCharacterPair E) {mu₁ mu₂ : Eˣ →* ℂˣ} (hmu₁ : IsBaseTrivialChar F mu₁) (hmu₂ :
    IsBaseTrivialChar F mu₂) (u v : normOneSubgroup E) : mpMul (raoCocycle hgen eta hSym hDetPhi
    hSkew hDetPsi) (kudlaSplitting hgen eta hSym hDetPhi hSkew hDetPsi (twistKudlaPair chi mu₁ mu₂)
    (unitaryScalarHom Phi u, unitaryScalarHom Psi v)) (mpInv (raoCocycle hgen eta hSym hDetPhi hSkew
    hDetPsi) (kudlaSplitting hgen eta hSym hDetPhi hSkew hDetPsi chi (unitaryScalarHom Phi u,
    unitaryScalarHom Psi v))) = mpCentralEmbed (descendNormOneChar hgen hmu₁ u ^ n *
    descendNormOneChar hgen hmu₂ v ^ m) := by
  rw [kudlaSplitting_twist_ratio hgen eta hSym hDetPhi hSkew hDetPsi chi hmu₁ hmu₂,
    unitaryDet_unitaryScalarHom hDetPhi u, unitaryDet_unitaryScalarHom hDetPsi v,
    map_pow, map_pow]
/-- Transport of unitary elements along `formUnitary_smul_unit`. -/
def rescaledUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Eˣ) {Theta : Matrix ι ι E} (g :
    formUnitarySubgroup Theta) : formUnitarySubgroup ((c : E) • Theta) :=
  ⟨g.1, by rw [formUnitary_smul_unit c Theta]
           exact g.2⟩
/-- **Swap Symmetry of `kudlaCoboundary`**: exchanging `(V, Phi, χ_V)` and `(W, Psi, χ_W)` via
`(delta⁻¹ • Psi, delta • Phi)` preserves `kudlaCoboundary` identically. -/
theorem kudlaCoboundary_swap_eq (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ) (hSym : Phiᴴ =
    Phi) (hDetPhi : Phi.det ≠ 0) (hSkew : Psiᴴ = -Psi) (hDetPsi : Psi.det ≠ 0) {hSymPsi' :
    ((↑delta⁻¹ : E) • Psi)ᴴ = (↑delta⁻¹ : E) • Psi} {hDetPsi' : ((↑delta⁻¹ : E) • Psi).det ≠ 0}
    {hSkewPhi' : ((delta : E) • Phi)ᴴ = -((delta : E) • Phi)} {hDetPhi' : ((delta : E) • Phi).det ≠
    0} (chi : KudlaCharacterPair E) (g : formUnitarySubgroup Phi) (h : formUnitarySubgroup Psi) :
    kudlaCoboundary hgen eta hSymPsi' hDetPsi' hSkewPhi' hDetPhi' (swapKudlaPair chi)
    (rescaledUnitary delta⁻¹ h, rescaledUnitary delta g) = kudlaCoboundary hgen eta hSym hDetPhi
    hSkew hDetPsi chi (g, h) := by
  have hdet_g : unitaryDetHom hDetPhi' (rescaledUnitary delta g) = unitaryDetHom hDetPhi g := rfl
  have hdet_h : unitaryDetHom hDetPsi' (rescaledUnitary delta⁻¹ h) = unitaryDetHom hDetPsi h := rfl
  have hdisc_swap : skewGramDisc hgen hSkewPhi' hDetPhi' = hermGramDisc hgen hSym hDetPhi := by
    apply Units.map_injective (f := (algebraMap F E).toMonoidHom) (algebraMap F E).injective
    rw [skewGramDisc, hermGramDisc, hermGramDisc, map_mul, map_mul, map_starFixedToBaseUnit,
      map_starFixedToBaseUnit]
    ext
    simp only [Units.val_mul, Units.val_mk0]
    rw [show (↑delta⁻¹ : E) • ((delta : E) • Phi) = Phi by rw [smul_smul, Units.inv_mul, one_smul]]
  have hhasse : dualPairHasseSign hgen eta hSymPsi' hDetPsi' hSkewPhi' hDetPhi' =
      dualPairHasseSign hgen eta hSym hDetPhi hSkew hDetPsi := by
    rw [dualPairHasseSign, dualPairHasseSign, hdisc_swap]
    exact mul_comm (eta (hermGramDisc hgen hSymPsi' hDetPsi'))
      (eta (hermGramDisc hgen hSym hDetPhi))
  have hratio :
      hilbertTensorRatio hgen m n (unitaryDetHom hDetPsi h) (unitaryDetHom hDetPhi g) =
        hilbertTensorRatio hgen n m (unitaryDetHom hDetPhi g) (unitaryDetHom hDetPsi h) := by
    apply Units.map_injective (f := (algebraMap F E).toMonoidHom) (algebraMap F E).injective
    simp only [map_hilbertTensorRatio, mul_comm (unitaryDetHom hDetPsi h ^ n)]
    ext
    simp only [Units.val_mul]
    ring
  dsimp only [kudlaCoboundary, swapKudlaPair]
  rw [hdet_g, hdet_h, hhasse, hratio]
  simp only [coe_dualPairTensorHom, rescaledUnitary]
  rw [show ((h.1 : Matrix (Fin m) (Fin m) E) ⊗ₖ (g.1 : Matrix (Fin n) (Fin n) E)) =
    ((g.1 : Matrix (Fin n) (Fin n) E) ⊗ₖ (h.1 : Matrix (Fin m) (Fin m) E)).reindex
      (Equiv.prodComm (Fin n) (Fin m)) (Equiv.prodComm (Fin n) (Fin m)) by
        ext ⟨k, i⟩ ⟨l, j⟩
        simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, mul_comm],
    bruhatDefectRank_reindex]
  ext
  simp only [Units.val_mul]
  ring
end EquivarianceAndSymmetry
/-! ### Section 6: Sharpness, Parity Obstructions, and Non-Triviality of `c_Rao` -/
/-- First-coordinate unitary embedding `u ↦ diag(u, 1, …, 1) ∈ U(diag(w))` for rank `n`. -/
def firstCoordDiagHom {E : Type*} [Field E] [StarRing E] {n : ℕ} (w : Fin n → E) : normOneSubgroup E
    →* formUnitarySubgroup (Matrix.diagonal w) where
  toFun u := ⟨{
      val := Matrix.diagonal fun i => if i.1 = 0 then ((u : Eˣ) : E) else 1
      inv := Matrix.diagonal fun i => if i.1 = 0 then (↑(u : Eˣ)⁻¹ : E) else 1
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg Matrix.diagonal (funext fun i => by
          by_cases hi : i.1 = 0
          · simp [hi]
          · simp [hi])
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg Matrix.diagonal (funext fun i => by
          by_cases hi : i.1 = 0
          · simp [hi]
          · simp [hi]) }, by
    change (Matrix.diagonal fun i => if i.1 = 0 then ((u : Eˣ) : E) else 1)ᴴ * Matrix.diagonal w *
      (Matrix.diagonal fun i => if i.1 = 0 then ((u : Eˣ) : E) else 1) = Matrix.diagonal w
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte, Pi.star_apply]
      rw [show star ((u : Eˣ) : E) * w i * ((u : Eˣ) : E) =
        (((u : Eˣ) : E) * star ((u : Eˣ) : E)) * w i by ring, u.2, one_mul]
    · simp [hi]⟩
  map_one' := Subtype.ext (Units.ext (by simp))
  map_mul' u₁ u₂ := Subtype.ext (Units.ext (by
    change Matrix.diagonal (fun i : Fin n => if i.1 = 0 then
      (((u₁ * u₂ : normOneSubgroup E) : Eˣ) : E) else 1) =
      (Matrix.diagonal fun i : Fin n => if i.1 = 0 then ((u₁ : Eˣ) : E) else 1) *
      Matrix.diagonal fun i : Fin n => if i.1 = 0 then ((u₂ : Eˣ) : E) else 1
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => by
      by_cases hi : i.1 = 0
      · simp [hi]
      · simp [hi])))
/-- For every `n ≥ 2` and `u ∈ normOneSubgroup E`, `firstCoordDiagHom w u` has determinant `u`. -/
theorem unitaryDet_firstCoordDiag {E : Type*} [Field E] [StarRing E] {n : ℕ} (hn : 2 ≤ n) {w :
    Fin n → E} (hDet : (Matrix.diagonal w).det ≠ 0) (u : normOneSubgroup E) : unitaryDetHom hDet
    (firstCoordDiagHom w u) = u := by
  refine Subtype.ext (Units.ext ?_)
  simp only [unitaryDetHom, firstCoordDiagHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_diagonal]
  let i0 : Fin n := ⟨0, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
    show (if i0.1 = 0 then ((u : Eˣ) : E) else 1) = ((u : Eˣ) : E) by simp [i0],
    Finset.prod_eq_one fun j hj => by
      have hj0 : j.1 ≠ 0 := fun hval => (Finset.mem_erase.mp hj).1 (Fin.ext hval)
      simp [hj0], mul_one]
/-- **Sharpness Theorem (i-a) — General-Rank Parity Obstruction**: on any diagonal Hermitian space
of rank `n ≥ 2` paired with any non-degenerate skew-Hermitian space of rank `m ≥ 2`, if `χ_V(d) ≠
η(d)^m`, then `kudlaSplitting` fails to be a homomorphism into `Mp`. -/
theorem not_splitting_of_parity_ne {F E : Type*} [Field F] [Field E] [Algebra F E]
    [StarRing E] {d : Fˣ} {delta : Eˣ} (hgen : IsQuadraticStarGen d delta) (eta : Fˣ →* ℤˣ) {n m :
    ℕ} {w : Fin n → E} (hPhi : IsNondegenHermitianForm (Matrix.diagonal w)) {Psi : Matrix (Fin m)
    (Fin m) E} (hPsi : IsNondegenSkewHermitianForm Psi) (chi : KudlaCharacterPair E) (hbad :
    chi.chiV (Units.map (algebraMap F E).toMonoidHom d) ≠ quadSignToComplex (eta d ^ (m : ℤ))) : ¬(∀
    x₁ x₂ : formUnitarySubgroup (Matrix.diagonal w) × formUnitarySubgroup Psi, mpMul (raoCocycle
    hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2) (kudlaSplitting hgen eta hPhi.2.1 hPhi.2.2
    hPsi.2.1 hPsi.2.2 chi x₁) (kudlaSplitting hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x₂) =
    kudlaSplitting hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi (x₁ * x₂)) := by
  intro hhom
  let x : formUnitarySubgroup (Matrix.diagonal w) × formUnitarySubgroup Psi :=
    (firstCoordDiagHom w (normOneNegOne E), 1)
  have hph := congrArg MetaplecticCover.phase (hhom x x)
  dsimp only [mpMul, kudlaSplitting] at hph
  have hcob : kudlaCoboundary hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi (x * x) *
      (kudlaCoboundary hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x)⁻¹ *
      (kudlaCoboundary hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x)⁻¹ =
      raoCocycle hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2
        (dualPairTensorHom (Matrix.diagonal w) Psi x)
        (dualPairTensorHom (Matrix.diagonal w) Psi x) := by
    rw [← hph]
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp [(kudlaCoboundary hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x).ne_zero]
  have hdisc :=
    kudlaCoboundary_discrepancy hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 chi x x
  rw [hcob, unitaryDet_firstCoordDiag hPhi.1 hPhi.2.2 (normOneNegOne E),
    show unitaryDetHom hPsi.2.2 x.2 = 1 from map_one (unitaryDetHom hPsi.2.2),
    hilbertCocycle_neg_one_self hgen, hilbertCocycleBase_one_left hgen] at hdisc
  simp only [map_one, one_zpow, inv_one, mul_one] at hdisc
  have hratio_one : chi.chiV (Units.map (algebraMap F E).toMonoidHom d⁻¹) *
      (quadSignToComplex (eta d⁻¹ ^ (m : ℤ)))⁻¹ = 1 :=
    mul_left_cancel (a := raoCocycle hgen eta hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2
      (dualPairTensorHom (Matrix.diagonal w) Psi x)
      (dualPairTensorHom (Matrix.diagonal w) Psi x)) (by rw [mul_one, ← hdisc])
  rw [map_inv, map_inv, map_inv, inv_zpow, map_inv, inv_inv] at hratio_one
  exact hbad (inv_mul_eq_one.mp hratio_one)
/-- **Sharpness Theorem (i-b) — Concrete Parity Failure at Rank `(2, 2)`**: the parity-mismatched
pair `(complexWeightChar 1, complexWeightChar 2)` fails to give a homomorphism into `Mp`. -/
theorem parity_obstr_complex22 : ∃ (hPhi : IsNondegenHermitianForm (Matrix.diagonal (1 :
    Fin 2 → ℂ))), ¬(∀ x₁ x₂ : formUnitarySubgroup (Matrix.diagonal (1 : Fin 2 → ℂ)) ×
    formUnitarySubgroup (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)), mpMul (raoCocycle
    isQuadraticStarGen_complex realQuadChar hPhi.2.1 hPhi.2.2
    isNondegSkew_complexPosI2.2.1 isNondegSkew_complexPosI2.2.2)
    (kudlaSplitting isQuadraticStarGen_complex realQuadChar hPhi.2.1 hPhi.2.2
    isNondegSkew_complexPosI2.2.1 isNondegSkew_complexPosI2.2.2
    ⟨complexWeightChar 1, complexWeightChar 2⟩ x₁) (kudlaSplitting isQuadraticStarGen_complex
    realQuadChar hPhi.2.1 hPhi.2.2 isNondegSkew_complexPosI2.2.1
    isNondegSkew_complexPosI2.2.2 ⟨complexWeightChar 1, complexWeightChar 2⟩ x₂) =
    kudlaSplitting isQuadraticStarGen_complex realQuadChar hPhi.2.1 hPhi.2.2
    isNondegSkew_complexPosI2.2.1 isNondegSkew_complexPosI2.2.2
    ⟨complexWeightChar 1, complexWeightChar 2⟩ (x₁ * x₂)) := by
  have hSym : (Matrix.diagonal (1 : Fin 2 → ℂ))ᴴ = Matrix.diagonal (1 : Fin 2 → ℂ) := by
    rw [Pi.one_def, Matrix.diagonal_one, Matrix.conjTranspose_one]
  have hDet : (Matrix.diagonal (1 : Fin 2 → ℂ)).det ≠ 0 := by simp
  refine ⟨⟨le_rfl, hSym, hDet⟩,
    not_splitting_of_parity_ne isQuadraticStarGen_complex realQuadChar
      ⟨le_rfl, hSym, hDet⟩ isNondegSkew_complexPosI2 _ ?_⟩
  rw [show (⟨complexWeightChar 1, complexWeightChar 2⟩ : KudlaCharacterPair ℂ).chiV =
      complexWeightChar 1 from rfl,
    complexWeightChar_real 1 (-1 : ℝˣ), realQuadChar_neg_one]
  intro hEq
  have hval := congrArg (fun s : ℤˣ => (s : ℤ)) (quadSignToComplex_injective hEq)
  norm_num at hval
/-- Untwisted section `(g, h) ↦ (ι(g, h), 1)` into `MetaplecticCover`. -/
def untwistedSection {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Field
    E] [StarRing E] (Phi : Matrix ι ι E) (Psi : Matrix κ κ E) (x : formUnitarySubgroup Phi ×
    formUnitarySubgroup Psi) : MetaplecticCover (formUnitarySubgroup (Phi ⊗ₖ Psi)) :=
    ⟨dualPairTensorHom Phi Psi x, 1⟩
/-- **Sharpness Theorem (ii-a) — Untwisted Section Homomorphism Criterion**: `untwistedSection`
preserves multiplication wrt `c` iff `c` vanishes on `dualPairTensorHom(U(Phi) × U(Psi))`. -/
theorem untwisted_mul_iff_cocycle {E : Type*} [Field E] [StarRing E] {n m : ℕ} (Phi :
    Matrix (Fin n) (Fin n) E) (Psi : Matrix (Fin m) (Fin m) E) (c : formUnitarySubgroup (Phi ⊗ₖ Psi)
    → formUnitarySubgroup (Phi ⊗ₖ Psi) → ℂˣ) : (∀ x₁ x₂ : formUnitarySubgroup Phi ×
    formUnitarySubgroup Psi, mpMul c (untwistedSection Phi Psi x₁) (untwistedSection Phi Psi x₂) =
    untwistedSection Phi Psi (x₁ * x₂)) ↔ (∀ x₁ x₂ : formUnitarySubgroup Phi × formUnitarySubgroup
    Psi, c (dualPairTensorHom Phi Psi x₁) (dualPairTensorHom Phi Psi x₂) = 1) :=
  ⟨fun hhom x₁ x₂ => by
    simpa [mpMul, untwistedSection] using congrArg MetaplecticCover.phase (hhom x₁ x₂),
   fun htriv x₁ x₂ => metaplecticCover_ext (map_mul (dualPairTensorHom Phi Psi) x₁ x₂).symm
    (by simp [mpMul, untwistedSection, htriv x₁ x₂])⟩
/-- **Sharpness Theorem (ii-b) — General-Rank Hilbert-90 Obstruction of `untwistedSection`**: for
every `n ≥ 2` and every odd `m ≥ 3`, `raoCocycle` takes value `-1 ≠ 1` on `U(I_n) × U(i I_m)` over
`ℂ/ℝ`, so `untwistedSection` fails to be a homomorphism into `Mp`. -/
theorem rao_nontriv_untwisted_odd {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hodd : Odd m) : ∃
    (hPhi : IsNondegenHermitianForm (Matrix.diagonal (1 : Fin n → ℂ))) (hPsi :
    IsNondegenSkewHermitianForm (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ))), (∃ x₁ x₂, raoCocycle
    isQuadraticStarGen_complex realQuadChar hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 (dualPairTensorHom _
    _ x₁) (dualPairTensorHom _ _ x₂) = -1) ∧ ¬(∀ x₁ x₂, mpMul (raoCocycle isQuadraticStarGen_complex
    realQuadChar hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2) (untwistedSection _ _ x₁) (untwistedSection _
    _ x₂) = untwistedSection _ _ (x₁ * x₂)) := by
  let Phi : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (1 : Fin n → ℂ)
  let Psi : Matrix (Fin m) (Fin m) ℂ := Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)
  have hSym : Phiᴴ = Phi := by
    dsimp only [Phi]
    rw [Pi.one_def, Matrix.diagonal_one, Matrix.conjTranspose_one]
  have hDetPhi : Phi.det ≠ 0 := by simp [Phi]
  let hPsi := isNondegSkew_complexPosI (Nat.le_trans (by norm_num : 2 ≤ 3) hm)
  let c := raoCocycle isQuadraticStarGen_complex realQuadChar hSym hDetPhi hPsi.2.1 hPsi.2.2
  let x : formUnitarySubgroup Phi × formUnitarySubgroup Psi :=
    (firstCoordDiagHom (1 : Fin n → ℂ) (normOneNegOne ℂ), 1)
  have hx_sq : x * x = 1 := by
    refine Prod.ext ?_ (mul_one 1)
    change firstCoordDiagHom _ (normOneNegOne ℂ) * firstCoordDiagHom _ (normOneNegOne ℂ) = 1
    rw [← map_mul, show normOneNegOne ℂ * normOneNegOne ℂ = 1 from
      Subtype.ext (Units.ext (by simp [normOneNegOne])), map_one]
  have hdet_x : unitaryDetHom (det_kronecker_ne_zero hDetPhi hPsi.2.2)
      (dualPairTensorHom Phi Psi x) = normOneNegOne ℂ := by
    rw [unitaryDet_dualPairTensor hDetPhi hPsi.2.2,
      unitaryDet_firstCoordDiag hn hDetPhi (normOneNegOne ℂ), map_one, one_pow, mul_one]
    rcases hodd with ⟨k, rfl⟩
    exact Subtype.ext (Units.ext (by simp [normOneNegOne, pow_add, pow_mul]))
  have hhasse_pow :
      dualPairHasseSign isQuadraticStarGen_complex realQuadChar hSym hDetPhi hPsi.2.1 hPsi.2.2 ^
        ((bruhatDefectRank (((dualPairTensorHom Phi Psi x * dualPairTensorHom Phi Psi x)).1 :
            Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) : ℤ) -
          (bruhatDefectRank ((dualPairTensorHom Phi Psi x).1 :
            Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) : ℤ) -
          (bruhatDefectRank ((dualPairTensorHom Phi Psi x).1 :
            Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) : ℤ)) = 1 := by
    rw [← map_mul (dualPairTensorHom Phi Psi), hx_sq, map_one,
      show bruhatDefectRank (((1 : formUnitarySubgroup (Phi ⊗ₖ Psi)).1 :
        Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)) = 0 from bruhatDefectRank_one, Nat.cast_zero,
      show (0 : ℤ) - (bruhatDefectRank ((dualPairTensorHom Phi Psi x).1 :
          Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) : ℤ) -
        (bruhatDefectRank ((dualPairTensorHom Phi Psi x).1 :
          Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) : ℤ) =
        2 * -(bruhatDefectRank ((dualPairTensorHom Phi Psi x).1 :
          Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) : ℤ) by ring, zpow_mul]
    rcases Int.units_eq_one_or
      (dualPairHasseSign isQuadraticStarGen_complex realQuadChar hSym hDetPhi hPsi.2.1 hPsi.2.2)
      with he | he
    · simp [he]
    · rw [he, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 from Units.ext (by norm_num), one_zpow]
  have hinv_neg : (-1 : ℝˣ)⁻¹ = (-1 : ℝˣ) := Units.ext (by norm_num)
  have hval : c (dualPairTensorHom Phi Psi x) (dualPairTensorHom Phi Psi x) = -1 := by
    dsimp only [c, raoCocycle]
    rw [hdet_x, hilbertCocycle_neg_one_self isQuadraticStarGen_complex, hhasse_pow, mul_one,
      hinv_neg, realQuadChar_neg_one, quadSignToComplex_neg_one]
  refine ⟨⟨hn, hSym, hDetPhi⟩, hPsi, ⟨x, x, hval⟩, fun hhom => ?_⟩
  have h1 := (untwisted_mul_iff_cocycle Phi Psi c).mp hhom x x
  rw [hval] at h1
  have hne : ((-1 : ℂˣ) : ℂ) = ((1 : ℂˣ) : ℂ) := congrArg (fun u : ℂˣ => (u : ℂ)) h1
  norm_num at hne
/-- **Sharpness Theorem (ii-c) — Even-Even Rank `(2, 2)` Bruhat-Hasse Non-Triviality**: on `Phi =
diag(1, -1)`, `Psi = diag(i, i)`, the Meyer/Rao Bruhat defect rank makes `raoCocycle = -1 ≠ 1`,
obstructing `untwistedSection`. -/
theorem rao_nontriv_untwisted_22 : ∃ (hPhi : IsNondegenHermitianForm (Matrix.diagonal
    fun i : Fin 2 => if i.1 = 0 then (1 : ℂ) else -1)) (hPsi : IsNondegenSkewHermitianForm
    (Matrix.diagonal (Function.const (Fin 2) Complex.I))), (∃ x₁ x₂, raoCocycle
    isQuadraticStarGen_complex realQuadChar hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2 (dualPairTensorHom _
    _ x₁) (dualPairTensorHom _ _ x₂) = -1) ∧ ¬(∀ x₁ x₂, mpMul (raoCocycle isQuadraticStarGen_complex
    realQuadChar hPhi.2.1 hPhi.2.2 hPsi.2.1 hPsi.2.2) (untwistedSection _ _ x₁) (untwistedSection _
    _ x₂) = untwistedSection _ _ (x₁ * x₂)) := by
  classical
  let wPhi : Fin 2 → ℂ := fun i => if i.1 = 0 then 1 else -1
  let Phi : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal wPhi
  let wPsi : Fin 2 → ℂ := Function.const (Fin 2) Complex.I
  let Psi : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal wPsi
  have hSym : Phiᴴ = Phi := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    fin_cases i
    · simp [wPhi]
    · simp [wPhi]
  have hDetPhi : Phi.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num [wPhi]
  have hSkew : Psiᴴ = -Psi := by
    rw [Matrix.diagonal_conjTranspose, show star wPsi = -wPsi by
      ext i
      simp [wPsi, Complex.conj_I]]
    exact (Matrix.diagonal_neg wPsi).symm
  have hDetPsi : Psi.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact mul_ne_zero Complex.I_ne_zero Complex.I_ne_zero
  let c := raoCocycle isQuadraticStarGen_complex realQuadChar hSym hDetPhi hSkew hDetPsi
  let uI : normOneSubgroup ℂ :=
    ⟨complexImagUnit, by simp [normOneSubgroup, complexImagUnit, Complex.conj_I]⟩
  let x₁ : formUnitarySubgroup Phi × formUnitarySubgroup Psi :=
    (firstCoordDiagHom wPhi uI, firstCoordDiagHom wPsi uI)
  let x₂ : formUnitarySubgroup Phi × formUnitarySubgroup Psi := (firstCoordDiagHom wPhi uI⁻¹, 1)
  have hcoc_triv : hilbertCocycleBase isQuadraticStarGen_complex
      (unitaryDetHom (det_kronecker_ne_zero hDetPhi hDetPsi) (dualPairTensorHom Phi Psi x₁))
      (unitaryDetHom (det_kronecker_ne_zero hDetPhi hDetPsi) (dualPairTensorHom Phi Psi x₂)) =
      1 := by
    rw [show unitaryDetHom (det_kronecker_ne_zero hDetPhi hDetPsi)
        (dualPairTensorHom Phi Psi x₁) = 1 by
      rw [unitaryDet_dualPairTensor hDetPhi hDetPsi,
        unitaryDet_firstCoordDiag le_rfl hDetPhi uI,
        unitaryDet_firstCoordDiag le_rfl hDetPsi uI]
      ext
      simp [uI, complexImagUnit, Complex.I_sq], hilbertCocycleBase_one_left]
  have hexp2 : (((2 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) - 1)) / 2 = 1 := by norm_num
  have hdPhi : hermGramDisc isQuadraticStarGen_complex hSym hDetPhi = 1 := by
    apply Units.map_injective (f := (algebraMap ℝ ℂ).toMonoidHom) (algebraMap ℝ ℂ).injective
    rw [hermGramDisc, hexp2, zpow_one, map_mul, map_starFixedToBaseUnit]
    ext
    simp only [Units.val_mul, Units.coe_map, map_one, Units.val_neg, Units.val_one, Units.val_mk0,
      Phi, wPhi, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hdPsi : skewGramDisc isQuadraticStarGen_complex hSkew hDetPsi = -1 := by
    apply Units.map_injective (f := (algebraMap ℝ ℂ).toMonoidHom) (algebraMap ℝ ℂ).injective
    rw [skewGramDisc, hermGramDisc, hexp2, zpow_one, map_mul, map_starFixedToBaseUnit]
    ext
    have hinvI : (↑complexImagUnit⁻¹ : ℂ) = -Complex.I :=
      mul_left_cancel₀ Complex.I_ne_zero (by
        rw [show Complex.I = (complexImagUnit : ℂ) from rfl, Units.mul_inv]
        simp [complexImagUnit])
    simp only [Units.val_mul, Units.coe_map, Units.val_neg, Units.val_one, Units.val_mk0, Psi, wPsi,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_diagonal, Fin.prod_univ_two, hinvI]
    norm_num [Complex.I_sq]
  have hrank_diag (a b : Fin 2 → ℂ) : bruhatDefectRank (Matrix.diagonal a ⊗ₖ Matrix.diagonal b) =
      ((if 1 - a 0 * b 0 ≠ 0 then 1 else 0) + (if 1 - a 0 * b 1 ≠ 0 then 1 else 0)) +
        ((if 1 - a 1 * b 0 ≠ 0 then 1 else 0) + (if 1 - a 1 * b 1 ≠ 0 then 1 else 0)) := by
    have hdk : Matrix.diagonal a ⊗ₖ Matrix.diagonal b =
        Matrix.diagonal (fun ij : Fin 2 × Fin 2 => a ij.1 * b ij.2) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases h1 : i₁ = j₁
      · subst h1
        by_cases h2 : i₂ = j₂
        · subst h2
          simp
        · simp [h2]
      · simp [h1]
    rw [hdk, bruhatDefectRank_diagonal, Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h1_sub_I : (1 : ℂ) - Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have h1_add_I : (1 : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hinv_uI : (((uI⁻¹ : normOneSubgroup ℂ) : ℂˣ) : ℂ) = -Complex.I := by
    rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val]
    exact mul_left_cancel₀ Complex.I_ne_zero (by
      rw [show Complex.I = ((uI : ℂˣ) : ℂ) from rfl, mul_inv_cancel₀ (uI : ℂˣ).ne_zero]
      simp [uI, complexImagUnit])
  have hr1 : bruhatDefectRank
      ((dualPairTensorHom Phi Psi x₁).1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 3 := by
    simp only [coe_dualPairTensorHom, x₁, firstCoordDiagHom, MonoidHom.coe_mk, OneHom.coe_mk, uI,
      complexImagUnit, Units.val_mk0, hrank_diag]
    simp [h1_sub_I]
  have hr2 : bruhatDefectRank
      ((dualPairTensorHom Phi Psi x₂).1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 2 := by
    have h1d : ((1 : formUnitarySubgroup Psi).1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ)) := Matrix.diagonal_one.symm
    simp only [coe_dualPairTensorHom, x₂, firstCoordDiagHom, MonoidHom.coe_mk, OneHom.coe_mk, h1d,
      hinv_uI, hrank_diag]
    simp [h1_add_I]
  have hr12 : bruhatDefectRank
      (((dualPairTensorHom Phi Psi x₁ * dualPairTensorHom Phi Psi x₂)).1 :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 2 := by
    have h1d : ((1 : formUnitarySubgroup Phi).1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ)) := Matrix.diagonal_one.symm
    rw [← map_mul (dualPairTensorHom Phi Psi), show x₁ * x₂ = (1, firstCoordDiagHom wPsi uI) by
      rw [Prod.mk_mul_mk, ← map_mul, mul_inv_cancel, map_one, mul_one]]
    simp only [coe_dualPairTensorHom, h1d, firstCoordDiagHom, MonoidHom.coe_mk, OneHom.coe_mk, uI,
      complexImagUnit, Units.val_mk0, hrank_diag]
    simp [h1_sub_I]
  have hval : c (dualPairTensorHom Phi Psi x₁) (dualPairTensorHom Phi Psi x₂) = -1 := by
    dsimp only [c, raoCocycle]
    rw [hcoc_triv, map_one, one_mul, dualPairHasseSign, hdPhi, hdPsi, map_one,
      realQuadChar_neg_one, one_mul, hr12, hr1, hr2,
      show (-1 : ℤˣ) ^ (((2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = -1 from
        Units.ext (by norm_num),
      quadSignToComplex_neg_one]
  refine ⟨⟨le_rfl, hSym, hDetPhi⟩, ⟨le_rfl, hSkew, hDetPsi⟩, ⟨x₁, x₂, hval⟩, fun hhom => ?_⟩
  have h1 := (untwisted_mul_iff_cocycle Phi Psi c).mp hhom x₁ x₂
  rw [hval] at h1
  have hne : ((-1 : ℂˣ) : ℂ) = ((1 : ℂˣ) : ℂ) := congrArg (fun u : ℂˣ => (u : ℂ)) h1
  norm_num at hne
end RepresentationTheory.ClassicalGroups.DoublingMetaplecticSplitting
