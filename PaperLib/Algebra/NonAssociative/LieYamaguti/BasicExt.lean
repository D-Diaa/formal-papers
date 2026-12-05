module

public import PaperLib.Algebra.Lie.LieYamaguti.Basic
public import PaperLib.Algebra.Lie.LieTripleSystem.Basic
public import PaperLib.Geometry.Lie.ReductiveConnection

/-!
# Torsion–Curvature API, Reductive Decomposition Bridge, and Separation Witnesses

Extension of `PaperLib.Algebra.Lie.LieYamaguti.Basic` over an arbitrary commutative ring `R`,
providing the geometric torsion `T(x, y) = -[x, y]` and curvature `R(x, y)z = -{x, y, z}`
conventions of Nomizu–Yamaguti reductive homogeneous geometry, boundary specializations to
Jacobson's Lie triple systems (`LinearMap.IsLieTripleSystem`) and Lie algebras, the
Nomizu–Yamaguti functor from reductive Lie decompositions (`LieAlgebra.IsReductiveDecomposition`),
and concrete `[Nontrivial R]` separation witnesses across all torsion/curvature regimes.

## Main declarations

* `LieYamagutiAlgebra.torsion`, `LieYamagutiAlgebra.curvature`,
  `LieYamagutiAlgebra.lieYamaguti_skew_iff`, `LieYamagutiAlgebra.ofSkew`,
  `LieYamagutiAlgebra.ext_of_torsion_curvature`, `LieYamagutiAlgebra.IsAbelian`,
  `IsUnit.two_of_ratAlgebra`, `Shrink.instLieYamagutiAlgebra`, `Shrink.lieYamagutiEquiv`
* `LieYamagutiHom.map_torsion`, `LieYamagutiHom.map_curvature`,
  `LieYamagutiHom.mkOfTorsionCurvature`, `LieYamagutiEquiv.map_torsion`,
  `LieYamagutiEquiv.map_curvature`, `LieYamagutiEquiv.mkOfTorsionCurvature`,
  `LieYamagutiEquiv.ofBijective`
* `LieYamagutiAlgebra.toLieTripleOfTorsionZero`,
  `LieYamagutiAlgebra.toLieRingOfCurvatureZero`, `LieYamagutiAlgebra.toLieAlgebraOfCurvatureZero`
* `AbelianLieYamaguti`, `LinearMap.toAbelianLieYamagutiHom`, `CurvatureLieYamaguti`,
  `LieHom.toCurvatureLieTripleHom`, `LieHom.toCurvatureLieYamagutiHom`, `TorsionLieYamaguti`,
  `LieHom.toTorsionLieYamagutiHom`
* `LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra`,
  `LieAlgebra.IsReductiveDecomposition.coe_projLeft_map`,
  `LieAlgebra.IsReductiveDecomposition.coe_projRight_map`,
  `LieAlgebra.IsReductiveDecomposition.mapLieYamagutiHom`
* `mixedWitnessLie`, `mixedWitnessLie.leftSubalgebra`, `mixedWitnessLie.rightSubmodule`,
  `mixedWitnessLie.isReductiveDecomposition`,
  `heisenberg_bot_top_torsion_ne_zero_and_curvature_eq_zero`,
  `matrix_fin3_torsion_eq_zero_and_curvature_ne_zero`,
  `mixedWitnessLie.torsion_ne_zero_and_curvature_ne_zero`,
  `exists_torsion_curvature_regimes`
-/

public section

namespace PaperLib

universe w u v v₁ v₂ v₃

/-! ### 1. Invertibility of `2` over `ℚ`-algebras and torsion/curvature API -/

/-- In any commutative `ℚ`-algebra `R` (including the zero ring), `2 : R` is a unit with inverse
`algebraMap ℚ R 2⁻¹`. -/
theorem IsUnit.two_of_ratAlgebra (R : Type u) [CommRing R] [Algebra ℚ R] : IsUnit (2 : R) := by
  refine ⟨⟨2, algebraMap ℚ R 2⁻¹, ?_, ?_⟩, rfl⟩
  · have h := congrArg (algebraMap ℚ R) (show (2 : ℚ) * 2⁻¹ = 1 by norm_num)
    rwa [map_mul, map_ofNat, map_one] at h
  · have h := congrArg (algebraMap ℚ R) (show (2⁻¹ : ℚ) * 2 = 1 by norm_num)
    rwa [map_mul, map_ofNat, map_one] at h

private lemma eq_zero_of_eq_neg_of_isUnit_two {R : Type u} {E : Type v} [CommRing R]
    [AddCommGroup E] [Module R E] (h2 : IsUnit (2 : R)) {v : E} (hv : v = -v) : v = 0 := by
  have htwo : (2 : R) • v = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact hv
  calc v = ((↑h2.unit⁻¹ : R) * 2) • v := by rw [h2.val_inv_mul, one_smul]
    _ = (↑h2.unit⁻¹ : R) • (2 : R) • v := mul_smul _ _ _
    _ = 0 := by rw [htwo, smul_zero]

namespace LieYamagutiAlgebra

section TorsionCurvature
variable {R : Type u} {E : Type v} [CommRing R] [AddCommGroup E] [Module R E]

section Operations
variable [LieYamagutiAlgebra R E]

/-- Geometric torsion bracket `T(x, y) = -[x, y]` of a `LieYamagutiAlgebra`. -/
@[expose] def torsion : E →ₗ[R] E →ₗ[R] E := -bracket (R := R)

/-- Geometric curvature bracket `R(x, y)z = -{x, y, z}` of a `LieYamagutiAlgebra`. -/
@[expose] def curvature : E →ₗ[R] E →ₗ[R] E →ₗ[R] E := -triple (R := R)

theorem torsion_def : torsion (R := R) (E := E) = -bracket (R := R) := rfl

@[grind =] theorem torsion_apply (x y : E) :
    torsion (R := R) x y = -bracket (R := R) x y := rfl

theorem curvature_def : curvature (R := R) (E := E) = -triple (R := R) := rfl

@[grind =] theorem curvature_apply (x y z : E) :
    curvature (R := R) x y z = -triple (R := R) x y z := rfl

/-- Diagonal vanishing of torsion: `T(x, x) = 0`. -/
@[simp, grind =] theorem torsion_self (x : E) : torsion (R := R) x x = 0 := by
  simp [torsion_apply]

/-- Left-pair diagonal vanishing of curvature: `R(x, x)z = 0`. -/
@[simp, grind =] theorem curvature_self (x z : E) : curvature (R := R) x x z = 0 := by
  simp [curvature_apply]

/-- Polarized alternation `torsion x y + torsion y x = 0`. -/
theorem torsion_add_swap (x y : E) : torsion (R := R) x y + torsion (R := R) y x = 0 := by
  simp only [torsion_apply, ← neg_add, bracket_add_swap, neg_zero]

/-- Skew-symmetry `torsion x y = -torsion y x`. -/
theorem torsion_skew (x y : E) : torsion (R := R) x y = -torsion (R := R) y x :=
  eq_neg_of_add_eq_zero_left (torsion_add_swap x y)

/-- Polarized left-pair alternation `curvature x y z + curvature y x z = 0`. -/
theorem curvature_add_swap (x y z : E) :
    curvature (R := R) x y z + curvature (R := R) y x z = 0 := by
  simp only [curvature_apply, ← neg_add, triple_add_swap, neg_zero]

/-- Skew-symmetry `curvature x y z = -curvature y x z` in the first two arguments. -/
theorem curvature_skew (x y z : E) : curvature (R := R) x y z = -curvature (R := R) y x z :=
  eq_neg_of_add_eq_zero_left (curvature_add_swap x y z)

/-- Algebraic first Bianchi identity `∑_cyc (R(x, y)z - T(T(x, y), z)) = 0`. -/
theorem bianchi_first (x y z : E) :
    (curvature (R := R) x y z - torsion (R := R) (torsion (R := R) x y) z) +
      (curvature (R := R) y z x - torsion (R := R) (torsion (R := R) y z) x) +
      (curvature (R := R) z x y - torsion (R := R) (torsion (R := R) z x) y) = 0 := by
  have hc := cyclic_bracket_triple (R := R) x y z
  simp only [curvature_apply, torsion_apply, map_neg, LinearMap.neg_apply, neg_neg, sub_eq_add_neg]
  have hneg := congrArg Neg.neg hc
  simp only [neg_add, neg_zero] at hneg
  abel_nf at hneg ⊢
  exact hneg

/-- Algebraic second Bianchi identity `R(T(x, y), z)w + R(T(y, z), x)w + R(T(z, x), y)w = 0`. -/
theorem bianchi_second (x y z w : E) :
    curvature (R := R) (torsion (R := R) x y) z w +
      curvature (R := R) (torsion (R := R) y z) x w +
      curvature (R := R) (torsion (R := R) z x) y w = 0 := by
  simp only [curvature_apply, torsion_apply, map_neg, LinearMap.neg_apply, neg_neg]
  exact cyclic_triple_bracket (R := R) x y z w

/-- Left-pair curvature derivation law with respect to `torsion`. -/
theorem curvature_torsion (u v x y : E) :
    curvature (R := R) u v (torsion (R := R) x y) =
      torsion (R := R) (curvature (R := R) u v x) y +
        torsion (R := R) x (curvature (R := R) u v y) := by
  simp only [curvature_apply, torsion_apply, map_neg, LinearMap.neg_apply, neg_neg,
    triple_bracket, neg_add]

/-- Left-pair curvature derivation law with respect to `curvature`. -/
theorem curvature_curvature (u v x y z : E) :
    curvature (R := R) u v (curvature (R := R) x y z) =
      curvature (R := R) (curvature (R := R) u v x) y z +
        curvature (R := R) x (curvature (R := R) u v y) z +
        curvature (R := R) x y (curvature (R := R) u v z) := by
  simp only [curvature_apply, map_neg, LinearMap.neg_apply, neg_neg]
  rw [triple_triple]

end Operations

/-- When `2` is invertible in `R`, diagonal vanishing of a bilinear map `T` is equivalent to
skew-symmetry `∀ x y, T x y = -T y x`. -/
theorem torsion_self_iff_skew (h2 : IsUnit (2 : R)) {T : E →ₗ[R] E →ₗ[R] E} :
    (∀ x : E, T x x = 0) ↔ ∀ x y : E, T x y = -T y x := by
  refine ⟨fun hself x y ↦ eq_neg_of_add_eq_zero_left ?_,
    fun hskew x ↦ eq_zero_of_eq_neg_of_isUnit_two h2 (hskew x x)⟩
  have h := hself (x + y)
  simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at h; rwa [add_comm] at h

/-- When `2` is invertible in `R`, left-pair diagonal vanishing `∀ x z, K x x z = 0` of a
trilinear map `K` is equivalent to skew-symmetry `∀ x y z, K x y z = -K y x z`. -/
theorem curvature_self_iff_skew (h2 : IsUnit (2 : R)) {K : E →ₗ[R] E →ₗ[R] E →ₗ[R] E} :
    (∀ x z : E, K x x z = 0) ↔ ∀ x y z : E, K x y z = -K y x z := by
  refine ⟨fun hself x y z ↦ eq_neg_of_add_eq_zero_left ?_,
    fun hskew x z ↦ eq_zero_of_eq_neg_of_isUnit_two h2 (hskew x x z)⟩
  have h := hself (x + y) z
  simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at h; rwa [add_comm] at h

/-- Bidirectional equivalence between `(∀ x, T x x = 0) ∧ (∀ x z, K x x z = 0)` and skew-symmetry
`(∀ x y, T x y = -T y x) ∧ (∀ x y z, K x y z = -K y x z)` when `2` is a unit in `R`. -/
theorem lieYamaguti_skew_iff (h2 : IsUnit (2 : R)) {T : E →ₗ[R] E →ₗ[R] E}
    {K : E →ₗ[R] E →ₗ[R] E →ₗ[R] E} :
    ((∀ x : E, T x x = 0) ∧ ∀ x z : E, K x x z = 0) ↔
      (∀ x y : E, T x y = -T y x) ∧ ∀ x y z : E, K x y z = -K y x z :=
  and_congr (torsion_self_iff_skew h2) (curvature_self_iff_skew h2)

/-- Constructs a `LieYamagutiAlgebra R E` from skew-symmetric torsion `T` and curvature `K`
together with the four Bianchi and derivation identities when `IsUnit (2 : R)`. -/
@[instance_reducible]
def ofSkew (h2 : IsUnit (2 : R)) (T : E →ₗ[R] E →ₗ[R] E) (K : E →ₗ[R] E →ₗ[R] E →ₗ[R] E)
    (hT_skew : ∀ x y : E, T x y = -T y x) (hK_skew : ∀ x y z : E, K x y z = -K y x z)
    (hb1 : ∀ x y z : E,
      (K x y z - T (T x y) z) + (K y z x - T (T y z) x) + (K z x y - T (T z x) y) = 0)
    (hb2 : ∀ x y z w : E, K (T x y) z w + K (T y z) x w + K (T z x) y w = 0)
    (hKT : ∀ u v x y : E, K u v (T x y) = T (K u v x) y + T x (K u v y))
    (hKK : ∀ u v x y z : E,
      K u v (K x y z) = K (K u v x) y z + K x (K u v y) z + K x y (K u v z)) :
    LieYamagutiAlgebra R E where
  bracket := -T
  triple := -K
  bracket_self x := by
    simp only [LinearMap.neg_apply, neg_eq_zero]
    exact ((lieYamaguti_skew_iff h2).mpr ⟨hT_skew, hK_skew⟩).1 x
  triple_self x z := by
    simp only [LinearMap.neg_apply, neg_eq_zero]
    exact ((lieYamaguti_skew_iff h2).mpr ⟨hT_skew, hK_skew⟩).2 x z
  cyclic_bracket_triple x y z := by
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
    have h := congrArg Neg.neg (hb1 x y z)
    simp only [sub_eq_add_neg, neg_add, neg_neg, neg_zero] at h
    abel_nf at h ⊢
    exact h
  cyclic_triple_bracket x y z u := by
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
    exact hb2 x y z u
  triple_bracket x y u v := by
    simp only [LinearMap.neg_apply, map_neg, neg_neg, hKT x y u v, neg_add]
  triple_triple x y u v w := by
    simp only [LinearMap.neg_apply, map_neg, neg_neg, hKK x y u v w, neg_add]

theorem torsion_ofSkew (h2 : IsUnit (2 : R)) (T : E →ₗ[R] E →ₗ[R] E)
    (K : E →ₗ[R] E →ₗ[R] E →ₗ[R] E) (hT_skew hK_skew hb1 hb2 hKT hKK) :
    @torsion R E _ _ _ (ofSkew h2 T K hT_skew hK_skew hb1 hb2 hKT hKK) = T :=
  neg_neg T

theorem curvature_ofSkew (h2 : IsUnit (2 : R)) (T : E →ₗ[R] E →ₗ[R] E)
    (K : E →ₗ[R] E →ₗ[R] E →ₗ[R] E) (hT_skew hK_skew hb1 hb2 hKT hKK) :
    @curvature R E _ _ _ (ofSkew h2 T K hT_skew hK_skew hb1 hb2 hKT hKK) = K :=
  neg_neg K

/-- Extensionality for `LieYamagutiAlgebra` instances in terms of `torsion` and `curvature`. -/
theorem ext_of_torsion_curvature {inst₁ inst₂ : LieYamagutiAlgebra R E}
    (hT : @torsion R E _ _ _ inst₁ = @torsion R E _ _ _ inst₂)
    (hK : @curvature R E _ _ _ inst₁ = @curvature R E _ _ _ inst₂) :
    inst₁ = inst₂ := by
  have hb : inst₁.bracket = inst₂.bracket := neg_injective hT
  have ht : inst₁.triple = inst₂.triple := neg_injective hK
  cases inst₁; cases inst₂; cases hb; cases ht; rfl

end TorsionCurvature

section Abelian
variable (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E] [Module R E]
  [LieYamagutiAlgebra R E]

/-- A Lie–Yamaguti algebra `E` over `R` is *abelian* if both `torsion` and `curvature` vanish. -/
@[expose] def IsAbelian : Prop :=
  torsion (R := R) (E := E) = 0 ∧ curvature (R := R) (E := E) = 0

theorem isAbelian_def :
    IsAbelian R E = (torsion (R := R) (E := E) = 0 ∧ curvature (R := R) (E := E) = 0) := rfl

variable {R E} in
@[simp, grind =] theorem isAbelian_iff :
    IsAbelian R E ↔ torsion (R := R) (E := E) = 0 ∧ curvature (R := R) (E := E) = 0 := Iff.rfl

/-- Every subsingleton `LieYamagutiAlgebra` is abelian. -/
theorem isAbelian_of_subsingleton [Subsingleton E] : IsAbelian R E :=
  ⟨LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _,
    LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩

end Abelian
end LieYamagutiAlgebra

/-! ### 2. Torsion–curvature morphism, equivalence, and `Shrink` API -/

namespace LieYamagutiHom
variable {R : Type u} {E₁ : Type v₁} {E₂ : Type v₂} [CommRing R]
  [AddCommGroup E₁] [Module R E₁] [LieYamagutiAlgebra R E₁]
  [AddCommGroup E₂] [Module R E₂] [LieYamagutiAlgebra R E₂]

/-- Preservation of geometric `torsion` under a `LieYamagutiHom`. -/
@[simp, grind =] theorem map_torsion (f : LieYamagutiHom R E₁ E₂) (x y : E₁) :
    f (LieYamagutiAlgebra.torsion (R := R) x y) =
      LieYamagutiAlgebra.torsion (R := R) (f x) (f y) := by
  simp only [LieYamagutiAlgebra.torsion_apply, map_neg, map_bracket]

/-- Preservation of geometric `curvature` under a `LieYamagutiHom`. -/
@[simp, grind =] theorem map_curvature (f : LieYamagutiHom R E₁ E₂) (x y z : E₁) :
    f (LieYamagutiAlgebra.curvature (R := R) x y z) =
      LieYamagutiAlgebra.curvature (R := R) (f x) (f y) (f z) := by
  simp only [LieYamagutiAlgebra.curvature_apply, map_neg, map_triple]

/-- Constructs a `LieYamagutiHom` from an `R`-linear map intertwining `torsion` and `curvature`. -/
@[expose] def mkOfTorsionCurvature (f : E₁ →ₗ[R] E₂)
    (map_torsion' : ∀ x y : E₁,
      f (LieYamagutiAlgebra.torsion (R := R) x y) =
        LieYamagutiAlgebra.torsion (R := R) (f x) (f y))
    (map_curvature' : ∀ x y z : E₁,
      f (LieYamagutiAlgebra.curvature (R := R) x y z) =
        LieYamagutiAlgebra.curvature (R := R) (f x) (f y) (f z)) :
    LieYamagutiHom R E₁ E₂ where
  toLinearMap := f
  map_bracket' x y := neg_inj.mp <| by
    have h := map_torsion' x y
    simp only [LieYamagutiAlgebra.torsion_apply, map_neg] at h
    exact h
  map_triple' x y z := neg_inj.mp <| by
    have h := map_curvature' x y z
    simp only [LieYamagutiAlgebra.curvature_apply, map_neg] at h
    exact h

@[simp] theorem coe_mkOfTorsionCurvature (f : E₁ →ₗ[R] E₂) (hT hK) :
    ⇑(mkOfTorsionCurvature f hT hK) = f := rfl

end LieYamagutiHom

namespace LieYamagutiEquiv
variable {R : Type u} {E₁ : Type v₁} {E₂ : Type v₂} [CommRing R]
  [AddCommGroup E₁] [Module R E₁] [LieYamagutiAlgebra R E₁]
  [AddCommGroup E₂] [Module R E₂] [LieYamagutiAlgebra R E₂]

/-- Preservation of geometric `torsion` under a `LieYamagutiEquiv`. -/
@[simp, grind =] theorem map_torsion (e : LieYamagutiEquiv R E₁ E₂) (x y : E₁) :
    e (LieYamagutiAlgebra.torsion (R := R) x y) =
      LieYamagutiAlgebra.torsion (R := R) (e x) (e y) := by
  simp only [LieYamagutiAlgebra.torsion_apply, map_neg, map_bracket]

/-- Preservation of geometric `curvature` under a `LieYamagutiEquiv`. -/
@[simp, grind =] theorem map_curvature (e : LieYamagutiEquiv R E₁ E₂) (x y z : E₁) :
    e (LieYamagutiAlgebra.curvature (R := R) x y z) =
      LieYamagutiAlgebra.curvature (R := R) (e x) (e y) (e z) := by
  simp only [LieYamagutiAlgebra.curvature_apply, map_neg, map_triple]

/-- Constructs a `LieYamagutiEquiv` from an `R`-linear equivalence intertwining `torsion` and
`curvature`. -/
@[expose] def mkOfTorsionCurvature (e : E₁ ≃ₗ[R] E₂)
    (map_torsion' : ∀ x y : E₁,
      e (LieYamagutiAlgebra.torsion (R := R) x y) =
        LieYamagutiAlgebra.torsion (R := R) (e x) (e y))
    (map_curvature' : ∀ x y z : E₁,
      e (LieYamagutiAlgebra.curvature (R := R) x y z) =
        LieYamagutiAlgebra.curvature (R := R) (e x) (e y) (e z)) :
    LieYamagutiEquiv R E₁ E₂ where
  toLinearEquiv := e
  map_bracket' x y := neg_inj.mp <| by
    have h := map_torsion' x y
    simp only [LieYamagutiAlgebra.torsion_apply, map_neg] at h
    exact h
  map_triple' x y z := neg_inj.mp <| by
    have h := map_curvature' x y z
    simp only [LieYamagutiAlgebra.curvature_apply, map_neg] at h
    exact h

@[simp] theorem coe_mkOfTorsionCurvature (e : E₁ ≃ₗ[R] E₂) (hT hK) :
    ⇑(mkOfTorsionCurvature e hT hK) = e := rfl

/-- Promotes a bijective `LieYamagutiHom` to a `LieYamagutiEquiv`. -/
@[expose] noncomputable def ofBijective (f : LieYamagutiHom R E₁ E₂) (hf : Function.Bijective f) :
    LieYamagutiEquiv R E₁ E₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_bracket' := f.map_bracket'
  map_triple' := f.map_triple'

@[simp, grind =] theorem ofBijective_apply (f : LieYamagutiHom R E₁ E₂) (hf : Function.Bijective f)
    (x : E₁) : ofBijective f hf x = f x := rfl

@[simp] theorem toLieYamagutiHom_ofBijective (f : LieYamagutiHom R E₁ E₂)
    (hf : Function.Bijective f) : (ofBijective f hf).toLieYamagutiHom = f := by ext x; rfl

private lemma isAbelian_of_equiv {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [LieYamagutiAlgebra R A] [LieYamagutiAlgebra R B] (g : LieYamagutiEquiv R A B)
    (h : LieYamagutiAlgebra.IsAbelian R A) : LieYamagutiAlgebra.IsAbelian R B := by
  rcases h with ⟨hT, hK⟩
  refine ⟨LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_,
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ ?_⟩
  · rw [← g.apply_symm_apply x, ← g.apply_symm_apply y, ← g.map_torsion, hT]; simp
  · rw [← g.apply_symm_apply x, ← g.apply_symm_apply y, ← g.apply_symm_apply z,
      ← g.map_curvature, hK]; simp

/-- `LieYamagutiAlgebra.IsAbelian` is invariant across `LieYamagutiEquiv`. -/
theorem isAbelian_iff (e : LieYamagutiEquiv R E₁ E₂) :
    LieYamagutiAlgebra.IsAbelian R E₁ ↔ LieYamagutiAlgebra.IsAbelian R E₂ :=
  ⟨isAbelian_of_equiv e, isAbelian_of_equiv (LieYamagutiEquiv.symm e)⟩

end LieYamagutiEquiv

namespace Shrink
noncomputable section
variable {R : Type u} {E : Type v} [Small.{w} E] [CommRing R] [AddCommGroup E] [Module R E]
  [LieYamagutiAlgebra R E]

/-- Universe-shrunk `LieYamagutiAlgebra` structure on `Shrink.{w} E` transferred along
`Shrink.linearEquiv R E`. -/
instance instLieYamagutiAlgebra : LieYamagutiAlgebra R (Shrink.{w} E) where
  bracket := LinearMap.mk₂ R
    (fun x y ↦ (Shrink.linearEquiv R E).symm
      (LieYamagutiAlgebra.bracket (R := R) (Shrink.linearEquiv R E x) (Shrink.linearEquiv R E y)))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  triple :=
    { toFun x := LinearMap.mk₂ R
        (fun y z ↦ (Shrink.linearEquiv R E).symm (LieYamagutiAlgebra.triple (R := R)
          (Shrink.linearEquiv R E x) (Shrink.linearEquiv R E y) (Shrink.linearEquiv R E z)))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp }
  bracket_self x := (Shrink.linearEquiv R E).injective <| by simp
  triple_self x z := (Shrink.linearEquiv R E).injective <| by simp
  cyclic_bracket_triple x y z := (Shrink.linearEquiv R E).injective <| by
    simpa using LieYamagutiAlgebra.cyclic_bracket_triple (R := R)
      (Shrink.linearEquiv R E x) (Shrink.linearEquiv R E y) (Shrink.linearEquiv R E z)
  cyclic_triple_bracket x y z d := (Shrink.linearEquiv R E).injective <| by
    simpa using LieYamagutiAlgebra.cyclic_triple_bracket (R := R)
      (Shrink.linearEquiv R E x) (Shrink.linearEquiv R E y) (Shrink.linearEquiv R E z)
      (Shrink.linearEquiv R E d)
  triple_bracket a b x y := (Shrink.linearEquiv R E).injective <| by
    simpa using LieYamagutiAlgebra.triple_bracket (R := R)
      (Shrink.linearEquiv R E a) (Shrink.linearEquiv R E b) (Shrink.linearEquiv R E x)
      (Shrink.linearEquiv R E y)
  triple_triple a b x y z := (Shrink.linearEquiv R E).injective <| by
    simpa using LieYamagutiAlgebra.triple_triple (R := R)
      (Shrink.linearEquiv R E a) (Shrink.linearEquiv R E b) (Shrink.linearEquiv R E x)
      (Shrink.linearEquiv R E y) (Shrink.linearEquiv R E z)

@[simp, grind =] theorem torsion_apply (x y : Shrink.{w} E) :
    LieYamagutiAlgebra.torsion (R := R) x y =
      (Shrink.linearEquiv R E).symm (LieYamagutiAlgebra.torsion (R := R)
        (Shrink.linearEquiv R E x) (Shrink.linearEquiv R E y)) := by
  simp only [LieYamagutiAlgebra.torsion_apply, map_neg]
  rfl

@[simp, grind =] theorem curvature_apply (x y z : Shrink.{w} E) :
    LieYamagutiAlgebra.curvature (R := R) x y z =
      (Shrink.linearEquiv R E).symm (LieYamagutiAlgebra.curvature (R := R)
        (Shrink.linearEquiv R E x) (Shrink.linearEquiv R E y) (Shrink.linearEquiv R E z)) := by
  simp only [LieYamagutiAlgebra.curvature_apply, map_neg]
  rfl

variable (R E) in
/-- Canonical `LieYamagutiEquiv` between `Shrink.{w} E` and `E`. -/
@[expose] def lieYamagutiEquiv : LieYamagutiEquiv R (Shrink.{w} E) E where
  toLinearEquiv := Shrink.linearEquiv R E
  map_bracket' x y := by
    change Shrink.linearEquiv R E ((Shrink.linearEquiv R E).symm
      (LieYamagutiAlgebra.bracket (R := R) (Shrink.linearEquiv R E x) (Shrink.linearEquiv R E y))) =
      LieYamagutiAlgebra.bracket (R := R) (Shrink.linearEquiv R E x) (Shrink.linearEquiv R E y)
    exact LinearEquiv.apply_symm_apply _ _
  map_triple' x y z := by
    change Shrink.linearEquiv R E ((Shrink.linearEquiv R E).symm
      (LieYamagutiAlgebra.triple (R := R)
        (Shrink.linearEquiv R E x) (Shrink.linearEquiv R E y) (Shrink.linearEquiv R E z))) =
      LieYamagutiAlgebra.triple (R := R)
        (Shrink.linearEquiv R E x) (Shrink.linearEquiv R E y) (Shrink.linearEquiv R E z)
    exact LinearEquiv.apply_symm_apply _ _

@[simp, grind =] theorem lieYamagutiEquiv_apply (x : Shrink.{w} E) :
    lieYamagutiEquiv R E x = Shrink.linearEquiv R E x := rfl

@[simp, grind =] theorem lieYamagutiEquiv_symm_apply (x : E) :
    LieYamagutiEquiv.symm (lieYamagutiEquiv R E) x = (Shrink.linearEquiv R E).symm x := rfl

@[simp] theorem toLinearEquiv_lieYamagutiEquiv :
    (lieYamagutiEquiv R E).toLinearEquiv = Shrink.linearEquiv R E := rfl

end
end Shrink

/-! ### 3. Boundary specializations, type synonyms, and Nomizu–Yamaguti decompositions -/

private lemma cyclic_lie_lie {L : Type*} [LieRing L] (x y z : L) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  have h1 : ⁅⁅x, y⁆, z⁆ = -⁅⁅z, x⁆, y⁆ - ⁅⁅y, z⁆, x⁆ := by
    rw [← lie_skew ⁅x, y⁆ z, leibniz_lie z x y, ← lie_skew z y, lie_neg, ← lie_skew x ⁅y, z⁆]
    abel
  rw [h1]; abel

namespace LieYamagutiAlgebra
variable {R : Type u} {E : Type v} [CommRing R] [AddCommGroup E] [Module R E]
  [LieYamagutiAlgebra R E]

/-- Every torsion-free `LieYamagutiAlgebra` (`torsion = 0`) equips its `curvature` bracket with
`LinearMap.IsLieTripleSystem`. -/
theorem toLieTripleOfTorsionZero (hT : torsion (R := R) (E := E) = 0) :
    LinearMap.IsLieTripleSystem (curvature (R := R) (E := E)) :=
  ⟨curvature_self (R := R),
   fun x y z ↦ by
     have hb := bianchi_first (R := R) x y z
     simpa [hT] using hb,
   curvature_curvature (R := R)⟩

/-- Every curvature-free `LieYamagutiAlgebra` (`curvature = 0`) forms a `LieRing` under its
torsion bracket `⁅x, y⁆ = torsion x y`. -/
@[expose, instance_reducible]
def toLieRingOfCurvatureZero (hR : curvature (R := R) (E := E) = 0) : LieRing E where
  toAddCommGroup := ‹AddCommGroup E›
  bracket x y := torsion (R := R) x y
  add_lie x y z := by
    change torsion (R := R) (x + y) z = torsion (R := R) x z + torsion (R := R) y z; simp
  lie_add x y z := map_add (torsion (R := R) x) y z
  lie_self := torsion_self
  leibniz_lie x y z := by
    change torsion (R := R) x (torsion (R := R) y z) =
      torsion (R := R) (torsion (R := R) x y) z + torsion (R := R) y (torsion (R := R) x z)
    have hb := bianchi_first (R := R) x y z
    simp only [hR, LinearMap.zero_apply, zero_sub] at hb
    have h1 : torsion (R := R) (torsion (R := R) y z) x =
        -torsion (R := R) x (torsion (R := R) y z) := torsion_skew _ _
    have h2 : torsion (R := R) (torsion (R := R) z x) y =
        torsion (R := R) y (torsion (R := R) x z) := by
      rw [torsion_skew (R := R) _ y, torsion_skew (R := R) z x, map_neg, neg_neg]
    rw [h1, h2] at hb; exact eq_of_sub_eq_zero (by rw [← hb]; abel)

/-- Every curvature-free `LieYamagutiAlgebra` (`curvature = 0`) forms a `LieAlgebra R` under its
torsion bracket `⁅x, y⁆ = torsion x y`. -/
@[instance_reducible]
def toLieAlgebraOfCurvatureZero (hR : curvature (R := R) (E := E) = 0) :
    @LieAlgebra R E _ (toLieRingOfCurvatureZero hR) :=
  let _ : LieRing E := toLieRingOfCurvatureZero hR
  { toModule := ‹Module R E›, lie_smul := fun t x y ↦ map_smul (torsion (R := R) x) t y }

theorem bracket_toLieRingOfCurvatureZero (hR : curvature (R := R) (E := E) = 0) (x y : E) :
    @Bracket.bracket E E (toLieRingOfCurvatureZero hR).toBracket x y = torsion (R := R) x y := rfl

end LieYamagutiAlgebra

/-- Type synonym equipping any `R`-module `M` with the abelian Lie–Yamaguti algebra structure
(`torsion = 0`, `curvature = 0`). -/
@[expose] def AbelianLieYamaguti (M : Type v) : Type v := M

namespace AbelianLieYamaguti
/-- Canonical equivalence `M ≃ AbelianLieYamaguti M`. -/
@[expose] def of {M : Type v} : M ≃ AbelianLieYamaguti M := Equiv.refl M

instance instAddCommGroup {M : Type v} [AddCommGroup M] : AddCommGroup (AbelianLieYamaguti M) :=
  inferInstanceAs (AddCommGroup M)

instance instModule {R : Type u} {M : Type v} [Semiring R] [AddCommGroup M] [Module R M] :
    Module R (AbelianLieYamaguti M) := inferInstanceAs (Module R M)

instance instSubsingleton {M : Type v} [Subsingleton M] : Subsingleton (AbelianLieYamaguti M) :=
  inferInstanceAs (Subsingleton M)

instance instNontrivial {M : Type v} [Nontrivial M] : Nontrivial (AbelianLieYamaguti M) :=
  inferInstanceAs (Nontrivial M)

/-- Abelian `LieYamagutiAlgebra` instance on `AbelianLieYamaguti M`. -/
instance instLieYamagutiAlgebra {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] : LieYamagutiAlgebra R (AbelianLieYamaguti M) :=
  LieYamagutiAlgebra.abelian R (AbelianLieYamaguti M)

theorem torsion_eq_zero {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M] :
    LieYamagutiAlgebra.torsion (R := R) (E := AbelianLieYamaguti M) = 0 := neg_zero

theorem curvature_eq_zero {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M] :
    LieYamagutiAlgebra.curvature (R := R) (E := AbelianLieYamaguti M) = 0 := by
  ext; exact neg_zero

@[simp, grind =] theorem torsion_apply {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] (x y : AbelianLieYamaguti M) :
    LieYamagutiAlgebra.torsion (R := R) x y = 0 := neg_zero

@[simp, grind =] theorem curvature_apply {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] (x y z : AbelianLieYamaguti M) :
    LieYamagutiAlgebra.curvature (R := R) x y z = 0 := neg_zero

/-- `AbelianLieYamaguti M` satisfies `LieYamagutiAlgebra.IsAbelian`. -/
theorem isAbelian (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    LieYamagutiAlgebra.IsAbelian R (AbelianLieYamaguti M) :=
  ⟨torsion_eq_zero, curvature_eq_zero⟩

end AbelianLieYamaguti

namespace LinearMap
variable {R : Type u} {M₁ : Type v₁} {M₂ : Type v₂} {M₃ : Type v₃} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- Lifts any `R`-linear map `M₁ →ₗ[R] M₂` to a `LieYamagutiHom` on `AbelianLieYamaguti`. -/
@[expose] def toAbelianLieYamagutiHom (f : M₁ →ₗ[R] M₂) :
    LieYamagutiHom R (AbelianLieYamaguti M₁) (AbelianLieYamaguti M₂) :=
  ⟨f, fun _ _ ↦ map_zero f, fun _ _ _ ↦ map_zero f⟩

@[simp, grind =] theorem toAbelianLieYamagutiHom_apply (f : M₁ →ₗ[R] M₂)
    (x : AbelianLieYamaguti M₁) :
    toAbelianLieYamagutiHom f x = AbelianLieYamaguti.of (f (AbelianLieYamaguti.of.symm x)) := rfl

@[simp] theorem toAbelianLieYamagutiHom_id :
    toAbelianLieYamagutiHom (_root_.LinearMap.id : M₁ →ₗ[R] M₁) = LieYamagutiHom.id := rfl

@[simp] theorem toAbelianLieYamagutiHom_comp (f : M₂ →ₗ[R] M₃) (g : M₁ →ₗ[R] M₂) :
    toAbelianLieYamagutiHom (f.comp g) =
      (toAbelianLieYamagutiHom f).comp (toAbelianLieYamagutiHom g) := rfl

end LinearMap

/-- Type synonym equipping a Lie algebra `L` over `R` with the pure-curvature Lie–Yamaguti
structure `torsion = 0`, `curvature x y z = -⁅⁅x, y⁆, z⁆`. -/
@[expose] def CurvatureLieYamaguti (L : Type v) : Type v := L

namespace CurvatureLieYamaguti
/-- Canonical equivalence `L ≃ CurvatureLieYamaguti L`. -/
@[expose] def of {L : Type v} : L ≃ CurvatureLieYamaguti L := Equiv.refl L

instance instAddCommGroup {L : Type v} [AddCommGroup L] : AddCommGroup (CurvatureLieYamaguti L) :=
  inferInstanceAs (AddCommGroup L)

instance instModule {R : Type u} {L : Type v} [Semiring R] [AddCommGroup L] [Module R L] :
    Module R (CurvatureLieYamaguti L) := inferInstanceAs (Module R L)

instance instSubsingleton {L : Type v} [Subsingleton L] : Subsingleton (CurvatureLieYamaguti L) :=
  inferInstanceAs (Subsingleton L)

instance instNontrivial {L : Type v} [Nontrivial L] : Nontrivial (CurvatureLieYamaguti L) :=
  inferInstanceAs (Nontrivial L)

@[simp, grind =] theorem symm_of {L : Type v} (a : L) : of.symm (of a) = a := rfl

@[simp, grind =] theorem symm_zero {L : Type v} [AddCommGroup L] :
    of.symm (0 : CurvatureLieYamaguti L) = 0 := rfl

@[simp, grind =] theorem symm_add {L : Type v} [AddCommGroup L] (x y : CurvatureLieYamaguti L) :
    of.symm (x + y) = of.symm x + of.symm y := rfl

@[simp, grind =] theorem symm_neg {L : Type v} [AddCommGroup L] (x : CurvatureLieYamaguti L) :
    of.symm (-x) = -of.symm x := rfl

@[simp, grind =] theorem symm_smul {R : Type u} {L : Type v} [Semiring R] [AddCommGroup L]
    [Module R L] (c : R) (x : CurvatureLieYamaguti L) : of.symm (c • x) = c • of.symm x := rfl

section Lie
variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Canonical torsion-free `LieYamagutiAlgebra` structure on `CurvatureLieYamaguti L` with
`torsion = 0` and `curvature x y z = -⁅⁅x, y⁆, z⁆`. -/
instance instLieYamagutiAlgebra : LieYamagutiAlgebra R (CurvatureLieYamaguti L) where
  bracket := 0
  triple :=
    { toFun x := LinearMap.mk₂ R (fun y z ↦ of ⁅⁅of.symm x, of.symm y⁆, of.symm z⁆)
        (fun _ _ _ ↦ of.symm.injective <| by simp only [symm_add, symm_of, lie_add, add_lie])
        (fun _ _ _ ↦ of.symm.injective <| by simp only [symm_smul, symm_of, lie_smul, smul_lie])
        (fun _ _ _ ↦ of.symm.injective <| by simp only [symm_add, symm_of, lie_add])
        (fun _ _ _ ↦ of.symm.injective <| by simp only [symm_smul, symm_of, lie_smul])
      map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ of.symm.injective <| by
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply, symm_add, symm_of, add_lie]
      map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ of.symm.injective <| by
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, RingHom.id_apply, symm_smul, symm_of,
          smul_lie] }
  bracket_self _ := rfl
  triple_self _ _ := of.symm.injective <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply, symm_of, symm_zero, lie_self,
      zero_lie]
  cyclic_bracket_triple x y z := of.symm.injective <| by
    simp only [LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply,
      symm_add, symm_of, symm_zero, zero_add]
    exact cyclic_lie_lie (of.symm x) (of.symm y) (of.symm z)
  cyclic_triple_bracket _ _ _ _ := by simp only [LinearMap.zero_apply, map_zero, add_zero]
  triple_bracket _ _ _ _ := by simp only [LinearMap.zero_apply, map_zero, add_zero]
  triple_triple u v x y z := of.symm.injective <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply, symm_add, symm_of]
    rw [leibniz_lie ⁅of.symm u, of.symm v⁆ ⁅of.symm x, of.symm y⁆ (of.symm z),
      leibniz_lie ⁅of.symm u, of.symm v⁆ (of.symm x) (of.symm y), add_lie, add_assoc]

theorem torsion_eq_zero :
    LieYamagutiAlgebra.torsion (R := R) (E := CurvatureLieYamaguti L) = 0 := neg_zero

@[simp, grind =] theorem torsion_apply (x y : CurvatureLieYamaguti L) :
    LieYamagutiAlgebra.torsion (R := R) x y = 0 := neg_zero

@[simp, grind =] theorem curvature_apply (x y z : CurvatureLieYamaguti L) :
    LieYamagutiAlgebra.curvature (R := R) x y z = of (-⁅⁅of.symm x, of.symm y⁆, of.symm z⁆) :=
  rfl

/-- `curvature` on `CurvatureLieYamaguti L` satisfies `LinearMap.IsLieTripleSystem`. -/
theorem isLieTripleSystem_curvature :
    LinearMap.IsLieTripleSystem
      (LieYamagutiAlgebra.curvature (R := R) (E := CurvatureLieYamaguti L)) :=
  LieYamagutiAlgebra.toLieTripleOfTorsionZero torsion_eq_zero

end Lie
end CurvatureLieYamaguti

/-- Type synonym equipping a Lie algebra `L` over `R` with the pure-torsion Lie–Yamaguti structure
`torsion x y = -⁅x, y⁆` and `curvature = 0`. -/
@[expose] def TorsionLieYamaguti (L : Type v) : Type v := L

namespace TorsionLieYamaguti
/-- Canonical equivalence `L ≃ TorsionLieYamaguti L`. -/
@[expose] def of {L : Type v} : L ≃ TorsionLieYamaguti L := Equiv.refl L

instance instAddCommGroup {L : Type v} [AddCommGroup L] : AddCommGroup (TorsionLieYamaguti L) :=
  inferInstanceAs (AddCommGroup L)

instance instModule {R : Type u} {L : Type v} [Semiring R] [AddCommGroup L] [Module R L] :
    Module R (TorsionLieYamaguti L) := inferInstanceAs (Module R L)

instance instSubsingleton {L : Type v} [Subsingleton L] : Subsingleton (TorsionLieYamaguti L) :=
  inferInstanceAs (Subsingleton L)

instance instNontrivial {L : Type v} [Nontrivial L] : Nontrivial (TorsionLieYamaguti L) :=
  inferInstanceAs (Nontrivial L)

@[simp, grind =] theorem symm_of {L : Type v} (a : L) : of.symm (of a) = a := rfl

@[simp, grind =] theorem symm_zero {L : Type v} [AddCommGroup L] :
    of.symm (0 : TorsionLieYamaguti L) = 0 := rfl

@[simp, grind =] theorem symm_add {L : Type v} [AddCommGroup L] (x y : TorsionLieYamaguti L) :
    of.symm (x + y) = of.symm x + of.symm y := rfl

@[simp, grind =] theorem symm_sub {L : Type v} [AddCommGroup L] (x y : TorsionLieYamaguti L) :
    of.symm (x - y) = of.symm x - of.symm y := rfl

@[simp, grind =] theorem symm_neg {L : Type v} [AddCommGroup L] (x : TorsionLieYamaguti L) :
    of.symm (-x) = -of.symm x := rfl

@[simp, grind =] theorem symm_smul {R : Type u} {L : Type v} [Semiring R] [AddCommGroup L]
    [Module R L] (c : R) (x : TorsionLieYamaguti L) : of.symm (c • x) = c • of.symm x := rfl

section Lie
variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Canonical curvature-free `LieYamagutiAlgebra` structure on `TorsionLieYamaguti L` with
`torsion x y = -⁅x, y⁆` and `curvature = 0`. -/
instance instLieYamagutiAlgebra : LieYamagutiAlgebra R (TorsionLieYamaguti L) where
  bracket := LinearMap.mk₂ R (fun x y ↦ of ⁅of.symm x, of.symm y⁆)
    (fun _ _ _ ↦ of.symm.injective <| by simp only [symm_add, symm_of, add_lie])
    (fun _ _ _ ↦ of.symm.injective <| by simp only [symm_smul, symm_of, smul_lie])
    (fun _ _ _ ↦ of.symm.injective <| by simp only [symm_add, symm_of, lie_add])
    (fun _ _ _ ↦ of.symm.injective <| by simp only [symm_smul, symm_of, lie_smul])
  triple := 0
  bracket_self _ := of.symm.injective <| by
    simp only [LinearMap.mk₂_apply, symm_of, symm_zero, lie_self]
  triple_self _ _ := rfl
  cyclic_bracket_triple x y z := of.symm.injective <| by
    simp only [LinearMap.zero_apply, LinearMap.mk₂_apply, symm_add, symm_zero, symm_of, add_zero]
    exact cyclic_lie_lie (of.symm x) (of.symm y) (of.symm z)
  cyclic_triple_bracket _ _ _ _ := by simp only [LinearMap.zero_apply, add_zero]
  triple_bracket _ _ _ _ := by simp only [LinearMap.zero_apply, map_zero, add_zero]
  triple_triple _ _ _ _ _ := by simp only [LinearMap.zero_apply, add_zero]

@[simp, grind =] theorem torsion_apply (x y : TorsionLieYamaguti L) :
    LieYamagutiAlgebra.torsion (R := R) x y = of (-⁅of.symm x, of.symm y⁆) := rfl

theorem curvature_eq_zero :
    LieYamagutiAlgebra.curvature (R := R) (E := TorsionLieYamaguti L) = 0 := by
  ext; exact neg_zero

@[simp, grind =] theorem curvature_apply (x y z : TorsionLieYamaguti L) :
    LieYamagutiAlgebra.curvature (R := R) x y z = 0 := neg_zero

end Lie
end TorsionLieYamaguti

namespace LieHom
variable {R : Type u} {L₁ : Type v₁} {L₂ : Type v₂} {L₃ : Type v₃} [CommRing R]
  [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [LieRing L₃] [LieAlgebra R L₃]

/-- Lifts a Lie algebra homomorphism `L₁ →ₗ⁅R⁆ L₂` to a `LieTripleHom` on `CurvatureLieYamaguti`. -/
@[expose] def toCurvatureLieTripleHom (f : L₁ →ₗ⁅R⁆ L₂) :
    LieTripleHom
      (LieYamagutiAlgebra.curvature (R := R) (E := CurvatureLieYamaguti L₁))
      (LieYamagutiAlgebra.curvature (R := R) (E := CurvatureLieYamaguti L₂)) where
  toLinearMap := f.toLinearMap
  map_triple' x y z := CurvatureLieYamaguti.of.symm.injective <| by
    change f (-⁅⁅CurvatureLieYamaguti.of.symm x, CurvatureLieYamaguti.of.symm y⁆,
      CurvatureLieYamaguti.of.symm z⁆) =
      -⁅⁅f (CurvatureLieYamaguti.of.symm x), f (CurvatureLieYamaguti.of.symm y)⁆,
        f (CurvatureLieYamaguti.of.symm z)⁆
    rw [map_neg, f.map_lie, f.map_lie]

@[simp, grind =] theorem toCurvatureLieTripleHom_apply (f : L₁ →ₗ⁅R⁆ L₂)
    (x : CurvatureLieYamaguti L₁) :
    toCurvatureLieTripleHom f x = CurvatureLieYamaguti.of (f (CurvatureLieYamaguti.of.symm x)) :=
  rfl

@[simp] theorem toCurvatureLieTripleHom_id :
    toCurvatureLieTripleHom (_root_.LieHom.id : L₁ →ₗ⁅R⁆ L₁) =
      LieTripleHom.id
        (LieYamagutiAlgebra.curvature (R := R) (E := CurvatureLieYamaguti L₁)) := rfl

@[simp] theorem toCurvatureLieTripleHom_comp (f : L₂ →ₗ⁅R⁆ L₃) (g : L₁ →ₗ⁅R⁆ L₂) :
    toCurvatureLieTripleHom (f.comp g) =
      (toCurvatureLieTripleHom f).comp (toCurvatureLieTripleHom g) := rfl

/-- Lifts a Lie algebra homomorphism `L₁ →ₗ⁅R⁆ L₂` to a `LieYamagutiHom` on
`CurvatureLieYamaguti`. -/
@[expose] def toCurvatureLieYamagutiHom (f : L₁ →ₗ⁅R⁆ L₂) :
    LieYamagutiHom R (CurvatureLieYamaguti L₁) (CurvatureLieYamaguti L₂) where
  toLinearMap := f.toLinearMap
  map_bracket' _ _ := map_zero f
  map_triple' x y z := CurvatureLieYamaguti.of.symm.injective <| by
    change f ⁅⁅CurvatureLieYamaguti.of.symm x, CurvatureLieYamaguti.of.symm y⁆,
      CurvatureLieYamaguti.of.symm z⁆ =
      ⁅⁅f (CurvatureLieYamaguti.of.symm x), f (CurvatureLieYamaguti.of.symm y)⁆,
        f (CurvatureLieYamaguti.of.symm z)⁆
    rw [f.map_lie, f.map_lie]

@[simp, grind =] theorem toCurvatureLieYamagutiHom_apply (f : L₁ →ₗ⁅R⁆ L₂)
    (x : CurvatureLieYamaguti L₁) :
    toCurvatureLieYamagutiHom f x =
      CurvatureLieYamaguti.of (f (CurvatureLieYamaguti.of.symm x)) :=
  rfl

@[simp] theorem toCurvatureLieYamagutiHom_id :
    toCurvatureLieYamagutiHom (_root_.LieHom.id : L₁ →ₗ⁅R⁆ L₁) = LieYamagutiHom.id := rfl

@[simp] theorem toCurvatureLieYamagutiHom_comp (f : L₂ →ₗ⁅R⁆ L₃) (g : L₁ →ₗ⁅R⁆ L₂) :
    toCurvatureLieYamagutiHom (f.comp g) =
      (toCurvatureLieYamagutiHom f).comp (toCurvatureLieYamagutiHom g) := rfl

/-- Lifts a Lie algebra homomorphism `L₁ →ₗ⁅R⁆ L₂` to a `LieYamagutiHom` on
`TorsionLieYamaguti`. -/
@[expose] def toTorsionLieYamagutiHom (f : L₁ →ₗ⁅R⁆ L₂) :
    LieYamagutiHom R (TorsionLieYamaguti L₁) (TorsionLieYamaguti L₂) where
  toLinearMap := f.toLinearMap
  map_bracket' x y := TorsionLieYamaguti.of.symm.injective <| by
    change f ⁅TorsionLieYamaguti.of.symm x, TorsionLieYamaguti.of.symm y⁆ =
      ⁅f (TorsionLieYamaguti.of.symm x), f (TorsionLieYamaguti.of.symm y)⁆
    rw [f.map_lie]
  map_triple' _ _ _ := map_zero f

@[simp, grind =] theorem toTorsionLieYamagutiHom_apply (f : L₁ →ₗ⁅R⁆ L₂)
    (x : TorsionLieYamaguti L₁) :
    toTorsionLieYamagutiHom f x = TorsionLieYamaguti.of (f (TorsionLieYamaguti.of.symm x)) := rfl

@[simp] theorem toTorsionLieYamagutiHom_id :
    toTorsionLieYamagutiHom (_root_.LieHom.id : L₁ →ₗ⁅R⁆ L₁) = LieYamagutiHom.id := rfl

@[simp] theorem toTorsionLieYamagutiHom_comp (f : L₂ →ₗ⁅R⁆ L₃) (g : L₁ →ₗ⁅R⁆ L₂) :
    toTorsionLieYamagutiHom (f.comp g) =
      (toTorsionLieYamagutiHom f).comp (toTorsionLieYamagutiHom g) := rfl

end LieHom

namespace LieAlgebra.IsReductiveDecomposition

section Construction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable {H : LieSubalgebra R L} {P : Submodule R L}
variable (h : _root_.LieAlgebra.IsReductiveDecomposition H P)

private lemma lie_lie_eq_torsion_curvature (x y z : P) :
    ⁅⁅(x : L), (y : L)⁆, (z : L)⁆ =
      (((-h.torsionMap) ((-h.torsionMap) x y) z -
        h.isotropyRep (h.curvatureMap x y) z : P) : L) +
        (h.curvatureMap ((-h.torsionMap) x y) z : L) := by
  have hxy := h.torsionMap_sub_curvatureMap x y
  have hTz := h.torsionMap_sub_curvatureMap ((-h.torsionMap) x y) z
  rw [← hxy, sub_lie]
  have h1 : ⁅(h.torsionMap x y : L), (z : L)⁆ = -⁅(((-h.torsionMap) x y : P) : L), (z : L)⁆ := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, Submodule.coe_neg, neg_lie, neg_neg]
  rw [h1, ← hTz, ← h.coe_isotropyRep_apply]
  simp only [LinearMap.neg_apply, Submodule.coe_sub, Submodule.coe_neg]; abel

private lemma bianchi_split_eq_zero (x y z : P) :
    let T : P →ₗ[R] P →ₗ[R] P := -h.torsionMap
    let K : P →ₗ[R] P →ₗ[R] P →ₗ[R] P := LinearMap.compr₂ h.curvatureMap h.isotropyRep.toLinearMap
    (((T (T x y) z - K x y z) + (T (T y z) x - K y z x) + (T (T z x) y - K z x y) : P) : L) +
      ((h.curvatureMap (T x y) z + h.curvatureMap (T y z) x +
        h.curvatureMap (T z x) y : H) : L) = 0 := by
  intro T K
  have hsum := cyclic_lie_lie (x : L) (y : L) (z : L)
  rw [lie_lie_eq_torsion_curvature h x y z, lie_lie_eq_torsion_curvature h y z x,
    lie_lie_eq_torsion_curvature h z x y] at hsum
  change (((T (T x y) z - h.isotropyRep (h.curvatureMap x y) z : P) : L) +
      ((T (T y z) x - h.isotropyRep (h.curvatureMap y z) x : P) : L) +
      ((T (T z x) y - h.isotropyRep (h.curvatureMap z x) y : P) : L)) +
    ((h.curvatureMap (T x y) z : L) + (h.curvatureMap (T y z) x : L) +
      (h.curvatureMap (T z x) y : L)) = 0
  dsimp only [T] at hsum ⊢
  rw [← hsum]; abel

/-- **Nomizu–Yamaguti reductive decomposition construction**: every reductive decomposition
`h : IsReductiveDecomposition H P` of a Lie algebra `L` over `R` equips `P` with a canonical
`LieYamagutiAlgebra R P` structure having `torsion = -h.torsionMap` and
`curvature z₁ z₂ = h.isotropyRep (h.curvatureMap z₁ z₂)`. -/
@[expose, instance_reducible]
noncomputable def lieYamagutiAlgebra : LieYamagutiAlgebra R P where
  bracket := h.torsionMap
  triple := LinearMap.compr₂ h.curvatureMap (-h.isotropyRep.toLinearMap)
  bracket_self := h.torsionMap_self
  triple_self x z := by
    simp only [LinearMap.compr₂_apply, h.curvatureMap_self, map_zero, LinearMap.zero_apply]
  cyclic_bracket_triple x y z := by
    have hr := congrArg h.projRight (bianchi_split_eq_zero h x y z)
    rw [map_add, h.projRight_coe_right, h.projRight_coe_left, add_zero, map_zero] at hr
    simp only [LinearMap.compr₂_apply, LinearMap.neg_apply, map_neg, neg_neg] at hr ⊢
    abel_nf at hr ⊢
    exact hr
  cyclic_triple_bracket x y z d := by
    have hl := congrArg h.projLeft (bianchi_split_eq_zero h x y z)
    rw [map_add, h.projLeft_coe_right, h.projLeft_coe_left, zero_add, map_zero] at hl
    have hd := congrArg (fun a : H ↦ h.isotropyRep a d) hl
    simp only [LinearMap.compr₂_apply, _root_.LieHom.coe_toLinearMap, map_add, map_neg,
      LinearMap.add_apply, LinearMap.neg_apply, map_zero, LinearMap.zero_apply] at hd ⊢
    abel_nf at hd ⊢
    exact hd
  triple_bracket a b x y := by
    simp only [LinearMap.neg_apply, LinearMap.compr₂_apply, _root_.LieHom.coe_toLinearMap,
      h.isotropyRep_torsionMap, map_neg, neg_add]
  triple_triple u v x y z := by
    simp only [LinearMap.neg_apply, LinearMap.compr₂_apply, map_neg, neg_neg]
    have hcomm := LinearMap.congr_fun
      (h.isotropyRep.map_lie (h.curvatureMap u v) (h.curvatureMap x y)) z
    change h.isotropyRep ⁅h.curvatureMap u v, h.curvatureMap x y⁆ z =
      h.isotropyRep (h.curvatureMap u v) (h.isotropyRep (h.curvatureMap x y) z) -
        h.isotropyRep (h.curvatureMap x y) (h.isotropyRep (h.curvatureMap u v) z) at hcomm
    rw [h.lie_curvatureMap (h.curvatureMap u v) x y, map_add, LinearMap.add_apply] at hcomm
    exact eq_add_of_sub_eq hcomm.symm

theorem torsion_lieYamagutiAlgebra_eq :
    @LieYamagutiAlgebra.torsion R P _ _ _ (lieYamagutiAlgebra h) = -h.torsionMap := rfl

theorem curvature_lieYamagutiAlgebra_apply (z₁ z₂ : P) :
    @LieYamagutiAlgebra.curvature R P _ _ _ (lieYamagutiAlgebra h) z₁ z₂ =
      h.isotropyRep (h.curvatureMap z₁ z₂) := by
  ext z
  exact neg_neg _

/-- Coercing `torsion z₁ z₂` on `lieYamagutiAlgebra h` into `L` yields
`-(h.projRight ⁅z₁, z₂⁆ : L)`. -/
theorem coe_torsion_lieYamagutiAlgebra_apply (z₁ z₂ : P) :
    ((@LieYamagutiAlgebra.torsion R P _ _ _ (lieYamagutiAlgebra h) z₁ z₂ : P) : L) =
      -(h.projRight ⁅(z₁ : L), (z₂ : L)⁆ : L) := rfl

/-- Coercing `curvature z₁ z₂ z` on `lieYamagutiAlgebra h` into `L` yields
`-⁅(h.projLeft ⁅z₁, z₂⁆ : L), z⁆`. -/
theorem coe_curvature_lieYamagutiAlgebra_apply (z₁ z₂ z : P) :
    ((@LieYamagutiAlgebra.curvature R P _ _ _ (lieYamagutiAlgebra h) z₁ z₂ z : P) : L) =
      -⁅(h.projLeft ⁅(z₁ : L), (z₂ : L)⁆ : L), (z : L)⁆ := by
  rw [curvature_lieYamagutiAlgebra_apply]
  change (h.isotropyRep (h.curvatureMap z₁ z₂) z : L) = _
  rw [h.coe_isotropyRep_apply, h.curvatureMap_apply, NegMemClass.coe_neg, neg_lie]

/-- The torsion of `lieYamagutiAlgebra h` vanishes iff `(H, P)` is a symmetric decomposition. -/
theorem torsion_lieYamagutiAlgebra_eq_zero_iff_isSymmetricDecomposition :
    @LieYamagutiAlgebra.torsion R P _ _ _ (lieYamagutiAlgebra h) = 0 ↔
      _root_.LieAlgebra.IsSymmetricDecomposition H P :=
  torsion_lieYamagutiAlgebra_eq h ▸
    (neg_eq_zero (a := h.torsionMap)).trans h.torsionMap_eq_zero_iff_isSymmetricDecomposition

end Construction

section Functoriality
variable {R : Type u} {L₁ : Type v₁} {L₂ : Type v₂} {L₃ : Type v₃} [CommRing R]
  [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [LieRing L₃] [LieAlgebra R L₃]
  {H₁ : LieSubalgebra R L₁} {P₁ : Submodule R L₁}
  {H₂ : LieSubalgebra R L₂} {P₂ : Submodule R L₂}
  {H₃ : LieSubalgebra R L₃} {P₃ : Submodule R L₃}

/-- Left-projection equivariance `(h₂.projLeft (φ x) : L₂) = φ (h₁.projLeft x)` for a Lie algebra
homomorphism `φ` preserving reductive decompositions. -/
theorem coe_projLeft_map (h₁ : _root_.LieAlgebra.IsReductiveDecomposition H₁ P₁)
    (h₂ : _root_.LieAlgebra.IsReductiveDecomposition H₂ P₂) (φ : L₁ →ₗ⁅R⁆ L₂)
    (hH : ∀ y ∈ H₁, φ y ∈ H₂) (hP : ∀ z ∈ P₁, φ z ∈ P₂) (x : L₁) :
    (h₂.projLeft (φ x) : L₂) = φ (h₁.projLeft x) := by
  conv_lhs => rw [← h₁.projLeft_add_projRight x]
  rw [map_add, map_add, h₂.projLeft_apply_of_mem_left (hH _ (h₁.projLeft x).2),
    h₂.projLeft_apply_of_mem_right (hP _ (h₁.projRight x).2), add_zero]

/-- Right-projection equivariance `(h₂.projRight (φ x) : L₂) = φ (h₁.projRight x)` for a Lie
algebra homomorphism `φ` preserving reductive decompositions. -/
theorem coe_projRight_map (h₁ : _root_.LieAlgebra.IsReductiveDecomposition H₁ P₁)
    (h₂ : _root_.LieAlgebra.IsReductiveDecomposition H₂ P₂) (φ : L₁ →ₗ⁅R⁆ L₂)
    (hH : ∀ y ∈ H₁, φ y ∈ H₂) (hP : ∀ z ∈ P₁, φ z ∈ P₂) (x : L₁) :
    (h₂.projRight (φ x) : L₂) = φ (h₁.projRight x) := by
  conv_lhs => rw [← h₁.projLeft_add_projRight x]
  rw [map_add, map_add, h₂.projRight_apply_of_mem_left (hH _ (h₁.projLeft x).2),
    h₂.projRight_apply_of_mem_right (hP _ (h₁.projRight x).2), zero_add]

/-- Functorial `LieYamagutiHom` induced on reductive complements `P₁ → P₂` by a Lie algebra
homomorphism `φ : L₁ →ₗ⁅R⁆ L₂` mapping `H₁` into `H₂` and `P₁` into `P₂`. -/
noncomputable def mapLieYamagutiHom (h₁ : _root_.LieAlgebra.IsReductiveDecomposition H₁ P₁)
    (h₂ : _root_.LieAlgebra.IsReductiveDecomposition H₂ P₂) (φ : L₁ →ₗ⁅R⁆ L₂)
    (hH : ∀ y ∈ H₁, φ y ∈ H₂) (hP : ∀ z ∈ P₁, φ z ∈ P₂) :
    @LieYamagutiHom R P₁ P₂ _ _ _ (lieYamagutiAlgebra h₁) _ _ (lieYamagutiAlgebra h₂) :=
  let _ := lieYamagutiAlgebra h₁; let _ := lieYamagutiAlgebra h₂
  LieYamagutiHom.mkOfTorsionCurvature
    (LinearMap.codRestrict P₂ (φ.toLinearMap.comp P₁.subtype) fun z ↦ by simpa using hP z z.2)
    (fun z₁ z₂ ↦ Subtype.ext <| by
      simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, _root_.LieHom.coe_toLinearMap,
        Submodule.coe_subtype, coe_torsion_lieYamagutiAlgebra_apply h₁,
        coe_torsion_lieYamagutiAlgebra_apply h₂, map_neg, ← φ.map_lie,
        coe_projRight_map h₁ h₂ φ hH hP])
    (fun z₁ z₂ z ↦ Subtype.ext <| by
      simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, _root_.LieHom.coe_toLinearMap,
        Submodule.coe_subtype, coe_curvature_lieYamagutiAlgebra_apply h₁,
        coe_curvature_lieYamagutiAlgebra_apply h₂, map_neg]
      rw [φ.map_lie, ← φ.map_lie (z₁ : L₁) (z₂ : L₁), coe_projLeft_map h₁ h₂ φ hH hP])

@[simp, grind =] theorem mapLieYamagutiHom_apply
    (h₁ : _root_.LieAlgebra.IsReductiveDecomposition H₁ P₁)
    (h₂ : _root_.LieAlgebra.IsReductiveDecomposition H₂ P₂) (φ : L₁ →ₗ⁅R⁆ L₂)
    (hH : ∀ y ∈ H₁, φ y ∈ H₂) (hP : ∀ z ∈ P₁, φ z ∈ P₂) (z : P₁) :
    mapLieYamagutiHom h₁ h₂ φ hH hP z = (⟨φ z, hP z z.2⟩ : P₂) :=
  Subtype.ext (LinearMap.codRestrict_apply P₂ (φ.toLinearMap.comp P₁.subtype) z)

theorem coe_mapLieYamagutiHom_apply (h₁ : _root_.LieAlgebra.IsReductiveDecomposition H₁ P₁)
    (h₂ : _root_.LieAlgebra.IsReductiveDecomposition H₂ P₂) (φ : L₁ →ₗ⁅R⁆ L₂)
    (hH : ∀ y ∈ H₁, φ y ∈ H₂) (hP : ∀ z ∈ P₁, φ z ∈ P₂) (z : P₁) :
    (mapLieYamagutiHom h₁ h₂ φ hH hP z : L₂) = φ z :=
  LinearMap.codRestrict_apply P₂ (φ.toLinearMap.comp P₁.subtype) z

@[simp] theorem mapLieYamagutiHom_id (h₁ : _root_.LieAlgebra.IsReductiveDecomposition H₁ P₁)
    (hH : ∀ y ∈ H₁, (_root_.LieHom.id : L₁ →ₗ⁅R⁆ L₁) y ∈ H₁)
    (hP : ∀ z ∈ P₁, (_root_.LieHom.id : L₁ →ₗ⁅R⁆ L₁) z ∈ P₁) :
    mapLieYamagutiHom h₁ h₁ (_root_.LieHom.id : L₁ →ₗ⁅R⁆ L₁) hH hP =
      @LieYamagutiHom.id R P₁ _ _ _ (lieYamagutiAlgebra h₁) := by
  let _ := lieYamagutiAlgebra h₁; ext z; rfl

/-- Functoriality of `mapLieYamagutiHom` under composition of splitting-preserving Lie homs. -/
theorem mapLieYamagutiHom_comp (h₁ : _root_.LieAlgebra.IsReductiveDecomposition H₁ P₁)
    (h₂ : _root_.LieAlgebra.IsReductiveDecomposition H₂ P₂)
    (h₃ : _root_.LieAlgebra.IsReductiveDecomposition H₃ P₃)
    (ψ : L₂ →ₗ⁅R⁆ L₃) (φ : L₁ →ₗ⁅R⁆ L₂)
    (hH₂₃ : ∀ y ∈ H₂, ψ y ∈ H₃) (hP₂₃ : ∀ z ∈ P₂, ψ z ∈ P₃)
    (hH₁₂ : ∀ y ∈ H₁, φ y ∈ H₂) (hP₁₂ : ∀ z ∈ P₁, φ z ∈ P₂)
    (hH₁₃ : ∀ y ∈ H₁, (ψ.comp φ) y ∈ H₃) (hP₁₃ : ∀ z ∈ P₁, (ψ.comp φ) z ∈ P₃) :
    mapLieYamagutiHom h₁ h₃ (ψ.comp φ) hH₁₃ hP₁₃ =
      @LieYamagutiHom.comp R P₁ P₂ P₃ _ _ _ (lieYamagutiAlgebra h₁) _ _ (lieYamagutiAlgebra h₂)
        _ _ (lieYamagutiAlgebra h₃)
        (mapLieYamagutiHom h₂ h₃ ψ hH₂₃ hP₂₃) (mapLieYamagutiHom h₁ h₂ φ hH₁₂ hP₁₂) := by
  let _ := lieYamagutiAlgebra h₁; let _ := lieYamagutiAlgebra h₂; let _ := lieYamagutiAlgebra h₃
  ext z; rfl

end Functoriality
end LieAlgebra.IsReductiveDecomposition

/-! ### 4. Concrete `[Nontrivial R]` separation witnesses -/

namespace LieYamagutiAlgebra

/-- Explicit rank-4 free `R`-module `R × (R × R × R)` equipped with the central-extended Euclidean
Lie bracket `⁅(a, m₁, m₂, m₃), (b, n₁, n₂, n₃)⁆ =
(m₁ * n₂ - m₂ * n₁, a * n₂ - b * m₂, b * m₁ - a * n₁, m₁ * n₂ - m₂ * n₁)`. -/
@[expose] def mixedWitnessLie (R : Type u) : Type u := R × (R × R × R)

namespace mixedWitnessLie
/-- Canonical equivalence `(R × R × R × R) ≃ mixedWitnessLie R`. -/
@[expose] def of {R : Type u} : (R × R × R × R) ≃ mixedWitnessLie R := Equiv.refl _

/-- Constructs a quadruple `(a, m₁, m₂, m₃)` in `mixedWitnessLie R`. -/
@[expose] def mk {R : Type u} (a m₁ m₂ m₃ : R) : mixedWitnessLie R := of (a, m₁, m₂, m₃)

@[simp] theorem symm_of {R : Type u} (p : R × R × R × R) : of.symm (of p) = p := rfl

section Algebra
variable {R : Type u} [CommRing R]
instance instAddCommGroup : AddCommGroup (mixedWitnessLie R) :=
  inferInstanceAs (AddCommGroup (R × R × R × R))

instance instModule : Module R (mixedWitnessLie R) :=
  inferInstanceAs (Module R (R × R × R × R))

instance instModuleFree : Module.Free R (mixedWitnessLie R) :=
  inferInstanceAs (Module.Free R (R × R × R × R))

instance instModuleFinite : Module.Finite R (mixedWitnessLie R) :=
  inferInstanceAs (Module.Finite R (R × R × R × R))

@[simp] theorem symm_zero : of.symm (0 : mixedWitnessLie R) = 0 := rfl

@[simp] theorem symm_add (u v : mixedWitnessLie R) : of.symm (u + v) = of.symm u + of.symm v := rfl

@[simp] theorem symm_neg (u : mixedWitnessLie R) : of.symm (-u) = -of.symm u := rfl

@[simp] theorem symm_smul (t : R) (u : mixedWitnessLie R) : of.symm (t • u) = t • of.symm u := rfl

/-- Explicit Lie bracket on `mixedWitnessLie R`. -/
instance instBracket : Bracket (mixedWitnessLie R) (mixedWitnessLie R) where
  bracket u v :=
    let p := of.symm u; let q := of.symm v
    of (p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1, p.1 * q.2.2.1 - q.1 * p.2.2.1,
      q.1 * p.2.1 - p.1 * q.2.1, p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1)

@[simp, grind =] theorem bracket_mk (a m₁ m₂ m₃ b n₁ n₂ n₃ : R) :
    ⁅mk a m₁ m₂ m₃, mk b n₁ n₂ n₃⁆ =
      mk (m₁ * n₂ - m₂ * n₁) (a * n₂ - b * m₂) (b * m₁ - a * n₁) (m₁ * n₂ - m₂ * n₁) := rfl

private lemma symm_bracket (u v : mixedWitnessLie R) :
    of.symm ⁅u, v⁆ =
      ((of.symm u).2.1 * (of.symm v).2.2.1 - (of.symm u).2.2.1 * (of.symm v).2.1,
        (of.symm u).1 * (of.symm v).2.2.1 - (of.symm v).1 * (of.symm u).2.2.1,
        (of.symm v).1 * (of.symm u).2.1 - (of.symm u).1 * (of.symm v).2.1,
        (of.symm u).2.1 * (of.symm v).2.2.1 - (of.symm u).2.2.1 * (of.symm v).2.1) := rfl

/-- `mixedWitnessLie R` is a Lie ring. -/
instance instLieRing : LieRing (mixedWitnessLie R) where
  add_lie _ _ _ := of.symm.injective <| by
    ext <;> (simp only [symm_bracket, symm_add, Prod.fst_add, Prod.snd_add]; ring)
  lie_add _ _ _ := of.symm.injective <| by
    ext <;> (simp only [symm_bracket, symm_add, Prod.fst_add, Prod.snd_add]; ring)
  lie_self _ := of.symm.injective <| by
    ext <;> (simp only [symm_bracket, symm_zero, Prod.fst_zero, Prod.snd_zero]; ring)
  leibniz_lie _ _ _ := of.symm.injective <| by
    ext <;> (simp only [symm_bracket, symm_add, Prod.fst_add, Prod.snd_add]; ring)

/-- `mixedWitnessLie R` is a Lie `R`-algebra. -/
instance instLieAlgebra : LieAlgebra R (mixedWitnessLie R) where
  lie_smul _ _ _ := of.symm.injective <| by
    ext <;> (simp only [symm_bracket, symm_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

variable (R) in
/-- Isotropy Lie subalgebra `H = R × 0` of `mixedWitnessLie R`. -/
def leftSubalgebra : LieSubalgebra R (mixedWitnessLie R) where
  __ := LinearMap.ker (LinearMap.snd R R (R × R × R))
  lie_mem' {u v} hu hv := by
    have hu1 : (of.symm u).2.1 = 0 := congrArg Prod.fst (hu : (of.symm u).2 = 0)
    have hu2 : (of.symm u).2.2.1 = 0 := congrArg (·.2.1) (hu : (of.symm u).2 = 0)
    have hv1 : (of.symm v).2.1 = 0 := congrArg Prod.fst (hv : (of.symm v).2 = 0)
    have hv2 : (of.symm v).2.2.1 = 0 := congrArg (·.2.1) (hv : (of.symm v).2 = 0)
    change (of.symm ⁅u, v⁆).2 = 0
    ext <;> (simp only [symm_bracket, hu1, hu2, hv1, hv2, Prod.fst_zero, Prod.snd_zero]; ring)

variable (R) in
/-- Reductive complement submodule `P = 0 × R³` of `mixedWitnessLie R`. -/
def rightSubmodule : Submodule R (mixedWitnessLie R) :=
  LinearMap.ker (LinearMap.fst R R (R × R × R))

@[simp, grind =] theorem mem_leftSubalgebra_iff {u : mixedWitnessLie R} :
    u ∈ leftSubalgebra R ↔ (of.symm u).2 = 0 := Iff.rfl

@[simp, grind =] theorem mem_rightSubmodule_iff {u : mixedWitnessLie R} :
    u ∈ rightSubmodule R ↔ (of.symm u).1 = 0 := Iff.rfl

variable (R) in
/-- `(leftSubalgebra R, rightSubmodule R)` (`H = R × 0`, `P = 0 × R³`) is a reductive decomposition
of `mixedWitnessLie R`. -/
theorem isReductiveDecomposition :
    _root_.LieAlgebra.IsReductiveDecomposition (leftSubalgebra R) (rightSubmodule R) := by
  refine ⟨⟨Submodule.disjoint_def.mpr fun u huH huP ↦ of.symm.injective (Prod.ext huP huH),
    codisjoint_iff.mpr <| eq_top_iff.mpr fun u _ ↦ Submodule.mem_sup.mpr
      ⟨of ((of.symm u).1, 0), rfl, of (0, (of.symm u).2), rfl,
        of.symm.injective (Prod.ext (add_zero _) (zero_add _))⟩⟩, fun u hu _ _ ↦ ?_⟩
  rw [mem_leftSubalgebra_iff] at hu; rw [mem_rightSubmodule_iff]
  have hu1 : (of.symm u).2.1 = 0 := congrArg Prod.fst hu
  have hu2 : (of.symm u).2.2.1 = 0 := congrArg (·.2.1) hu
  simp only [symm_bracket, hu1, hu2]; ring

private lemma projLeft_mixed (u : mixedWitnessLie R) :
    (((isReductiveDecomposition R).projLeft u : leftSubalgebra R) : mixedWitnessLie R) =
      of ((of.symm u).1, 0) := by
  have hsplit : u = of ((of.symm u).1, 0) + of (0, (of.symm u).2) :=
    of.symm.injective (Prod.ext (add_zero _).symm (zero_add _).symm)
  conv_lhs => rw [hsplit]
  rw [map_add, Submodule.coe_add,
    (isReductiveDecomposition R).projLeft_apply_of_mem_left (mem_leftSubalgebra_iff.mpr rfl),
    (isReductiveDecomposition R).projLeft_apply_of_mem_right (mem_rightSubmodule_iff.mpr rfl),
    ZeroMemClass.coe_zero, add_zero]

private lemma projRight_mixed (u : mixedWitnessLie R) :
    (((isReductiveDecomposition R).projRight u : rightSubmodule R) : mixedWitnessLie R) =
      of (0, (of.symm u).2) := by
  have hsplit : u = of ((of.symm u).1, 0) + of (0, (of.symm u).2) :=
    of.symm.injective (Prod.ext (add_zero _).symm (zero_add _).symm)
  conv_lhs => rw [hsplit]
  rw [map_add, Submodule.coe_add,
    (isReductiveDecomposition R).projRight_apply_of_mem_left (mem_leftSubalgebra_iff.mpr rfl),
    (isReductiveDecomposition R).projRight_apply_of_mem_right (mem_rightSubmodule_iff.mpr rfl),
    Submodule.coe_zero, zero_add]

variable (R) in
/-- **Mixed torsion-and-curvature separation witness**: over any nontrivial commutative ring `R`,
the reductive decomposition `(H = R × 0, P = 0 × R³)` of `mixedWitnessLie R` induces a
`LieYamagutiAlgebra` on `P` with `torsion ≠ 0 ∧ curvature ≠ 0`. -/
theorem torsion_ne_zero_and_curvature_ne_zero [Nontrivial R] :
    let h := isReductiveDecomposition R
    @LieYamagutiAlgebra.torsion R (rightSubmodule R) _ _ _
        (LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra h) ≠ 0 ∧
      @LieYamagutiAlgebra.curvature R (rightSubmodule R) _ _ _
        (LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra h) ≠ 0 := by
  intro h; let _ := LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra h
  let e1 : rightSubmodule R := ⟨mk 0 1 0 0, rfl⟩
  let e2 : rightSubmodule R := ⟨mk 0 0 1 0, rfl⟩
  refine ⟨fun hT ↦ ?_, fun hK ↦ ?_⟩
  · have hval := congrArg (fun p : rightSubmodule R ↦ (of.symm (p : mixedWitnessLie R)).2.2.2)
      (LinearMap.congr_fun₂ hT e1 e2)
    rw [LieAlgebra.IsReductiveDecomposition.coe_torsion_lieYamagutiAlgebra_apply h] at hval
    change (of.symm (-((h.projRight ⁅mk 0 1 0 0, mk 0 0 1 0⁆ : rightSubmodule R) :
      mixedWitnessLie R))).2.2.2 = (0 : R) at hval
    rw [bracket_mk, projRight_mixed] at hval
    simp only [mk, symm_neg, symm_of, Prod.snd_neg, mul_one, mul_zero, sub_zero] at hval
    exact one_ne_zero (neg_eq_zero.mp hval)
  · have hval := congrArg (fun p : rightSubmodule R ↦ (of.symm (p : mixedWitnessLie R)).2.2.1)
      (LinearMap.congr_fun (LinearMap.congr_fun₂ hK e1 e2) e1)
    rw [LieAlgebra.IsReductiveDecomposition.coe_curvature_lieYamagutiAlgebra_apply h] at hval
    change (of.symm (-⁅((h.projLeft ⁅mk 0 1 0 0, mk 0 0 1 0⁆ : leftSubalgebra R) :
      mixedWitnessLie R), mk 0 1 0 0⁆)).2.2.1 = (0 : R) at hval
    rw [bracket_mk, projLeft_mixed] at hval
    have hproj : of ((of.symm (mk (1 * 1 - 0 * 0) (0 * 1 - 0 * 0) (0 * 1 - 0 * 0)
        (1 * 1 - 0 * 0))).1, (0 : R × R × R)) = mk 1 0 0 0 := by
      apply of.symm.injective; simp only [mk, symm_of, mul_one, mul_zero, sub_zero]; rfl
    rw [hproj, bracket_mk] at hval
    simp only [mk, symm_neg, symm_of, Prod.snd_neg, Prod.fst_neg, mul_one, mul_zero, sub_zero,
      zero_sub, neg_neg] at hval
    exact one_ne_zero hval
end Algebra
end mixedWitnessLie

section SeparationWitnesses
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Pure-torsion separation witness**: over any nontrivial commutative ring `R`, `(⊥, ⊤)` on
`TauCeti.heisenberg R` yields a Lie–Yamaguti algebra with `torsion ≠ 0 ∧ curvature = 0`. -/
theorem heisenberg_bot_top_torsion_ne_zero_and_curvature_eq_zero (R : Type u) [CommRing R]
    [Nontrivial R] :
    let h := _root_.LieAlgebra.isReductiveDecomposition_bot_top (R := R) (L := TauCeti.heisenberg R)
    @LieYamagutiAlgebra.torsion R (⊤ : Submodule R (TauCeti.heisenberg R)) _ _ _
        (LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra h) ≠ 0 ∧
      @LieYamagutiAlgebra.curvature R (⊤ : Submodule R (TauCeti.heisenberg R)) _ _ _
        (LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra h) = 0 := by
  intro h; let _ := LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra h
  refine ⟨fun hT ↦ ?_, LinearMap.ext fun z₁ ↦ LinearMap.ext fun z₂ ↦ LinearMap.ext fun z ↦
    Subtype.ext ?_⟩
  · have hxy := congrArg (fun p : (⊤ : Submodule R (TauCeti.heisenberg R)) ↦
        (p : TauCeti.heisenberg R))
      (LinearMap.congr_fun₂ hT ⟨TauCeti.heisenbergX R, Submodule.mem_top⟩
        ⟨TauCeti.heisenbergY R, Submodule.mem_top⟩)
    rw [LieAlgebra.IsReductiveDecomposition.coe_torsion_lieYamagutiAlgebra_apply h] at hxy
    simp only [TauCeti.lie_heisenbergX_heisenbergY,
      h.projRight_apply_of_mem_right Submodule.mem_top, LinearMap.zero_apply,
      Submodule.coe_zero, neg_eq_zero] at hxy
    exact TauCeti.heisenbergZ_ne_zero hxy
  · rw [LieAlgebra.IsReductiveDecomposition.coe_curvature_lieYamagutiAlgebra_apply h]
    simp only [LinearMap.zero_apply, Submodule.coe_zero]
    have hbot : ((h.projLeft ⁅(z₁ : TauCeti.heisenberg R), (z₂ : TauCeti.heisenberg R)⁆ :
        (⊥ : LieSubalgebra R (TauCeti.heisenberg R))) : TauCeti.heisenberg R) = 0 :=
      (LieSubalgebra.mem_bot _).mp (h.projLeft _).2
    rw [hbot, zero_lie, neg_zero]

/-- **Pure-curvature separation witness**: over any nontrivial commutative ring `R`,
`CurvatureLieYamaguti (Matrix (Fin 3) (Fin 3) R)` satisfies `torsion = 0 ∧ curvature ≠ 0`. -/
theorem matrix_fin3_torsion_eq_zero_and_curvature_ne_zero (R : Type u) [CommRing R]
    [Nontrivial R] :
    LieYamagutiAlgebra.torsion (R := R) (E := CurvatureLieYamaguti (Matrix (Fin 3) (Fin 3) R)) =
        0 ∧
      LieYamagutiAlgebra.curvature (R := R)
        (E := CurvatureLieYamaguti (Matrix (Fin 3) (Fin 3) R)) ≠ 0 := by
  refine ⟨CurvatureLieYamaguti.torsion_eq_zero, fun hK ↦ ?_⟩
  let e01 := CurvatureLieYamaguti.of (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : R))
  let e12 := CurvatureLieYamaguti.of (Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : R))
  let e20 := CurvatureLieYamaguti.of (Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : R))
  have heval := congrArg (fun M : CurvatureLieYamaguti (Matrix (Fin 3) (Fin 3) R) ↦
      CurvatureLieYamaguti.of.symm M (2 : Fin 3) (2 : Fin 3))
    (LinearMap.congr_fun (LinearMap.congr_fun₂ hK e01 e12) e20)
  rw [CurvatureLieYamaguti.curvature_apply] at heval
  simp only [e01, e12, e20, CurvatureLieYamaguti.symm_of, LinearMap.zero_apply,
    CurvatureLieYamaguti.symm_zero, Matrix.zero_apply, Matrix.neg_apply,
    LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.single_apply, Fin.isValue] at heval
  simp at heval

/-- Over every nontrivial commutative ring `R`, all three nontrivial regimes of Lie–Yamaguti
algebras (`torsion ≠ 0 ∧ curvature = 0`, `torsion = 0 ∧ curvature ≠ 0`, and
`torsion ≠ 0 ∧ curvature ≠ 0`) are inhabited in universe `u`. -/
theorem exists_torsion_curvature_regimes (R : Type u) [CommRing R] [Nontrivial R] :
    (∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E) (inst : LieYamagutiAlgebra R E),
      @LieYamagutiAlgebra.torsion R E _ _ _ inst ≠ 0 ∧
        @LieYamagutiAlgebra.curvature R E _ _ _ inst = 0) ∧
    (∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E) (inst : LieYamagutiAlgebra R E),
      @LieYamagutiAlgebra.torsion R E _ _ _ inst = 0 ∧
        @LieYamagutiAlgebra.curvature R E _ _ _ inst ≠ 0) ∧
    (∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E) (inst : LieYamagutiAlgebra R E),
      @LieYamagutiAlgebra.torsion R E _ _ _ inst ≠ 0 ∧
        @LieYamagutiAlgebra.curvature R E _ _ _ inst ≠ 0) :=
  ⟨⟨_, _, _, LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra
      (_root_.LieAlgebra.isReductiveDecomposition_bot_top (R := R) (L := TauCeti.heisenberg R)),
    heisenberg_bot_top_torsion_ne_zero_and_curvature_eq_zero R⟩,
   ⟨CurvatureLieYamaguti (Matrix (Fin 3) (Fin 3) R), inferInstance, inferInstance, inferInstance,
    matrix_fin3_torsion_eq_zero_and_curvature_ne_zero R⟩,
   ⟨_, _, _, LieAlgebra.IsReductiveDecomposition.lieYamagutiAlgebra
      (mixedWitnessLie.isReductiveDecomposition R),
    mixedWitnessLie.torsion_ne_zero_and_curvature_ne_zero R⟩⟩
end SeparationWitnesses

end LieYamagutiAlgebra

end PaperLib
