module

public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Basic
public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.ProjectiveBundle
public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Trivialization

/-!
# Unit Degree-Scaling on `Proj` and Invertible-Sheaf Twists of Graded Algebras

This module provides the foundational algebraic and sheaf-theoretic constructions underlying twist
invariance for relative `Proj`:

1. **Unit degree-scaling on graded algebras and `Proj`**: for a unit $u \in R^\times$ and an
   $\mathbb{N}$-graded $R$-algebra $\mathcal{B}$, scaling degree $n$ by $u^n$ defines an
   $R$-algebra automorphism `GradedAlgebra.unitScaleAlgEquiv` and a graded ring endomorphism
   `GradedAlgebra.unitScaleGradedHom` fixing the irrelevant ideal and inducing the identity morphism
   on `Proj ℬ` (`AlgebraicGeometry.Proj.map_unitScaleGradedHom`).
2. **Hadamard tensor product and invertible-sheaf twist**: given a scheme $X$, graded quasicoherent
   $\mathcal{O}_X$-algebras $\mathcal{A}, \mathcal{B}$, and an invertible $\mathcal{O}_X$-module
   $\mathcal{L}$, we construct the degreewise (Hadamard) tensor product `hadamard A B` and the
   invertible-sheaf twist $\mathcal{A}_{(\mathcal{L})} =
   \mathcal{A} \odot \mathrm{Sym}_{\mathcal{O}_X}(\mathcal{L})$ (`twist A L`) together with the
   canonical component isomorphisms
   `twistComponentIso A L n : (twist A L).obj.X n ≅ A.obj.X n ⊗ (L.npow n).obj`.

## Main declarations

* `GradedAlgebra.unitScaleAlgEquiv`, `GradedAlgebra.unitScaleAlgHom_unique`,
  `GradedAlgebra.unitScaleAlgEquiv_unique`, `GradedAlgebra.unitScaleGradedHom`,
  `GradedAlgebra.irrelevant_map_unitScaleGradedHom`: the $R$-algebra automorphism and graded ring
  endomorphism scaling degree $n$ by $u^n$ for a unit $u \in R^\times$.
* `AlgebraicGeometry.Proj.map_unitScaleGradedHom`,
  `AlgebraicGeometry.Proj.unitScaleAlgEquiv_ne_refl_and_map_eq_id_polynomialInt`: unit
  degree-scaling induces the identity morphism on `Proj`, together with a nontrivial witness on
  $\mathbb{Z}[X]$ for $u = -1$.
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.hadamard`, `hadamard_obj_X`,
  `one_hadamard`, `mul_hadamard`, `twist`, `twist_def`, `twist_obj_X`, `twistComponentIso`:
  the degreewise (Hadamard) tensor product and invertible-sheaf twist $\mathcal{A}_{(\mathcal{L})}$.
-/

public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory BraidedCategory

/-! ### Unit degree-scaling on graded algebras and `Proj` -/

namespace GradedAlgebra

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
variable (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ]

private def unitScaleLinearEnd (u : R) : B →ₗ[R] B :=
  (DirectSum.decomposeLinearEquiv ℬ).symm.toLinearMap.comp <|
    (DirectSum.lmap fun n ↦ LinearMap.lsmul R (ℬ n) (u ^ n)).comp
      (DirectSum.decomposeLinearEquiv ℬ).toLinearMap

private lemma unitScaleLinearEnd_of_mem (u : R) {n : ℕ} {b : B} (hb : b ∈ ℬ n) :
    unitScaleLinearEnd ℬ u b = u ^ n • b := by
  have hd : DirectSum.decomposeLinearEquiv ℬ b = DirectSum.of (fun i ↦ ↥(ℬ i)) n ⟨b, hb⟩ :=
    DirectSum.decompose_of_mem ℬ hb
  have hs : DirectSum.decomposeLinearEquiv ℬ (u ^ n • b) =
      DirectSum.of (fun i ↦ ↥(ℬ i)) n ⟨u ^ n • b, Submodule.smul_mem (ℬ n) (u ^ n) hb⟩ :=
    DirectSum.decompose_of_mem ℬ (Submodule.smul_mem (ℬ n) (u ^ n) hb)
  simp only [unitScaleLinearEnd, LinearMap.comp_apply, LinearEquiv.coe_coe, hd,
    DirectSum.lmap_of, LinearMap.lsmul_apply]
  exact (congrArg (DirectSum.decomposeLinearEquiv ℬ).symm hs.symm).trans
    ((DirectSum.decomposeLinearEquiv ℬ).symm_apply_apply _)

private lemma unitScaleLinearEnd_comp (u v : R) :
    (unitScaleLinearEnd ℬ u).comp (unitScaleLinearEnd ℬ v) = unitScaleLinearEnd ℬ (u * v) := by
  refine LinearMap.ext fun b ↦ ?_
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | @homogeneous n x =>
    rw [LinearMap.comp_apply, unitScaleLinearEnd_of_mem ℬ v x.2,
      unitScaleLinearEnd_of_mem ℬ u (Submodule.smul_mem (ℬ n) (v ^ n) x.2),
      unitScaleLinearEnd_of_mem ℬ (u * v) x.2, smul_smul, mul_pow]
  | add _ _ hx hy => simp [map_add, hx, hy]

private lemma unitScaleLinearEnd_one_scalar : unitScaleLinearEnd ℬ (1 : R) = LinearMap.id := by
  refine LinearMap.ext fun b ↦ ?_
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | @homogeneous n x => simp [unitScaleLinearEnd_of_mem ℬ 1 x.2]
  | add _ _ hx hy => simp [map_add, hx, hy]

private lemma unitScaleLinearEnd_mul (u : R) (x y : B) :
    unitScaleLinearEnd ℬ u (x * y) = unitScaleLinearEnd ℬ u x * unitScaleLinearEnd ℬ u y := by
  induction x using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | @homogeneous m a =>
    induction y using DirectSum.Decomposition.inductionOn ℬ with
    | zero => simp
    | @homogeneous n b =>
      rw [unitScaleLinearEnd_of_mem ℬ u (SetLike.mul_mem_graded a.2 b.2),
        unitScaleLinearEnd_of_mem ℬ u a.2, unitScaleLinearEnd_of_mem ℬ u b.2,
        pow_add, smul_mul_smul_comm]
    | add _ _ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
  | add _ _ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]

/-- The $R$-algebra automorphism of an $\mathbb{N}$-graded $R$-algebra scaling each homogeneous
element of degree $n$ by $u^n$ for a unit $u \in R^\times$. -/
def unitScaleAlgEquiv (u : Rˣ) : B ≃ₐ[R] B :=
  let h1 (v : R) : unitScaleLinearEnd ℬ v 1 = 1 := by
    rw [unitScaleLinearEnd_of_mem ℬ v (SetLike.one_mem_graded ℬ), pow_zero, one_smul]
  AlgEquiv.ofAlgHom
    (AlgHom.ofLinearMap (unitScaleLinearEnd ℬ (u : R)) (h1 u) (unitScaleLinearEnd_mul ℬ u))
    (AlgHom.ofLinearMap (unitScaleLinearEnd ℬ ((u⁻¹ : Rˣ) : R)) (h1 ((u⁻¹ : Rˣ) : R))
      (unitScaleLinearEnd_mul ℬ ((u⁻¹ : Rˣ) : R)))
    (AlgHom.ext fun b ↦ by
      change ((unitScaleLinearEnd ℬ (u : R)).comp (unitScaleLinearEnd ℬ ((u⁻¹ : Rˣ) : R))) b = b
      rw [unitScaleLinearEnd_comp, Units.mul_inv, unitScaleLinearEnd_one_scalar]; rfl)
    (AlgHom.ext fun b ↦ by
      change ((unitScaleLinearEnd ℬ ((u⁻¹ : Rˣ) : R)).comp (unitScaleLinearEnd ℬ (u : R))) b = b
      rw [unitScaleLinearEnd_comp, Units.inv_mul, unitScaleLinearEnd_one_scalar]; rfl)

/-- On homogeneous elements of degree $n$, `unitScaleAlgEquiv` multiplies by $u^n$. -/
lemma unitScaleAlgEquiv_apply_of_mem (u : Rˣ) {n : ℕ} {b : B} (hb : b ∈ ℬ n) :
    unitScaleAlgEquiv ℬ u b = (u : R) ^ n • b :=
  unitScaleLinearEnd_of_mem ℬ (u : R) hb

/-- Scaling by $1 \in R^\times$ is the identity $R$-algebra equivalence. -/
@[simp, grind =]
lemma unitScaleAlgEquiv_one : unitScaleAlgEquiv ℬ (1 : Rˣ) = AlgEquiv.refl := by
  ext b; change unitScaleLinearEnd ℬ (1 : R) b = b; rw [unitScaleLinearEnd_one_scalar]; rfl

/-- Unit degree-scaling respects multiplication in $R^\times$. -/
@[simp, grind =]
lemma unitScaleAlgEquiv_mul (u v : Rˣ) :
    unitScaleAlgEquiv ℬ (u * v) = (unitScaleAlgEquiv ℬ v).trans (unitScaleAlgEquiv ℬ u) := by
  ext b
  change unitScaleLinearEnd ℬ ((u : R) * (v : R)) b =
    ((unitScaleLinearEnd ℬ (u : R)).comp (unitScaleLinearEnd ℬ (v : R))) b
  rw [unitScaleLinearEnd_comp]

/-- The inverse of unit degree-scaling by $u$ is unit degree-scaling by $u^{-1}$. -/
@[simp, grind =]
lemma unitScaleAlgEquiv_symm (u : Rˣ) :
    (unitScaleAlgEquiv ℬ u).symm = unitScaleAlgEquiv ℬ u⁻¹ := by rfl

/-- Uniqueness of `unitScaleAlgEquiv` among $R$-algebra endomorphisms: any $R$-algebra
homomorphism sending every homogeneous element `b ∈ ℬ n` to `u ^ n • b` equals
`(unitScaleAlgEquiv ℬ u).toAlgHom`. -/
lemma unitScaleAlgHom_unique (u : Rˣ) (f : B →ₐ[R] B)
    (hf : ∀ {n : ℕ} {b : B}, b ∈ ℬ n → f b = (u : R) ^ n • b) :
    f = (unitScaleAlgEquiv ℬ u).toAlgHom := by
  ext b
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | @homogeneous n x => exact (hf x.2).trans (unitScaleAlgEquiv_apply_of_mem ℬ u x.2).symm
  | add _ _ hx hy => simp [map_add, hx, hy]

/-- Uniqueness of `unitScaleAlgEquiv`: any $R$-algebra automorphism sending every homogeneous
element `b ∈ ℬ n` to `u ^ n • b` equals `unitScaleAlgEquiv ℬ u`. -/
lemma unitScaleAlgEquiv_unique (u : Rˣ) (f : B ≃ₐ[R] B)
    (hf : ∀ {n : ℕ} {b : B}, b ∈ ℬ n → f b = (u : R) ^ n • b) :
    f = unitScaleAlgEquiv ℬ u :=
  AlgEquiv.ext fun b ↦ DFunLike.congr_fun (unitScaleAlgHom_unique ℬ u f.toAlgHom hf) b

/-- The graded ring endomorphism of `ℬ` scaling each homogeneous element of degree $n$ by $u^n$. -/
def unitScaleGradedHom (u : Rˣ) : ℬ →+*ᵍ ℬ where
  toRingHom := (unitScaleAlgEquiv ℬ u).toRingHom
  map_mem {n b} hb := by
    change unitScaleAlgEquiv ℬ u b ∈ ℬ n
    rw [unitScaleAlgEquiv_apply_of_mem ℬ u hb]
    exact Submodule.smul_mem (ℬ n) ((u : R) ^ n) hb

/-- Definitional expansion of `GradedAlgebra.unitScaleGradedHom`. -/
lemma unitScaleGradedHom_def (u : Rˣ) :
    (unitScaleGradedHom ℬ u).toRingHom = (unitScaleAlgEquiv ℬ u).toRingHom := by rfl

/-- Underlying `AlgEquiv` evaluation for `unitScaleGradedHom`. -/
@[simp, grind =]
lemma coe_unitScaleGradedHom (u : Rˣ) :
    ⇑(unitScaleGradedHom ℬ u) = ⇑(unitScaleAlgEquiv ℬ u) := by rfl

/-- On homogeneous elements of degree $n$, `unitScaleGradedHom` multiplies by $u^n$. -/
lemma unitScaleGradedHom_apply_of_mem (u : Rˣ) {n : ℕ} {b : B} (hb : b ∈ ℬ n) :
    unitScaleGradedHom ℬ u b = (u : R) ^ n • b :=
  unitScaleAlgEquiv_apply_of_mem ℬ u hb

/-- Scaling by $1 \in R^\times$ is the identity graded ring homomorphism. -/
@[simp, grind =]
lemma unitScaleGradedHom_one : unitScaleGradedHom ℬ (1 : Rˣ) = GradedRingHom.id ℬ := by
  ext b; simp [unitScaleGradedHom]

/-- Unit degree-scaling as a graded ring homomorphism respects multiplication in $R^\times$. -/
@[simp, grind =]
lemma unitScaleGradedHom_mul (u v : Rˣ) :
    unitScaleGradedHom ℬ (u * v) = (unitScaleGradedHom ℬ u).comp (unitScaleGradedHom ℬ v) := by
  ext b; simp [unitScaleGradedHom]

/-- Composing `unitScaleGradedHom` for $u$ and $u^{-1}$ gives the identity. -/
@[simp, grind =]
lemma unitScaleGradedHom_comp_inv (u : Rˣ) :
    (unitScaleGradedHom ℬ u).comp (unitScaleGradedHom ℬ u⁻¹) = GradedRingHom.id ℬ := by
  rw [← unitScaleGradedHom_mul, mul_inv_cancel, unitScaleGradedHom_one]

/-- Composing `unitScaleGradedHom` for $u^{-1}$ and $u$ gives the identity. -/
@[simp, grind =]
lemma unitScaleGradedHom_inv_comp (u : Rˣ) :
    (unitScaleGradedHom ℬ u⁻¹).comp (unitScaleGradedHom ℬ u) = GradedRingHom.id ℬ := by
  rw [← unitScaleGradedHom_mul, inv_mul_cancel, unitScaleGradedHom_one]

private lemma map_irrelevant_le {R' A' : Type*} [CommRing R'] [CommRing A'] [Algebra R' A']
    {𝒜 : ℕ → Submodule R' A'} [GradedAlgebra 𝒜] (f : 𝒜 →+*ᵍ ℬ) :
    (HomogeneousIdeal.irrelevant 𝒜).map f ≤ HomogeneousIdeal.irrelevant ℬ := by
  have hp : ∀ x : A', GradedRing.proj ℬ 0 (f x) = f (GradedRing.proj 𝒜 0 x) := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous n a =>
      have hfa : f a.1 ∈ ℬ n := f.map_mem a.2
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [GradedRing.proj_apply, GradedRing.proj_apply,
          DirectSum.decompose_of_mem_same 𝒜 a.2, DirectSum.decompose_of_mem_same ℬ hfa]
      · rw [GradedRing.proj_apply, GradedRing.proj_apply,
          DirectSum.decompose_of_mem_ne 𝒜 a.2 hn.ne',
          DirectSum.decompose_of_mem_ne ℬ hfa hn.ne', map_zero]
    | add _ _ ihx ihy => simp [map_add, ihx, ihy]
  change Ideal.map f.toRingHom (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
    (HomogeneousIdeal.irrelevant ℬ).toIdeal
  rw [Ideal.map_le_iff_le_comap]; intro x hx
  have hx' : x ∈ HomogeneousIdeal.irrelevant 𝒜 := hx
  change f x ∈ HomogeneousIdeal.irrelevant ℬ
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hx' ⊢
  rw [hp x, hx', map_zero]

/-- Unit degree-scaling fixes the irrelevant ideal of `ℬ`. -/
@[simp, grind =]
lemma irrelevant_map_unitScaleGradedHom (u : Rˣ) :
    (HomogeneousIdeal.irrelevant ℬ).map (unitScaleGradedHom ℬ u) =
      HomogeneousIdeal.irrelevant ℬ :=
  le_antisymm (map_irrelevant_le ℬ (unitScaleGradedHom ℬ u)) <| by
    calc HomogeneousIdeal.irrelevant ℬ
      _ = (HomogeneousIdeal.irrelevant ℬ).map
            ((unitScaleGradedHom ℬ u).comp (unitScaleGradedHom ℬ u⁻¹)) := by
          rw [unitScaleGradedHom_comp_inv, HomogeneousIdeal.map_id]
      _ = ((HomogeneousIdeal.irrelevant ℬ).map (unitScaleGradedHom ℬ u⁻¹)).map
            (unitScaleGradedHom ℬ u) :=
          (HomogeneousIdeal.map_map _ _).symm
      _ ≤ (HomogeneousIdeal.irrelevant ℬ).map (unitScaleGradedHom ℬ u) :=
          Ideal.map_mono (map_irrelevant_le ℬ (unitScaleGradedHom ℬ u⁻¹))

end GradedAlgebra

namespace AlgebraicGeometry.Proj

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
variable (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ]

/-- Unit degree-scaling by $u \in R^\times$ induces the identity morphism on `Proj ℬ`. -/
@[simp, grind =]
theorem map_unitScaleGradedHom (u : Rˣ)
    (hu : HomogeneousIdeal.irrelevant ℬ ≤
      (HomogeneousIdeal.irrelevant ℬ).map (GradedAlgebra.unitScaleGradedHom ℬ u) :=
        (GradedAlgebra.irrelevant_map_unitScaleGradedHom ℬ u).ge) :
    Proj.map (GradedAlgebra.unitScaleGradedHom ℬ u) hu = 𝟙 (Proj ℬ) := by
  let φ := GradedAlgebra.unitScaleGradedHom ℬ u
  refine (Proj.mapAffineOpenCover φ hu).openCover.hom_ext _ _ fun s ↦ ?_
  let i : ℕ := s.1.1; have hi : 0 < i := s.1.2; let b : B := s.2.1; have hb : b ∈ ℬ i := s.2.2
  change Proj.awayι ℬ (φ b) (φ.map_mem hb) hi ≫ Proj.map φ hu =
    Proj.awayι ℬ (φ b) (φ.map_mem hb) hi ≫ 𝟙 (Proj ℬ)
  rw [Category.comp_id, Proj.awayι_comp_map φ hu hi b hb]
  have hg : algebraMap R B ((u : R) ^ i) ∈ ℬ 0 := SetLike.algebraMap_mem_graded ℬ _
  have hx : φ b = b * algebraMap R B ((u : R) ^ i) := by
    rw [GradedAlgebra.unitScaleGradedHom_apply_of_mem ℬ u hb, Algebra.smul_def, mul_comm]
  rw [← Proj.SpecMap_awayMap_awayι ℬ hb hi hg hx]
  have hring : HomogeneousLocalization.Away.map φ b = HomogeneousLocalization.awayMap ℬ hg hx := by
    refine RingHom.ext fun z ↦ HomogeneousLocalization.val_injective _ ?_
    obtain ⟨k, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective ℬ hb z
    rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    have ha' : a ∈ ℬ (k * i) := (show k • i = k * i from rfl) ▸ ha
    have hpow : algebraMap R B ((u : R) ^ (k * i)) = algebraMap R B ((u : R) ^ i) ^ k := by
      rw [mul_comm k i, pow_mul, map_pow]
    change φ b ^ k * φ a = φ b ^ k * (a * algebraMap R B ((u : R) ^ i) ^ k)
    rw [GradedAlgebra.unitScaleGradedHom_apply_of_mem ℬ u ha', Algebra.smul_def, hpow]; ring
  rw [hring]

/-- **Nontrivial witness for unit degree-scaling**: on the $\mathbb{N}$-graded polynomial ring
$\mathbb{Z}[X]$, scaling degree $n$ by $(-1)^n$ defines a non-identity $\mathbb{Z}$-algebra
automorphism whose induced scheme morphism on `Proj (Polynomial.homogeneousSubmodule ℤ)` is the
identity. -/
theorem unitScaleAlgEquiv_ne_refl_and_map_eq_id_polynomialInt :
    GradedAlgebra.unitScaleAlgEquiv (Polynomial.homogeneousSubmodule ℤ) (-1 : ℤˣ) ≠ AlgEquiv.refl ∧
      Proj.map (GradedAlgebra.unitScaleGradedHom (Polynomial.homogeneousSubmodule ℤ) (-1 : ℤˣ))
        (GradedAlgebra.irrelevant_map_unitScaleGradedHom
          (Polynomial.homogeneousSubmodule ℤ) (-1 : ℤˣ)).ge =
        𝟙 (Proj (Polynomial.homogeneousSubmodule ℤ)) := by
  refine ⟨fun h ↦ ?_, map_unitScaleGradedHom (Polynomial.homogeneousSubmodule ℤ) (-1 : ℤˣ)⟩
  have hx := DFunLike.congr_fun h (Polynomial.X : Polynomial ℤ)
  have hmem : (Polynomial.X : Polynomial ℤ) ∈ Polynomial.homogeneousSubmodule ℤ 1 :=
    Polynomial.X_mem_homogeneousSubmodule ℤ
  rw [GradedAlgebra.unitScaleAlgEquiv_apply_of_mem (Polynomial.homogeneousSubmodule ℤ) (-1 : ℤˣ)
    hmem] at hx
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) hx
  simp at hc

end AlgebraicGeometry.Proj

/-! ### Hadamard product and invertible-sheaf twist of graded quasicoherent algebras -/

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

variable {X : Scheme.{u}}

private lemma eqToHom_tensorHom_eqToHom {C : Type*} [Category* C] [MonoidalCategory C]
    {I : Type*} (A B : I → C) {i j : I} (h : i = j) :
    (eqToHom (congrArg A h) ⊗ₘ eqToHom (congrArg B h)) =
      eqToHom (congrArg (fun n ↦ A n ⊗ B n) h) := by subst h; simp

private lemma tensorμ_braiding_swap {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] (W X' Y Z : C) :
    tensorμ W X' Y Z ≫ ((β_ W Y).hom ⊗ₘ (β_ X' Z).hom) =
      (β_ (W ⊗ X') (Y ⊗ Z)).hom ≫ tensorμ Y Z W X' := by
  dsimp only [tensorμ]; rw [tensorHom_def', braiding_tensor_left_hom]
  have h : (β_ W Y).hom ▷ (Z ⊗ X') =
      𝟙 _ ⊗≫ ((β_ W (Y ⊗ Z)).hom ≫ (α_ Y Z W).hom ≫ Y ◁ (β_ Z W).hom) ▷ X' ⊗≫ 𝟙 _ := by
    rw [braiding_tensor_right_hom, SymmetricCategory.braiding_swap_eq_inv_braiding Z W]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.comp_id]; monoidal
  calc _ = 𝟙 _ ⊗≫ W ◁ ((α_ X' Y Z).inv ≫ (β_ X' Y).hom ▷ Z ≫ (α_ Y X' Z).hom ≫
        Y ◁ (β_ X' Z).hom ≫ (α_ Y Z X').inv) ⊗≫ (β_ W Y).hom ▷ (Z ⊗ X') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (β_ X' (Y ⊗ Z)).hom ⊗≫ (β_ W Y).hom ▷ (Z ⊗ X') ⊗≫ 𝟙 _ := by
      rw [← braiding_tensor_right_hom]
    _ = _ := by rw [h]; monoidal

private lemma hadamard_axioms (M N : ℕ → X.Modules)
    (aOne : 𝟙_ X.Modules ⟶ M 0) (bOne : 𝟙_ X.Modules ⟶ N 0)
    (aMul : ∀ i j, M i ⊗ M j ⟶ M (i + j)) (bMul : ∀ i j, N i ⊗ N j ⟶ N (i + j))
    (haL : ∀ j, (aOne ▷ M j) ≫ aMul 0 j = (λ_ (M j)).hom ≫ eqToHom (congrArg M (zero_add j).symm))
    (hbL : ∀ j, (bOne ▷ N j) ≫ bMul 0 j = (λ_ (N j)).hom ≫ eqToHom (congrArg N (zero_add j).symm))
    (haR : ∀ i, (M i ◁ aOne) ≫ aMul i 0 = (ρ_ (M i)).hom ≫ eqToHom (congrArg M (add_zero i).symm))
    (hbR : ∀ i, (N i ◁ bOne) ≫ bMul i 0 = (ρ_ (N i)).hom ≫ eqToHom (congrArg N (add_zero i).symm))
    (haA : ∀ i j k, (aMul i j ▷ M k) ≫ aMul (i + j) k =
      (α_ (M i) (M j) (M k)).hom ≫ (M i ◁ aMul j k) ≫ aMul i (j + k) ≫
        eqToHom (congrArg M (add_assoc i j k).symm))
    (hbA : ∀ i j k, (bMul i j ▷ N k) ≫ bMul (i + j) k =
      (α_ (N i) (N j) (N k)).hom ≫ (N i ◁ bMul j k) ≫ bMul i (j + k) ≫
        eqToHom (congrArg N (add_assoc i j k).symm))
    (haC : ∀ i j, (β_ (M i) (M j)).hom ≫ aMul j i = aMul i j ≫ eqToHom (congrArg M (add_comm i j)))
    (hbC : ∀ i j,
      (β_ (N i) (N j)).hom ≫ bMul j i = bMul i j ≫ eqToHom (congrArg N (add_comm i j))) :
    (∀ j, (((λ_ (𝟙_ X.Modules)).inv ≫ (aOne ⊗ₘ bOne)) ▷ (M j ⊗ N j)) ≫
      (tensorμ (M 0) (N 0) (M j) (N j) ≫ (aMul 0 j ⊗ₘ bMul 0 j)) =
      (λ_ (M j ⊗ N j)).hom ≫ eqToHom (congrArg (fun n ↦ M n ⊗ N n) (zero_add j).symm)) ∧
    (∀ i, ((M i ⊗ N i) ◁ ((λ_ (𝟙_ X.Modules)).inv ≫ (aOne ⊗ₘ bOne))) ≫
      (tensorμ (M i) (N i) (M 0) (N 0) ≫ (aMul i 0 ⊗ₘ bMul i 0)) =
      (ρ_ (M i ⊗ N i)).hom ≫ eqToHom (congrArg (fun n ↦ M n ⊗ N n) (add_zero i).symm)) ∧
    (∀ i j k, ((tensorμ (M i) (N i) (M j) (N j) ≫ (aMul i j ⊗ₘ bMul i j)) ▷ (M k ⊗ N k)) ≫
      (tensorμ (M (i + j)) (N (i + j)) (M k) (N k) ≫ (aMul (i + j) k ⊗ₘ bMul (i + j) k)) =
      (α_ (M i ⊗ N i) (M j ⊗ N j) (M k ⊗ N k)).hom ≫
        ((M i ⊗ N i) ◁ (tensorμ (M j) (N j) (M k) (N k) ≫ (aMul j k ⊗ₘ bMul j k))) ≫
        (tensorμ (M i) (N i) (M (j + k)) (N (j + k)) ≫ (aMul i (j + k) ⊗ₘ bMul i (j + k))) ≫
        eqToHom (congrArg (fun n ↦ M n ⊗ N n) (add_assoc i j k).symm)) ∧
    (∀ i j, (β_ (M i ⊗ N i) (M j ⊗ N j)).hom ≫
      (tensorμ (M j) (N j) (M i) (N i) ≫ (aMul j i ⊗ₘ bMul j i)) =
      (tensorμ (M i) (N i) (M j) (N j) ≫ (aMul i j ⊗ₘ bMul i j)) ≫
        eqToHom (congrArg (fun n ↦ M n ⊗ N n) (add_comm i j))) := by
  have hL (U V : X.Modules) :
      ((λ_ (𝟙_ X.Modules)).inv ▷ (U ⊗ V)) ≫ tensorμ (𝟙_ X.Modules) (𝟙_ X.Modules) U V =
      (λ_ (U ⊗ V)).hom ≫ ((λ_ U).inv ⊗ₘ (λ_ V).inv) := by
    rw [← cancel_mono ((λ_ U).hom ⊗ₘ (λ_ V).hom), Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
      Category.comp_id, ← tensor_left_unitality]
  have hR (U V : X.Modules) :
      ((U ⊗ V) ◁ (λ_ (𝟙_ X.Modules)).inv) ≫ tensorμ U V (𝟙_ X.Modules) (𝟙_ X.Modules) =
      (ρ_ (U ⊗ V)).hom ≫ ((ρ_ U).inv ⊗ₘ (ρ_ V).inv) := by
    rw [← cancel_mono ((ρ_ U).hom ⊗ₘ (ρ_ V).hom), Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
      Category.comp_id, ← tensor_right_unitality]
  have hP (U₁ V₁ U₂ V₂ U₃ V₃ : X.Modules) :
      (tensorμ U₁ V₁ U₂ V₂ ▷ (U₃ ⊗ V₃)) ≫ tensorμ (U₁ ⊗ U₂) (V₁ ⊗ V₂) U₃ V₃ =
        (α_ (U₁ ⊗ V₁) (U₂ ⊗ V₂) (U₃ ⊗ V₃)).hom ≫ ((U₁ ⊗ V₁) ◁ tensorμ U₂ V₂ U₃ V₃) ≫
          tensorμ U₁ V₁ (U₂ ⊗ U₃) (V₂ ⊗ V₃) ≫ ((α_ U₁ U₂ U₃).inv ⊗ₘ (α_ V₁ V₂ V₃).inv) := by
    rw [← cancel_mono ((α_ U₁ U₂ U₃).hom ⊗ₘ (α_ V₁ V₂ V₃).hom), Category.assoc,
      tensor_associativity]
    simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id,
      Category.comp_id]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · rw [comp_whiskerRight, Category.assoc, ← Category.assoc ((aOne ⊗ₘ bOne) ▷ _),
      tensorμ_natural_left aOne bOne (M j) (N j), Category.assoc, tensorHom_comp_tensorHom,
      haL j, hbL j, ← Category.assoc ((λ_ (𝟙_ X.Modules)).inv ▷ _), hL, Category.assoc,
      tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
      eqToHom_tensorHom_eqToHom M N (zero_add j).symm]
  · rw [whiskerLeft_comp, Category.assoc, ← Category.assoc (_ ◁ (aOne ⊗ₘ bOne)),
      tensorμ_natural_right (M i) (N i) aOne bOne, Category.assoc, tensorHom_comp_tensorHom,
      haR i, hbR i, ← Category.assoc (_ ◁ (λ_ (𝟙_ X.Modules)).inv), hR, Category.assoc,
      tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
      eqToHom_tensorHom_eqToHom M N (add_zero i).symm]
  · rw [comp_whiskerRight, Category.assoc, ← Category.assoc ((aMul i j ⊗ₘ bMul i j) ▷ _),
      tensorμ_natural_left (aMul i j) (bMul i j) (M k) (N k), Category.assoc,
      tensorHom_comp_tensorHom, haA i j k, hbA i j k, ← Category.assoc (tensorμ _ _ _ _ ▷ _),
      hP, Category.assoc, Category.assoc, Category.assoc, tensorHom_comp_tensorHom,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, Category.assoc, Category.assoc]
    congr 2
    rw [← Category.assoc (_ ◁ (aMul j k ⊗ₘ bMul j k)),
      tensorμ_natural_right (M i) (N i) (aMul j k) (bMul j k), Category.assoc]
    congr 1
    rw [← eqToHom_tensorHom_eqToHom M N (add_assoc i j k).symm,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  · rw [← Category.assoc, ← tensorμ_braiding_swap, Category.assoc, tensorHom_comp_tensorHom,
      haC i j, hbC i j, ← tensorHom_comp_tensorHom, eqToHom_tensorHom_eqToHom M N (add_comm i j),
      Category.assoc]

/-- The degreewise (Hadamard) tensor product of two $\mathbb{N}$-graded quasicoherent
$\mathcal{O}_X$-algebras, with degree-$n$ component $\mathcal{A}_n \otimes \mathcal{B}_n$. -/
def hadamard (A B : GradedQuasicoherentAlgebra X) : GradedQuasicoherentAlgebra X :=
  let h := hadamard_axioms A.obj.X B.obj.X A.obj.toMon.one B.obj.toMon.one
    A.obj.toMon.mul B.obj.toMon.mul (Mon.one_mul A.obj.toMon) (Mon.one_mul B.obj.toMon)
    (Mon.mul_one A.obj.toMon) (Mon.mul_one B.obj.toMon) (Mon.mul_assoc A.obj.toMon)
    (Mon.mul_assoc B.obj.toMon) (CommMon.mul_comm A.obj) (CommMon.mul_comm B.obj)
  ofHomogeneous (fun n ↦ A.obj.X n ⊗ B.obj.X n)
    ((λ_ (𝟙_ X.Modules)).inv ≫
      ((A.obj.toMon.one : 𝟙_ X.Modules ⟶ A.obj.X 0) ⊗ₘ
        (B.obj.toMon.one : 𝟙_ X.Modules ⟶ B.obj.X 0)))
    (fun i j ↦ tensorμ (A.obj.X i) (B.obj.X i) (A.obj.X j) (B.obj.X j) ≫
      ((A.obj.toMon.mul i j : A.obj.X i ⊗ A.obj.X j ⟶ A.obj.X (i + j)) ⊗ₘ
        (B.obj.toMon.mul i j : B.obj.X i ⊗ B.obj.X j ⟶ B.obj.X (i + j))))
    h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The degree-$n$ component of `hadamard A B` is `A.obj.X n ⊗ B.obj.X n`. -/
@[simp, grind =]
lemma hadamard_obj_X (A B : GradedQuasicoherentAlgebra X) (n : ℕ) :
    (hadamard A B).obj.X n = A.obj.X n ⊗ B.obj.X n :=
  congrFun (ofHomogeneous_obj_X _ _ _ _ _ _ _) n

/-- The degree-$0$ unit morphism of `hadamard A B` on underlying $\mathcal{O}_X$-modules. -/
lemma one_hadamard (A B : GradedQuasicoherentAlgebra X) :
    (hadamard A B).obj.toMon.one =
      ((λ_ (𝟙_ X.Modules)).inv ≫
        ((A.obj.toMon.one : 𝟙_ X.Modules ⟶ A.obj.X 0) ⊗ₘ
          (B.obj.toMon.one : 𝟙_ X.Modules ⟶ B.obj.X 0))) ≫
        eqToHom (hadamard_obj_X A B 0).symm :=
  one_ofHomogeneous _ _ _ _ _ _ _

/-- The homogeneous multiplication morphism of `hadamard A B` in degrees `(i, j)` on underlying
$\mathcal{O}_X$-modules. -/
lemma mul_hadamard (A B : GradedQuasicoherentAlgebra X) (i j : ℕ) :
    (hadamard A B).obj.toMon.mul i j =
      eqToHom (congrArg₂ (· ⊗ ·) (hadamard_obj_X A B i) (hadamard_obj_X A B j)) ≫
        (tensorμ (A.obj.X i) (B.obj.X i) (A.obj.X j) (B.obj.X j) ≫
          ((A.obj.toMon.mul i j : A.obj.X i ⊗ A.obj.X j ⟶ A.obj.X (i + j)) ⊗ₘ
            (B.obj.toMon.mul i j : B.obj.X i ⊗ B.obj.X j ⟶ B.obj.X (i + j)))) ≫
        eqToHom (hadamard_obj_X A B (i + j)).symm :=
  mul_ofHomogeneous _ _ _ _ _ _ _ i j

/-- The twist $\mathcal{A}_{(\mathcal{L})}$ of a graded quasicoherent $\mathcal{O}_X$-algebra
`A` by an invertible sheaf `L`, defined as the Hadamard tensor product of `A` with the graded
symmetric algebra of `L`. -/
def twist (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) :
    GradedQuasicoherentAlgebra X :=
  hadamard A L.gradedSymmetricAlgebra

/-- Unfolding definition of `GradedQuasicoherentAlgebra.twist`. -/
lemma twist_def (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) :
    twist A L = hadamard A L.gradedSymmetricAlgebra := by rfl

/-- The degree-$n$ component of `twist A L` is `A.obj.X n ⊗ L.gradedSymmetricAlgebra.obj.X n`. -/
@[simp, grind =]
lemma twist_obj_X (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) (n : ℕ) :
    (twist A L).obj.X n = A.obj.X n ⊗ L.gradedSymmetricAlgebra.obj.X n :=
  hadamard_obj_X A L.gradedSymmetricAlgebra n

/-- Canonical isomorphism identifying the degree-$n$ component of `twist A L` with
`A.obj.X n ⊗ (L.npow n).obj`. -/
@[expose]
def twistComponentIso (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) (n : ℕ) :
    (twist A L).obj.X n ≅ A.obj.X n ⊗ (L.npow n).obj :=
  eqToIso (twist_obj_X A L n) ≪≫
    whiskerLeftIso (A.obj.X n)
      (eqToIso (L.gradedSymmetricAlgebra_obj_X n) ≪≫
        (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso
          (L.symmetricPowerIsoNpow n))

/-- Definitional expansion of `GradedQuasicoherentAlgebra.twistComponentIso`. -/
lemma twistComponentIso_def (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) (n : ℕ) :
    twistComponentIso A L n =
      eqToIso (twist_obj_X A L n) ≪≫
        whiskerLeftIso (A.obj.X n)
          (eqToIso (L.gradedSymmetricAlgebra_obj_X n) ≪≫
            (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso
              (L.symmetricPowerIsoNpow n)) := by rfl

/-- Forward morphism of `twistComponentIso`. -/
@[simp, grind =]
lemma twistComponentIso_hom (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) (n : ℕ) :
    (twistComponentIso A L n).hom =
      eqToHom (twist_obj_X A L n) ≫
        (A.obj.X n ◁ (eqToHom (L.gradedSymmetricAlgebra_obj_X n) ≫
          (L.symmetricPowerIsoNpow n).hom.hom)) := by rfl

/-- Inverse morphism of `twistComponentIso`. -/
@[simp, grind =]
lemma twistComponentIso_inv (A : GradedQuasicoherentAlgebra X) (L : InvertibleSheaf X) (n : ℕ) :
    (twistComponentIso A L n).inv =
      (A.obj.X n ◁ ((L.symmetricPowerIsoNpow n).inv.hom ≫
        eqToHom (L.gradedSymmetricAlgebra_obj_X n).symm)) ≫
        eqToHom (twist_obj_X A L n).symm := by rfl

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
