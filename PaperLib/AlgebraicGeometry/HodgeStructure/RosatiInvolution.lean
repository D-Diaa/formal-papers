module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.Polarization
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Hodge.WeightOne.Standard

/-!
# Rational Hodge Endomorphism Algebras, the Rosati Involution, and Semisimplicity

This module formalizes the rational Hodge endomorphism algebra of a pure Hodge structure on an
abstract `(Vℤ, Vℚ, Vℂ)` base-change triple, the right bilinear adjoint with respect to a
nondegenerate rational bilinear form, Hermitian adjoint compatibility with the positive-definite
Hodge form of a rational polarization, stability of rational Hodge endomorphisms under the Rosati
involution, Rosati trace positivity, vanishing of the Jacobson radical and semisimplicity of the
rational Hodge endomorphism algebra, and division-algebra rigidity for simple pure Hodge
structures.

## Main declarations

* `TauCeti.Hodge.ratHodgeEndSubalgebra`: the `ℚ`-subalgebra of `Module.End ℚ Vℚ` consisting of
  rational endomorphisms whose complexification preserves the Hodge filtration.
* `TauCeti.Hodge.ratBilinAdjoint`, `TauCeti.Hodge.ratBilinAdjointAlgEquiv`: the right `S`-adjoint
  on `Module.End ℚ Vℚ` for a nondegenerate rational bilinear form `S`, bundled as a `ℚ`-linear map
  and a `ℚ`-algebra anti-isomorphism onto `(Module.End ℚ Vℚ)ᵐᵒᵖ`.
* `TauCeti.Hodge.RatPolarization.adjoint`, `TauCeti.Hodge.RatPolarization.adjointAlgEquiv`,
  `TauCeti.Hodge.RatPolarization.hodgeForm_rationalMapToComplex_left`: the polarization adjoint and
  its Hermitian adjointness with respect to `RatPolarization.hodgeForm`.
* `TauCeti.Hodge.RatPolarization.adjoint_mem_ratHodgeEndSubalgebra`,
  `TauCeti.Hodge.RatPolarization.rosatiInvolution`, `TauCeti.Hodge.RatPolarization.rosatiAlgEquiv`:
  stability of `ratHodgeEndSubalgebra` and the induced Rosati involution.
* `TauCeti.Hodge.RatPolarization.trace_adjoint_comp_self_nonneg`,
  `TauCeti.Hodge.RatPolarization.trace_adjoint_comp_self_pos`,
  `TauCeti.Hodge.RatPolarization.rosatiTraceForm`,
  `TauCeti.Hodge.RatPolarization.isSymm_rosatiTraceForm`,
  `TauCeti.Hodge.RatPolarization.rosatiTraceForm_self_pos`,
  `TauCeti.Hodge.RatPolarization.nondegenerate_rosatiTraceForm`: Rosati trace positivity and the
  symmetric positive-definite Rosati trace form.
* `TauCeti.Hodge.RatPolarization.eq_zero_of_rosatiInvolution_eq_self_of_pow_eq_zero`,
  `TauCeti.Hodge.RatPolarization.jacobson_ratHodgeEndSubalgebra_eq_bot`,
  `TauCeti.Hodge.RatPolarization.isSemisimpleRing_ratHodgeEndSubalgebra`: vanishing of self-adjoint
  nilpotent elements, triviality of the Jacobson radical, and semisimplicity.
* `TauCeti.Hodge.bijective_of_mem_ratHodgeEndSubalgebra_of_isAtom`,
  `TauCeti.Hodge.isUnit_of_ne_zero_of_isAtom`,
  `TauCeti.Hodge.ratHodgeEndDivisionRing`: division-algebra rigidity of `ratHodgeEndSubalgebra`
  when `⊤ : RationalHodgeSubstructure hℚ hs` is an atom.
-/

public section

open scoped ComplexOrder TensorProduct

namespace TauCeti.Hodge

open Module

universe u v w

/-! ### Rational Hodge endomorphism subalgebra -/

section RatHodgeEndSubalgebra

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- **The rational Hodge endomorphism algebra** of a pure Hodge structure `hs` on a base-change
triple `(Vℤ, Vℚ, Vℂ)`: the `ℚ`-subalgebra of `Module.End ℚ Vℚ` consisting of all `ℚ`-linear
endomorphisms whose complexification preserves every step of the Hodge filtration. -/
noncomputable def ratHodgeEndSubalgebra (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) : Subalgebra ℚ (Module.End ℚ Vℚ) where
  carrier := {f : Module.End ℚ Vℚ |
    ∀ p : ℤ, (hs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ f) ≤ hs.F p}
  mul_mem' {f g} hf hg p := by
    rw [Module.End.mul_eq_comp, rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ g f]
    rintro _ ⟨x, hx, rfl⟩
    exact hf p ⟨rationalMapToComplex hℚ hℂ hℚ hℂ g x, hg p ⟨x, hx, rfl⟩, rfl⟩
  one_mem' p := by
    rw [Module.End.one_eq_id, rationalMapToComplex_id]
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  add_mem' {f g} hf hg p := by
    rw [rationalMapToComplex_add]
    rintro _ ⟨x, hx, rfl⟩
    exact (hs.F p).add_mem (hf p ⟨x, hx, rfl⟩) (hg p ⟨x, hx, rfl⟩)
  zero_mem' p := by
    rw [rationalMapToComplex_zero]
    simp
  algebraMap_mem' q p := by
    have hq : algebraMap ℚ (Module.End ℚ Vℚ) q = q • LinearMap.id := by ext; rfl
    rw [hq, rationalMapToComplex_smul, rationalMapToComplex_id]
    rintro _ ⟨x, hx, rfl⟩
    exact (hs.F p).smul_mem (q : ℂ) hx

/-- Explicit set-carrier characterization of `ratHodgeEndSubalgebra`. -/
theorem ratHodgeEndSubalgebra_def (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) :
    (ratHodgeEndSubalgebra hℚ hℂ hs : Set (Module.End ℚ Vℚ)) =
      {f : Module.End ℚ Vℚ |
        ∀ p : ℤ, (hs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ f) ≤ hs.F p} := by
  rfl

/-- Membership in `ratHodgeEndSubalgebra` holds if and only if the complexified map preserves
every step of the Hodge filtration. -/
@[simp, grind =]
theorem mem_ratHodgeEndSubalgebra_iff {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} {f : Module.End ℚ Vℚ} :
    f ∈ ratHodgeEndSubalgebra hℚ hℂ hs ↔
      ∀ p : ℤ, (hs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ f) ≤ hs.F p := by
  rfl

/-- A rational linear endomorphism belongs to `ratHodgeEndSubalgebra` if and only if its
complexification is an unbundled morphism of pure Hodge structures. -/
theorem mem_ratHodgeEndSubalgebra_iff_isMorphism {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} {f : Module.End ℚ Vℚ} :
    f ∈ ratHodgeEndSubalgebra hℚ hℂ hs ↔
      HodgeStructureOn.IsMorphism hs hs (rationalMapToComplex hℚ hℂ hℚ hℂ f) :=
  ⟨fun hf ↦ ⟨fun x ↦ by
      simpa only [latticeConjugation_toEquiv_apply] using
        rationalMapToComplex_commutes_conj hℚ hℂ hℚ hℂ f x, hf⟩,
    fun hf ↦ hf.map_F_le⟩

/-- The complexification of any element of `ratHodgeEndSubalgebra` is a morphism of pure Hodge
structures. -/
theorem isMorphism_of_mem_ratHodgeEndSubalgebra {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) :
    HodgeStructureOn.IsMorphism hs hs (rationalMapToComplex hℚ hℂ hℚ hℂ f) :=
  mem_ratHodgeEndSubalgebra_iff_isMorphism.mp hf

/-- The complexification of any element of `ratHodgeEndSubalgebra` preserves every Hodge
component `hs.piece p`. -/
theorem map_piece_le_of_mem_ratHodgeEndSubalgebra {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) (p : ℤ) :
    (hs.piece p).map (rationalMapToComplex hℚ hℂ hℚ hℂ f) ≤ hs.piece p :=
  (isMorphism_of_mem_ratHodgeEndSubalgebra hf).map_piece_le p

/-- Elementwise form of Hodge-component preservation for `ratHodgeEndSubalgebra`. -/
theorem map_mem_piece_of_mem_ratHodgeEndSubalgebra {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n} {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) {p : ℤ} {x : Vℂ} (hx : x ∈ hs.piece p) :
    rationalMapToComplex hℚ hℂ hℚ hℂ f x ∈ hs.piece p :=
  map_piece_le_of_mem_ratHodgeEndSubalgebra hf p ⟨x, hx, rfl⟩

/-- The complexification of any element of `ratHodgeEndSubalgebra` commutes with the Weil
operator. -/
theorem commutes_weilOperator_of_mem_ratHodgeEndSubalgebra {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n} {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) (x : Vℂ) :
    rationalMapToComplex hℚ hℂ hℚ hℂ f (hs.weilOperator x) =
      hs.weilOperator (rationalMapToComplex hℚ hℂ hℚ hℂ f x) :=
  (isMorphism_of_mem_ratHodgeEndSubalgebra hf).commutes_weilOperator x

/-- Over a finite-dimensional rational vector space `Vℚ`, the rational Hodge endomorphism algebra
is finite-dimensional over `ℚ`. -/
instance instFiniteDimensionalRatHodgeEndSubalgebra (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n) [FiniteDimensional ℚ Vℚ] :
    FiniteDimensional ℚ (ratHodgeEndSubalgebra hℚ hℂ hs) :=
  Submodule.finiteDimensional_of_le (le_top : (ratHodgeEndSubalgebra hℚ hℂ hs).toSubmodule ≤ ⊤)

end RatHodgeEndSubalgebra

/-! ### Right bilinear adjoints on finite-dimensional rational vector spaces -/

section RatBilinAdjoint

variable {Vℚ : Type v} [AddCommGroup Vℚ] [Module ℚ Vℚ] [FiniteDimensional ℚ Vℚ]

/-- **The right bilinear adjoint** `f ↦ f†` on `Module.End ℚ Vℚ` with respect to a nondegenerate
rational bilinear form `S : LinearMap.BilinForm ℚ Vℚ`, uniquely characterized by
`S (f x) y = S x (ratBilinAdjoint hS f y)` for all `x, y : Vℚ`. -/
noncomputable def ratBilinAdjoint {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate) :
    Module.End ℚ Vℚ →ₗ[ℚ] Module.End ℚ Vℚ where
  toFun f := S.flip.leftAdjointOfNondegenerate hS.flip f
  map_add' f g := by
    refine ((S.flip.isAdjointPair_iff_eq_of_nondegenerate hS.flip _ (f + g)).mp ?_).symm
    exact (S.flip.isAdjointPairLeftAdjointOfNondegenerate hS.flip f).add
      (S.flip.isAdjointPairLeftAdjointOfNondegenerate hS.flip g)
  map_smul' q f := by
    refine ((S.flip.isAdjointPair_iff_eq_of_nondegenerate hS.flip _ (q • f)).mp ?_).symm
    exact (S.flip.isAdjointPairLeftAdjointOfNondegenerate hS.flip f).smul q

/-- Explicit formula for `ratBilinAdjoint` via `leftAdjointOfNondegenerate` on `S.flip`. -/
theorem ratBilinAdjoint_def {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate)
    (f : Module.End ℚ Vℚ) :
    ratBilinAdjoint hS f = S.flip.leftAdjointOfNondegenerate hS.flip f := by
  rfl

/-- Defining pairing identity for the right bilinear adjoint `ratBilinAdjoint`. -/
@[simp, grind =]
theorem apply_ratBilinAdjoint {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate)
    (f : Module.End ℚ Vℚ) (x y : Vℚ) :
    S x (ratBilinAdjoint hS f y) = S (f x) y := by
  rw [ratBilinAdjoint_def]
  exact S.flip.isAdjointPairLeftAdjointOfNondegenerate hS.flip f y x

/-- A rational endomorphism `g` is the right `S`-adjoint of `f` if and only if `(f, g)` is an
`S`-adjoint pair. -/
theorem isAdjointPair_iff_eq_ratBilinAdjoint {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate)
    (f g : Module.End ℚ Vℚ) :
    LinearMap.IsAdjointPair S S f g ↔ g = ratBilinAdjoint hS f := by
  refine ⟨fun h ↦ ?_, fun h x y ↦ by rw [h, apply_ratBilinAdjoint]⟩
  rw [ratBilinAdjoint_def]
  exact (S.flip.isAdjointPair_iff_eq_of_nondegenerate hS.flip g f).mp fun y x ↦ (h x y).symm

/-- Uniqueness of the right `S`-adjoint characterized via pointwise pairings. -/
theorem eq_ratBilinAdjoint_iff {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate)
    {f g : Module.End ℚ Vℚ} :
    (∀ x y : Vℚ, S (f x) y = S x (g y)) ↔ g = ratBilinAdjoint hS f :=
  isAdjointPair_iff_eq_ratBilinAdjoint hS f g

/-- The right `S`-adjoint of the identity map is the identity map. -/
@[simp]
theorem ratBilinAdjoint_id {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate) :
    ratBilinAdjoint hS LinearMap.id = LinearMap.id :=
  ((eq_ratBilinAdjoint_iff hS).mp fun _ _ ↦ rfl).symm

/-- The right `S`-adjoint of `1` in `Module.End ℚ Vℚ` is `1`. -/
@[simp]
theorem ratBilinAdjoint_one {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate) :
    ratBilinAdjoint hS 1 = 1 :=
  ratBilinAdjoint_id hS

/-- The right `S`-adjoint reverses composition of linear endomorphisms. -/
@[simp]
theorem ratBilinAdjoint_comp {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate)
    (f g : Module.End ℚ Vℚ) :
    ratBilinAdjoint hS (f ∘ₗ g) = ratBilinAdjoint hS g ∘ₗ ratBilinAdjoint hS f :=
  ((eq_ratBilinAdjoint_iff hS).mp fun x y ↦ by
    simp only [LinearMap.comp_apply, apply_ratBilinAdjoint]).symm

/-- The right `S`-adjoint reverses multiplication in `Module.End ℚ Vℚ`. -/
@[simp]
theorem ratBilinAdjoint_mul {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate)
    (f g : Module.End ℚ Vℚ) :
    ratBilinAdjoint hS (f * g) = ratBilinAdjoint hS g * ratBilinAdjoint hS f :=
  ratBilinAdjoint_comp hS f g

/-- If `S` satisfies a weighted symmetry law `S y x = r * S x y` with `r * r = 1`, then the right
`S`-adjoint is involutive. -/
theorem ratBilinAdjoint_involutive {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate) {r : ℚ}
    (hr : r * r = 1) (hsymm : ∀ x y : Vℚ, S y x = r * S x y) (f : Module.End ℚ Vℚ) :
    ratBilinAdjoint hS (ratBilinAdjoint hS f) = f := by
  symm
  refine (eq_ratBilinAdjoint_iff hS).mp fun x y ↦ ?_
  calc S (ratBilinAdjoint hS f x) y
      = r * S y (ratBilinAdjoint hS f x) := hsymm y (ratBilinAdjoint hS f x)
    _ = r * S (f y) x := by rw [apply_ratBilinAdjoint]
    _ = r * (r * S x (f y)) := by rw [hsymm x (f y)]
    _ = S x (f y) := by rw [← mul_assoc, hr, one_mul]

/-- The right `S`-adjoint preserves traces on `Module.End ℚ Vℚ`. -/
@[simp]
theorem trace_ratBilinAdjoint {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate)
    (f : Module.End ℚ Vℚ) :
    LinearMap.trace ℚ Vℚ (ratBilinAdjoint hS f) = LinearMap.trace ℚ Vℚ f := by
  have heq : (S.flip.toDual hS.flip).symm.conj (Module.Dual.transpose f) =
      ratBilinAdjoint hS f := by
    rw [ratBilinAdjoint_def]
    refine (S.flip.isAdjointPair_iff_eq_of_nondegenerate hS.flip _ f).mp fun y x ↦ ?_
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      LinearMap.BilinForm.apply_toDual_symm_apply, Module.Dual.transpose_apply,
      LinearMap.comp_apply, LinearMap.BilinForm.toDual_def]
  rw [← heq, LinearMap.trace_conj', LinearMap.trace_transpose']

/-- When `S` satisfies `S y x = r * S x y` with `r * r = 1`, the right `S`-adjoint bundled as a
`ℚ`-algebra isomorphism onto the opposite algebra `(Module.End ℚ Vℚ)ᵐᵒᵖ`. -/
noncomputable def ratBilinAdjointAlgEquiv {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate)
    {r : ℚ} (hr : r * r = 1) (hsymm : ∀ x y : Vℚ, S y x = r * S x y) :
    Module.End ℚ Vℚ ≃ₐ[ℚ] (Module.End ℚ Vℚ)ᵐᵒᵖ :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofInvolutive (ratBilinAdjoint hS)
      (ratBilinAdjoint_involutive hS hr hsymm) ≪≫ₗ MulOpposite.opLinearEquiv ℚ)
    (by
      change MulOpposite.op (ratBilinAdjoint hS 1) = 1
      simp)
    (fun f g ↦ by
      change MulOpposite.op (ratBilinAdjoint hS (f * g)) =
        MulOpposite.op (ratBilinAdjoint hS f) * MulOpposite.op (ratBilinAdjoint hS g)
      rw [ratBilinAdjoint_mul, MulOpposite.op_mul])

/-- Evaluation of `ratBilinAdjointAlgEquiv` into `(Module.End ℚ Vℚ)ᵐᵒᵖ`. -/
@[simp]
theorem ratBilinAdjointAlgEquiv_apply {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate)
    {r : ℚ} (hr : r * r = 1) (hsymm : ∀ x y : Vℚ, S y x = r * S x y) (f : Module.End ℚ Vℚ) :
    ratBilinAdjointAlgEquiv hS hr hsymm f = MulOpposite.op (ratBilinAdjoint hS f) := by
  rfl

/-- Evaluation of the inverse of `ratBilinAdjointAlgEquiv`. -/
@[simp]
theorem ratBilinAdjointAlgEquiv_symm_apply {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate)
    {r : ℚ} (hr : r * r = 1) (hsymm : ∀ x y : Vℚ, S y x = r * S x y)
    (f : (Module.End ℚ Vℚ)ᵐᵒᵖ) :
    (ratBilinAdjointAlgEquiv hS hr hsymm).symm f = ratBilinAdjoint hS (MulOpposite.unop f) := by
  rfl

end RatBilinAdjoint

/-! ### Hermitian orthogonal basis and trace helpers -/

section HermitianTraceAux

private theorem exists_ortho_basis_sesq {W : Type w} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (h : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ)
    (hsym : h.IsSymm) (hne : ∀ x : W, x ≠ 0 → h x x ≠ 0) :
    ∃ b : Basis (Fin (finrank ℂ W)) ℂ W, h.IsOrthoᵢ b := by
  suffices ∀ (d : ℕ) (U : Type w) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (f : U →ₗ[ℂ] W), Function.Injective f → finrank ℂ U = d →
      ∃ b : Basis (Fin d) ℂ U, ∀ i j : Fin d, i ≠ j → h (f (b i)) (f (b j)) = 0 by
    exact this (finrank ℂ W) W LinearMap.id Function.injective_id rfl
  intro d
  induction d with
  | zero =>
    intro U _ _ _ _ _ hU
    exact ⟨basisOfFinrankZero hU, fun i ↦ Fin.elim0 i⟩
  | succ d ih =>
    intro U _ _ _ f hf hU
    have hnt : Nontrivial U := Module.nontrivial_of_finrank_eq_succ hU
    obtain ⟨x, hx0⟩ := exists_ne (0 : U)
    have hfx0 : f x ≠ 0 := fun h0 ↦ hx0 (hf (h0.trans (map_zero f).symm))
    have hself : h (f x) (f x) ≠ 0 := hne (f x) hfx0
    let K : Submodule ℂ U := LinearMap.ker ((h (f x)).comp f)
    have hspan_disj : Disjoint (ℂ ∙ x) K := by
      rw [Submodule.disjoint_def]
      intro y hy1 hy2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy1
      have hc0 : c * h (f x) (f x) = 0 := by
        simpa [K, LinearMap.mem_ker, map_smul, smul_eq_mul] using hy2
      rcases mul_eq_zero.mp hc0 with rfl | habs
      · simp
      · exact absurd habs hself
    have hspan_sup : (ℂ ∙ x) ⊔ K = ⊤ :=
      LinearMap.span_singleton_sup_ker_eq_top ((h (f x)).comp f) hself
    have hcompl : IsCompl (ℂ ∙ x) K := ⟨hspan_disj, codisjoint_iff.mpr hspan_sup⟩
    have hdimK : finrank ℂ K = d := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
      rw [finrank_span_singleton hx0, hU] at hsum
      omega
    obtain ⟨v', hv'⟩ := ih K (f.comp K.subtype) (hf.comp K.injective_subtype) hdimK
    let b : Basis (Fin (d + 1)) ℂ U := Basis.mkFinCons x v'
      (by
        rintro c y hy hc
        rw [add_eq_zero_iff_neg_eq] at hc
        rw [← hc, Submodule.neg_mem_iff] at hy
        have h0 := Submodule.disjoint_def.mp hspan_disj (c • x)
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)) hy
        exact (smul_eq_zero.mp h0).resolve_right hx0)
      (by
        intro y
        refine ⟨-h (f x) (f y) / h (f x) (f x), ?_⟩
        simp only [K, LinearMap.mem_ker, LinearMap.comp_apply, map_add, map_smul, smul_eq_mul]
        rw [div_mul_cancel₀ _ hself, add_neg_cancel])
    refine ⟨b, ?_⟩
    rw [Basis.coe_mkFinCons]
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd rfl hij
    · simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
      exact LinearMap.mem_ker.mp (v' j').2
    · simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
      have h0 : h (f x) (f (v' i')) = 0 := LinearMap.mem_ker.mp (v' i').2
      have hsym_eq := hsym.eq (f (v' i')) (f x)
      exact (starRingEnd ℂ).injective (by rw [hsym_eq, h0, map_zero])
    · simp only [Fin.cons_succ, Function.comp_apply]
      exact hv' i' j' fun h' ↦ hij (congrArg Fin.succ h')

private theorem trace_eq_sum_diag_of_isOrtho {W : Type w} [AddCommGroup W] [Module ℂ W]
    {ι : Type*} [Fintype ι] (b : Basis ι ℂ W)
    (h : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ) (horth : h.IsOrthoᵢ b)
    (hne : ∀ i, h (b i) (b i) ≠ 0) (T : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ W T = ∑ i, h (b i) (T (b i)) / h (b i) (b i) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b T]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hsum : h (b i) (T (b i)) = b.repr (T (b i)) i * h (b i) (b i) := by
    conv_lhs => rw [← b.sum_repr (T (b i))]
    rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [map_smul, smul_eq_mul, horth hji.symm, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum, mul_div_cancel_right₀ _ (hne i)]

private theorem rationalMapToComplex_eq_zero_iff {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) (f : Module.End ℚ Vℚ) :
    rationalMapToComplex hℚ hℂ hℚ hℂ f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← LinearMap.ker_eq_top, ← top_le_iff,
    ← rationalToComplexSubmodule_le_iff hℚ hℂ ⊤ (LinearMap.ker f),
    rationalToComplexSubmodule_top, ← ker_rationalMapToComplex hℚ hℂ hℚ hℂ f, h,
    LinearMap.ker_zero]

private theorem trace_rationalMapToComplex {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) [FiniteDimensional ℚ Vℚ]
    (f : Module.End ℚ Vℚ) :
    LinearMap.trace ℂ Vℂ (rationalMapToComplex hℚ hℂ hℚ hℂ f) =
      (LinearMap.trace ℚ Vℚ f : ℂ) := by
  have hconj : rationalMapToComplex hℚ hℂ hℚ hℂ f =
      (rationalToComplexLinearEquiv hℚ hℂ).conj (f.baseChange ℂ) := by
    ext t
    obtain ⟨u, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective t
    induction u using TensorProduct.inductionOn with
    | tmul z x => simp [LinearEquiv.conj_apply]
    | add a b ha hb => simp [map_add, ha, hb]
  rw [hconj, LinearMap.trace_conj', LinearMap.trace_baseChange]
  rfl

end HermitianTraceAux

/-! ### Polarization adjoint, the Rosati involution, trace positivity, and semisimplicity -/

namespace RatPolarization

section Rosati

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n} [FiniteDimensional ℚ Vℚ]

private theorem negOnePow_mul_self_rat (k : ℤ) :
    (k.negOnePow : ℚ) * (k.negOnePow : ℚ) = 1 := by
  rcases Int.even_or_odd k with hk | hk
  · rw [Int.negOnePow_even _ hk]
    norm_num
  · rw [Int.negOnePow_odd _ hk]
    norm_num

/-- **The `P.S`-adjoint** `f ↦ f†` on `Module.End ℚ Vℚ` associated with a rational polarization
`P : RatPolarization hℚ hℂ hs`, uniquely characterized by `P.S (f x) y = P.S x (P.adjoint f y)`. -/
noncomputable def adjoint (P : RatPolarization hℚ hℂ hs) :
    Module.End ℚ Vℚ →ₗ[ℚ] Module.End ℚ Vℚ :=
  ratBilinAdjoint P.isRatPolarization.nondegenerate

/-- Explicit definition of `RatPolarization.adjoint` via `ratBilinAdjoint`. -/
theorem adjoint_def (P : RatPolarization hℚ hℂ hs) (f : Module.End ℚ Vℚ) :
    P.adjoint f = ratBilinAdjoint P.isRatPolarization.nondegenerate f := by
  rfl

/-- Defining pairing identity `P.S x (P.adjoint f y) = P.S (f x) y`. -/
@[simp, grind =]
theorem apply_adjoint (P : RatPolarization hℚ hℂ hs) (f : Module.End ℚ Vℚ) (x y : Vℚ) :
    P.S x (P.adjoint f y) = P.S (f x) y :=
  apply_ratBilinAdjoint P.isRatPolarization.nondegenerate f x y

/-- Uniqueness characterization of `P.adjoint f`: an endomorphism `g` satisfies
`P.S (f x) y = P.S x (g y)` for all `x, y : Vℚ` if and only if `g = P.adjoint f`. -/
theorem eq_adjoint_iff (P : RatPolarization hℚ hℂ hs) {f g : Module.End ℚ Vℚ} :
    (∀ x y : Vℚ, P.S (f x) y = P.S x (g y)) ↔ g = P.adjoint f :=
  eq_ratBilinAdjoint_iff P.isRatPolarization.nondegenerate

/-- The polarization adjoint of `LinearMap.id` is `LinearMap.id`. -/
@[simp]
theorem adjoint_id (P : RatPolarization hℚ hℂ hs) :
    P.adjoint LinearMap.id = LinearMap.id :=
  ratBilinAdjoint_id P.isRatPolarization.nondegenerate

/-- The polarization adjoint of `1` is `1`. -/
@[simp]
theorem adjoint_one (P : RatPolarization hℚ hℂ hs) :
    P.adjoint 1 = 1 :=
  ratBilinAdjoint_one P.isRatPolarization.nondegenerate

/-- The polarization adjoint reverses composition: `(f ∘ g)† = g† ∘ f†`. -/
@[simp]
theorem adjoint_comp (P : RatPolarization hℚ hℂ hs) (f g : Module.End ℚ Vℚ) :
    P.adjoint (f ∘ₗ g) = P.adjoint g ∘ₗ P.adjoint f :=
  ratBilinAdjoint_comp P.isRatPolarization.nondegenerate f g

/-- The polarization adjoint reverses multiplication in `Module.End ℚ Vℚ`. -/
@[simp]
theorem adjoint_mul (P : RatPolarization hℚ hℂ hs) (f g : Module.End ℚ Vℚ) :
    P.adjoint (f * g) = P.adjoint g * P.adjoint f :=
  ratBilinAdjoint_mul P.isRatPolarization.nondegenerate f g

/-- The polarization adjoint is involutive: `(f†)† = f`. -/
@[simp]
theorem adjoint_adjoint (P : RatPolarization hℚ hℂ hs) (f : Module.End ℚ Vℚ) :
    P.adjoint (P.adjoint f) = f :=
  ratBilinAdjoint_involutive P.isRatPolarization.nondegenerate
    (negOnePow_mul_self_rat n) P.isRatPolarization.symm_weight f

/-- The polarization adjoint bundled as an involutive `ℚ`-algebra anti-automorphism, i.e., a
`ℚ`-algebra equivalence `Module.End ℚ Vℚ ≃ₐ[ℚ] (Module.End ℚ Vℚ)ᵐᵒᵖ`. -/
noncomputable def adjointAlgEquiv (P : RatPolarization hℚ hℂ hs) :
    Module.End ℚ Vℚ ≃ₐ[ℚ] (Module.End ℚ Vℚ)ᵐᵒᵖ :=
  ratBilinAdjointAlgEquiv P.isRatPolarization.nondegenerate
    (negOnePow_mul_self_rat n) P.isRatPolarization.symm_weight

/-- Evaluation of `RatPolarization.adjointAlgEquiv`. -/
@[simp]
theorem adjointAlgEquiv_apply (P : RatPolarization hℚ hℂ hs) (f : Module.End ℚ Vℚ) :
    P.adjointAlgEquiv f = MulOpposite.op (P.adjoint f) := by
  rfl

/-- Evaluation of the inverse of `RatPolarization.adjointAlgEquiv`. -/
@[simp]
theorem adjointAlgEquiv_symm_apply (P : RatPolarization hℚ hℂ hs) (f : (Module.End ℚ Vℚ)ᵐᵒᵖ) :
    P.adjointAlgEquiv.symm f = P.adjoint (MulOpposite.unop f) := by
  rfl

/-- The polarization adjoint preserves rational traces. -/
@[simp]
theorem trace_adjoint (P : RatPolarization hℚ hℂ hs) (f : Module.End ℚ Vℚ) :
    LinearMap.trace ℚ Vℚ (P.adjoint f) = LinearMap.trace ℚ Vℚ f :=
  trace_ratBilinAdjoint P.isRatPolarization.nondegenerate f

/-- After complexification, `rationalMapToComplex hℚ hℂ hℚ hℂ (P.adjoint f)` is the right
bilinear adjoint of `rationalMapToComplex hℚ hℂ hℚ hℂ f` for `ratBilinFormToComplex hℚ hℂ P.S`. -/
theorem ratBilinFormToComplex_adjoint (P : RatPolarization hℚ hℂ hs) (f : Module.End ℚ Vℚ)
    (u v : Vℂ) :
    ratBilinFormToComplex hℚ hℂ P.S (rationalMapToComplex hℚ hℂ hℚ hℂ f u) v =
      ratBilinFormToComplex hℚ hℂ P.S u (rationalMapToComplex hℚ hℂ hℚ hℂ (P.adjoint f) v) := by
  have hforms : (ratBilinFormToComplex hℚ hℂ P.S).comp
      (rationalMapToComplex hℚ hℂ hℚ hℂ f) LinearMap.id =
      (ratBilinFormToComplex hℚ hℂ P.S).comp
        LinearMap.id (rationalMapToComplex hℚ hℂ hℚ hℂ (P.adjoint f)) := by
    rw [← rationalMapToComplex_id hℚ hℂ, ← ratBilinFormToComplex_comp hℚ hℂ hℚ hℂ,
      ← ratBilinFormToComplex_comp hℚ hℂ hℚ hℂ]
    congr 1
    ext x y
    exact (P.apply_adjoint f x y).symm
  exact congr($(hforms) u v)

/-- **Hermitian adjoint compatibility.** For every `f ∈ ratHodgeEndSubalgebra hℚ hℂ hs` and all
`u, v : Vℂ`, the complexification of `P.adjoint f` is the Hermitian adjoint of the complexification
of `f` with respect to the Hodge form `P.hodgeForm`. -/
theorem hodgeForm_rationalMapToComplex_left (P : RatPolarization hℚ hℂ hs) {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) (u v : Vℂ) :
    P.hodgeForm (rationalMapToComplex hℚ hℂ hℚ hℂ f u) v =
      P.hodgeForm u (rationalMapToComplex hℚ hℂ hℚ hℂ (P.adjoint f) v) := by
  rw [P.hodgeForm_apply, P.hodgeForm_apply, ← rationalMapToComplex_commutes_conj hℚ hℂ hℚ hℂ f u,
    ← commutes_weilOperator_of_mem_ratHodgeEndSubalgebra hf (latticeConj hℂ u),
    P.ratBilinFormToComplex_adjoint f]

/-- **Stability of Hodge endomorphisms under the polarization adjoint.** If
`f ∈ ratHodgeEndSubalgebra hℚ hℂ hs`, then `P.adjoint f ∈ ratHodgeEndSubalgebra hℚ hℂ hs`. -/
theorem adjoint_mem_ratHodgeEndSubalgebra (P : RatPolarization hℚ hℂ hs) {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) :
    P.adjoint f ∈ ratHodgeEndSubalgebra hℚ hℂ hs := by
  let gℂ := rationalMapToComplex hℚ hℂ hℚ hℂ (P.adjoint f)
  have hpiece : ∀ p : ℤ, (hs.piece p).map gℂ ≤ hs.piece p := by
    intro p
    rintro _ ⟨v, hv, rfl⟩
    refine hs.mem_of_proj_mem fun q ↦ ?_
    rcases eq_or_ne q p with hqp | hqp
    · rw [hqp]
      exact hs.proj_mem p (gℂ v)
    · have hproj_zero : hs.proj q (gℂ v) = 0 := by
        let w := hs.proj q (gℂ v)
        have hw_mem : w ∈ hs.piece q := hs.proj_mem q (gℂ v)
        have hself : P.hodgeForm w (gℂ v) = P.hodgeForm w w := by
          have hfun : (P.hodgeForm w) ∘ₗ hs.proj q = P.hodgeForm w :=
            hs.addHom_ext_of_piece fun r z hz ↦ by
              rcases eq_or_ne r q with rfl | hrq
              · simp [hs.proj_apply_of_mem hz]
              · rw [LinearMap.comp_apply, hs.proj_apply_eq_zero_of_mem_of_ne hz hrq, map_zero,
                  P.hodgeForm_eq_zero_of_mem_piece hrq.symm hw_mem hz]
          exact (DFunLike.congr_fun hfun (gℂ v)).symm
        have hfw : rationalMapToComplex hℚ hℂ hℚ hℂ f w ∈ hs.piece q :=
          map_mem_piece_of_mem_ratHodgeEndSubalgebra hf hw_mem
        have horth : P.hodgeForm w (gℂ v) = 0 := by
          rw [← P.hodgeForm_rationalMapToComplex_left hf w v]
          exact P.hodgeForm_eq_zero_of_mem_piece hqp hfw hv
        exact P.hodgeForm_self_eq_zero_iff.mp (hself.symm.trans horth)
      rw [hproj_zero]
      exact (hs.piece p).zero_mem
  rw [mem_ratHodgeEndSubalgebra_iff]
  intro p
  refine (Submodule.map_mono (le_of_eq (hs.F_eq_iSup_piece p))).trans ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun q ↦ ?_
  rw [Submodule.map_iSup]
  exact iSup_le fun hpq ↦ (hpiece q).trans ((hs.piece_le_F q).trans (hs.F_antitone hpq))

/-- **The Rosati involution** `x ↦ x†` on `ratHodgeEndSubalgebra hℚ hℂ hs` induced by a rational
polarization `P`, bundled as a `ℚ`-linear endomorphism. -/
noncomputable def rosatiInvolution (P : RatPolarization hℚ hℂ hs) :
    ratHodgeEndSubalgebra hℚ hℂ hs →ₗ[ℚ] ratHodgeEndSubalgebra hℚ hℂ hs where
  toFun x := ⟨P.adjoint x.1, P.adjoint_mem_ratHodgeEndSubalgebra x.2⟩
  map_add' x y := Subtype.ext (map_add P.adjoint x.1 y.1)
  map_smul' q x := Subtype.ext (map_smul P.adjoint q x.1)

/-- Explicit subtype formula for `RatPolarization.rosatiInvolution`. -/
theorem rosatiInvolution_def (P : RatPolarization hℚ hℂ hs)
    (x : ratHodgeEndSubalgebra hℚ hℂ hs) :
    P.rosatiInvolution x = ⟨P.adjoint x.1, P.adjoint_mem_ratHodgeEndSubalgebra x.2⟩ := by
  rfl

/-- Coercion of `P.rosatiInvolution x` to `Module.End ℚ Vℚ` is `P.adjoint x.1`. -/
@[simp, grind =]
theorem coe_rosatiInvolution (P : RatPolarization hℚ hℂ hs)
    (x : ratHodgeEndSubalgebra hℚ hℂ hs) :
    (P.rosatiInvolution x : Module.End ℚ Vℚ) = P.adjoint x.1 := by
  rfl

/-- The Rosati involution sends `1` to `1`. -/
@[simp]
theorem rosatiInvolution_one (P : RatPolarization hℚ hℂ hs) :
    P.rosatiInvolution 1 = 1 :=
  Subtype.ext P.adjoint_one

/-- The Rosati involution reverses multiplication in `ratHodgeEndSubalgebra`. -/
@[simp]
theorem rosatiInvolution_mul (P : RatPolarization hℚ hℂ hs)
    (x y : ratHodgeEndSubalgebra hℚ hℂ hs) :
    P.rosatiInvolution (x * y) = P.rosatiInvolution y * P.rosatiInvolution x :=
  Subtype.ext (P.adjoint_mul x.1 y.1)

/-- The Rosati involution is involutive: `(x†)† = x`. -/
@[simp]
theorem rosatiInvolution_rosatiInvolution (P : RatPolarization hℚ hℂ hs)
    (x : ratHodgeEndSubalgebra hℚ hℂ hs) :
    P.rosatiInvolution (P.rosatiInvolution x) = x :=
  Subtype.ext (P.adjoint_adjoint x.1)

/-- **The Rosati involution** bundled as a `ℚ`-algebra anti-automorphism, i.e., a `ℚ`-algebra
equivalence `ratHodgeEndSubalgebra hℚ hℂ hs ≃ₐ[ℚ] (ratHodgeEndSubalgebra hℚ hℂ hs)ᵐᵒᵖ`. -/
noncomputable def rosatiAlgEquiv (P : RatPolarization hℚ hℂ hs) :
    ratHodgeEndSubalgebra hℚ hℂ hs ≃ₐ[ℚ] (ratHodgeEndSubalgebra hℚ hℂ hs)ᵐᵒᵖ :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofInvolutive P.rosatiInvolution P.rosatiInvolution_rosatiInvolution ≪≫ₗ
      MulOpposite.opLinearEquiv ℚ)
    (by
      change MulOpposite.op (P.rosatiInvolution 1) = 1
      simp)
    (fun x y ↦ by
      change MulOpposite.op (P.rosatiInvolution (x * y)) =
        MulOpposite.op (P.rosatiInvolution x) * MulOpposite.op (P.rosatiInvolution y)
      rw [P.rosatiInvolution_mul, MulOpposite.op_mul])

/-- Evaluation of `RatPolarization.rosatiAlgEquiv`. -/
@[simp]
theorem rosatiAlgEquiv_apply (P : RatPolarization hℚ hℂ hs)
    (x : ratHodgeEndSubalgebra hℚ hℂ hs) :
    P.rosatiAlgEquiv x = MulOpposite.op (P.rosatiInvolution x) := by
  rfl

/-- Evaluation of the inverse of `RatPolarization.rosatiAlgEquiv`. -/
@[simp]
theorem rosatiAlgEquiv_symm_apply (P : RatPolarization hℚ hℂ hs)
    (x : (ratHodgeEndSubalgebra hℚ hℂ hs)ᵐᵒᵖ) :
    P.rosatiAlgEquiv.symm x = P.rosatiInvolution (MulOpposite.unop x) := by
  rfl

/-! ### Rosati trace positivity and the Rosati trace form -/

private theorem complex_trace_adjoint_comp_self_expansion (P : RatPolarization hℚ hℂ hs)
    {f : Module.End ℚ Vℚ} (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) :
    have : FiniteDimensional ℂ Vℂ :=
      Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
    ∃ b : Basis (Fin (finrank ℂ Vℂ)) ℂ Vℂ,
      (LinearMap.trace ℚ Vℚ (P.adjoint f ∘ₗ f) : ℂ) =
        ∑ i, P.hodgeForm (rationalMapToComplex hℚ hℂ hℚ hℂ f (b i))
          (rationalMapToComplex hℚ hℂ hℚ hℂ f (b i)) / P.hodgeForm (b i) (b i) := by
  classical
  have : FiniteDimensional ℂ Vℂ :=
    Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
  obtain ⟨b, horth⟩ := exists_ortho_basis_sesq P.hodgeForm P.isSymm_hodgeForm
    fun x hx ↦ (P.hodgeForm_self_pos hx).ne'
  have hne : ∀ i, P.hodgeForm (b i) (b i) ≠ 0 :=
    fun i ↦ (P.hodgeForm_self_pos (b.ne_zero i)).ne'
  refine ⟨b, ?_⟩
  rw [← trace_rationalMapToComplex hℚ hℂ (P.adjoint f ∘ₗ f),
    rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ f (P.adjoint f),
    trace_eq_sum_diag_of_isOrtho b P.hodgeForm horth hne]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, ← P.hodgeForm_rationalMapToComplex_left hf]

private theorem div_pos_of_complex_pos {z w : ℂ} (hz : 0 < z) (hw : 0 < w) : 0 < z / w := by
  rw [Complex.pos_iff] at hz hw
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hz.2.symm
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hw.2.symm
  rw [hz_eq, hw_eq, ← Complex.ofReal_div, Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_pos hz.1 hw.1, rfl⟩

/-- **Rosati trace nonnegativity.** For every `f ∈ ratHodgeEndSubalgebra hℚ hℂ hs`, the rational
trace `LinearMap.trace ℚ Vℚ (P.adjoint f ∘ₗ f)` is nonnegative. -/
theorem trace_adjoint_comp_self_nonneg (P : RatPolarization hℚ hℂ hs) {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) :
    0 ≤ LinearMap.trace ℚ Vℚ (P.adjoint f ∘ₗ f) := by
  have : FiniteDimensional ℂ Vℂ :=
    Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
  obtain ⟨b, htr⟩ := P.complex_trace_adjoint_comp_self_expansion hf
  have hnonneg_C : (0 : ℂ) ≤ (LinearMap.trace ℚ Vℚ (P.adjoint f ∘ₗ f) : ℂ) := by
    rw [htr]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases eq_or_ne (rationalMapToComplex hℚ hℂ hℚ hℂ f (b i)) 0 with h0 | h0
    · simp [h0]
    · exact (div_pos_of_complex_pos (P.hodgeForm_self_pos h0)
        (P.hodgeForm_self_pos (b.ne_zero i))).le
  have hre := (Complex.nonneg_iff.mp hnonneg_C).1
  simpa using hre

/-- **Strict Rosati trace positivity.** For every nonzero `f ∈ ratHodgeEndSubalgebra hℚ hℂ hs`,
`0 < LinearMap.trace ℚ Vℚ (P.adjoint f ∘ₗ f)`. -/
theorem trace_adjoint_comp_self_pos (P : RatPolarization hℚ hℂ hs) {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) (hf0 : f ≠ 0) :
    0 < LinearMap.trace ℚ Vℚ (P.adjoint f ∘ₗ f) := by
  have : FiniteDimensional ℂ Vℂ :=
    Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
  obtain ⟨b, htr⟩ := P.complex_trace_adjoint_comp_self_expansion hf
  have hfℂ_ne : rationalMapToComplex hℚ hℂ hℚ hℂ f ≠ 0 :=
    mt (rationalMapToComplex_eq_zero_iff hℚ hℂ f).mp hf0
  obtain ⟨i, hi⟩ : ∃ i, rationalMapToComplex hℚ hℂ hℚ hℂ f (b i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hfℂ_ne (b.ext fun i ↦ by simp [hcon i])
  have hpos_C : (0 : ℂ) < (LinearMap.trace ℚ Vℚ (P.adjoint f ∘ₗ f) : ℂ) := by
    rw [htr]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases eq_or_ne (rationalMapToComplex hℚ hℂ hℚ hℂ f (b j)) 0 with h0 | h0
      · simp [h0]
      · exact (div_pos_of_complex_pos (P.hodgeForm_self_pos h0)
          (P.hodgeForm_self_pos (b.ne_zero j))).le
    · exact div_pos_of_complex_pos (P.hodgeForm_self_pos hi)
        (P.hodgeForm_self_pos (b.ne_zero i))
  have hre := (Complex.pos_iff.mp hpos_C).1
  simpa using hre

/-- For `f ∈ ratHodgeEndSubalgebra hℚ hℂ hs`, `LinearMap.trace ℚ Vℚ (P.adjoint f ∘ₗ f) = 0` holds
if and only if `f = 0`. -/
theorem trace_adjoint_comp_self_eq_zero_iff (P : RatPolarization hℚ hℂ hs) {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) :
    LinearMap.trace ℚ Vℚ (P.adjoint f ∘ₗ f) = 0 ↔ f = 0 :=
  ⟨fun h ↦ by
      by_contra hf0
      exact (P.trace_adjoint_comp_self_pos hf hf0).ne' h,
    fun h ↦ by simp [h]⟩

/-- For `f ∈ ratHodgeEndSubalgebra hℚ hℂ hs`, `P.adjoint f ∘ₗ f = 0` iff `f = 0`. -/
theorem adjoint_comp_self_eq_zero_iff (P : RatPolarization hℚ hℂ hs) {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) :
    P.adjoint f ∘ₗ f = 0 ↔ f = 0 :=
  ⟨fun h ↦ (P.trace_adjoint_comp_self_eq_zero_iff hf).mp (by simp [h]),
    fun h ↦ by simp [h]⟩

/-- In `ratHodgeEndSubalgebra`, `x† * x = 0` holds if and only if `x = 0`. -/
@[simp]
theorem rosatiInvolution_mul_self_eq_zero_iff (P : RatPolarization hℚ hℂ hs)
    {x : ratHodgeEndSubalgebra hℚ hℂ hs} :
    P.rosatiInvolution x * x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by simp [h]⟩
  exact (P.adjoint_comp_self_eq_zero_iff x.2).mp (congrArg Subtype.val h)

/-- **The Rosati trace form** `(x, y) ↦ Tr_ℚ(x† ∘ y)` on `ratHodgeEndSubalgebra hℚ hℂ hs`. -/
noncomputable def rosatiTraceForm (P : RatPolarization hℚ hℂ hs) :
    LinearMap.BilinForm ℚ (ratHodgeEndSubalgebra hℚ hℂ hs) where
  toFun x :=
    { toFun := fun y ↦ LinearMap.trace ℚ Vℚ ((P.rosatiInvolution x).1 ∘ₗ y.1)
      map_add' := fun y₁ y₂ ↦ by simp [LinearMap.comp_add]
      map_smul' := fun q y ↦ by simp [LinearMap.comp_smul] }
  map_add' x₁ x₂ := by ext y; simp [LinearMap.add_comp]
  map_smul' q x := by ext y; simp [LinearMap.smul_comp]

/-- Explicit definition of `RatPolarization.rosatiTraceForm`. -/
theorem rosatiTraceForm_def (P : RatPolarization hℚ hℂ hs)
    (x y : ratHodgeEndSubalgebra hℚ hℂ hs) :
    P.rosatiTraceForm x y = LinearMap.trace ℚ Vℚ ((P.rosatiInvolution x).1 ∘ₗ y.1) := by
  rfl

/-- Evaluation of `RatPolarization.rosatiTraceForm` as `Tr_ℚ(x† ∘ y)`. -/
@[simp, grind =]
theorem rosatiTraceForm_apply (P : RatPolarization hℚ hℂ hs)
    (x y : ratHodgeEndSubalgebra hℚ hℂ hs) :
    P.rosatiTraceForm x y = LinearMap.trace ℚ Vℚ (P.adjoint x.1 ∘ₗ y.1) := by
  rfl

/-- **The Rosati trace form is symmetric.** -/
theorem isSymm_rosatiTraceForm (P : RatPolarization hℚ hℂ hs) :
    P.rosatiTraceForm.IsSymm where
  eq x y := by
    rw [rosatiTraceForm_apply, rosatiTraceForm_apply,
      ← P.trace_adjoint (P.adjoint x.1 ∘ₗ y.1), P.adjoint_comp, P.adjoint_adjoint]

/-- The Rosati trace form is nonnegative on the diagonal. -/
theorem rosatiTraceForm_self_nonneg (P : RatPolarization hℚ hℂ hs)
    (x : ratHodgeEndSubalgebra hℚ hℂ hs) :
    0 ≤ P.rosatiTraceForm x x :=
  P.trace_adjoint_comp_self_nonneg x.2

/-- **The Rosati trace form is positive definite.** -/
theorem rosatiTraceForm_self_pos (P : RatPolarization hℚ hℂ hs)
    {x : ratHodgeEndSubalgebra hℚ hℂ hs} (hx : x ≠ 0) :
    0 < P.rosatiTraceForm x x :=
  P.trace_adjoint_comp_self_pos x.2 (Subtype.coe_ne_coe.mpr hx)

/-- The Rosati trace form vanishes on `(x, x)` if and only if `x = 0`. -/
theorem rosatiTraceForm_self_eq_zero_iff (P : RatPolarization hℚ hℂ hs)
    {x : ratHodgeEndSubalgebra hℚ hℂ hs} :
    P.rosatiTraceForm x x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by
      by_contra hx
      exact (P.rosatiTraceForm_self_pos hx).ne' h,
    fun h ↦ by simp [h]⟩

/-- **The Rosati trace form is nondegenerate.** -/
theorem nondegenerate_rosatiTraceForm (P : RatPolarization hℚ hℂ hs) :
    P.rosatiTraceForm.Nondegenerate :=
  ⟨fun x hx ↦ P.rosatiTraceForm_self_eq_zero_iff.mp (hx x),
    fun y hy ↦ P.rosatiTraceForm_self_eq_zero_iff.mp (hy y)⟩

/-! ### Semisimplicity of the rational Hodge endomorphism algebra -/

private theorem eq_zero_of_rosatiInvolution_eq_self_of_two_pow_eq_zero
    (P : RatPolarization hℚ hℂ hs) :
    ∀ (m : ℕ) {a : ratHodgeEndSubalgebra hℚ hℂ hs},
      P.rosatiInvolution a = a → a ^ (2 ^ m) = 0 → a = 0
  | 0, a, _, hpow => by simpa using hpow
  | m + 1, a, ha, hpow => by
    let b : ratHodgeEndSubalgebra hℚ hℂ hs := a ^ (2 ^ m)
    have hb_self : P.rosatiInvolution b = b := by
      have hcomm : ∀ k : ℕ, P.rosatiInvolution (a ^ k) = a ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, P.rosatiInvolution_mul, ih, ha, ← pow_succ', pow_succ]
      exact hcomm (2 ^ m)
    have hb_mul : P.rosatiInvolution b * b = 0 := by
      rw [hb_self]
      calc a ^ (2 ^ m) * a ^ (2 ^ m)
          = a ^ (2 ^ m + 2 ^ m) := (pow_add a (2 ^ m) (2 ^ m)).symm
        _ = a ^ (2 ^ (m + 1)) := by rw [← two_mul, pow_succ']
        _ = 0 := hpow
    have hb0 : a ^ (2 ^ m) = 0 := P.rosatiInvolution_mul_self_eq_zero_iff.mp hb_mul
    exact P.eq_zero_of_rosatiInvolution_eq_self_of_two_pow_eq_zero m ha hb0

/-- **Self-adjoint nilpotent elements vanish.** If `a : ratHodgeEndSubalgebra hℚ hℂ hs` satisfies
`P.rosatiInvolution a = a` and `a ^ k = 0` for some `k` (e.g. `1 ≤ k`), then `a = 0`. -/
theorem eq_zero_of_rosatiInvolution_eq_self_of_pow_eq_zero (P : RatPolarization hℚ hℂ hs)
    {a : ratHodgeEndSubalgebra hℚ hℂ hs} (ha : P.rosatiInvolution a = a) {k : ℕ}
    (hk : a ^ k = 0) : a = 0 := by
  have hle : k ≤ 2 ^ k := Nat.le_of_lt k.lt_two_pow_self
  have hpow : a ^ (2 ^ k) = 0 := by
    rw [← Nat.add_sub_of_le hle, pow_add, hk, zero_mul]
  exact P.eq_zero_of_rosatiInvolution_eq_self_of_two_pow_eq_zero k ha hpow

/-- Any Rosati-self-adjoint nilpotent element of `ratHodgeEndSubalgebra` vanishes. -/
theorem eq_zero_of_rosatiInvolution_eq_self_of_isNilpotent (P : RatPolarization hℚ hℂ hs)
    {a : ratHodgeEndSubalgebra hℚ hℂ hs} (ha : P.rosatiInvolution a = a)
    (hnil : IsNilpotent a) : a = 0 := by
  obtain ⟨k, hk⟩ := hnil
  exact P.eq_zero_of_rosatiInvolution_eq_self_of_pow_eq_zero ha hk

/-- **The Jacobson radical of the rational Hodge endomorphism algebra vanishes.** -/
theorem jacobson_ratHodgeEndSubalgebra_eq_bot (P : RatPolarization hℚ hℂ hs) :
    Ring.jacobson (ratHodgeEndSubalgebra hℚ hℂ hs) = ⊥ := by
  have : IsArtinianRing (ratHodgeEndSubalgebra hℚ hℂ hs) :=
    IsArtinianRing.of_finite ℚ (ratHodgeEndSubalgebra hℚ hℂ hs)
  obtain ⟨m, hm⟩ : IsNilpotent (Ring.jacobson (ratHodgeEndSubalgebra hℚ hℂ hs)) :=
    IsSemiprimaryRing.isNilpotent
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  let a : ratHodgeEndSubalgebra hℚ hℂ hs := P.rosatiInvolution x * x
  have ha_mem : a ∈ Ring.jacobson (ratHodgeEndSubalgebra hℚ hℂ hs) :=
    (Ring.jacobson (ratHodgeEndSubalgebra hℚ hℂ hs)).mul_mem_left (P.rosatiInvolution x) hx
  have ha_pow_mem : a ^ m ∈ (Ring.jacobson (ratHodgeEndSubalgebra hℚ hℂ hs)) ^ m :=
    Ideal.pow_mem_pow ha_mem m
  rw [hm, Ideal.zero_eq_bot, Submodule.mem_bot] at ha_pow_mem
  have ha_self : P.rosatiInvolution a = a := by
    simp [a]
  have ha0 : a = 0 := P.eq_zero_of_rosatiInvolution_eq_self_of_pow_eq_zero ha_self ha_pow_mem
  rw [Submodule.mem_bot]
  exact P.rosatiInvolution_mul_self_eq_zero_iff.mp ha0

/-- **Semisimplicity of the rational Hodge endomorphism algebra.** Over a finite-dimensional
rational carrier `Vℚ`, the existence of a rational polarization makes
`ratHodgeEndSubalgebra hℚ hℂ hs` a semisimple ring. -/
theorem isSemisimpleRing_ratHodgeEndSubalgebra (P : RatPolarization hℚ hℂ hs) :
    IsSemisimpleRing (ratHodgeEndSubalgebra hℚ hℂ hs) := by
  have : IsArtinianRing (ratHodgeEndSubalgebra hℚ hℂ hs) :=
    IsArtinianRing.of_finite ℚ (ratHodgeEndSubalgebra hℚ hℂ hs)
  exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr P.jacobson_ratHodgeEndSubalgebra_eq_bot

end Rosati

end RatPolarization

/-- Over a finite-dimensional rational carrier `Vℚ`, the rational Hodge endomorphism algebra of any
rationally polarizable pure Hodge structure is a semisimple ring. -/
theorem isSemisimpleRing_ratHodgeEndSubalgebra_of_isRatPolarizable
    {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
    [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} [FiniteDimensional ℚ Vℚ]
    (hpol : IsRatPolarizable hℚ hℂ hs) :
    IsSemisimpleRing (ratHodgeEndSubalgebra hℚ hℂ hs) := by
  obtain ⟨P⟩ := isRatPolarizable_iff_nonempty.mp hpol
  exact P.isSemisimpleRing_ratHodgeEndSubalgebra

/-! ### Division-algebra rigidity for simple pure Hodge structures -/

section DivisionRingRigidity

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n}

/-- If `⊤ : RationalHodgeSubstructure hℚ hs` is an atom (i.e., `hs` is simple), then `Vℚ` is
nontrivial. -/
theorem nontrivial_of_isAtom_top (hsimple : IsAtom (⊤ : RationalHodgeSubstructure hℚ hs)) :
    Nontrivial Vℚ := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply hsimple.1
  apply RationalHodgeSubstructure.ext
  exact Subsingleton.elim _ _

/-- **Bijectivity of nonzero Hodge endomorphisms of a simple pure Hodge structure.** Without any
polarization or finite-dimensionality assumption, if `⊤ : RationalHodgeSubstructure hℚ hs` is an
atom, then every nonzero `f ∈ ratHodgeEndSubalgebra hℚ hℂ hs` is bijective on `Vℚ`. -/
theorem bijective_of_mem_ratHodgeEndSubalgebra_of_isAtom
    (hsimple : IsAtom (⊤ : RationalHodgeSubstructure hℚ hs)) {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) (hf0 : f ≠ 0) :
    Function.Bijective f := by
  have hf_morph := isMorphism_of_mem_ratHodgeEndSubalgebra hf
  let K := RationalHodgeSubstructure.ofRationalMorphismKer hf_morph
  let R := RationalHodgeSubstructure.ofRationalMorphismRange hf_morph
  have hK_ne_top : K ≠ ⊤ := fun hK ↦ hf0 <| LinearMap.ker_eq_top.mp <| by
    simpa [K] using congrArg RationalHodgeSubstructure.WQ hK
  have hK_bot : K = ⊥ := (hsimple.le_iff.mp le_top).resolve_right hK_ne_top
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp <| by
    simpa [K] using congrArg RationalHodgeSubstructure.WQ hK_bot
  have hR_ne_bot : R ≠ ⊥ := fun hR ↦ hf0 <| LinearMap.range_eq_bot.mp <| by
    simpa [R] using congrArg RationalHodgeSubstructure.WQ hR
  have hR_top : R = ⊤ := (hsimple.le_iff.mp le_top).resolve_left hR_ne_bot
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp <| by
    simpa [R] using congrArg RationalHodgeSubstructure.WQ hR_top
  exact ⟨hinj, hsurj⟩

/-- If `f ∈ ratHodgeEndSubalgebra hℚ hℂ hs` is bijective on `Vℚ`, then its `ℚ`-linear inverse also
belongs to `ratHodgeEndSubalgebra hℚ hℂ hs`. -/
theorem symm_mem_ratHodgeEndSubalgebra {f : Module.End ℚ Vℚ}
    (hf : f ∈ ratHodgeEndSubalgebra hℚ hℂ hs) (hbij : Function.Bijective f) :
    (LinearEquiv.ofBijective f hbij).symm.toLinearMap ∈ ratHodgeEndSubalgebra hℚ hℂ hs := by
  let e : Vℚ ≃ₗ[ℚ] Vℚ := LinearEquiv.ofBijective f hbij
  have hcomp_id : rationalMapToComplex hℚ hℂ hℚ hℂ f ∘ₗ
      rationalMapToComplex hℚ hℂ hℚ hℂ e.symm.toLinearMap = LinearMap.id := by
    rw [← rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ e.symm.toLinearMap f,
      show f ∘ₗ e.symm.toLinearMap = LinearMap.id from e.comp_symm,
      rationalMapToComplex_id]
  have hid_comp : rationalMapToComplex hℚ hℂ hℚ hℂ e.symm.toLinearMap ∘ₗ
      rationalMapToComplex hℚ hℂ hℚ hℂ f = LinearMap.id := by
    rw [← rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ f e.symm.toLinearMap,
      show e.symm.toLinearMap ∘ₗ f = LinearMap.id from e.symm_comp,
      rationalMapToComplex_id]
  have hf_morph := isMorphism_of_mem_ratHodgeEndSubalgebra hf
  rw [mem_ratHodgeEndSubalgebra_iff]
  intro p
  rintro _ ⟨y, hy, rfl⟩
  have hrange : y ∈ LinearMap.range (rationalMapToComplex hℚ hℂ hℚ hℂ f) ⊓ hs.F p :=
    ⟨⟨rationalMapToComplex hℚ hℂ hℚ hℂ e.symm.toLinearMap y,
      by simpa using congr($hcomp_id y)⟩, hy⟩
  rw [hf_morph.range_inf_F p] at hrange
  obtain ⟨x, hx, rfl⟩ := hrange
  have hx_eq : rationalMapToComplex hℚ hℂ hℚ hℂ e.symm.toLinearMap
      (rationalMapToComplex hℚ hℂ hℚ hℂ f x) = x := by
    simpa using congr($hid_comp x)
  rwa [hx_eq]

/-- In the rational Hodge endomorphism algebra of a simple pure Hodge structure, every nonzero
element is a unit. -/
theorem isUnit_of_ne_zero_of_isAtom (hsimple : IsAtom (⊤ : RationalHodgeSubstructure hℚ hs))
    {x : ratHodgeEndSubalgebra hℚ hℂ hs} (hx : x ≠ 0) :
    IsUnit x := by
  have hbij := bijective_of_mem_ratHodgeEndSubalgebra_of_isAtom hsimple x.2
    (Subtype.coe_ne_coe.mpr hx)
  let e : Vℚ ≃ₗ[ℚ] Vℚ := LinearEquiv.ofBijective x.1 hbij
  let y : ratHodgeEndSubalgebra hℚ hℂ hs :=
    ⟨e.symm.toLinearMap, symm_mem_ratHodgeEndSubalgebra x.2 hbij⟩
  exact ⟨⟨x, y, Subtype.ext e.comp_symm, Subtype.ext e.symm_comp⟩, rfl⟩

/-- **Division-algebra rigidity.** If `⊤ : RationalHodgeSubstructure hℚ hs` is an atom, then the
rational Hodge endomorphism algebra `ratHodgeEndSubalgebra hℚ hℂ hs` is a division ring. -/
@[implicit_reducible]
noncomputable def ratHodgeEndDivisionRing
    (hsimple : IsAtom (⊤ : RationalHodgeSubstructure hℚ hs)) :
    DivisionRing (ratHodgeEndSubalgebra hℚ hℂ hs) := by
  classical
  have : Nontrivial Vℚ := nontrivial_of_isAtom_top hsimple
  have : Nontrivial (ratHodgeEndSubalgebra hℚ hℂ hs) :=
    ⟨⟨0, 1, fun h01 ↦ one_ne_zero (α := Module.End ℚ Vℚ) (congrArg Subtype.val h01).symm⟩⟩
  exact DivisionRing.ofIsUnitOrEqZero fun x ↦
    if hx : x = 0 then Or.inr hx else Or.inl (isUnit_of_ne_zero_of_isAtom hsimple hx)

end DivisionRingRigidity

/-! ### Concrete non-vacuity and non-tautology witnesses on `StandardWeightOne (Fin 1)` -/

section Witnesses

open StandardWeightOne Matrix

private def stdRotEnd : Module.End ℚ (RationalSpace (Fin 1)) :=
  toLin' (J (Fin 1) ℚ)

private def stdShearEnd : Module.End ℚ (RationalSpace (Fin 1)) where
  toFun v i := match i with
    | .inl 0 => v (.inl 0) + v (.inr 0)
    | .inr 0 => v (.inr 0)
  map_add' u v := by ext (i | i) <;> fin_cases i <;> simp [add_add_add_comm]
  map_smul' q v := by ext (i | i) <;> fin_cases i <;> simp [mul_add]

private theorem rationalToComplexLinearEquiv_one_tmul_std
    (y : RationalSpace (Fin 1)) (i : Fin 1 ⊕ Fin 1) :
    rationalToComplexLinearEquiv (isBaseChange_latticeToRational (Fin 1))
      (isBaseChange_latticeToComplex (Fin 1)) (1 ⊗ₜ[ℚ] y) i = (y i : ℂ) := by
  induction y using (isBaseChange_latticeToRational (Fin 1)).inductionOn with
  | tmul x =>
    rw [rationalToComplexLinearEquiv_one_tmul_ι]
    simp
  | smul q x hx =>
    have hq : (1 : ℂ) ⊗ₜ[ℚ] (q • x) = (q : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] x) := by
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ q]
      rfl
    rw [hq, map_smul]
    simp [hx]
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add]
    simp [hx, hy]

private theorem rationalMapToComplex_apply_latticeToComplex_std
    (f : Module.End ℚ (RationalSpace (Fin 1))) (x : StandardWeightOne.Lattice (Fin 1))
    (i : Fin 1 ⊕ Fin 1) :
    rationalMapToComplex (isBaseChange_latticeToRational (Fin 1))
      (isBaseChange_latticeToComplex (Fin 1))
      (isBaseChange_latticeToRational (Fin 1))
      (isBaseChange_latticeToComplex (Fin 1)) f (latticeToComplex (Fin 1) x) i =
    (f (latticeToRational (Fin 1) x) i : ℂ) := by
  rw [← rationalToComplexLinearEquiv_one_tmul_ι
    (isBaseChange_latticeToRational (Fin 1)) (isBaseChange_latticeToComplex (Fin 1)),
    rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
    rationalToComplexLinearEquiv_one_tmul_std]

private theorem rationalMapToComplex_stdRotEnd :
    rationalMapToComplex (isBaseChange_latticeToRational (Fin 1))
      (isBaseChange_latticeToComplex (Fin 1))
      (isBaseChange_latticeToRational (Fin 1))
      (isBaseChange_latticeToComplex (Fin 1)) stdRotEnd =
    toLin' (J (Fin 1) ℂ) := by
  refine (isBaseChange_latticeToComplex (Fin 1)).algHom_ext _ _ fun x ↦ ?_
  ext (i | i) <;> fin_cases i <;>
    simp [rationalMapToComplex_apply_latticeToComplex_std, stdRotEnd, J, fromBlocks_mulVec,
      neg_mulVec, one_mulVec]

/-- Positive non-scalar `[Nontrivial]` witness: on `StandardWeightOne (Fin 1)` (the standard
elliptic curve Hodge structure on `ℤ²`), the complex-multiplication endomorphism `(x, y) ↦ (-y, x)`
lies in `ratHodgeEndSubalgebra` and is not a rational scalar multiple of the identity. -/
theorem exists_nonScalar_mem_ratHodgeEndSubalgebra_standardWeightOne :
    ∃ f : Module.End ℚ (RationalSpace (Fin 1)),
      f ∈ ratHodgeEndSubalgebra (isBaseChange_latticeToRational (Fin 1))
        (isBaseChange_latticeToComplex (Fin 1)) (hodgeStructure (Fin 1)) ∧
      ∀ q : ℚ, f ≠ algebraMap ℚ (Module.End ℚ (RationalSpace (Fin 1))) q := by
  refine ⟨stdRotEnd, ?_, fun q hq ↦ ?_⟩
  · rw [mem_ratHodgeEndSubalgebra_iff]
    intro p
    rw [rationalMapToComplex_stdRotEnd, hodgeStructure_F]
    split_ifs with hp0 hp1
    · exact le_top
    · rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hv
      rw [Module.End.mem_eigenspace_iff, hv, map_smul, hv]
    · simp
  · let e : RationalSpace (Fin 1) := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    have h1 := congrArg (fun g : Module.End ℚ (RationalSpace (Fin 1)) ↦ g e (.inr 0)) hq
    simp [stdRotEnd, e, J, fromBlocks_mulVec, one_mulVec] at h1

/-- Negative `[Nontrivial]` witness: on `StandardWeightOne (Fin 1)`, there exists a nonzero
`ℚ`-linear endomorphism of `ℚ²` that does not belong to `ratHodgeEndSubalgebra`. -/
theorem exists_ne_zero_notMem_ratHodgeEndSubalgebra_standardWeightOne :
    ∃ f : Module.End ℚ (RationalSpace (Fin 1)), f ≠ 0 ∧
      f ∉ ratHodgeEndSubalgebra (isBaseChange_latticeToRational (Fin 1))
        (isBaseChange_latticeToComplex (Fin 1)) (hodgeStructure (Fin 1)) := by
  refine ⟨stdShearEnd, fun h0 ↦ ?_, fun hm ↦ ?_⟩
  · let e : RationalSpace (Fin 1) := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    have h1 := congrArg (fun g : Module.End ℚ (RationalSpace (Fin 1)) ↦ g e (.inl 0)) h0
    simp [stdShearEnd, e] at h1
  · have hcomm := commutes_weilOperator_of_mem_ratHodgeEndSubalgebra hm
      (latticeToComplex (Fin 1) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)))
    rw [hodgeStructure_weilOperator] at hcomm
    have hJ : toLin' (J (Fin 1) ℂ)
        (latticeToComplex (Fin 1) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))) =
        latticeToComplex (Fin 1) (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)) := by
      ext (i | i) <;> fin_cases i <;>
        simp [J, fromBlocks_mulVec, neg_mulVec, one_mulVec]
    have hS : rationalMapToComplex (isBaseChange_latticeToRational (Fin 1))
        (isBaseChange_latticeToComplex (Fin 1))
        (isBaseChange_latticeToRational (Fin 1))
        (isBaseChange_latticeToComplex (Fin 1)) stdShearEnd
        (latticeToComplex (Fin 1) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))) =
        latticeToComplex (Fin 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)) := by
      ext (i | i) <;> fin_cases i <;>
        simp [rationalMapToComplex_apply_latticeToComplex_std, stdShearEnd]
    rw [hJ, hS] at hcomm
    have heval := congrFun hcomm (.inr 0)
    simp [rationalMapToComplex_apply_latticeToComplex_std, stdShearEnd, J, fromBlocks_mulVec,
      neg_mulVec, one_mulVec] at heval

end Witnesses

end TauCeti.Hodge
