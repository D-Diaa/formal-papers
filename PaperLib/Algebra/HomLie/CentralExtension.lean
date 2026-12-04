module

public import PaperLib.Algebra.HomLie.Subalgebra
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Central Extensions and Second Cohomology of Hom-Lie Algebras

Theory of the center, short exact sequences (extensions), central extensions, equivalence of
extensions, scalar `2`-cocycles, `2`-coboundaries, second cohomology `H²(H, R)`, and
`1`-dimensional central extensions `L × R` of Hom-Lie algebras over an arbitrary commutative ring
`R`.

## Main declarations

- `HomLieAlgebra.center`, `HomLieAlgebra.mem_center_iff`, `HomLieAlgebra.centerIdeal`:
  the center of a Hom-Lie algebra as an `R`-submodule (and as a Hom-Lie ideal when `H` is
  multiplicative with surjective twisting map).
- `HomLieExtension`, `HomLieExtension.IsCentral`, `HomLieExtension.IsEquivalent`,
  `HomLieExtension.isEquivalent_equivalence`, `HomLieExtension.trivial`: short exact sequences of
  Hom-Lie algebras, centrality, equivalence of extensions, and trivial product extensions.
- `HomLieAlgebra.IsTwoCocycle`, `HomLieAlgebra.twoCocycles`, `HomLieAlgebra.coboundaryTwoCocycle`,
  `HomLieAlgebra.coboundaryHom`, `HomLieAlgebra.twoCoboundaries`,
  `HomLieAlgebra.SecondCohomology`, `HomLieAlgebra.SecondCohomology.mk`: scalar `2`-cocycles,
  `2`-coboundaries, and second cohomology `H²(H, R)` with trivial coefficients.
- `HomLieAlgebra.centralExtTwist`, `HomLieAlgebra.centralExtBracket`,
  `HomLieAlgebra.centralExt_axioms_iff_isTwoCocycle`, `HomLieAlgebra.centralExt`,
  `HomLieAlgebra.isMultiplicative_centralExt_iff`, `HomLieAlgebra.centralExtension`,
  `HomLieAlgebra.centralExtension_isCentral`,
  `HomLieAlgebra.centralExtension_isEquivalent_of_sub_mem`,
  `HomLieAlgebra.centralExtension_isEquivalent_iff`, `HomLieAlgebra.centralExtension_splits_iff`:
  the `1`-dimensional central extension on `L × R` induced by a `2`-cocycle and its exact
  equivalence classification via twist-invariant coboundaries.
-/

public section

open PaperLib

universe u v w w₁ w₂ w₃

/-! ### 1. Center of a Hom-Lie Algebra -/

namespace HomLieAlgebra

section Center

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- The *center* of a Hom-Lie algebra `H = (L, [·, ·], α)` is the `R`-submodule of elements
`x : L` satisfying `[x, y] = 0` for all `y : L`. -/
def center (H : HomLieAlgebra R L) : Submodule R L where
  carrier := {x : L | ∀ y : L, H.bracket x y = 0}
  add_mem' hx₁ hx₂ y := by rw [H.bracket_add_left, hx₁ y, hx₂ y, add_zero]
  zero_mem' y := H.bracket_zero_left y
  smul_mem' r _ hx y := by rw [LinearMap.map_smul, LinearMap.smul_apply, hx y, smul_zero]

/-- Characterization of membership in `H.center`. -/
theorem mem_center_iff (H : HomLieAlgebra R L) {x : L} :
    x ∈ center H ↔ ∀ y : L, H.bracket x y = 0 := by
  rfl

/-- Right-hand characterization of membership in `H.center`. -/
theorem mem_center_iff_right (H : HomLieAlgebra R L) {x : L} :
    x ∈ center H ↔ ∀ y : L, H.bracket y x = 0 := by
  simp only [mem_center_iff]
  constructor
  · intro hx y
    rw [H.bracket_skew, hx y, neg_zero]
  · intro hx y
    rw [H.bracket_skew, hx y, neg_zero]

/-- An element of `H.center` brackets to zero on the left with any element. -/
theorem bracket_eq_zero_of_mem_center (H : HomLieAlgebra R L) {x : L} (hx : x ∈ center H)
    (y : L) : H.bracket x y = 0 :=
  hx y

/-- An element of `H.center` brackets to zero on the right with any element. -/
theorem bracket_eq_zero_of_mem_center_right (H : HomLieAlgebra R L) {y : L} (hy : y ∈ center H)
    (x : L) : H.bracket x y = 0 :=
  ((mem_center_iff_right H).mp hy) x

/-- A Hom-Lie algebra has `H.center = ⊤` if and only if it is abelian. -/
theorem center_eq_top_iff (H : HomLieAlgebra R L) : center H = ⊤ ↔ H.IsAbelian := by
  rw [PaperLib.HomLieAlgebra.isAbelian_iff, Submodule.eq_top_iff']
  simp only [mem_center_iff]

/-- Every abelian Hom-Lie algebra equals its own center. -/
theorem IsAbelian.center_eq_top (H : HomLieAlgebra R L) [H.IsAbelian] : center H = ⊤ :=
  (center_eq_top_iff H).mpr inferInstance

/-- When `H` is multiplicative and `H.twist` is surjective, `H.center` is closed under `H.twist`
and forms a `HomLieIdeal` of `H`. -/
def centerIdeal (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (hsurj : Function.Surjective H.twist) : HomLieIdeal H where
  toSubmodule := center H
  twist_mem' {x} hx y := by
    obtain ⟨w, rfl⟩ := hsurj y
    rw [← PaperLib.HomLieAlgebra.IsMultiplicative.map_bracket,
      bracket_eq_zero_of_mem_center H hx w, map_zero]
  bracket_mem_left' {x y} hx z := by
    rw [bracket_eq_zero_of_mem_center H hx y, H.bracket_zero_left]

/-- Underlying submodule of `H.centerIdeal hsurj`. -/
@[simp]
theorem centerIdeal_toSubmodule (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (hsurj : Function.Surjective H.twist) :
    (centerIdeal H hsurj).toSubmodule = center H := by
  rfl

/-- Membership in `H.centerIdeal hsurj` agrees with membership in `H.center`. -/
theorem mem_centerIdeal_iff (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (hsurj : Function.Surjective H.twist) {x : L} :
    x ∈ centerIdeal H hsurj ↔ x ∈ center H := by
  rfl

end Center

end HomLieAlgebra

namespace HomLieEquiv

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]

/-- A Hom-Lie equivalence preserves and reflects membership in the center. -/
theorem apply_mem_center_iff {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    (e : HomLieEquiv H₁ H₂) {x : L₁} :
    e x ∈ _root_.HomLieAlgebra.center H₂ ↔ x ∈ _root_.HomLieAlgebra.center H₁ := by
  simp only [_root_.HomLieAlgebra.mem_center_iff]
  constructor
  · intro hx y
    apply EquivLike.injective e
    rw [e.map_bracket, map_zero]
    exact hx (e y)
  · intro hx y
    obtain ⟨z, rfl⟩ := e.toLinearEquiv.surjective y
    change H₂.bracket (e x) (e z) = 0
    rw [← e.map_bracket, hx z, map_zero]

end HomLieEquiv

/-! ### 2. Hom-Lie Extensions and Central Extensions -/

/-- A *Hom-Lie extension* of `H` by `H_a` is a short exact sequence of Hom-Lie algebra
morphisms `0 → H_a → E → H → 0`. -/
structure HomLieExtension {R : Type u} {A : Type w} {L : Type v}
    [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup L] [Module R L]
    (H_a : HomLieAlgebra R A) (H : HomLieAlgebra R L) where
  /-- The underlying `R`-module carrier of the middle Hom-Lie algebra. -/
  carrier : Type w₁
  /-- Additive commutative group structure on `carrier`. -/
  [instAddCommGroup : AddCommGroup carrier]
  /-- `R`-module structure on `carrier`. -/
  [instModule : Module R carrier]
  /-- The middle Hom-Lie algebra structure on `carrier`. -/
  homLie : HomLieAlgebra R carrier
  /-- The injective inclusion morphism `H_a → homLie`. -/
  incl : HomLieHom H_a homLie
  /-- The surjective projection morphism `homLie → H`. -/
  proj : HomLieHom homLie H
  /-- Injectivity of `incl`. -/
  incl_injective : Function.Injective incl
  /-- Surjectivity of `proj`. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness at the middle term: `im(incl) = ker(proj)`. -/
  exact : LinearMap.range incl.toLinearMap = LinearMap.ker proj.toLinearMap

namespace HomLieExtension

section Basic

variable {R : Type u} {A : Type w} {L : Type v} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup L] [Module R L]
variable {H_a : HomLieAlgebra R A} {H : HomLieAlgebra R L}

/-- `AddCommGroup` instance on `E.carrier`. -/
instance instAddCommGroupCarrier (E : HomLieExtension H_a H) :
    AddCommGroup E.carrier :=
  E.instAddCommGroup

/-- `Module R` instance on `E.carrier`. -/
instance instModuleCarrier (E : HomLieExtension H_a H) :
    Module R E.carrier :=
  E.instModule

/-- Composition `proj ∘ incl` vanishes on elements. -/
@[simp]
theorem proj_incl (E : HomLieExtension H_a H) (a : A) :
    E.proj (E.incl a) = 0 := by
  have ha : E.incl a ∈ LinearMap.range E.incl.toLinearMap := ⟨a, rfl⟩
  rw [E.exact] at ha
  exact LinearMap.mem_ker.mp ha

/-- Composition `proj.comp incl` is the zero Hom-Lie morphism. -/
@[simp]
theorem proj_comp_incl (E : HomLieExtension H_a H) :
    E.proj.comp E.incl = 0 := by
  ext a
  exact E.proj_incl a

/-- The kernel of `E.incl` is `⊥`. -/
@[simp]
theorem ker_incl_eq_bot (E : HomLieExtension H_a H) :
    _root_.HomLieHom.ker E.incl = ⊥ :=
  (_root_.HomLieHom.ker_eq_bot E.incl).mpr E.incl_injective

/-- The range of `E.proj` is `⊤`. -/
@[simp]
theorem range_proj_eq_top (E : HomLieExtension H_a H) :
    _root_.HomLieHom.range E.proj = ⊤ :=
  _root_.HomLieHom.range_eq_top_of_surjective E.proj E.proj_surjective

/-- Exactness expressed between `E.incl.range` and `E.proj.ker`. -/
theorem range_incl_eq_ker_proj (E : HomLieExtension H_a H) :
    _root_.HomLieHom.range E.incl = (_root_.HomLieHom.ker E.proj).toHomLieSubalgebra := by
  rw [← HomLieSubalgebra.toSubmodule_inj, _root_.HomLieHom.range_toSubmodule,
    HomLieIdeal.toHomLieSubalgebra_toSubmodule, _root_.HomLieHom.ker_toSubmodule]
  exact E.exact

/-- An element lies in `im(E.incl)` if and only if it maps to `0` under `E.proj`. -/
theorem mem_range_incl_iff_proj_eq_zero (E : HomLieExtension H_a H)
    {x : E.carrier} : (∃ a : A, E.incl a = x) ↔ E.proj x = 0 := by
  have h := SetLike.ext_iff.mp E.exact x
  simpa only [LinearMap.mem_range, PaperLib.HomLieHom.coe_toLinearMap, LinearMap.mem_ker] using h

/-- A Hom-Lie extension `E` is *central* if the image of `E.incl` lies in `E.homLie.center`. -/
def IsCentral (E : HomLieExtension H_a H) : Prop :=
  ∀ a : A, E.incl a ∈ _root_.HomLieAlgebra.center E.homLie

/-- Characterization of centrality of a Hom-Lie extension. -/
theorem isCentral_iff (E : HomLieExtension H_a H) :
    E.IsCentral ↔ ∀ a : A, E.incl a ∈ _root_.HomLieAlgebra.center E.homLie := by
  rfl

/-- An extension is central if and only if `ker(E.proj)` is contained in `E.homLie.center`. -/
theorem isCentral_iff_ker_le_center (E : HomLieExtension H_a H) :
    E.IsCentral ↔
      (_root_.HomLieHom.ker E.proj).toSubmodule ≤ _root_.HomLieAlgebra.center E.homLie := by
  rw [isCentral_iff, _root_.HomLieHom.ker_toSubmodule, ← E.exact, LinearMap.range_le_iff_comap,
    Submodule.eq_top_iff']
  rfl

/-- In a central extension, `E.incl a` brackets to zero on the left with every element. -/
theorem IsCentral.bracket_incl_left {E : HomLieExtension H_a H}
    (hc : E.IsCentral) (a : A) (x : E.carrier) : E.homLie.bracket (E.incl a) x = 0 :=
  hc a x

/-- In a central extension, `E.incl a` brackets to zero on the right with every element. -/
theorem IsCentral.bracket_incl_right {E : HomLieExtension H_a H}
    (hc : E.IsCentral) (x : E.carrier) (a : A) : E.homLie.bracket x (E.incl a) = 0 :=
  _root_.HomLieAlgebra.bracket_eq_zero_of_mem_center_right E.homLie (hc a) x

/-- In any central extension, the kernel algebra `H_a` is abelian. -/
theorem IsCentral.isAbelian_left {E : HomLieExtension H_a H}
    (hc : E.IsCentral) : H_a.IsAbelian := by
  rw [PaperLib.HomLieAlgebra.isAbelian_iff]
  intro a b
  apply E.incl_injective
  rw [E.incl.map_bracket, map_zero]
  exact hc.bracket_incl_left a (E.incl b)

/-- Two Hom-Lie extensions `E₁, E₂` of `H` by `H_a` are *equivalent* if there is a Hom-Lie
equivalence `e : E₁.homLie ≃ E₂.homLie` intertwining the inclusions and projections. -/
def IsEquivalent (E₁ : HomLieExtension H_a H) (E₂ : HomLieExtension H_a H) : Prop :=
  ∃ e : HomLieEquiv E₁.homLie E₂.homLie,
    e.toHomLieHom.comp E₁.incl = E₂.incl ∧ E₂.proj.comp e.toHomLieHom = E₁.proj

/-- Definitional characterization of `HomLieExtension.IsEquivalent`. -/
theorem isEquivalent_iff (E₁ : HomLieExtension H_a H) (E₂ : HomLieExtension H_a H) :
    E₁.IsEquivalent E₂ ↔
      ∃ e : HomLieEquiv E₁.homLie E₂.homLie,
        e.toHomLieHom.comp E₁.incl = E₂.incl ∧ E₂.proj.comp e.toHomLieHom = E₁.proj := by
  rfl

/-- Reflexivity of `HomLieExtension.IsEquivalent`. -/
theorem isEquivalent_refl (E : HomLieExtension H_a H) :
    E.IsEquivalent E :=
  ⟨HomLieEquiv.refl E.homLie, by ext a; rfl, by ext x; rfl⟩

/-- Symmetry of `HomLieExtension.IsEquivalent`. -/
theorem isEquivalent_symm {E₁ : HomLieExtension H_a H}
    {E₂ : HomLieExtension H_a H} (h : E₁.IsEquivalent E₂) :
    E₂.IsEquivalent E₁ := by
  obtain ⟨e, hincl, hproj⟩ := h
  refine ⟨e.symm, ?_, ?_⟩
  · ext a
    have ha := DFunLike.congr_fun hincl a
    change e.symm (E₂.incl a) = E₁.incl a
    rw [← ha]
    exact e.symm_apply_apply (E₁.incl a)
  · ext y
    have hy := DFunLike.congr_fun hproj (e.symm y)
    change E₁.proj (e.symm y) = E₂.proj y
    rw [← hy]
    exact congrArg E₂.proj (e.apply_symm_apply y)

/-- Transitivity of `HomLieExtension.IsEquivalent`. -/
theorem isEquivalent_trans {E₁ : HomLieExtension H_a H}
    {E₂ : HomLieExtension H_a H} {E₃ : HomLieExtension H_a H}
    (h₁₂ : E₁.IsEquivalent E₂) (h₂₃ : E₂.IsEquivalent E₃) :
    E₁.IsEquivalent E₃ := by
  obtain ⟨e₁, hincl₁, hproj₁⟩ := h₁₂
  obtain ⟨e₂, hincl₂, hproj₂⟩ := h₂₃
  refine ⟨e₁.trans e₂, ?_, ?_⟩
  · ext a
    have h1 := DFunLike.congr_fun hincl₁ a
    have h2 := DFunLike.congr_fun hincl₂ a
    change e₂ (e₁ (E₁.incl a)) = E₃.incl a
    change e₁ (E₁.incl a) = E₂.incl a at h1
    change e₂ (E₂.incl a) = E₃.incl a at h2
    rw [h1, h2]
  · ext x
    have h1 := DFunLike.congr_fun hproj₁ x
    have h2 := DFunLike.congr_fun hproj₂ (e₁ x)
    change E₃.proj (e₂ (e₁ x)) = E₁.proj x
    change E₂.proj (e₁ x) = E₁.proj x at h1
    change E₃.proj (e₂ (e₁ x)) = E₂.proj (e₁ x) at h2
    rw [h2, h1]

/-- Equivalence of Hom-Lie extensions (at a fixed carrier universe) is an `Equivalence`. -/
theorem isEquivalent_equivalence (H_a : HomLieAlgebra R A) (H : HomLieAlgebra R L) :
    Equivalence (α := HomLieExtension.{u, v, w, w₁} H_a H) IsEquivalent where
  refl := isEquivalent_refl
  symm := isEquivalent_symm
  trans := isEquivalent_trans

/-- Centrality is invariant under equivalence of Hom-Lie extensions. -/
theorem IsEquivalent.isCentral_iff {E₁ : HomLieExtension H_a H}
    {E₂ : HomLieExtension H_a H} (h : E₁.IsEquivalent E₂) :
    E₁.IsCentral ↔ E₂.IsCentral := by
  obtain ⟨e, hincl, _⟩ := h
  constructor
  · intro hc a
    have ha : e (E₁.incl a) = E₂.incl a := DFunLike.congr_fun hincl a
    rw [← ha, _root_.HomLieEquiv.apply_mem_center_iff e]
    exact hc a
  · intro hc a
    have ha : e (E₁.incl a) = E₂.incl a := DFunLike.congr_fun hincl a
    rw [← _root_.HomLieEquiv.apply_mem_center_iff e, ha]
    exact hc a

/-- Multiplicativity transfers across an equivalence of Hom-Lie extensions. -/
theorem IsEquivalent.isMultiplicative_iff {E₁ : HomLieExtension H_a H}
    {E₂ : HomLieExtension H_a H} (h : E₁.IsEquivalent E₂) :
    E₁.homLie.IsMultiplicative ↔ E₂.homLie.IsMultiplicative := by
  obtain ⟨e, _, _⟩ := h
  exact e.isMultiplicative_iff

/-- The trivial split product extension `0 → H_a → H_a × H → H → 0`. -/
@[expose]
def trivial (H_a : HomLieAlgebra R A) (H : HomLieAlgebra R L) : HomLieExtension H_a H where
  carrier := A × L
  homLie := H_a.prod H
  incl := HomLieHom.inl H_a H
  proj := HomLieHom.snd H_a H
  incl_injective := HomLieHom.inl_injective
  proj_surjective := HomLieHom.snd_surjective
  exact := by
    ext ⟨a, x⟩
    simp only [LinearMap.mem_range, PaperLib.HomLieHom.coe_toLinearMap,
      PaperLib.HomLieHom.inl_apply, LinearMap.mem_ker, PaperLib.HomLieHom.snd_apply]
    exact ⟨fun ⟨a', ha'⟩ ↦ (Prod.ext_iff.mp ha').2.symm, fun hx ↦ ⟨a, Prod.ext rfl hx.symm⟩⟩

/-- Middle Hom-Lie algebra of `HomLieExtension.trivial`. -/
@[simp, grind =]
theorem trivial_homLie (H_a : HomLieAlgebra R A) (H : HomLieAlgebra R L) :
    (trivial H_a H).homLie = H_a.prod H := by
  rfl

/-- Inclusion evaluation on `HomLieExtension.trivial`. -/
@[simp, grind =]
theorem trivial_incl_apply (H_a : HomLieAlgebra R A) (H : HomLieAlgebra R L) (a : A) :
    (trivial H_a H).incl a = (a, 0) := by
  rfl

/-- Projection evaluation on `HomLieExtension.trivial`. -/
@[simp, grind =]
theorem trivial_proj_apply (H_a : HomLieAlgebra R A) (H : HomLieAlgebra R L) (u : A × L) :
    (trivial H_a H).proj u = u.2 := by
  rfl

/-- `HomLieExtension.trivial H_a H` is central if and only if `H_a` is abelian. -/
theorem trivial_isCentral_iff (H_a : HomLieAlgebra R A) (H : HomLieAlgebra R L) :
    (trivial H_a H).IsCentral ↔ H_a.IsAbelian := by
  constructor
  · exact IsCentral.isAbelian_left
  · intro h a
    change (a, (0 : L)) ∈ _root_.HomLieAlgebra.center (H_a.prod H)
    rw [_root_.HomLieAlgebra.mem_center_iff]
    intro u
    ext
    · exact PaperLib.HomLieAlgebra.IsAbelian.bracket_apply a u.1
    · exact H.bracket_zero_left u.2

end Basic

end HomLieExtension

/-! ### 3. 2-Cocycles, 2-Coboundaries, and Second Cohomology H²(H, R) -/

namespace HomLieAlgebra

section Cohomology

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- A scalar *`2`-cocycle* on a Hom-Lie algebra `H = (L, [·, ·], α)` is a skew-symmetric
`R`-bilinear map `ψ : L →ₗ[R] L →ₗ[R] R` satisfying
`ψ(α(x), [y, z]) + ψ(α(y), [z, x]) + ψ(α(z), [x, y]) = 0` for all `x, y, z : L`. -/
def IsTwoCocycle (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R) : Prop :=
  (∀ x y : L, ψ x y = -ψ y x) ∧
    (∀ x y z : L,
      ψ (H.twist x) (H.bracket y z) + ψ (H.twist y) (H.bracket z x) +
        ψ (H.twist z) (H.bracket x y) = 0)

/-- Characterization of `HomLieAlgebra.IsTwoCocycle`. -/
theorem isTwoCocycle_iff (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R) :
    IsTwoCocycle H ψ ↔
      (∀ x y : L, ψ x y = -ψ y x) ∧
        (∀ x y z : L,
          ψ (H.twist x) (H.bracket y z) + ψ (H.twist y) (H.bracket z x) +
            ψ (H.twist z) (H.bracket x y) = 0) := by
  rfl

/-- The zero bilinear map is a `2`-cocycle. -/
theorem isTwoCocycle_zero (H : HomLieAlgebra R L) : IsTwoCocycle H 0 := by
  rw [isTwoCocycle_iff]
  simp

/-- Sum of two `2`-cocycles is a `2`-cocycle. -/
theorem IsTwoCocycle.add {H : HomLieAlgebra R L} {ψ₁ ψ₂ : L →ₗ[R] L →ₗ[R] R}
    (h₁ : IsTwoCocycle H ψ₁) (h₂ : IsTwoCocycle H ψ₂) : IsTwoCocycle H (ψ₁ + ψ₂) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.add_apply, h₁.1 x y, h₂.1 x y, neg_add]
  · simp only [LinearMap.add_apply]
    have c1 := h₁.2 x y z
    have c2 := h₂.2 x y z
    calc
      (ψ₁ (H.twist x) (H.bracket y z) + ψ₂ (H.twist x) (H.bracket y z)) +
          (ψ₁ (H.twist y) (H.bracket z x) + ψ₂ (H.twist y) (H.bracket z x)) +
          (ψ₁ (H.twist z) (H.bracket x y) + ψ₂ (H.twist z) (H.bracket x y))
          = (ψ₁ (H.twist x) (H.bracket y z) + ψ₁ (H.twist y) (H.bracket z x) +
              ψ₁ (H.twist z) (H.bracket x y)) +
            (ψ₂ (H.twist x) (H.bracket y z) + ψ₂ (H.twist y) (H.bracket z x) +
              ψ₂ (H.twist z) (H.bracket x y)) := by abel
      _ = 0 + 0 := by rw [c1, c2]
      _ = 0 := zero_add 0

/-- Scalar multiple of a `2`-cocycle is a `2`-cocycle. -/
theorem IsTwoCocycle.smul {H : HomLieAlgebra R L} (r : R) {ψ : L →ₗ[R] L →ₗ[R] R}
    (h : IsTwoCocycle H ψ) : IsTwoCocycle H (r • ψ) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, h.1 x y, mul_neg]
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_add, ← mul_add, h.2 x y z, mul_zero]

/-- Negation of a `2`-cocycle is a `2`-cocycle. -/
theorem IsTwoCocycle.neg {H : HomLieAlgebra R L} {ψ : L →ₗ[R] L →ₗ[R] R}
    (h : IsTwoCocycle H ψ) : IsTwoCocycle H (-ψ) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.neg_apply, h.1 x y, neg_neg]
  · simp only [LinearMap.neg_apply]
    have c := h.2 x y z
    calc
      -ψ (H.twist x) (H.bracket y z) + -ψ (H.twist y) (H.bracket z x) +
          -ψ (H.twist z) (H.bracket x y)
          = -(ψ (H.twist x) (H.bracket y z) + ψ (H.twist y) (H.bracket z x) +
              ψ (H.twist z) (H.bracket x y)) := by abel
      _ = -0 := by rw [c]
      _ = 0 := neg_zero

/-- Difference of two `2`-cocycles is a `2`-cocycle. -/
theorem IsTwoCocycle.sub {H : HomLieAlgebra R L} {ψ₁ ψ₂ : L →ₗ[R] L →ₗ[R] R}
    (h₁ : IsTwoCocycle H ψ₁) (h₂ : IsTwoCocycle H ψ₂) : IsTwoCocycle H (ψ₁ - ψ₂) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.sub_apply, h₁.1 x y, h₂.1 x y, neg_sub]
    abel
  · simp only [LinearMap.sub_apply]
    have c1 := h₁.2 x y z
    have c2 := h₂.2 x y z
    calc
      (ψ₁ (H.twist x) (H.bracket y z) - ψ₂ (H.twist x) (H.bracket y z)) +
          (ψ₁ (H.twist y) (H.bracket z x) - ψ₂ (H.twist y) (H.bracket z x)) +
          (ψ₁ (H.twist z) (H.bracket x y) - ψ₂ (H.twist z) (H.bracket x y))
          = (ψ₁ (H.twist x) (H.bracket y z) + ψ₁ (H.twist y) (H.bracket z x) +
              ψ₁ (H.twist z) (H.bracket x y)) -
            (ψ₂ (H.twist x) (H.bracket y z) + ψ₂ (H.twist y) (H.bracket z x) +
              ψ₂ (H.twist z) (H.bracket x y)) := by abel
      _ = 0 - 0 := by rw [c1, c2]
      _ = 0 := sub_zero 0

/-- The `R`-submodule of scalar `2`-cocycles of `H`. -/
def twoCocycles (H : HomLieAlgebra R L) : Submodule R (L →ₗ[R] L →ₗ[R] R) where
  carrier := {ψ : L →ₗ[R] L →ₗ[R] R | IsTwoCocycle H ψ}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := isTwoCocycle_zero H
  smul_mem' r _ h := h.smul r

/-- Membership in `H.twoCocycles`. -/
theorem mem_twoCocycles_iff (H : HomLieAlgebra R L) {ψ : L →ₗ[R] L →ₗ[R] R} :
    ψ ∈ twoCocycles H ↔
      (∀ x y : L, ψ x y = -ψ y x) ∧
        (∀ x y z : L,
          ψ (H.twist x) (H.bracket y z) + ψ (H.twist y) (H.bracket z x) +
            ψ (H.twist z) (H.bracket x y) = 0) := by
  rfl

/-- Membership in `H.twoCocycles` in terms of `IsTwoCocycle`. -/
theorem mem_twoCocycles_iff_isTwoCocycle (H : HomLieAlgebra R L) {ψ : L →ₗ[R] L →ₗ[R] R} :
    ψ ∈ twoCocycles H ↔ IsTwoCocycle H ψ := by
  rfl

/-- The `2`-coboundary bilinear form `(x, y) ↦ f([x, y])` associated to `f : L →ₗ[R] R`. -/
def coboundaryTwoCocycle (H : HomLieAlgebra R L) (f : L →ₗ[R] R) : L →ₗ[R] L →ₗ[R] R where
  toFun x := f.comp (H.bracket x)
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.comp_apply, LinearMap.map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Evaluation of `H.coboundaryTwoCocycle f`. -/
@[simp, grind =]
theorem coboundaryTwoCocycle_apply (H : HomLieAlgebra R L) (f : L →ₗ[R] R) (x y : L) :
    coboundaryTwoCocycle H f x y = f (H.bracket x y) := by
  rfl

/-- Every coboundary `(x, y) ↦ f([x, y])` is a `2`-cocycle (without requiring multiplicativity
of `H` or twist-invariance of `f`). -/
theorem isTwoCocycle_coboundaryTwoCocycle (H : HomLieAlgebra R L) (f : L →ₗ[R] R) :
    IsTwoCocycle H (coboundaryTwoCocycle H f) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [coboundaryTwoCocycle_apply, H.bracket_skew x y, map_neg]
  · simp only [coboundaryTwoCocycle_apply]
    rw [← map_add, ← map_add, H.hom_jacobi, map_zero]

/-- The `R`-linear coboundary map `f ↦ (x, y ↦ f([x, y]))` landing in `H.twoCocycles`. -/
def coboundaryHom (H : HomLieAlgebra R L) : (L →ₗ[R] R) →ₗ[R] twoCocycles H where
  toFun f := ⟨coboundaryTwoCocycle H f, isTwoCocycle_coboundaryTwoCocycle H f⟩
  map_add' f g := Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    simp only [coboundaryTwoCocycle_apply, LinearMap.add_apply, Submodule.coe_add]
  map_smul' r f := Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    simp only [coboundaryTwoCocycle_apply, LinearMap.smul_apply, SetLike.val_smul,
      RingHom.id_apply]

/-- Coercion of `H.coboundaryHom f` to `L →ₗ[R] L →ₗ[R] R`. -/
@[simp, grind =]
theorem coe_coboundaryHom (H : HomLieAlgebra R L) (f : L →ₗ[R] R) :
    (coboundaryHom H f : L →ₗ[R] L →ₗ[R] R) = coboundaryTwoCocycle H f := by
  rfl

/-- The `R`-submodule of `2`-coboundaries inside `H.twoCocycles`. -/
def twoCoboundaries (H : HomLieAlgebra R L) : Submodule R (twoCocycles H) :=
  LinearMap.range (coboundaryHom H)

/-- Definitional range formula for `H.twoCoboundaries`. -/
theorem twoCoboundaries_def (H : HomLieAlgebra R L) :
    twoCoboundaries H = LinearMap.range (coboundaryHom H) := by
  rfl

/-- Characterization of membership in `H.twoCoboundaries`. -/
theorem mem_twoCoboundaries_iff (H : HomLieAlgebra R L) {ψ : twoCocycles H} :
    ψ ∈ twoCoboundaries H ↔ ∃ f : L →ₗ[R] R, coboundaryHom H f = ψ :=
  LinearMap.mem_range

/-- Value-level characterization of membership in `H.twoCoboundaries`. -/
theorem mem_twoCoboundaries_iff_val (H : HomLieAlgebra R L) {ψ : twoCocycles H} :
    ψ ∈ twoCoboundaries H ↔ ∃ f : L →ₗ[R] R,
      (ψ : L →ₗ[R] L →ₗ[R] R) = coboundaryTwoCocycle H f := by
  rw [mem_twoCoboundaries_iff]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, Subtype.ext hf.symm⟩

/-- Second cohomology `H²(H, R) = Z²(H, R) ⧸ B²(H, R)` of `H` with trivial coefficients `R`. -/
abbrev SecondCohomology (H : HomLieAlgebra R L) : Type _ :=
  twoCocycles H ⧸ twoCoboundaries H

namespace SecondCohomology

/-- Canonical quotient map `Z²(H, R) → H²(H, R)`. -/
def mk {H : HomLieAlgebra R L} (ψ : twoCocycles H) : SecondCohomology H :=
  Submodule.Quotient.mk ψ

/-- Definitional bridge from `SecondCohomology.mk` to `Submodule.Quotient.mk`. -/
theorem mk_eq_quotientMk {H : HomLieAlgebra R L} (ψ : twoCocycles H) :
    mk ψ = Submodule.Quotient.mk ψ := by
  rfl

/-- Canonical `R`-linear quotient homomorphism `Z²(H, R) →ₗ[R] H²(H, R)`. -/
def mkHom (H : HomLieAlgebra R L) : twoCocycles H →ₗ[R] SecondCohomology H :=
  (twoCoboundaries H).mkQ

/-- Evaluation of `SecondCohomology.mkHom`. -/
@[simp]
theorem mkHom_apply (H : HomLieAlgebra R L) (ψ : twoCocycles H) :
    mkHom H ψ = mk ψ := by
  rfl

/-- Surjectivity of `SecondCohomology.mk`. -/
theorem mk_surjective (H : HomLieAlgebra R L) :
    Function.Surjective (mk (H := H)) :=
  Submodule.Quotient.mk_surjective (twoCoboundaries H)

/-- Induction principle on `H.SecondCohomology`. -/
@[elab_as_elim]
theorem induction_on {H : HomLieAlgebra R L} {motive : SecondCohomology H → Prop}
    (q : SecondCohomology H) (h : ∀ ψ : twoCocycles H, motive (mk ψ)) : motive q :=
  Submodule.Quotient.induction_on (twoCoboundaries H) q h

/-- `SecondCohomology.mk` sends `0` to `0`. -/
@[simp]
theorem mk_zero (H : HomLieAlgebra R L) : mk (0 : twoCocycles H) = 0 :=
  Submodule.Quotient.mk_zero (twoCoboundaries H)

/-- `SecondCohomology.mk` preserves addition. -/
@[simp]
theorem mk_add {H : HomLieAlgebra R L} (ψ₁ ψ₂ : twoCocycles H) :
    mk (ψ₁ + ψ₂) = mk ψ₁ + mk ψ₂ :=
  Submodule.Quotient.mk_add (twoCoboundaries H)

/-- `SecondCohomology.mk` preserves negation. -/
@[simp]
theorem mk_neg {H : HomLieAlgebra R L} (ψ : twoCocycles H) :
    mk (-ψ) = -mk ψ :=
  Submodule.Quotient.mk_neg (twoCoboundaries H)

/-- `SecondCohomology.mk` preserves subtraction. -/
@[simp]
theorem mk_sub {H : HomLieAlgebra R L} (ψ₁ ψ₂ : twoCocycles H) :
    mk (ψ₁ - ψ₂) = mk ψ₁ - mk ψ₂ :=
  Submodule.Quotient.mk_sub (twoCoboundaries H)

/-- `SecondCohomology.mk` preserves scalar multiplication. -/
@[simp]
theorem mk_smul {H : HomLieAlgebra R L} (r : R) (ψ : twoCocycles H) :
    mk (r • ψ) = r • mk ψ :=
  Submodule.Quotient.mk_smul (twoCoboundaries H) r ψ

/-- Every `2`-coboundary vanishes in `H²(H, R)`. -/
@[simp]
theorem mk_coboundaryHom {H : HomLieAlgebra R L} (f : L →ₗ[R] R) :
    mk (coboundaryHom H f) = 0 := by
  rw [mk, Submodule.Quotient.mk_eq_zero]
  exact ⟨f, rfl⟩

/-- A `2`-cocycle vanishes in `H²(H, R)` if and only if it is a `2`-coboundary. -/
theorem mk_eq_zero_iff {H : HomLieAlgebra R L} {ψ : twoCocycles H} :
    mk ψ = 0 ↔ ψ ∈ twoCoboundaries H :=
  Submodule.Quotient.mk_eq_zero (twoCoboundaries H)

/-- Value-level criterion for vanishing in `H²(H, R)`. -/
theorem mk_eq_zero_iff_exists {H : HomLieAlgebra R L} {ψ : twoCocycles H} :
    mk ψ = 0 ↔ ∃ f : L →ₗ[R] R, (ψ : L →ₗ[R] L →ₗ[R] R) = coboundaryTwoCocycle H f := by
  rw [mk_eq_zero_iff, mem_twoCoboundaries_iff_val]

/-- Two `2`-cocycles represent the same class in `H²(H, R)` iff their difference is a
`2`-coboundary. -/
theorem mk_eq_mk_iff {H : HomLieAlgebra R L} {ψ₁ ψ₂ : twoCocycles H} :
    mk ψ₁ = mk ψ₂ ↔ ψ₁ - ψ₂ ∈ twoCoboundaries H :=
  Submodule.Quotient.eq (twoCoboundaries H)

/-- Value-level criterion for equality of cohomology classes in `H²(H, R)`. -/
theorem mk_eq_mk_iff_exists {H : HomLieAlgebra R L} {ψ₁ ψ₂ : twoCocycles H} :
    mk ψ₁ = mk ψ₂ ↔
      ∃ f : L →ₗ[R] R,
        (ψ₁ : L →ₗ[R] L →ₗ[R] R) - (ψ₂ : L →ₗ[R] L →ₗ[R] R) = coboundaryTwoCocycle H f := by
  rw [mk_eq_mk_iff, mem_twoCoboundaries_iff_val]
  rfl

end SecondCohomology

end Cohomology

/-! ### 4. One-Dimensional Central Extension on `L × R` -/

section CentralExt

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- The twisting endomorphism `(x, c) ↦ (H.twist x, c)` on `L × R`. -/
def centralExtTwist (H : HomLieAlgebra R L) : (L × R) →ₗ[R] (L × R) :=
  H.twist.prodMap LinearMap.id

/-- Evaluation of `H.centralExtTwist`. -/
@[simp, grind =]
theorem centralExtTwist_apply (H : HomLieAlgebra R L) (u : L × R) :
    centralExtTwist H u = (H.twist u.1, u.2) := by
  rfl

/-- The sheared bracket `((x, c), (y, b)) ↦ ([x, y], ψ(x, y))` on `L × R`. -/
def centralExtBracket (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R) :
    (L × R) →ₗ[R] (L × R) →ₗ[R] (L × R) where
  toFun u :=
    { toFun := fun v ↦ (H.bracket u.1 v.1, ψ u.1 v.1)
      map_add' := fun v₁ v₂ ↦ Prod.ext (H.bracket_add_right u.1 v₁.1 v₂.1) (map_add _ _ _)
      map_smul' := fun r v ↦ Prod.ext (map_smul (H.bracket u.1) r v.1) (map_smul (ψ u.1) r v.1) }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦
    Prod.ext (H.bracket_add_left u₁.1 u₂.1 v.1) (congrArg (fun f ↦ f v.1) (map_add ψ u₁.1 u₂.1))
  map_smul' r u := LinearMap.ext fun v ↦ by
    ext <;> simp

/-- Evaluation of `H.centralExtBracket ψ`. -/
@[simp, grind =]
theorem centralExtBracket_apply (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R)
    (u v : L × R) :
    centralExtBracket H ψ u v = (H.bracket u.1 v.1, ψ u.1 v.1) := by
  rfl

/-- The sheared bracket and twist `(centralExtBracket H ψ, centralExtTwist H)` satisfy the
Hom-Lie axioms on `L × R` if and only if `ψ` is a `2`-cocycle of `H`. -/
theorem centralExt_axioms_iff_isTwoCocycle (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R) :
    ((∀ u v : L × R, centralExtBracket H ψ u v = -centralExtBracket H ψ v u) ∧
      (∀ u v w : L × R,
        centralExtBracket H ψ (centralExtTwist H u) (centralExtBracket H ψ v w) +
          centralExtBracket H ψ (centralExtTwist H v) (centralExtBracket H ψ w u) +
          centralExtBracket H ψ (centralExtTwist H w) (centralExtBracket H ψ u v) = 0)) ↔
      IsTwoCocycle H ψ := by
  rw [isTwoCocycle_iff]
  constructor
  · rintro ⟨hskew, hjac⟩
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · have h := congrArg Prod.snd (hskew (x, 0) (y, 0))
      simpa only [centralExtBracket_apply, Prod.snd_neg] using h
    · exact congrArg Prod.snd (hjac (x, 0) (y, 0) (z, 0))
  · rintro ⟨hskew, hjac⟩
    refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
    · ext
      · simp only [centralExtBracket_apply, Prod.fst_neg]
        exact H.bracket_skew u.1 v.1
      · simp only [centralExtBracket_apply, Prod.snd_neg, hskew u.1 v.1]
    · ext
      · exact H.hom_jacobi u.1 v.1 w.1
      · exact hjac u.1 v.1 w.1

/-- The `1`-dimensional central extension Hom-Lie algebra `(L × R, [·, ·]_ψ, α × id_R)`
associated to a `2`-cocycle `ψ`. -/
def centralExt (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R) (hψ : IsTwoCocycle H ψ) :
    HomLieAlgebra R (L × R) where
  twist := centralExtTwist H
  bracket := centralExtBracket H ψ
  bracket_skew' := ((centralExt_axioms_iff_isTwoCocycle H ψ).mpr hψ).1
  hom_jacobi' := ((centralExt_axioms_iff_isTwoCocycle H ψ).mpr hψ).2

/-- The twisting map of `H.centralExt ψ hψ` is `H.centralExtTwist`. -/
@[simp, grind =]
theorem centralExt_twist (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R)
    (hψ : IsTwoCocycle H ψ) : (centralExt H ψ hψ).twist = centralExtTwist H := by
  rfl

/-- The bracket of `H.centralExt ψ hψ` is `H.centralExtBracket ψ`. -/
@[simp, grind =]
theorem centralExt_bracket (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R)
    (hψ : IsTwoCocycle H ψ) : (centralExt H ψ hψ).bracket = centralExtBracket H ψ := by
  rfl

/-- When `H` is multiplicative, `H.centralExt ψ hψ` is multiplicative if and only if `ψ` is
`H.twist`-invariant: `ψ (H.twist x) (H.twist y) = ψ x y` for all `x, y : L`. -/
theorem isMultiplicative_centralExt_iff (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (ψ : L →ₗ[R] L →ₗ[R] R) (hψ : IsTwoCocycle H ψ) :
    (centralExt H ψ hψ).IsMultiplicative ↔
      ∀ x y : L, ψ (H.twist x) (H.twist y) = ψ x y := by
  rw [PaperLib.HomLieAlgebra.isMultiplicative_iff]
  constructor
  · intro h x y
    have hxy := congrArg Prod.snd (h (x, 0) (y, 0))
    simpa only [centralExt_twist, centralExt_bracket, centralExtTwist_apply,
      centralExtBracket_apply] using hxy.symm
  · intro h u v
    ext
    · simp only [centralExt_twist, centralExt_bracket, centralExtTwist_apply,
        centralExtBracket_apply, PaperLib.HomLieAlgebra.IsMultiplicative.map_bracket]
    · simp only [centralExt_twist, centralExt_bracket, centralExtTwist_apply,
        centralExtBracket_apply, h u.1 v.1]

/-- The bundled central extension `0 → R → L × R → L → 0` associated to a `2`-cocycle `ψ`. -/
@[expose]
def centralExtension (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R) (hψ : IsTwoCocycle H ψ) :
    HomLieExtension (PaperLib.HomLieAlgebra.abelian R R LinearMap.id) H where
  carrier := L × R
  homLie := centralExt H ψ hψ
  incl :=
    { toLinearMap := LinearMap.inr R L R
      map_twist' := fun a ↦ by
        simp only [LinearMap.inr_apply, PaperLib.HomLieAlgebra.abelian_twist, LinearMap.id_apply,
          centralExt_twist, centralExtTwist_apply, map_zero]
      map_bracket' := fun a b ↦ by
        simp only [LinearMap.inr_apply, PaperLib.HomLieAlgebra.abelian_bracket, Prod.mk_zero_zero,
          centralExt_bracket, centralExtBracket_apply, map_zero] }
  proj :=
    { toLinearMap := LinearMap.fst R L R
      map_twist' := fun u ↦ by
        simp only [LinearMap.fst_apply, centralExt_twist, centralExtTwist_apply]
      map_bracket' := fun u v ↦ by
        simp only [LinearMap.fst_apply, centralExt_bracket, centralExtBracket_apply] }
  incl_injective := fun _ _ h ↦ congrArg Prod.snd h
  proj_surjective := fun x ↦ ⟨(x, 0), rfl⟩
  exact := by
    ext ⟨x, c⟩
    simp only [LinearMap.mem_range, LinearMap.inr_apply, LinearMap.mem_ker, LinearMap.fst_apply]
    exact ⟨fun ⟨c', hc'⟩ ↦ (Prod.ext_iff.mp hc').1.symm, fun hx ↦ ⟨c, Prod.ext hx.symm rfl⟩⟩

/-- Middle Hom-Lie algebra of `H.centralExtension ψ hψ`. -/
@[simp, grind =]
theorem centralExtension_homLie (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R)
    (hψ : IsTwoCocycle H ψ) :
    (centralExtension H ψ hψ).homLie = centralExt H ψ hψ := by
  rfl

/-- Inclusion evaluation on `H.centralExtension ψ hψ`. -/
@[simp, grind =]
theorem centralExtension_incl_apply (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R)
    (hψ : IsTwoCocycle H ψ) (a : R) :
    (centralExtension H ψ hψ).incl a = (0, a) := by
  rfl

/-- Projection evaluation on `H.centralExtension ψ hψ`. -/
@[simp, grind =]
theorem centralExtension_proj_apply (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R)
    (hψ : IsTwoCocycle H ψ) (u : L × R) :
    (centralExtension H ψ hψ).proj u = u.1 := by
  rfl

/-- Every `1`-dimensional extension `H.centralExtension ψ hψ` is central. -/
theorem centralExtension_isCentral (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R)
    (hψ : IsTwoCocycle H ψ) : (centralExtension H ψ hψ).IsCentral := by
  rw [HomLieExtension.isCentral_iff]
  intro a
  change ((0 : L), a) ∈ center (centralExt H ψ hψ)
  rw [mem_center_iff]
  intro u
  simp only [centralExt_bracket, centralExtBracket_apply, map_zero, LinearMap.zero_apply,
    Prod.mk_zero_zero]

/-- If `ψ₁ - ψ₂ = H.coboundaryTwoCocycle f` for a *twist-invariant* linear functional `f`
(`∀ x, f (H.twist x) = f x`), then `(x, c) ↦ (x, c - f x)` is an equivalence of central
extensions from `H.centralExtension ψ₁ h₁` to `H.centralExtension ψ₂ h₂`. -/
theorem centralExtension_isEquivalent_of_sub_mem (H : HomLieAlgebra R L)
    {ψ₁ ψ₂ : L →ₗ[R] L →ₗ[R] R} (h₁ : IsTwoCocycle H ψ₁) (h₂ : IsTwoCocycle H ψ₂)
    {f : L →ₗ[R] R} (hf : ∀ x : L, f (H.twist x) = f x)
    (hsub : ψ₁ - ψ₂ = coboundaryTwoCocycle H f) :
    (centralExtension H ψ₁ h₁).IsEquivalent (centralExtension H ψ₂ h₂) := by
  let e : HomLieEquiv (centralExt H ψ₁ h₁) (centralExt H ψ₂ h₂) :=
    { toLinearEquiv :=
        { toFun := fun u ↦ (u.1, u.2 - f u.1)
          invFun := fun u ↦ (u.1, u.2 + f u.1)
          left_inv := fun u ↦ Prod.ext rfl (sub_add_cancel u.2 (f u.1))
          right_inv := fun u ↦ Prod.ext rfl (add_sub_cancel_right u.2 (f u.1))
          map_add' := fun u v ↦ Prod.ext rfl (by
            simp only [Prod.fst_add, Prod.snd_add, map_add]
            abel)
          map_smul' := fun r u ↦ Prod.ext rfl (by
            simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub]) }
      map_twist' := fun u ↦ by
        change (H.twist u.1, u.2 - f (H.twist u.1)) = (H.twist u.1, u.2 - f u.1)
        rw [hf u.1]
      map_bracket' := fun u v ↦ by
        change (H.bracket u.1 v.1, ψ₁ u.1 v.1 - f (H.bracket u.1 v.1)) =
          (H.bracket u.1 v.1, ψ₂ u.1 v.1)
        have hxy : ψ₁ u.1 v.1 - ψ₂ u.1 v.1 = f (H.bracket u.1 v.1) :=
          congrArg (fun φ : L →ₗ[R] L →ₗ[R] R ↦ φ u.1 v.1) hsub
        exact Prod.ext rfl (by rw [← hxy, sub_sub_cancel]) }
  refine ⟨e, ?_, ?_⟩
  · ext a
    change (0, a - f 0) = (0, a)
    simp only [map_zero, sub_zero]
  · ext u
    rfl

/-- Exact equivalence classification of `1`-dimensional central extensions:
`H.centralExtension ψ₁ h₁` and `H.centralExtension ψ₂ h₂` are equivalent as extensions if and only
if `ψ₁ - ψ₂ = H.coboundaryTwoCocycle f` for some twist-invariant `f : L →ₗ[R] R`. -/
theorem centralExtension_isEquivalent_iff (H : HomLieAlgebra R L)
    {ψ₁ ψ₂ : L →ₗ[R] L →ₗ[R] R} (h₁ : IsTwoCocycle H ψ₁) (h₂ : IsTwoCocycle H ψ₂) :
    (centralExtension H ψ₁ h₁).IsEquivalent (centralExtension H ψ₂ h₂) ↔
      ∃ f : L →ₗ[R] R, (∀ x : L, f (H.twist x) = f x) ∧
        ψ₁ - ψ₂ = coboundaryTwoCocycle H f := by
  constructor
  · rintro ⟨e, hincl, hproj⟩
    let e' : HomLieEquiv (centralExt H ψ₁ h₁) (centralExt H ψ₂ h₂) := e
    let f : L →ₗ[R] R :=
      { toFun := fun x ↦ -(e' (x, 0)).2
        map_add' := fun x y ↦ by
          have hxy : (x + y, (0 : R)) = (x, 0) + (y, 0) := Prod.ext rfl (add_zero 0).symm
          rw [hxy, map_add, Prod.snd_add, neg_add]
        map_smul' := fun r x ↦ by
          have hrx : (r • x, (0 : R)) = r • (x, 0) := Prod.ext rfl (smul_zero r).symm
          rw [hrx, map_smul, Prod.smul_snd, smul_neg, RingHom.id_apply] }
    have he_fst : ∀ x : L, (e' (x, 0)).1 = x := fun x ↦ by
      have hp := DFunLike.congr_fun hproj (x, 0)
      change (centralExtension H ψ₂ h₂).proj (e' (x, 0)) =
        (centralExtension H ψ₁ h₁).proj (x, 0) at hp
      simpa only [centralExtension_proj_apply] using hp
    have he_snd : ∀ c : R, e' (0, c) = (0, c) := fun c ↦ by
      have hi := DFunLike.congr_fun hincl c
      change e' ((centralExtension H ψ₁ h₁).incl c) = (centralExtension H ψ₂ h₂).incl c at hi
      simpa only [centralExtension_incl_apply] using hi
    have he_eval : ∀ x : L, ∀ c : R, e' (x, c) = (x, c - f x) := fun x c ↦ by
      have hsum : (x, c) = (x, 0) + (0, c) := Prod.ext (add_zero x).symm (zero_add c).symm
      rw [hsum, map_add, he_snd c]
      ext
      · simp only [Prod.fst_add, he_fst x, add_zero]
      · simp only [Prod.snd_add, f, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg, neg_neg,
          add_comm]
    refine ⟨f, fun x ↦ ?_, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
    · have htw := e'.map_twist (x, 0)
      rw [centralExt_twist, centralExtTwist_apply, he_eval, centralExt_twist,
        centralExtTwist_apply, he_eval] at htw
      have hsnd := congrArg Prod.snd htw
      dsimp only at hsnd
      simpa only [zero_sub, neg_inj] using hsnd
    · have hbr := e'.map_bracket (x, 0) (y, 0)
      rw [centralExt_bracket, centralExtBracket_apply, he_eval, centralExt_bracket,
        centralExtBracket_apply, he_eval, he_eval] at hbr
      have hsnd := congrArg Prod.snd hbr
      dsimp only at hsnd
      simp only [LinearMap.sub_apply, coboundaryTwoCocycle_apply]
      rw [← hsnd, sub_sub_cancel]
  · rintro ⟨f, hf, hsub⟩
    exact centralExtension_isEquivalent_of_sub_mem H h₁ h₂ hf hsub

/-- For an ordinary Lie-type twist `H.twist = LinearMap.id`, cohomologous `2`-cocycles induce
equivalent central extensions without an extra twist-invariance hypothesis. -/
theorem centralExtension_isEquivalent_of_secondCohomology_mk_eq (H : HomLieAlgebra R L)
    (htw : H.twist = LinearMap.id) {ψ₁ ψ₂ : twoCocycles H}
    (heq : SecondCohomology.mk ψ₁ = SecondCohomology.mk ψ₂) :
    (centralExtension H (ψ₁ : L →ₗ[R] L →ₗ[R] R)
        ((mem_twoCocycles_iff_isTwoCocycle H).mp ψ₁.2)).IsEquivalent
      (centralExtension H (ψ₂ : L →ₗ[R] L →ₗ[R] R)
        ((mem_twoCocycles_iff_isTwoCocycle H).mp ψ₂.2)) := by
  obtain ⟨f, hf⟩ := SecondCohomology.mk_eq_mk_iff_exists.mp heq
  exact centralExtension_isEquivalent_of_sub_mem H
    ((mem_twoCocycles_iff_isTwoCocycle H).mp ψ₁.2)
    ((mem_twoCocycles_iff_isTwoCocycle H).mp ψ₂.2)
    (fun x ↦ by rw [htw, LinearMap.id_apply]) hf

/-- A `1`-dimensional central extension `H.centralExtension ψ hψ` admits a Hom-Lie section
`s : H → H.centralExt ψ hψ` if and only if it is equivalent to the trivial split central extension
`H.centralExtension 0 H.isTwoCocycle_zero`. -/
theorem centralExtension_splits_iff (H : HomLieAlgebra R L) (ψ : L →ₗ[R] L →ₗ[R] R)
    (hψ : IsTwoCocycle H ψ) :
    (∃ s : HomLieHom H (centralExt H ψ hψ),
        (centralExtension H ψ hψ).proj.comp s = HomLieHom.id H) ↔
      (centralExtension H ψ hψ).IsEquivalent
        (centralExtension H 0 (isTwoCocycle_zero H)) := by
  rw [centralExtension_isEquivalent_iff H hψ (isTwoCocycle_zero H)]
  simp only [sub_zero]
  constructor
  · rintro ⟨s, hs⟩
    let f : L →ₗ[R] R :=
      { toFun := fun x ↦ (s x).2
        map_add' := fun x y ↦ by rw [map_add, Prod.snd_add]
        map_smul' := fun r x ↦ by rw [map_smul, Prod.smul_snd, RingHom.id_apply] }
    have hs_fst : ∀ x : L, (s x).1 = x := fun x ↦ DFunLike.congr_fun hs x
    refine ⟨f, fun x ↦ ?_, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
    · change (s (H.twist x)).2 = (s x).2
      have htw := congrArg Prod.snd (s.map_twist x)
      simpa only [centralExt_twist, centralExtTwist_apply] using htw
    · have hbr := congrArg Prod.snd (s.map_bracket x y)
      simp only [centralExt_bracket, centralExtBracket_apply, hs_fst x, hs_fst y] at hbr
      exact hbr.symm
  · rintro ⟨f, hf, hψf⟩
    refine ⟨{
      toLinearMap :=
        { toFun := fun x ↦ (x, f x)
          map_add' := fun x y ↦ Prod.ext rfl (map_add f x y)
          map_smul' := fun r x ↦ Prod.ext rfl (map_smul f r x) }
      map_twist' := fun x ↦ by
        change (H.twist x, f (H.twist x)) = (H.twist x, f x)
        exact Prod.ext rfl (hf x)
      map_bracket' := fun x y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, centralExt_bracket, centralExtBracket_apply]
        have hxy : ψ x y = f (H.bracket x y) :=
          congrArg (fun φ : L →ₗ[R] L →ₗ[R] R ↦ φ x y) hψf
        exact Prod.ext rfl hxy.symm }, by ext x; rfl⟩

end CentralExt

end HomLieAlgebra
