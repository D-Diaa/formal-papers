module

public import PaperLib.AlgebraicGeometry.Scheme.Group.FrobeniusKernel
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic

import Mathlib.Algebra.Field.ULift
import TauCeti.AlgebraicGeometry.Frobenius.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.CategoryTheory.Preadditive.NSMul

/-!
# Frobenius Kernels and Verschiebung in Positive Characteristic

Over any scheme `S` of characteristic `p` (`(p : Γ(S, ⊤)) = 0` for a prime `p`), every group scheme
`G : Grp (Over S)` admits the iterated relative Frobenius homomorphism
`S.iterateRelativeFrobeniusGrpHom p hS n G : G ⟶ G^{(p^n)}` into its `n`-th Frobenius twist.
Re-exporting the foundational iterated Frobenius kernel API from
`PaperLib.AlgebraicGeometry.Scheme.Group.FrobeniusKernel`, this module develops normality, étale
vanishing, Deligne torsion factorization, the Verschiebung homomorphism `V_{A/S}` on smooth
1-dimensional commutative group schemes, and concrete ordinary versus additive witnesses over
`Spec 𝔽_p`:

1. **Iterated Frobenius kernels (`iterateFrobeniusKernel`, `frobeniusKernel`)**: categorical kernels
   of `F^n_{G/S}` and `F_{G/S}` in `Grp (Over S)` (re-exported from
   `PaperLib.AlgebraicGeometry.Scheme.Group.FrobeniusKernel`), together with unique
   factorization (`existsUnique_comp_iterateFrobeniusKernelι_iff`), normality (`IsMonHom.Normal`),
   level-`0` triviality (`iterateFrobeniusKernelZeroIso`), `@[simp]` naturality of level filtration
   (`iterateFrobeniusKernelInclusion_comp_map`), and étale vanishing when `G ⟶ S` is étale
   (`iterateFrobeniusKernelEtaleIso`).
2. **Smooth relative Frobenius degree and Deligne annihilation**: for `G` smooth of relative
   dimension `d` over `S`, `F_{G/S}` is an isogeny of constant degree `p ^ d` and `G[F]` has
   constant rank `p ^ d`. When `G` is commutative, every point of `G[F]` is annihilated by `p ^ d`
   (Deligne's rank theorem), giving a canonical monomorphic factorization `G[F] ⟶ G[p ^ d]`.
3. **Verschiebung for smooth 1-dimensional commutative group schemes (`verschiebungCommGrpHom`)**:
   defined as the factorization dual of `F_{A/S} : A ⟶ A^{(p)}`, satisfying both identities
   `F_{A/S} ≫ V_{A/S} = [p]_A` and `V_{A/S} ≫ F_{A/S} = [p]_{A^{(p)}}`, uniqueness, naturality in
   arbitrary homomorphisms `A ⟶ B`, compatibility with arbitrary base change `T ⟶ S`, and the
   constant-degree isogeny criterion.
4. **Ordinary versus additive witnesses over `Spec 𝔽_p`**: canonical untwisting isomorphism
   `frobeniusTwistSpecZModIso` on `Spec 𝔽_p`, `[Nontrivial]` 1-dimensional smooth commutative
   witnesses `𝔾_{a, 𝔽_p}` (with `[p] = 0`, `V = 0`, and `rk(𝔾_a[F]) = p`) and `𝔾_{m, 𝔽_p}` (with
   `V = θ_{𝔾_m}` an isomorphism of constant degree `1`, hence `V ≠ 0`).

## Main declarations

* `TauCeti.GroupScheme.iterateFrobeniusKernel`, `TauCeti.GroupScheme.iterateFrobeniusKernelι`,
  `TauCeti.GroupScheme.frobeniusKernel`, `TauCeti.GroupScheme.frobeniusKernelι`,
  `TauCeti.GroupScheme.iterateFrobeniusKernelOneIso`
* `TauCeti.GroupScheme.iterateFrobeniusKernelPointsMulEquiv`,
  `TauCeti.GroupScheme.exists_comp_iterateFrobeniusKernelι_iff`,
  `TauCeti.GroupScheme.existsUnique_comp_iterateFrobeniusKernelι_iff`,
  `TauCeti.GroupScheme.normal_iterateFrobeniusKernelι`,
  `TauCeti.GroupScheme.instIsClosedImmersionIterateFrobeniusKernelι`
* `TauCeti.GroupScheme.iterateFrobeniusKernelZeroIso`,
  `TauCeti.GroupScheme.iterateFrobeniusKernelInclusion`,
  `TauCeti.GroupScheme.iterateFrobeniusKernelMap`,
  `TauCeti.GroupScheme.iterateFrobeniusKernelBaseChangeIso`,
  `TauCeti.GroupScheme.isIso_iterateRelativeFrobeniusGrpHom_of_etale`,
  `TauCeti.GroupScheme.iterateFrobeniusKernelEtaleIso`
* `TauCeti.GroupScheme.isogenyOfDegree_relativeFrobeniusGrpHom`,
  `TauCeti.GroupScheme.instIsUniversalHomeomorphismFrobeniusKernelHom`,
  `TauCeti.GroupScheme.finrank_frobeniusKernel_hom`,
  `TauCeti.GroupScheme.frobeniusKernel_pow_eq_one`,
  `TauCeti.GroupScheme.frobeniusKernelι_pow_eq_one`,
  `TauCeti.GroupScheme.frobeniusKernelToTorsion`
* `TauCeti.GroupScheme.verschiebungCommGrpHom`,
  `TauCeti.GroupScheme.relativeFrobeniusCommGrpHom_verschiebungCommGrpHom`,
  `TauCeti.GroupScheme.verschiebungCommGrpHom_relativeFrobeniusCommGrpHom`,
  `TauCeti.GroupScheme.eq_verschiebungCommGrpHom`,
  `TauCeti.GroupScheme.verschiebungCommGrpHom_naturality`,
  `TauCeti.GroupScheme.frobeniusTwistBaseChangeCommGrpIso`,
  `TauCeti.GroupScheme.verschiebungCommGrpHom_baseChange`,
  `TauCeti.GroupScheme.isogenyOfDegree_verschiebungCommGrpHom`
* `TauCeti.GroupScheme.frobeniusTwistSpecZModIso`,
  `TauCeti.GroupScheme.additiveCommGrpSpecZMod`,
  `TauCeti.GroupScheme.verschiebungCommGrpHom_additiveCommGrpSpecZMod`,
  `TauCeti.GroupScheme.multiplicativeCommGrpSpecZMod`,
  `TauCeti.GroupScheme.verschiebungCommGrpHom_multiplicativeCommGrpSpecZMod`,
  `TauCeti.GroupScheme.verschiebungCommGrpHom_multiplicativeCommGrpSpecZMod_ne_zero`
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry MonObj TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Obj

universe u

namespace TauCeti.GroupScheme

open PaperLib.GroupScheme

/-! ### 1. Iterated Frobenius Kernels, Filtration, Base Change, and Étale Vanishing -/

private lemma commGrp_comp_left {S : Scheme.{u}} {A B C : CommGrp (Over S)} (f : A ⟶ B)
    (g : B ⟶ C) : (f ≫ g).hom.hom.hom.left = f.hom.hom.hom.left ≫ g.hom.hom.hom.left := rfl

section Kernels

private lemma isZero_kernel_of_isIso {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H) [IsIso f] :
    IsZero (kernel f) := by
  have h0 : kernel.ι f = 0 := by rw [← cancel_mono f, kernel.condition, zero_comp]
  exact (IsZero.iff_id_eq_zero _).mpr <| by
    rw [← cancel_mono (kernel.ι f), Category.id_comp, zero_comp, h0]

variable (S : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- A `Z`-valued point `x : Z ⟶ G.X` factors uniquely through `G[F^n]` if and only if
`F^n_{G/S}(x) = 1`. -/
theorem existsUnique_comp_iterateFrobeniusKernelι_iff {n : ℕ} {G : Grp (Over S)} {Z : Over S}
    (x : Z ⟶ G.X) :
    (∃! y : Z ⟶ (iterateFrobeniusKernel S p hS n G).X,
      y ≫ (iterateFrobeniusKernelι S p hS n G).hom.hom = x) ↔
      x ≫ (S.iterateRelativeFrobeniusGrpHom p hS n G).hom.hom = 1 := by
  refine ⟨fun h ↦ (exists_comp_iterateFrobeniusKernelι_iff S p hS x).mp h.exists, fun hx ↦ ?_⟩
  exact ⟨iterateFrobeniusKernelLift S p hS x hx, iterateFrobeniusKernelLift_ι S p hS x hx,
    fun y hy ↦ iterateFrobeniusKernel_hom_ext S p hS
      (hy.trans (iterateFrobeniusKernelLift_ι S p hS x hx).symm)⟩

/-- **Normality of iterated Frobenius kernels.** The subgroup inclusion `G[F^n] ⟶ G` is a normal
monoid homomorphism in `Over S` for every group scheme `G`. -/
instance normal_iterateFrobeniusKernelι (n : ℕ) (G : Grp (Over S)) :
    IsMonHom.Normal (iterateFrobeniusKernelι S p hS n G).hom.hom :=
  IsMonHom.Normal.of_isPullback_η _
    (isPullback_iterateFrobeniusKernelι S p hS n G)

/-- At level `0`, `G[F^0]` is a zero object in `Grp (Over S)`. -/
theorem isZero_iterateFrobeniusKernel_zero (G : Grp (Over S)) :
    IsZero (iterateFrobeniusKernel S p hS 0 G) :=
  isZero_kernel_of_isIso (S.iterateRelativeFrobeniusGrpHom p hS 0 G)

/-- At level `0`, the unique morphism `G[F^0] ⟶ Grp.trivial (Over S)` is an isomorphism. -/
instance isIso_iterateFrobeniusKernel_to_trivial_zero (G : Grp (Over S)) :
    IsIso (0 : iterateFrobeniusKernel S p hS 0 G ⟶ Grp.trivial (Over S)) := by
  let e := (isZero_iterateFrobeniusKernel_zero S p hS G).iso (Grp.isZero_trivial (Over S))
  rw [← (Grp.isZero_trivial (Over S)).eq_of_tgt e.hom 0]
  infer_instance

/-- Canonical isomorphism `G[F^0] ≅ Grp.trivial (Over S)` at level `0`. -/
noncomputable def iterateFrobeniusKernelZeroIso (G : Grp (Over S)) :
    iterateFrobeniusKernel S p hS 0 G ≅ Grp.trivial (Over S) :=
  (isZero_iterateFrobeniusKernel_zero S p hS G).iso (Grp.isZero_trivial (Over S))

/-- The level inclusions `G[F^m] ⟶ G[F^{m + n}]` commute with homomorphisms `f : G ⟶ H`. -/
@[reassoc (attr := simp)]
theorem iterateFrobeniusKernelInclusion_comp_map (m n : ℕ) {G H : Grp (Over S)} (f : G ⟶ H) :
    iterateFrobeniusKernelInclusion S p hS m n G ≫ iterateFrobeniusKernelMap S p hS (m + n) f =
      iterateFrobeniusKernelMap S p hS m f ≫ iterateFrobeniusKernelInclusion S p hS m n H :=
  iterateFrobeniusKernelInclusion_naturality S p hS m n f

/-- **Étale vanishing of iterated Frobenius.** If `G ⟶ S` is étale, then `F^n_{G/S} : G ⟶ G^{(p^n)}`
is an isomorphism in `Grp (Over S)` for every `n : ℕ`. -/
instance isIso_iterateRelativeFrobeniusGrpHom_of_etale (n : ℕ) (G : Grp (Over S))
    [Etale G.X.hom] : IsIso (S.iterateRelativeFrobeniusGrpHom p hS n G) := by
  have _ : IsIso (S.iterateRelativeFrobeniusGrpHom p hS n G).hom.hom.left :=
    (Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left S p hS n G).symm ▸
      Scheme.Hom.isIso_iterateRelativeFrobenius G.X.hom p hS n
  exact (isIso_iff_of_reflects_iso _
    (Grp.forget₂Mon (Over S) ⋙ Mon.forget (Over S) ⋙ Over.forget S)).mp ‹_›

/-- When `G ⟶ S` is étale, `G[F^n]` is a zero object in `Grp (Over S)`. -/
theorem isZero_iterateFrobeniusKernel_of_etale (n : ℕ) (G : Grp (Over S)) [Etale G.X.hom] :
    IsZero (iterateFrobeniusKernel S p hS n G) :=
  isZero_kernel_of_isIso (S.iterateRelativeFrobeniusGrpHom p hS n G)

/-- When `G ⟶ S` is étale, the unique homomorphism `G[F^n] ⟶ Grp.trivial (Over S)` is an
isomorphism. -/
instance isIso_iterateFrobeniusKernel_to_trivial_of_etale (n : ℕ) (G : Grp (Over S))
    [Etale G.X.hom] :
    IsIso (0 : iterateFrobeniusKernel S p hS n G ⟶ Grp.trivial (Over S)) := by
  let e := (isZero_iterateFrobeniusKernel_of_etale S p hS n G).iso (Grp.isZero_trivial (Over S))
  rw [← (Grp.isZero_trivial (Over S)).eq_of_tgt e.hom 0]
  infer_instance

/-- Canonical isomorphism `G[F^n] ≅ Grp.trivial (Over S)` when `G ⟶ S` is étale. -/
noncomputable def iterateFrobeniusKernelEtaleIso (n : ℕ) (G : Grp (Over S)) [Etale G.X.hom] :
    iterateFrobeniusKernel S p hS n G ≅ Grp.trivial (Over S) :=
  (isZero_iterateFrobeniusKernel_of_etale S p hS n G).iso (Grp.isZero_trivial (Over S))

end Kernels

/-! ### 2. Smooth Frobenius Degree, Deligne Annihilation, and Torsion Factorization -/

section SmoothDegree

variable (S : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- The underlying scheme morphism of `F_{G/S}` is a universal homeomorphism for any `G`. -/
instance isUniversalHomeomorphism_relativeFrobeniusGrpHom_left (G : Grp (Over S)) :
    IsUniversalHomeomorphism (S.relativeFrobeniusGrpHom p hS G).hom.hom.left :=
  (Scheme.relativeFrobeniusGrpHom_hom_hom_left S p hS G).symm ▸
    Scheme.Hom.isUniversalHomeomorphism_relativeFrobenius G.X.hom p hS

/-- The underlying scheme morphism of `F_{G/S}` is surjective for any group scheme `G` over `S`. -/
instance surjective_relativeFrobeniusGrpHom_left (G : Grp (Over S)) :
    Surjective (S.relativeFrobeniusGrpHom p hS G).hom.hom.left := inferInstance

/-- For `A : CommGrp (Over S)`, `S.relativeFrobeniusCommGrpHom` is a universal homeomorphism on
underlying schemes. -/
instance isUniversalHomeomorphism_relativeFrobeniusCommGrpHom_left (A : CommGrp (Over S)) :
    IsUniversalHomeomorphism (S.relativeFrobeniusCommGrpHom p hS A).hom.hom.hom.left :=
  (Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left S p hS A).symm ▸
    Scheme.Hom.isUniversalHomeomorphism_relativeFrobenius A.X.hom p hS

/-- For `G` smooth over `S`, `F_{G/S}` is finite on underlying schemes. -/
instance isFinite_relativeFrobeniusGrpHom_left (G : Grp (Over S)) [Smooth G.X.hom] :
    IsFinite (S.relativeFrobeniusGrpHom p hS G).hom.hom.left :=
  (Scheme.relativeFrobeniusGrpHom_hom_hom_left S p hS G).symm ▸
    Scheme.Hom.isFinite_relativeFrobenius_of_smooth G.X.hom hS

/-- For `G` smooth over `S`, `F_{G/S}` is flat on underlying schemes. -/
instance flat_relativeFrobeniusGrpHom_left (G : Grp (Over S)) [Smooth G.X.hom] :
    Flat (S.relativeFrobeniusGrpHom p hS G).hom.hom.left :=
  (Scheme.relativeFrobeniusGrpHom_hom_hom_left S p hS G).symm ▸
    Scheme.Hom.flat_relativeFrobenius_of_smooth G.X.hom hS

/-- For `A : CommGrp (Over S)` smooth of relative dimension `1` over `S`,
`S.relativeFrobeniusCommGrpHom` is locally of finite presentation on underlying schemes. -/
instance locallyOfFinitePresentation_relativeFrobeniusCommGrpHom_of_dim_one (A : CommGrp (Over S))
    [SmoothOfRelativeDimension 1 A.X.hom] :
    LocallyOfFinitePresentation (S.relativeFrobeniusCommGrpHom p hS A).hom.hom.hom.left := by
  have _ : Smooth A.X.hom := SmoothOfRelativeDimension.smooth 1 A.X.hom
  exact (Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left S p hS A).symm ▸
    Scheme.Hom.locallyOfFinitePresentation_relativeFrobenius_of_smooth A.X.hom hS

/-- For `G` smooth over `S`, the structural morphism of `G[F]` is finite. -/
instance isFinite_frobeniusKernel_hom_of_smooth (G : Grp (Over S)) [Smooth G.X.hom] :
    IsFinite (frobeniusKernel S p hS G).X.hom :=
  isFinite_kernel_hom (S.relativeFrobeniusGrpHom p hS G)

/-- For `G` smooth over `S`, the structural morphism of `G[F]` is flat. -/
instance flat_frobeniusKernel_hom_of_smooth (G : Grp (Over S)) [Smooth G.X.hom] :
    Flat (frobeniusKernel S p hS G).X.hom :=
  flat_kernel_hom (S.relativeFrobeniusGrpHom p hS G)

/-- For `G` smooth over `S`, the structural morphism of `G[F]` is locally of finite
presentation. -/
instance locallyOfFinitePresentation_frobeniusKernel_hom_of_smooth (G : Grp (Over S))
    [Smooth G.X.hom] : LocallyOfFinitePresentation (frobeniusKernel S p hS G).X.hom :=
  locallyOfFinitePresentation_kernel_hom (S.relativeFrobeniusGrpHom p hS G)

/-- For `G` smooth of relative dimension `d` over `S`, the structural morphism of `G[F]` is
finite. -/
theorem isFinite_frobeniusKernel_hom (d : ℕ) (G : Grp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] : IsFinite (frobeniusKernel S p hS G).X.hom :=
  have _ : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d G.X.hom; inferInstance

/-- For `G` smooth of relative dimension `d` over `S`, the structural morphism of `G[F]` is flat. -/
theorem flat_frobeniusKernel_hom (d : ℕ) (G : Grp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] : Flat (frobeniusKernel S p hS G).X.hom :=
  have _ : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d G.X.hom; inferInstance

/-- For `G` smooth of relative dimension `d` over `S`, the structural morphism of `G[F]` is locally
of finite presentation. -/
theorem locallyOfFinitePresentation_frobeniusKernel_hom (d : ℕ) (G : Grp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] :
    LocallyOfFinitePresentation (frobeniusKernel S p hS G).X.hom :=
  have _ : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d G.X.hom; inferInstance

/-- **Deligne annihilation of the Frobenius kernel (pointwise).** For a commutative group scheme `G`
smooth of relative dimension `d` over `S`, every `X`-valued point of `G[F]` is annihilated by
`p ^ d`. -/
theorem frobeniusKernel_pow_eq_one (d : ℕ) (G : Grp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] [IsCommMonObj G.X] {X : Over S}
    (x : X ⟶ (frobeniusKernel S p hS G).X) : x ^ (p ^ d) = 1 := by
  have _ : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d G.X.hom
  let K : FiniteFlatCommGroupScheme S :=
    FiniteFlatCommGroupScheme.ofKernel (S.relativeFrobeniusGrpHom p hS G)
  have hrank : ∀ s : S, K.structureMap.finrank s = p ^ d := fun s ↦ by
    rw [finrank_ofKernel_structureMap, degree_apply]
    exact congrFun (finrank_frobeniusKernel_hom S p hS d G) s
  have key : ∀ H : Grp (Over S), Grp.mk K.toOver = H → (𝟙 H.X) ^ (p ^ d) = 1 := by
    rintro _ rfl; exact K.pow_eq_one_of_finrank hrank (𝟙 _)
  have hid : (𝟙 (frobeniusKernel S p hS G).X) ^ (p ^ d) = 1 :=
    key _ (FiniteFlatCommGroupScheme.grpMk_ofKernel _)
  rw [← Category.comp_id x, ← MonObj.comp_pow, hid, MonObj.comp_one]

/-- **Deligne annihilation of the Frobenius kernel inclusion.** For a commutative group scheme `G`
smooth of relative dimension `d` over `S`, `(frobeniusKernelι S p hS G).hom.hom ^ (p ^ d) = 1`. -/
theorem frobeniusKernelι_pow_eq_one (d : ℕ) (G : Grp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] [IsCommMonObj G.X] :
    (frobeniusKernelι S p hS G).hom.hom ^ (p ^ d) = 1 := by
  have _ : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d G.X.hom
  exact (isogenyOfDegree_relativeFrobeniusGrpHom S p hS d G).kernel_ι_pow_eq_one

/-- **Canonical factorization of the Frobenius kernel into `p ^ d`-torsion.** For any commutative
group scheme `A : CommGrp (Over S)` smooth of relative dimension `d` over `S`, `A[F]` factors
canonically and monomorphically through `A[p ^ d]`. -/
noncomputable def frobeniusKernelToTorsion (d : ℕ) (A : CommGrp (Over S))
    [SmoothOfRelativeDimension d A.X.hom] :
    frobeniusKernel S p hS ((CommGrp.forget₂Grp (Over S)).obj A) ⟶ torsion A ((p : ℤ) ^ d) := by
  let G := (CommGrp.forget₂Grp (Over S)).obj A
  have _ : SmoothOfRelativeDimension d G.X.hom := ‹SmoothOfRelativeDimension d A.X.hom›
  have _ : IsCommMonObj G.X := inferInstanceAs (IsCommMonObj A.X)
  let i : (frobeniusKernel S p hS G).X ⟶ A.X := (frobeniusKernelι S p hS G).hom.hom
  have _ : IsMonHom i := (frobeniusKernelι S p hS G).hom.isMonHom_hom
  have hexp : ((p : ℤ) ^ d) = ((p ^ d : ℕ) : ℤ) := by norm_cast
  have hi : i ^ ((p : ℤ) ^ d) = 1 := by
    rw [hexp, zpow_natCast]
    exact frobeniusKernelι_pow_eq_one S p hS d G
  exact Grp.homMk (torsionLift i hi)

/-- Composing `frobeniusKernelToTorsion` with the `p ^ d`-torsion inclusion recovers
`frobeniusKernelι`. -/
@[reassoc (attr := simp)]
theorem frobeniusKernelToTorsion_hom_hom_torsionι (d : ℕ) (A : CommGrp (Over S))
    [SmoothOfRelativeDimension d A.X.hom] :
    (frobeniusKernelToTorsion S p hS d A).hom.hom ≫ torsionι A ((p : ℤ) ^ d) =
      (frobeniusKernelι S p hS ((CommGrp.forget₂Grp (Over S)).obj A)).hom.hom :=
  torsionLift_ι _ _

/-- The canonical factorization `A[F] ⟶ A[p ^ d]` is a monomorphism in `Grp (Over S)`. -/
instance mono_frobeniusKernelToTorsion (d : ℕ) (A : CommGrp (Over S))
    [SmoothOfRelativeDimension d A.X.hom] : Mono (frobeniusKernelToTorsion S p hS d A) := by
  have hm_ι : Mono ((frobeniusKernelι S p hS ((CommGrp.forget₂Grp (Over S)).obj A)).hom.hom :
      (frobeniusKernel S p hS ((CommGrp.forget₂Grp (Over S)).obj A)).X ⟶ A.X) :=
    mono_kernel_ι_hom _
  have hm : Mono (frobeniusKernelToTorsion S p hS d A).hom.hom :=
    @mono_of_mono_fac _ _ _ _ _ _ _ _ hm_ι (frobeniusKernelToTorsion_hom_hom_torsionι S p hS d A)
  exact (Grp.forget₂Mon (Over S)).mono_of_mono_map <|
    (Mon.forget (Over S)).mono_of_mono_map hm

/-- Uniqueness of the factorization `A[F] ⟶ A[p ^ d]` intertwining `frobeniusKernelι` and
`torsionι`. -/
theorem eq_frobeniusKernelToTorsion (d : ℕ) (A : CommGrp (Over S))
    [SmoothOfRelativeDimension d A.X.hom]
    (g : frobeniusKernel S p hS ((CommGrp.forget₂Grp (Over S)).obj A) ⟶ torsion A ((p : ℤ) ^ d))
    (hg : g.hom.hom ≫ torsionι A ((p : ℤ) ^ d) =
      (frobeniusKernelι S p hS ((CommGrp.forget₂Grp (Over S)).obj A)).hom.hom) :
    g = frobeniusKernelToTorsion S p hS d A :=
  Grp.hom_ext _ _ <|
    torsion_hom_ext A (hg.trans (frobeniusKernelToTorsion_hom_hom_torsionι S p hS d A).symm)

end SmoothDegree

/-! ### 3. The Verschiebung Homomorphism in Relative Dimension 1 -/

section Verschiebung

variable (S : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

private lemma isogenyOfDegree_relativeFrobeniusCommGrpHom_hom (A : CommGrp (Over S))
    [SmoothOfRelativeDimension 1 A.X.hom] :
    IsogenyOfDegree (S.relativeFrobeniusCommGrpHom p hS A).hom p := by
  have _ : Smooth A.X.hom := SmoothOfRelativeDimension.smooth 1 A.X.hom
  have hfin : IsFinite (S.relativeFrobeniusCommGrpHom p hS A).hom.hom.hom.left :=
    (Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left S p hS A).symm ▸
      Scheme.Hom.isFinite_relativeFrobenius_of_smooth A.X.hom hS
  have hfl : Flat (S.relativeFrobeniusCommGrpHom p hS A).hom.hom.hom.left :=
    (Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left S p hS A).symm ▸
      Scheme.Hom.flat_relativeFrobenius_of_smooth A.X.hom hS
  refine ⟨(isIsogeny_iff _).mpr ⟨hfin, hfl, inferInstance⟩, fun s ↦ ?_⟩
  rw [degree_eq_finrank]
  have hfn := congrFun
    (Scheme.Hom.finrank_relativeFrobenius_of_smoothOfRelativeDimension A.X.hom hS 1)
    (η[((Over.pullback (S.frobenius p hS)).mapCommGrp.obj A).X].left s)
  rw [pow_one] at hfn
  exact (congrArg (fun k ↦ Scheme.Hom.finrank k _)
    (Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left S p hS A)).trans hfn

/-- **The Verschiebung homomorphism** `V_{A/S} : A^{(p)} ⟶ A` of a commutative group scheme `A`
smooth of relative dimension `1` over `S`: the factorization dual of `F_{A/S} : A ⟶ A^{(p)}`. -/
noncomputable def verschiebungCommGrpHom (A : CommGrp (Over S))
    [SmoothOfRelativeDimension 1 A.X.hom] :
    (Over.pullback (S.frobenius p hS)).mapCommGrp.obj A ⟶ A :=
  factorisationDual (S.relativeFrobeniusCommGrpHom p hS A)
    (isogenyOfDegree_relativeFrobeniusCommGrpHom_hom S p hS A)

/-- **First Verschiebung identity:** `F_{A/S} ≫ V_{A/S} = [p]_A` in `CommGrp (Over S)`. -/
@[reassoc (attr := simp)]
theorem relativeFrobeniusCommGrpHom_verschiebungCommGrpHom (A : CommGrp (Over S))
    [SmoothOfRelativeDimension 1 A.X.hom] :
    S.relativeFrobeniusCommGrpHom p hS A ≫ verschiebungCommGrpHom S p hS A = (p : End A).asHom :=
  comp_factorisationDual _ _

/-- **Second Verschiebung identity:** `V_{A/S} ≫ F_{A/S} = [p]_{A^{(p)}}` in `CommGrp (Over S)`. -/
@[reassoc (attr := simp)]
theorem verschiebungCommGrpHom_relativeFrobeniusCommGrpHom (A : CommGrp (Over S))
    [SmoothOfRelativeDimension 1 A.X.hom] :
    verschiebungCommGrpHom S p hS A ≫ S.relativeFrobeniusCommGrpHom p hS A =
      (p : End ((Over.pullback (S.frobenius p hS)).mapCommGrp.obj A)).asHom :=
  factorisationDual_comp _ _

/-- **Uniqueness of Verschiebung:** `V_{A/S}` is the unique homomorphism `A^{(p)} ⟶ A` whose
precomposition with `F_{A/S}` is multiplication by `p` on `A`. -/
theorem eq_verschiebungCommGrpHom (A : CommGrp (Over S)) [SmoothOfRelativeDimension 1 A.X.hom]
    (g : (Over.pullback (S.frobenius p hS)).mapCommGrp.obj A ⟶ A)
    (hg : S.relativeFrobeniusCommGrpHom p hS A ≫ g = (p : End A).asHom) :
    g = verschiebungCommGrpHom S p hS A :=
  eq_factorisationDual _ _ g hg

private lemma relativeFrobeniusCommGrpHom_naturality {A B : CommGrp (Over S)} (φ : A ⟶ B) :
    S.relativeFrobeniusCommGrpHom p hS A ≫ (Over.pullback (S.frobenius p hS)).mapCommGrp.map φ =
      φ ≫ S.relativeFrobeniusCommGrpHom p hS B := by
  apply CommGrp.hom_ext; ext1
  have hmap : ((Over.pullback (S.frobenius p hS)).mapCommGrp.map φ).hom.hom.hom.left =
      pullback.map A.X.hom (S.frobenius p hS) B.X.hom (S.frobenius p hS)
        φ.hom.hom.hom.left (𝟙 S) (𝟙 S) (by simp) (by simp) :=
    (Over.pullback_map_left (S.frobenius p hS) A.X (k := φ.hom.hom.hom)).trans
      (by apply pullback.hom_ext <;> simp)
  have hL := (commGrp_comp_left (S.relativeFrobeniusCommGrpHom p hS A)
    ((Over.pullback (S.frobenius p hS)).mapCommGrp.map φ)).trans
    (congrArg₂ (· ≫ ·) (Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left S p hS A) hmap)
  have hR := (commGrp_comp_left φ (S.relativeFrobeniusCommGrpHom p hS B)).trans
    (congrArg (φ.hom.hom.hom.left ≫ ·)
      (Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left S p hS B))
  exact hL.trans <| (Scheme.Hom.relativeFrobenius_naturality hS B.X.hom
    φ.hom.hom.hom.left (Over.w φ.hom.hom.hom)).trans hR.symm

/-- **Naturality of Verschiebung.** Every homomorphism `φ : A ⟶ B` between commutative group
schemes smooth of relative dimension `1` over `S` intertwines `V_{A/S}` and `V_{B/S}`. -/
@[reassoc]
theorem verschiebungCommGrpHom_naturality {A B : CommGrp (Over S)}
    [SmoothOfRelativeDimension 1 A.X.hom] [SmoothOfRelativeDimension 1 B.X.hom] (φ : A ⟶ B) :
    (Over.pullback (S.frobenius p hS)).mapCommGrp.map φ ≫ verschiebungCommGrpHom S p hS B =
      verschiebungCommGrpHom S p hS A ≫ φ := by
  have hf := isogenyOfDegree_relativeFrobeniusCommGrpHom_hom S p hS A
  have _ := hf.isIsogeny.flat
  have _ := hf.isIsogeny.surjective
  have _ := Flat.epi_of_flat_of_surjective (S.relativeFrobeniusCommGrpHom p hS A).hom.hom.hom.left
  apply CommGrp.hom_ext; ext1
  apply (cancel_epi (S.relativeFrobeniusCommGrpHom p hS A).hom.hom.hom.left).mp
  have heq : S.relativeFrobeniusCommGrpHom p hS A ≫
      ((Over.pullback (S.frobenius p hS)).mapCommGrp.map φ ≫ verschiebungCommGrpHom S p hS B) =
      S.relativeFrobeniusCommGrpHom p hS A ≫ (verschiebungCommGrpHom S p hS A ≫ φ) := by
    rw [← Category.assoc, relativeFrobeniusCommGrpHom_naturality, Category.assoc,
      relativeFrobeniusCommGrpHom_verschiebungCommGrpHom, ← Category.assoc,
      relativeFrobeniusCommGrpHom_verschiebungCommGrpHom, End.natCast_asHom_comp]
  exact congrArg (fun k ↦ k.hom.hom.hom.left) heq

/-- **Constant-degree isogeny criterion for Verschiebung.** If `[p]_A` is an isogeny of constant
degree `p * k` and `[p]_{A^{(p)}}` is finite, then `V_{A/S}` is an isogeny of constant degree
`k`. -/
theorem isogenyOfDegree_verschiebungCommGrpHom (A : CommGrp (Over S))
    [SmoothOfRelativeDimension 1 A.X.hom] {k : ℕ}
    (hA : IsogenyOfDegree (p : End A).asHom.hom (p * k))
    [IsFinite
      (p : End ((Over.pullback (S.frobenius p hS)).mapCommGrp.obj A)).asHom.hom.hom.hom.left] :
    IsogenyOfDegree (verschiebungCommGrpHom S p hS A).hom k :=
  isogenyOfDegree_factorisationDual (S.relativeFrobeniusCommGrpHom p hS A)
    (isogenyOfDegree_relativeFrobeniusCommGrpHom_hom S p hS A) hA

section BaseChange

private noncomputable def frobeniusTwistBaseChangeOverIso {T : Scheme.{u}} (s : T ⟶ S)
    (X : Over S) :
    (Over.pullback (S.frobenius p hS) ⋙ Over.pullback s).obj X ≅
      (Over.pullback s ⋙
        Over.pullback (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS))).obj X :=
  Over.isoMk ((X.hom.isPullback_frobeniusTwistMap hS s).isoPullback.symm) (by simp)

/-- Natural isomorphism `Over.pullback F_S ⋙ Over.pullback s ≅ Over.pullback s ⋙ Over.pullback F_T`
expressing base-change commutativity of the Frobenius twist along `s : T ⟶ S`. -/
noncomputable def frobeniusTwistBaseChangeNatIso {T : Scheme.{u}} (s : T ⟶ S) :
    Over.pullback (S.frobenius p hS) ⋙ Over.pullback s ≅
      Over.pullback s ⋙
        Over.pullback (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS)) :=
  NatIso.ofComponents (frobeniusTwistBaseChangeOverIso S p hS s) fun {X Y} g ↦ by
    ext1
    have hlhs : ((Over.pullback (S.frobenius p hS) ⋙ Over.pullback s).map g ≫
        (frobeniusTwistBaseChangeOverIso S p hS s Y).hom).left =
        ((Over.pullback (S.frobenius p hS) ⋙ Over.pullback s).map g).left ≫
          (Y.hom.isPullback_frobeniusTwistMap hS s).isoPullback.inv := rfl
    have hrhs : ((frobeniusTwistBaseChangeOverIso S p hS s X).hom ≫
        (Over.pullback s ⋙
          Over.pullback (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS))).map g).left =
        (X.hom.isPullback_frobeniusTwistMap hS s).isoPullback.inv ≫
          ((Over.pullback s ⋙
            Over.pullback (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS))).map g).left := rfl
    rw [hlhs, hrhs]
    apply (Y.hom.isPullback_frobeniusTwistMap hS s).hom_ext
    · apply pullback.hom_ext
      · have hfst := (X.hom.isPullback_frobeniusTwistMap hS s).isoPullback_inv_fst
        have h1 : (((Over.pullback (S.frobenius p hS) ⋙ Over.pullback s).map g).left ≫
            (Y.hom.isPullback_frobeniusTwistMap hS s).isoPullback.inv) ≫
            Y.hom.frobeniusTwistMap p hS s ≫ pullback.fst Y.hom (S.frobenius p hS) =
            pullback.fst (pullback.snd X.hom (S.frobenius p hS)) s ≫
              pullback.fst X.hom (S.frobenius p hS) ≫ g.left := by
          rw [Category.assoc, IsPullback.isoPullback_inv_fst_assoc]; simp
        have h2 : ((X.hom.isPullback_frobeniusTwistMap hS s).isoPullback.inv ≫
            ((Over.pullback s ⋙
              Over.pullback (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS))).map g).left) ≫
            Y.hom.frobeniusTwistMap p hS s ≫ pullback.fst Y.hom (S.frobenius p hS) =
            pullback.fst (pullback.snd X.hom (S.frobenius p hS)) s ≫
              pullback.fst X.hom (S.frobenius p hS) ≫ g.left := by
          have hmap : ((Over.pullback s ⋙
              Over.pullback (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS))).map g).left ≫
              Y.hom.frobeniusTwistMap p hS s ≫ pullback.fst Y.hom (S.frobenius p hS) =
              X.hom.frobeniusTwistMap p hS s ≫ pullback.fst X.hom (S.frobenius p hS) ≫ g.left := by
            simp
          rw [Category.assoc, hmap, reassoc_of% hfst]
        simpa only [Category.assoc] using h1.trans h2.symm
      · have hsnd := (X.hom.isPullback_frobeniusTwistMap hS s).isoPullback_inv_snd
        have h1 : (((Over.pullback (S.frobenius p hS) ⋙ Over.pullback s).map g).left ≫
            (Y.hom.isPullback_frobeniusTwistMap hS s).isoPullback.inv) ≫
            Y.hom.frobeniusTwistMap p hS s ≫ pullback.snd Y.hom (S.frobenius p hS) =
            pullback.snd (pullback.snd X.hom (S.frobenius p hS)) s ≫ s := by
          rw [Category.assoc, IsPullback.isoPullback_inv_fst_assoc]; simp [pullback.condition]
        have h2 : ((X.hom.isPullback_frobeniusTwistMap hS s).isoPullback.inv ≫
            ((Over.pullback s ⋙
              Over.pullback (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS))).map g).left) ≫
            Y.hom.frobeniusTwistMap p hS s ≫ pullback.snd Y.hom (S.frobenius p hS) =
            pullback.snd (pullback.snd X.hom (S.frobenius p hS)) s ≫ s := by
          have hmap : ((Over.pullback s ⋙
              Over.pullback (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS))).map g).left ≫
              Y.hom.frobeniusTwistMap p hS s ≫ pullback.snd Y.hom (S.frobenius p hS) =
              pullback.snd (pullback.snd X.hom s)
                (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS)) ≫ s := by simp
          rw [Category.assoc, hmap, reassoc_of% hsnd]
        simpa only [Category.assoc] using h1.trans h2.symm
    · simp

/-- Canonical isomorphism of commutative group schemes over `T` identifying `(A^{(p)})_T` with
`(A_T)^{(p)}` along `s : T ⟶ S`. -/
noncomputable def frobeniusTwistBaseChangeCommGrpIso {T : Scheme.{u}} (s : T ⟶ S)
    (A : CommGrp (Over S)) :
    (Over.pullback s).mapCommGrp.obj ((Over.pullback (S.frobenius p hS)).mapCommGrp.obj A) ≅
      (Over.pullback (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS))).mapCommGrp.obj
        ((Over.pullback s).mapCommGrp.obj A) :=
  (Functor.mapCommGrpCompIso (F := Over.pullback (S.frobenius p hS))
      (G := Over.pullback s)).symm.app A ≪≫
    (Functor.mapCommGrpNatIso (frobeniusTwistBaseChangeNatIso S p hS s)).app A ≪≫
    (Functor.mapCommGrpCompIso (F := Over.pullback s)
      (G := Over.pullback (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS)))).app A

/-- The underlying scheme morphism of `(frobeniusTwistBaseChangeCommGrpIso S p hS s A).hom` is
`(A.X.hom.isPullback_frobeniusTwistMap hS s).isoPullback.inv`. -/
@[simp]
theorem frobeniusTwistBaseChangeCommGrpIso_hom_left {T : Scheme.{u}} (s : T ⟶ S)
    (A : CommGrp (Over S)) :
    (frobeniusTwistBaseChangeCommGrpIso S p hS s A).hom.hom.hom.hom.left =
      (A.X.hom.isPullback_frobeniusTwistMap hS s).isoPullback.inv := by
  have h1 : ((frobeniusTwistBaseChangeCommGrpIso S p hS s A).hom.hom.hom.hom :
      (Over.pullback s).obj ((Over.pullback (S.frobenius p hS)).obj A.X) ⟶
        (Over.pullback (T.frobenius p (Scheme.natCast_eq_zero_of_hom s hS))).obj
          ((Over.pullback s).obj A.X)) =
      𝟙 _ ≫ (frobeniusTwistBaseChangeNatIso S p hS s).hom.app A.X ≫ 𝟙 _ := rfl
  rw [Category.id_comp, Category.comp_id] at h1
  exact congrArg (fun k ↦ k.left) h1

/-- Relative Frobenius of commutative group schemes commutes with base change `s : T ⟶ S` via
`frobeniusTwistBaseChangeCommGrpIso`. -/
@[reassoc]
theorem relativeFrobeniusCommGrpHom_baseChange {T : Scheme.{u}} (s : T ⟶ S)
    (A : CommGrp (Over S)) :
    (Over.pullback s).mapCommGrp.map (S.relativeFrobeniusCommGrpHom p hS A) ≫
        (frobeniusTwistBaseChangeCommGrpIso S p hS s A).hom =
      T.relativeFrobeniusCommGrpHom p (Scheme.natCast_eq_zero_of_hom s hS)
        ((Over.pullback s).mapCommGrp.obj A) := by
  apply CommGrp.hom_ext; ext1
  let fS : A.X ⟶ (Over.pullback (S.frobenius p hS)).obj A.X :=
    (S.relativeFrobeniusCommGrpHom p hS A).hom.hom.hom
  have hfS : fS.left = A.X.hom.relativeFrobenius p hS :=
    Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left S p hS A
  have hmap : (((Over.pullback s).mapCommGrp.map
      (S.relativeFrobeniusCommGrpHom p hS A))).hom.hom.hom.left =
      ((Over.pullback s).map fS).left := rfl
  let liftMap : pullback A.X.hom s ⟶ pullback (pullback.snd A.X.hom (S.frobenius p hS)) s :=
    pullback.lift (pullback.fst A.X.hom s ≫ fS.left) (pullback.snd A.X.hom s)
      (by rw [Category.assoc, hfS, Scheme.Hom.relativeFrobenius_snd, pullback.condition])
  have hmap' : (((Over.pullback s).mapCommGrp.map
      (S.relativeFrobeniusCommGrpHom p hS A))).hom.hom.hom.left = liftMap :=
    hmap.trans (Over.pullback_map_left s A.X (k := fS))
  have hlhs : ((Over.pullback s).mapCommGrp.map (S.relativeFrobeniusCommGrpHom p hS A) ≫
      (frobeniusTwistBaseChangeCommGrpIso S p hS s A).hom).hom.hom.hom.left =
      liftMap ≫ (A.X.hom.isPullback_frobeniusTwistMap hS s).isoPullback.inv :=
    (commGrp_comp_left
      ((Over.pullback s).mapCommGrp.map (S.relativeFrobeniusCommGrpHom p hS A))
      (frobeniusTwistBaseChangeCommGrpIso S p hS s A).hom).trans
      (congrArg₂ (· ≫ ·) hmap' (frobeniusTwistBaseChangeCommGrpIso_hom_left S p hS s A))
  have hrhs : (T.relativeFrobeniusCommGrpHom p (Scheme.natCast_eq_zero_of_hom s hS)
      ((Over.pullback s).mapCommGrp.obj A)).hom.hom.hom.left =
      (pullback.snd A.X.hom s).relativeFrobenius p (Scheme.natCast_eq_zero_of_hom s hS) :=
    Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left _ _ _ _
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  apply (A.X.hom.isPullback_frobeniusTwistMap hS s).hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_inv_fst]
    exact (pullback.lift_fst _ _ _).trans
      (by rw [hfS, Scheme.Hom.relativeFrobenius_frobeniusTwistMap])
  · rw [Category.assoc, IsPullback.isoPullback_inv_snd]
    exact (pullback.lift_snd _ _ _).trans (Scheme.Hom.relativeFrobenius_snd _ _ _).symm

/-- Base change of a commutative group scheme preserves `SmoothOfRelativeDimension d`. -/
instance smoothOfRelativeDimension_pullback_mapCommGrp_obj {T : Scheme.{u}} (s : T ⟶ S) (d : ℕ)
    (A : CommGrp (Over S)) [SmoothOfRelativeDimension d A.X.hom] :
    SmoothOfRelativeDimension d ((Over.pullback s).mapCommGrp.obj A).X.hom :=
  inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd A.X.hom s))

/-- **Base-change compatibility of Verschiebung.** For any `s : T ⟶ S` and any commutative group
scheme `A` smooth of relative dimension `1` over `S`, the base change of `V_{A/S}` along `s` agrees
with `V_{A_T / T}` under `frobeniusTwistBaseChangeCommGrpIso`. -/
@[reassoc]
theorem verschiebungCommGrpHom_baseChange {T : Scheme.{u}} (s : T ⟶ S) (A : CommGrp (Over S))
    [SmoothOfRelativeDimension 1 A.X.hom] :
    (frobeniusTwistBaseChangeCommGrpIso S p hS s A).inv ≫
        (Over.pullback s).mapCommGrp.map (verschiebungCommGrpHom S p hS A) =
      verschiebungCommGrpHom T p (Scheme.natCast_eq_zero_of_hom s hS)
        ((Over.pullback s).mapCommGrp.obj A) := by
  refine eq_verschiebungCommGrpHom T p (Scheme.natCast_eq_zero_of_hom s hS)
    ((Over.pullback s).mapCommGrp.obj A) _ ?_
  rw [← relativeFrobeniusCommGrpHom_baseChange S p hS s A, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp, relativeFrobeniusCommGrpHom_verschiebungCommGrpHom,
    Functor.mapCommGrp_map_natCast]

end BaseChange

end Verschiebung

/-! ### 4. Ordinary versus Additive Verschiebung Witnesses over `Spec 𝔽_p` -/

section Witnesses

private noncomputable def pullbackCongrNatIso {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) :
    Over.pullback f₁ ≅ Over.pullback f₂ :=
  NatIso.ofComponents (fun Z ↦ Over.isoMk (pullback.congrHom rfl h) (by subst h; simp))
    (fun g ↦ by subst h; ext1; simp)

private noncomputable def pullbackIdNatIso (S : Scheme.{u}) : Over.pullback (𝟙 S) ≅ 𝟭 (Over S) :=
  NatIso.ofComponents
    (fun Z ↦ Over.isoMk (asIso (pullback.fst Z.hom (𝟙 S))) (by simp [pullback.condition]))
    (fun g ↦ by ext1; simp)

/-- **Untwisting isomorphism over `Spec 𝔽_p`.** Because `(Spec 𝔽_p).frobenius = 𝟙`, the first
projection induces a canonical isomorphism `A^{(p)} ≅ A` in `CommGrp (Over (Spec 𝔽_p))`. -/
noncomputable def frobeniusTwistSpecZModIso (p : ℕ) [Fact p.Prime]
    (A : CommGrp (Over (Spec (.of (ULift.{u} (ZMod p)))))) :
    (Over.pullback ((Spec (.of (ULift.{u} (ZMod p)))).frobenius p
      (Scheme.natCast_spec_eq_zero _))).mapCommGrp.obj A ≅ A :=
  (Functor.mapCommGrpNatIso
    (pullbackCongrNatIso Scheme.frobenius_spec_zmod ≪≫ pullbackIdNatIso _)).app A ≪≫
    Functor.mapCommGrpIdIso.app A

/-- The underlying scheme morphism of `(frobeniusTwistSpecZModIso p A).hom` is the first pullback
projection `A^{(p)} ⟶ A`. -/
@[simp]
theorem frobeniusTwistSpecZModIso_hom_left (p : ℕ) [Fact p.Prime]
    (A : CommGrp (Over (Spec (.of (ULift.{u} (ZMod p)))))) :
    (frobeniusTwistSpecZModIso p A).hom.hom.hom.hom.left =
      pullback.fst A.X.hom
        ((Spec (.of (ULift.{u} (ZMod p)))).frobenius p (Scheme.natCast_spec_eq_zero _)) := by
  let α : (Over.pullback ((Spec (.of (ULift.{u} (ZMod p)))).frobenius p
      (Scheme.natCast_spec_eq_zero _))).obj A.X ⟶ A.X :=
    (pullbackCongrNatIso Scheme.frobenius_spec_zmod ≪≫ pullbackIdNatIso _).hom.app A.X
  have h1 : ((frobeniusTwistSpecZModIso p A).hom.hom.hom.hom :
      (Over.pullback ((Spec (.of (ULift.{u} (ZMod p)))).frobenius p
        (Scheme.natCast_spec_eq_zero _))).obj A.X ⟶ A.X) =
      α ≫ 𝟙 A.X := rfl
  rw [Category.comp_id] at h1
  refine (congrArg (fun k ↦ k.left) h1).trans ?_
  have h2 : α.left = (pullback.congrHom rfl Scheme.frobenius_spec_zmod).hom ≫
      pullback.fst A.X.hom (𝟙 (Spec (.of (ULift.{u} (ZMod p))))) := by
    simp only [α, Iso.trans_hom, NatTrans.comp_app, Over.comp_left, pullbackCongrNatIso,
      pullbackIdNatIso, NatIso.ofComponents_hom_app, Over.isoMk_hom_left, asIso_hom]
  rw [h2, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]

/-- Any group scheme smooth of positive relative dimension over a field has `[Nontrivial]`
underlying scheme. -/
theorem nontrivial_of_smoothOfRelativeDimension_pos {k : Type u} [Field k]
    (G : Grp (Over (Spec (.of k)))) {d : ℕ} (hd : 0 < d) [SmoothOfRelativeDimension d G.X.hom] :
    Nontrivial G.X.left := by
  have _ : Nonempty G.X.left := ⟨η[G.X].left (Classical.arbitrary (Spec (.of k)))⟩
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension G.X.hom (n := d)
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h0 : topologicalKrullDim G.X.left ≤ 0 := by
    rw [topologicalKrullDim_eq_iSup_coheight]
    refine iSup_le fun x ↦ ?_
    have hc : Order.coheight x = 0 :=
      Order.coheight_eq_zero.mpr fun y _ ↦ le_of_eq (Subsingleton.elim y x)
    simp [hc]
  rw [hdim] at h0
  exact absurd (WithBot.coe_le_coe.mp h0) (by simpa using hd.ne')

/-- The additive group scheme `𝔾_{a, R}` is commutative for every commutative ring `R`. -/
instance isCommMonObj_additiveGroupScheme (R : Type u) [CommRing R] :
    IsCommMonObj (TauCeti.AdditiveGroup.groupScheme R).X := by
  rw [TauCeti.AdditiveGroup.groupScheme_def]; infer_instance

/-- The additive group scheme `𝔾_{a, R}` is smooth of relative dimension `1` over `Spec R`. -/
instance smoothOfRelativeDimension_additiveGroupScheme (R : Type u) [CommRing R] :
    SmoothOfRelativeDimension 1 (TauCeti.AdditiveGroup.groupScheme R).X.hom := by
  rw [TauCeti.AdditiveGroup.groupScheme_def,
    TauCeti.morphismProperty_hopfSpec_obj_X_hom_iff R _ (P := @SmoothOfRelativeDimension 1),
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have hmv : Algebra.IsStandardSmoothOfRelativeDimension 1 R
      (MvPolynomial (ULift.{u} (Fin 1)) R) := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (ULift.{u} (Fin 1))
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
    (TauCeti.AdditiveGroup.coordinateAlgEquiv R).symm

private lemma isStandardSmoothOfRelativeDimension_multiplicativeCoordinate (R : Type u)
    [CommRing R] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R
      (MonoidAlgebra R (ULift.{u} (Multiplicative ℤ))) := by
  have hpoly : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
      (MvPolynomial.uniqueAlgEquiv R (Fin 1))
  have hloc : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial R) (LaurentPolynomial R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away Polynomial.X
  have htower : IsScalarTower R (Polynomial R) (LaurentPolynomial R) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq,
        Polynomial.toLaurent_C, ← LaurentPolynomial.C_eq_algebraMap]
  have hlaur : Algebra.IsStandardSmoothOfRelativeDimension 1 R (LaurentPolynomial R) := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans (n := 1) (m := 0)
      R (Polynomial R) (LaurentPolynomial R)
  let e : LaurentPolynomial R ≃ₐ[R] MonoidAlgebra R (ULift.{u} (Multiplicative ℤ)) :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R ℤ).trans
      (MonoidAlgebra.domCongr R R MulEquiv.ulift.symm)
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) e

/-- The multiplicative group scheme `𝔾_{m, R}` is smooth of relative dimension `1` over
`Spec R`. -/
instance smoothOfRelativeDimension_multiplicativeGroupScheme (R : Type u) [CommRing R] :
    SmoothOfRelativeDimension 1
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X.hom := by
  change SmoothOfRelativeDimension 1
    (TauCeti.DiagonalizableGroup.groupScheme R
      TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup).X.hom
  rw [TauCeti.DiagonalizableGroup.groupScheme_def,
    TauCeti.morphismProperty_hopfSpec_obj_X_hom_iff R _ (P := @SmoothOfRelativeDimension 1),
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact isStandardSmoothOfRelativeDimension_multiplicativeCoordinate R

/-- The additive group scheme `𝔾_{a, ℤ/pℤ}` promoted to `CommGrp (Over (Spec (ℤ/pℤ)))`. -/
@[expose]
noncomputable def additiveCommGrpSpecZMod (p : ℕ) :
    CommGrp (Over (Spec (.of (ULift.{u} (ZMod p))))) :=
  { X := (TauCeti.AdditiveGroup.groupScheme (ULift.{u} (ZMod p))).X }

/-- Explicit definition of `additiveCommGrpSpecZMod p`. -/
theorem additiveCommGrpSpecZMod_def (p : ℕ) :
    additiveCommGrpSpecZMod.{u} p =
      { X := (TauCeti.AdditiveGroup.groupScheme (ULift.{u} (ZMod p))).X } := rfl

/-- The underlying `Over`-scheme of `additiveCommGrpSpecZMod p` is that of
`TauCeti.AdditiveGroup.groupScheme (ULift.{u} (ZMod p))`. -/
@[simp]
theorem additiveCommGrpSpecZMod_X (p : ℕ) :
    (additiveCommGrpSpecZMod.{u} p).X =
      (TauCeti.AdditiveGroup.groupScheme (ULift.{u} (ZMod p))).X := rfl

/-- `𝔾_{a, ℤ/pℤ}` is smooth of relative dimension `1` over `Spec (ℤ/pℤ)`. -/
instance smoothOfRelativeDimension_additiveCommGrpSpecZMod (p : ℕ) :
    SmoothOfRelativeDimension 1 (additiveCommGrpSpecZMod.{u} p).X.hom :=
  smoothOfRelativeDimension_additiveGroupScheme (ULift.{u} (ZMod p))

/-- `𝔾_{a, 𝔽_p}` has `[Nontrivial]` underlying scheme. -/
instance nontrivial_additiveCommGrpSpecZMod (p : ℕ) [Fact p.Prime] :
    Nontrivial (additiveCommGrpSpecZMod.{u} p).X.left :=
  nontrivial_of_smoothOfRelativeDimension_pos
    (TauCeti.AdditiveGroup.groupScheme (ULift.{u} (ZMod p))) Nat.one_pos

/-- **Multiplication by `p` vanishes on `𝔾_{a, 𝔽_p}`:** `[p]_{𝔾_a} = 0` in
`End (additiveCommGrpSpecZMod p)`. -/
@[simp]
theorem natCast_end_additiveCommGrpSpecZMod (p : ℕ) [Fact p.Prime] :
    (p : End (additiveCommGrpSpecZMod.{u} p)).asHom = 0 := by
  let R := ULift.{u} (ZMod p)
  let H := SymmetricAlgebra R R
  have _ : CharP H p := charP_of_injective_algebraMap
    (Bialgebra.algebraMap_injective (R := R) H) p
  let u := TauCeti.AdditiveGroup.groupSchemePointMulEquiv (R := R) H
    (WithConv.toConv (AlgHom.id R H))
  have hu_pow : u ^ p = 1 := by
    apply (TauCeti.AdditiveGroup.schemePointsMulEquiv (R := R) H).injective
    apply Multiplicative.toAdd.injective
    rw [map_pow, map_one, toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero H p, zero_mul]
  have _ : IsIso ((Over.forget _).map u) := by
    change IsIso u.left
    rw [TauCeti.AdditiveGroup.groupSchemePointMulEquiv_apply_left]
    change IsIso (Spec.map (CommRingCat.ofHom (AlgHom.id R H).toRingHom) ≫ eqToHom _)
    have hid : CommRingCat.ofHom (AlgHom.id R H).toRingHom = 𝟙 (CommRingCat.of H) := rfl
    rw [hid, Spec.map_id]; infer_instance
  have _ : IsIso u := isIso_of_reflects_iso u (Over.forget _)
  apply CommGrp.hom_ext
  rw [CommGrp.natCast_hom_hom_hom, CommGrp.zero_hom_hom_hom]
  change 𝟙 (TauCeti.AdditiveGroup.groupScheme R).X ^ p = 1
  rw [← cancel_epi u, MonObj.comp_pow, Category.comp_id, hu_pow, MonObj.comp_one]

/-- **Additive Verschiebung witness:** `V_{𝔾_a / 𝔽_p} = 0` vanishes identically. -/
@[simp]
theorem verschiebungCommGrpHom_additiveCommGrpSpecZMod (p : ℕ) [Fact p.Prime] :
    verschiebungCommGrpHom (Spec (.of (ULift.{u} (ZMod p)))) p
      (Scheme.natCast_spec_eq_zero _) (additiveCommGrpSpecZMod.{u} p) = 0 := by
  symm
  refine eq_verschiebungCommGrpHom _ p _ (additiveCommGrpSpecZMod.{u} p) 0 ?_
  rw [Limits.comp_zero, natCast_end_additiveCommGrpSpecZMod]

/-- Meanwhile, the Frobenius kernel `𝔾_{a, 𝔽_p}[F]` has constant rank `p` at every point of
`Spec 𝔽_p`. -/
@[simp]
theorem finrank_frobeniusKernel_additiveCommGrpSpecZMod (p : ℕ) [Fact p.Prime]
    (s : Spec (.of (ULift.{u} (ZMod p)))) :
    (frobeniusKernel (Spec (.of (ULift.{u} (ZMod p)))) p (Scheme.natCast_spec_eq_zero _)
      ((CommGrp.forget₂Grp _).obj (additiveCommGrpSpecZMod.{u} p))).X.hom.finrank s = p := by
  have _ : SmoothOfRelativeDimension 1
      (((CommGrp.forget₂Grp _).obj (additiveCommGrpSpecZMod.{u} p)).X.hom) :=
    smoothOfRelativeDimension_additiveCommGrpSpecZMod p
  simpa using congrFun (finrank_frobeniusKernel_hom (Spec (.of (ULift.{u} (ZMod p)))) p
    (Scheme.natCast_spec_eq_zero _) 1
    ((CommGrp.forget₂Grp _).obj (additiveCommGrpSpecZMod.{u} p))) s

/-- The multiplicative group scheme `𝔾_{m, ℤ/pℤ}` promoted to `CommGrp (Over (Spec (ℤ/pℤ)))`. -/
@[expose]
noncomputable def multiplicativeCommGrpSpecZMod (p : ℕ) :
    CommGrp (Over (Spec (.of (ULift.{u} (ZMod p))))) :=
  { X := (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme (ULift.{u} (ZMod p))).X }

/-- Explicit definition of `multiplicativeCommGrpSpecZMod p`. -/
theorem multiplicativeCommGrpSpecZMod_def (p : ℕ) :
    multiplicativeCommGrpSpecZMod.{u} p =
      { X := (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme (ULift.{u} (ZMod p))).X } := rfl

/-- The underlying `Over`-scheme of `multiplicativeCommGrpSpecZMod p` is that of
`TauCeti.DiagonalizableGroup.multiplicativeGroupScheme (ULift.{u} (ZMod p))`. -/
@[simp]
theorem multiplicativeCommGrpSpecZMod_X (p : ℕ) :
    (multiplicativeCommGrpSpecZMod.{u} p).X =
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme (ULift.{u} (ZMod p))).X := rfl

/-- `𝔾_{m, ℤ/pℤ}` is smooth of relative dimension `1` over `Spec (ℤ/pℤ)`. -/
instance smoothOfRelativeDimension_multiplicativeCommGrpSpecZMod (p : ℕ) :
    SmoothOfRelativeDimension 1 (multiplicativeCommGrpSpecZMod.{u} p).X.hom :=
  smoothOfRelativeDimension_multiplicativeGroupScheme (ULift.{u} (ZMod p))

/-- `𝔾_{m, 𝔽_p}` has `[Nontrivial]` underlying scheme. -/
instance nontrivial_multiplicativeCommGrpSpecZMod (p : ℕ) [Fact p.Prime] :
    Nontrivial (multiplicativeCommGrpSpecZMod.{u} p).X.left :=
  nontrivial_of_smoothOfRelativeDimension_pos
    (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme (ULift.{u} (ZMod p))) Nat.one_pos

/-- On `𝔾_{m, 𝔽_p}`, relative Frobenius followed by the untwisting isomorphism `θ_{𝔾_m}` is
multiplication by `p`. -/
theorem relativeFrobenius_comp_frobeniusTwistSpecZModIso_multiplicative (p : ℕ) [Fact p.Prime] :
    (Spec (.of (ULift.{u} (ZMod p)))).relativeFrobeniusCommGrpHom p
        (Scheme.natCast_spec_eq_zero _) (multiplicativeCommGrpSpecZMod.{u} p) ≫
      (frobeniusTwistSpecZModIso p (multiplicativeCommGrpSpecZMod.{u} p)).hom =
      (p : End (multiplicativeCommGrpSpecZMod.{u} p)).asHom := by
  let R := ULift.{u} (ZMod p)
  let G_char := TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup.{u}
  let H := MonoidAlgebra R G_char
  let M := multiplicativeCommGrpSpecZMod.{u} p
  have _ : CharP H p := charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := R) H) p
  let φ : H →ₐ[R] H :=
    { frobenius H p with
      commutes' r := by
        have hr : r ^ p = r := by ext; exact ZMod.pow_card r.down
        change frobenius H p (algebraMap R H r) = algebraMap R H r
        rw [frobenius_def, ← map_pow, hr] }
  let u₀ := (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := H) G_char).symm
    (WithConv.toConv (AlgHom.id R H))
  have _ : (Spec.map (CommRingCat.ofHom φ.toRingHom)).IsOver (Spec (.of R)) := by
    rw [AlgHom.toRingHom_eq_coe, ← coe_specOverHomEquivAlgHom_symm_apply (R := R) φ]
    exact ((specOverHomEquivAlgHom (R := R) (A := H) (B := H)).symm φ).2
  have hu_val := TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_mapValue
    (R := R) (A := H) (B := H) φ u₀
  have hu_eq : (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (.of R)) ≫ u₀ = u₀ ^ p := by
    apply (TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
      (R := R) (A := H)).injective
    rw [hu_val, map_pow]; ext; simp [φ, frobenius_def]
  have hu_left : (u₀.left : Spec (.of H) ⟶
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme R).X.left) =
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R G_char).symm := by
    rw [TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_symm_apply_left]
    have hid : CommRingCat.ofHom (AlgHom.id R H).toRingHom = 𝟙 (CommRingCat.of H) := rfl
    change Spec.map (CommRingCat.ofHom (AlgHom.id R H).toRingHom) ≫ _ = _
    rw [hid, Spec.map_id, Category.id_comp]
  apply CommGrp.hom_ext; ext1
  have hlhs := (commGrp_comp_left
    ((Spec (.of R)).relativeFrobeniusCommGrpHom p (Scheme.natCast_spec_eq_zero _) M)
    (frobeniusTwistSpecZModIso p M).hom).trans <|
    (congrArg₂ (· ≫ ·) (Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left _ _ _ M)
      (frobeniusTwistSpecZModIso_hom_left p M)).trans
      (Scheme.Hom.relativeFrobenius_fst M.X.hom p _)
  rw [hlhs]
  let u : (Spec (.of H)).asOver (Spec (.of R)) ⟶ M.X := u₀
  let uLeft : Spec (.of H) ⟶ M.X.left := u.left
  have _ : IsIso uLeft := by
    have h1 : uLeft = eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R G_char).symm :=
      hu_left
    rw [h1]
    exact inferInstanceAs
      (IsIso (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left R G_char).symm).hom)
  apply (cancel_epi uLeft).mp
  have hM : (p : Γ(M.X.left, ⊤)) = 0 :=
    Scheme.natCast_eq_zero_of_hom M.X.hom (Scheme.natCast_spec_eq_zero _)
  have hH : (p : Γ(Spec (.of H), ⊤)) = 0 := Scheme.natCast_spec_eq_zero (.of H)
  have h_frob : uLeft ≫ M.X.left.frobenius p hM =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ uLeft := by
    refine (Scheme.frobenius_naturality hH hM uLeft).symm.trans (congrArg (· ≫ uLeft) ?_)
    have h1 := (Scheme.Spec_map_iterateFrobenius (p := p) H 1).symm
    rw [Scheme.iterateFrobenius_one] at h1; rw [h1]
    have hφ : _root_.iterateFrobenius H p 1 = φ.toRingHom :=
      RingHom.ext fun x ↦ by simp [φ, _root_.iterateFrobenius_one]
    rw [hφ]
  have h_pow : uLeft ≫ (p : End M).asHom.hom.hom.hom.left =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ uLeft := by
    have h2 : u ≫ (p : End M).asHom.hom.hom.hom =
        (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (.of R)) ≫ u := by
      rw [CommGrp.natCast_hom_hom_hom, MonObj.comp_pow, Category.comp_id]; exact hu_eq.symm
    exact congrArg (fun k ↦ k.left) h2
  exact h_frob.trans h_pow.symm

/-- **Ordinary Verschiebung witness:** `V_{𝔾_m / 𝔽_p} = θ_{𝔾_m}` equals the untwisting
isomorphism on `𝔾_{m, 𝔽_p}`. -/
@[simp]
theorem verschiebungCommGrpHom_multiplicativeCommGrpSpecZMod (p : ℕ) [Fact p.Prime] :
    verschiebungCommGrpHom (Spec (.of (ULift.{u} (ZMod p)))) p
      (Scheme.natCast_spec_eq_zero _) (multiplicativeCommGrpSpecZMod.{u} p) =
      (frobeniusTwistSpecZModIso p (multiplicativeCommGrpSpecZMod.{u} p)).hom := by
  symm
  exact eq_verschiebungCommGrpHom _ p _ (multiplicativeCommGrpSpecZMod.{u} p) _
    (relativeFrobenius_comp_frobeniusTwistSpecZModIso_multiplicative p)

/-- On `𝔾_{m, 𝔽_p}`, the Verschiebung homomorphism `V_{𝔾_m / 𝔽_p}` is an isomorphism of
commutative group schemes. -/
instance isIso_verschiebungCommGrpHom_multiplicativeCommGrpSpecZMod (p : ℕ) [Fact p.Prime] :
    IsIso (verschiebungCommGrpHom (Spec (.of (ULift.{u} (ZMod p)))) p
      (Scheme.natCast_spec_eq_zero _) (multiplicativeCommGrpSpecZMod.{u} p)) := by
  rw [verschiebungCommGrpHom_multiplicativeCommGrpSpecZMod]; infer_instance

/-- On `𝔾_{m, 𝔽_p}`, `V_{𝔾_m / 𝔽_p}` is an isogeny of constant degree `1`. -/
theorem isogenyOfDegree_verschiebungCommGrpHom_multiplicativeCommGrpSpecZMod (p : ℕ)
    [Fact p.Prime] :
    IsogenyOfDegree (verschiebungCommGrpHom (Spec (.of (ULift.{u} (ZMod p)))) p
      (Scheme.natCast_spec_eq_zero _) (multiplicativeCommGrpSpecZMod.{u} p)).hom 1 :=
  isogenyOfDegree_one_of_isIso

/-- On `𝔾_{m, 𝔽_p}`, the Verschiebung homomorphism is nonzero (`V_{𝔾_m / 𝔽_p} ≠ 0`). -/
theorem verschiebungCommGrpHom_multiplicativeCommGrpSpecZMod_ne_zero (p : ℕ) [Fact p.Prime] :
    verschiebungCommGrpHom (Spec (.of (ULift.{u} (ZMod p)))) p
      (Scheme.natCast_spec_eq_zero _) (multiplicativeCommGrpSpecZMod.{u} p) ≠ 0 := by
  intro h0
  let M := multiplicativeCommGrpSpecZMod.{u} p
  let v := verschiebungCommGrpHom (Spec (.of (ULift.{u} (ZMod p)))) p
    (Scheme.natCast_spec_eq_zero _) M
  have _ : IsIso v.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map v.hom.hom.hom))
  have hsurj : Function.Surjective v.hom.hom.hom.left.base :=
    (TopCat.homeoOfIso (asIso v.hom.hom.hom.left.base)).surjective
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M.X.left
  obtain ⟨x', rfl⟩ := hsurj x
  obtain ⟨y', rfl⟩ := hsurj y
  have hv0 : v.hom.hom.hom = (0 : _ ⟶ M).hom.hom.hom := congrArg (fun k ↦ k.hom.hom.hom) h0
  rw [CommGrp.zero_hom_hom_hom, Hom.one_def] at hv0
  have hleft := congrArg (fun k ↦ k.left) hv0
  have _ : Subsingleton (𝟙_ (Over (Spec (.of (ULift.{u} (ZMod p)))))).left :=
    inferInstanceAs (Subsingleton (Spec (.of (ULift.{u} (ZMod p)))))
  have hx_eq_y : v.hom.hom.hom.left x' = v.hom.hom.hom.left y' := by
    rw [hleft, Over.comp_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact congrArg (η[M.X].left ·) (Subsingleton.elim _ _)
  exact hxy hx_eq_y

end Witnesses

end TauCeti.GroupScheme
