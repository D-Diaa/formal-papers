module

public import PaperLib.AlgebraicGeometry.AbelianVariety.IsogenyDegree
public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Tower

import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Iterated

/-!
# Kernels, Torsion Group Schemes, and Point Tate Modules of Abelian Varieties

This module develops the scheme-theoretic kernel and `n`-torsion API for abelian varieties over an
arbitrary field `K`, proves the functor-of-points, base-change, and Chinese remainder coprime
splitting theorems for torsion group schemes, and constructs functorial `p`-adic Tate modules on
`Z`-valued point groups together with the induced endomorphism ring representation.

## Main definitions

* `PaperLib.AlgebraicGeometry.AbelianVariety.ker`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.kerι`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.kerPointsMulEquiv`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.kerBaseChangeIso`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.finiteFlatKernel`:
  the commutative kernel group scheme `ker f` of a homomorphism `f : A ⟶ B`, its closed-immersion
  inclusion into `A`, its point-group representation, its base-change comparison, and its finite
  locally free packaging of constant rank `degree f` when `f` is an isogeny.
* `PaperLib.AlgebraicGeometry.AbelianVariety.torsion`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.torsionι`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.torsionPointsMulEquiv`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.torsionMap`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.torsionInclusion`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.torsionMulBy`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.torsionTower`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.torsionBaseChangeIso`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.torsionCoprimeIso`:
  the `n`-torsion group scheme `A[n] = ker([n]_A)`, level transitions, prime-power torsion tower,
  base-change comparison, and Chinese remainder splitting `A[m] ×_K A[n] ≅ A[m * n]` for coprime
  integers `m, n`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.PointGroup`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.pointTateModule`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.pointTateModuleMapAddHom`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.pointTateModuleMap`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.End.pointTateModuleRingHom`:
  the additive group `A(Z)` of `Z`-valued points, its functorial inverse-limit Tate module
  `T_p(A, Z)` for `p : ℕ`, and for prime `p` its `ℤ_[p]`-linear functoriality and endomorphism
  ring homomorphism `End A →+* Module.End ℤ_[p] T_p(A, Z)`.

## Main results

* `PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.finrank_finiteFlatKernel`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_locallyQuasiFinite_ker_and_dim_eq`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_isFinite_ker_and_dim_eq`:
  constant rank `degree f` for the finite locally free kernel of an isogeny and the Zariski main
  theorem kernel criteria for isogenies.
* `PaperLib.AlgebraicGeometry.AbelianVariety.torsion_eq_ker_mulBy`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.torsionBaseChangeIso_hom_torsionι`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.torsionCoprimeIso_hom_torsionι`:
  identification `A[n] = ker([n]_A)`, compatibility of torsion base change with inclusions, and the
  Chinese remainder coprime torsion splitting `A[m] ×_K A[n] ≅ A[m * n]`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.pointTateModuleMap_comp` and
  `PaperLib.AlgebraicGeometry.AbelianVariety.pointTateModuleMap_mulBy`:
  functoriality and `[n]`-action on `p`-adic point Tate modules.
* Domain-authentic elliptic-curve witness over `ℚ`:
  `PaperLib.AlgebraicGeometry.AbelianVariety.exists_rat_elliptic_torsion_rank_and_coprime_splitting`
  on the elliptic curve `Y^2 = X^3 - X`.

## References

* J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman,
  eds.), Springer, 1986, pp. 103–150, doi:10.1007/978-1-4613-8655-1_5.
* S. Lang, *Abelian Varieties*, Springer, 1983, doi:10.1007/978-1-4419-8534-7.
* F. Oort, *Commutative Group Schemes*, Lecture Notes in Mathematics 15, Springer, 1966,
  doi:10.1007/bfb0097479.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Graduate Texts in Mathematics 66,
  Springer, 1979, doi:10.1007/978-1-4612-6217-6.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom
open scoped PaperLib.AlgebraicGeometry.AbelianVariety.Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

/-! ### Kernel group schemes of abelian-variety homomorphisms -/

section KernelGroupScheme

variable {A B C : AbelianVariety K}

/-- The **kernel group scheme** `ker f` of a homomorphism `f : A ⟶ B` of abelian varieties over
`K`: the categorical kernel of `Hom.toGrpHom f` in `Grp (Over (Spec K))`. -/
def ker (f : A ⟶ B) : Grp (Over (Spec (.of K))) :=
  kernel (Hom.toGrpHom f)

/-- Unfolded formula for `ker f` as the categorical kernel of `Hom.toGrpHom f`. -/
theorem ker_def (f : A ⟶ B) : ker f = kernel (Hom.toGrpHom f) := by rw [ker]

/-- The canonical inclusion `(ker f).X ⟶ A.toOver` of `ker f` into `A` over `Spec K`. -/
def kerι (f : A ⟶ B) : (ker f).X ⟶ A.toOver :=
  (kernel.ι (Hom.toGrpHom f)).hom.hom

/-- Unfolded formula for `kerι f` via `kernel.ι (Hom.toGrpHom f)`. -/
theorem kerι_def (f : A ⟶ B) :
    kerι f = eqToHom (congrArg Grp.X (ker_def f)) ≫ (kernel.ι (Hom.toGrpHom f)).hom.hom := by
  unfold ker kerι; simp

/-- The kernel inclusion `kerι f` is a group-object homomorphism over `Spec K`. -/
instance isMonHom_kerι (f : A ⟶ B) : IsMonHom (kerι f) :=
  (kernel.ι (Hom.toGrpHom f)).hom.isMonHom_hom

/-- The kernel inclusion `kerι f` is a monomorphism in `Over (Spec K)`. -/
instance mono_kerι (f : A ⟶ B) : Mono (kerι f) :=
  TauCeti.GroupScheme.mono_kernel_ι_hom (Hom.toGrpHom f)

/-- The kernel group scheme `ker f` of any homomorphism `f : A ⟶ B` is commutative. -/
instance isCommMonObj_ker (f : A ⟶ B) : IsCommMonObj (ker f).X := by
  have : IsCommMonObj (Grp.mk A.toOver).X := inferInstanceAs (IsCommMonObj A.toOver)
  exact TauCeti.GroupScheme.isCommMonObj_kernel (Hom.toGrpHom f)

/-- Composing `kerι f` with `Hom.toOverHom f` yields the unit morphism `1`. -/
@[reassoc (attr := simp)]
theorem kerι_comp_toOverHom (f : A ⟶ B) : kerι f ≫ Hom.toOverHom f = 1 := by
  unfold ker kerι
  rw [← Hom.toGrpHom_hom_hom]
  exact TauCeti.GroupScheme.kernel_ι_comp_hom (Hom.toGrpHom f)

/-- On underlying schemes, `ker f` is the fibre of `Hom.toSchemeHom f` over `B.zeroSection`. -/
theorem isPullback_kerι_left (f : A ⟶ B) :
    IsPullback (kerι f).left (ker f).X.hom (Hom.toSchemeHom f) B.zeroSection := by
  unfold ker kerι
  rw [← Hom.toGrpHom_hom_hom_left]
  exact TauCeti.GroupScheme.isPullback_kernel_left (Hom.toGrpHom f)

/-- Composing `(kerι f).left` with `Hom.toSchemeHom f` factors through `B.zeroSection`. -/
@[reassoc (attr := simp)]
theorem kerι_left_comp_toSchemeHom (f : A ⟶ B) :
    (kerι f).left ≫ Hom.toSchemeHom f = (ker f).X.hom ≫ B.zeroSection :=
  (isPullback_kerι_left f).w

/-- The underlying scheme morphism `(kerι f).left : (ker f).X.left ⟶ A.toScheme` is a closed
immersion, being the pullback of the closed immersion `B.zeroSection` along `f`. -/
instance isClosedImmersion_kerι_left (f : A ⟶ B) : IsClosedImmersion (kerι f).left :=
  MorphismProperty.of_isPullback (isPullback_kerι_left f).flip
    (isClosedImmersion_of_comp_eq_id B.toOver.hom B.zeroSection B.zeroSection_comp_toOver_hom)

/-- The structure morphism `(ker f).X.hom : (ker f).X.left ⟶ Spec K` of `ker f` is proper. -/
instance isProper_ker_hom (f : A ⟶ B) : IsProper (ker f).X.hom :=
  inferInstanceAs (IsProper (kernel (Hom.toGrpHom f)).X.hom)

/-- The structure morphism `(ker f).X.hom` of `ker f` is locally of finite presentation. -/
instance locallyOfFinitePresentation_ker_hom (f : A ⟶ B) :
    LocallyOfFinitePresentation (ker f).X.hom := by
  have : LocallyOfFinitePresentation (Hom.toGrpHom f).hom.hom.left := by
    rw [Hom.toGrpHom_hom_hom_left]; infer_instance
  exact TauCeti.GroupScheme.locallyOfFinitePresentation_kernel_hom (Hom.toGrpHom f)

/-- Two `Z`-valued points of `ker f` are equal if their compositions with `kerι f` agree. -/
theorem ker_hom_ext {f : A ⟶ B} {Z : Over (Spec (.of K))} {y₁ y₂ : Z ⟶ (ker f).X}
    (h : y₁ ≫ kerι f = y₂ ≫ kerι f) : y₁ = y₂ :=
  (cancel_mono (kerι f)).mp h

/-- **Functor of points of `ker f`.** Composition with `kerι f` identifies the `Z`-valued points of
`ker f` multiplicatively with the kernel of `f_* : (Z ⟶ A.toOver) →* (Z ⟶ B.toOver)`. -/
def kerPointsMulEquiv (f : A ⟶ B) (Z : Over (Spec (.of K))) :
    (Z ⟶ (ker f).X) ≃* (IsMonHom.monoidHom (Hom.toOverHom f) Z).ker :=
  (TauCeti.GroupScheme.kernelPointsMulEquiv (Hom.toGrpHom f) Z).trans <|
    MulEquiv.subgroupCongr <| congrArg MonoidHom.ker <|
      MonoidHom.ext fun x ↦ congrArg (x ≫ ·) (Hom.toGrpHom_hom_hom f)

@[simp, grind =]
theorem coe_kerPointsMulEquiv_apply (f : A ⟶ B) (Z : Over (Spec (.of K)))
    (y : Z ⟶ (ker f).X) :
    (kerPointsMulEquiv f Z y : Z ⟶ A.toOver) = y ≫ kerι f := by
  unfold ker kerι kerPointsMulEquiv
  exact TauCeti.GroupScheme.coe_kernelPointsMulEquiv_apply (Hom.toGrpHom f) Z y

@[simp, grind =]
theorem kerPointsMulEquiv_symm_apply_kerι (f : A ⟶ B) (Z : Over (Spec (.of K)))
    (x : (IsMonHom.monoidHom (Hom.toOverHom f) Z).ker) :
    (kerPointsMulEquiv f Z).symm x ≫ kerι f = x := by
  rw [← coe_kerPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- **Base-change comparison for `ker f`.** Formation of the kernel group scheme commutes up to
canonical isomorphism in `Grp (Over (Spec L))` with any field extension `K → L`. -/
def kerBaseChangeIso (f : A ⟶ B) (L : Type u) [Field L] [Algebra K L] :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapGrp.obj (ker f) ≅
      ker (Hom.baseChange f L) := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let : GrpObj ((Over.pullback s).obj A.toOver) := Functor.grpObjObj
  let : GrpObj ((Over.pullback s).obj B.toOver) := Functor.grpObjObj
  have : IsMonHom (eqToIso (baseChange_toOver A L).symm).hom :=
    isMonHom_eqToHom_baseChange_toOver_symm A L
  have : IsMonHom (eqToIso (baseChange_toOver B L).symm).hom :=
    isMonHom_eqToHom_baseChange_toOver_symm B L
  let eA : (Over.pullback s).mapGrp.obj (Grp.mk A.toOver) ≅ Grp.mk (A.baseChange L).toOver :=
    Grp.mkIso' (eqToIso (baseChange_toOver A L).symm)
  let eB : (Over.pullback s).mapGrp.obj (Grp.mk B.toOver) ≅ Grp.mk (B.baseChange L).toOver :=
    Grp.mkIso' (eqToIso (baseChange_toOver B L).symm)
  have hw : (Over.pullback s).mapGrp.map (Hom.toGrpHom f) ≫ eB.hom =
      eA.hom ≫ Hom.toGrpHom (Hom.baseChange f L) := by
    apply Grp.hom_ext
    simp only [Grp.comp_hom_hom, Functor.mapGrp_map_hom_hom, Hom.toGrpHom_hom_hom,
      Hom.toOverHom_baseChange, eA, eB]
    change _ ≫ eqToHom (baseChange_toOver B L).symm =
      eqToHom (baseChange_toOver A L).symm ≫ _
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hw_inv : Hom.toGrpHom (Hom.baseChange f L) ≫ eB.inv =
      eA.inv ≫ (Over.pullback s).mapGrp.map (Hom.toGrpHom f) := by
    rw [← cancel_mono eB.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hw, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let fwd := kernel.map ((Over.pullback s).mapGrp.map (Hom.toGrpHom f))
    (Hom.toGrpHom (Hom.baseChange f L)) eA.hom eB.hom hw
  let bwd := kernel.map (Hom.toGrpHom (Hom.baseChange f L))
    ((Over.pullback s).mapGrp.map (Hom.toGrpHom f)) eA.inv eB.inv hw_inv
  have hfb : fwd ≫ bwd = 𝟙 _ := by
    apply equalizer.hom_ext
    rw [Category.assoc, kernel.lift_ι, ← Category.assoc, kernel.lift_ι, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  have hbf : bwd ≫ fwd = 𝟙 _ := by
    apply equalizer.hom_ext
    rw [Category.assoc, kernel.lift_ι, ← Category.assoc, kernel.lift_ι, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  exact TauCeti.GroupScheme.kernelBaseChangeIso s (Hom.toGrpHom f) ≪≫
    { hom := fwd, inv := bwd, hom_inv_id := hfb, inv_hom_id := hbf }

@[reassoc (attr := simp)]
theorem kerBaseChangeIso_hom_comp_kerι (f : A ⟶ B) (L : Type u) [Field L] [Algebra K L] :
    (kerBaseChangeIso f L).hom.hom.hom ≫ kerι (Hom.baseChange f L) =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map (kerι f) ≫
        eqToHom (baseChange_toOver A L).symm := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let : GrpObj ((Over.pullback s).obj A.toOver) := Functor.grpObjObj
  let : GrpObj ((Over.pullback s).obj B.toOver) := Functor.grpObjObj
  have : IsMonHom (eqToIso (baseChange_toOver A L).symm).hom :=
    isMonHom_eqToHom_baseChange_toOver_symm A L
  have : IsMonHom (eqToIso (baseChange_toOver B L).symm).hom :=
    isMonHom_eqToHom_baseChange_toOver_symm B L
  let eA : (Over.pullback s).mapGrp.obj (Grp.mk A.toOver) ≅ Grp.mk (A.baseChange L).toOver :=
    Grp.mkIso' (eqToIso (baseChange_toOver A L).symm)
  let eB : (Over.pullback s).mapGrp.obj (Grp.mk B.toOver) ≅ Grp.mk (B.baseChange L).toOver :=
    Grp.mkIso' (eqToIso (baseChange_toOver B L).symm)
  have hw : (Over.pullback s).mapGrp.map (Hom.toGrpHom f) ≫ eB.hom =
      eA.hom ≫ Hom.toGrpHom (Hom.baseChange f L) := by
    apply Grp.hom_ext
    simp only [Grp.comp_hom_hom, Functor.mapGrp_map_hom_hom, Hom.toGrpHom_hom_hom,
      Hom.toOverHom_baseChange, eA, eB]
    change _ ≫ eqToHom (baseChange_toOver B L).symm =
      eqToHom (baseChange_toOver A L).symm ≫ _
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h2 : ((TauCeti.GroupScheme.kernelBaseChangeIso s (Hom.toGrpHom f)).hom ≫
      kernel.map ((Over.pullback s).mapGrp.map (Hom.toGrpHom f))
        (Hom.toGrpHom (Hom.baseChange f L)) eA.hom eB.hom hw) ≫
      kernel.ι (Hom.toGrpHom (Hom.baseChange f L)) =
      (Over.pullback s).mapGrp.map (kernel.ι (Hom.toGrpHom f)) ≫ eA.hom := by
    rw [Category.assoc, kernel.lift_ι, ← Category.assoc,
      TauCeti.GroupScheme.kernelBaseChangeIso_hom_comp_ι]
  have h4 := congrArg (fun g ↦ g.hom.hom) h2
  simp only [Grp.comp_hom_hom, Functor.mapGrp_map_hom_hom] at h4
  exact h4

/-- **Finite locally free kernel of an isogeny.** When `f : A ⟶ B` is an isogeny, `ker f` is
packaged as a `FiniteFlatCommGroupScheme (Spec K)` of constant rank `degree f`. -/
def IsIsogeny.finiteFlatKernel {f : A ⟶ B} (hf : IsIsogeny f) :
    FiniteFlatCommGroupScheme (Spec (.of K)) :=
  have : IsCommMonObj (Grp.mk A.toOver).X := inferInstanceAs (IsCommMonObj A.toOver)
  have : IsFinite (Hom.toGrpHom f).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hf).isFinite
  have : Flat (Hom.toGrpHom f).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hf).flat
  have : LocallyOfFinitePresentation (Hom.toGrpHom f).hom.hom.left := by
    rw [Hom.toGrpHom_hom_hom_left]; infer_instance
  FiniteFlatCommGroupScheme.ofKernel (Hom.toGrpHom f)

/-- Unfolded formula for `IsIsogeny.finiteFlatKernel`. -/
theorem IsIsogeny.finiteFlatKernel_def {f : A ⟶ B} (hf : IsIsogeny f) :
    IsIsogeny.finiteFlatKernel hf =
      @FiniteFlatCommGroupScheme.ofKernel _ _ _ (Hom.toGrpHom f)
        (inferInstanceAs (IsCommMonObj A.toOver))
        (IsIsogeny.groupSchemeIsIsogeny hf).isFinite
        (IsIsogeny.groupSchemeIsIsogeny hf).flat
        (by rw [Hom.toGrpHom_hom_hom_left]; infer_instance) := by
  rw [IsIsogeny.finiteFlatKernel]

@[simp]
theorem IsIsogeny.finiteFlatKernel_carrier {f : A ⟶ B} (hf : IsIsogeny f) :
    (IsIsogeny.finiteFlatKernel hf).carrier = (ker f).X.left := by
  rw [IsIsogeny.finiteFlatKernel_def, FiniteFlatCommGroupScheme.ofKernel_carrier, ker_def]

@[simp]
theorem IsIsogeny.finiteFlatKernel_toOver {f : A ⟶ B} (hf : IsIsogeny f) :
    (IsIsogeny.finiteFlatKernel hf).toOver = (ker f).X := by
  rw [IsIsogeny.finiteFlatKernel_def, FiniteFlatCommGroupScheme.ofKernel_toOver, ker_def]

@[simp]
theorem IsIsogeny.grpMk_finiteFlatKernel {f : A ⟶ B} (hf : IsIsogeny f) :
    Grp.mk (IsIsogeny.finiteFlatKernel hf).toOver = ker f := by
  rw [IsIsogeny.finiteFlatKernel_def, FiniteFlatCommGroupScheme.grpMk_ofKernel, ker_def]

@[simp]
theorem IsIsogeny.finrank_finiteFlatKernel {f : A ⟶ B} (hf : IsIsogeny f)
    (s : Spec (.of K)) :
    (IsIsogeny.finiteFlatKernel hf).structureMap.finrank s = degree f := by
  have h1 : (IsIsogeny.finiteFlatKernel hf).toOver.hom.finrank s =
      TauCeti.GroupScheme.degree (Hom.toGrpHom f) s := by
    rw [IsIsogeny.finiteFlatKernel_toOver hf, ker_def, TauCeti.GroupScheme.degree_apply]
  exact h1.trans (groupScheme_degree_eq_degree f s)

/-- **Zariski's main theorem criterion for isogenies via `ker f`.** A homomorphism `f : A ⟶ B` of
abelian varieties is an isogeny if and only if `(ker f).X.hom` is locally quasi-finite over `Spec K`
and `A.dim = B.dim`. -/
theorem isIsogeny_iff_locallyQuasiFinite_ker_and_dim_eq (f : A ⟶ B) :
    IsIsogeny f ↔ LocallyQuasiFinite (ker f).X.hom ∧ A.dim = B.dim := by
  rw [ker_def, isIsogeny_iff_locallyQuasiFinite_kernel_and_dim_eq]

/-- A homomorphism `f : A ⟶ B` of abelian varieties is an isogeny if and only if `(ker f).X.hom` is
finite over `Spec K` and `A.dim = B.dim`. -/
theorem isIsogeny_iff_isFinite_ker_and_dim_eq (f : A ⟶ B) :
    IsIsogeny f ↔ IsFinite (ker f).X.hom ∧ A.dim = B.dim := by
  rw [ker_def, isIsogeny_iff_isFinite_kernel_and_dim_eq]

end KernelGroupScheme

/-! ### Torsion group schemes, transitions, prime-power towers, and Chinese remainder splitting -/

section TorsionGroupScheme

/-- The **`n`-torsion group scheme** `A[n]` of an abelian variety `A` over `K`, as an object of
`Grp (Over (Spec K))`. -/
def torsion (A : AbelianVariety K) (n : ℤ) : Grp (Over (Spec (.of K))) :=
  TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) n

/-- Unfolded formula for `torsion A n` via `GroupScheme.torsion`. -/
theorem torsion_def (A : AbelianVariety K) (n : ℤ) :
    torsion A n = TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) n := by rw [torsion]

/-- The canonical inclusion `(torsion A n).X ⟶ A.toOver` of `A[n]` into `A`. -/
def torsionι (A : AbelianVariety K) (n : ℤ) : (torsion A n).X ⟶ A.toOver :=
  TauCeti.GroupScheme.torsionι (CommGrp.mk A.toOver) n

/-- Unfolded formula for `torsionι A n` via `GroupScheme.torsionι`. -/
theorem torsionι_def (A : AbelianVariety K) (n : ℤ) :
    torsionι A n =
      eqToHom (congrArg Grp.X (torsion_def A n)) ≫
        TauCeti.GroupScheme.torsionι (CommGrp.mk A.toOver) n := by
  unfold torsion torsionι; simp

/-- The `n`-torsion group scheme `torsion A n` coincides with `ker (mulBy A n)`. -/
theorem torsion_eq_ker_mulBy (A : AbelianVariety K) (n : ℤ) :
    torsion A n = ker (mulBy A n) := by
  rw [torsion_def, ker_def, TauCeti.GroupScheme.torsion_eq_kernel, Hom.toGrpHom_mulBy]; rfl

/-- The inclusion `torsionι A n` is a group-scheme homomorphism over `Spec K`. -/
instance isMonHom_torsionι (A : AbelianVariety K) (n : ℤ) : IsMonHom (torsionι A n) :=
  TauCeti.GroupScheme.isMonHom_torsionι (CommGrp.mk A.toOver) n

/-- The inclusion `torsionι A n` is a monomorphism in `Over (Spec K)`. -/
instance mono_torsionι (A : AbelianVariety K) (n : ℤ) : Mono (torsionι A n) :=
  TauCeti.GroupScheme.mono_torsionι (CommGrp.mk A.toOver) n

/-- The `n`-torsion group scheme `torsion A n` is commutative. -/
instance isCommMonObj_torsion (A : AbelianVariety K) (n : ℤ) :
    IsCommMonObj (torsion A n).X :=
  TauCeti.GroupScheme.isCommMonObj_torsion (CommGrp.mk A.toOver) n

/-- Composing `torsionι A n` with `Hom.toOverHom (mulBy A n)` yields `1`. -/
@[reassoc (attr := simp)]
theorem torsionι_comp_mulBy (A : AbelianVariety K) (n : ℤ) :
    torsionι A n ≫ Hom.toOverHom (mulBy A n) = 1 := by
  unfold torsion torsionι
  have hz : Hom.toOverHom (mulBy A n) = 𝟙 A.toOver ^ n := by
    rw [← Hom.toGrpHom_hom_hom, Hom.toGrpHom_mulBy, CommGrp.intCast_hom_hom_hom]
  rw [hz]
  exact TauCeti.GroupScheme.torsionι_comp_zpow (CommGrp.mk A.toOver) n

/-- On underlying schemes, `A[n]` is the fibre of `[n]_A` over `A.zeroSection`. -/
theorem isPullback_torsionι_left (A : AbelianVariety K) (n : ℤ) :
    IsPullback (torsionι A n).left (torsion A n).X.hom
      (Hom.toSchemeHom (mulBy A n)) A.zeroSection := by
  unfold torsion torsionι
  have hz : Hom.toSchemeHom (mulBy A n) = (𝟙 A.toOver ^ n).left := by
    change (Hom.toOverHom (mulBy A n)).left = _
    rw [← Hom.toGrpHom_hom_hom, Hom.toGrpHom_mulBy, CommGrp.intCast_hom_hom_hom]
  rw [hz]
  exact (TauCeti.GroupScheme.isPullback_torsionι (CommGrp.mk A.toOver) n).map
    (Over.forget (Spec (.of K)))

/-- Composing `(torsionι A n).left` with `Hom.toSchemeHom (mulBy A n)` factors through
`A.zeroSection`. -/
@[reassoc (attr := simp)]
theorem torsionι_left_comp_mulBy (A : AbelianVariety K) (n : ℤ) :
    (torsionι A n).left ≫ Hom.toSchemeHom (mulBy A n) =
      (torsion A n).X.hom ≫ A.zeroSection :=
  (isPullback_torsionι_left A n).w

/-- The torsion inclusion `(torsionι A n).left : (torsion A n).X.left ⟶ A.toScheme` is a closed
immersion. -/
instance isClosedImmersion_torsionι_left (A : AbelianVariety K) (n : ℤ) :
    IsClosedImmersion (torsionι A n).left :=
  MorphismProperty.of_isPullback (isPullback_torsionι_left A n).flip
    (isClosedImmersion_of_comp_eq_id A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom)

/-- The structure morphism `(torsion A n).X.hom : (torsion A n).X.left ⟶ Spec K` is proper. -/
instance isProper_torsion_hom (A : AbelianVariety K) (n : ℤ) :
    IsProper (torsion A n).X.hom := by
  rw [torsion_eq_ker_mulBy]; infer_instance

/-- The structure morphism `(torsion A n).X.hom` is locally of finite presentation. -/
instance locallyOfFinitePresentation_torsion_hom (A : AbelianVariety K) (n : ℤ) :
    LocallyOfFinitePresentation (torsion A n).X.hom := by
  rw [torsion_eq_ker_mulBy]; infer_instance

/-- Two `Z`-valued points of `torsion A n` agree if their images in `A` agree. -/
theorem torsion_hom_ext {A : AbelianVariety K} {n : ℤ} {Z : Over (Spec (.of K))}
    {y₁ y₂ : Z ⟶ (torsion A n).X} (h : y₁ ≫ torsionι A n = y₂ ≫ torsionι A n) :
    y₁ = y₂ :=
  (cancel_mono (torsionι A n)).mp h

/-- **Functor of points of `A[n]`.** The `Z`-valued points of `torsion A n` are canonically
isomorphic to the `n`-torsion subgroup of `Z ⟶ A.toOver`. -/
def torsionPointsMulEquiv (A : AbelianVariety K) (n : ℤ) (Z : Over (Spec (.of K))) :
    (Z ⟶ (torsion A n).X) ≃* (zpowGroupHom n : (Z ⟶ A.toOver) →* (Z ⟶ A.toOver)).ker :=
  TauCeti.GroupScheme.torsionPointsMulEquiv (CommGrp.mk A.toOver) n Z

@[simp, grind =]
theorem coe_torsionPointsMulEquiv_apply (A : AbelianVariety K) (n : ℤ)
    (Z : Over (Spec (.of K))) (y : Z ⟶ (torsion A n).X) :
    (torsionPointsMulEquiv A n Z y : Z ⟶ A.toOver) = y ≫ torsionι A n := by
  unfold torsion torsionι torsionPointsMulEquiv
  exact TauCeti.GroupScheme.coe_torsionPointsMulEquiv_apply (CommGrp.mk A.toOver) n Z y

@[simp, grind =]
theorem torsionPointsMulEquiv_symm_apply_torsionι (A : AbelianVariety K) (n : ℤ)
    (Z : Over (Spec (.of K)))
    (x : (zpowGroupHom n : (Z ⟶ A.toOver) →* (Z ⟶ A.toOver)).ker) :
    (torsionPointsMulEquiv A n Z).symm x ≫ torsionι A n = x := by
  rw [← coe_torsionPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

private lemma eqToHom_comp_eqToHom_symm {G₁ G₂ H₁ H₂ : Grp (Over (Spec (.of K)))}
    (hG : G₁ = G₂) (hH : H₁ = H₂) (g : G₂ ⟶ H₂) :
    eqToHom hG ≫ g ≫ eqToHom hH.symm = cast (by rw [hG, hH]) g := by
  subst hG hH; simp

/-- Functorial pushforward `A[n] ⟶ B[n]` in `Grp (Over (Spec K))` induced by a homomorphism
`f : A ⟶ B` of abelian varieties. -/
def torsionMap {A B : AbelianVariety K} (f : A ⟶ B) (n : ℤ) :
    torsion A n ⟶ torsion B n :=
  Grp.homMk (A := TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) n)
    (B := TauCeti.GroupScheme.torsion (CommGrp.mk B.toOver) n)
    (TauCeti.GroupScheme.torsionMap (Hom.toCommGrpHom f) n)

/-- Unfolded formula for `torsionMap` via `GroupScheme.torsionMap`. -/
theorem torsionMap_def {A B : AbelianVariety K} (f : A ⟶ B) (n : ℤ) :
    torsionMap f n =
      eqToHom (torsion_def A n) ≫
        Grp.homMk (A := TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) n)
          (B := TauCeti.GroupScheme.torsion (CommGrp.mk B.toOver) n)
          (TauCeti.GroupScheme.torsionMap (Hom.toCommGrpHom f) n) ≫
        eqToHom (torsion_def B n).symm :=
  (eqToHom_comp_eqToHom_symm (torsion_def A n) (torsion_def B n) _).symm

@[reassoc (attr := simp)]
theorem torsionMap_hom_hom_torsionι {A B : AbelianVariety K} (f : A ⟶ B) (n : ℤ) :
    (torsionMap f n).hom.hom ≫ torsionι B n = torsionι A n ≫ Hom.toOverHom f := by
  dsimp only [torsion, torsionι, torsionMap]
  rw [Grp.homMk_hom_hom, TauCeti.GroupScheme.torsionMap_ι, Hom.toCommGrpHom_hom_hom_hom]

@[simp]
theorem torsionMap_id (A : AbelianVariety K) (n : ℤ) :
    torsionMap (𝟙 A) n = 𝟙 (torsion A n) := by
  dsimp only [torsion, torsionMap]
  apply Grp.hom_ext
  rw [Grp.homMk_hom_hom, Hom.toCommGrpHom_id, TauCeti.GroupScheme.torsionMap_id, Grp.id_hom_hom]

@[simp, reassoc]
theorem torsionMap_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) (n : ℤ) :
    torsionMap (f ≫ g) n = torsionMap f n ≫ torsionMap g n := by
  dsimp only [torsion, torsionMap]
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom, Grp.homMk_hom_hom, Grp.homMk_hom_hom, Grp.homMk_hom_hom,
    Hom.toCommGrpHom_comp, TauCeti.GroupScheme.torsionMap_comp]

/-- Canonical level inclusion `A[m] ⟶ A[m * n]` in `Grp (Over (Spec K))`. -/
def torsionInclusion (A : AbelianVariety K) (m n : ℤ) :
    torsion A m ⟶ torsion A (m * n) :=
  Grp.homMk (A := TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) m)
    (B := TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) (m * n))
    (TauCeti.GroupScheme.torsionInclusion (CommGrp.mk A.toOver) m n)

/-- Unfolded formula for `torsionInclusion`. -/
theorem torsionInclusion_def (A : AbelianVariety K) (m n : ℤ) :
    torsionInclusion A m n =
      eqToHom (torsion_def A m) ≫
        Grp.homMk (A := TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) m)
          (B := TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) (m * n))
          (TauCeti.GroupScheme.torsionInclusion (CommGrp.mk A.toOver) m n) ≫
        eqToHom (torsion_def A (m * n)).symm :=
  (eqToHom_comp_eqToHom_symm (torsion_def A m) (torsion_def A (m * n)) _).symm

@[reassoc (attr := simp)]
theorem torsionInclusion_hom_hom_torsionι (A : AbelianVariety K) (m n : ℤ) :
    (torsionInclusion A m n).hom.hom ≫ torsionι A (m * n) = torsionι A m := by
  dsimp only [torsion, torsionι, torsionInclusion]
  rw [Grp.homMk_hom_hom, TauCeti.GroupScheme.torsionInclusion_torsionι]

/-- Canonical multiplication transition `[m] : A[m * n] ⟶ A[n]` in `Grp (Over (Spec K))`. -/
def torsionMulBy (A : AbelianVariety K) (m n : ℤ) :
    torsion A (m * n) ⟶ torsion A n :=
  Grp.homMk (A := TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) (m * n))
    (B := TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) n)
    (TauCeti.GroupScheme.torsionMulBy (CommGrp.mk A.toOver) m n)

/-- Unfolded formula for `torsionMulBy`. -/
theorem torsionMulBy_def (A : AbelianVariety K) (m n : ℤ) :
    torsionMulBy A m n =
      eqToHom (torsion_def A (m * n)) ≫
        Grp.homMk (A := TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) (m * n))
          (B := TauCeti.GroupScheme.torsion (CommGrp.mk A.toOver) n)
          (TauCeti.GroupScheme.torsionMulBy (CommGrp.mk A.toOver) m n) ≫
        eqToHom (torsion_def A n).symm :=
  (eqToHom_comp_eqToHom_symm (torsion_def A (m * n)) (torsion_def A n) _).symm

@[reassoc (attr := simp)]
theorem torsionMulBy_hom_hom_torsionι (A : AbelianVariety K) (m n : ℤ) :
    (torsionMulBy A m n).hom.hom ≫ torsionι A n = torsionι A (m * n) ^ m := by
  dsimp only [torsion, torsionι, torsionMulBy]
  rw [Grp.homMk_hom_hom, TauCeti.GroupScheme.torsionMulBy_torsionι]; rfl

@[reassoc (attr := simp)]
theorem torsionInclusion_comp_torsionMulBy (A : AbelianVariety K) (m n : ℤ) :
    torsionInclusion A m n ≫ torsionMulBy A m n = 1 := by
  dsimp only [torsion, torsionInclusion, torsionMulBy]
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom, Grp.homMk_hom_hom, Grp.homMk_hom_hom,
    TauCeti.GroupScheme.torsionInclusion_torsionMulBy]
  rfl

/-- The prime-power torsion tower `(A[p^k])_{k ≥ 0}` of an abelian variety `A` for `p : ℕ`, with
level inclusions as transition morphisms. -/
def torsionTower (A : AbelianVariety K) (p : ℕ) : ℕ ⥤ Grp (Over (Spec (.of K))) :=
  (CommGrp.mk A.toOver).torsionTower p

/-- Unfolded formula for `torsionTower`. -/
theorem torsionTower_def (A : AbelianVariety K) (p : ℕ) :
    torsionTower A p = (CommGrp.mk A.toOver).torsionTower p := by rw [torsionTower]

@[simp]
theorem torsionTower_obj (A : AbelianVariety K) (p k : ℕ) :
    (torsionTower A p).obj k = torsion A ((p : ℤ) ^ k) := by
  rw [torsionTower_def, CommGrp.torsionTower_obj, torsion_def]

@[reassoc (attr := simp)]
theorem torsionTower_map_torsionι (A : AbelianVariety K) (p : ℕ) {j k : ℕ} (h : j ⟶ k) :
    ((torsionTower A p).map h).hom.hom ≫
        eqToHom (congrArg Grp.X (torsionTower_obj A p k)) ≫
        torsionι A ((p : ℤ) ^ k) =
      eqToHom (congrArg Grp.X (torsionTower_obj A p j)) ≫
        torsionι A ((p : ℤ) ^ j) := by
  have heq : ∀ {X Y : Over (Spec (.of K))} (hXY : X = Y) (g : Y ⟶ A.toOver),
      eqToHom hXY ≫ g = cast (by rw [hXY]) g := by
    rintro X _ rfl g; simp
  rw [heq (congrArg Grp.X (torsionTower_obj A p k)),
    heq (congrArg Grp.X (torsionTower_obj A p j))]
  exact CommGrp.torsionTower_map_ι (CommGrp.mk A.toOver) p h

/-- **Base-change comparison for `A[n]`.** Formation of `A[n]` commutes up to canonical
isomorphism in `Grp (Over (Spec L))` with base change along any field extension `K → L`. -/
def torsionBaseChangeIso (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] (n : ℤ) :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapGrp.obj (torsion A n) ≅
      torsion (A.baseChange L) n :=
  TauCeti.GroupScheme.torsionBaseChangeIso (CommGrp.mk A.toOver)
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) n ≪≫
    eqToIso (congrArg (fun G ↦ TauCeti.GroupScheme.torsion G n)
      (commGrpMk_baseChange_toOver A L).symm)

@[reassoc (attr := simp)]
theorem torsionBaseChangeIso_hom_torsionι (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] (n : ℤ) :
    (torsionBaseChangeIso A L n).hom.hom.hom ≫ torsionι (A.baseChange L) n =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map (torsionι A n) ≫
        eqToHom (baseChange_toOver A L).symm := by
  dsimp only [torsionBaseChangeIso, torsion, torsionι]
  let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have h1 := TauCeti.GroupScheme.torsionBaseChangeIso_hom_hom_hom_torsionι
    (CommGrp.mk A.toOver) s n
  have h2 : ∀ (G₁ G₂ : CommGrp (Over (Spec (.of L)))) (hG : G₁ = G₂),
      (eqToIso (congrArg (fun G ↦ TauCeti.GroupScheme.torsion G n) hG)).hom.hom.hom ≫
        TauCeti.GroupScheme.torsionι G₂ n =
      TauCeti.GroupScheme.torsionι G₁ n ≫ eqToHom (congrArg CommGrp.X hG) := by
    rintro G₁ _ rfl; simp
  rw [Iso.trans_hom, Grp.comp_hom_hom, Category.assoc,
    h2 _ _ (commGrpMk_baseChange_toOver A L).symm, ← Category.assoc, h1]
  rfl

private lemma torsionCommGrp_congr_torsionι (G : CommGrp (Over (Spec (.of K)))) {k₁ k₂ : ℤ}
    (hk : k₁ = k₂) (d : ℤ) :
    (eqToIso (congrArg (fun k ↦ TauCeti.GroupScheme.torsion
        (TauCeti.GroupScheme.torsionCommGrp G k) d) hk)).hom.hom.hom ≫
      TauCeti.GroupScheme.torsionι (TauCeti.GroupScheme.torsionCommGrp G k₂) d ≫
      TauCeti.GroupScheme.torsionι G k₂ =
    TauCeti.GroupScheme.torsionι (TauCeti.GroupScheme.torsionCommGrp G k₁) d ≫
      TauCeti.GroupScheme.torsionι G k₁ := by
  subst hk
  simp

/-- **Chinese remainder coprime torsion splitting.** For coprime integers `m, n : ℤ`
(`IsCoprime m n`), group multiplication in `A[m * n]` induces a canonical isomorphism of group
schemes `torsion A m ⊗ torsion A n ≅ torsion A (m * n)` over `Spec K`. -/
def torsionCoprimeIso (A : AbelianVariety K) {m n : ℤ} (h : IsCoprime m n) :
    torsion A m ⊗ torsion A n ≅ torsion A (m * n) :=
  let G0 := CommGrp.mk A.toOver
  let e1 : TauCeti.GroupScheme.torsion G0 m ≅
      TauCeti.GroupScheme.torsion (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) m :=
    (TauCeti.GroupScheme.torsionIteratedIso G0 m n).symm
  let e2 : TauCeti.GroupScheme.torsion G0 n ≅
      TauCeti.GroupScheme.torsion (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) n :=
    (TauCeti.GroupScheme.torsionIteratedIso G0 n m).symm ≪≫
      eqToIso (congrArg (fun k ↦ TauCeti.GroupScheme.torsion
        (TauCeti.GroupScheme.torsionCommGrp G0 k) n) (mul_comm n m))
  let e3 : TauCeti.GroupScheme.torsion (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) m ⊗
        TauCeti.GroupScheme.torsion (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) n ≅
      TauCeti.GroupScheme.torsion G0 (m * n) :=
    TauCeti.GroupScheme.torsionTensorIso h
      (TauCeti.GroupScheme.torsion_zpow_eq_one
        (𝟙 (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)).X))
  tensorIso e1 e2 ≪≫ e3

/-- On underlying `A`-valued points, the forward map of `torsionCoprimeIso A h` multiplies the two
torsion inclusions `torsionι A m` and `torsionι A n`. -/
@[reassoc (attr := simp)]
theorem torsionCoprimeIso_hom_torsionι (A : AbelianVariety K) {m n : ℤ} (h : IsCoprime m n) :
    (torsionCoprimeIso A h).hom.hom.hom ≫ torsionι A (m * n) =
      (torsionι A m ⊗ₘ torsionι A n) ≫ μ[A.toOver] := by
  let G0 := CommGrp.mk A.toOver
  let e1 : TauCeti.GroupScheme.torsion G0 m ≅
      TauCeti.GroupScheme.torsion (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) m :=
    (TauCeti.GroupScheme.torsionIteratedIso G0 m n).symm
  let e2 : TauCeti.GroupScheme.torsion G0 n ≅
      TauCeti.GroupScheme.torsion (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) n :=
    (TauCeti.GroupScheme.torsionIteratedIso G0 n m).symm ≪≫
      eqToIso (congrArg (fun k ↦ TauCeti.GroupScheme.torsion
        (TauCeti.GroupScheme.torsionCommGrp G0 k) n) (mul_comm n m))
  let e3 : TauCeti.GroupScheme.torsion (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) m ⊗
        TauCeti.GroupScheme.torsion (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) n ≅
      TauCeti.GroupScheme.torsion G0 (m * n) :=
    TauCeti.GroupScheme.torsionTensorIso h
      (TauCeti.GroupScheme.torsion_zpow_eq_one
        (𝟙 (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)).X))
  have h1 : e1.hom.hom.hom ≫
      TauCeti.GroupScheme.torsionι (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) m ≫
      TauCeti.GroupScheme.torsionι G0 (m * n) = TauCeti.GroupScheme.torsionι G0 m := by
    dsimp only [e1]
    rw [Iso.symm_hom, TauCeti.GroupScheme.torsionIteratedIso_inv_hom_hom_torsionι_assoc,
      TauCeti.GroupScheme.torsionInclusion_torsionι]
  have h2 : e2.hom.hom.hom ≫
      TauCeti.GroupScheme.torsionι (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) n ≫
      TauCeti.GroupScheme.torsionι G0 (m * n) = TauCeti.GroupScheme.torsionι G0 n := by
    dsimp only [e2]
    rw [Iso.trans_hom, Grp.comp_hom_hom, Category.assoc,
      torsionCommGrp_congr_torsionι G0 (mul_comm n m) n, Iso.symm_hom,
      TauCeti.GroupScheme.torsionIteratedIso_inv_hom_hom_torsionι_assoc,
      TauCeti.GroupScheme.torsionInclusion_torsionι]
  have he3 : e3.hom.hom.hom =
      (TauCeti.GroupScheme.torsionι (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) m ⊗ₘ
        TauCeti.GroupScheme.torsionι (TauCeti.GroupScheme.torsionCommGrp G0 (m * n)) n) ≫
        μ[(TauCeti.GroupScheme.torsion G0 (m * n)).X] :=
    TauCeti.GroupScheme.torsionTensorIso_hom_hom_hom h _
  have hm := IsMonHom.mul_hom (TauCeti.GroupScheme.torsionι G0 (m * n))
  change (tensorIso e1 e2 ≪≫ e3).hom.hom.hom ≫ TauCeti.GroupScheme.torsionι G0 (m * n) =
    (TauCeti.GroupScheme.torsionι G0 m ⊗ₘ TauCeti.GroupScheme.torsionι G0 n) ≫ μ[A.toOver]
  rw [Iso.trans_hom, Grp.comp_hom_hom, Category.assoc, he3, tensorIso_hom, Grp.tensorHom_hom,
    Mon.monMonoidalStruct_tensorHom_hom, Category.assoc, hm,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.assoc, h1, h2]

end TorsionGroupScheme

/-! ### Point groups and functorial `p`-adic Tate modules -/

section PointTateModule

/-- The commutative group `A(Z)` of `Z`-valued points of an abelian variety `A` over `Spec K`,
written additively via `Additive (Z ⟶ A.toOver)`. -/
def PointGroup (A : AbelianVariety K) (Z : Over (Spec (.of K))) : Type u :=
  Additive (Z ⟶ A.toOver)

/-- Unfolded formula for `PointGroup A Z` as `Additive (Z ⟶ A.toOver)`. -/
theorem PointGroup_def (A : AbelianVariety K) (Z : Over (Spec (.of K))) :
    PointGroup A Z = Additive (Z ⟶ A.toOver) := by rw [PointGroup]

/-- Additive commutative group structure on `PointGroup A Z`. -/
instance instAddCommGroupPointGroup (A : AbelianVariety K) (Z : Over (Spec (.of K))) :
    AddCommGroup (PointGroup A Z) :=
  inferInstanceAs (AddCommGroup (Additive (Z ⟶ A.toOver)))

/-- Convert a `Z`-valued point `x : Z ⟶ A.toOver` to `PointGroup A Z`. -/
def PointGroup.ofPoint {A : AbelianVariety K} {Z : Over (Spec (.of K))}
    (x : Z ⟶ A.toOver) : PointGroup A Z :=
  Additive.ofMul x

/-- Underlying morphism `Z ⟶ A.toOver` of an element of `PointGroup A Z`. -/
def PointGroup.toPoint {A : AbelianVariety K} {Z : Over (Spec (.of K))}
    (x : PointGroup A Z) : Z ⟶ A.toOver :=
  Additive.toMul x

@[simp, grind =]
theorem PointGroup.toPoint_ofPoint {A : AbelianVariety K} {Z : Over (Spec (.of K))}
    (x : Z ⟶ A.toOver) : PointGroup.toPoint (PointGroup.ofPoint x) = x := by rfl

@[simp, grind =]
theorem PointGroup.ofPoint_toPoint {A : AbelianVariety K} {Z : Over (Spec (.of K))}
    (x : PointGroup A Z) : PointGroup.ofPoint (PointGroup.toPoint x) = x := by rfl

/-- Two elements of `PointGroup A Z` are equal if their underlying points in `Z ⟶ A.toOver`
agree. -/
@[ext]
theorem PointGroup.ext {A : AbelianVariety K} {Z : Over (Spec (.of K))} {x y : PointGroup A Z}
    (h : PointGroup.toPoint x = PointGroup.toPoint y) : x = y :=
  Additive.toMul.injective h

@[simp]
theorem PointGroup.toPoint_zero (A : AbelianVariety K) (Z : Over (Spec (.of K))) :
    PointGroup.toPoint (0 : PointGroup A Z) = 1 := by rfl

@[simp]
theorem PointGroup.toPoint_add {A : AbelianVariety K} {Z : Over (Spec (.of K))}
    (x y : PointGroup A Z) :
    PointGroup.toPoint (x + y) = PointGroup.toPoint x * PointGroup.toPoint y := by rfl

@[simp]
theorem PointGroup.toPoint_neg {A : AbelianVariety K} {Z : Over (Spec (.of K))}
    (x : PointGroup A Z) :
    PointGroup.toPoint (-x) = (PointGroup.toPoint x)⁻¹ := by rfl

@[simp]
theorem PointGroup.toPoint_sub {A : AbelianVariety K} {Z : Over (Spec (.of K))}
    (x y : PointGroup A Z) :
    PointGroup.toPoint (x - y) = PointGroup.toPoint x / PointGroup.toPoint y := by rfl

/-- Additive homomorphism `A(Z) →+ B(Z)` induced by a homomorphism `f : A ⟶ B` of abelian
varieties. -/
def PointGroup.map {A B : AbelianVariety K} (f : A ⟶ B) (Z : Over (Spec (.of K))) :
    PointGroup A Z →+ PointGroup B Z where
  toFun x := PointGroup.ofPoint (PointGroup.toPoint x ≫ Hom.toOverHom f)
  map_zero' := PointGroup.ext (by rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_zero,
    PointGroup.toPoint_zero, MonObj.one_comp])
  map_add' x y := PointGroup.ext (by rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_add,
    PointGroup.toPoint_add, PointGroup.toPoint_ofPoint, PointGroup.toPoint_ofPoint,
    MonObj.mul_comp])

@[simp, grind =]
theorem PointGroup.toPoint_map {A B : AbelianVariety K} (f : A ⟶ B)
    (Z : Over (Spec (.of K))) (x : PointGroup A Z) :
    PointGroup.toPoint (PointGroup.map f Z x) = PointGroup.toPoint x ≫ Hom.toOverHom f := by rfl

@[simp]
theorem PointGroup.map_id (A : AbelianVariety K) (Z : Over (Spec (.of K))) :
    PointGroup.map (𝟙 A) Z = AddMonoidHom.id (PointGroup A Z) := by
  refine DFunLike.ext _ _ fun x ↦ PointGroup.ext ?_
  rw [PointGroup.toPoint_map, Hom.toOverHom_id, Category.comp_id]; rfl

@[simp]
theorem PointGroup.map_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C)
    (Z : Over (Spec (.of K))) :
    PointGroup.map (f ≫ g) Z = (PointGroup.map g Z).comp (PointGroup.map f Z) := by
  refine DFunLike.ext _ _ fun x ↦ PointGroup.ext ?_
  rw [PointGroup.toPoint_map, Hom.toOverHom_comp, ← Category.assoc]; rfl

@[simp]
theorem PointGroup.map_one (A B : AbelianVariety K) (Z : Over (Spec (.of K))) :
    PointGroup.map (1 : A ⟶ B) Z = 0 := by
  refine DFunLike.ext _ _ fun x ↦ PointGroup.ext ?_
  rw [PointGroup.toPoint_map, Hom.toOverHom_one, MonObj.comp_one]; rfl

@[simp]
theorem PointGroup.map_mul {A B : AbelianVariety K} (f g : A ⟶ B)
    (Z : Over (Spec (.of K))) :
    PointGroup.map (f * g) Z = PointGroup.map f Z + PointGroup.map g Z := by
  refine DFunLike.ext _ _ fun x ↦ PointGroup.ext ?_
  rw [PointGroup.toPoint_map, Hom.toOverHom_mul, MonObj.comp_mul]; rfl

@[simp]
theorem PointGroup.map_mulBy (A : AbelianVariety K) (n : ℤ) (Z : Over (Spec (.of K))) :
    PointGroup.map (mulBy A n) Z = n • AddMonoidHom.id (PointGroup A Z) := by
  refine DFunLike.ext _ _ fun x ↦ PointGroup.ext ?_
  have hz : Hom.toOverHom (mulBy A n) = 𝟙 A.toOver ^ n := by
    rw [← Hom.toGrpHom_hom_hom, Hom.toGrpHom_mulBy, CommGrp.intCast_hom_hom_hom]
  rw [PointGroup.toPoint_map, hz, GrpObj.comp_zpow, Category.comp_id]; rfl

/-- The **point `p`-adic Tate module** `T_p(A, Z)` of an abelian variety `A` on `Z`-valued points:
the inverse limit `TauCeti.TateModule p (PointGroup A Z)`. -/
abbrev pointTateModule (p : ℕ) (A : AbelianVariety K) (Z : Over (Spec (.of K))) : Type u :=
  TauCeti.TateModule p (PointGroup A Z)

/-- Functorial additive homomorphism `T_p(A, Z) →+ T_p(B, Z)` induced by a homomorphism `f : A ⟶ B`
of abelian varieties for any natural number `p : ℕ`. -/
def pointTateModuleMapAddHom (p : ℕ) {A B : AbelianVariety K} (f : A ⟶ B)
    (Z : Over (Spec (.of K))) :
    pointTateModule p A Z →+ pointTateModule p B Z :=
  TauCeti.TateModule.map (p := p) (PointGroup.map f Z)

/-- Unfolded formula for `pointTateModuleMapAddHom` via `TauCeti.TateModule.map`. -/
theorem pointTateModuleMapAddHom_def (p : ℕ) {A B : AbelianVariety K} (f : A ⟶ B)
    (Z : Over (Spec (.of K))) :
    pointTateModuleMapAddHom p f Z = TauCeti.TateModule.map (p := p) (PointGroup.map f Z) := by
  rw [pointTateModuleMapAddHom]

@[simp, grind =]
theorem proj_pointTateModuleMapAddHom (p : ℕ) {A B : AbelianVariety K} (f : A ⟶ B)
    (Z : Over (Spec (.of K))) (x : pointTateModule p A Z) (n : ℕ) :
    TauCeti.TateModule.proj n (pointTateModuleMapAddHom p f Z x) =
      TauCeti.TateModule.levelMap (p := p) (PointGroup.map f Z) n (TauCeti.TateModule.proj n x) :=
  TauCeti.TateModule.proj_map (PointGroup.map f Z) x n

@[simp]
theorem pointTateModuleMapAddHom_id (p : ℕ) (A : AbelianVariety K) (Z : Over (Spec (.of K))) :
    pointTateModuleMapAddHom p (𝟙 A) Z = AddMonoidHom.id (pointTateModule p A Z) := by
  rw [pointTateModuleMapAddHom_def, PointGroup.map_id, TauCeti.TateModule.map_id]

@[simp]
theorem pointTateModuleMapAddHom_comp (p : ℕ) {A B C : AbelianVariety K}
    (f : A ⟶ B) (g : B ⟶ C) (Z : Over (Spec (.of K))) :
    pointTateModuleMapAddHom p (f ≫ g) Z =
      (pointTateModuleMapAddHom p g Z).comp (pointTateModuleMapAddHom p f Z) := by
  rw [pointTateModuleMapAddHom_def, pointTateModuleMapAddHom_def, pointTateModuleMapAddHom_def,
    PointGroup.map_comp, TauCeti.TateModule.map_comp]

@[simp]
theorem pointTateModuleMapAddHom_one (p : ℕ) (A B : AbelianVariety K) (Z : Over (Spec (.of K))) :
    pointTateModuleMapAddHom p (1 : A ⟶ B) Z = 0 := by
  ext x n
  simp

@[simp]
theorem pointTateModuleMapAddHom_mul (p : ℕ) {A B : AbelianVariety K}
    (f g : A ⟶ B) (Z : Over (Spec (.of K))) :
    pointTateModuleMapAddHom p (f * g) Z =
      pointTateModuleMapAddHom p f Z + pointTateModuleMapAddHom p g Z := by
  ext x n
  simp

@[simp]
theorem pointTateModuleMapAddHom_mulBy (p : ℕ) (A : AbelianVariety K) (n : ℤ)
    (Z : Over (Spec (.of K))) :
    pointTateModuleMapAddHom p (mulBy A n) Z =
      n • AddMonoidHom.id (pointTateModule p A Z) := by
  refine DFunLike.ext _ _ fun x ↦ TauCeti.TateModule.ext fun k ↦ Subtype.ext ?_
  rw [proj_pointTateModuleMapAddHom, TauCeti.TateModule.levelMap_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.id_apply, map_zsmul, AddSubgroup.coe_zsmul, PointGroup.map_mulBy]; rfl

/-- Functorial `ℤ_[p]`-linear map `T_p(A, Z) →ₗ[ℤ_[p]] T_p(B, Z)` induced by a homomorphism
`f : A ⟶ B` of abelian varieties. -/
def pointTateModuleMap (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K} (f : A ⟶ B)
    (Z : Over (Spec (.of K))) :
    pointTateModule p A Z →ₗ[ℤ_[p]] pointTateModule p B Z :=
  TauCeti.TateModule.mapLinearMap (PointGroup.map f Z)

/-- Unfolded formula for `pointTateModuleMap` via `TauCeti.TateModule.mapLinearMap`. -/
theorem pointTateModuleMap_def (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K} (f : A ⟶ B)
    (Z : Over (Spec (.of K))) :
    pointTateModuleMap p f Z = TauCeti.TateModule.mapLinearMap (PointGroup.map f Z) := by
  rw [pointTateModuleMap]

/-- The `ℤ_[p]`-linear map `pointTateModuleMap` has underlying additive homomorphism
`pointTateModuleMapAddHom`. -/
@[simp, grind =]
theorem coe_pointTateModuleMap_toAddMonoidHom (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K}
    (f : A ⟶ B) (Z : Over (Spec (.of K))) :
    (pointTateModuleMap p f Z).toAddMonoidHom = pointTateModuleMapAddHom p f Z := by
  refine DFunLike.ext _ _ fun x ↦ TauCeti.TateModule.mapLinearMap_apply (PointGroup.map f Z) x

theorem pointTateModuleMap_apply (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K} (f : A ⟶ B)
    (Z : Over (Spec (.of K))) (x : pointTateModule p A Z) :
    pointTateModuleMap p f Z x = pointTateModuleMapAddHom p f Z x :=
  TauCeti.TateModule.mapLinearMap_apply (PointGroup.map f Z) x

@[simp, grind =]
theorem proj_pointTateModuleMap (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K} (f : A ⟶ B)
    (Z : Over (Spec (.of K))) (x : pointTateModule p A Z) (n : ℕ) :
    TauCeti.TateModule.proj n (pointTateModuleMap p f Z x) =
      TauCeti.TateModule.levelMap (p := p) (PointGroup.map f Z) n (TauCeti.TateModule.proj n x) :=
  by rw [pointTateModuleMap_apply, proj_pointTateModuleMapAddHom]

@[simp]
theorem pointTateModuleMap_id (p : ℕ) [Fact p.Prime] (A : AbelianVariety K)
    (Z : Over (Spec (.of K))) :
    pointTateModuleMap p (𝟙 A) Z = LinearMap.id := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [pointTateModuleMap_apply, pointTateModuleMapAddHom_id]; rfl

@[simp]
theorem pointTateModuleMap_comp (p : ℕ) [Fact p.Prime] {A B C : AbelianVariety K}
    (f : A ⟶ B) (g : B ⟶ C) (Z : Over (Spec (.of K))) :
    pointTateModuleMap p (f ≫ g) Z =
      (pointTateModuleMap p g Z).comp (pointTateModuleMap p f Z) := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [pointTateModuleMap_apply, pointTateModuleMapAddHom_comp, LinearMap.comp_apply,
    pointTateModuleMap_apply, pointTateModuleMap_apply, AddMonoidHom.comp_apply]

@[simp]
theorem pointTateModuleMap_one (p : ℕ) [Fact p.Prime] (A B : AbelianVariety K)
    (Z : Over (Spec (.of K))) :
    pointTateModuleMap p (1 : A ⟶ B) Z = 0 := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [pointTateModuleMap_apply, pointTateModuleMapAddHom_one]; rfl

@[simp]
theorem pointTateModuleMap_mul (p : ℕ) [Fact p.Prime] {A B : AbelianVariety K}
    (f g : A ⟶ B) (Z : Over (Spec (.of K))) :
    pointTateModuleMap p (f * g) Z = pointTateModuleMap p f Z + pointTateModuleMap p g Z := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [pointTateModuleMap_apply, pointTateModuleMapAddHom_mul, LinearMap.add_apply,
    pointTateModuleMap_apply, pointTateModuleMap_apply, AddMonoidHom.add_apply]

@[simp]
theorem pointTateModuleMap_mulBy (p : ℕ) [Fact p.Prime] (A : AbelianVariety K) (n : ℤ)
    (Z : Over (Spec (.of K))) :
    pointTateModuleMap p (mulBy A n) Z = (n : ℤ_[p]) • LinearMap.id := by
  refine DFunLike.ext _ _ fun x ↦ TauCeti.TateModule.ext fun k ↦ Subtype.ext ?_
  rw [proj_pointTateModuleMap, TauCeti.TateModule.levelMap_apply, LinearMap.smul_apply,
    LinearMap.id_apply, TauCeti.TateModule.proj_smul, map_intCast, Int.cast_smul_eq_zsmul,
    AddSubgroup.coe_zsmul, PointGroup.map_mulBy]; rfl

/-- The unital ring homomorphism `End A →+* Module.End ℤ_[p] (pointTateModule p A Z)` sending an
endomorphism `x : End A` to `pointTateModuleMap p x.toHom Z`. -/
def End.pointTateModuleRingHom (p : ℕ) [Fact p.Prime] (A : AbelianVariety K)
    (Z : Over (Spec (.of K))) :
    TauCeti.AlgebraicGeometry.AbelianVariety.End A →+*
      Module.End ℤ_[p] (pointTateModule p A Z) where
  toFun x := pointTateModuleMap p x.toHom Z
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' x y := by simp [Module.End.mul_eq_comp]
  map_zero' := by simp
  map_add' x y := by simp

@[simp, grind =]
theorem End.pointTateModuleRingHom_apply (p : ℕ) [Fact p.Prime] (A : AbelianVariety K)
    (Z : Over (Spec (.of K))) (x : TauCeti.AlgebraicGeometry.AbelianVariety.End A) :
    End.pointTateModuleRingHom p A Z x = pointTateModuleMap p x.toHom Z := by
  rw [End.pointTateModuleRingHom]; rfl

end PointTateModule

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

/-- Domain-authentic `[Nontrivial]` witness over `ℚ`: on the `1`-dimensional abelian variety `E` of
the elliptic Weierstrass curve $Y^2 = X^3 - X$ over `ℚ`, the `2`-torsion `E[2]` is finite locally
free of rank `4` over `Spec ℚ`, the `0`-torsion `E[0]` is not finite over `Spec ℚ`, and Chinese
remainder splitting yields `E[2] ×_ℚ E[3] ≅ E[6]`. -/
theorem exists_rat_elliptic_torsion_rank_and_coprime_splitting :
    ∃ (E : AbelianVariety ℚ), E.dim = 1 ∧
      IsFinite (torsion E 2).X.hom ∧
      (torsion E 2).X.hom.finrank (IsLocalRing.closedPoint ℚ) = 4 ∧
      ¬ IsFinite (torsion E 0).X.hom ∧
      Nonempty (torsion E 2 ⊗ torsion E 3 ≅ torsion E 6) := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hW : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  let E : AbelianVariety ℚ := @WeierstrassCurve.toAbelianVariety ℚ _ W hW
  have hdim : E.dim = 1 := @WeierstrassCurve.dim_toAbelianVariety ℚ _ W hW
  have hiso2 : IsIsogeny (mulBy E 2) :=
    @isIsogeny_mulBy_toAbelianVariety ℚ _ W hW 2 (by decide)
  have hdeg2 : degree (mulBy E 2) = 4 := by
    have h := @degree_mulBy_toAbelianVariety ℚ _ W hW 2 (by decide)
    simp only [E]
    exact h
  have hfin2 : IsFinite (torsion E 2).X.hom := by
    rw [torsion_eq_ker_mulBy]
    exact ((isIsogeny_iff_isFinite_ker_and_dim_eq (mulBy E 2)).mp hiso2).1
  have hrank2 : (torsion E 2).X.hom.finrank (IsLocalRing.closedPoint ℚ) = 4 := by
    have hr := IsIsogeny.finrank_finiteFlatKernel hiso2 (IsLocalRing.closedPoint ℚ)
    change (IsIsogeny.finiteFlatKernel hiso2).toOver.hom.finrank (IsLocalRing.closedPoint ℚ) =
      degree (mulBy E 2) at hr
    rwa [IsIsogeny.finiteFlatKernel_toOver hiso2, ← torsion_eq_ker_mulBy, hdeg2] at hr
  have hnotFin0 : ¬ IsFinite (torsion E 0).X.hom := by
    rw [torsion_eq_ker_mulBy]
    intro hfin0
    have hiso0 : IsIsogeny (mulBy E 0) :=
      (isIsogeny_iff_isFinite_ker_and_dim_eq (mulBy E 0)).mpr ⟨hfin0, rfl⟩
    rw [isIsogeny_mulBy_zero_iff, hdim] at hiso0
    exact one_ne_zero hiso0
  have hcop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  exact ⟨E, hdim, hfin2, hrank2, hnotFin0, ⟨torsionCoprimeIso E hcop⟩⟩

end Witnesses

end

end PaperLib.AlgebraicGeometry.AbelianVariety
