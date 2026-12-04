module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Norm Sections, Fundamental Domains, and Finite-Adele Denominators

This module develops the topological and global-arithmetic infrastructure underlying averaging
over $\mathrm{GL}_1(\mathbb{A}_F) \times \mathbb{A}_F$ under $(F^\times \times F)$-translation:

* The projection `toInfiniteIdele` from the idele group to the infinite ideles and the
  archimedean idele norm `infiniteIdeleNorm`.
* The canonical diagonal positive-real norm sections `canonicalInfiniteNormSection` and
  `canonicalIdeleNormSection` ($s_F : \mathbb{R}_{>0} \to \mathrm{GL}_1(\mathbb{A}_F)$),
  together with closedness of the image of any continuous section of the infinite or full
  idele norm.
* Compactness of the everywhere-integral finite idele units $\widehat{\mathcal{O}}_F^\times$
  and discreteness/closedness of the principal ideles
  $F^\times \subset \mathrm{GL}_1(\mathbb{A}_F)$.
* Explicit compact fundamental domains `archUnitDomain` ($E_0$), `ideleNormOneDomain` ($E_F^1$),
  `infiniteNormOneDomain` ($E_\infty$), and `adeleFundamentalDomain` ($D_F$), together with the
  finite-translate covering of arbitrary compact subsets of $\mathrm{GL}_1(\mathbb{A}_F)$ and
  $\mathbb{A}_F$.
* Uniform common denominators and bounding invertible fractional ideals for compact subsets of
  the finite adele ring $\mathbb{A}_{F,f}$.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding TauCeti.GlobalNumberFields Topology
open scoped NNReal NumberField.AdeleRing Pointwise nonZeroDivisors

namespace NumberField.AdelicTheta

variable (F : Type*) [Field F] [NumberField F]

/-! ### Infinite-idele projection and archimedean idele norm -/

/-- The projection from the idele group to the units of the infinite adele ring. -/
def toInfiniteIdele : IdeleGroup (𝓞 F) F →* (InfiniteAdeleRing F)ˣ :=
  Units.map (MonoidHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))

@[simp]
theorem coe_toInfiniteIdele (g : IdeleGroup (𝓞 F) F) :
    (toInfiniteIdele F g : InfiniteAdeleRing F) = (g : 𝔸[F]).1 := by
  rw [toInfiniteIdele, Units.coe_map]
  rfl

@[simp]
theorem toInfiniteIdele_ofInfiniteIdele (u : (InfiniteAdeleRing F)ˣ) :
    toInfiniteIdele F (IdeleGroup.ofInfiniteIdele (𝓞 F) F u) = u := by
  apply Units.ext
  rw [coe_toInfiniteIdele, IdeleGroup.coe_ofInfiniteIdele]

@[simp]
theorem toInfiniteIdele_ofFiniteIdele (u : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    toInfiniteIdele F (IdeleGroup.ofFiniteIdele (𝓞 F) F u) = 1 := by
  apply Units.ext
  rw [coe_toInfiniteIdele, IdeleGroup.coe_ofFiniteIdele, Units.val_one]

@[simp]
theorem toInfiniteIdele_unitEmbedding (γ : Fˣ) :
    toInfiniteIdele F (IdeleGroup.unitEmbedding (𝓞 F) F γ) =
      Units.map (algebraMap F (InfiniteAdeleRing F)).toMonoidHom γ := by
  apply Units.ext
  rw [coe_toInfiniteIdele, IdeleGroup.val_unitEmbedding_apply, Units.coe_map]
  rfl

/-- Every idele factors as the product of its infinite and finite parts. -/
theorem ofInfiniteIdele_mul_ofFiniteIdele (g : IdeleGroup (𝓞 F) F) :
    IdeleGroup.ofInfiniteIdele (𝓞 F) F (toInfiniteIdele F g) *
      IdeleGroup.ofFiniteIdele (𝓞 F) F (IdeleGroup.toFiniteIdele (𝓞 F) F g) = g := by
  apply Units.ext
  rw [Units.val_mul]
  refine Prod.ext ?_ ?_
  · rw [AdeleRing.fst_mul, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofFiniteIdele,
      coe_toInfiniteIdele, mul_one]
  · change (IdeleGroup.ofInfiniteIdele (𝓞 F) F (toInfiniteIdele F g) : 𝔸[F]).2 *
      (IdeleGroup.ofFiniteIdele (𝓞 F) F (IdeleGroup.toFiniteIdele (𝓞 F) F g) : 𝔸[F]).2 =
      (g : 𝔸[F]).2
    rw [IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofFiniteIdele, IdeleGroup.coe_toFiniteIdele,
      one_mul]

/-- Projection from ideles to infinite ideles is continuous. -/
@[continuity, fun_prop]
theorem continuous_toInfiniteIdele : Continuous (toInfiniteIdele F) :=
  Units.continuous_iff.mpr
    ⟨(continuous_fst.comp Units.continuous_val).congr fun g ↦ (coe_toInfiniteIdele F g).symm,
      (continuous_fst.comp Units.continuous_coe_inv).congr fun g ↦ by
        rw [← map_inv, coe_toInfiniteIdele]
        rfl⟩

/-- Projection from ideles to finite ideles is continuous. -/
@[continuity, fun_prop]
theorem continuous_toFiniteIdele : Continuous (IdeleGroup.toFiniteIdele (𝓞 F) F) :=
  Units.continuous_iff.mpr
    ⟨(continuous_snd.comp Units.continuous_val).congr fun g ↦
        (IdeleGroup.coe_toFiniteIdele (𝓞 F) F g).symm,
      (continuous_snd.comp Units.continuous_coe_inv).congr fun g ↦ by
        rw [← map_inv, IdeleGroup.coe_toFiniteIdele]
        rfl⟩

/-- Inclusion of infinite ideles into the full idele group is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofInfiniteIdele : Continuous (IdeleGroup.ofInfiniteIdele (𝓞 F) F) :=
  Units.continuous_iff.mpr
    ⟨(Units.continuous_val.prodMk continuous_const).congr fun u ↦
        (IdeleGroup.coe_ofInfiniteIdele (𝓞 F) F u).symm,
      (Units.continuous_coe_inv.prodMk continuous_const).congr fun u ↦ by
        rw [← map_inv, IdeleGroup.coe_ofInfiniteIdele]⟩

/-- Inclusion of finite ideles into the full idele group is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofFiniteIdele : Continuous (IdeleGroup.ofFiniteIdele (𝓞 F) F) :=
  Units.continuous_iff.mpr
    ⟨(continuous_const.prodMk Units.continuous_val).congr fun u ↦
        (IdeleGroup.coe_ofFiniteIdele (𝓞 F) F u).symm,
      (continuous_const.prodMk Units.continuous_coe_inv).congr fun u ↦ by
        rw [← map_inv, IdeleGroup.coe_ofFiniteIdele]⟩

/-- The archimedean idele norm $|\cdot|_\infty : \mathrm{GL}_1(\mathbb{A}_{F,\infty}) \to
\mathbb{R}_{>0}$. -/
def infiniteIdeleNorm : (InfiniteAdeleRing F)ˣ →* ℝ≥0ˣ :=
  (ideleNorm (K := F)).comp (IdeleGroup.ofInfiniteIdele (𝓞 F) F)

/-- The archimedean idele norm is continuous. -/
@[continuity, fun_prop]
theorem continuous_infiniteIdeleNorm : Continuous (infiniteIdeleNorm F) :=
  continuous_ideleNorm.comp (continuous_ofInfiniteIdele F)

/-- The archimedean idele norm equals the mixed-space norm of the infinite idele. -/
theorem coe_infiniteIdeleNorm_eq_mixedNorm (u : (InfiniteAdeleRing F)ˣ) :
    ((infiniteIdeleNorm F u : ℝ≥0) : ℝ) =
      mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace F (u : InfiniteAdeleRing F)) := by
  have hfin : IdeleGroup.toFiniteIdele (𝓞 F) F (IdeleGroup.ofInfiniteIdele (𝓞 F) F u) ∈
      FiniteAdeleRing.integralUnits (𝓞 F) F := by
    rw [IdeleGroup.toFiniteIdele_ofInfiniteIdele]
    exact one_mem _
  rw [infiniteIdeleNorm, MonoidHom.comp_apply, ← mixedEmbedding_norm_eq_ideleNorm (K := F) hfin,
    IdeleGroup.coe_ofInfiniteIdele]

/-- The archimedean idele norm as the product of local normalized absolute values. -/
theorem coe_infiniteIdeleNorm (u : (InfiniteAdeleRing F)ˣ) :
    ((infiniteIdeleNorm F u : ℝ≥0) : ℝ) =
      ∏ w : InfinitePlace F, completionNormalizedAbsValue w ((u : InfiniteAdeleRing F) w) := by
  rw [infiniteIdeleNorm, MonoidHom.comp_apply, coe_ideleNorm]
  have hfin : ∀ v : HeightOneSpectrum (𝓞 F),
      ‖(v.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 F) F u) : v.adicCompletion F)‖ = 1 := by
    intro v
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofInfiniteIdele,
      FiniteAdeleRing.one_apply, norm_one]
  rw [finprod_congr hfin, finprod_one, mul_one]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele]

/-- For an idele whose finite part lies in $\widehat{\mathcal{O}}_F^\times$, its idele norm
equals the archimedean idele norm of its infinite component. -/
theorem infiniteIdeleNorm_toInfiniteIdele_eq_ideleNorm {g : IdeleGroup (𝓞 F) F}
    (hg : IdeleGroup.toFiniteIdele (𝓞 F) F g ∈ FiniteAdeleRing.integralUnits (𝓞 F) F) :
    infiniteIdeleNorm F (toInfiniteIdele F g) = ideleNorm g := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_infiniteIdeleNorm_eq_mixedNorm, coe_toInfiniteIdele,
    mixedEmbedding_norm_eq_ideleNorm (K := F) hg]

/-- The idele norm of a finite idele with trivial infinite part and integral-unit finite part
is `1`. -/
theorem ideleNorm_ofFiniteIdele_of_mem_integralUnits {u : (FiniteAdeleRing (𝓞 F) F)ˣ}
    (hu : u ∈ FiniteAdeleRing.integralUnits (𝓞 F) F) :
    ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 F) F u) = 1 := by
  have hfin : IdeleGroup.toFiniteIdele (𝓞 F) F (IdeleGroup.ofFiniteIdele (𝓞 F) F u) ∈
      FiniteAdeleRing.integralUnits (𝓞 F) F := by
    simpa using hu
  apply Units.ext
  apply NNReal.eq
  rw [← mixedEmbedding_norm_eq_ideleNorm (K := F) hfin, IdeleGroup.coe_ofFiniteIdele,
    map_one, Units.val_one, NNReal.coe_one]
  simp [mixedEmbedding.norm_apply]

/-! ### Canonical diagonal norm sections and closedness of section images -/

/-- The canonical diagonal positive-real section $s_{F,\infty} : \mathbb{R}_{>0} \to
\mathrm{GL}_1(\mathbb{A}_{F,\infty})$, embedding $t \in \mathbb{R}_{>0}$ diagonally as
$t^{1/[F:\mathbb{Q}]}$ at every infinite place. -/
def canonicalInfiniteNormSection : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ where
  toMonoidHom := Units.map <|
    ((RingHom.pi fun w : InfinitePlace F ↦ Completion.ofReal w).toMonoidHom.comp
      NNReal.toRealHom.toMonoidHom).comp
      (NNReal.rpowMonoidHom (Module.finrank ℚ F : ℝ)⁻¹)
  continuous_toFun := Continuous.units_map _ <|
    (continuous_pi fun w ↦ Completion.continuous_ofReal w).comp <|
      NNReal.continuous_coe.comp <| NNReal.continuous_rpow_const (by positivity)

@[simp]
theorem coe_canonicalInfiniteNormSection_apply (t : ℝ≥0ˣ) (w : InfinitePlace F) :
    (canonicalInfiniteNormSection F t : InfiniteAdeleRing F) w =
      Completion.ofReal w (((t : ℝ≥0) ^ (Module.finrank ℚ F : ℝ)⁻¹ : ℝ≥0) : ℝ) := by
  simp [canonicalInfiniteNormSection]

/-- `canonicalInfiniteNormSection` is a right inverse to `infiniteIdeleNorm`. -/
@[simp]
theorem infiniteIdeleNorm_canonicalInfiniteNormSection (t : ℝ≥0ˣ) :
    infiniteIdeleNorm F (canonicalInfiniteNormSection F t) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_infiniteIdeleNorm]
  have hterm (w : InfinitePlace F) :
      completionNormalizedAbsValue w ((canonicalInfiniteNormSection F t : InfiniteAdeleRing F) w) =
        (((t : ℝ≥0) ^ (Module.finrank ℚ F : ℝ)⁻¹ : ℝ≥0) : ℝ) ^ w.mult := by
    rw [coe_canonicalInfiniteNormSection_apply, completionNormalizedAbsValue_ofReal, NNReal.abs_eq]
  simp_rw [hterm, Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq,
    ← NNReal.coe_pow]
  exact congrArg ((↑) : ℝ≥0 → ℝ) <|
    NNReal.rpow_inv_natCast_pow (t : ℝ≥0) (Module.finrank_pos (R := ℚ) (M := F)).ne'

/-- Lift a continuous homomorphic section $\tau : \mathbb{R}_{>0} \to
\mathrm{GL}_1(\mathbb{A}_{F,\infty})$ of the archimedean idele norm to a continuous homomorphic
section $\tilde{\tau} : \mathbb{R}_{>0} \to \mathrm{GL}_1(\mathbb{A}_F)$ with trivial finite
component. -/
def liftInfiniteNormSection (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ) :
    ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F where
  toMonoidHom := (IdeleGroup.ofInfiniteIdele (𝓞 F) F).comp τ.toMonoidHom
  continuous_toFun := (continuous_ofInfiniteIdele F).comp τ.continuous

@[simp]
theorem toInfiniteIdele_liftInfiniteNormSection (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ)
    (t : ℝ≥0ˣ) :
    toInfiniteIdele F (liftInfiniteNormSection F τ t) = τ t :=
  toInfiniteIdele_ofInfiniteIdele F _

@[simp]
theorem toFiniteIdele_liftInfiniteNormSection (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ)
    (t : ℝ≥0ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 F) F (liftInfiniteNormSection F τ t) = 1 :=
  IdeleGroup.toFiniteIdele_ofInfiniteIdele (𝓞 F) F _

@[simp]
theorem ideleNorm_liftInfiniteNormSection (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ)
    (hτ : Function.RightInverse τ (infiniteIdeleNorm F)) (t : ℝ≥0ˣ) :
    ideleNorm (liftInfiniteNormSection F τ t) = t :=
  hτ t

/-- The canonical diagonal section $s_F : \mathbb{R}_{>0} \to \mathrm{GL}_1(\mathbb{A}_F)$ of
the idele norm, with trivial finite component. -/
def canonicalIdeleNormSection : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F :=
  liftInfiniteNormSection F (canonicalInfiniteNormSection F)

@[simp]
theorem toInfiniteIdele_canonicalIdeleNormSection (t : ℝ≥0ˣ) :
    toInfiniteIdele F (canonicalIdeleNormSection F t) = canonicalInfiniteNormSection F t :=
  toInfiniteIdele_ofInfiniteIdele F _

@[simp]
theorem toFiniteIdele_canonicalIdeleNormSection (t : ℝ≥0ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 F) F (canonicalIdeleNormSection F t) = 1 :=
  IdeleGroup.toFiniteIdele_ofInfiniteIdele (𝓞 F) F _

/-- `canonicalIdeleNormSection` is a right inverse to `ideleNorm`. -/
@[simp]
theorem ideleNorm_canonicalIdeleNormSection (t : ℝ≥0ˣ) :
    ideleNorm (canonicalIdeleNormSection F t) = t :=
  infiniteIdeleNorm_canonicalInfiniteNormSection F t

/-- The image $T = s_F(\mathbb{R}_{>0}) \subseteq \mathrm{GL}_1(\mathbb{A}_F)$ of the canonical
diagonal idele-norm section. -/
def canonicalSectionImage : Set (IdeleGroup (𝓞 F) F) :=
  Set.range (canonicalIdeleNormSection F)

@[simp]
theorem mem_canonicalSectionImage {g : IdeleGroup (𝓞 F) F} :
    g ∈ canonicalSectionImage F ↔ g ∈ Set.range (canonicalIdeleNormSection F) :=
  Iff.rfl

/-- The image $T_\infty = s_{F,\infty}(\mathbb{R}_{>0}) \subseteq
\mathrm{GL}_1(\mathbb{A}_{F,\infty})$ of the canonical diagonal archimedean-norm section. -/
def canonicalInfiniteSectionImage : Set (InfiniteAdeleRing F)ˣ :=
  Set.range (canonicalInfiniteNormSection F)

@[simp]
theorem mem_canonicalInfiniteSectionImage {u : (InfiniteAdeleRing F)ˣ} :
    u ∈ canonicalInfiniteSectionImage F ↔ u ∈ Set.range (canonicalInfiniteNormSection F) :=
  Iff.rfl

@[simp]
theorem image_toInfiniteIdele_canonicalSectionImage :
    toInfiniteIdele F '' canonicalSectionImage F = canonicalInfiniteSectionImage F := by
  ext u
  simp [canonicalSectionImage, canonicalInfiniteSectionImage]

/-- Any continuous homomorphic section of `infiniteIdeleNorm` is a closed embedding. -/
theorem isClosedEmbedding_section_infiniteIdeleNorm (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ)
    (hτ : Function.RightInverse τ (infiniteIdeleNorm F)) :
    IsClosedEmbedding τ :=
  hτ.isClosedEmbedding (continuous_infiniteIdeleNorm F) τ.continuous

/-- The image of any continuous homomorphic section of `infiniteIdeleNorm` is closed. -/
theorem isClosed_range_section_infiniteIdeleNorm (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ)
    (hτ : Function.RightInverse τ (infiniteIdeleNorm F)) :
    IsClosed (Set.range τ) :=
  (isClosedEmbedding_section_infiniteIdeleNorm F τ hτ).isClosed_range

/-- Any continuous homomorphic section of `ideleNorm` is a closed embedding. -/
theorem isClosedEmbedding_section_ideleNorm (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (hs : Function.RightInverse s (ideleNorm (K := F))) :
    IsClosedEmbedding s :=
  hs.isClosedEmbedding continuous_ideleNorm s.continuous

/-- The image of any continuous homomorphic section of `ideleNorm` is closed. -/
theorem isClosed_range_section_ideleNorm (s : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (hs : Function.RightInverse s (ideleNorm (K := F))) :
    IsClosed (Set.range s) :=
  (isClosedEmbedding_section_ideleNorm F s hs).isClosed_range

/-- The canonical infinite section image $T_\infty$ is closed in
$\mathrm{GL}_1(\mathbb{A}_{F,\infty})$. -/
theorem isClosed_canonicalInfiniteSectionImage :
    IsClosed (canonicalInfiniteSectionImage F) :=
  isClosed_range_section_infiniteIdeleNorm F (canonicalInfiniteNormSection F)
    (infiniteIdeleNorm_canonicalInfiniteNormSection F)

/-- The canonical section image $T$ is closed in $\mathrm{GL}_1(\mathbb{A}_F)$. -/
theorem isClosed_canonicalSectionImage :
    IsClosed (canonicalSectionImage F) :=
  isClosed_range_section_ideleNorm F (canonicalIdeleNormSection F)
    (ideleNorm_canonicalIdeleNormSection F)

/-! ### Compactness of $\widehat{\mathcal{O}}_F^\times$ and discreteness of $F^\times$ -/

/-- The subgroup $\widehat{\mathcal{O}}_F^\times$ of everywhere-integral finite ideles is
compact. -/
theorem isCompact_integralUnits :
    IsCompact (FiniteAdeleRing.integralUnits (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)ˣ) := by
  have hO : IsCompact (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) :=
    FiniteAdeleRing.isCompact_integralAdeles
  have heq : (FiniteAdeleRing.integralUnits (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)ˣ) =
      Units.embedProduct (FiniteAdeleRing (𝓞 F) F) ⁻¹'
        ((FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) ×ˢ
          (MulOpposite.opHomeomorph.symm ⁻¹'
            (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)))) := by
    ext u
    simp only [SetLike.mem_coe, FiniteAdeleRing.integralUnits_eq_units_integralAdeles,
      Submonoid.mem_units_iff, Set.mem_preimage, Set.mem_prod,
      Units.embedProduct_apply, MulOpposite.opHomeomorph_symm_apply, MulOpposite.unop_op]
    rfl
  rw [heq]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hO.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hO))

/-- The principal ideles $F^\times$ form a discrete subgroup of $\mathrm{GL}_1(\mathbb{A}_F)$. -/
instance discreteTopology_idele_principalSubgroup :
    DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 F) F) := by
  let f : IdeleGroup.principalSubgroup (𝓞 F) F → AdeleRing.principalSubgroup (𝓞 F) F :=
    fun g ↦ ⟨(g.1 : 𝔸[F]), (IdeleGroup.mem_principalSubgroup_iff (𝓞 F) F g.1).mp g.2⟩
  have hf_cont : Continuous f :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun g₁ g₂ h ↦
    Subtype.ext <| Units.ext <| congrArg Subtype.val h
  refine discreteTopology_iff_isOpen_singleton.mpr fun g ↦ ?_
  have hpre : f ⁻¹' {f g} = {g} := by
    ext x
    exact hf_inj.eq_iff
  rw [← hpre]
  exact (isOpen_discrete {f g}).preimage hf_cont

/-- The principal ideles $F^\times$ form a closed subgroup of $\mathrm{GL}_1(\mathbb{A}_F)$. -/
theorem isClosed_idele_principalSubgroup :
    IsClosed (IdeleGroup.principalSubgroup (𝓞 F) F : Set (IdeleGroup (𝓞 F) F)) :=
  Subgroup.isClosed_of_discreteTopology

/-! ### Fundamental domains $E_0$, $E_F^1$, $E_\infty$, and $D_F$ -/

/-- The compact archimedean norm-one fundamental domain $E_0 \subseteq
\mathrm{GL}_1(\mathbb{A}_{F,\infty})$, cut out by the closure of the Minkowski fundamental cone
intersected with the norm-one surface. -/
def archUnitDomain : Set (InfiniteAdeleRing F)ˣ :=
  {u | InfiniteAdeleRing.ringEquiv_mixedSpace F (u : InfiniteAdeleRing F) ∈
      closure (mixedEmbedding.fundamentalCone.normLeOne F) ∧
    infiniteIdeleNorm F u = 1}

/-- The archimedean fundamental domain $E_0$ is compact. -/
theorem isCompact_archUnitDomain : IsCompact (archUnitDomain F) := by
  classical
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let S : Set (mixedSpace F) :=
    closure (fundamentalCone.normLeOne F) ∩ {x | mixedEmbedding.norm x = 1}
  have hS : IsCompact S :=
    (fundamentalCone.isBounded_normLeOne F).isCompact_closure.inter_right
      (isClosed_eq (mixedEmbedding.continuous_norm F) continuous_const)
  have hSunit (x : mixedSpace F) (hx : x ∈ S) : IsUnit x :=
    TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mpr (hx.2 ▸ one_ne_zero)
  let Sinv : Set (mixedSpace F) := Ring.inverse '' S
  have hSinv : IsCompact Sinv := hS.image_of_continuousOn fun x hx ↦
    (NormedRing.inverse_continuousAt (hSunit x hx).unit).continuousWithinAt
  have hC : IsCompact (e.symm '' S) :=
    hS.image (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F)
  have hD : IsCompact (e.symm '' Sinv) :=
    hSinv.image (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F)
  have heq : archUnitDomain F = Units.embedProduct (InfiniteAdeleRing F) ⁻¹'
      ((e.symm '' S) ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' (e.symm '' Sinv))) := by
    ext u
    simp only [archUnitDomain, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      Units.embedProduct_apply, MulOpposite.opHomeomorph_symm_apply, MulOpposite.unop_op]
    constructor
    · rintro ⟨hcone, hnorm⟩
      have hmn : mixedEmbedding.norm (e (u : InfiniteAdeleRing F)) = 1 := by
        rw [← coe_infiniteIdeleNorm_eq_mixedNorm, hnorm, Units.val_one, NNReal.coe_one]
      have hmem : e (u : InfiniteAdeleRing F) ∈ S := ⟨hcone, hmn⟩
      refine ⟨⟨e (u : InfiniteAdeleRing F), hmem, e.symm_apply_apply _⟩,
        ⟨Ring.inverse (e (u : InfiniteAdeleRing F)), ⟨_, hmem, rfl⟩, ?_⟩⟩
      rw [e.symm_apply_eq]
      exact Ring.inverse_unit (Units.map (e : InfiniteAdeleRing F →* mixedSpace F) u)
    · rintro ⟨⟨x, hxS, hxu⟩, _⟩
      have hx : e (u : InfiniteAdeleRing F) = x := by rw [← hxu, e.apply_symm_apply]
      refine ⟨hx ▸ hxS.1, Units.ext <| NNReal.eq ?_⟩
      rw [coe_infiniteIdeleNorm_eq_mixedNorm, hx, hxS.2, Units.val_one, NNReal.coe_one]
  rw [heq]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hC.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hD))

/-- Every element of $E_0$ has archimedean idele norm `1`. -/
theorem infiniteIdeleNorm_eq_one_of_mem_archUnitDomain {u : (InfiniteAdeleRing F)ˣ}
    (hu : u ∈ archUnitDomain F) : infiniteIdeleNorm F u = 1 :=
  hu.2

section ClassGroupRep

attribute [local instance] Classical.propDecidable

/-- A chosen norm-one idele representative of each ideal class in $\mathrm{Cl}(\mathcal{O}_F)$,
taking `1` for the trivial class. -/
def classGroupRep (c : ClassGroup (𝓞 F)) : IdeleGroup (𝓞 F) F :=
  if c = 1 then 1 else (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c).choose

end ClassGroupRep

/-- The chosen representative `classGroupRep F 1` of the trivial ideal class is `1`. -/
@[simp]
theorem classGroupRep_one : classGroupRep F 1 = 1 := by
  simp [classGroupRep]

/-- Every chosen class-group representative `classGroupRep F c` has idele norm `1`. -/
theorem ideleNorm_classGroupRep (c : ClassGroup (𝓞 F)) :
    ideleNorm (classGroupRep F c) = 1 := by
  classical
  by_cases hc : c = 1
  · subst hc
    simp
  · simp only [classGroupRep, ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    exact (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c).choose_spec.1

/-- The finite part of `classGroupRep F c` maps to `c` in the ideal class group. -/
theorem toClassGroup_toFiniteIdele_classGroupRep (c : ClassGroup (𝓞 F)) :
    FiniteAdeleRing.toClassGroup (𝓞 F) F
      (IdeleGroup.toFiniteIdele (𝓞 F) F (classGroupRep F c)) = c := by
  classical
  by_cases hc : c = 1
  · subst hc
    simp
  · simp only [classGroupRep, ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    exact (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c).choose_spec.2

/-- The identity infinite idele belongs to $E_0$. -/
theorem one_mem_archUnitDomain : (1 : (InfiniteAdeleRing F)ˣ) ∈ archUnitDomain F := by
  classical
  have h1 : (1 : mixedSpace F) ∈ fundamentalCone.normLeOne F := by
    refine ⟨⟨?_, by simp⟩, by simp⟩
    rw [Set.mem_preimage, mixedEmbedding.logMap_one]
    exact (ZSpan.mem_fundamentalDomain _).mpr fun _ ↦ by simp
  refine ⟨?_, map_one _⟩
  rw [Units.val_one, map_one]
  exact subset_closure h1

/-- The compact norm-one idelic fundamental domain
$E_F^1 = \bigcup_{c \in \mathrm{Cl}(\mathcal{O}_F)} g_c \cdot (E_0 \times
\widehat{\mathcal{O}}_F^\times) \subseteq \mathrm{GL}_1(\mathbb{A}_F)^1$. -/
def ideleNormOneDomain : Set (IdeleGroup (𝓞 F) F) :=
  ⋃ c : ClassGroup (𝓞 F),
    (classGroupRep F c * ·) ''
      ((IdeleGroup.ofInfiniteIdele (𝓞 F) F '' archUnitDomain F) *
        (IdeleGroup.ofFiniteIdele (𝓞 F) F ''
          (FiniteAdeleRing.integralUnits (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)ˣ)))

/-- The archimedean projection $E_\infty \subseteq \mathrm{GL}_1(\mathbb{A}_{F,\infty})$ of
$E_F^1$. -/
def infiniteNormOneDomain : Set (InfiniteAdeleRing F)ˣ :=
  toInfiniteIdele F '' ideleNormOneDomain F

/-- Concretely, $E_\infty$ is the finite union of the translates $g_{c,\infty} \cdot E_0$. -/
theorem infiniteNormOneDomain_eq_iUnion :
    infiniteNormOneDomain F =
      ⋃ c : ClassGroup (𝓞 F), (toInfiniteIdele F (classGroupRep F c) * ·) '' archUnitDomain F := by
  ext u
  simp only [infiniteNormOneDomain, ideleNormOneDomain, Set.mem_image, Set.mem_iUnion,
    Set.mem_mul, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨c, _, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨c, a, ha, ?_⟩
    rw [map_mul, map_mul, toInfiniteIdele_ofInfiniteIdele, toInfiniteIdele_ofFiniteIdele, mul_one]
  · rintro ⟨c, a, ha, rfl⟩
    refine ⟨classGroupRep F c *
        (IdeleGroup.ofInfiniteIdele (𝓞 F) F a * IdeleGroup.ofFiniteIdele (𝓞 F) F 1),
      ⟨c, _, ⟨_, ⟨a, ha, rfl⟩, _, ⟨1, one_mem _, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [map_mul, map_mul, toInfiniteIdele_ofInfiniteIdele, toInfiniteIdele_ofFiniteIdele, mul_one]

/-- The archimedean unit domain $E_0$ is contained in $E_\infty$. -/
theorem archUnitDomain_subset_infiniteNormOneDomain :
    archUnitDomain F ⊆ infiniteNormOneDomain F := by
  intro u hu
  rw [infiniteNormOneDomain_eq_iUnion]
  refine Set.mem_iUnion.mpr ⟨1, u, hu, ?_⟩
  dsimp only
  rw [classGroupRep_one, map_one, one_mul]

/-- The identity idele belongs to $E_F^1$. -/
theorem one_mem_ideleNormOneDomain : (1 : IdeleGroup (𝓞 F) F) ∈ ideleNormOneDomain F := by
  have ha : (1 : IdeleGroup (𝓞 F) F) ∈
      IdeleGroup.ofInfiniteIdele (𝓞 F) F '' archUnitDomain F :=
    ⟨1, one_mem_archUnitDomain F, map_one _⟩
  have hb : (1 : IdeleGroup (𝓞 F) F) ∈
      IdeleGroup.ofFiniteIdele (𝓞 F) F ''
        (FiniteAdeleRing.integralUnits (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)ˣ) :=
    ⟨1, one_mem _, map_one _⟩
  have h1 : (1 : IdeleGroup (𝓞 F) F) ∈
      (IdeleGroup.ofInfiniteIdele (𝓞 F) F '' archUnitDomain F) *
        (IdeleGroup.ofFiniteIdele (𝓞 F) F ''
          (FiniteAdeleRing.integralUnits (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)ˣ)) := by
    simpa only [one_mul] using Set.mul_mem_mul ha hb
  refine Set.mem_iUnion.mpr ⟨1, 1, h1, ?_⟩
  dsimp only
  rw [classGroupRep_one, mul_one]

/-- The identity infinite idele belongs to $E_\infty$. -/
theorem one_mem_infiniteNormOneDomain :
    (1 : (InfiniteAdeleRing F)ˣ) ∈ infiniteNormOneDomain F :=
  archUnitDomain_subset_infiniteNormOneDomain F (one_mem_archUnitDomain F)

/-- The norm-one idelic fundamental domain $E_F^1$ is compact. -/
theorem isCompact_ideleNormOneDomain : IsCompact (ideleNormOneDomain F) := by
  have hbase : IsCompact
      ((IdeleGroup.ofInfiniteIdele (𝓞 F) F '' archUnitDomain F) *
        (IdeleGroup.ofFiniteIdele (𝓞 F) F ''
          (FiniteAdeleRing.integralUnits (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)ˣ))) :=
    ((isCompact_archUnitDomain F).image (continuous_ofInfiniteIdele F)).mul
      ((isCompact_integralUnits F).image (continuous_ofFiniteIdele F))
  exact isCompact_iUnion fun c ↦ hbase.image (continuous_const.mul continuous_id)

/-- The archimedean projection $E_\infty$ of $E_F^1$ is compact (hence relatively compact). -/
theorem isCompact_infiniteNormOneDomain : IsCompact (infiniteNormOneDomain F) :=
  (isCompact_ideleNormOneDomain F).image (continuous_toInfiniteIdele F)

/-- The archimedean projection $E_\infty$ is relatively compact in
$\mathrm{GL}_1(\mathbb{A}_{F,\infty})$. -/
theorem isCompact_closure_infiniteNormOneDomain :
    IsCompact (closure (infiniteNormOneDomain F)) := by
  rw [(isCompact_infiniteNormOneDomain F).isClosed.closure_eq]
  exact isCompact_infiniteNormOneDomain F

/-- Every element of $E_F^1$ has idele norm `1`. -/
theorem ideleNorm_eq_one_of_mem_ideleNormOneDomain {g : IdeleGroup (𝓞 F) F}
    (hg : g ∈ ideleNormOneDomain F) : ideleNorm g = 1 := by
  rcases Set.mem_iUnion.mp hg with ⟨c, -, ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
  rw [map_mul, map_mul, ideleNorm_classGroupRep, ideleNorm_ofFiniteIdele_of_mem_integralUnits F hv]
  change 1 * (infiniteIdeleNorm F u * 1) = 1
  rw [hu.2, mul_one, one_mul]

/-- The finite projection of $E_F^1$ is compact in $(\mathbb{A}_{F,f})^\times$. -/
theorem isCompact_toFiniteIdele_ideleNormOneDomain :
    IsCompact (IdeleGroup.toFiniteIdele (𝓞 F) F '' ideleNormOneDomain F) :=
  (isCompact_ideleNormOneDomain F).image (continuous_toFiniteIdele F)

/-- Multiplying $E_F^1$ by the range of any lifted archimedean norm section does not change the
image under the finite-idele projection. -/
theorem image_toFiniteIdele_range_liftInfiniteNormSection_mul_ideleNormOneDomain
    (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 F) F ''
        (Set.range (liftInfiniteNormSection F τ) * ideleNormOneDomain F) =
      IdeleGroup.toFiniteIdele (𝓞 F) F '' ideleNormOneDomain F := by
  ext v
  constructor
  · rintro ⟨_, ⟨_, ⟨t, rfl⟩, e, he, rfl⟩, rfl⟩
    refine ⟨e, he, ?_⟩
    rw [map_mul, toFiniteIdele_liftInfiniteNormSection, one_mul]
  · rintro ⟨e, he, rfl⟩
    refine ⟨liftInfiniteNormSection F τ 1 * e, Set.mul_mem_mul ⟨1, rfl⟩ he, ?_⟩
    rw [map_mul, toFiniteIdele_liftInfiniteNormSection, one_mul]

/-- The infinite projection of $\tilde{\tau}(\mathbb{R}_{>0}) \cdot E_F^1$ equals
$\tau(\mathbb{R}_{>0}) \cdot E_\infty$. -/
theorem image_toInfiniteIdele_range_liftInfiniteNormSection_mul_ideleNormOneDomain
    (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ) :
    toInfiniteIdele F ''
        (Set.range (liftInfiniteNormSection F τ) * ideleNormOneDomain F) =
      Set.range τ * infiniteNormOneDomain F := by
  ext u
  constructor
  · rintro ⟨_, ⟨_, ⟨t, rfl⟩, e, he, rfl⟩, rfl⟩
    rw [map_mul, toInfiniteIdele_liftInfiniteNormSection]
    exact Set.mul_mem_mul ⟨t, rfl⟩ ⟨e, he, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, _, ⟨e, he, rfl⟩, rfl⟩
    refine ⟨liftInfiniteNormSection F τ t * e, Set.mul_mem_mul ⟨t, rfl⟩ he, ?_⟩
    rw [map_mul, toInfiniteIdele_liftInfiniteNormSection]

/-- For a compact set $K \subseteq \mathbb{R}_{>0}$, $\tilde{\tau}(K) \cdot E_F^1$ is compact in
$\mathrm{GL}_1(\mathbb{A}_F)$. -/
theorem isCompact_liftSection_mul_ideleNormOneDomain
    (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ) {K : Set ℝ≥0ˣ} (hK : IsCompact K) :
    IsCompact ((liftInfiniteNormSection F τ '' K) * ideleNormOneDomain F) :=
  (hK.image (liftInfiniteNormSection F τ).continuous).mul (isCompact_ideleNormOneDomain F)

/-- Multiplying $E_F^1$ by the canonical diagonal norm section $T = s_F(\mathbb{R}_{>0})$ does
not change the image under the finite-idele projection. -/
theorem image_toFiniteIdele_section_mul_ideleNormOneDomain :
    IdeleGroup.toFiniteIdele (𝓞 F) F '' (canonicalSectionImage F * ideleNormOneDomain F) =
      IdeleGroup.toFiniteIdele (𝓞 F) F '' ideleNormOneDomain F :=
  image_toFiniteIdele_range_liftInfiniteNormSection_mul_ideleNormOneDomain F
    (canonicalInfiniteNormSection F)

private lemma ringEquiv_mixedSpace_mul_unitEmbedding (z : IdeleGroup (𝓞 F) F) (u : (𝓞 F)ˣ) :
    InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((z * IdeleGroup.unitEmbedding (𝓞 F) F
        (Units.map (algebraMap (𝓞 F) F) u) : 𝔸[F]).1) =
      u • InfiniteAdeleRing.ringEquiv_mixedSpace F (z : 𝔸[F]).1 := by
  rw [unitSMul_smul, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, ← map_mul,
    IdeleGroup.val_unitEmbedding_apply, AdeleRing.fst_mul, mul_comm]
  refine congrArg _ (congrArg (· * _) (funext fun w ↦ ?_))
  rw [AdeleRing.algebraMap_fst_apply, InfiniteAdeleRing.algebraMap_apply, Units.coe_map,
    MonoidHom.coe_ofClass]

/-- Every norm-one idele is a principal-idele translate of an element of $E_F^1$. -/
theorem exists_principal_mul_mem_ideleNormOneDomain {g : IdeleGroup (𝓞 F) F}
    (hg : ideleNorm g = 1) :
    ∃ γ : Fˣ, ∃ e ∈ ideleNormOneDomain F,
      g = IdeleGroup.unitEmbedding (𝓞 F) F γ * e := by
  classical
  set c := FiniteAdeleRing.toClassGroup (𝓞 F) F (IdeleGroup.toFiniteIdele (𝓞 F) F g)
  have hker : IdeleGroup.toFiniteIdele (𝓞 F) F (g * (classGroupRep F c)⁻¹) ∈
      FiniteAdeleRing.integralUnits (𝓞 F) F ⊔
        (FiniteAdeleRing.unitEmbedding (𝓞 F) F).range := by
    rw [← FiniteAdeleRing.ker_toClassGroup, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
      map_inv, toClassGroup_toFiniteIdele_classGroupRep, mul_inv_cancel]
  obtain ⟨f, hf, _, ⟨y, rfl⟩, hfy⟩ := Subgroup.mem_sup.mp hker
  set z := g * (classGroupRep F c)⁻¹ * (IdeleGroup.unitEmbedding (𝓞 F) F y)⁻¹
  have hz1 : ideleNorm z = 1 := by simp [z, hg, ideleNorm_classGroupRep]
  have hzf : IdeleGroup.toFiniteIdele (𝓞 F) F z ∈ FiniteAdeleRing.integralUnits (𝓞 F) F := by
    rw [map_mul, map_inv, IdeleGroup.toFiniteIdele_unitEmbedding, ← hfy, mul_inv_cancel_right]
    exact hf
  have hnorm : mixedEmbedding.norm
      (InfiniteAdeleRing.ringEquiv_mixedSpace F (z : 𝔸[F]).1) = 1 := by
    rw [mixedEmbedding_norm_eq_ideleNorm (K := F) hzf, hz1, Units.val_one, NNReal.coe_one]
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (hnorm ▸ one_ne_zero)
  set z' := z * IdeleGroup.unitEmbedding (𝓞 F) F (Units.map (algebraMap (𝓞 F) F) u)
  have hz'1 : ideleNorm z' = 1 := by simp [z', hz1]
  have hz'f : IdeleGroup.toFiniteIdele (𝓞 F) F z' ∈ FiniteAdeleRing.integralUnits (𝓞 F) F := by
    rw [map_mul, IdeleGroup.toFiniteIdele_unitEmbedding]
    exact mul_mem hzf (FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u)
  have hz'inf : toInfiniteIdele F z' ∈ archUnitDomain F := by
    refine ⟨?_, ?_⟩
    · have he : InfiniteAdeleRing.ringEquiv_mixedSpace F (z' : 𝔸[F]).1 =
          u • InfiniteAdeleRing.ringEquiv_mixedSpace F (z : 𝔸[F]).1 := by
        simpa only [z', Units.val_mul] using ringEquiv_mixedSpace_mul_unitEmbedding F z u
      rw [coe_toInfiniteIdele, he]
      refine subset_closure ⟨hu, ?_⟩
      change mixedEmbedding.norm (u • InfiniteAdeleRing.ringEquiv_mixedSpace F (z : 𝔸[F]).1) ≤ 1
      rw [← he, mixedEmbedding_norm_eq_ideleNorm (K := F) hz'f, hz'1, Units.val_one, NNReal.coe_one]
    · rw [infiniteIdeleNorm_toInfiniteIdele_eq_ideleNorm F hz'f, hz'1]
  refine ⟨y * (Units.map (algebraMap (𝓞 F) F) u)⁻¹, classGroupRep F c * z', ?_, ?_⟩
  · refine Set.mem_iUnion.mpr ⟨c, z', ?_, rfl⟩
    rw [← ofInfiniteIdele_mul_ofFiniteIdele F z']
    exact Set.mul_mem_mul ⟨toInfiniteIdele F z', hz'inf, rfl⟩
      ⟨IdeleGroup.toFiniteIdele (𝓞 F) F z', hz'f, rfl⟩
  · simp only [z', z, map_mul, map_inv]
    calc g = g * ((classGroupRep F c)⁻¹ * classGroupRep F c) *
          ((IdeleGroup.unitEmbedding (𝓞 F) F y)⁻¹ * IdeleGroup.unitEmbedding (𝓞 F) F y) *
          ((IdeleGroup.unitEmbedding (𝓞 F) F (Units.map (algebraMap (𝓞 F) F) u))⁻¹ *
            IdeleGroup.unitEmbedding (𝓞 F) F (Units.map (algebraMap (𝓞 F) F) u)) := by simp
      _ = IdeleGroup.unitEmbedding (𝓞 F) F y *
          (IdeleGroup.unitEmbedding (𝓞 F) F (Units.map (algebraMap (𝓞 F) F) u))⁻¹ *
          (classGroupRep F c * (g * (classGroupRep F c)⁻¹ *
            (IdeleGroup.unitEmbedding (𝓞 F) F y)⁻¹ *
            IdeleGroup.unitEmbedding (𝓞 F) F (Units.map (algebraMap (𝓞 F) F) u))) := by
        ac_rfl

/-- Every idele factors as $g = \gamma \cdot \tilde{\tau}(t) \cdot e$ with $\gamma \in F^\times$,
$t = \|g\| \in \mathbb{R}_{>0}$, and $e \in E_F^1$, for any continuous homomorphic section $\tau$
of the archimedean idele norm. -/
theorem exists_principal_mul_liftSection_mul_ideleNormOneDomain
    (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ) (hτ : Function.RightInverse τ (infiniteIdeleNorm F))
    (g : IdeleGroup (𝓞 F) F) :
    ∃ γ : Fˣ, ∃ e ∈ ideleNormOneDomain F,
      g = IdeleGroup.unitEmbedding (𝓞 F) F γ *
        (liftInfiniteNormSection F τ (ideleNorm g) * e) := by
  have h1 : ideleNorm ((liftInfiniteNormSection F τ (ideleNorm g))⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, ideleNorm_liftInfiniteNormSection F τ hτ, inv_mul_cancel]
  obtain ⟨γ, e, he, hge⟩ := exists_principal_mul_mem_ideleNormOneDomain F h1
  refine ⟨γ, e, he, ?_⟩
  have h := congrArg (liftInfiniteNormSection F τ (ideleNorm g) * ·) hge
  simp only [mul_inv_cancel_left] at h
  exact h.trans (mul_left_comm _ _ _)

/-- Every idele factors as $g = \gamma \cdot s_F(t) \cdot e$ with $\gamma \in F^\times$,
$t = \|g\| \in \mathbb{R}_{>0}$, and $e \in E_F^1$. -/
theorem exists_principal_mul_section_mul_ideleNormOneDomain (g : IdeleGroup (𝓞 F) F) :
    ∃ γ : Fˣ, ∃ e ∈ ideleNormOneDomain F,
      g = IdeleGroup.unitEmbedding (𝓞 F) F γ *
        (canonicalIdeleNormSection F (ideleNorm g) * e) :=
  exists_principal_mul_liftSection_mul_ideleNormOneDomain F (canonicalInfiniteNormSection F)
    (infiniteIdeleNorm_canonicalInfiniteNormSection F) g

/-- The compact fundamental domain $D_F \subseteq \mathbb{A}_F$ for $\mathbb{A}_F / F$, given by
the product of the closed Minkowski parallelepiped with the integral finite adeles
$\widehat{\mathcal{O}}_F$. -/
def adeleFundamentalDomain : Set 𝔸[F] :=
  ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm ''
      parallelepiped (mixedEmbedding.latticeBasis F)) ×ˢ
    (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set 𝔸ᶠ[F])

/-- `0` belongs to the adelic fundamental domain $D_F$. -/
theorem zero_mem_adeleFundamentalDomain : (0 : 𝔸[F]) ∈ adeleFundamentalDomain F := by
  have h0 : (0 : mixedSpace F) ∈ parallelepiped (mixedEmbedding.latticeBasis F) :=
    (mem_parallelepiped_iff _ _).mpr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  exact Set.mem_prod.mpr ⟨⟨0, h0, map_zero _⟩, zero_mem _⟩

/-- Membership characterization for the adelic fundamental domain $D_F$. -/
theorem mem_adeleFundamentalDomain {a : 𝔸[F]} :
    a ∈ adeleFundamentalDomain F ↔
      a.1 ∈ (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm ''
        parallelepiped (mixedEmbedding.latticeBasis F) ∧
      a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F :=
  Iff.rfl

/-- The adelic fundamental domain $D_F$ is compact. -/
theorem isCompact_adeleFundamentalDomain : IsCompact (adeleFundamentalDomain F) := by
  classical
  let b := mixedEmbedding.latticeBasis F
  have he : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm :=
    InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F
  exact (b.parallelepiped.isCompact.image he).prod FiniteAdeleRing.isCompact_integralAdeles

/-- Every adele translates by a diagonal element of $F$ into $D_F$. -/
theorem exists_sub_algebraMap_mem_adeleFundamentalDomain (a : 𝔸[F]) :
    ∃ x : F, a - algebraMap F 𝔸[F] x ∈ adeleFundamentalDomain F := by
  classical
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let a' : F∞ × 𝔸ᶠ[F] := a
  obtain ⟨x, hx⟩ :=
    FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers a'.2
  obtain ⟨y, hy⟩ := InfiniteAdeleRing.exists_sub_algebraMap_integer_mem_parallelepiped F
    (a'.1 - algebraMap F F∞ x)
  refine ⟨x + algebraMap (𝓞 F) F y, Set.mem_prod.mpr ⟨⟨_, hy, ?_⟩, ?_⟩⟩
  · change e.symm _ = a'.1 - algebraMap F F∞ (x + algebraMap (𝓞 F) F y)
    rw [e.symm_apply_apply, map_add]
    abel
  · exact FiniteAdeleRing.sub_algebraMap_add_algebraMap_mem_integralAdeles
      (FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ by
        rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.algebraMap_apply]
        exact hx v) y

/-! ### Finite-translate covering of compact subsets -/

/-- Any compact subset $Z_1 \subseteq \mathrm{GL}_1(\mathbb{A}_F)$ is covered by finitely many
$F^\times$-translates of $(\tilde{\tau}(K) \cdot E_F^1)$ for $K = \|Z_1\| \subseteq
\mathbb{R}_{>0}$, for any continuous homomorphic section $\tau$ of `infiniteIdeleNorm`. -/
theorem exists_finset_subset_iUnion_liftSection_mul_ideleNormOneDomain
    (τ : ℝ≥0ˣ →ₜ* (InfiniteAdeleRing F)ˣ) (hτ : Function.RightInverse τ (infiniteIdeleNorm F))
    {Z₁ : Set (IdeleGroup (𝓞 F) F)} (hZ₁ : IsCompact Z₁) :
    ∃ (K : Set ℝ≥0ˣ) (S : Finset Fˣ), IsCompact K ∧
      Z₁ ⊆ ⋃ γ ∈ S, (IdeleGroup.unitEmbedding (𝓞 F) F γ * ·) ''
        ((liftInfiniteNormSection F τ '' K) * ideleNormOneDomain F) := by
  classical
  let K : Set ℝ≥0ˣ := ideleNorm '' Z₁
  have hK : IsCompact K := hZ₁.image continuous_ideleNorm
  let B : Set (IdeleGroup (𝓞 F) F) :=
    (liftInfiniteNormSection F τ '' K) * ideleNormOneDomain F
  have hB : IsCompact B :=
    (hK.image (liftInfiniteNormSection F τ).continuous).mul (isCompact_ideleNormOneDomain F)
  have hfin_sub :
      ((Z₁ * B⁻¹) ∩
        (IdeleGroup.principalSubgroup (𝓞 F) F : Set (IdeleGroup (𝓞 F) F))).Finite := by
    have hcomp' : IsCompact
        (((↑) : IdeleGroup.principalSubgroup (𝓞 F) F → IdeleGroup (𝓞 F) F) ⁻¹' (Z₁ * B⁻¹)) :=
      (isClosed_idele_principalSubgroup F).isClosedEmbedding_subtypeVal.isCompact_preimage
        (hZ₁.mul hB.inv)
    have hfin' := hcomp'.finite_of_discrete
    have himg := hfin'.image ((↑) : IdeleGroup.principalSubgroup (𝓞 F) F → IdeleGroup (𝓞 F) F)
    rwa [Set.image_preimage_eq_inter_range, Subtype.range_coe] at himg
  have hinj : Function.Injective (IdeleGroup.unitEmbedding (𝓞 F) F) := fun x y h ↦
    Units.ext <| (AdeleRing.algebraMap_injective (𝓞 F) F) <| by
      have := congrArg Units.val h
      simpa only [IdeleGroup.val_unitEmbedding_apply] using this
  let T : Set Fˣ := IdeleGroup.unitEmbedding (𝓞 F) F ⁻¹'
    ((Z₁ * B⁻¹) ∩ (IdeleGroup.principalSubgroup (𝓞 F) F : Set (IdeleGroup (𝓞 F) F)))
  have hT : T.Finite := hfin_sub.preimage hinj.injOn
  refine ⟨K, hT.toFinset, hK, fun g hg ↦ ?_⟩
  obtain ⟨γ, e, he, hge⟩ :=
    exists_principal_mul_liftSection_mul_ideleNormOneDomain F τ hτ g
  set b := liftInfiniteNormSection F τ (ideleNorm g) * e
  have hb : b ∈ B := Set.mul_mem_mul ⟨ideleNorm g, ⟨g, hg, rfl⟩, rfl⟩ he
  have hγT : γ ∈ T := by
    refine ⟨?_, ⟨γ, rfl⟩⟩
    refine ⟨g, hg, b⁻¹, Set.mem_inv.mpr (by simpa using hb), ?_⟩
    dsimp only
    rw [hge, mul_inv_cancel_right]
  exact Set.mem_iUnion₂.mpr ⟨γ, hT.mem_toFinset.mpr hγT, b, hb, hge.symm⟩

/-- Any compact subset $Z_1 \subseteq \mathrm{GL}_1(\mathbb{A}_F)$ is covered by finitely many
$F^\times$-translates of $(s_F(K) \cdot E_F^1)$ for a compact subset
$K \subseteq \mathbb{R}_{>0}$. -/
theorem exists_finset_subset_iUnion_section_mul_ideleNormOneDomain
    {Z₁ : Set (IdeleGroup (𝓞 F) F)} (hZ₁ : IsCompact Z₁) :
    ∃ (K : Set ℝ≥0ˣ) (S : Finset Fˣ), IsCompact K ∧
      Z₁ ⊆ ⋃ γ ∈ S, (IdeleGroup.unitEmbedding (𝓞 F) F γ * ·) ''
        ((canonicalIdeleNormSection F '' K) * ideleNormOneDomain F) :=
  exists_finset_subset_iUnion_liftSection_mul_ideleNormOneDomain F
    (canonicalInfiniteNormSection F) (infiniteIdeleNorm_canonicalInfiniteNormSection F) hZ₁

/-- Any compact subset $Z_2 \subseteq \mathbb{A}_F$ is covered by finitely many $F$-translates of
the compact adelic fundamental domain $D_F$. -/
theorem exists_finset_subset_iUnion_adeleFundamentalDomain
    {Z₂ : Set 𝔸[F]} (hZ₂ : IsCompact Z₂) :
    ∃ S : Finset F,
      Z₂ ⊆ ⋃ a ∈ S, (algebraMap F 𝔸[F] a + ·) '' adeleFundamentalDomain F := by
  classical
  have hD : IsCompact (adeleFundamentalDomain F) := isCompact_adeleFundamentalDomain F
  have hdiff : IsCompact (Z₂ - adeleFundamentalDomain F) := by
    rw [sub_eq_add_neg]
    exact hZ₂.add hD.neg
  have hfin_sub :
      ((Z₂ - adeleFundamentalDomain F) ∩
        (AdeleRing.principalSubgroup (𝓞 F) F : Set 𝔸[F])).Finite := by
    have hcomp' : IsCompact
        (((↑) : AdeleRing.principalSubgroup (𝓞 F) F → 𝔸[F]) ⁻¹'
          (Z₂ - adeleFundamentalDomain F)) :=
      (isClosed_principalSubgroup F).isClosedEmbedding_subtypeVal.isCompact_preimage hdiff
    have hfin' := hcomp'.finite_of_discrete
    have himg := hfin'.image ((↑) : AdeleRing.principalSubgroup (𝓞 F) F → 𝔸[F])
    rwa [Set.image_preimage_eq_inter_range, Subtype.range_coe] at himg
  let T : Set F := algebraMap F 𝔸[F] ⁻¹'
    ((Z₂ - adeleFundamentalDomain F) ∩ (AdeleRing.principalSubgroup (𝓞 F) F : Set 𝔸[F]))
  have hT : T.Finite := hfin_sub.preimage (AdeleRing.algebraMap_injective (𝓞 F) F).injOn
  refine ⟨hT.toFinset, fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem_adeleFundamentalDomain F x
  have haT : a ∈ T := by
    refine ⟨?_, ⟨a, rfl⟩⟩
    refine ⟨x, hx, x - algebraMap F 𝔸[F] a, ha, ?_⟩
    dsimp only
    abel
  exact Set.mem_iUnion₂.mpr ⟨a, hT.mem_toFinset.mpr haT, x - algebraMap F 𝔸[F] a, ha, by
    dsimp only; abel⟩

/-! ### Uniform denominators and fractional ideals for compact finite-adele sets -/

/-- Every compact subset of the finite adele ring admits a uniform nonzero denominator in
$\mathcal{O}_F$ clearing it into $\widehat{\mathcal{O}}_F$. -/
theorem exists_nonZeroDivisor_mul_mem_integralAdeles_of_isCompact
    {C : Set (FiniteAdeleRing (𝓞 F) F)} (hC : IsCompact C) :
    ∃ b ∈ (𝓞 F)⁰, ∀ a ∈ C,
      a * algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) b ∈
        FiniteAdeleRing.integralAdeles (𝓞 F) F := by
  classical
  let U : (𝓞 F)⁰ → Set (FiniteAdeleRing (𝓞 F) F) := fun b ↦
    {a | a * algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) b.1 ∈
      FiniteAdeleRing.integralAdeles (𝓞 F) F}
  have hU_open (b : (𝓞 F)⁰) : IsOpen (U b) :=
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F).preimage
      (continuous_id.mul continuous_const)
  have hcover : C ⊆ ⋃ b : (𝓞 F)⁰, U b := fun a _ ↦ by
    obtain ⟨b, hb0, hb⟩ := FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles a
    exact Set.mem_iUnion.mpr ⟨⟨b, hb0⟩, hb⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover U hU_open hcover
  refine ⟨∏ b ∈ s, b.1, prod_mem fun b _ ↦ b.2, fun a ha ↦ ?_⟩
  obtain ⟨b, hbs, hab⟩ := Set.mem_iUnion₂.mp (hs ha)
  rw [← Finset.mul_prod_erase _ _ hbs, map_mul, ← mul_assoc]
  exact mul_mem hab ((FiniteAdeleRing.integralAdeles (𝓞 F) F).algebraMap_mem _)

/-- Every compact subset $C \subseteq \mathbb{A}_{F,f}$ meets the diagonal copy of $F$ inside a
single invertible fractional ideal $I$. -/
theorem exists_fractionalIdeal_of_isCompact_finite
    {C : Set (FiniteAdeleRing (𝓞 F) F)} (hC : IsCompact C) :
    ∃ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ, ∀ ξ : F,
      algebraMap F (FiniteAdeleRing (𝓞 F) F) ξ ∈ C →
        ξ ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨b, hb0, hb⟩ := exists_nonZeroDivisor_mul_mem_integralAdeles_of_isCompact F hC
  have hb_ne : algebraMap (𝓞 F) F b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb0
  let u : Fˣ := Units.mk0 (algebraMap (𝓞 F) F b) hb_ne
  refine ⟨(toPrincipalIdeal (𝓞 F) F u)⁻¹, fun ξ hξ ↦ ?_⟩
  have hmul : algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ * algebraMap (𝓞 F) F b) ∈
      FiniteAdeleRing.integralAdeles (𝓞 F) F := by
    rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 F) F]
    exact hb _ hξ
  obtain ⟨r, hr⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 F) _).mp hmul
  rw [Units.val_inv_eq_inv_val, coe_toPrincipalIdeal, FractionalIdeal.spanSingleton_inv]
  refine (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mpr ⟨r, ?_⟩
  rw [Algebra.smul_def, Units.val_mk0, mul_inv_eq_iff_eq_mul₀ hb_ne]
  exact hr

/-- For compact sets $C, X_f \subseteq \mathbb{A}_{F,f}$ and
$G_f \subseteq (\mathbb{A}_{F,f})^\times$, there is a single invertible fractional ideal $I$
containing every $\xi \in F$ for which $g_f(\xi + x_f) \in C$ for some $g_f \in G_f$ and
$x_f \in X_f$. -/
theorem exists_fractionalIdeal_of_isCompact_mul_add
    {C : Set (FiniteAdeleRing (𝓞 F) F)} (hC : IsCompact C)
    {Gf : Set (FiniteAdeleRing (𝓞 F) F)ˣ} (hGf : IsCompact Gf)
    {Xf : Set (FiniteAdeleRing (𝓞 F) F)} (hXf : IsCompact Xf) :
    ∃ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ, ∀ g ∈ Gf, ∀ x ∈ Xf, ∀ ξ : F,
      (g : FiniteAdeleRing (𝓞 F) F) *
          (algebraMap F (FiniteAdeleRing (𝓞 F) F) ξ + x) ∈ C →
        ξ ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  have hGf_inv : IsCompact (((↑) : (FiniteAdeleRing (𝓞 F) F)ˣ → FiniteAdeleRing (𝓞 F) F) ''
      Gf⁻¹) := hGf.inv.image Units.continuous_val
  have hK : IsCompact
      ((((↑) : (FiniteAdeleRing (𝓞 F) F)ˣ → FiniteAdeleRing (𝓞 F) F) '' Gf⁻¹) * C - Xf) := by
    rw [sub_eq_add_neg]
    exact (hGf_inv.mul hC).add hXf.neg
  obtain ⟨I, hI⟩ := exists_fractionalIdeal_of_isCompact_finite F hK
  refine ⟨I, fun g hg x hx ξ hmem ↦ hI ξ ?_⟩
  refine ⟨((g⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) *
      ((g : FiniteAdeleRing (𝓞 F) F) *
        (algebraMap F (FiniteAdeleRing (𝓞 F) F) ξ + x)),
    Set.mul_mem_mul ⟨g⁻¹, Set.mem_inv.mpr (by simpa using hg), rfl⟩ hmem, x, hx, ?_⟩
  dsimp only
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, add_sub_cancel_right]

end NumberField.AdelicTheta
