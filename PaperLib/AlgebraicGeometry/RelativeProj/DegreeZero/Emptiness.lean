module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic

import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Emptiness Characterizations and Separating Witnesses for Relative `Proj`

Let `X` be a scheme and let `A` be an `ℕ`-graded commutative `𝒪_X`-algebra whose homogeneous
components `A.X n` are quasi-coherent. This module characterizes emptiness of `A.relativeProj` by
nilpotence of all positive-degree homogeneous sections over affine opens of `X` (equivalently
`A(U)_+ ≤ √(0)` on every affine open `U`), deduces emptiness whenever `A.X n` is a zero
`𝒪_X`-module for all `n > 0`, establishes `Proj_X(Sym_{𝒪_X}(𝒪_X)) ≅ X`, and exhibits separating
emptiness/nonemptiness witnesses over nonempty schemes and `Spec (.of R)` for nontrivial
commutative rings `R` (in particular `Spec (.of ℤ)`).

## Main declarations

* `CategoryTheory.CommMon.isEmpty_relativeProj_iff_irrelevant_le_radical_bot`,
  `CategoryTheory.CommMon.isEmpty_relativeProj_iff_forall_isNilpotent`,
  `CategoryTheory.CommMon.isEmpty_relativeProj_of_isZero_pos`: emptiness characterizations and
  vanishing-positive-degree criterion for `Proj_X(A)`.
* In `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra`:
  `concentratedZero`, `concentratedZero_obj_X_zero`, `concentratedZero_obj_X_succ`,
  `isZero_concentratedZero_obj_X_of_pos`, `isEmpty_relativeProj_concentratedZero`:
  the degree-zero concentrated algebra `𝒪_X` and its empty relative `Proj`.
* In `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra`:
  `isIso_relativeProjToBase_gradedSymmetricAlgebra_unit`,
  `relativeProjGradedSymmetricAlgebraUnitIso`,
  `relativeProjGradedSymmetricAlgebraUnitIso_hom`,
  `nonempty_relativeProj_gradedSymmetricAlgebra_unit_of_nonempty`,
  `nonempty_relativeProj_gradedSymmetricAlgebra_unit_specInt`,
  `exists_isEmpty_and_nonempty_iso_relativeProj_spec`,
  `exists_isEmpty_and_nonempty_iso_relativeProj_specInt`:
  the isomorphism `Proj_X(Sym_{𝒪_X}(𝒪_X)) ≅ X` and separating emptiness/nonemptiness witnesses
  over nonempty bases, `Spec (.of R)`, and `Spec (.of ℤ)`.
-/

public section

open CategoryTheory Limits MonoidalCategory DirectSum
open scoped ZeroObject

universe u

namespace CategoryTheory.CommMon

open _root_.AlgebraicGeometry

noncomputable section Emptiness

private theorem isEmpty_proj_iff_irrelevant_le_radical_bot {R B : Type u} [CommRing R]
    [CommRing B] [Algebra R B] (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] :
    IsEmpty (Proj ℬ) ↔ HomogeneousIdeal.irrelevant ℬ ≤ (⊥ : HomogeneousIdeal ℬ).radical := by
  change IsEmpty (ProjectiveSpectrum ℬ) ↔ _
  constructor
  · intro h x hx
    have hmem : x ∈ (⊥ : HomogeneousIdeal ℬ).toIdeal.radical :=
      ProjectiveSpectrum.mem_radical_of_zeroLocus_subset
        (⊥ : HomogeneousIdeal ℬ).isHomogeneous hx fun p _ ↦ h.elim p
    rwa [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.coe_radical]
  · intro hle
    refine ⟨fun p ↦ p.not_irrelevant_le (hle.trans fun x hx ↦ ?_)⟩
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.coe_radical] at hx
    exact p.isPrime.radical_le_iff.mpr bot_le hx

private theorem isEmpty_proj_iff_forall_isNilpotent {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] :
    IsEmpty (Proj ℬ) ↔ ∀ d > 0, ∀ a ∈ ℬ d, IsNilpotent a := by
  rw [isEmpty_proj_iff_irrelevant_le_radical_bot, HomogeneousIdeal.irrelevant_le]
  refine forall₂_congr fun d _ ↦ ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · have hx : a ∈ (⊥ : HomogeneousIdeal ℬ).radical := h ha
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.coe_radical, HomogeneousIdeal.toIdeal_bot]
      at hx
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, Ideal.mem_bot.mp hn⟩
  · obtain ⟨n, hn⟩ := h a ha
    change a ∈ (⊥ : HomogeneousIdeal ℬ).radical
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.coe_radical, HomogeneousIdeal.toIdeal_bot]
    exact ⟨n, Ideal.mem_bot.mpr hn⟩

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]

/-- **Emptiness of relative `Proj` (radical form)**: `A.relativeProj` is empty if and only if on
every affine open `U` of `X`, the irrelevant ideal of `⨁ n, Γ(A.X n, U)` is contained in the
radical of `⊥`. -/
theorem isEmpty_relativeProj_iff_irrelevant_le_radical_bot :
    IsEmpty A.relativeProj ↔
      ∀ U : X.Opens, IsAffineOpen U →
        HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
          (⊥ : HomogeneousIdeal (A.gradedSectionsGrading U)).radical := by
  constructor
  · intro h U hU
    rw [← isEmpty_proj_iff_irrelevant_le_radical_bot]
    exact Function.isEmpty (A.relativeProjCover.f ⟨U, hU⟩)
  · intro h
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨y, -⟩ := A.relativeProjCover.covers x
    exact ((isEmpty_proj_iff_irrelevant_le_radical_bot
      (A.gradedSectionsGrading (A.relativeProjCover.idx x).toOpens)).mpr
      (h _ (A.relativeProjCover.idx x).2)).false y

/-- **Emptiness of relative `Proj` (nilpotence form)**: `A.relativeProj` is empty if and only if
for every affine open `U` of `X`, every `d > 0`, and every homogeneous section
`a ∈ A.gradedSectionsGrading U d`, the element `a` is nilpotent in `⨁ n, Γ(A.X n, U)`. -/
theorem isEmpty_relativeProj_iff_forall_isNilpotent :
    IsEmpty A.relativeProj ↔
      ∀ U : X.Opens, IsAffineOpen U → ∀ d > 0, ∀ a ∈ A.gradedSectionsGrading U d,
        IsNilpotent a := by
  rw [A.isEmpty_relativeProj_iff_irrelevant_le_radical_bot]
  refine forall_congr' fun U ↦ forall_congr' fun _ ↦ ?_
  rw [← isEmpty_proj_iff_irrelevant_le_radical_bot, isEmpty_proj_iff_forall_isNilpotent]

/-- If every positive-degree homogeneous component `A.X n` (`n > 0`) is a zero `𝒪_X`-module, then
`A.relativeProj` is empty regardless of whether `X` is empty. -/
theorem isEmpty_relativeProj_of_isZero_pos (hzero : ∀ n > 0, Limits.IsZero (A.X n)) :
    IsEmpty A.relativeProj := by
  rw [A.isEmpty_relativeProj_iff_forall_isNilpotent]
  intro U _ d hd a ha
  obtain ⟨x, rfl⟩ := DirectSum.mem_summand.mp ha
  have hid : (𝟙 (A.X d) : A.X d ⟶ A.X d) = 0 := (hzero d hd).eq_of_src _ _
  have hx : x = 0 := by
    have happ := congrArg (fun f : A.X d ⟶ A.X d ↦ (f.app U).hom x) hid
    simpa only [Scheme.Modules.Hom.id_app, AddCommGrpCat.hom_id, AddMonoidHom.id_apply,
      Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] using happ
  rw [hx, map_zero]
  exact IsNilpotent.zero

end Emptiness

end CategoryTheory.CommMon

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry

noncomputable section SeparatingWitnesses

/-- Homogeneous components of the graded algebra concentrated in degree zero: `𝒪_X` in degree `0`
and `0 : X.Modules` in every degree `n + 1`. -/
private def concentratedZeroComponent (X : Scheme.{u}) : ℕ → X.Modules
  | 0 => 𝟙_ X.Modules
  | _ + 1 => 0

private theorem isQuasicoherent_zero_modules (X : Scheme.{u}) :
    ((0 : X.Modules) : X.Modules).IsQuasicoherent :=
  TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit
    (fun ⟨j⟩ ↦ j.elim) (isZero_zero X.Modules).isInitial

private instance isQuasicoherent_concentratedZeroComponent (X : Scheme.{u}) (n : ℕ) :
    (concentratedZeroComponent X n).IsQuasicoherent := by
  cases n with
  | zero => exact inferInstanceAs (𝟙_ X.Modules).IsQuasicoherent
  | succ _ => exact isQuasicoherent_zero_modules X

private theorem isZero_concentratedZeroComponent_of_pos (X : Scheme.{u}) {n : ℕ} (hn : n > 0) :
    Limits.IsZero (concentratedZeroComponent X n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact isZero_zero X.Modules

private def concentratedZeroMul (X : Scheme.{u}) :
    ∀ i j, concentratedZeroComponent X i ⊗ concentratedZeroComponent X j ⟶
      concentratedZeroComponent X (i + j)
  | 0, 0 => (λ_ (𝟙_ X.Modules)).hom
  | 0, _ + 1 => 0
  | _ + 1, _ => 0

private theorem concentratedZeroMul_one_mul (X : Scheme.{u}) (n : ℕ) :
    (𝟙 (𝟙_ X.Modules) ▷ concentratedZeroComponent X n) ≫ concentratedZeroMul X 0 n =
      (λ_ (concentratedZeroComponent X n)).hom ≫
        eqToHom (congrArg (concentratedZeroComponent X) (zero_add n).symm) := by
  cases n with
  | zero =>
    change (𝟙 (𝟙_ X.Modules) ▷ 𝟙_ X.Modules) ≫ (λ_ (𝟙_ X.Modules)).hom =
      (λ_ (𝟙_ X.Modules)).hom ≫ 𝟙 _
    rw [id_whiskerRight, Category.id_comp, Category.comp_id]
  | succ k =>
    exact (isZero_zero X.Modules).eq_of_tgt _ _

private theorem concentratedZeroMul_mul_one (X : Scheme.{u}) (n : ℕ) :
    (concentratedZeroComponent X n ◁ 𝟙 (𝟙_ X.Modules)) ≫ concentratedZeroMul X n 0 =
      (ρ_ (concentratedZeroComponent X n)).hom ≫
        eqToHom (congrArg (concentratedZeroComponent X) (add_zero n).symm) := by
  cases n with
  | zero =>
    change (𝟙_ X.Modules ◁ 𝟙 (𝟙_ X.Modules)) ≫ (λ_ (𝟙_ X.Modules)).hom =
      (ρ_ (𝟙_ X.Modules)).hom ≫ 𝟙 _
    rw [whiskerLeft_id, Category.id_comp, Category.comp_id, unitors_equal]
  | succ k =>
    exact (isZero_zero X.Modules).eq_of_tgt _ _

private theorem concentratedZeroMul_assoc (X : Scheme.{u}) (i j k : ℕ) :
    (concentratedZeroMul X i j ▷ concentratedZeroComponent X k) ≫
        concentratedZeroMul X (i + j) k =
      (α_ _ _ _).hom ≫ (concentratedZeroComponent X i ◁ concentratedZeroMul X j k) ≫
        concentratedZeroMul X i (j + k) ≫
        eqToHom (congrArg (concentratedZeroComponent X) (add_assoc i j k).symm) := by
  by_cases h0 : i + j + k = 0
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (i = 0 ∧ j = 0) ∧ k = 0 := by omega
    change ((λ_ (𝟙_ X.Modules)).hom ▷ 𝟙_ X.Modules) ≫ (λ_ (𝟙_ X.Modules)).hom =
      (α_ (𝟙_ X.Modules) (𝟙_ X.Modules) (𝟙_ X.Modules)).hom ≫
        (𝟙_ X.Modules ◁ (λ_ (𝟙_ X.Modules)).hom) ≫ (λ_ (𝟙_ X.Modules)).hom ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc]
    congr 1
    have h1 : (λ_ (𝟙_ X.Modules)).hom ▷ 𝟙_ X.Modules = (ρ_ (𝟙_ X.Modules)).hom ▷ 𝟙_ X.Modules := by
      rw [unitors_equal]
    rw [h1, ← triangle_assoc_comp_right, Iso.hom_inv_id_assoc]
  · exact (isZero_concentratedZeroComponent_of_pos X (Nat.pos_of_ne_zero h0)).eq_of_tgt _ _

private theorem concentratedZeroMul_comm (X : Scheme.{u}) (i j : ℕ) :
    (β_ (concentratedZeroComponent X i) (concentratedZeroComponent X j)).hom ≫
        concentratedZeroMul X j i =
      concentratedZeroMul X i j ≫
        eqToHom (congrArg (concentratedZeroComponent X) (add_comm i j)) := by
  by_cases h0 : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    change (β_ (𝟙_ X.Modules) (𝟙_ X.Modules)).hom ≫ (λ_ (𝟙_ X.Modules)).hom =
      (λ_ (𝟙_ X.Modules)).hom ≫ 𝟙 _
    rw [Category.comp_id, _root_.CategoryTheory.braiding_leftUnitor, unitors_equal]
  · have hpos : j + i > 0 := by omega
    exact (isZero_concentratedZeroComponent_of_pos X hpos).eq_of_tgt _ _

/-- The trivial graded quasi-coherent `𝒪_X`-algebra **concentrated in degree zero**, having `𝒪_X`
(`𝟙_ X.Modules`) in degree `0` and `0 : X.Modules` in all positive degrees `n > 0`. -/
def concentratedZero (X : Scheme.{u}) : GradedQuasicoherentAlgebra X :=
  ofHomogeneous (concentratedZeroComponent X) (𝟙 (𝟙_ X.Modules)) (concentratedZeroMul X)
    (concentratedZeroMul_one_mul X) (concentratedZeroMul_mul_one X)
    (concentratedZeroMul_assoc X) (concentratedZeroMul_comm X)

private theorem concentratedZero_obj_X (X : Scheme.{u}) :
    (concentratedZero X).obj.X = concentratedZeroComponent X :=
  ofHomogeneous_obj_X _ _ _ _ _ _ _

/-- In degree `0`, `(concentratedZero X).obj.X 0` is `𝟙_ X.Modules`. -/
@[simp]
theorem concentratedZero_obj_X_zero (X : Scheme.{u}) :
    (concentratedZero X).obj.X 0 = 𝟙_ X.Modules :=
  congrFun (concentratedZero_obj_X X) 0

/-- In degree `n + 1`, `(concentratedZero X).obj.X (n + 1)` is `0 : X.Modules`. -/
@[simp]
theorem concentratedZero_obj_X_succ (X : Scheme.{u}) (n : ℕ) :
    (concentratedZero X).obj.X (n + 1) = 0 :=
  congrFun (concentratedZero_obj_X X) (n + 1)

/-- Every positive-degree component of `concentratedZero X` is a zero `𝒪_X`-module. -/
theorem isZero_concentratedZero_obj_X_of_pos (X : Scheme.{u}) {n : ℕ} (hn : n > 0) :
    Limits.IsZero ((concentratedZero X).obj.X n) := by
  rw [congrFun (concentratedZero_obj_X X) n]
  exact isZero_concentratedZeroComponent_of_pos X hn

/-- The relative projective spectrum of `concentratedZero X` is empty over every scheme `X`. -/
instance isEmpty_relativeProj_concentratedZero (X : Scheme.{u}) :
    IsEmpty (concentratedZero X).obj.relativeProj :=
  (concentratedZero X).obj.isEmpty_relativeProj_of_isZero_pos fun _ hn ↦
    isZero_concentratedZero_obj_X_of_pos X hn

private theorem isIso_projToSpec_of_basis_punit {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] (b : Module.Basis PUnit.{u + 1} R M) :
    IsIso (TauCeti.SymmetricAlgebra.projToSpec R M) := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  let v := b PUnit.unit
  let f : SymmetricAlgebra R M := SymmetricAlgebra.ι R M v
  have hf1 : f ∈ 𝒜 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M v
  have hrange_eq : (Set.range fun _ : PUnit.{u + 1} ↦ v) = Set.range b := by
    ext x
    exact ⟨fun ⟨_, hx⟩ ↦ ⟨PUnit.unit, hx⟩, fun ⟨⟨⟩, hx⟩ ↦ ⟨PUnit.unit, hx⟩⟩
  have hspan : Submodule.span R (Set.range fun _ : PUnit.{u + 1} ↦ v) = ⊤ := hrange_eq ▸ b.span_eq
  have hcov :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M (fun _ : PUnit.{u + 1} ↦ v) hspan
  rw [ciSup_unique] at hcov
  let ι_f := Proj.awayι 𝒜 f hf1 Nat.one_pos
  have hrange : ι_f.opensRange = ⊤ := (Proj.opensRange_awayι 𝒜 f hf1 Nat.one_pos).trans hcov
  have : IsIso ι_f := isIso_of_isOpenImmersion_of_opensRange_eq_top ι_f hrange
  let ev : SymmetricAlgebra R M →ₐ[R] R :=
    SymmetricAlgebra.lift (b.constr R fun _ ↦ (1 : R))
  have hev_f : ev f = 1 := by simp [ev, f, v]
  have hf_unit : IsUnit (ev.toRingHom f) := hev_f.symm ▸ isUnit_one
  let φ : R →+* HomogeneousLocalization.Away 𝒜 f :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp (algebraMap R (𝒜 0))
  let ψ : HomogeneousLocalization.Away 𝒜 f →+* R :=
    HomogeneousLocalization.Away.lift 𝒜 ev.toRingHom hf_unit
  have hψφ : ψ.comp φ = RingHom.id R := by
    ext r
    have hfrom : HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f) =
        algebraMap (𝒜 0) (HomogeneousLocalization.Away 𝒜 f) := rfl
    rw [RingHom.comp_apply, RingHom.comp_apply, hfrom,
      HomogeneousLocalization.Away.lift_algebraMap, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, SetLike.GradeZero.coe_algebraMap, AlgHom.commutes]
    rfl
  have hφψ : φ.comp ψ = RingHom.id _ := by
    refine RingHom.ext fun z ↦ HomogeneousLocalization.val_injective (Submonoid.powers f) ?_
    obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hf1 z
    have ha' : a ∈ 𝒜 n := by rwa [nsmul_one] at ha
    let bn := b.symmetricAlgebraHomogeneous n
    let d₀ : Sym PUnit.{u + 1} n := default
    have ha_rep : (⟨a, ha'⟩ : 𝒜 n) = bn.repr ⟨a, ha'⟩ d₀ • bn d₀ := by
      conv_lhs => rw [← bn.sum_repr ⟨a, ha'⟩]
      exact Fintype.sum_unique _
    have hbn_coe : (bn d₀ : SymmetricAlgebra R M) = f ^ n := by
      rw [Module.Basis.coe_symmetricAlgebraHomogeneous_apply]
      have hcard : ((d₀ : Multiset PUnit.{u + 1}).map fun i ↦ SymmetricAlgebra.ι R M (b i)) =
          Multiset.replicate n f := by
        refine Multiset.eq_replicate.mpr ⟨(Multiset.card_map _ _).trans d₀.2, fun x hx ↦ ?_⟩
        obtain ⟨⟨⟩, -, rfl⟩ := Multiset.mem_map.mp hx
        rfl
      rw [hcard, Multiset.prod_replicate]
    let c : R := bn.repr ⟨a, ha'⟩ d₀
    have ha_val : a = algebraMap R (SymmetricAlgebra R M) c * f ^ n := by
      have h1 := congrArg Subtype.val ha_rep
      simp only [SetLike.val_smul, Algebra.smul_def] at h1
      rw [h1, hbn_coe]
    have hψ_z : ψ (HomogeneousLocalization.Away.mk 𝒜 hf1 n a ha) = c := by
      rw [HomogeneousLocalization.Away.lift_mk, ha_val]
      have hev_prod : ev.toRingHom (algebraMap R (SymmetricAlgebra R M) c * f ^ n) = c := by
        change ev (algebraMap R (SymmetricAlgebra R M) c * f ^ n) = c
        rw [map_mul, AlgHom.commutes, map_pow, hev_f, one_pow, _root_.mul_one]
        rfl
      have hu : hf_unit.unit = 1 := Units.ext hev_f
      rw [hev_prod, hu, one_pow, inv_one, Units.val_one, _root_.mul_one]
    rw [RingHom.comp_apply, RingHom.id_apply, hψ_z, HomogeneousLocalization.Away.val_mk]
    change Localization.mk (algebraMap R (𝒜 0) c : SymmetricAlgebra R M) 1 =
      Localization.mk a ⟨f ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers f) n⟩
    rw [SetLike.GradeZero.coe_algebraMap, ha_val, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  have hiso_ring : IsIso (CommRingCat.ofHom φ) :=
    ⟨⟨CommRingCat.ofHom ψ, CommRingCat.hom_ext hψφ, CommRingCat.hom_ext hφψ⟩⟩
  have hiso_spec : IsIso (Spec.map (CommRingCat.ofHom φ)) := inferInstance
  have hcomp := TauCeti.SymmetricAlgebra.awayι_projToSpec R M hf1 Nat.one_pos
  change ι_f ≫ TauCeti.SymmetricAlgebra.projToSpec R M = Spec.map (CommRingCat.ofHom φ) at hcomp
  exact IsIso.of_isIso_fac_left hcomp

/-- For any scheme `X`, the structure morphism `Proj_X(Sym_{𝒪_X}(𝒪_X)) ⟶ X` of the graded
symmetric algebra of the monoidal unit `𝟙_ (QuasicoherentSheaf X)` is an isomorphism of schemes. -/
instance isIso_relativeProjToBase_gradedSymmetricAlgebra_unit (X : Scheme.{u}) :
    IsIso
      (((gradedSymmetricAlgebra X).obj (𝟙_ (QuasicoherentSheaf X))).obj.relativeProjToBase) := by
  let U₀ : QuasicoherentSheaf X := 𝟙_ (QuasicoherentSheaf X)
  let S₀ := (gradedSymmetricAlgebra X).obj U₀
  have htop : ⨆ V : X.affineOpens, (V : X.Opens) = ⊤ := iSup_affineOpens_eq_top X
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms _) _ htop]
  rintro ⟨U, hUmem⟩
  have hU : IsAffineOpen U := hUmem
  let R := (Γ(X, U) : Type u)
  let M := ((Scheme.Modules.sectionsFunctor U).obj U₀.obj : Type u)
  let linEquiv₁ : M ≃ₗ[R] R :=
    { toFun := fun s ↦ (show Γ(X, U) from s)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r s ↦ Scheme.Modules.unit_smul_eq_mul X U r s
      invFun := fun r ↦ (show M from r)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let b : Module.Basis PUnit.{u + 1} R M :=
    Module.Basis.ofRepr (linEquiv₁.trans (Finsupp.uniqueLinearEquiv R R PUnit.unit).symm)
  have : IsIso (TauCeti.SymmetricAlgebra.projToSpec R M) := isIso_projToSpec_of_basis_punit b
  have hpb₁ : IsPullback
      (TauCeti.SymmetricAlgebra.projToSpec R M ≫ hU.isoSpec.inv)
      ((X.projSymSectionsIso U₀ hU).hom ≫ S₀.obj.relativeProjCover.f ⟨U, hU⟩)
      U.ι S₀.obj.relativeProjToBase := by
    refine (S₀.obj.isPullback_relativeProjCover ⟨U, hU⟩).of_iso'
      (X.projSymSectionsIso U₀ hU) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_
      (Category.comp_id _).symm (Category.id_comp _) (Category.id_comp _)
    rw [Iso.refl_hom, Category.comp_id, ← Category.assoc,
      TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def,
      X.projSymSectionsIso_hom_toSpecCoeff U₀ hU]
  have hpb_f1 := hpb₁.flip
  have hpb_f2 := (isPullback_morphismRestrict S₀.obj.relativeProjToBase U).flip
  let eTop := IsPullback.isoIsPullback _ _ hpb_f2 hpb_f1
  have hfac := IsPullback.isoIsPullback_hom_snd _ _ hpb_f2 hpb_f1
  rw [MorphismProperty.isomorphisms.iff, ← hfac]
  exact IsIso.comp_isIso' eTop.isIso_hom (IsIso.comp_isIso' inferInstance hU.isoSpec.isIso_inv)

/-- Canonical scheme isomorphism `Proj_X(Sym_{𝒪_X}(𝒪_X)) ≅ X` whose forward morphism is
`relativeProjToBase`. -/
@[expose]
def relativeProjGradedSymmetricAlgebraUnitIso (X : Scheme.{u}) :
    ((gradedSymmetricAlgebra X).obj (𝟙_ (QuasicoherentSheaf X))).obj.relativeProj ≅ X :=
  asIso (((gradedSymmetricAlgebra X).obj (𝟙_ (QuasicoherentSheaf X))).obj.relativeProjToBase)

/-- The forward morphism of `relativeProjGradedSymmetricAlgebraUnitIso X` is `relativeProjToBase`.
-/
@[simp]
theorem relativeProjGradedSymmetricAlgebraUnitIso_hom (X : Scheme.{u}) :
    (relativeProjGradedSymmetricAlgebraUnitIso X).hom =
      ((gradedSymmetricAlgebra X).obj (𝟙_ (QuasicoherentSheaf X))).obj.relativeProjToBase :=
  rfl

/-- Over any nonempty base scheme `X`, the relative projective spectrum of
`Sym_{𝒪_X}(𝒪_X)` is nonempty. -/
theorem nonempty_relativeProj_gradedSymmetricAlgebra_unit_of_nonempty
    (X : Scheme.{u}) [Nonempty X] :
    Nonempty (((gradedSymmetricAlgebra X).obj (𝟙_ (QuasicoherentSheaf X))).obj.relativeProj) :=
  ⟨(relativeProjGradedSymmetricAlgebraUnitIso X).inv (Classical.arbitrary X)⟩

/-- Over the nonempty base `Spec (.of ℤ)`, the relative projective spectrum of
`Sym_{𝒪_{Spec ℤ}}(𝒪_{Spec ℤ})` is nonempty. -/
scoped instance nonempty_relativeProj_gradedSymmetricAlgebra_unit_specInt :
    Nonempty (((gradedSymmetricAlgebra (Spec (.of ℤ))).obj
      (𝟙_ (QuasicoherentSheaf (Spec (.of ℤ))))).obj.relativeProj) :=
  nonempty_relativeProj_gradedSymmetricAlgebra_unit_of_nonempty (Spec (.of ℤ))

/-- Over the nonempty affine scheme `Spec (.of R)` for any nontrivial commutative ring `R`, there
exist graded quasi-coherent `𝒪_{Spec R}`-algebras `A_emp` and `A_ne` (namely `concentratedZero`
and `Sym_{𝒪_{Spec R}}(𝒪_{Spec R})`) such that `Proj(A_emp)` is empty while `Proj(A_ne)` is
nonempty and isomorphic to `Spec (.of R)`. -/
theorem exists_isEmpty_and_nonempty_iso_relativeProj_spec (R : Type u) [CommRing R] [Nontrivial R] :
    Nonempty (Spec (.of R)) ∧
      ∃ A_emp A_ne : GradedQuasicoherentAlgebra (Spec (.of R)),
        IsEmpty A_emp.obj.relativeProj ∧
          Nonempty A_ne.obj.relativeProj ∧
          Nonempty (A_ne.obj.relativeProj ≅ Spec (.of R)) :=
  ⟨inferInstanceAs (Nonempty (PrimeSpectrum R)),
    concentratedZero (Spec (.of R)),
    (gradedSymmetricAlgebra (Spec (.of R))).obj (𝟙_ (QuasicoherentSheaf (Spec (.of R)))),
    inferInstance,
    nonempty_relativeProj_gradedSymmetricAlgebra_unit_of_nonempty (Spec (.of R)),
    ⟨relativeProjGradedSymmetricAlgebraUnitIso (Spec (.of R))⟩⟩

/-- Over the nonempty affine scheme `X = Spec (.of ℤ)`, there exist graded quasi-coherent
`𝒪_X`-algebras `A_emp` and `A_ne` (namely `concentratedZero X` and `Sym_{𝒪_X}(𝒪_X)`) such that
`Proj_X(A_emp)` is empty while `Proj_X(A_ne)` is nonempty and isomorphic to `X`. -/
theorem exists_isEmpty_and_nonempty_iso_relativeProj_specInt :
    Nonempty (Spec (.of ℤ)) ∧
      ∃ A_emp A_ne : GradedQuasicoherentAlgebra (Spec (.of ℤ)),
        IsEmpty A_emp.obj.relativeProj ∧
          Nonempty A_ne.obj.relativeProj ∧
          Nonempty (A_ne.obj.relativeProj ≅ Spec (.of ℤ)) :=
  exists_isEmpty_and_nonempty_iso_relativeProj_spec ℤ

end SeparatingWitnesses

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
