module

public import PaperLib.AlgebraicGeometry.AbelianVariety.EtaleIsogeny
public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.Ample
public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.CubeIdentity
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjSym
public import PaperLib.AlgebraicGeometry.Positivity.Volume
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedPoints

import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Base-Change Reduction and Linear Projection to `ℙ^g_K`

This module establishes the first two geometric steps for Mumford's multiplication-by-`n` degree
theorem:

1. **Base-change reduction to an algebraically closed field**: Krull dimension and tangent-space
   dimension of an abelian variety are invariant under arbitrary field extensions, and `IsFinite`
   descends along faithfully flat field extensions
   (`IsFinite.descendsAlong_surjective_inf_flat_inf_quasiCompact`), reducing
   `isIsogeny_and_degree_mulBy` over any field `K` to `AlgebraicClosure K`.
2. **Downward linear projection to `ℙ^g_K`**: using `InvertibleSheaf.toProjSym`, a finite family of
   globally generating sections with affine nonvanishing loci on a proper integral `K`-scheme `X` of
   dimension `g ≥ 1` induces a finite morphism `X ⟶ ℙ^n_K`. Over an algebraically closed field,
   repeated linear projection away from a closed point outside the image yields a finite surjective
   `K`-morphism `ψ : X ⟶ ℙ^g_K` pulling back `𝒪(1)` to a positive power of any given ample class.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite MonoidalCategory Filter
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.LineBundleClass (projTwistingClass projTwistingClass_def)

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

noncomputable section

/-! ### Section 1: Base-change invariance of dimension and descent of isogenies -/

section BaseChangeReduction

private lemma dim_baseChange_eq {K : Type u} [Field K] (A : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] :
    (A.baseChange L).dim = A.dim := by
  rw [baseChange_dim, dim_def]
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field A.toOver.hom

/-- The tangent-space dimension of an abelian variety is invariant under arbitrary field
extensions. -/
theorem finrank_tangentSpace_baseChange {K : Type u} [Field K] (A : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] :
    Module.finrank L (A.baseChange L).TangentSpace = Module.finrank K A.TangentSpace := by
  have hdim : ((Module.finrank L (A.baseChange L).TangentSpace : ℕ) : WithBot ℕ∞) =
      ((Module.finrank K A.TangentSpace : ℕ) : WithBot ℕ∞) := by
    rw [finrank_tangentSpace_eq_dim, finrank_tangentSpace_eq_dim, dim_baseChange_eq]
  exact_mod_cast hdim

/-- An abelian-variety homomorphism whose base change along a field extension `K → L` is an isogeny
is already an isogeny over `K`. -/
theorem isIsogeny_of_baseChange {K : Type u} [Field K] {A B : AbelianVariety K}
    {f : A ⟶ B} (L : Type u) [Field L] [Algebra K L]
    (hf : IsIsogeny (Hom.baseChange f L)) : IsIsogeny f := by
  rw [PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_isFinite_and_dim_eq]
  refine ⟨?_, ?_⟩
  · let s : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
    have hfin_bc : IsFinite (Hom.toSchemeHom (Hom.baseChange f L)) := hf.isFinite
    rw [Hom.toSchemeHom_baseChange, Over.comp_left, Over.comp_left] at hfin_bc
    have hfin_map : IsFinite (((Over.pullback s).map (Hom.toOverHom f)).left) := by
      let eA := (Over.forget _).mapIso (eqToIso (baseChange_toOver A L))
      let eB := (Over.forget _).mapIso (eqToIso (baseChange_toOver B L).symm)
      have h1 : IsFinite (eA.hom ≫ ((Over.pullback s).map (Hom.toOverHom f)).left ≫ eB.hom) :=
        hfin_bc
      have h2 : IsFinite (eA.inv ≫
          (eA.hom ≫ ((Over.pullback s).map (Hom.toOverHom f)).left ≫ eB.hom) ≫ eB.inv) :=
        inferInstance
      simpa [Category.assoc] using h2
    have hsq : CommSq (((Over.pullback s).map (Hom.toOverHom f)).left)
        (pullback.fst A.toOver.hom s) (pullback.fst B.toOver.hom s) (Hom.toSchemeHom f) :=
      ⟨by
        change pullback.lift (pullback.fst A.toOver.hom s ≫ (Hom.toOverHom f).left)
            (pullback.snd A.toOver.hom s) _ ≫ pullback.fst B.toOver.hom s = _
        exact pullback.lift_fst _ _ _⟩
    have hpb_outer : IsPullback
        (((Over.pullback s).map (Hom.toOverHom f)).left ≫ pullback.snd B.toOver.hom s)
        (pullback.fst A.toOver.hom s) s
        (Hom.toSchemeHom f ≫ B.toOver.hom) := by
      have htop : ((Over.pullback s).map (Hom.toOverHom f)).left ≫ pullback.snd B.toOver.hom s =
          pullback.snd A.toOver.hom s := ((Over.pullback s).map (Hom.toOverHom f)).w
      have hbot : Hom.toSchemeHom f ≫ B.toOver.hom = A.toOver.hom := (Hom.toOverHom f).w
      rw [htop, hbot]
      exact (IsPullback.of_hasPullback A.toOver.hom s).flip
    have hpb : IsPullback (((Over.pullback s).map (Hom.toOverHom f)).left)
        (pullback.fst A.toOver.hom s) (pullback.fst B.toOver.hom s) (Hom.toSchemeHom f) :=
      IsPullback.of_right hpb_outer hsq.w (IsPullback.of_hasPullback B.toOver.hom s).flip
    have hpb_base : IsPullback (pullback.fst B.toOver.hom s) (pullback.snd B.toOver.hom s)
        B.toOver.hom s := IsPullback.of_hasPullback B.toOver.hom s
    have hsurj_s : Surjective s :=
      ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
    have hflat_s : Flat s := inferInstance
    have hqc_s : QuasiCompact s := inferInstance
    have hsurj : Surjective (pullback.fst B.toOver.hom s) :=
      MorphismProperty.of_isPullback hpb_base.flip hsurj_s
    have hflat : Flat (pullback.fst B.toOver.hom s) :=
      MorphismProperty.of_isPullback hpb_base.flip hflat_s
    have hqc : QuasiCompact (pullback.fst B.toOver.hom s) :=
      MorphismProperty.of_isPullback hpb_base.flip hqc_s
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := @IsFinite.{u}) (Q := @Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u})
      hpb ⟨⟨hsurj, hflat⟩, hqc⟩ hfin_map
  · rw [← dim_baseChange_eq A L, ← dim_baseChange_eq B L]
    exact PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.dim_eq hf

/-- To prove `isIsogeny_and_degree_mulBy` for `(K, A, n)`, it suffices to prove it after base
change to `AlgebraicClosure K`. -/
theorem isIsogeny_and_degree_mulBy_of_algebraicClosure {K : Type u} [Field K]
    (A : AbelianVariety K) {n : ℤ}
    (h : IsIsogeny (mulBy (A.baseChange (AlgebraicClosure K)) n) ∧
      PaperLib.AlgebraicGeometry.AbelianVariety.degree
          (mulBy (A.baseChange (AlgebraicClosure K)) n) =
        n.natAbs ^ (2 * Module.finrank (AlgebraicClosure K)
          (A.baseChange (AlgebraicClosure K)).TangentSpace)) :
    IsIsogeny (mulBy A n) ∧
      PaperLib.AlgebraicGeometry.AbelianVariety.degree (mulBy A n) =
        n.natAbs ^ (2 * Module.finrank K A.TangentSpace) := by
  have hisog : IsIsogeny (mulBy A n) := by
    apply isIsogeny_of_baseChange (AlgebraicClosure K)
    rw [baseChange_mulBy]
    exact h.1
  refine ⟨hisog, ?_⟩
  rw [← PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.degree_baseChange hisog
      (AlgebraicClosure K),
    baseChange_mulBy, h.2, finrank_tangentSpace_baseChange]

end BaseChangeReduction

/-! ### Section 2: Downward linear projection to `ℙ^g_K` -/

section LinearProjectionToProj

variable {K : Type u} [Field K]

private lemma isFinite_toProjSym_of_affine {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] {n : ℕ} (E : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(E.obj, ⊤)) (hs : E.IsGeneratingSectionFamily s)
    (haff : ∀ i : Fin (n + 1), IsAffineOpen (E.obj.nonvanishingLocus (s i))) :
    IsFinite (E.toProjSym K ((Pi.basisFun K (Fin (n + 1))).constr K s)
      ((InvertibleSheaf.isGeneratingLinearMap_constr_iff K E s).mpr hs)) := by
  let b := Pi.basisFun K (Fin (n + 1))
  let v := b.constr K s
  have hv : E.IsGeneratingLinearMap K v :=
    (InvertibleSheaf.isGeneratingLinearMap_constr_iff K E s).mpr hs
  let φ := E.toProjSym K v hv
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)
  have hcomp : φ ≫ (Proj 𝒜 ↘ Spec (.of K)) = X ↘ Spec (.of K) := by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    exact E.toProjSym_projToSpec v hv
  have _ : IsProper (φ ≫ (Proj 𝒜 ↘ Spec (.of K))) :=
    hcomp.symm ▸ (inferInstance : IsProper (X ↘ Spec (.of K)))
  have hprop : IsProper φ := IsProper.of_comp φ (Proj 𝒜 ↘ Spec (.of K))
  have haff_hom : IsAffineHom φ := by
    refine isAffineHom_of_forall_exists_isAffineOpen φ fun y ↦ ?_
    have hcov : ⨆ i : Fin (n + 1), Proj.basicOpen 𝒜 (SymmetricAlgebra.ι K _ (b i)) = ⊤ :=
      TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K _ b b.span_eq
    have hy : y ∈ ⨆ i : Fin (n + 1), Proj.basicOpen 𝒜 (SymmetricAlgebra.ι K _ (b i)) := by
      rw [hcov]; exact Opens.mem_top y
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
    refine ⟨Proj.basicOpen 𝒜 (SymmetricAlgebra.ι K _ (b i)), hi,
      Proj.isAffineOpen_basicOpen 𝒜 _
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K _ (b i)) one_pos, ?_⟩
    rw [E.toProjSym_preimage_basicOpen_ι v hv (b i)]
    change IsAffineOpen (E.obj.nonvanishingLocus (b.constr K s (b i)))
    rw [Module.Basis.constr_basis]
    exact haff i
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hprop, haff_hom⟩

private lemma pullback_projTwistingClass_toProjSym {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {M : Type u} [AddCommMonoid M] [Module K M] (E : InvertibleSheaf X)
    (v : M →ₗ[K] Γ(E.obj, ⊤)) (hv : E.IsGeneratingLinearMap K v) :
    LineBundleClass.pullback (E.toProjSym K v hv) (projTwistingClass K M 1) =
      LineBundleClass.mk E := by
  rw [projTwistingClass_def]
  change LineBundleClass.pullback (E.toProjSym K v hv) (LineBundleClass.mk (symTwistingOne K M)) = _
  rw [LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr
    ⟨(ObjectProperty.ι _).mapIso (E.pullbackTwistingIsoOfToProjSym K v hv)⟩

/-- If every linear projection form `ι(w i)` annihilated by a closed point `p` vanishes at a point
`q` of `ℙ^{m+1}_K`, then `q = p`. -/
private lemma eq_of_forall_notMem_basicOpen_proj {m : ℕ}
    (p q : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (m + 2) → K)))
    (μ : Module.Dual K (Fin (m + 2) → K))
    (hμ : ∀ d > 0, ∀ a ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (m + 2) → K) d,
      a ∈ p.asHomogeneousIdeal ↔ SymmetricAlgebra.lift μ a = 0)
    {j : Fin (m + 2)} (hj : μ (Pi.single j 1) ≠ 0)
    (hq : ∀ i : Fin (m + 1),
      q ∉ Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (m + 2) → K))
        (SymmetricAlgebra.ι K (Fin (m + 2) → K)
          (μ (Pi.single j 1) • Pi.single (j.succAbove i) 1 -
            μ (Pi.single (j.succAbove i) 1) • Pi.single j 1))) :
    q = p := by
  classical
  let N := Fin (m + 2) → K
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K N
  let c : K := μ (Pi.single j 1)
  let e (k : Fin (m + 2)) : N := Pi.single k 1
  let w (i : Fin (m + 1)) : N := c • e (j.succAbove i) - μ (e (j.succAbove i)) • e j
  have hw_mem (i : Fin (m + 1)) : SymmetricAlgebra.ι K N (w i) ∈ q.asHomogeneousIdeal := by
    by_contra hnot
    exact hq i hnot
  have hlin (u : N) :
      c • SymmetricAlgebra.ι K N u - μ u • SymmetricAlgebra.ι K N (e j) ∈
        q.asHomogeneousIdeal := by
    have hu_eq : u = u j • e j + ∑ i : Fin (m + 1), u (j.succAbove i) • e (j.succAbove i) := by
      ext k
      rw [Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
      have hsum : u k = ∑ r : Fin (m + 2), u r * (e r k) := by
        simp [e, Pi.single_apply]
      rw [hsum, Fin.sum_univ_succAbove _ j]
      simp only [e, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hμu : μ u = u j * c + ∑ i : Fin (m + 1), u (j.succAbove i) * μ (e (j.succAbove i)) := by
      conv_lhs => rw [hu_eq]
      rw [map_add, map_smul, map_sum, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    have hcomb : c • SymmetricAlgebra.ι K N u - μ u • SymmetricAlgebra.ι K N (e j) =
        ∑ i : Fin (m + 1), u (j.succAbove i) • SymmetricAlgebra.ι K N (w i) := by
      have hιu : SymmetricAlgebra.ι K N u =
          u j • SymmetricAlgebra.ι K N (e j) +
            ∑ i : Fin (m + 1), u (j.succAbove i) • SymmetricAlgebra.ι K N (e (j.succAbove i)) := by
        conv_lhs => rw [hu_eq]
        rw [map_add, map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      have hsum_w : ∑ i : Fin (m + 1), u (j.succAbove i) • SymmetricAlgebra.ι K N (w i) =
          c • (∑ i : Fin (m + 1), u (j.succAbove i) • SymmetricAlgebra.ι K N (e (j.succAbove i))) -
            (∑ i : Fin (m + 1), u (j.succAbove i) * μ (e (j.succAbove i))) •
              SymmetricAlgebra.ι K N (e j) := by
        have hterm (i : Fin (m + 1)) :
            u (j.succAbove i) • SymmetricAlgebra.ι K N (w i) =
              c • (u (j.succAbove i) • SymmetricAlgebra.ι K N (e (j.succAbove i))) -
                (u (j.succAbove i) * μ (e (j.succAbove i))) • SymmetricAlgebra.ι K N (e j) := by
          dsimp only [w]
          rw [map_sub, map_smul, map_smul, smul_sub, smul_comm, smul_smul, smul_smul]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
      rw [hιu, hμu, hsum_w, smul_add, add_smul, smul_smul, mul_comm c (u j)]
      abel
    rw [hcomb]
    exact q.asHomogeneousIdeal.toIdeal.sum_mem fun i _ ↦
      Submodule.smul_mem (q.asHomogeneousIdeal.toIdeal.restrictScalars K) _ (hw_mem i)
  have hdeg : ∀ d : ℕ, ∀ a ∈ 𝒜 d,
      c ^ d • a - (SymmetricAlgebra.lift μ a) • (SymmetricAlgebra.ι K N (e j)) ^ d ∈
        q.asHomogeneousIdeal := by
    intro d a ha
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      change c ^ 0 • algebraMap K (SymmetricAlgebra K N) r -
          SymmetricAlgebra.lift μ (algebraMap K (SymmetricAlgebra K N) r) •
            (SymmetricAlgebra.ι K N (e j)) ^ 0 ∈ q.asHomogeneousIdeal
      rw [pow_zero, one_smul, pow_zero, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, Algebra.algebraMap_eq_smul_one, sub_self]
      exact q.asHomogeneousIdeal.toIdeal.zero_mem
    | add x y k _ _ ihx ihy =>
      have hadd : c ^ k • (x + y) -
          SymmetricAlgebra.lift μ (x + y) • (SymmetricAlgebra.ι K N (e j)) ^ k =
          (c ^ k • x - SymmetricAlgebra.lift μ x • (SymmetricAlgebra.ι K N (e j)) ^ k) +
            (c ^ k • y - SymmetricAlgebra.lift μ y • (SymmetricAlgebra.ι K N (e j)) ^ k) := by
        rw [smul_add, map_add, add_smul]
        abel
      rw [hadd]
      exact q.asHomogeneousIdeal.toIdeal.add_mem ihx ihy
    | mem_mul x hx k y _ ih =>
      obtain ⟨u, rfl⟩ := hx
      have hα : c • SymmetricAlgebra.ι K N u - μ u • SymmetricAlgebra.ι K N (e j) ∈
          q.asHomogeneousIdeal := hlin u
      have hid : c ^ (k + 1) • (SymmetricAlgebra.ι K N u * y) -
          SymmetricAlgebra.lift μ (SymmetricAlgebra.ι K N u * y) •
            (SymmetricAlgebra.ι K N (e j)) ^ (k + 1) =
          (c • SymmetricAlgebra.ι K N u - μ u • SymmetricAlgebra.ι K N (e j)) * (c ^ k • y) +
            (μ u • SymmetricAlgebra.ι K N (e j)) *
              (c ^ k • y - SymmetricAlgebra.lift μ y • (SymmetricAlgebra.ι K N (e j)) ^ k) := by
        rw [map_mul, SymmetricAlgebra.lift_ι_apply, pow_succ', pow_succ', sub_mul, mul_sub,
          smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm]
        abel
      rw [hid]
      exact q.asHomogeneousIdeal.toIdeal.add_mem
        (q.asHomogeneousIdeal.toIdeal.mul_mem_right _ hα)
        (q.asHomogeneousIdeal.toIdeal.mul_mem_left _ ih)
  have hej_notMem : SymmetricAlgebra.ι K N (e j) ∉ q.asHomogeneousIdeal := by
    intro hej
    have hall : ∀ u : N, SymmetricAlgebra.ι K N u ∈ q.asHomogeneousIdeal := fun u ↦ by
      have h1 := q.asHomogeneousIdeal.toIdeal.add_mem (hlin u)
        (Submodule.smul_mem (q.asHomogeneousIdeal.toIdeal.restrictScalars K) (μ u) hej)
      rw [sub_add_cancel] at h1
      have h2 := Submodule.smul_mem (q.asHomogeneousIdeal.toIdeal.restrictScalars K) c⁻¹ h1
      rwa [inv_smul_smul₀ hj] at h2
    refine q.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le _).mpr fun d hd t ht ↦ ?_)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd.ne'
    change t ∈ LinearMap.range (SymmetricAlgebra.ι K N) ^ (k + 1) at ht
    rw [pow_succ'] at ht
    refine (Submodule.mul_le (P := q.asHomogeneousIdeal.toIdeal.restrictScalars K)).mpr
      (fun a ha b _ ↦ ?_) ht
    obtain ⟨u, rfl⟩ := ha
    exact Ideal.mul_mem_right b _ (hall u)
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext
  have hhom_iff (d : ℕ) (a : SymmetricAlgebra K N) (ha : a ∈ 𝒜 d) :
      a ∈ q.asHomogeneousIdeal ↔ a ∈ p.asHomogeneousIdeal := by
    rcases d.eq_zero_or_pos with rfl | hd
    · change a ∈ LinearMap.range (SymmetricAlgebra.ι K N) ^ 0 at ha
      rw [pow_zero, Submodule.one_eq_range] at ha
      obtain ⟨r, rfl⟩ := ha
      have hiff (x : Proj 𝒜) : algebraMap K (SymmetricAlgebra K N) r ∈ x.asHomogeneousIdeal ↔
          r = 0 := by
        constructor
        · intro hr
          by_contra hr0
          have h1 : (1 : SymmetricAlgebra K N) ∈ x.asHomogeneousIdeal := by
            have := Submodule.smul_mem (x.asHomogeneousIdeal.toIdeal.restrictScalars K) r⁻¹ hr
            rwa [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hr0, map_one] at this
          exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
        · rintro rfl; rw [map_zero]; exact x.asHomogeneousIdeal.toIdeal.zero_mem
      exact (hiff q).trans (hiff p).symm
    · rw [hμ d hd a ha]
      have hrel := hdeg d a ha
      have hcd : c ^ d ≠ 0 := pow_ne_zero d hj
      have hpow_notMem : (SymmetricAlgebra.ι K N (e j)) ^ d ∉ q.asHomogeneousIdeal :=
        fun hpow ↦ hej_notMem (q.isPrime.mem_of_pow_mem d hpow)
      constructor
      · intro haq
        have hsub : SymmetricAlgebra.lift μ a • (SymmetricAlgebra.ι K N (e j)) ^ d ∈
            q.asHomogeneousIdeal := by
          have := q.asHomogeneousIdeal.toIdeal.sub_mem
            (Submodule.smul_mem (q.asHomogeneousIdeal.toIdeal.restrictScalars K) (c ^ d) haq) hrel
          rwa [sub_sub_cancel] at this
        by_contra hne
        have := Submodule.smul_mem (q.asHomogeneousIdeal.toIdeal.restrictScalars K)
          (SymmetricAlgebra.lift μ a)⁻¹ hsub
        rw [inv_smul_smul₀ hne] at this
        exact hpow_notMem this
      · intro hlift
        rw [hlift, zero_smul, sub_zero] at hrel
        have := Submodule.smul_mem (q.asHomogeneousIdeal.toIdeal.restrictScalars K) (c ^ d)⁻¹ hrel
        rwa [inv_smul_smul₀ hcd] at this
  ext x
  have hmem_iff (I : HomogeneousIdeal 𝒜) :
      x ∈ I.toIdeal ↔
        ∀ d : ℕ, ((DirectSum.decompose 𝒜 x d : 𝒜 d) : SymmetricAlgebra K N) ∈ I.toIdeal := by
    constructor
    · intro hx d; exact I.isHomogeneous d hx
    · intro hx
      rw [← DirectSum.sum_support_decompose 𝒜 x]
      exact I.toIdeal.sum_mem fun d _ ↦ hx d
  change x ∈ q.asHomogeneousIdeal.toIdeal ↔ x ∈ p.asHomogeneousIdeal.toIdeal
  rw [hmem_iff q.asHomogeneousIdeal, hmem_iff p.asHomogeneousIdeal]
  exact forall_congr' fun d ↦ hhom_iff d _ (DirectSum.decompose 𝒜 x d).2

/-- Downward linear projection step: if `g < n`, any generating `(n + 1)`-family with affine
nonvanishing loci on a proper integral `K`-scheme `X` of dimension `g` (over `K = K̄`) can be
linearly projected to an `n`-family with the same properties. -/
private lemma linear_projection_step [IsAlgClosed K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))] {g m : ℕ}
    (hdim : topologicalKrullDim X = (g : ℕ)) (hgm : g ≤ m) (E : InvertibleSheaf X)
    (s : Fin (m + 2) → Γ(E.obj, ⊤)) (hs : E.IsGeneratingSectionFamily s)
    (haff : ∀ i : Fin (m + 2), IsAffineOpen (E.obj.nonvanishingLocus (s i))) :
    ∃ t : Fin (m + 1) → Γ(E.obj, ⊤),
      E.IsGeneratingSectionFamily t ∧
        ∀ i : Fin (m + 1), IsAffineOpen (E.obj.nonvanishingLocus (t i)) := by
  let N := Fin (m + 2) → K
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K N
  let b := Pi.basisFun K (Fin (m + 2))
  let v := b.constr K s
  have hv : E.IsGeneratingLinearMap K v :=
    (InvertibleSheaf.isGeneratingLinearMap_constr_iff K E s).mpr hs
  let φ : X ⟶ Proj 𝒜 := E.toProjSym K v hv
  have hfin : IsFinite φ := isFinite_toProjSym_of_affine E s hs haff
  have hnot_surj : ¬ Function.Surjective φ := by
    intro hsurj
    have _ : Surjective φ := ⟨hsurj⟩
    have _ : IsDominant φ := inferInstance
    have hdim_eq : topologicalKrullDim X = topologicalKrullDim (Proj 𝒜) :=
      PaperLib.AlgebraicGeometry.topologicalKrullDim_eq_of_isFinite_of_isDominant φ
    rw [hdim, TauCeti.SymmetricAlgebra.topologicalKrullDim_proj K N,
      Module.finrank_fin_fun] at hdim_eq
    have hnat : g = m + 1 := by exact_mod_cast hdim_eq
    omega
  have hcompl_ne : (Set.range φ)ᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact hnot_surj (Set.range_eq_univ.mp h)
  have hcompl_open : IsOpen (Set.range φ)ᶜ := φ.isClosedMap.isClosed_range.isOpen_compl
  obtain ⟨p, hp_notMem, hp_closed⟩ :=
    Scheme.IsVarietyOver.exists_isClosed_singleton_mem (K := K) (X := Proj 𝒜)
      hcompl_open.isLocallyClosed hcompl_ne
  obtain ⟨μ, hμ_ne, hμ⟩ :=
    ProjectiveSpectrum.exists_ne_zero_forall_mem_symmetricAlgebra_iff_of_isClosed p hp_closed
  obtain ⟨j, hj⟩ : ∃ j : Fin (m + 2), μ (Pi.single j 1) ≠ 0 := by
    by_contra! h0
    apply hμ_ne
    apply b.ext
    intro j
    simpa [b] using h0 j
  let w (i : Fin (m + 1)) : N :=
    μ (Pi.single j 1) • Pi.single (j.succAbove i) 1 -
      μ (Pi.single (j.succAbove i) 1) • Pi.single j 1
  let t (i : Fin (m + 1)) : Γ(E.obj, ⊤) := v (w i)
  refine ⟨t, ?_, fun i ↦ ?_⟩
  · rw [InvertibleSheaf.isGeneratingSectionFamily_iff_forall]
    intro x
    have hneq : φ x ≠ p := fun heq ↦ hp_notMem ⟨x, heq⟩
    by_contra! hall
    apply hneq
    refine eq_of_forall_notMem_basicOpen_proj p (φ x) μ hμ hj fun i hmem ↦ hall i ?_
    have hpre : x ∈ φ ⁻¹ᵁ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι K N (w i)) := hmem
    rwa [E.toProjSym_preimage_basicOpen_ι v hv (w i)] at hpre
  · have hpre : φ ⁻¹ᵁ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι K N (w i)) =
        E.obj.nonvanishingLocus (t i) :=
      E.toProjSym_preimage_basicOpen_ι v hv (w i)
    rw [← hpre]
    exact (Proj.isAffineOpen_basicOpen 𝒜 _
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K N (w i)) one_pos).preimage φ

/-- **Finite surjective projection to `ℙ^g_K`.** Over an algebraically closed field `K`, any proper
integral `K`-scheme `X` of Krull dimension `g ≥ 1` carrying an ample class `M` admits a positive
power `k₀ ≥ 1` and a finite surjective `K`-morphism `ψ : X ⟶ ℙ^g_K` pulling back `𝒪(1)` to
`M ^ k₀`. -/
theorem exists_isFinite_surjective_to_proj [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {g : ℕ} (hdim : topologicalKrullDim X = (g : ℕ))
    {M : LineBundleClass X} (hM : M.IsAmple) :
    ∃ (k₀ : ℕ) (_ : 1 ≤ k₀)
      (ψ : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (g + 1) → K))),
      ψ.IsOver (Spec (.of K)) ∧ IsFinite ψ ∧ Surjective ψ ∧
        LineBundleClass.pullback ψ (projTwistingClass K (Fin (g + 1) → K) 1) =
          M ^ k₀ := by
  classical
  have _ : CompactSpace X := hM.compactSpace
  obtain ⟨k₀, hk₀, hgen⟩ := hM.exists_forall_ge_isGloballyGenerated (InvertibleSheaf.trivial X)
  obtain ⟨E, hE⟩ := LineBundleClass.mk_surjective (M ^ k₀)
  have hEcov : ∀ x : X, ∃ s : Γ(E.obj, ⊤),
      x ∈ E.obj.nonvanishingLocus s ∧ IsAffineOpen (E.obj.nonvanishingLocus s) :=
    (hgen k₀ le_rfl E (by rw [LineBundleClass.mk_trivial, mul_one, hE])).2
  choose spt hxpt haffpt using hEcov
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (E.obj.nonvanishingLocus (spt x) : Set X))
    (fun x ↦ (E.obj.nonvanishingLocus (spt x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxpt x⟩)
  have hFne : F.Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨z, hzF, -⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x₀))
    exact ⟨z, hzF⟩
  let r : ℕ := F.card
  have hr_pos : 0 < r := Finset.card_pos.mpr hFne
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r = n + 1 := ⟨r - 1, (Nat.sub_add_cancel hr_pos).symm⟩
  have hcardF : Fintype.card F = n + 1 := (Fintype.card_coe F).trans hn
  let s₀ : Fin (n + 1) → Γ(E.obj, ⊤) := fun i ↦
    spt ((Fintype.equivFin F).symm (finCongr hcardF.symm i)).1
  have hs₀ : E.IsGeneratingSectionFamily s₀ := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff_forall]
    intro x
    obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    let i : Fin (n + 1) := finCongr hcardF (Fintype.equivFin F ⟨z, hzF⟩)
    refine ⟨i, ?_⟩
    simpa only [s₀, i, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
      Equiv.symm_apply_apply] using (SetLike.mem_coe.mp hxz)
  have haff₀ : ∀ i : Fin (n + 1), IsAffineOpen (E.obj.nonvanishingLocus (s₀ i)) :=
    fun i ↦ haffpt _
  have hgn : g ≤ n := by
    let φ₀ := E.toProjSym K ((Pi.basisFun K (Fin (n + 1))).constr K s₀)
      ((InvertibleSheaf.isGeneratingLinearMap_constr_iff K E s₀).mpr hs₀)
    have _ : IsFinite φ₀ := isFinite_toProjSym_of_affine E s₀ hs₀ haff₀
    let 𝒜n := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)
    have hle : topologicalKrullDim X ≤ topologicalKrullDim (Proj 𝒜n) := φ₀.topologicalKrullDim_le
    rw [hdim, TauCeti.SymmetricAlgebra.topologicalKrullDim_proj K (Fin (n + 1) → K),
      Module.finrank_fin_fun] at hle
    exact_mod_cast hle
  have hproj : ∀ k : ℕ, ∀ s : Fin (g + k + 1) → Γ(E.obj, ⊤),
      E.IsGeneratingSectionFamily s →
      (∀ i, IsAffineOpen (E.obj.nonvanishingLocus (s i))) →
      ∃ t : Fin (g + 1) → Γ(E.obj, ⊤),
        E.IsGeneratingSectionFamily t ∧ ∀ i, IsAffineOpen (E.obj.nonvanishingLocus (t i)) := by
    intro k
    induction k with
    | zero => intro s hs haff; exact ⟨s, hs, haff⟩
    | succ k ih =>
      intro s hs haff
      obtain ⟨s', hs', haff'⟩ :=
        linear_projection_step (K := K) (g := g) (m := g + k) hdim (by omega) E
        (fun i ↦ s (finCongr (by omega) i))
        (by
          rw [InvertibleSheaf.isGeneratingSectionFamily_iff_forall] at hs ⊢
          intro x; obtain ⟨i, hi⟩ := hs x
          exact ⟨finCongr (by omega) i, by simpa using hi⟩)
        (fun i ↦ haff _)
      exact ih s' hs' haff'
  obtain ⟨t, ht, haff_t⟩ := hproj (n - g) (fun i ↦ s₀ (finCongr (by omega) i))
    (by
      rw [InvertibleSheaf.isGeneratingSectionFamily_iff_forall] at hs₀ ⊢
      intro x; obtain ⟨i, hi⟩ := hs₀ x
      exact ⟨finCongr (by omega) i, by simpa using hi⟩)
    (fun i ↦ haff₀ _)
  let b := Pi.basisFun K (Fin (g + 1))
  let v := b.constr K t
  have hv : E.IsGeneratingLinearMap K v :=
    (InvertibleSheaf.isGeneratingLinearMap_constr_iff K E t).mpr ht
  let ψ := E.toProjSym K v hv
  have hfin_ψ : IsFinite ψ := isFinite_toProjSym_of_affine E t ht haff_t
  have hdim_proj : topologicalKrullDim
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (g + 1) → K))) = (g : ℕ) := by
    rw [TauCeti.SymmetricAlgebra.topologicalKrullDim_proj K (Fin (g + 1) → K),
      Module.finrank_fin_fun]
    simp
  have hsurj_ψ : Surjective ψ :=
    PaperLib.AlgebraicGeometry.surjective_of_isFinite_of_topologicalKrullDim_eq ψ
      (by
        rw [hdim_proj]
        intro h
        exact ENat.natCast_ne_top g (WithBot.coe_injective h))
      (hdim.trans hdim_proj.symm)
  exact ⟨k₀, hk₀, ψ, inferInstance, hfin_ψ, hsurj_ψ,
    (pullback_projTwistingClass_toProjSym E v hv).trans hE⟩

end LinearProjectionToProj

end

end TauCeti.AlgebraicGeometry.AbelianVariety
