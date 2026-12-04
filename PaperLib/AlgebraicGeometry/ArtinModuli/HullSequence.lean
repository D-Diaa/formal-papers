module

public import PaperLib.AlgebraicGeometry.ArtinModuli.FirstOrderHull
public import PaperLib.AlgebraicGeometry.ArtinModuli.StackDeform

import Mathlib.RingTheory.Artinian.Module

/-!
# Schlessinger's Minimal-Ideal Hull Sequence over Unramified Cohen Rings

Given a groupoid-valued scheme pseudofunctor `𝒳 : SchPseudofunctor.{u}` satisfying
Rim–Schlessinger homogeneity (`HasStackRimSchlessinger 𝒳`) and finite-dimensionality of tangent
spaces (`HasFiniteDimStackTangentSpaces 𝒳`), together with a finite-field object
`x₀ ∈ 𝒳(Spec k)`, this module builds Schlessinger's minimal-ideal sequence `SchlessingerHullSeq`
over the power series ring `S = MvPowerSeries (Fin d) C.ring`
(`C = PaperLib.AlgebraicGeometry.Stack.mkFiniteTypeCohenRing k`, `d = dim_k t_F`), using the
Artinian quotient and first-order deformation infrastructure from
`PaperLib.AlgebraicGeometry.ArtinModuli.FirstOrderHull` and
`PaperLib.AlgebraicGeometry.ArtinModuli.StackDeform`.

## Main declarations

- `TauCeti.AlgebraicGeometry.SchlessingerHullSeq`: the recursive minimal-ideal chain
  `I_0 ≥ I_1 ≥ ...`, compatible objects `x_n ∈ 𝒳(Spec (S ⧸ I_n))` with framings `β_n` and
  transition isomorphisms `α_n`, first-order tangent surjectivity, and unique minimality at every
  level.
- `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.artin`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.stepHom`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.deformClass`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.stepHom_map_deformClass`,
  `TauCeti.AlgebraicGeometry.SchlessingerHullSeq.stepHom_apply_mk`: Artinian quotient,
  transition-map, and deformation-class accessors and evaluation lemmas.
- `TauCeti.AlgebraicGeometry.exists_minimal_liftable_ideal`: given `𝔪 ^ N ≤ I ≤ 𝔪` and
  `ξ ∈ F(S ⧸ I)`, produces a smallest ideal `J` with `𝔪 * I ≤ J ≤ I` to which `ξ` lifts (via
  Artinianity of `S ⧸ 𝔪 * I`, codimension-1 hyperplanes in `I ⧸ K`, and Rim–Schlessinger gluing
  `stackRS_glue_right`).
- `TauCeti.AlgebraicGeometry.exists_trans_of_map_mk_eq`: extracts a framing-compatible transition
  isomorphism from an equality of deformation classes in `stackDeformFunctorZ`.
- `TauCeti.AlgebraicGeometry.exists_schlessingerHullSeq`: constructs a nonempty
  `SchlessingerHullSeq 𝒳 x₀` under `[IsInGroupoids 𝒳]`, `[HasStackRimSchlessinger 𝒳]`, and
  `[HasFiniteDimStackTangentSpaces 𝒳]`.
-/

@[expose] public section

open CategoryTheory Limits Opposite IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open PaperLib.CategoryTheory.Pseudofunctor (IsInGroupoids)
open TauCeti.Deformation
open TauCeti.Deformation.ArtinLocalAlg
open PaperLib.AlgebraicGeometry.ArtinModuli

attribute [local instance] uliftCategory

/-! ### Schlessinger's Minimal-Ideal Sequence for Stacks -/

section MinimalIdealSequence

/-- Schlessinger's minimal-ideal sequence `(I_n, x_n, β_n, α_n)` over the power series ring
`MvPowerSeries (Fin d) C.ring` for a scheme pseudofunctor `𝒳` at a finite-field object
`x₀ ∈ 𝒳(Spec k)`. -/
structure SchlessingerHullSeq (𝒳 : SchPseudofunctor.{u}) {k : Type u} [Field k] [Finite k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) where
  /-- Unramified Cohen ring of `k`. -/
  C : PaperLib.AlgebraicGeometry.Stack.FiniteTypeCohenRing k
  /-- Number of power-series variables `d` (equals `dim_k t_F` in the constructed hull). -/
  d : ℕ
  /-- Descending chain of ideals `I_0 ≥ I_1 ≥ ...` of `MvPowerSeries (Fin d) C.ring`. -/
  I : ℕ → Ideal (MvPowerSeries (Fin d) C.ring)
  /-- Base ideal `I_0 = firstOrderIdeal C.toUnramifiedCohenRing d`. -/
  I_zero : I 0 = firstOrderIdeal C.toUnramifiedCohenRing d
  /-- Every `I_n` lies inside the maximal ideal `𝔪` of `MvPowerSeries (Fin d) C.ring`. -/
  I_le_max : ∀ n, I n ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)
  /-- Descending inclusion `I_{n+1} ≤ I_n`. -/
  I_antitone : ∀ n, I (n + 1) ≤ I n
  /-- One-step filtration bound `𝔪 * I_n ≤ I_{n+1}`. -/
  max_mul_le : ∀ n, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) * I n ≤ I (n + 1)
  /-- Adic power bound `𝔪 ^ (n + 2) ≤ I_n`. -/
  pow_le : ∀ n, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ (n + 2) ≤ I n
  /-- Object `x_n ∈ 𝒳(Spec (S ⧸ I_n))` at level `n`. -/
  obj : ∀ n, 𝒳.obj (.mk (op (Spec (CommRingCat.of
    (quotArtin C.toUnramifiedCohenRing d (I n) (I_le_max n) ⟨n + 2, pow_le n⟩).obj.left))))
  /-- Framing isomorphism `β_n : aug^* x_n ≅ x₀` over `Spec k`. -/
  framing : ∀ n, (𝒳.map (artinAugSpec
    (quotArtin C.toUnramifiedCohenRing d (I n) (I_le_max n)
      ⟨n + 2, pow_le n⟩)).op.toLoc).toFunctor.obj (obj n) ≅ x₀
  /-- Transition isomorphism `α_n : q_{n+1, n}^* x_{n+1} ≅ x_n`. -/
  trans : ∀ n, (𝒳.map (artinHomSpec
    (quotArtinHom C.toUnramifiedCohenRing d
      (h₁ := I_le_max (n + 1)) (hp₁ := ⟨n + 3, pow_le (n + 1)⟩)
      (h₂ := I_le_max n) (hp₂ := ⟨n + 2, pow_le n⟩) (I_antitone n))).op.toLoc).toFunctor.obj
      (obj (n + 1)) ≅ obj n
  /-- Compatibility of `trans n` with `framing n` and `framing (n + 1)`. -/
  trans_framing : ∀ n,
    (𝒳.map (artinAugSpec
      (quotArtin C.toUnramifiedCohenRing d (I n) (I_le_max n)
        ⟨n + 2, pow_le n⟩)).op.toLoc).toFunctor.map
        (trans n).hom ≫ (framing n).hom =
      (mcIso (obj (n + 1))
        (artinHomSpec (quotArtinHom C.toUnramifiedCohenRing d
          (h₁ := I_le_max (n + 1)) (hp₁ := ⟨n + 3, pow_le (n + 1)⟩)
          (h₂ := I_le_max n) (hp₂ := ⟨n + 2, pow_le n⟩) (I_antitone n)))
        (artinAugSpec (quotArtin C.toUnramifiedCohenRing d (I n) (I_le_max n)
          ⟨n + 2, pow_le n⟩))
        (artinAugSpec (quotArtin C.toUnramifiedCohenRing d (I (n + 1)) (I_le_max (n + 1))
          ⟨n + 3, pow_le (n + 1)⟩))
        (artinAugSpec_comp_artinHomSpecZ _)).inv ≫ (framing (n + 1)).hom
  /-- First-order tangent surjectivity of `(obj 0, framing 0)` onto
  `TangentSpace (stackDeformFunctorZ 𝒳 x₀)`. -/
  tangent_surj : ∀ [HasSchlessingerH0 (stackDeformFunctorZ 𝒳 x₀)]
      [HasSchlessingerH2 (stackDeformFunctorZ 𝒳 x₀)]
      (v : TangentSpace (stackDeformFunctorZ 𝒳 x₀)),
    ∃ δ : quotArtin C.toUnramifiedCohenRing d (I 0) (I_le_max 0) ⟨2, pow_le 0⟩ ⟶ dualNumbers ℤ k,
      (stackDeformFunctorZ 𝒳 x₀).map δ
        (_root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ _) ⟨obj 0, framing 0⟩) = v.val
  /-- Unique minimality of `I_{n+1}` among liftable ideals `K` with `𝔪 * I_n ≤ K ≤ I_n`. -/
  minimal : ∀ n (K : Ideal (MvPowerSeries (Fin d) C.ring))
      (hK_mul : IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) * I n ≤ K)
      (hK_le : K ≤ I n),
      let hK_max : K ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) :=
        hK_le.trans (I_le_max n)
      let hK_pow : ∃ N, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ K :=
        ⟨n + 3, by
          rw [pow_succ']
          exact (Ideal.mul_mono_right (pow_le n)).trans hK_mul⟩
      (∃ η : (stackDeformFunctorZ 𝒳 x₀).obj
          (quotArtin C.toUnramifiedCohenRing d K hK_max hK_pow),
        (stackDeformFunctorZ 𝒳 x₀).map
          (quotArtinHom C.toUnramifiedCohenRing d (h₁ := hK_max) (hp₁ := hK_pow)
            (h₂ := I_le_max n) (hp₂ := ⟨n + 2, pow_le n⟩) hK_le) η =
          _root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ _) ⟨obj n, framing n⟩) →
      I (n + 1) ≤ K

/-- Convenience accessor for the `n`-th Artinian quotient `S ⧸ I_n` of a `SchlessingerHullSeq`. -/
noncomputable abbrev SchlessingerHullSeq.artin {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k]
    [Finite k] {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) : ArtinLocalAlg.{0, u} ℤ k :=
  quotArtin H.C.toUnramifiedCohenRing H.d (H.I n) (H.I_le_max n) ⟨n + 2, H.pow_le n⟩

/-- Convenience accessor for the transition quotient `H.artin (n + 1) ⟶ H.artin n`. -/
noncomputable abbrev SchlessingerHullSeq.stepHom {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k]
    [Finite k] {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) : H.artin (n + 1) ⟶ H.artin n :=
  quotArtinHom H.C.toUnramifiedCohenRing H.d (H.I_antitone n)

/-- Framing class of `(H.obj n, H.framing n)` in `(stackDeformFunctorZ 𝒳 x₀).obj (H.artin n)`. -/
noncomputable abbrev SchlessingerHullSeq.deformClass {𝒳 : SchPseudofunctor.{u}} {k : Type u}
    [Field k] [Finite k] {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) : (stackDeformFunctorZ 𝒳 x₀).obj (H.artin n) :=
  _root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ (H.artin n)) ⟨H.obj n, H.framing n⟩

/-- Pushing `H.deformClass (n + 1)` forward along `H.stepHom n` recovers `H.deformClass n`. -/
@[simp]
lemma SchlessingerHullSeq.stepHom_map_deformClass {𝒳 : SchPseudofunctor.{u}} {k : Type u}
    [Field k] [Finite k] {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) :
    (stackDeformFunctorZ 𝒳 x₀).map (H.stepHom n) (H.deformClass (n + 1)) = H.deformClass n := by
  apply _root_.Quotient.sound
  exact ⟨H.trans n, H.trans_framing n⟩

/-- The transition map `H.stepHom n` acts on quotient classes by reducing modulo `H.I n`. -/
lemma SchlessingerHullSeq.stepHom_apply_mk {𝒳 : SchPseudofunctor.{u}} {k : Type u}
    [Field k] [Finite k] {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    (H : SchlessingerHullSeq 𝒳 x₀) (n : ℕ) (s : MvPowerSeries (Fin H.d) H.C.ring) :
    (H.stepHom n).hom.left.hom (Ideal.Quotient.mk (H.I (n + 1)) s) =
      Ideal.Quotient.mk (H.I n) s :=
  quotArtinHom_apply_mk H.C.toUnramifiedCohenRing H.d (H.I_antitone n) s

/-- Single minimal-ideal extension step in Schlessinger's construction: for a scheme
pseudofunctor `𝒳` satisfying `HasStackRimSchlessinger 𝒳`, an ideal `I` of
`MvPowerSeries (Fin d) C.ring` with `𝔪 ^ N ≤ I ≤ 𝔪`, and a deformation class
`ξ ∈ (stackDeformFunctorZ 𝒳 x₀).obj (S ⧸ I)`, there exists a smallest ideal `J` with
`𝔪 * I ≤ J ≤ I` to which `ξ` lifts. -/
theorem exists_minimal_liftable_ideal (𝒳 : SchPseudofunctor.{u})
    [HasStackRimSchlessinger 𝒳] {k : Type u} [Field k]
    (C : PaperLib.UnramifiedCohenRing.{u, u} k) (d : ℕ)
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k)))))
    (I : Ideal (MvPowerSeries (Fin d) C.ring))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring))
    {N : ℕ} (hI_pow : IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I)
    (ξ : (stackDeformFunctorZ 𝒳 x₀).obj (quotArtin C d I hI_le ⟨N, hI_pow⟩)) :
    ∃ (J : Ideal (MvPowerSeries (Fin d) C.ring))
      (hJ_mul : IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) * I ≤ J)
      (hJ_le : J ≤ I)
      (η : (stackDeformFunctorZ 𝒳 x₀).obj
        (quotArtin C d J (hJ_le.trans hI_le)
          ⟨N + 1, by rw [pow_succ']; exact (Ideal.mul_mono_right hI_pow).trans hJ_mul⟩)),
      (stackDeformFunctorZ 𝒳 x₀).map (quotArtinHom C d hJ_le) η = ξ ∧
      ∀ (K : Ideal (MvPowerSeries (Fin d) C.ring))
        (hK_mul : IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) * I ≤ K)
        (hK_le : K ≤ I),
        (∃ ηK : (stackDeformFunctorZ 𝒳 x₀).obj
          (quotArtin C d K (hK_le.trans hI_le)
            ⟨N + 1, by rw [pow_succ']; exact (Ideal.mul_mono_right hI_pow).trans hK_mul⟩),
          (stackDeformFunctorZ 𝒳 x₀).map (quotArtinHom C d hK_le) ηK = ξ) →
        J ≤ K := by
  classical
  let S := MvPowerSeries (Fin d) C.ring
  let 𝔪 : Ideal S := IsLocalRing.maximalIdeal S
  let F := stackDeformFunctorZ 𝒳 x₀
  let mI : Ideal S := 𝔪 * I
  have hmI_le : mI ≤ 𝔪 := Ideal.mul_le_left
  have hmI_pow : ∃ M, 𝔪 ^ M ≤ mI := ⟨N + 1, by rw [pow_succ']; exact Ideal.mul_mono_right hI_pow⟩
  have hArt_mI : IsArtinianRing (S ⧸ mI) := isArtinianRing_quotient_of_pow_le hmI_le hmI_pow
  let Liftable (J : Ideal S) : Prop :=
    ∃ (hJ_mul : mI ≤ J) (hJ_le : J ≤ I),
      ∃ η : F.obj (quotArtin C d J (hJ_le.trans hI_le)
        ⟨N + 1, by rw [pow_succ']; exact (Ideal.mul_mono_right hI_pow).trans hJ_mul⟩),
        F.map (quotArtinHom C d hJ_le) η = ξ
  let T : Set (Ideal (S ⧸ mI)) :=
    { Q | ∃ J : Ideal S, Liftable J ∧ Q = J.map (Ideal.Quotient.mk mI) }
  have hT_nonempty : T.Nonempty := by
    refine ⟨I.map (Ideal.Quotient.mk mI), I, ⟨Ideal.mul_le_right, le_rfl, ?_⟩, rfl⟩
    refine ⟨ξ, ?_⟩
    rw [quotArtinHom_refl, CategoryTheory.Functor.map_id]; rfl
  have hwf : WellFounded ((· < ·) : Ideal (S ⧸ mI) → Ideal (S ⧸ mI) → Prop) :=
    wellFounded_lt
  obtain ⟨Qmin, ⟨J, ⟨hJ_mul, hJ_le, ηJ, hηJ⟩, rfl⟩, hmin⟩ := hwf.has_min T hT_nonempty
  refine ⟨J, hJ_mul, hJ_le, ηJ, hηJ, fun K hK_mul hK_le ⟨ηK, hηK⟩ ↦ ?_⟩
  by_contra hnot
  obtain ⟨v, hvJ, hvK⟩ : ∃ v ∈ J, v ∉ K := Set.not_subset.mp hnot
  have hK_max : K ≤ 𝔪 := hK_le.trans hI_le
  have hK_pow : ∃ M, 𝔪 ^ M ≤ K :=
    ⟨N + 1, by rw [pow_succ']; exact (Ideal.mul_mono_right hI_pow).trans hK_mul⟩
  let AK := quotArtin C d K hK_max hK_pow
  let QI : Ideal AK.obj.left := I.map (Ideal.Quotient.mk K)
  have hQI_mul : IsLocalRing.maximalIdeal AK.obj.left * QI = ⊥ := by
    have hmul : (IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk K) *
        I.map (Ideal.Quotient.mk K) = ⊥ := by
      rw [← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      exact hK_mul
    rw [maximalIdeal_quotArtin C d K hK_max hK_pow]
    exact hmul
  let _ : Module k QI := moduleResidueOfMaximalIdealMulEqBot QI hQI_mul
  let vbar : QI := ⟨Ideal.Quotient.mk K v, Ideal.mem_map_of_mem _ (hJ_le hvJ)⟩
  have hvbar_ne : vbar ∉ (⊥ : Submodule k QI) := by
    rw [Submodule.mem_bot]
    intro h0
    have h0' : Ideal.Quotient.mk K v = 0 := congrArg Subtype.val h0
    exact hvK (Ideal.Quotient.eq_zero_iff_mem.mp h0')
  obtain ⟨ℓ, hℓv, _⟩ := Submodule.exists_le_ker_of_notMem hvbar_ne
  let Hk : Submodule k QI := LinearMap.ker ℓ
  let H_AK : Submodule AK.obj.left QI :=
    (submoduleOrderIsoOfMaximalIdealMulEqBot QI hQI_mul).symm Hk
  let H_ideal : Ideal AK.obj.left := H_AK.map QI.subtype
  let L : Ideal S := H_ideal.comap (Ideal.Quotient.mk K)
  have hKL : K ≤ L := fun s hs ↦ by
    change Ideal.Quotient.mk K s ∈ H_ideal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs]
    exact H_ideal.zero_mem
  have hLI : L ≤ I := fun s hs ↦ by
    obtain ⟨⟨x, hxI⟩, _, hx_eq⟩ := hs
    have hxs : Ideal.Quotient.mk K s = x := hx_eq.symm
    have hs_mem : Ideal.Quotient.mk K s ∈ I.map (Ideal.Quotient.mk K) := by rw [hxs]; exact hxI
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hs_mem
    obtain ⟨t, htI, hts⟩ := hs_mem
    have hdiff : s - t ∈ K := Ideal.Quotient.eq.mp hts.symm
    have hrew : s = t + (s - t) := (add_sub_cancel t s).symm
    rw [hrew]
    exact add_mem htI (hK_le hdiff)
  have hvL : v ∉ L := fun hv ↦ by
    obtain ⟨y, hyH, hy_eq⟩ := hv
    have hyv : y = vbar := Subtype.ext hy_eq
    subst hyv
    exact hℓv (by exact hyH)
  have hJL_sup : J ⊔ L = I := by
    refine le_antisymm (sup_le hJ_le hLI) fun z hzI ↦ ?_
    let zbar : QI := ⟨Ideal.Quotient.mk K z, Ideal.mem_map_of_mem _ hzI⟩
    let c : k := ℓ zbar * (ℓ vbar)⁻¹
    obtain ⟨s, hs⟩ := cohenPowAug_surjective C d c
    have hrem_ker : zbar - c • vbar ∈ Hk := by
      change ℓ (zbar - c • vbar) = 0
      rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hℓv, mul_one, sub_self]
    let mkKs : AK.obj.left := Ideal.Quotient.mk K s
    have hsmul_eq : c • vbar = mkKs • vbar := by
      have h1 := smul_moduleResidueOfMaximalIdealMulEqBot QI hQI_mul mkKs vbar
      have haug : AK.augmentation mkKs = c :=
        (quotArtin_augmentation_mk C d K hK_max hK_pow s).trans hs
      rw [haug] at h1
      exact h1
    have hrem_mem : z - s * v ∈ L := by
      change Ideal.Quotient.mk K (z - s * v) ∈ H_ideal
      refine ⟨zbar - c • vbar, hrem_ker, ?_⟩
      change ((zbar - c • vbar : QI) : AK.obj.left) = Ideal.Quotient.mk K (z - s * v)
      rw [hsmul_eq]
      change (Ideal.Quotient.mk K z - Ideal.Quotient.mk K s * Ideal.Quotient.mk K v : S ⧸ K) =
        Ideal.Quotient.mk K (z - s * v)
      rw [map_sub, map_mul]
    have hrew : z = s * v + (z - s * v) := (add_sub_cancel (s * v) z).symm
    rw [hrew]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ hvJ) hrem_mem
  have hJL_lt : (J ⊓ L).map (Ideal.Quotient.mk mI) < J.map (Ideal.Quotient.mk mI) := by
    refine lt_of_le_of_ne (Ideal.map_mono inf_le_left) fun heq ↦ ?_
    have hv_in : Ideal.Quotient.mk mI v ∈ (J ⊓ L).map (Ideal.Quotient.mk mI) := by
      rw [heq]; exact Ideal.mem_map_of_mem _ hvJ
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hv_in
    obtain ⟨u, ⟨_, huL⟩, huv⟩ := hv_in
    have hdiff : v - u ∈ mI := Ideal.Quotient.eq.mp huv.symm
    have hrew : v = u + (v - u) := (add_sub_cancel u v).symm
    rw [hrew] at hvL
    exact hvL (add_mem huL (hKL (hK_mul hdiff)))
  have hJL_mul : mI ≤ J ⊓ L := le_inf hJ_mul (hK_mul.trans hKL)
  have hJL_le : J ⊓ L ≤ I := inf_le_left.trans hJ_le
  have hL_mul : mI ≤ L := hK_mul.trans hKL
  let AJ := quotArtin C d J (hJ_le.trans hI_le)
    ⟨N + 1, by rw [pow_succ']; exact (Ideal.mul_mono_right hI_pow).trans hJ_mul⟩
  let AL := quotArtin C d L (hLI.trans hI_le)
    ⟨N + 1, by rw [pow_succ']; exact (Ideal.mul_mono_right hI_pow).trans hL_mul⟩
  let AI := quotArtin C d I hI_le ⟨N, hI_pow⟩
  let AJL := quotArtin C d (J ⊓ L) (hJL_le.trans hI_le)
    ⟨N + 1, by rw [pow_succ']; exact (Ideal.mul_mono_right hI_pow).trans hJL_mul⟩
  let qKL : AK ⟶ AL := quotArtinHom C d hKL
  let qLI : AL ⟶ AI := quotArtinHom C d hLI
  let ηL : F.obj AL := F.map qKL ηK
  have hηL : F.map qLI ηL = ξ := by
    have hcomp : F.map qLI (F.map qKL ηK) = F.map (qKL ≫ qLI) ηK := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    rw [hcomp]
    have hq : qKL ≫ qLI = quotArtinHom C d hK_le := quotArtinHom_comp C d hKL hLI
    rw [hq]
    exact hηK
  let p₁ : CommRingCat.of AJL.obj.left ⟶ CommRingCat.of AJ.obj.left :=
    CommRingCat.ofHom (quotArtinHom C d (inf_le_left : J ⊓ L ≤ J)).hom.left.hom.toRingHom
  let p₂ : CommRingCat.of AJL.obj.left ⟶ CommRingCat.of AL.obj.left :=
    CommRingCat.ofHom (quotArtinHom C d (inf_le_right : J ⊓ L ≤ L)).hom.left.hom.toRingHom
  let fR : CommRingCat.of AJ.obj.left ⟶ CommRingCat.of AI.obj.left :=
    CommRingCat.ofHom (quotArtinHom C d hJ_le).hom.left.hom.toRingHom
  let gR : CommRingCat.of AL.obj.left ⟶ CommRingCat.of AI.obj.left :=
    CommRingCat.ofHom (quotArtinHom C d hLI).hom.left.hom.toRingHom
  have hp₁_mk : ∀ s : S, p₁.hom (Ideal.Quotient.mk (J ⊓ L) s) = Ideal.Quotient.mk J s :=
    fun s ↦ quotArtinHom_apply_mk C d (inf_le_left : J ⊓ L ≤ J) s
  have hp₂_mk : ∀ s : S, p₂.hom (Ideal.Quotient.mk (J ⊓ L) s) = Ideal.Quotient.mk L s :=
    fun s ↦ quotArtinHom_apply_mk C d (inf_le_right : J ⊓ L ≤ L) s
  have hfR_mk : ∀ s : S, fR.hom (Ideal.Quotient.mk J s) = Ideal.Quotient.mk I s :=
    fun s ↦ quotArtinHom_apply_mk C d hJ_le s
  have hgR_mk : ∀ s : S, gR.hom (Ideal.Quotient.mk L s) = Ideal.Quotient.mk I s :=
    fun s ↦ quotArtinHom_apply_mk C d hLI s
  have hcomm : p₁ ≫ fR = p₂ ≫ gR := by
    apply CommRingCat.hom_ext; ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := J ⊓ L) x
    change fR.hom (p₁.hom (Ideal.Quotient.mk (J ⊓ L) s)) =
      gR.hom (p₂.hom (Ideal.Quotient.mk (J ⊓ L) s))
    rw [hp₁_mk, hfR_mk, hp₂_mk, hgR_mk]
  have hinj : ∀ x y : AJL.obj.left, p₁.hom x = p₁.hom y → p₂.hom x = p₂.hom y → x = y := by
    intro x y h1 h2
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := J ⊓ L) x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := J ⊓ L) y
    rw [hp₁_mk, hp₁_mk] at h1
    rw [hp₂_mk, hp₂_mk] at h2
    apply Ideal.Quotient.eq.mpr
    exact ⟨Ideal.Quotient.eq.mp h1, Ideal.Quotient.eq.mp h2⟩
  have hsurj : ∀ (a : AJ.obj.left) (b : AL.obj.left), fR.hom a = gR.hom b →
      ∃ x : AJL.obj.left, p₁.hom x = a ∧ p₂.hom x = b := by
    intro a b hab
    obtain ⟨s₁, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) a
    obtain ⟨s₂, rfl⟩ := Ideal.Quotient.mk_surjective (I := L) b
    rw [hfR_mk, hgR_mk] at hab
    have hdiff : s₁ - s₂ ∈ I := Ideal.Quotient.eq.mp hab
    rw [← hJL_sup, Submodule.mem_sup] at hdiff
    obtain ⟨u, huJ, w, hwL, huw⟩ := hdiff
    refine ⟨Ideal.Quotient.mk (J ⊓ L) (s₁ - u), ?_, ?_⟩
    · rw [hp₁_mk]
      apply Ideal.Quotient.eq.mpr
      have : s₁ - u - s₁ = -u := by rw [sub_right_comm, sub_self, zero_sub]
      rw [this]; exact neg_mem huJ
    · rw [hp₂_mk]
      apply Ideal.Quotient.eq.mpr
      have : s₁ - u - s₂ = w := by rw [sub_right_comm, ← huw, add_sub_cancel_left]
      rw [this]; exact hwL
  have hg_surj : Function.Surjective gR.hom := quotArtinHom_surjective C d hLI
  have hg_sq : RingHom.ker gR.hom ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨s₁, rfl⟩ := Ideal.Quotient.mk_surjective (I := L) a
    obtain ⟨s₂, rfl⟩ := Ideal.Quotient.mk_surjective (I := L) b
    have hs₁ : s₁ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← hgR_mk s₁]; exact ha)
    have hs₂ : s₂ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← hgR_mk s₂]; exact hb)
    change (Ideal.Quotient.mk L s₁ : S ⧸ L) * (Ideal.Quotient.mk L s₂ : S ⧸ L) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hL_mul (Ideal.mul_mem_mul (hI_le hs₁) hs₂)
  let qJI : AJ ⟶ AI := quotArtinHom C d hJ_le
  let qJL_J : AJL ⟶ AJ := quotArtinHom C d (inf_le_left : J ⊓ L ≤ J)
  let qJL_I : AJL ⟶ AI := quotArtinHom C d hJL_le
  induction hηJ_eq : ηJ using _root_.Quotient.inductionOn with
  | h rJ =>
    induction hηL_eq : ηL using _root_.Quotient.inductionOn with
    | h rL =>
      have heq_I : F.map qJI (_root_.Quotient.mk _ rJ) =
          F.map qLI (_root_.Quotient.mk _ rL) := by
        rw [← hηJ_eq, ← hηL_eq, hηJ, hηL]
      obtain ⟨αI, hαI⟩ := _root_.Quotient.exact heq_I
      let αI' : (𝒳.map (Spec.map fR).op.toLoc).toFunctor.obj rJ.1 ≅
          (𝒳.map (Spec.map gR).op.toLoc).toFunctor.obj rL.1 := αI
      obtain ⟨w, e₁, e₂, _⟩ :=
        stackRS_glue_right 𝒳 p₁ p₂ fR gR hcomm hinj hsurj hg_surj hg_sq rJ.1 rL.1 αI'
      let e₁' : (𝒳.map (artinHomSpec qJL_J).op.toLoc).toFunctor.obj w ≅ rJ.1 := e₁
      let βw : (𝒳.map (artinAugSpec AJL).op.toLoc).toFunctor.obj w ≅ x₀ :=
        mcIso w (artinHomSpec qJL_J) (artinAugSpec AJ) (artinAugSpec AJL)
          (artinAugSpec_comp_artinHomSpecZ qJL_J) ≪≫
          (𝒳.map (artinAugSpec AJ).op.toLoc).toFunctor.mapIso e₁' ≪≫ rJ.2
      let ηJL : F.obj AJL := _root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ AJL) ⟨w, βw⟩
      have hηJL_J : F.map qJL_J ηJL = ηJ := by
        rw [hηJ_eq]
        apply _root_.Quotient.sound
        refine ⟨e₁', ?_⟩
        dsimp only [βw, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
        rw [Iso.inv_hom_id_assoc]
      have hηJL_I : F.map qJL_I ηJL = ξ := by
        have hcomp : F.map qJI (F.map qJL_J ηJL) = F.map (qJL_J ≫ qJI) ηJL := by
          rw [CategoryTheory.Functor.map_comp]; rfl
        have hq : qJL_J ≫ qJI = qJL_I :=
          quotArtinHom_comp C d (inf_le_left : J ⊓ L ≤ J) hJ_le
        rw [← hq, ← hcomp, hηJL_J, hηJ]
      have hmemT : (J ⊓ L).map (Ideal.Quotient.mk mI) ∈ T :=
        ⟨J ⊓ L, ⟨hJL_mul, hJL_le, ηJL, hηJL_I⟩, rfl⟩
      exact hmin _ hmemT hJL_lt

/-- Extract a framing-compatible transition isomorphism from an equality of quotient classes in
`stackDeformFunctorZ 𝒳 x₀` along a morphism `f : A ⟶ B` in `ArtinLocalAlg.{0, u} ℤ k`. -/
lemma exists_trans_of_map_mk_eq {𝒳 : SchPseudofunctor.{u}} {k : Type u} [Field k]
    {x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
    {A B : ArtinLocalAlg.{0, u} ℤ k} (f : A ⟶ B)
    (p : Σ x : 𝒳.obj (.mk (op (Spec (CommRingCat.of A.obj.left)))),
      (𝒳.map (artinAugSpec A).op.toLoc).toFunctor.obj x ≅ x₀)
    (q : Σ x : 𝒳.obj (.mk (op (Spec (CommRingCat.of B.obj.left)))),
      (𝒳.map (artinAugSpec B).op.toLoc).toFunctor.obj x ≅ x₀)
    (h : (stackDeformFunctorZ 𝒳 x₀).map f
        (_root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ A) p) =
      _root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ B) q) :
    ∃ e : (𝒳.map (artinHomSpec f).op.toLoc).toFunctor.obj p.1 ≅ q.1,
      (𝒳.map (artinAugSpec B).op.toLoc).toFunctor.map e.hom ≫ q.2.hom =
        (mcIso p.1 (artinHomSpec f) (artinAugSpec B) (artinAugSpec A)
          (artinAugSpec_comp_artinHomSpecZ f)).inv ≫ p.2.hom :=
  _root_.Quotient.exact h

/-- **Existence of Schlessinger's minimal-ideal hull sequence** for any groupoid-valued scheme
pseudofunctor `𝒳` with Rim–Schlessinger homogeneity (`HasStackRimSchlessinger 𝒳`) and
finite-dimensional tangent spaces (`HasFiniteDimStackTangentSpaces 𝒳`) at any finite-field object
`x₀ ∈ 𝒳(Spec k)`. -/
theorem exists_schlessingerHullSeq (𝒳 : SchPseudofunctor.{u}) [IsInGroupoids 𝒳]
    [HasStackRimSchlessinger 𝒳] [HasFiniteDimStackTangentSpaces 𝒳]
    {k : Type u} [Field k] [Finite k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    Nonempty (SchlessingerHullSeq 𝒳 x₀) := by
  classical
  have _ : HasSchlessingerH0 (stackDeformFunctorZ 𝒳 x₀) :=
    hasSchlessingerH0_stackDeformFunctorZ 𝒳 x₀
  have _ : HasSchlessingerH2 (stackDeformFunctorZ 𝒳 x₀) :=
    hasSchlessingerH2_stackDeformFunctorZ 𝒳 x₀
  have _ : HasSchlessingerH3 (stackDeformFunctorZ 𝒳 x₀) :=
    hasSchlessingerH3_stackDeformFunctorZ 𝒳 x₀
  let C := PaperLib.AlgebraicGeometry.Stack.mkFiniteTypeCohenRing k
  let F := stackDeformFunctorZ 𝒳 x₀
  let d := Module.finrank k (TangentSpace F)
  let S := MvPowerSeries (Fin d) C.ring
  let 𝔪 : Ideal S := IsLocalRing.maximalIdeal S
  obtain ⟨ξ₀, hξ₀⟩ := exists_firstOrder_universal_deform C.toUnramifiedCohenRing F
  let StepData (n : ℕ) :=
    Σ' (I : Ideal S) (hI_le : I ≤ 𝔪) (hI_pow : 𝔪 ^ (n + 2) ≤ I),
      F.obj (quotArtin C.toUnramifiedCohenRing d I hI_le ⟨n + 2, hI_pow⟩)
  have hstep : ∀ (n : ℕ) (s : StepData n),
      ∃ s' : StepData (n + 1),
        ∃ (h_mul : 𝔪 * s.1 ≤ s'.1) (h_le : s'.1 ≤ s.1),
          F.map (quotArtinHom C.toUnramifiedCohenRing d (h₁ := s'.2.1) (hp₁ := ⟨n + 3, s'.2.2.1⟩)
            (h₂ := s.2.1) (hp₂ := ⟨n + 2, s.2.2.1⟩) h_le) s'.2.2.2 = s.2.2.2 ∧
          ∀ (K : Ideal S) (hK_mul : 𝔪 * s.1 ≤ K) (hK_le : K ≤ s.1),
            (∃ ηK : F.obj (quotArtin C.toUnramifiedCohenRing d K (hK_le.trans s.2.1)
                ⟨n + 3, by rw [pow_succ']; exact (Ideal.mul_mono_right s.2.2.1).trans hK_mul⟩),
              F.map (quotArtinHom C.toUnramifiedCohenRing d hK_le) ηK = s.2.2.2) →
            s'.1 ≤ K := fun n s ↦ by
    obtain ⟨J, hJ_mul, hJ_le, η, hη, hmin⟩ :=
      exists_minimal_liftable_ideal 𝒳 C.toUnramifiedCohenRing d x₀ s.1 s.2.1 s.2.2.1 s.2.2.2
    have hJ_pow : 𝔪 ^ (n + 3) ≤ J := by
      rw [pow_succ']; exact (Ideal.mul_mono_right s.2.2.1).trans hJ_mul
    exact ⟨⟨J, hJ_le.trans s.2.1, hJ_pow, η⟩, hJ_mul, hJ_le, hη, hmin⟩
  choose nextStep hnext_mul hnext_le hnext_map hnext_min using hstep
  let seq : ∀ n : ℕ, StepData n := Nat.rec
    ⟨firstOrderIdeal C.toUnramifiedCohenRing d,
      firstOrderIdeal_le_maximalIdeal C.toUnramifiedCohenRing d,
      maximalIdeal_sq_le_firstOrderIdeal C.toUnramifiedCohenRing d, ξ₀⟩
    (fun n s ↦ nextStep n s)
  have hrep : ∀ n : ℕ, ∃ p : Σ x : 𝒳.obj (.mk (op (Spec (CommRingCat.of
      (quotArtin C.toUnramifiedCohenRing d (seq n).1 (seq n).2.1
        ⟨n + 2, (seq n).2.2.1⟩).obj.left)))),
      (𝒳.map (artinAugSpec
        (quotArtin C.toUnramifiedCohenRing d (seq n).1 (seq n).2.1
          ⟨n + 2, (seq n).2.2.1⟩)).op.toLoc).toFunctor.obj x ≅ x₀,
      _root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ _) p = (seq n).2.2.2 := fun n ↦
    _root_.Quotient.exists_rep (seq n).2.2.2
  choose rep hrep_eq using hrep
  have htrans_ex : ∀ n : ℕ,
      ∃ e : (𝒳.map (artinHomSpec
        (quotArtinHom C.toUnramifiedCohenRing d
          (h₁ := (seq (n + 1)).2.1) (hp₁ := ⟨n + 3, (seq (n + 1)).2.2.1⟩)
          (h₂ := (seq n).2.1) (hp₂ := ⟨n + 2, (seq n).2.2.1⟩)
          (hnext_le n (seq n)))).op.toLoc).toFunctor.obj (rep (n + 1)).1 ≅ (rep n).1,
        (𝒳.map (artinAugSpec
          (quotArtin C.toUnramifiedCohenRing d (seq n).1 (seq n).2.1
            ⟨n + 2, (seq n).2.2.1⟩)).op.toLoc).toFunctor.map
            e.hom ≫ (rep n).2.hom =
          (mcIso (rep (n + 1)).1
            (artinHomSpec (quotArtinHom C.toUnramifiedCohenRing d
              (h₁ := (seq (n + 1)).2.1) (hp₁ := ⟨n + 3, (seq (n + 1)).2.2.1⟩)
              (h₂ := (seq n).2.1) (hp₂ := ⟨n + 2, (seq n).2.2.1⟩)
              (hnext_le n (seq n))))
            (artinAugSpec (quotArtin C.toUnramifiedCohenRing d (seq n).1 (seq n).2.1
              ⟨n + 2, (seq n).2.2.1⟩))
            (artinAugSpec (quotArtin C.toUnramifiedCohenRing d (seq (n + 1)).1 (seq (n + 1)).2.1
              ⟨n + 3, (seq (n + 1)).2.2.1⟩))
            (artinAugSpec_comp_artinHomSpecZ _)).inv ≫ (rep (n + 1)).2.hom := fun n ↦ by
    have hq : F.map (quotArtinHom C.toUnramifiedCohenRing d (hnext_le n (seq n)))
        (_root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ _) (rep (n + 1))) =
        _root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ _) (rep n) := by
      rw [hrep_eq (n + 1), hrep_eq n]
      exact hnext_map n (seq n)
    exact exists_trans_of_map_mk_eq _ (rep (n + 1)) (rep n) hq
  choose tr htr using htrans_ex
  exact ⟨{
    C := C
    d := d
    I := fun n ↦ (seq n).1
    I_zero := rfl
    I_le_max := fun n ↦ (seq n).2.1
    I_antitone := fun n ↦ hnext_le n (seq n)
    max_mul_le := fun n ↦ hnext_mul n (seq n)
    pow_le := fun n ↦ (seq n).2.2.1
    obj := fun n ↦ (rep n).1
    framing := fun n ↦ (rep n).2
    trans := tr
    trans_framing := htr
    tangent_surj := fun v ↦ by
      rw [hrep_eq 0]
      exact hξ₀ v
    minimal := fun n K hK_mul hK_le hex ↦ by
      apply hnext_min n (seq n) K hK_mul hK_le
      obtain ⟨η, hη⟩ := hex
      exact ⟨η, hη.trans (hrep_eq n)⟩ }⟩

end MinimalIdealSequence

end TauCeti.AlgebraicGeometry
