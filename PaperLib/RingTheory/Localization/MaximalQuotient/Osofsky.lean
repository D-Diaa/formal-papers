module

public import PaperLib.RingTheory.Coherent.Semihereditary
public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Singular
public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import PaperLib.RingTheory.Semisimple.Homological

import PaperLib.RingTheory.QuasiFrobenius.BassPapp
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Hereditary Nonsingularity, Injective Quotients, and Osofsky's Hereditary Self-Injective Theorem

This module establishes left nonsingularity of left semihereditary, left hereditary, and von Neumann
regular rings, characterizes left hereditary rings via injectivity of quotients of injective left
modules, and proves Osofsky's theorem that every left hereditary left self-injective ring is
semisimple.

First, if `R` is left semihereditary, every principal left ideal `Ideal.span {a}` is projective, so
its right-multiplication presentation `R → Ideal.span {a}` splits and forces the left annihilator
`Ideal.torsionOf R R a` to admit a nonzero complement whenever `a ≠ 0`; hence `R` is left
nonsingular (`Ring.IsSemihereditary.isLeftNonsingular`). Consequently, left hereditary rings and
von Neumann regular rings are left nonsingular (`Ring.IsHereditary.isLeftNonsingular`,
`Ring.IsVonNeumannRegular.isSemihereditary`, `Ring.IsVonNeumannRegular.isLeftNonsingular`).

Second, we prove the universe-polymorphic injective-quotient permanence property over left
hereditary rings (`Ring.IsHereditary.injective_quotient`, with zero universe-smallness assumptions)
and its converse characterization (`Ring.isHereditary_iff_forall_injective_quotient`).

Third, we prove **Osofsky's hereditary self-injective theorem**
(`Ring.isSemisimpleRing_of_isVonNeumannRegular_of_isLeftSelfInjective_of_isHereditary`,
`Ring.isSemisimpleRing_of_isLeftSelfInjective_of_isHereditary`): every left hereditary left
self-injective ring is von Neumann regular
(`Ring.IsHereditary.isVonNeumannRegular_of_isLeftSelfInjective`) and admits no infinite
pairwise-orthogonal sequence of nonzero idempotents
(`Ring.not_exists_isOrthogonalIdempotentSeq_of_isLeftSelfInjective_of_isHereditary`), via an
almost-disjoint family indexed by `ℕ → Bool`, dual-basis coordinates on a projective left ideal, and
Cantor diagonalization. As a consequence, `ℕ → ℚ` is not hereditary
(`Ring.not_isHereditary_nat_arrow_rat`), and concrete nontrivial witnesses (`ℕ → ℚ`, `ℤ`, `ZMod 4`)
strictly separate the hypotheses of Osofsky's theorem.

## Main declarations

* `Ring.IsSemihereditary.isLeftNonsingular`, `Ring.IsHereditary.isLeftNonsingular`,
  `Ring.IsVonNeumannRegular.isSemihereditary`, `Ring.IsVonNeumannRegular.isLeftNonsingular`:
  left nonsingularity of left semihereditary, left hereditary, and von Neumann regular rings.
* `Ring.IsHereditary.injective_quotient`, `Ring.isHereditary_iff_forall_injective_quotient`:
  universe-polymorphic injectivity of quotients of injective modules over left hereditary rings, and
  the equivalence characterizing `Ring.IsHereditary`.
* `Ring.IsHereditary.isVonNeumannRegular_of_isLeftSelfInjective`,
  `Ring.not_exists_isOrthogonalIdempotentSeq_of_isLeftSelfInjective_of_isHereditary`,
  `Ring.isSemisimpleRing_of_isVonNeumannRegular_of_isLeftSelfInjective_of_isHereditary`,
  `Ring.isSemisimpleRing_of_isLeftSelfInjective_of_isHereditary`: Osofsky's hereditary
  self-injective theorem.
* `Ring.not_isHereditary_nat_arrow_rat`,
  `Ring.isVonNeumannRegular_nat_arrow_rat_and_not_isHereditary`,
  `Ring.isHereditary_int_and_not_isLeftSelfInjective`,
  `Ring.isSelfInjective_zmod_four_and_not_isHereditary`: non-hereditariness of `ℕ → ℚ` and concrete
  nontrivial separation witnesses for Osofsky's theorem.
-/

public section

universe u v

namespace PaperLib.Ring

open _root_.Ring

/-! ### Left nonsingularity of semihereditary, hereditary, and von Neumann regular rings -/

section Nonsingularity

variable {R : Type u} [Ring R]

/-- Every left semihereditary ring `R` is left nonsingular: for any `a : R`, projectivity of the
principal left ideal `Ideal.span {a}` splits the right-multiplication surjection `r ↦ r * a`, so an
essential left annihilator `Ideal.torsionOf R R a` forces `a = 0`. -/
theorem IsSemihereditary.isLeftNonsingular [IsSemihereditary R] : IsLeftNonsingular R := by
  rw [isLeftNonsingular_iff, Module.isNonsingular_iff_forall_ne_zero]
  intro a hess
  let I : Ideal R := Ideal.span ({a} : Set R)
  have hI_proj : Module.Projective R I :=
    isSemihereditary_iff_forall_fg_ideal_projective.mp ‹_› (Submodule.fg_span_singleton a)
  let aI : I := ⟨a, Ideal.mem_span_singleton_self a⟩
  let f : R →ₗ[R] I := LinearMap.toSpanSingleton R I aI
  have hf : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨r, Subtype.ext rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hdisj : Ideal.torsionOf R R a ⊓ LinearMap.range s = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro r ⟨hr_ann, y, rfl⟩
    have hfy : (f (s y) : R) = 0 := by
      change s y ∈ Ideal.torsionOf R R a at hr_ann
      change s y * a = 0
      rwa [Ideal.mem_torsionOf_iff, smul_eq_mul] at hr_ann
    have hy : y = 0 := Subtype.ext ((congrArg Subtype.val (DFunLike.congr_fun hs y)).symm.trans hfy)
    rw [hy, map_zero]
  have hrange_bot : LinearMap.range s = ⊥ := TauCeti.isEssential_iff.mp hess _ hdisj
  have hsa : s aI = 0 := (Submodule.mem_bot R).mp (hrange_bot ▸ LinearMap.mem_range_self s aI)
  have haI : aI = 0 := by
    calc
      aI = f (s aI) := (DFunLike.congr_fun hs aI).symm
      _ = 0 := by rw [hsa, map_zero]
  exact congrArg Subtype.val haI

/-- Every left hereditary ring `R` is left nonsingular. -/
theorem IsHereditary.isLeftNonsingular [IsHereditary R] : IsLeftNonsingular R :=
  IsSemihereditary.isLeftNonsingular

/-- Every von Neumann regular ring `R` is left semihereditary: every finitely generated left ideal
is generated by an idempotent and is therefore projective over `R`. -/
instance (priority := 100) IsVonNeumannRegular.isSemihereditary [IsVonNeumannRegular R] :
    IsSemihereditary R :=
  isSemihereditary_iff_forall_fg_ideal_projective.mpr fun _ hI ↦ by
    obtain ⟨e, he, rfl⟩ := IsVonNeumannRegular.exists_isIdempotentElem_eq_span_of_fg hI
    exact he.projective_span_singleton

/-- Every von Neumann regular ring `R` is left nonsingular. -/
theorem IsVonNeumannRegular.isLeftNonsingular [IsVonNeumannRegular R] : IsLeftNonsingular R :=
  IsSemihereditary.isLeftNonsingular

end Nonsingularity

/-! ### Injective quotients characterization of left hereditary rings -/

section InjectiveQuotients

/-- Over a left hereditary ring `R : Type u`, every quotient `E ⧸ K` of an injective left `R`-module
`E : Type v` (in any universe `v`, with zero smallness assumptions on `R`) is injective. -/
theorem IsHereditary.injective_quotient {R : Type u} [Ring R] [IsHereditary R]
    {E : Type v} [AddCommGroup E] [Module R E] [Module.Injective R E] (K : Submodule R E) :
    Module.Injective R (E ⧸ K) where
  out X Y _ _ _ _ f hf g := by
    let πY : (Y →₀ R) →ₗ[R] Y := Finsupp.linearCombination R id
    have hπY : Function.Surjective πY :=
      Finsupp.linearCombination_surjective R Function.surjective_id
    let PX : Submodule R (Y →₀ R) := (LinearMap.range f).comap πY
    have : Module.Projective R PX := IsHereditary.projective_of_submodule' PX
    let eX : X ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
    let πX : PX →ₗ[R] LinearMap.range f :=
      (πY.comp PX.subtype).codRestrict (LinearMap.range f) fun z ↦ z.2
    let α : PX →ₗ[R] E ⧸ K := g ∘ₗ eX.symm.toLinearMap ∘ₗ πX
    obtain ⟨αLift, hαLift⟩ :=
      Module.projective_lifting_property K.mkQ α (Submodule.mkQ_surjective K)
    let L : Submodule R (Y →₀ R) := LinearMap.ker πY
    have hLPX : L ≤ PX := fun z hz ↦ by
      change πY z ∈ LinearMap.range f
      rw [LinearMap.mem_ker.mp hz]
      exact zero_mem _
    let ιL : L →ₗ[R] PX := Submodule.inclusion hLPX
    let N₀ : Submodule R (Y →₀ R) := (LinearMap.ker (αLift ∘ₗ ιL)).map L.subtype
    have hN₀L : N₀ ≤ L := Submodule.map_subtype_le L _
    have hN₀PX : N₀ ≤ PX := hN₀L.trans hLPX
    have hα_zero : ∀ {z : Y →₀ R} (hz : z ∈ N₀), αLift ⟨z, hN₀PX hz⟩ = 0 := by
      rintro z ⟨w, hw, rfl⟩
      exact LinearMap.mem_ker.mp hw
    have hsec_ker : ∀ z : Y →₀ R, z - Finsupp.single (πY z) 1 ∈ L := fun z ↦ by
      rw [LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single, one_smul, id_eq, sub_self]
    let rawEnc : (Y →₀ R) → E × Y := fun z ↦
      (αLift ⟨z - Finsupp.single (πY z) 1, hLPX (hsec_ker z)⟩, πY z)
    have hraw_congr : ∀ {z₁ z₂ : Y →₀ R}, z₁ - z₂ ∈ N₀ → rawEnc z₁ = rawEnc z₂ := by
      intro z₁ z₂ hsub
      have hπeq : πY z₁ = πY z₂ :=
        sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp (hN₀L hsub))
      refine Prod.ext ?_ hπeq
      have hdiff : (⟨z₁ - Finsupp.single (πY z₁) 1, hLPX (hsec_ker z₁)⟩ : PX) -
          ⟨z₂ - Finsupp.single (πY z₂) 1, hLPX (hsec_ker z₂)⟩ = ⟨z₁ - z₂, hN₀PX hsub⟩ := by
        ext
        simp [hπeq, sub_sub_sub_cancel_right]
      exact sub_eq_zero.mp (by rw [← map_sub, hdiff, hα_zero hsub])
    let enc : ((Y →₀ R) ⧸ N₀) → E × Y :=
      Quotient.lift rawEnc fun z₁ z₂ hrel ↦
        hraw_congr ((Submodule.quotientRel_def N₀).mp hrel)
    have henc_inj : Function.Injective enc := by
      intro q₁ q₂ hq
      induction q₁ using Submodule.Quotient.induction_on with | _ z₁ =>
      induction q₂ using Submodule.Quotient.induction_on with | _ z₂ =>
      have hπeq : πY z₁ = πY z₂ := congrArg Prod.snd hq
      have hαeq : αLift ⟨z₁ - Finsupp.single (πY z₁) 1, hLPX (hsec_ker z₁)⟩ =
          αLift ⟨z₂ - Finsupp.single (πY z₂) 1, hLPX (hsec_ker z₂)⟩ := congrArg Prod.fst hq
      have hzL : z₁ - z₂ ∈ L := LinearMap.mem_ker.mpr (by rw [map_sub, hπeq, sub_self])
      have hdiff : (⟨z₁ - z₂, hLPX hzL⟩ : PX) =
          ⟨z₁ - Finsupp.single (πY z₁) 1, hLPX (hsec_ker z₁)⟩ -
            ⟨z₂ - Finsupp.single (πY z₂) 1, hLPX (hsec_ker z₂)⟩ := by
        ext
        simp [hπeq, sub_sub_sub_cancel_right]
      have hker : (⟨z₁ - z₂, hzL⟩ : L) ∈ LinearMap.ker (αLift ∘ₗ ιL) := by
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        change αLift ⟨z₁ - z₂, hLPX hzL⟩ = 0
        rw [hdiff, map_sub, hαeq, sub_self]
      exact (Submodule.Quotient.eq N₀).mpr ⟨⟨z₁ - z₂, hzL⟩, hker, rfl⟩
    let N₀P : Submodule R PX := N₀.comap PX.subtype
    let jQ : (PX ⧸ N₀P) →ₗ[R] ((Y →₀ R) ⧸ N₀) := Submodule.mapQ N₀P N₀ PX.subtype le_rfl
    have hjQ_inj : Function.Injective jQ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
      exact N₀P.mkQ_map_self
    have hSmallY : Small.{v} ((Y →₀ R) ⧸ N₀) := small_of_injective henc_inj
    have hSmallP : Small.{v} (PX ⧸ N₀P) := small_of_injective (henc_inj.comp hjQ_inj)
    let αBar : (PX ⧸ N₀P) →ₗ[R] E :=
      Submodule.liftQ N₀P αLift fun z hz ↦ LinearMap.mem_ker.mpr (hα_zero hz)
    let eQ := Shrink.linearEquiv.{v} R ((Y →₀ R) ⧸ N₀)
    let eP := Shrink.linearEquiv.{v} R (PX ⧸ N₀P)
    obtain ⟨βSh, hβSh⟩ := Module.Injective.out
      (eQ.symm.toLinearMap ∘ₗ jQ ∘ₗ eP.toLinearMap)
      (eQ.symm.injective.comp (hjQ_inj.comp eP.injective))
      (αBar ∘ₗ eP.toLinearMap)
    let β : (Y →₀ R) →ₗ[R] E := βSh ∘ₗ eQ.symm.toLinearMap ∘ₗ N₀.mkQ
    have hβ_on_PX : ∀ z : PX, β z.1 = αLift z := fun z ↦ by
      have h1 := hβSh (eP.symm (N₀P.mkQ z))
      simpa [β, jQ, αBar] using h1
    have hL_ker : L ≤ LinearMap.ker (K.mkQ ∘ₗ β) := fun z hz ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hβ_on_PX ⟨z, hLPX hz⟩]
      have hmk := DFunLike.congr_fun hαLift ⟨z, hLPX hz⟩
      change K.mkQ (αLift ⟨z, hLPX hz⟩) = g (eX.symm ⟨πY z, _⟩) at hmk
      rw [hmk]
      have h0 : (⟨πY z, hLPX hz⟩ : LinearMap.range f) = 0 := Subtype.ext (LinearMap.mem_ker.mp hz)
      rw [h0, map_zero, map_zero]
    let h : Y →ₗ[R] E ⧸ K :=
      Submodule.liftQ L (K.mkQ ∘ₗ β) hL_ker ∘ₗ (πY.quotKerEquivOfSurjective hπY).symm.toLinearMap
    refine ⟨h, fun x ↦ ?_⟩
    let z : Y →₀ R := Finsupp.single (f x) 1
    have hπz : πY z = f x := by simp [πY, z]
    have hzPX : z ∈ PX := by
      change πY z ∈ LinearMap.range f
      rw [hπz]
      exact LinearMap.mem_range_self f x
    have hquot : (πY.quotKerEquivOfSurjective hπY).symm (f x) = L.mkQ z := by
      apply (πY.quotKerEquivOfSurjective hπY).injective
      rw [LinearEquiv.apply_symm_apply]
      exact hπz.symm
    change Submodule.liftQ L (K.mkQ ∘ₗ β) hL_ker
        ((πY.quotKerEquivOfSurjective hπY).symm (f x)) = g x
    rw [hquot, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
      hβ_on_PX ⟨z, hzPX⟩]
    have hmk := DFunLike.congr_fun hαLift ⟨z, hzPX⟩
    change K.mkQ (αLift ⟨z, hzPX⟩) = g (eX.symm ⟨πY z, hzPX⟩) at hmk
    rw [hmk]
    have hex : eX.symm ⟨πY z, hzPX⟩ = x := by
      apply eX.injective
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext hπz
    rw [hex]

/-- A ring `R : Type u` is left hereditary if and only if for every injective left `R`-module
`E : Type u` and submodule `K : Submodule R E`, the quotient `E ⧸ K` is injective over `R`. -/
theorem isHereditary_iff_forall_injective_quotient {R : Type u} [Ring R] :
    IsHereditary R ↔
      ∀ {E : Type u} [AddCommGroup E] [Module R E] [Module.Injective R E] (K : Submodule R E),
        Module.Injective R (E ⧸ K) := by
  refine ⟨fun h {E} _ _ _ K ↦ @IsHereditary.injective_quotient R _ h E _ _ _ K, fun h ↦ ?_⟩
  refine isHereditary_iff_forall_ideal_projective.mpr fun I ↦ ?_
  refine Module.Projective.of_lifting_property'' fun f hf ↦ ?_
  let P := I →₀ R
  let K₀ : Submodule R P := LinearMap.ker f
  obtain ⟨E, hAg, hMod, j, hj⟩ := TauCeti.exists_isInjectiveEnvelope R K₀
  have hEinj : Module.Injective R E := hj.moduleInjective
  let K : Submodule R E := LinearMap.range j
  have hQinj : Module.Injective R (E ⧸ K) := h K
  obtain ⟨jLift, hjLift⟩ := hEinj.out K₀.subtype K₀.injective_subtype j
  have hK₀_ker : K₀ ≤ LinearMap.ker (K.mkQ ∘ₗ jLift) := fun z hz ↦ by
    have hjz : jLift z = j ⟨z, hz⟩ := hjLift ⟨z, hz⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hjz, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self j ⟨z, hz⟩
  let jBar : I →ₗ[R] E ⧸ K :=
    Submodule.liftQ K₀ (K.mkQ ∘ₗ jLift) hK₀_ker ∘ₗ
      (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := hQinj.out I.subtype I.injective_subtype jBar
  obtain ⟨e₁, he₁⟩ := Submodule.mkQ_surjective K (ψ 1)
  let ψLift : R →ₗ[R] E := LinearMap.toSpanSingleton R E e₁
  have hψLift : ∀ r : R, K.mkQ (ψLift r) = ψ r := fun r ↦ by
    change K.mkQ (r • e₁) = ψ r
    rw [map_smul, he₁, ← map_smul, smul_eq_mul, mul_one]
  let θ : I →ₗ[R] E := ψLift ∘ₗ I.subtype
  have hjBar_f : ∀ p : P, jBar (f p) = K.mkQ (jLift p) := fun p ↦ by
    have hq : (f.quotKerEquivOfSurjective hf).symm (f p) = K₀.mkQ p := by
      apply (f.quotKerEquivOfSurjective hf).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    change Submodule.liftQ K₀ (K.mkQ ∘ₗ jLift) hK₀_ker
        ((f.quotKerEquivOfSurjective hf).symm (f p)) = K.mkQ (jLift p)
    rw [hq, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply]
  have hdiff_mem : ∀ p : P, jLift p - θ (f p) ∈ K := fun p ↦ by
    rw [← Submodule.ker_mkQ K, LinearMap.mem_ker, map_sub]
    have hθ : K.mkQ (θ (f p)) = jBar (f p) := (hψLift (f p).1).trans (hψ (f p))
    rw [hθ, hjBar_f p, sub_self]
  let eK : K₀ ≃ₗ[R] K := LinearEquiv.ofInjective j hj.injective
  let ρ : P →ₗ[R] K₀ :=
    eK.symm.toLinearMap ∘ₗ (jLift - θ ∘ₗ f).codRestrict K hdiff_mem
  have hρ_id : ∀ k : K₀, ρ k.1 = k := fun k ↦ by
    apply eK.injective
    change eK (eK.symm ⟨jLift k.1 - θ (f k.1), _⟩) = eK k
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change jLift k.1 - θ (f k.1) = j k
    have hfk : f k.1 = 0 := LinearMap.mem_ker.mp k.2
    rw [hfk, map_zero, sub_zero]
    exact hjLift k
  let projP : P →ₗ[R] P := LinearMap.id - K₀.subtype ∘ₗ ρ
  have hK₀_proj : K₀ ≤ LinearMap.ker projP := fun z hz ↦ by
    rw [LinearMap.mem_ker]
    change z - (ρ z).1 = 0
    rw [hρ_id ⟨z, hz⟩, sub_self]
  let s : I →ₗ[R] P :=
    Submodule.liftQ K₀ projP hK₀_proj ∘ₗ (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  refine ⟨s, LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hf y
  have hq : (f.quotKerEquivOfSurjective hf).symm (f p) = K₀.mkQ p := by
    apply (f.quotKerEquivOfSurjective hf).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  change f (Submodule.liftQ K₀ projP hK₀_proj
      ((f.quotKerEquivOfSurjective hf).symm (f p))) = f p
  rw [hq, Submodule.mkQ_apply, Submodule.liftQ_apply]
  change f (p - (ρ p).1) = f p
  rw [map_sub, LinearMap.mem_ker.mp (ρ p).2, sub_zero]

end InjectiveQuotients

/-! ### Osofsky's hereditary self-injective theorem -/

section OsofskyTheorem

/-- Every left hereditary left self-injective ring `R` is von Neumann regular: for each `a : R`,
`Ideal.span {a}` is projective so `R → Ideal.span {a}` (`r ↦ r * a`) splits, making
`Ideal.span {a}` a retract of `R`, hence injective, and therefore a direct summand of `R`. -/
theorem IsHereditary.isVonNeumannRegular_of_isLeftSelfInjective {R : Type u} [Ring R]
    [IsLeftSelfInjective R] [IsHereditary R] : IsVonNeumannRegular R := by
  rw [isVonNeumannRegular_iff]
  intro a
  let I : Ideal R := Ideal.span ({a} : Set R)
  have hI_proj : Module.Projective R I :=
    (isHereditary_iff_forall_ideal_projective.mp ‹_›) I
  let aI : I := ⟨a, Ideal.mem_span_singleton_self a⟩
  let f : R →ₗ[R] I := LinearMap.toSpanSingleton R I aI
  have hf : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨r, Subtype.ext rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hI_inj : Module.Injective R I :=
    Module.Injective.of_leftInverse inferInstance s f (DFunLike.congr_fun hs)
  obtain ⟨p, hp⟩ := hI_inj.out I.subtype I.injective_subtype LinearMap.id
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (p 1).2
  refine ⟨x, ?_⟩
  have hpa : (p a : R) = a := congrArg Subtype.val (hp aI)
  have hpa' : (p a : R) = a * (p 1 : R) := by
    have := congrArg Subtype.val (p.map_smul a 1)
    simpa [smul_eq_mul] using this
  calc
    a * x * a = a * (x * a) := mul_assoc a x a
    _ = a * (p 1 : R) := by rw [hx]
    _ = a := hpa'.symm.trans hpa

private lemma iSupIndep_span_orthogonalIdempotentSeq {R : Type u} [Ring R] {e : ℕ → R}
    (he : IsOrthogonalIdempotentSeq e) :
    iSupIndep (fun n : ℕ ↦ Ideal.span ({e n} : Set R)) := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  intro x hxn hxm
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hxn
  have hker : (⨆ m ≠ n, Ideal.span ({e m} : Set R)) ≤
      LinearMap.ker (LinearMap.mulRight R (e n)) := by
    refine iSup₂_le fun m hmn ↦ ?_
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.mulRight_apply]
    exact he.mul_eq_zero hmn
  have hmul0 : (u * e n) * e n = 0 := LinearMap.mem_ker.mp (hker hxm)
  rwa [mul_assoc, (he.isIdempotentElem n).eq] at hmul0

private lemma exists_maximal_disjoint_and_isEssential_sup {R : Type u} [Ring R] (J : Ideal R) :
    ∃ K₀ : Ideal R, Disjoint J K₀ ∧ TauCeti.IsEssential (J ⊔ K₀) := by
  obtain ⟨K₀, -, hK₀⟩ := zorn_le_nonempty₀ {K : Ideal R | Disjoint J K}
    (fun c hcS hc _ _ ↦
      ⟨sSup c, hc.directedOn.disjoint_sSup_right.mpr fun _ hL ↦ hcS hL, fun _ hz ↦ le_sSup hz⟩)
    ⊥ disjoint_bot_right
  refine ⟨K₀, hK₀.prop, TauCeti.isEssential_iff.mpr fun L hL ↦ ?_⟩
  have hdisj : Disjoint J (K₀ ⊔ L) := by
    rw [Submodule.disjoint_def]
    intro x hxJ hxKL
    obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.mp hxKL
    have hl0 : l = 0 := by
      have hl_mem : l ∈ (J ⊔ K₀) ⊓ L := by
        refine ⟨?_, hl⟩
        have hlk : l = (k + l) - k := (add_sub_cancel_left k l).symm
        rw [hlk]
        exact sub_mem (Submodule.mem_sup_left hxJ) (Submodule.mem_sup_right hk)
      rwa [hL, Submodule.mem_bot] at hl_mem
    rw [hl0, add_zero] at hxJ ⊢
    exact Submodule.disjoint_def.mp hK₀.prop k hxJ hk
  have hK₀_eq : K₀ = K₀ ⊔ L := hK₀.eq_of_le hdisj le_sup_left
  have hLK₀ : L ≤ J ⊔ K₀ := le_sup_right.trans (hK₀_eq.symm.le.trans le_sup_right)
  rw [← inf_eq_right.mpr hLK₀, hL]

private lemma exists_orthogonal_set_lifts {R : Type u} [Ring R] [IsLeftSelfInjective R]
    {e : ℕ → R} (he : IsOrthogonalIdempotentSeq e) :
    ∃ (K₀ : Ideal R) (c : Set ℕ → R),
      TauCeti.IsEssential ((⨆ n : ℕ, Ideal.span ({e n} : Set R)) ⊔ K₀) ∧
      (∀ (S : Set ℕ) {n : ℕ}, n ∈ S → e n * c S = e n) ∧
      (∀ (S : Set ℕ) {n : ℕ}, n ∉ S → e n * c S = 0) ∧
      (∀ (S : Set ℕ) {k : R}, k ∈ K₀ → k * c S = 0) := by
  classical
  let Iseq : ℕ → Ideal R := fun n ↦ Ideal.span ({e n} : Set R)
  let J : Ideal R := ⨆ n : ℕ, Iseq n
  have hIndep : iSupIndep Iseq := iSupIndep_span_orthogonalIdempotentSeq he
  obtain ⟨K₀, hDisj, hEss⟩ := exists_maximal_disjoint_and_isEssential_sup J
  let cop : (J × K₀) →ₗ[R] ↥(J ⊔ K₀) :=
    (J.subtype.coprod K₀.subtype).codRestrict (J ⊔ K₀) fun p ↦
      add_mem (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)
  have hcop_bij : Function.Bijective cop := by
    refine ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
    · have hval : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
      have hsub : p.1.1 - q.1.1 = q.2.1 - p.2.1 := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm q.2.1 q.1.1]
        exact hval
      have h1 : p.1.1 - q.1.1 = 0 :=
        Submodule.disjoint_def.mp hDisj _ (sub_mem p.1.2 q.1.2) (hsub ▸ sub_mem q.2.2 p.2.2)
      have h2 : q.2.1 - p.2.1 = 0 := hsub.symm.trans h1
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h1)) (Subtype.ext (sub_eq_zero.mp h2).symm)
    · obtain ⟨j, hj, k, hk, hjk⟩ := Submodule.mem_sup.mp x.2
      exact ⟨(⟨j, hj⟩, ⟨k, hk⟩), Subtype.ext hjk⟩
  let eJK : (J × K₀) ≃ₗ[R] ↥(J ⊔ K₀) := LinearEquiv.ofBijective cop hcop_bij
  let gJ : Set ℕ → J →ₗ[R] R := fun S ↦
    (DFinsupp.lsum ℕ fun n : ℕ ↦ if n ∈ S then (Iseq n).subtype else 0) ∘ₗ
      hIndep.dfinsuppLinearEquiv.symm.toLinearMap
  let fS : Set ℕ → ↥(J ⊔ K₀) →ₗ[R] R := fun S ↦ ((gJ S).coprod 0) ∘ₗ eJK.symm.toLinearMap
  choose FS hFS using fun S : Set ℕ ↦ IsLeftSelfInjective.baer_self (J ⊔ K₀) (fS S)
  have he_eval : ∀ (S : Set ℕ) (n : ℕ), e n * FS S 1 = if n ∈ S then e n else 0 := fun S n ↦ by
    have henI : e n ∈ Iseq n := Ideal.mem_span_singleton_self (e n)
    have henJ : e n ∈ J := Submodule.mem_iSup_of_mem n henI
    have henJK : e n ∈ J ⊔ K₀ := Submodule.mem_sup_left henJ
    have hmul : e n * FS S 1 = FS S (e n) := by
      simpa [smul_eq_mul] using (FS S).map_smul (e n) 1 |>.symm
    have heJK_symm : eJK.symm ⟨e n, henJK⟩ = (⟨e n, henJ⟩, 0) := by
      apply eJK.injective
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext (add_zero (e n)).symm
    rw [hmul, hFS S (e n) henJK]
    change ((gJ S).coprod 0) (eJK.symm ⟨e n, henJK⟩) = if n ∈ S then e n else 0
    rw [heJK_symm, LinearMap.coprod_apply, map_zero, add_zero]
    change (DFinsupp.lsum ℕ fun m : ℕ ↦ if m ∈ S then (Iseq m).subtype else 0)
        (hIndep.dfinsuppLinearEquiv.symm ⟨e n, henJ⟩) = if n ∈ S then e n else 0
    have hsymm := hIndep.dfinsuppLinearEquiv_symm_apply n ⟨e n, henI⟩
    rw [hsymm, DFinsupp.lsum_single]
    split_ifs <;> rfl
  refine ⟨K₀, fun S ↦ FS S 1, hEss,
    fun S {n} hn ↦ by simp [he_eval S n, hn],
    fun S {n} hn ↦ by simp [he_eval S n, hn],
    fun S {k} hk ↦ ?_⟩
  have hkJK : k ∈ J ⊔ K₀ := Submodule.mem_sup_right hk
  have hmul : k * FS S 1 = FS S k := by
    simpa [smul_eq_mul] using (FS S).map_smul k 1 |>.symm
  have heJK_symm : eJK.symm ⟨k, hkJK⟩ = (0, ⟨k, hk⟩) := by
    apply eJK.injective
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (zero_add k).symm
  rw [hmul, hFS S k hkJK]
  change ((gJ S).coprod 0) (eJK.symm ⟨k, hkJK⟩) = 0
  rw [heJK_symm, LinearMap.coprod_apply, map_zero, LinearMap.zero_apply, add_zero]

private lemma eq_zero_of_mul_orthogonal_and_compl {R : Type u} [Ring R]
    (hns : IsLeftNonsingular R) {e : ℕ → R} {K₀ : Ideal R}
    (hEss : TauCeti.IsEssential ((⨆ n : ℕ, Ideal.span ({e n} : Set R)) ⊔ K₀))
    {d : R} (he : ∀ n : ℕ, e n * d = 0) (hk : ∀ k ∈ K₀, k * d = 0) : d = 0 := by
  have hle : (⨆ n : ℕ, Ideal.span ({e n} : Set R)) ⊔ K₀ ≤ Ideal.torsionOf R R d := by
    refine sup_le (iSup_le fun n ↦ ?_) fun k hk₀ ↦ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_torsionOf_iff, smul_eq_mul]
      exact he n
    · rw [Ideal.mem_torsionOf_iff, smul_eq_mul]
      exact hk k hk₀
  have hns' : Module.IsNonsingular R R := (isLeftNonsingular_iff R).mp hns
  exact (Module.isNonsingular_iff_forall_ne_zero.mp hns') d (hEss.mono hle)

/-- Prefix-tree code `Nat.pair k (Encodable.encode (List.ofFn fun i : Fin k ↦ γ i))` used to build
an explicit continuum-sized almost-disjoint family of infinite subsets of `ℕ`. -/
private def branchCode (γ : ℕ → Bool) (k : ℕ) : ℕ :=
  Nat.pair k (Encodable.encode (List.ofFn fun i : Fin k ↦ γ i))

private def branchSet (γ : ℕ → Bool) : Set ℕ :=
  Set.range (branchCode γ)

private lemma branchSet_infinite (γ : ℕ → Bool) : (branchSet γ).Infinite := by
  refine Set.infinite_range_of_injective fun k₁ k₂ h ↦ ?_
  exact (Nat.pair_eq_pair.mp h).1

private lemma branchSet_inter_finite {γ₁ γ₂ : ℕ → Bool} (hne : γ₁ ≠ γ₂) :
    (branchSet γ₁ ∩ branchSet γ₂).Finite := by
  obtain ⟨n₀, hn₀⟩ := Function.ne_iff.mp hne
  refine ((Finset.range (n₀ + 1)).image (branchCode γ₁)).finite_toSet.subset ?_
  rintro x ⟨⟨k₁, rfl⟩, ⟨k₂, hk₂⟩⟩
  obtain ⟨rfl, henc⟩ := Nat.pair_eq_pair.mp hk₂.symm
  have hk_le : k₁ ≤ n₀ := by
    by_contra hlt
    push Not at hlt
    have hlist := Encodable.encode_injective henc
    have hi := congrArg (fun L : List Bool ↦ L[n₀]?) hlist
    simp only [List.getElem?_ofFn, hlt, ↓reduceDIte] at hi
    exact hn₀ (Option.some.inj hi)
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨k₁, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩)

private lemma exists_notMem_of_countable_boolSeq {Γ₀ : Set (ℕ → Bool)} (hΓ₀ : Γ₀.Countable) :
    ∃ γ : ℕ → Bool, γ ∉ Γ₀ := by
  rcases Γ₀.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ false, Set.notMem_empty _⟩
  · obtain ⟨g, rfl⟩ := hΓ₀.exists_eq_range hne
    refine ⟨fun n ↦ !(g n n), ?_⟩
    rintro ⟨n, hn⟩
    have hnn := congrFun hn n
    cases hgn : g n n <;> simp [hgn] at hnn

/-- Multiplicative and additive Boolean-lift identities for `c : Set ℕ → R` together with
linear independence of `{c (branchSet γ)}` modulo `⨆ n : ℕ, Ideal.span {c {n}}`. -/
private lemma exists_boolean_branch_system {R : Type u} [Ring R] [IsLeftSelfInjective R]
    (hns : IsLeftNonsingular R) {e : ℕ → R} (he : IsOrthogonalIdempotentSeq e) :
    ∃ (K₀ : Ideal R) (c : Set ℕ → R),
      let Jfin : Ideal R := ⨆ n : ℕ, Ideal.span ({c {n}} : Set R)
      TauCeti.IsEssential ((⨆ n : ℕ, Ideal.span ({e n} : Set R)) ⊔ K₀) ∧
      (∀ (S : Set ℕ) {n : ℕ}, n ∈ S → e n * c S = e n) ∧
      (∀ (S : Set ℕ) {k : R}, k ∈ K₀ → k * c S = 0) ∧
      (∀ S : Set ℕ, c S * c Set.univ = c S) ∧
      (∀ γ : ℕ → Bool, c (branchSet γ) ∉ Jfin) ∧
      (∀ {G : Finset (ℕ → Bool)} {r : (ℕ → Bool) → R},
        ∑ γ ∈ G, r γ * c (branchSet γ) ∈ Jfin →
        ∀ {γ₀ : ℕ → Bool}, γ₀ ∈ G → r γ₀ * c (branchSet γ₀) ∈ Jfin) := by
  classical
  obtain ⟨K₀, c, hEss, hc_pos, hc_neg, hc_K₀⟩ := exists_orthogonal_set_lifts he
  have eq_of_mul_eq : ∀ {d₁ d₂ : R}, (∀ n : ℕ, e n * d₁ = e n * d₂) →
      (∀ k ∈ K₀, k * d₁ = k * d₂) → d₁ = d₂ := fun {d₁ d₂} h₁ h₂ ↦
    sub_eq_zero.mp <| eq_zero_of_mul_orthogonal_and_compl hns hEss
      (fun n ↦ by rw [mul_sub, h₁ n, sub_self])
      (fun k hk ↦ by rw [mul_sub, h₂ k hk, sub_self])
  have hc_inter : ∀ S T : Set ℕ, c (S ∩ T) = c S * c T := fun S T ↦ by
    refine eq_of_mul_eq (fun n ↦ ?_) (fun k hk ↦ ?_)
    · by_cases hnS : n ∈ S
      · by_cases hnT : n ∈ T
        · rw [hc_pos (S ∩ T) ⟨hnS, hnT⟩, ← mul_assoc, hc_pos S hnS, hc_pos T hnT]
        · rw [hc_neg (S ∩ T) (fun h ↦ hnT h.2), ← mul_assoc, hc_pos S hnS, hc_neg T hnT]
      · rw [hc_neg (S ∩ T) (fun h ↦ hnS h.1), ← mul_assoc, hc_neg S hnS, zero_mul]
    · rw [hc_K₀ _ hk, ← mul_assoc, hc_K₀ _ hk, zero_mul]
  have hc_empty : c ∅ = 0 :=
    eq_of_mul_eq (fun n ↦ by rw [hc_neg ∅ (Set.notMem_empty n), mul_zero])
      (fun k hk ↦ by rw [hc_K₀ ∅ hk, mul_zero])
  have hc_singleton_ne : ∀ n : ℕ, c {n} ≠ 0 := fun n h0 ↦ by
    have hen := hc_pos {n} (Set.mem_singleton n)
    rw [h0, mul_zero] at hen
    exact he.ne_zero n hen.symm
  have hc_mul_univ : ∀ S : Set ℕ, c S * c Set.univ = c S := fun S ↦ by
    rw [← hc_inter, Set.inter_univ]
  have hc_union : ∀ {S T : Set ℕ}, Disjoint S T → c (S ∪ T) = c S + c T := fun {S T} hST ↦ by
    refine eq_of_mul_eq (fun n ↦ ?_) (fun k hk ↦ ?_)
    · rw [mul_add]
      by_cases hnS : n ∈ S
      · have hnT : n ∉ T := Set.disjoint_left.mp hST hnS
        rw [hc_pos (S ∪ T) (Or.inl hnS), hc_pos S hnS, hc_neg T hnT, add_zero]
      · by_cases hnT : n ∈ T
        · rw [hc_pos (S ∪ T) (Or.inr hnT), hc_neg S hnS, hc_pos T hnT, zero_add]
        · rw [hc_neg (S ∪ T) (not_or.mpr ⟨hnS, hnT⟩), hc_neg S hnS, hc_neg T hnT, add_zero]
    · rw [mul_add, hc_K₀ _ hk, hc_K₀ _ hk, hc_K₀ _ hk, add_zero]
  let Jfin : Ideal R := ⨆ n : ℕ, Ideal.span ({c {n}} : Set R)
  have hc_finset_mem : ∀ F : Finset ℕ, c (F : Set ℕ) ∈ Jfin := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, hc_empty]
      exact zero_mem _
    | insert n s hns ih =>
      have hdisj : Disjoint ({n} : Set ℕ) (s : Set ℕ) :=
        Set.disjoint_singleton_left.mpr (Finset.mem_coe.not.mpr hns)
      rw [Finset.coe_insert, ← Set.singleton_union, hc_union hdisj]
      exact add_mem
        (Submodule.mem_iSup_of_mem n (Ideal.mem_span_singleton_self (c {n}))) ih
  have hc_finite_mem : ∀ {S : Set ℕ}, S.Finite → c S ∈ Jfin := fun {S} hS ↦ by
    rw [← hS.coe_toFinset]
    exact hc_finset_mem hS.toFinset
  have hJfin_mul_c : ∀ {x : R}, x ∈ Jfin → ∀ T : Set ℕ, x * c T ∈ Jfin := by
    intro x hx T
    refine Submodule.iSup_induction (fun n : ℕ ↦ Ideal.span ({c {n}} : Set R))
      (motive := fun z ↦ z * c T ∈ Jfin) hx (fun n z hz ↦ ?_) (by rw [zero_mul]; exact zero_mem _)
      (fun z₁ z₂ hz₁ hz₂ ↦ by rw [add_mul]; exact add_mem hz₁ hz₂)
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_assoc, ← hc_inter]
    by_cases hnT : n ∈ T
    · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hnT)]
      exact Submodule.mem_iSup_of_mem n hz
    · rw [Set.singleton_inter_eq_empty.mpr hnT, hc_empty, mul_zero]
      exact zero_mem _
  have hJfin_ann : ∀ {x : R}, x ∈ Jfin → ∃ F : Finset ℕ, ∀ m ∉ F, x * c {m} = 0 := by
    intro x hx
    refine Submodule.iSup_induction (fun n : ℕ ↦ Ideal.span ({c {n}} : Set R))
      (motive := fun z ↦ ∃ F : Finset ℕ, ∀ m ∉ F, z * c {m} = 0) hx
      (fun n z hz ↦ ?_) ⟨∅, fun _ _ ↦ zero_mul _⟩
      (fun z₁ z₂ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ ↦ ⟨F₁ ∪ F₂, fun m hm ↦ by
        rw [add_mul, hF₁ m (fun h₁ ↦ hm (Finset.mem_union_left F₂ h₁)),
          hF₂ m (fun h₂ ↦ hm (Finset.mem_union_right F₁ h₂)), add_zero]⟩)
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨{n}, fun m hm ↦ ?_⟩
    have hmn : n ≠ m := fun h ↦ hm (Finset.mem_singleton.mpr h.symm)
    rw [mul_assoc, ← hc_inter,
      Set.singleton_inter_eq_empty.mpr (Set.mem_singleton_iff.not.mpr hmn), hc_empty, mul_zero]
  refine ⟨K₀, c, hEss, hc_pos, hc_K₀, hc_mul_univ, fun γ hmem ↦ ?_,
    fun {G r} hsum {γ₀} hγ₀ ↦ ?_⟩
  · obtain ⟨F, hF⟩ := hJfin_ann hmem
    obtain ⟨m, hmS, hmF⟩ := ((branchSet_infinite γ).sdiff F.finite_toSet).nonempty
    have hinter : branchSet γ ∩ {m} = {m} :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmS)
    have hcm0 : c {m} = 0 := by
      rw [← hinter, hc_inter]
      exact hF m (Finset.mem_coe.not.mpr hmF)
    exact hc_singleton_ne m hcm0
  · have hmul := hJfin_mul_c hsum (branchSet γ₀)
    rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ hγ₀] at hmul
    have hdiag : r γ₀ * c (branchSet γ₀) * c (branchSet γ₀) = r γ₀ * c (branchSet γ₀) := by
      rw [mul_assoc, ← hc_inter, Set.inter_self]
    rw [hdiag] at hmul
    have herase : ∑ γ ∈ G.erase γ₀, r γ * c (branchSet γ) * c (branchSet γ₀) ∈ Jfin := by
      refine sum_mem fun γ hγ ↦ ?_
      rw [mul_assoc, ← hc_inter]
      exact Jfin.mul_mem_left (r γ)
        (hc_finite_mem (branchSet_inter_finite (Finset.ne_of_mem_erase hγ)))
    simpa only [add_sub_cancel_right] using sub_mem hmul herase

private lemma exists_finset_mod_submodule {R : Type u} [Ring R] {ι : Type*}
    (J₀ : Ideal R) (v : ι → R) {x : R}
    (hx : x ∈ J₀ ⊔ ⨆ i : ι, Ideal.span ({v i} : Set R)) :
    ∃ (G : Finset ι) (r : ι → R), x - ∑ i ∈ G, r i * v i ∈ J₀ := by
  classical
  obtain ⟨j, hj, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨G, r, hy'⟩ : ∃ (G : Finset ι) (r : ι → R), y - ∑ i ∈ G, r i * v i ∈ J₀ := by
    refine Submodule.iSup_induction (fun i : ι ↦ Ideal.span ({v i} : Set R))
      (motive := fun z ↦ ∃ (G : Finset ι) (r : ι → R), z - ∑ i ∈ G, r i * v i ∈ J₀) hy
      (fun i z hz ↦ ?_) ⟨∅, 0, by simp [zero_mem]⟩
      (fun z₁ z₂ ⟨G₁, r₁, h₁⟩ ⟨G₂, r₂, h₂⟩ ↦ ?_)
    · obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      exact ⟨{i}, fun _ ↦ u, by simp [zero_mem]⟩
    · refine ⟨G₁ ∪ G₂, fun i ↦ (if i ∈ G₁ then r₁ i else 0) + (if i ∈ G₂ then r₂ i else 0), ?_⟩
      have hs₁ : (∑ i ∈ G₁ ∪ G₂, (if i ∈ G₁ then r₁ i else 0) * v i) = ∑ i ∈ G₁, r₁ i * v i := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        · intro i _ hi
          simp [hi]
      have hs₂ : (∑ i ∈ G₁ ∪ G₂, (if i ∈ G₂ then r₂ i else 0) * v i) = ∑ i ∈ G₂, r₂ i * v i := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        · intro i _ hi
          simp [hi]
      have hrew : (z₁ + z₂) - ∑ i ∈ G₁ ∪ G₂,
          ((if i ∈ G₁ then r₁ i else 0) + (if i ∈ G₂ then r₂ i else 0)) * v i =
          (z₁ - ∑ i ∈ G₁, r₁ i * v i) + (z₂ - ∑ i ∈ G₂, r₂ i * v i) := by
        simp_rw [add_mul, Finset.sum_add_distrib, hs₁, hs₂]
        abel
      rw [hrew]
      exact add_mem h₁ h₂
  refine ⟨G, r, ?_⟩
  rw [add_sub_assoc]
  exact add_mem hj hy'

/-- A left hereditary left self-injective ring `R` admits no infinite pairwise-orthogonal sequence
of nonzero idempotents. -/
theorem not_exists_isOrthogonalIdempotentSeq_of_isLeftSelfInjective_of_isHereditary
    (R : Type u) [Ring R] [IsLeftSelfInjective R] [IsHereditary R] :
    ¬ ∃ e : ℕ → R, IsOrthogonalIdempotentSeq e := by
  classical
  rintro ⟨e, he⟩
  have hns : IsLeftNonsingular R := IsHereditary.isLeftNonsingular
  obtain ⟨K₀, c, hEss, hc_pos, hc_K₀, hc_mul_univ, hc_branch_notMem, hsum_mem_term⟩ :=
    exists_boolean_branch_system hns he
  let Jfin : Ideal R := ⨆ n : ℕ, Ideal.span ({c {n}} : Set R)
  let K : Ideal R := Jfin ⊔ ⨆ γ : ℕ → Bool, Ideal.span ({c (branchSet γ)} : Set R)
  choose γSupp coeff hγSupp using
    fun a : K ↦ exists_finset_mod_submodule Jfin (fun γ ↦ c (branchSet γ)) a.2
  have hK_proj : Module.Projective R K := (isHereditary_iff_forall_ideal_projective.mp ‹_›) K
  obtain ⟨s, hs⟩ := Module.projective_def.mp hK_proj
  let uNat : ℕ → K := fun n ↦
    ⟨c {n}, Submodule.mem_sup_left
      (Submodule.mem_iSup_of_mem n (Ideal.mem_span_singleton_self (c {n})))⟩
  let A₀ : Set K := ⋃ n : ℕ, ((s (uNat n)).support : Set K)
  have hA₀_cnt : A₀.Countable := Set.countable_iUnion fun n ↦ (s (uNat n)).support.countable_toSet
  let Γ₀ : Set (ℕ → Bool) := ⋃ a ∈ A₀, (γSupp a : Set (ℕ → Bool))
  obtain ⟨γStar, hγStar⟩ :=
    exists_notMem_of_countable_boolSeq (hA₀_cnt.biUnion fun a _ ↦ (γSupp a).countable_toSet)
  let uStar : K :=
    ⟨c (branchSet γStar), Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem γStar (Ideal.mem_span_singleton_self (c (branchSet γStar))))⟩
  obtain ⟨b, hb_notA₀, hb_ne⟩ : ∃ b : K, b ∉ A₀ ∧ s uStar b ≠ 0 := by
    by_contra hall
    push Not at hall
    let B : Finset K := (s uStar).support
    have huStar_sum : c (branchSet γStar) = ∑ b ∈ B, s uStar b * b.1 := by
      have hlin := congrArg Subtype.val (hs uStar)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
      simpa [B] using hlin.symm
    let G : Finset (ℕ → Bool) := B.biUnion γSupp
    have hγStar_notG : γStar ∉ G := fun hmem ↦ by
      obtain ⟨b, hbB, hbγ⟩ := Finset.mem_biUnion.mp hmem
      have hbA₀ : b ∈ A₀ := by
        by_contra hb_not
        exact Finsupp.mem_support_iff.mp hbB (hall b hb_not)
      exact hγStar (Set.mem_biUnion hbA₀ (Finset.mem_coe.mpr hbγ))
    have hB_mem : (∑ b ∈ B, s uStar b * b.1) -
        ∑ γ ∈ G, (∑ b ∈ B, if γ ∈ γSupp b then s uStar b * coeff b γ else 0) *
          c (branchSet γ) ∈ Jfin := by
      have hterm : ∀ b ∈ B, s uStar b * b.1 -
          ∑ γ ∈ G, (if γ ∈ γSupp b then s uStar b * coeff b γ else 0) * c (branchSet γ) ∈
          Jfin := fun b hbB ↦ by
        have hsub_eq : (∑ γ ∈ G,
            (if γ ∈ γSupp b then s uStar b * coeff b γ else 0) * c (branchSet γ)) =
            s uStar b * ∑ γ ∈ γSupp b, coeff b γ * c (branchSet γ) := by
          rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem γSupp hbB)]
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun γ hγ ↦ by simp [hγ, mul_assoc]
          · intro γ _ hγ
            simp [hγ]
        rw [hsub_eq, ← mul_sub]
        exact Jfin.mul_mem_left (s uStar b) (hγSupp b)
      have hrew : (∑ b ∈ B, (s uStar b * b.1 -
          ∑ γ ∈ G, (if γ ∈ γSupp b then s uStar b * coeff b γ else 0) * c (branchSet γ))) =
          (∑ b ∈ B, s uStar b * b.1) -
            ∑ γ ∈ G, (∑ b ∈ B, if γ ∈ γSupp b then s uStar b * coeff b γ else 0) *
              c (branchSet γ) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      exact hrew ▸ sum_mem hterm
    rw [← huStar_sum] at hB_mem
    let rAll : (ℕ → Bool) → R := fun γ ↦
      if γ = γStar then 1
      else -(∑ b ∈ B, if γ ∈ γSupp b then s uStar b * coeff b γ else 0)
    have hcomb_eq : (∑ γ ∈ insert γStar G, rAll γ * c (branchSet γ)) =
        c (branchSet γStar) -
          ∑ γ ∈ G, (∑ b ∈ B, if γ ∈ γSupp b then s uStar b * coeff b γ else 0) *
            c (branchSet γ) := by
      rw [Finset.sum_insert hγStar_notG]
      have hhead : rAll γStar * c (branchSet γStar) = c (branchSet γStar) := by simp [rAll]
      have htail : (∑ γ ∈ G, rAll γ * c (branchSet γ)) =
          -(∑ γ ∈ G, (∑ b ∈ B, if γ ∈ γSupp b then s uStar b * coeff b γ else 0) *
            c (branchSet γ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun γ hγ ↦ ?_
        have hne : γ ≠ γStar := fun h ↦ hγStar_notG (h ▸ hγ)
        simp [rAll, hne]
      rw [hhead, htail, sub_eq_add_neg]
    have hcomb_mem : ∑ γ ∈ insert γStar G, rAll γ * c (branchSet γ) ∈ Jfin := hcomb_eq ▸ hB_mem
    have hterm_mem := hsum_mem_term hcomb_mem (Finset.mem_insert_self γStar G)
    simp only [rAll, ↓reduceIte, one_mul] at hterm_mem
    exact hc_branch_notMem γStar hterm_mem
  let ψ : K →ₗ[R] R := (Finsupp.lapply b).comp s
  obtain ⟨Ψ, hΨ⟩ := IsLeftSelfInjective.baer_self K ψ
  let w : R := Ψ 1
  have hΨ_apply : ∀ r : R, Ψ r = r * w := fun r ↦ by
    simpa [w, smul_eq_mul] using Ψ.map_smul r 1
  have hcw_nat : ∀ n : ℕ, c {n} * w = 0 := fun n ↦ by
    rw [← hΨ_apply, hΨ (c {n}) (uNat n).2]
    change s (uNat n) b = 0
    refine Finsupp.notMem_support_iff.mp fun hb_mem ↦ hb_notA₀ ?_
    exact Set.mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr hb_mem⟩
  have hc_univ_w : c Set.univ * w = 0 := by
    refine eq_zero_of_mul_orthogonal_and_compl hns hEss (fun n ↦ ?_) (fun k hk ↦ ?_)
    · have he_univ : e n * c Set.univ = e n := hc_pos Set.univ (Set.mem_univ n)
      have he_sing : e n * c {n} = e n := hc_pos {n} (Set.mem_singleton n)
      calc
        e n * (c Set.univ * w) = (e n * c Set.univ) * w := (mul_assoc _ _ _).symm
        _ = e n * w := by rw [he_univ]
        _ = (e n * c {n}) * w := by rw [he_sing]
        _ = e n * (c {n} * w) := mul_assoc _ _ _
        _ = 0 := by rw [hcw_nat n, mul_zero]
    · rw [← mul_assoc, hc_K₀ _ hk, zero_mul]
  have hcStar_w_zero : c (branchSet γStar) * w = 0 := by
    calc
      c (branchSet γStar) * w = (c (branchSet γStar) * c Set.univ) * w := by rw [hc_mul_univ]
      _ = c (branchSet γStar) * (c Set.univ * w) := mul_assoc _ _ _
      _ = 0 := by rw [hc_univ_w, mul_zero]
  have hcStar_w_ne : c (branchSet γStar) * w ≠ 0 := by
    rw [← hΨ_apply, hΨ (c (branchSet γStar)) uStar.2]
    exact hb_ne
  exact hcStar_w_ne hcStar_w_zero

/-- **Osofsky's hereditary self-injective theorem (von Neumann regular form)**: every von Neumann
regular, left self-injective, left hereditary ring `R` is semisimple. -/
theorem isSemisimpleRing_of_isVonNeumannRegular_of_isLeftSelfInjective_of_isHereditary
    (R : Type u) [Ring R] [IsVonNeumannRegular R] [IsLeftSelfInjective R] [IsHereditary R] :
    IsSemisimpleRing R :=
  (isSemisimpleRing_iff_isVonNeumannRegular_and_not_exists_isOrthogonalIdempotentSeq R).mpr
    ⟨‹_›, not_exists_isOrthogonalIdempotentSeq_of_isLeftSelfInjective_of_isHereditary R⟩

/-- **Osofsky's hereditary self-injective theorem**: every left self-injective, left hereditary
ring `R` is semisimple. -/
theorem isSemisimpleRing_of_isLeftSelfInjective_of_isHereditary
    (R : Type u) [Ring R] [IsLeftSelfInjective R] [IsHereditary R] :
    IsSemisimpleRing R :=
  have : IsVonNeumannRegular R := IsHereditary.isVonNeumannRegular_of_isLeftSelfInjective
  isSemisimpleRing_of_isVonNeumannRegular_of_isLeftSelfInjective_of_isHereditary R

end OsofskyTheorem

/-! ### Non-hereditariness of `ℕ → ℚ` and separating witnesses -/

section SeparatingWitnesses

/-- By Osofsky's theorem, the countable direct product `ℕ → ℚ` is not hereditary (even though it is
commutative, von Neumann regular, two-sided self-injective, and semihereditary). -/
theorem not_isHereditary_nat_arrow_rat : ¬ IsHereditary (ℕ → ℚ) := fun h ↦
  have : IsHereditary (ℕ → ℚ) := h
  not_isSemisimpleRing_nat_fun_rat (isSemisimpleRing_of_isLeftSelfInjective_of_isHereditary (ℕ → ℚ))

/-- **Separating witness 1 (`ℕ → ℚ`)**: the nontrivial ring `ℕ → ℚ` is von Neumann regular,
two-sided self-injective (hence left self-injective), and semihereditary, yet neither hereditary nor
semisimple, showing that `Ring.IsHereditary` in Osofsky's theorem cannot be dropped or weakened to
`Ring.IsSemihereditary`. -/
theorem isVonNeumannRegular_nat_arrow_rat_and_not_isHereditary :
    IsVonNeumannRegular (ℕ → ℚ) ∧ IsSelfInjective (ℕ → ℚ) ∧ IsSemihereditary (ℕ → ℚ) ∧
      ¬ IsHereditary (ℕ → ℚ) ∧ ¬ IsSemisimpleRing (ℕ → ℚ) :=
  ⟨inferInstance, inferInstance, inferInstance,
    not_isHereditary_nat_arrow_rat, not_isSemisimpleRing_nat_fun_rat⟩

/-- **Separating witness 2 (`ℤ`)**: the nontrivial ring `ℤ` is hereditary and left nonsingular, yet
neither left self-injective, two-sided self-injective, nor semisimple, showing that
`Ring.IsLeftSelfInjective` cannot be dropped in Osofsky's theorem. -/
theorem isHereditary_int_and_not_isLeftSelfInjective :
    IsHereditary ℤ ∧ IsLeftNonsingular ℤ ∧ ¬ IsLeftSelfInjective ℤ ∧
      ¬ IsSelfInjective ℤ ∧ ¬ IsSemisimpleRing ℤ := by
  obtain ⟨_, hnotL, hnotQF⟩ := isNoetherianRing_int_and_not_isLeftSelfInjective
  exact ⟨inferInstance, IsHereditary.isLeftNonsingular, hnotL,
    fun hS ↦ hnotL hS.toIsLeftSelfInjective,
    fun hSS ↦ hnotQF (@IsQuasiFrobenius.of_isSemisimpleRing ℤ _ hSS)⟩

/-- **Separating witness 3 (`ZMod 4`)**: the nontrivial finite Artinian ring `ZMod 4` is two-sided
self-injective (in fact quasi-Frobenius), yet neither hereditary, left nonsingular, nor semisimple,
showing that `Ring.IsHereditary` cannot be replaced by `IsArtinianRing` or `Ring.IsQuasiFrobenius`
in Osofsky's theorem. -/
theorem isSelfInjective_zmod_four_and_not_isHereditary :
    IsSelfInjective (ZMod 4) ∧ IsLeftSelfInjective (ZMod 4) ∧
      ¬ IsHereditary (ZMod 4) ∧ ¬ IsLeftNonsingular (ZMod 4) ∧ ¬ IsSemisimpleRing (ZMod 4) :=
  ⟨inferInstance, inferInstance, not_isHereditary_zmod_four,
    not_isLeftNonsingular_zmod_four, not_isSemisimpleRing_zmod_four⟩

end SeparatingWitnesses

end PaperLib.Ring

end
