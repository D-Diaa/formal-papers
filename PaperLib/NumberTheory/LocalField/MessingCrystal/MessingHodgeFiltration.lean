module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Grassmannian
public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.LinearAlgebra.Dual.Annihilator
public import TauCeti.Algebra.Module.Projective.Semilinear
public import PaperLib.AlgebraicGeometry.Grassmannian.Duality
public import PaperLib.NumberTheory.LocalField.MessingCrystal.VectorExtensionCrystal
public import PaperLib.NumberTheory.LocalField.MessingCrystal.FiniteGroupTangent

/-!
# Hodge Filtrations, Admissible Lifts, and Cotangent Identifications

This module develops the Hodge filtration theory for Messing crystals (`PDCrystal`) over nilpotent
divided-power thickenings, including direct-summand idempotent lifting along nilpotent kernels,
duality of Hodge filtrations, the canonical Hodge filtration of ordinary Barsotti–Tate crystals,
and explicit identification of the cotangent and Lie modules of finite multiplicative group
schemes `μ_{p^n}`.

## Main declarations

* `MessingCrystal.IsDirectSummand`: direct-summand submodules, characterized via retractions,
  sections, and projective quotients, closed under dual annihilators and semilinear base change.
* `MessingCrystal.liftIdempotent`, `MessingCrystal.exists_directSummand_lift`: universal
  idempotent lifting in associative rings modulo nilpotent kernels and lifting of direct-summand
  submodules along nilpotent PD thickenings.
* `MessingCrystal.PDCrystal.baseEval`, `MessingCrystal.CrystalHodgeFiltration`,
  `MessingCrystal.AdmissibleFiltration`: base reduction of a crystal to `S₀`, split Hodge
  filtrations, duality via `dualBaseChangeEquiv`, and existence of admissible lifts over
  nilpotent thickenings.
* `MessingCrystal.ordinaryHodgeFiltration`, `MessingCrystal.monoidAlgebraZModCotangentEquiv`,
  `MessingCrystal.muPInfinityCotangentEquiv`: Hodge filtration of `ordinaryCrystal` and
  explicit identification `ω_{μ_m} ≃ₗ[R] R ⧸ (m)`.

## References

* W. Messing, *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, 1972, Ch. IV–V.
-/

public section

noncomputable section

open CategoryTheory Opposite
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry
open scoped TensorProduct

namespace MessingCrystal

universe u v w

/-! ### 1. Direct Summands, Dual Annihilators, and Idempotent Lifting -/

section DirectSummand

/-- A submodule `F ≤ M` is a direct summand when it admits a complementary submodule `C`
(`IsCompl F C`). -/
@[expose]
def IsDirectSummand {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F : Submodule R M) : Prop :=
  ∃ C : Submodule R M, IsCompl F C

theorem isDirectSummand_iff_exists_isCompl {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (F : Submodule R M) :
    IsDirectSummand F ↔ ∃ C : Submodule R M, IsCompl F C :=
  Iff.rfl

theorem IsDirectSummand.of_grassmannian {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {k : ℕ} (N : Module.Grassmannian R M k) : IsDirectSummand N.toSubmodule :=
  PaperLib.Module.Grassmannian.exists_isCompl N

theorem isDirectSummand_iff_exists_retraction {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (F : Submodule R M) :
    IsDirectSummand F ↔ ∃ r : M →ₗ[R] F, r.comp F.subtype = LinearMap.id := by
  constructor
  · rintro ⟨C, hFC⟩
    refine ⟨(LinearMap.fst R F C).comp (F.prodEquivOfIsCompl C hFC).symm.toLinearMap, ?_⟩
    ext x
    simp
  · rintro ⟨r, hr⟩
    let p : M →ₗ[R] M := F.subtype.comp r
    have hp : IsIdempotentElem p := by
      change p.comp p = p
      rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc r F.subtype, hr, LinearMap.id_comp]
    have hrange : LinearMap.range p = F := by
      apply le_antisymm
      · rintro _ ⟨m, rfl⟩; exact (r m).2
      · intro x hx
        refine ⟨x, ?_⟩
        change F.subtype (r (F.subtype ⟨x, hx⟩)) = x
        have hx' := LinearMap.congr_fun hr ⟨x, hx⟩
        exact congrArg Subtype.val hx'
    refine ⟨LinearMap.ker p, ?_⟩
    rw [← hrange]
    exact LinearMap.IsIdempotentElem.isCompl hp

theorem isDirectSummand_iff_exists_section {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (F : Submodule R M) :
    IsDirectSummand F ↔ ∃ s : (M ⧸ F) →ₗ[R] M, F.mkQ.comp s = LinearMap.id := by
  constructor
  · rintro ⟨C, hFC⟩
    let πC : M →ₗ[R] M :=
      C.subtype.comp ((LinearMap.snd R F C).comp (F.prodEquivOfIsCompl C hFC).symm.toLinearMap)
    have hker : F ≤ LinearMap.ker πC := by
      intro x hx
      rw [LinearMap.mem_ker]
      change C.subtype (((F.prodEquivOfIsCompl C hFC).symm ((⟨x, hx⟩ : F) : M)).2) = 0
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
      rfl
    refine ⟨F.liftQ πC hker, ?_⟩
    apply LinearMap.ext; intro q
    obtain ⟨m, rfl⟩ := F.mkQ_surjective q
    change F.mkQ (πC m) = F.mkQ m
    let ab := (F.prodEquivOfIsCompl C hFC).symm m
    have hm : (F.prodEquivOfIsCompl C hFC) (ab.1, ab.2) = m :=
      (F.prodEquivOfIsCompl C hFC).apply_symm_apply m
    have hsum : (ab.1 : M) + (ab.2 : M) = m := by
      simpa [Submodule.coe_prodEquivOfIsCompl'] using hm
    have hπC : πC m = (ab.2 : M) := by
      change C.subtype ab.2 = (ab.2 : M)
      rfl
    have ha0 : (Submodule.Quotient.mk (ab.1 : M) : M ⧸ F) = 0 :=
      (Submodule.Quotient.mk_eq_zero F).mpr ab.1.2
    rw [hπC, ← hsum, map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, ha0, zero_add]
  · rintro ⟨s, hs⟩
    let p : M →ₗ[R] M := LinearMap.id - s.comp F.mkQ
    have hp : IsIdempotentElem p := by
      change p.comp p = p
      ext m
      simp only [p, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
      have hms : F.mkQ (s (F.mkQ m)) = F.mkQ m := LinearMap.congr_fun hs (F.mkQ m)
      rw [hms, sub_self, sub_zero]
    have hrange : LinearMap.range p = F := by
      apply le_antisymm
      · rintro _ ⟨m, rfl⟩
        rw [← Submodule.ker_mkQ F, LinearMap.mem_ker]
        simp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
        have hms : F.mkQ (s (F.mkQ m)) = F.mkQ m := LinearMap.congr_fun hs (F.mkQ m)
        rw [hms, sub_self]
      · intro x hx
        refine ⟨x, ?_⟩
        have hx0 : F.mkQ x = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact hx
        simp [p, hx0]
    refine ⟨LinearMap.ker p, ?_⟩
    rw [← hrange]
    exact LinearMap.IsIdempotentElem.isCompl hp

theorem isDirectSummand_iff_projective_quotient {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] (F : Submodule R M) :
    IsDirectSummand F ↔ Module.Projective R (M ⧸ F) := by
  constructor
  · intro hF
    obtain ⟨s, hs⟩ := (isDirectSummand_iff_exists_section F).mp hF
    exact Module.Projective.of_split s F.mkQ hs
  · intro _
    obtain ⟨s, hs⟩ := Module.projective_lifting_property F.mkQ LinearMap.id F.mkQ_surjective
    exact (isDirectSummand_iff_exists_section F).mpr ⟨s, hs⟩

theorem IsDirectSummand.finite_submodule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] {F : Submodule R M} (hF : IsDirectSummand F) :
    Module.Finite R F := by
  obtain ⟨r, hr⟩ := (isDirectSummand_iff_exists_retraction F).mp hF
  exact Module.Finite.of_surjective r fun x ↦ ⟨F.subtype x, LinearMap.congr_fun hr x⟩

theorem IsDirectSummand.projective_submodule {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] {F : Submodule R M} (hF : IsDirectSummand F) :
    Module.Projective R F := by
  obtain ⟨r, hr⟩ := (isDirectSummand_iff_exists_retraction F).mp hF
  exact Module.Projective.of_split F.subtype r hr

theorem IsDirectSummand.finite_quotient {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (F : Submodule R M) :
    Module.Finite R (M ⧸ F) :=
  Module.Finite.of_surjective F.mkQ F.mkQ_surjective

theorem IsDirectSummand.projective_quotient {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] {F : Submodule R M} (hF : IsDirectSummand F) :
    Module.Projective R (M ⧸ F) :=
  (isDirectSummand_iff_projective_quotient F).mp hF

/-- The dual annihilator `F^⊥ ≤ Dual R M` of a direct-summand submodule `F ≤ M` is again a
direct summand over any commutative ring `R`. -/
theorem IsDirectSummand.dualAnnihilator {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : Submodule R M} (hF : IsDirectSummand F) :
    IsDirectSummand F.dualAnnihilator := by
  obtain ⟨r, hr⟩ := (isDirectSummand_iff_exists_retraction F).mp hF
  let pDual : Module.Dual R M →ₗ[R] Module.Dual R M :=
    LinearMap.id - r.dualMap.comp F.subtype.dualMap
  have hcomp : F.subtype.dualMap.comp r.dualMap = LinearMap.id := by
    ext ψ x
    change ψ (r (F.subtype x)) = ψ x
    rw [← LinearMap.comp_apply r F.subtype, hr, LinearMap.id_apply]
  have hp : IsIdempotentElem pDual := by
    change pDual.comp pDual = pDual
    ext ψ m
    have hψ : F.subtype.dualMap (r.dualMap (F.subtype.dualMap ψ)) = F.subtype.dualMap ψ :=
      LinearMap.congr_fun hcomp (F.subtype.dualMap ψ)
    simp only [pDual, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      hψ, sub_self, sub_zero]
  have hrange : LinearMap.range pDual = F.dualAnnihilator := by
    apply le_antisymm
    · rintro _ ⟨ψ, rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      intro m hm
      change ψ m - r.dualMap (F.subtype.dualMap ψ) m = 0
      have hrval : r.dualMap (F.subtype.dualMap ψ) m = ψ (F.subtype (r m)) := rfl
      have hrm : r m = ⟨m, hm⟩ := by
        simpa using LinearMap.congr_fun hr ⟨m, hm⟩
      rw [hrval, hrm]
      exact sub_self (ψ m)
    · intro ψ hψ
      refine ⟨ψ, ?_⟩
      have hsub : F.subtype.dualMap ψ = 0 := by
        ext ⟨m, hm⟩
        exact (Submodule.mem_dualAnnihilator ψ).mp hψ m hm
      simp [pDual, hsub]
  refine ⟨LinearMap.ker pDual, ?_⟩
  rw [← hrange]
  exact LinearMap.IsIdempotentElem.isCompl hp

/-- Canonical identification `F^⊥ ≃ₗ[R] Dual R (M ⧸ F)` for any submodule `F ≤ M`. -/
def dualAnnihilatorEquivQuotDual {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F : Submodule R M) :
    F.dualAnnihilator ≃ₗ[R] Module.Dual R (M ⧸ F) :=
  let eKer : F.dualAnnihilator ≃ₗ[R] LinearMap.ker F.subtype.dualMap :=
    LinearEquiv.ofEq F.dualAnnihilator (LinearMap.ker F.subtype.dualMap) (by
      ext ψ
      simp only [Submodule.mem_dualAnnihilator, LinearMap.mem_ker, LinearMap.ext_iff,
        LinearMap.dualMap_apply, LinearMap.zero_apply, Submodule.coe_subtype, Subtype.forall])
  have hrange : LinearMap.range F.subtype = F := Submodule.range_subtype F
  eKer.trans ((LinearMap.kerDualMapEquiv F.subtype).trans
    (LinearEquiv.dualMap (Submodule.quotEquivOfEq (LinearMap.range F.subtype) F hrange).symm))

@[simp]
theorem dualAnnihilatorEquivQuotDual_apply_mk {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (F : Submodule R M) (ψ : F.dualAnnihilator) (m : M) :
    dualAnnihilatorEquivQuotDual F ψ (Submodule.Quotient.mk m) = (ψ : Module.Dual R M) m := by
  change (F.subtype.kerDualMapEquiv _) ((Submodule.quotEquivOfEq (LinearMap.range F.subtype) F
    (Submodule.range_subtype F)).symm (Submodule.Quotient.mk m)) = (ψ : Module.Dual R M) m
  have hmk : (Submodule.quotEquivOfEq (LinearMap.range F.subtype) F
      (Submodule.range_subtype F)).symm (Submodule.Quotient.mk m) =
      (Submodule.Quotient.mk m : M ⧸ LinearMap.range F.subtype) := rfl
  rw [hmk, LinearMap.kerDualMapEquiv_apply_mk]
  rfl

/-- Semilinear base change preserves direct-summand submodules. -/
theorem IsDirectSummand.baseChange {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ : R →+* S} {α : M →ₛₗ[φ] N} (hα : IsBaseChangeAlong φ α)
    {F : Submodule R M} (hF : IsDirectSummand F) :
    IsDirectSummand (Submodule.span S (α '' (F : Set M))) := by
  obtain ⟨r, hr⟩ := (isDirectSummand_iff_exists_retraction F).mp hF
  let p : M →ₗ[R] M := F.subtype.comp r
  have hp : p.comp p = p := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc r F.subtype, hr, LinearMap.id_comp]
  have hrange : LinearMap.range p = F := by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩; exact (r m).2
    · intro x hx
      refine ⟨x, ?_⟩
      change F.subtype (r (F.subtype ⟨x, hx⟩)) = x
      exact congrArg Subtype.val (LinearMap.congr_fun hr ⟨x, hx⟩)
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun a s n ↦ by
    change (φ a * s) • n = φ a • (s • n); rw [mul_smul]⟩
  let α' : M →ₗ[R] N := { toFun := α, map_add' := α.map_add', map_smul' := α.map_smul' }
  have ibc : IsBaseChange S α' := hα
  let pS : N →ₗ[S] N := ibc.lift (α'.comp p)
  have hpS_apply : ∀ m : M, pS (α m) = α (p m) := fun m ↦
    LinearMap.congr_fun (ibc.lift_comp (α'.comp p)) m
  have hpS : IsIdempotentElem pS := by
    change pS.comp pS = pS
    apply ibc.algHom_ext
    intro m
    change pS (pS (α m)) = pS (α m)
    rw [hpS_apply m, hpS_apply (p m), ← LinearMap.comp_apply p p m, hp]
  have hrangeS : LinearMap.range pS = Submodule.span S (α '' (F : Set M)) := by
    apply le_antisymm
    · rintro _ ⟨n, rfl⟩
      have hn : n = hα.equiv (hα.equiv.symm n) := (hα.equiv.apply_symm_apply n).symm
      rw [hn]
      induction hα.equiv.symm n using TensorProduct.inductionOn with
      | tmul s m =>
        rw [hα.equiv_tmul s m, map_smul, hpS_apply]
        exact Submodule.smul_mem _ s (Submodule.subset_span ⟨p m, by
          rw [← hrange]; exact ⟨m, rfl⟩, rfl⟩)
      | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [← hrange] at hx
      obtain ⟨m, rfl⟩ := hx
      exact ⟨α m, hpS_apply m⟩
  refine ⟨LinearMap.ker pS, ?_⟩
  rw [← hrangeS]
  exact LinearMap.IsIdempotentElem.isCompl hpS

/-- Universal associative-ring idempotent lift polynomial `liftIdempotent e n = 1 - (1 - e^n)^n`. -/
@[expose]
def liftIdempotent {E : Type*} [Ring E] (e : E) (n : ℕ) : E :=
  1 - (1 - e ^ n) ^ n

theorem liftIdempotent_def {E : Type*} [Ring E] (e : E) (n : ℕ) :
    liftIdempotent e n = 1 - (1 - e ^ n) ^ n :=
  rfl

theorem isIdempotentElem_liftIdempotent {E : Type*} [Ring E] {e : E} {n : ℕ}
    (hn : (e * (1 - e)) ^ n = 0) :
    IsIdempotentElem (liftIdempotent e n) := by
  have hcomm1 : Commute e (1 - e) := (Commute.one_right e).sub_right (Commute.refl e)
  have hcomm_sub : Commute (1 - e ^ n) (1 - e) :=
    (Commute.one_left (1 - e)).sub_left (((Commute.one_right e).sub_right
      (Commute.refl e)).pow_left n)
  have hcomm3 : Commute (1 - e ^ n) (∑ i ∈ Finset.range n, (1 - e ^ n) ^ i) :=
    Commute.sum_right _ _ _ fun i _ ↦ (Commute.refl (1 - e ^ n)).pow_right i
  have hcomm_en : Commute (e ^ n) (∑ i ∈ Finset.range n, (1 - e ^ n) ^ i) :=
    Commute.sum_right _ _ _ fun i _ ↦
      ((Commute.one_right (e ^ n)).sub_right (Commute.refl (e ^ n))).pow_right i
  have h1 : liftIdempotent e n = e ^ n * (∑ i ∈ Finset.range n, (1 - e ^ n) ^ i) := by
    rw [liftIdempotent_def, ← geom_sum_mul_neg (1 - e ^ n) n]
    have hsub : 1 - (1 - e ^ n) = e ^ n := sub_sub_cancel 1 (e ^ n)
    rw [hsub]
    exact hcomm_en.eq.symm
  have h2 : 1 - liftIdempotent e n = (1 - e ^ n) ^ n := by
    rw [liftIdempotent_def, sub_sub_cancel]
  have hcomm_e_sum : Commute (1 - e) (∑ j ∈ Finset.range n, e ^ j) :=
    Commute.sum_right _ _ _ fun j _ ↦
      ((Commute.one_left e).sub_left (Commute.refl e)).pow_right j
  have h3 : 1 - e ^ n = (1 - e) * (∑ j ∈ Finset.range n, e ^ j) := by
    rw [← geom_sum_mul_neg e n]
    exact hcomm_e_sum.eq.symm
  have hpow : (1 - e ^ n) ^ n = (1 - e) ^ n * (∑ j ∈ Finset.range n, e ^ j) ^ n := by
    rw [h3, hcomm_e_sum.mul_pow]
  have hcomm5 : Commute (∑ i ∈ Finset.range n, (1 - e ^ n) ^ i) ((1 - e) ^ n) :=
    Commute.sum_left _ _ _ fun i _ ↦ (hcomm_sub.pow_left i).pow_right n
  have hmul : liftIdempotent e n * (1 - liftIdempotent e n) = 0 := by
    calc liftIdempotent e n * (1 - liftIdempotent e n)
        = (e ^ n * ∑ i ∈ Finset.range n, (1 - e ^ n) ^ i) * (1 - e ^ n) ^ n :=
          congrArg₂ (· * ·) h1 h2
      _ = e ^ n * ((∑ i ∈ Finset.range n, (1 - e ^ n) ^ i) * (1 - e) ^ n) *
            (∑ j ∈ Finset.range n, e ^ j) ^ n := by
          rw [hpow, ← mul_assoc _ ((1 - e) ^ n), mul_assoc (e ^ n)]
      _ = (e ^ n * (1 - e) ^ n) * (∑ i ∈ Finset.range n, (1 - e ^ n) ^ i) *
            (∑ j ∈ Finset.range n, e ^ j) ^ n := by
          rw [hcomm5.eq, ← mul_assoc (e ^ n)]
      _ = (e * (1 - e)) ^ n * (∑ i ∈ Finset.range n, (1 - e ^ n) ^ i) *
            (∑ j ∈ Finset.range n, e ^ j) ^ n := by
          rw [hcomm1.mul_pow]
      _ = 0 := by rw [hn, zero_mul, zero_mul]
  change liftIdempotent e n * liftIdempotent e n = liftIdempotent e n
  rw [← sub_eq_zero]
  calc liftIdempotent e n * liftIdempotent e n - liftIdempotent e n
      = -(liftIdempotent e n * (1 - liftIdempotent e n)) := by
        rw [mul_sub, mul_one, neg_sub]
    _ = 0 := by rw [hmul, neg_zero]

theorem map_liftIdempotent {E E₀ : Type*} [Ring E] [Ring E₀] (π : E →+* E₀)
    {e : E} (he : IsIdempotentElem (π e)) {n : ℕ} (hn : 1 ≤ n) :
    π (liftIdempotent e n) = π e := by
  have hidem_pow : ∀ (x : E₀), IsIdempotentElem x → ∀ k, 1 ≤ k →
      x ^ k = x := by
    intro x hx k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [pow_succ, ih]; exact hx
  have hsub : IsIdempotentElem (1 - π e) := by
    change (1 - π e) * (1 - π e) = 1 - π e
    rw [mul_sub, sub_mul, sub_mul, mul_one, mul_one, one_mul, he]
    abel
  rw [liftIdempotent_def, map_sub, map_one, map_pow, map_sub, map_one, map_pow,
    hidem_pow (π e) he n hn, hidem_pow (1 - π e) hsub n hn, sub_sub_cancel]

private lemma surjective_of_isBaseChangeAlong {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ : R →+* S} (hφ : Function.Surjective φ)
    {α : M →ₛₗ[φ] N} (hα : IsBaseChangeAlong φ α) :
    Function.Surjective α := by
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun r s n ↦ by
    change (φ r * s) • n = φ r • (s • n); rw [mul_smul]⟩
  intro n
  obtain ⟨z, rfl⟩ := hα.equiv.surjective n
  induction z using TensorProduct.inductionOn with
  | tmul s m =>
    obtain ⟨r, rfl⟩ := hφ s
    refine ⟨r • m, ?_⟩
    rw [hα.equiv_tmul, α.map_smulₛₗ]
  | add x y hx hy =>
    obtain ⟨mx, hmx⟩ := hx
    obtain ⟨my, hmy⟩ := hy
    exact ⟨mx + my, by rw [map_add, map_add, hmx, hmy]⟩

private lemma ker_le_ideal_smul_of_isBaseChangeAlong {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ : R →+* S} (hφ : Function.Surjective φ)
    {α : M →ₛₗ[φ] N} (hα : IsBaseChangeAlong φ α) {m : M} (hm : α m = 0) :
    m ∈ RingHom.ker φ • (⊤ : Submodule R M) := by
  let I : Ideal R := RingHom.ker φ
  let Q := M ⧸ (I • (⊤ : Submodule R M))
  have hsmul_wd : ∀ {t₁ t₂ : R}, φ t₁ = φ t₂ → ∀ x : Q, t₁ • x = t₂ • x := by
    intro t₁ t₂ ht x
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (RingHom.mem_ker.mpr (by rw [map_sub, ht, sub_self]))
      Submodule.mem_top
  let _ : SMul S Q := ⟨fun s x ↦ (Function.surjInv hφ s) • x⟩
  have hS_smul : ∀ (r : R) (x : Q), (φ r) • x = r • x := fun r x ↦
    hsmul_wd (Function.surjInv_eq hφ (φ r)) x
  let _ : Module S Q :=
    { smul := (· • ·)
      one_smul := fun x ↦ by
        rw [← map_one φ, hS_smul 1 x, one_smul]
      mul_smul := fun s₁ s₂ x ↦ by
        obtain ⟨r₁, rfl⟩ := hφ s₁
        obtain ⟨r₂, rfl⟩ := hφ s₂
        rw [← map_mul φ, hS_smul (r₁ * r₂) x, hS_smul r₂ x, hS_smul r₁ (r₂ • x), mul_smul]
      smul_zero := fun s ↦ by
        obtain ⟨r, rfl⟩ := hφ s
        rw [hS_smul r 0, smul_zero]
      smul_add := fun s x y ↦ by
        obtain ⟨r, rfl⟩ := hφ s
        rw [hS_smul r (x + y), hS_smul r x, hS_smul r y, smul_add]
      add_smul := fun s₁ s₂ x ↦ by
        obtain ⟨r₁, rfl⟩ := hφ s₁
        obtain ⟨r₂, rfl⟩ := hφ s₂
        rw [← map_add φ, hS_smul (r₁ + r₂) x, hS_smul r₁ x, hS_smul r₂ x, add_smul]
      zero_smul := fun x ↦ by
        rw [← map_zero φ, hS_smul 0 x, zero_smul] }
  let _ : Algebra R S := φ.toAlgebra
  have _ : IsScalarTower R S Q := ⟨fun r s x ↦ by
    obtain ⟨t, rfl⟩ := hφ s
    change (φ r * φ t) • x = r • (φ t • x)
    rw [← map_mul, hS_smul (r * t), hS_smul t, mul_smul]⟩
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun r s n ↦ by
    change (φ r * s) • n = φ r • (s • n); rw [mul_smul]⟩
  let α' : M →ₗ[R] N := { toFun := α, map_add' := α.map_add', map_smul' := α.map_smul' }
  have ibc : IsBaseChange S α' := hα
  let qMap : M →ₗ[R] Q := (I • (⊤ : Submodule R M)).mkQ
  let liftQ : N →ₗ[S] Q := ibc.lift qMap
  have hq : liftQ (α m) = Submodule.Quotient.mk m :=
    LinearMap.congr_fun (ibc.lift_comp qMap) m
  rw [hm, map_zero] at hq
  exact (Submodule.Quotient.mk_eq_zero _).mp hq.symm

/-- Lifting of a direct-summand submodule along a nilpotent PD thickening (or any base-change
surjection with nilpotent kernel ideal). -/
theorem exists_directSummand_lift {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [Module.Projective R M]
    [AddCommGroup N] [Module S N]
    {φ : R →+* S} (hφ : Function.Surjective φ)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : (RingHom.ker φ) ^ n = ⊥)
    {α : M →ₛₗ[φ] N} (hα : IsBaseChangeAlong φ α)
    {F₀ : Submodule S N} (hF₀ : IsDirectSummand F₀) :
    ∃ F : Submodule R M, IsDirectSummand F ∧ Submodule.span S (α '' (F : Set M)) = F₀ := by
  obtain ⟨r₀, hr₀⟩ := (isDirectSummand_iff_exists_retraction F₀).mp hF₀
  let p₀ : N →ₗ[S] N := F₀.subtype.comp r₀
  have hp₀ : IsIdempotentElem p₀ := by
    change p₀.comp p₀ = p₀
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc r₀ F₀.subtype, hr₀, LinearMap.id_comp]
  have hrange₀ : LinearMap.range p₀ = F₀ := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩; exact (r₀ y).2
    · intro y hy
      refine ⟨y, ?_⟩
      change F₀.subtype (r₀ (F₀.subtype ⟨y, hy⟩)) = y
      exact congrArg Subtype.val (LinearMap.congr_fun hr₀ ⟨y, hy⟩)
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun r s n ↦ by
    change (φ r * s) • n = φ r • (s • n); rw [mul_smul]⟩
  let α' : M →ₗ[R] N := { toFun := α, map_add' := α.map_add', map_smul' := α.map_smul' }
  have hα_surj : Function.Surjective α' := surjective_of_isBaseChangeAlong hφ hα
  let p₀' : N →ₗ[R] N := p₀.restrictScalars R
  obtain ⟨p, hp⟩ := Module.projective_lifting_property α' (p₀'.comp α') hα_surj
  have hp_apply : ∀ m : M, α (p m) = p₀ (α m) := fun m ↦ LinearMap.congr_fun hp m
  let d : Module.End R M := p * (1 - p)
  have hd_mem : ∀ m : M, d m ∈ RingHom.ker φ • (⊤ : Submodule R M) := fun m ↦ by
    refine ker_le_ideal_smul_of_isBaseChangeAlong hφ hα ?_
    change α (p (m - p m)) = 0
    rw [hp_apply, map_sub, hp_apply, map_sub]
    have hidem := LinearMap.congr_fun hp₀ (α m)
    change p₀ (p₀ (α m)) = p₀ (α m) at hidem
    rw [hidem, sub_self]
  have hd_pow : ∀ (k : ℕ) (m : M), (d ^ k) m ∈ (RingHom.ker φ) ^ k • (⊤ : Submodule R M) := by
    intro k
    induction k with
    | zero =>
      intro m
      rw [pow_zero, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact Submodule.mem_top
    | succ k ih =>
      intro m
      rw [pow_succ' d k, mul_apply_eq_comp, pow_succ' (RingHom.ker φ) k]
      refine Submodule.smul_induction_on (ih m) ?_ ?_
      · intro a ha x _
        rw [map_smul]
        refine Submodule.smul_induction_on (hd_mem x) ?_ ?_
        · intro b hb y _
          rw [smul_smul, mul_comm a b]
          exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hb ha) Submodule.mem_top
        · intro u v hu hv
          rw [smul_add]
          exact Submodule.add_mem _ hu hv
      · intro u v hu hv
        rw [map_add]
        exact Submodule.add_mem _ hu hv
  have hd_zero : d ^ n = 0 := by
    ext m
    have hm := hd_pow n m
    rw [hn, Submodule.bot_smul] at hm
    exact hm
  let p' : Module.End R M := liftIdempotent p n
  have hp'_idem : IsIdempotentElem p' := isIdempotentElem_liftIdempotent hd_zero
  have hp'_pow : ∀ (k : ℕ) (m : M), α ((p ^ k) m) = (p₀ ^ k) (α m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [pow_succ' p k, mul_apply_eq_comp, hp_apply, ih, pow_succ' p₀ k]
      rfl
  have hp'_apply : ∀ m : M, α (p' m) = p₀ (α m) := by
    intro m
    let p'' : Module.End R M := liftIdempotent p n
    change α (p'' m) = p₀ (α m)
    dsimp only [p'', liftIdempotent]
    let q : Module.End R M := 1 - p ^ n
    let q₀ : Module.End S N := 1 - p₀ ^ n
    have hpow_p : ∀ k, α ((q ^ k) m) = (q₀ ^ k) (α m) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ' q k, mul_apply_eq_comp]
        have hq_apply : ∀ y : M, q y = y - (p ^ n) y := fun _ ↦ rfl
        rw [hq_apply, map_sub, hp'_pow n, ih, pow_succ' q₀ k, mul_apply_eq_comp]
        rfl
    have hp'_eq : (1 - (1 - p ^ n) ^ n) m = m - (q ^ n) m := rfl
    rw [hp'_eq, map_sub, hpow_p n]
    have hidem_pow₀ : ∀ (f : Module.End S N), IsIdempotentElem f → ∀ k, 1 ≤ k → f ^ k = f := by
      intro f hf k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [pow_succ, ih]; exact hf
    have hpow_p₀ : p₀ ^ n = p₀ := hidem_pow₀ p₀ hp₀ n hn1
    have hsub₀ : IsIdempotentElem (1 - p₀) := by
      change (1 - p₀) * (1 - p₀) = 1 - p₀
      rw [mul_sub, sub_mul, sub_mul, mul_one, mul_one, one_mul, hp₀]
      abel
    have hpow_sub₀ : (1 - p₀) ^ n = 1 - p₀ := hidem_pow₀ (1 - p₀) hsub₀ n hn1
    change α m - (q₀ ^ n) (α m) = p₀ (α m)
    dsimp only [q₀]
    rw [hpow_p₀, hpow_sub₀]
    change α m - (α m - p₀ (α m)) = p₀ (α m)
    abel
  refine ⟨LinearMap.range p', ⟨LinearMap.ker p', LinearMap.IsIdempotentElem.isCompl hp'_idem⟩,
    ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    rw [hp'_apply, ← hrange₀]
    exact ⟨α m, rfl⟩
  · rw [← hrange₀]
    rintro _ ⟨y, rfl⟩
    obtain ⟨m, rfl⟩ := surjective_of_isBaseChangeAlong hφ hα y
    rw [← hp'_apply m]
    exact Submodule.subset_span ⟨p' m, ⟨m, rfl⟩, rfl⟩

end DirectSummand

/-! ### 2. Crystal Base Evaluation, Hodge Filtrations, and Admissible Lifts -/

section HodgeFiltration

variable {A : Type u} [CommRing A] {J : Ideal A} {hJ : DividedPowers J}
  {S₀ : Type w} [CommRing S₀] [Algebra A S₀]

namespace PDCrystal

/-- Canonical reduction `𝒟.baseEval T = S₀ ⊗_{T.S} 𝒟.eval T` of a Messing crystal to the base
ring `S₀` via a thickening `T`. -/
@[expose]
def baseEval (𝒟 : PDCrystal.{u, v, w} hJ S₀)
    (T : FixedBasePDThickening.{u, v, w} hJ S₀) : Type (max v w) :=
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  S₀ ⊗[T.S] 𝒟.eval T

section BaseEvalInstances

variable (𝒟 : PDCrystal.{u, v, w} hJ S₀)
  (T : FixedBasePDThickening.{u, v, w} hJ S₀)

instance : AddCommGroup (𝒟.baseEval T) :=
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  TensorProduct.addCommGroup

instance : Module S₀ (𝒟.baseEval T) :=
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  TensorProduct.leftModule

instance : Module.Finite S₀ (𝒟.baseEval T) :=
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  Module.Finite.base_change T.S S₀ (𝒟.eval T)

instance : Module.Projective S₀ (𝒟.baseEval T) :=
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  Module.Projective.tensorProduct

/-- Canonical `T.q`-semilinear reduction map `𝒟.eval T →ₛₗ[T.q] 𝒟.baseEval T`. -/
def baseEvalMap : 𝒟.eval T →ₛₗ[T.q.toRingHom] 𝒟.baseEval T :=
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  { toFun := fun x ↦ (1 : S₀) ⊗ₜ[T.S] x
    map_add' := fun x y ↦ TensorProduct.tmul_add 1 x y
    map_smul' := fun r x ↦ by
      dsimp
      rw [TensorProduct.tmul_smul]
      exact (algebraMap_smul S₀ r ((1 : S₀) ⊗ₜ[T.S] x)).symm }

@[simp]
theorem baseEvalMap_apply (x : 𝒟.eval T) :
    𝒟.baseEvalMap T x =
      (let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra; (1 : S₀) ⊗ₜ[T.S] x) := by
  dsimp [baseEvalMap]
  rfl

theorem isBaseChangeAlong_baseEvalMap :
    IsBaseChangeAlong T.q.toRingHom (𝒟.baseEvalMap T) := by
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  exact isBaseChangeAlong_tensor T.q.toRingHom

/-- Canonical `S₀`-linear base-change isomorphism `𝒟.baseEval T₁ ≃ₗ[S₀] 𝒟.baseEval T₂` along
a thickening morphism `f : T₁ ⟶ T₂`. -/
def baseEvalIso {T₁ T₂ : FixedBasePDThickening.{u, v, w} hJ S₀} (f : T₁ ⟶ T₂) :
    𝒟.baseEval T₁ ≃ₗ[S₀] 𝒟.baseEval T₂ := by
  let _ : Algebra T₁.S S₀ := T₁.q.toRingHom.toAlgebra
  let _ : Algebra T₂.S S₀ := T₂.q.toRingHom.toAlgebra
  have _ : RingHomCompTriple f.toAlgHom.toRingHom T₂.q.toRingHom T₁.q.toRingHom :=
    ⟨congrArg AlgHom.toRingHom f.comm_q⟩
  have hcomp :
      IsBaseChangeAlong T₁.q.toRingHom ((𝒟.baseEvalMap T₂).comp (𝒟.transition f)) :=
    isBaseChangeAlong_comp (𝒟.isBaseChange f) (𝒟.isBaseChangeAlong_baseEvalMap T₂)
  exact (𝒟.isBaseChangeAlong_baseEvalMap T₁).equiv.symm.trans hcomp.equiv

theorem baseEvalIso_apply_tmul {T₁ T₂ : FixedBasePDThickening.{u, v, w} hJ S₀} (f : T₁ ⟶ T₂)
    (s : S₀) (x : 𝒟.eval T₁) :
    (let _ : Algebra T₁.S S₀ := T₁.q.toRingHom.toAlgebra
    let _ : Algebra T₂.S S₀ := T₂.q.toRingHom.toAlgebra
    𝒟.baseEvalIso f (s ⊗ₜ[T₁.S] x) = s ⊗ₜ[T₂.S] 𝒟.transition f x) := by
  let _ : Algebra T₁.S S₀ := T₁.q.toRingHom.toAlgebra
  let _ : Algebra T₂.S S₀ := T₂.q.toRingHom.toAlgebra
  let z₁ : 𝒟.baseEval T₁ := s ⊗ₜ[T₁.S] x
  change 𝒟.baseEvalIso f z₁ = s ⊗ₜ[T₂.S] 𝒟.transition f x
  dsimp only [baseEvalIso, LinearEquiv.trans_apply]
  have hsymm : (𝒟.isBaseChangeAlong_baseEvalMap T₁).equiv.symm z₁ = s ⊗ₜ[T₁.S] x := by
    apply (𝒟.isBaseChangeAlong_baseEvalMap T₁).equiv.injective
    rw [LinearEquiv.apply_symm_apply, IsBaseChangeAlong.equiv_tmul, PDCrystal.baseEvalMap_apply]
    exact ((TensorProduct.smul_tmul' s (1 : S₀) x).trans (by rw [smul_eq_mul, mul_one])).symm
  rw [hsymm, IsBaseChangeAlong.equiv_tmul]
  change s • (𝒟.baseEvalMap T₂ (𝒟.transition f x)) = s ⊗ₜ[T₂.S] 𝒟.transition f x
  rw [PDCrystal.baseEvalMap_apply]
  exact (TensorProduct.smul_tmul' s (1 : S₀) (𝒟.transition f x)).trans
    (by rw [smul_eq_mul, mul_one])

@[simp]
theorem baseEvalIso_id (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    𝒟.baseEvalIso (𝟙 T) = LinearEquiv.refl S₀ (𝒟.baseEval T) := by
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext; intro (z : S₀ ⊗[T.S] 𝒟.eval T)
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    change 𝒟.baseEvalIso (𝟙 T) (s ⊗ₜ[T.S] x) = s ⊗ₜ[T.S] x
    rw [baseEvalIso_apply_tmul, 𝒟.transition_id]
    rfl
  | add a b ha hb =>
    exact (map_add (𝒟.baseEvalIso (𝟙 T)) (a : 𝒟.baseEval T) (b : 𝒟.baseEval T)).trans
      (congrArg₂ (· + ·) ha hb)

theorem baseEvalIso_comp {T₁ T₂ T₃ : FixedBasePDThickening.{u, v, w} hJ S₀}
    (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    𝒟.baseEvalIso (f ≫ g) = (𝒟.baseEvalIso f).trans (𝒟.baseEvalIso g) := by
  let _ : Algebra T₁.S S₀ := T₁.q.toRingHom.toAlgebra
  let _ : Algebra T₂.S S₀ := T₂.q.toRingHom.toAlgebra
  let _ : Algebra T₃.S S₀ := T₃.q.toRingHom.toAlgebra
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext; intro (z : S₀ ⊗[T₁.S] 𝒟.eval T₁)
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    change 𝒟.baseEvalIso (f ≫ g) (s ⊗ₜ[T₁.S] x) =
      𝒟.baseEvalIso g (𝒟.baseEvalIso f (s ⊗ₜ[T₁.S] x))
    rw [baseEvalIso_apply_tmul, baseEvalIso_apply_tmul, baseEvalIso_apply_tmul,
      𝒟.transition_comp]
    rfl
  | add a b ha hb =>
    exact (map_add (𝒟.baseEvalIso (f ≫ g)) (a : 𝒟.baseEval T₁) (b : 𝒟.baseEval T₁)).trans
      ((congrArg₂ (· + ·) ha hb).trans
        (map_add ((𝒟.baseEvalIso f).trans (𝒟.baseEvalIso g))
          (a : 𝒟.baseEval T₁) (b : 𝒟.baseEval T₁)).symm)

end BaseEvalInstances

end PDCrystal

private lemma isCompl_map_equiv {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {A B : Submodule R M} (h : IsCompl A B) :
    IsCompl (A.map e.toLinearMap) (B.map e.toLinearMap) := by
  rw [isCompl_iff]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [eq_bot_iff]
    rintro y ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    have ha0 : a = 0 := Submodule.disjoint_def.mp h.1 a ha (by rw [← e.injective hab]; exact hb)
    rw [ha0, map_zero]
    rfl
  · rw [eq_top_iff]; intro y _
    have hsup : A ⊔ B = ⊤ := codisjoint_iff.mp h.2
    have hy : e.symm y ∈ A ⊔ B := hsup ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy
    refine Submodule.mem_sup.mpr ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, ?_⟩
    rw [← map_add, hab, e.apply_symm_apply]

private lemma isCompl_comap_equiv {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {A B : Submodule R N} (h : IsCompl A B) :
    IsCompl (A.comap e.toLinearMap) (B.comap e.toLinearMap) := by
  rw [isCompl_iff]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [eq_bot_iff]; intro x ⟨hxA, hxB⟩
    apply e.injective
    rw [map_zero]
    exact Submodule.disjoint_def.mp h.1 (e x) hxA hxB
  · rw [eq_top_iff]; intro x _
    have hsup : A ⊔ B = ⊤ := codisjoint_iff.mp h.2
    have hx : e x ∈ A ⊔ B := hsup ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    refine Submodule.mem_sup.mpr ⟨e.symm a, by simpa using ha, e.symm b, by simpa using hb, ?_⟩
    apply e.injective
    simp [hab]

/-- A Hodge filtration on the base evaluation `𝒟.baseEval T` of a Messing crystal `𝒟` over `S₀`:
a direct-summand `S₀`-submodule `fil ≤ 𝒟.baseEval T`. -/
@[ext]
structure CrystalHodgeFiltration (𝒟 : PDCrystal.{u, v, w} hJ S₀)
    (T : FixedBasePDThickening.{u, v, w} hJ S₀) where
  /-- Underlying `S₀`-submodule `Fil¹ ⊆ 𝒟(T) ⊗ S₀`. -/
  fil : Submodule S₀ (𝒟.baseEval T)
  /-- Direct-summand condition ensuring both `Fil¹` and `𝒟(T) ⊗ S₀ / Fil¹` are finite
  projective. -/
  isDirectSummand : IsDirectSummand fil

namespace CrystalHodgeFiltration

/-- Transport of a Hodge filtration along a PD thickening morphism `f : T₁ ⟶ T₂`. -/
def map {𝒟 : PDCrystal.{u, v, w} hJ S₀} {T₁ T₂ : FixedBasePDThickening.{u, v, w} hJ S₀}
    (f : T₁ ⟶ T₂) (F : CrystalHodgeFiltration 𝒟 T₁) :
    CrystalHodgeFiltration 𝒟 T₂ where
  fil := F.fil.map (𝒟.baseEvalIso f).toLinearMap
  isDirectSummand := by
    obtain ⟨C, hC⟩ := F.isDirectSummand
    exact ⟨C.map (𝒟.baseEvalIso f).toLinearMap, isCompl_map_equiv (𝒟.baseEvalIso f) hC⟩

@[simp]
theorem map_fil {𝒟 : PDCrystal.{u, v, w} hJ S₀} {T₁ T₂ : FixedBasePDThickening.{u, v, w} hJ S₀}
    (f : T₁ ⟶ T₂) (F : CrystalHodgeFiltration 𝒟 T₁) :
    (F.map f).fil = F.fil.map (𝒟.baseEvalIso f).toLinearMap := by
  dsimp [map]

/-- Dual Hodge filtration on `𝒟^∨` obtained by taking the orthogonal complement (`dualAnnihilator`)
under the dual base-change isomorphism `S₀ ⊗_{T.S} Dual (𝒟.eval T) ≃ₗ[S₀] Dual (𝒟.baseEval T)`. -/
def dual {𝒟 : PDCrystal.{u, v, w} hJ S₀} {T : FixedBasePDThickening.{u, v, w} hJ S₀}
    (F : CrystalHodgeFiltration 𝒟 T) :
    CrystalHodgeFiltration 𝒟.dual T :=
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  let eEval : 𝒟.dual.eval T ≃ₗ[T.S] Module.Dual T.S (𝒟.eval T) := 𝒟.dualEvalEquiv T
  let eTensor : 𝒟.dual.baseEval T ≃ₗ[S₀] S₀ ⊗[T.S] Module.Dual T.S (𝒟.eval T) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S₀ S₀) eEval
  let e : 𝒟.dual.baseEval T ≃ₗ[S₀] Module.Dual S₀ (𝒟.baseEval T) :=
    eTensor.trans (dualBaseChangeEquiv (𝒟.isBaseChangeAlong_baseEvalMap T))
  { fil := F.fil.dualAnnihilator.comap e.toLinearMap
    isDirectSummand := by
      obtain ⟨C, hC⟩ := F.isDirectSummand.dualAnnihilator
      exact ⟨C.comap e.toLinearMap, isCompl_comap_equiv e hC⟩ }

end CrystalHodgeFiltration

/-- An admissible lift of a base Hodge filtration `F₀ : CrystalHodgeFiltration 𝒟 T` to the
thickening `T`: a direct-summand `T.S`-submodule `filT ≤ 𝒟.eval T` whose base change to `S₀`
equals `F₀.fil`. -/
@[ext]
structure AdmissibleFiltration (𝒟 : PDCrystal.{u, v, w} hJ S₀)
    (T : FixedBasePDThickening.{u, v, w} hJ S₀) (F₀ : CrystalHodgeFiltration 𝒟 T) where
  /-- Lifted `T.S`-submodule `Fil¹_T ≤ 𝒟.eval T`. -/
  filT : Submodule T.S (𝒟.eval T)
  /-- Direct-summand condition over `T.S`. -/
  isDirectSummand : IsDirectSummand filT
  /-- Reduction to `S₀` recovers `F₀.fil`. -/
  baseChange_eq : Submodule.span S₀ ((𝒟.baseEvalMap T) '' (filT : Set (𝒟.eval T))) = F₀.fil

theorem ideal_pow_le_filtration {S : Type*} [CommRing S] {I : Ideal S} (hI : DividedPowers I)
    (n : ℕ) : I ^ n ≤ PaperLib.DividedPowers.filtration hI n :=
  PaperLib.DividedPowers.pow_le_filtration hI n

/-- Every Hodge filtration on `𝒟.baseEval T` admits at least one admissible lift to `𝒟.eval T`
whenever `T.I ^ n = ⊥` (`1 ≤ n`). -/
theorem exists_admissibleFiltration {𝒟 : PDCrystal.{u, v, w} hJ S₀}
    (T : FixedBasePDThickening.{u, v, w} hJ S₀) {n : ℕ} (hn1 : 1 ≤ n) (hn : T.I ^ n = ⊥)
    (F₀ : CrystalHodgeFiltration 𝒟 T) :
    Nonempty (AdmissibleFiltration 𝒟 T F₀) := by
  have hker : RingHom.ker T.q.toRingHom = T.I := T.ker_q
  obtain ⟨F, hF, hspan⟩ := exists_directSummand_lift T.q_surjective hn1 (by rwa [hker])
    (𝒟.isBaseChangeAlong_baseEvalMap T) F₀.isDirectSummand
  exact ⟨⟨F, hF, hspan⟩⟩

/-- Existence of admissible Hodge filtration lifts over any PD-nilpotent fixed-base thickening. -/
theorem exists_admissibleFiltration_of_isPDNilpotent {𝒟 : PDCrystal.{u, v, w} hJ S₀}
    (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    (hpd : PaperLib.DividedPowers.IsNilpotent T.dpow)
    (F₀ : CrystalHodgeFiltration 𝒟 T) :
    Nonempty (AdmissibleFiltration 𝒟 T F₀) := by
  obtain ⟨m, hm0, hm⟩ := (PaperLib.DividedPowers.isNilpotent_iff T.dpow).mp hpd
  have hI : T.I ^ m = ⊥ := le_bot_iff.mp ((ideal_pow_le_filtration T.dpow m).trans hm.le)
  exact exists_admissibleFiltration T (Nat.pos_of_ne_zero hm0) hI F₀

/-- Existence of admissible Hodge filtration lifts over any first-order PD thickening. -/
theorem exists_admissibleFiltration_of_isFirstOrder {𝒟 : PDCrystal.{u, v, w} hJ S₀}
    (T : FixedBasePDThickening.{u, v, w} hJ S₀) (h1 : T.I ^ 2 = ⊥)
    (F₀ : CrystalHodgeFiltration 𝒟 T) :
    Nonempty (AdmissibleFiltration 𝒟 T F₀) :=
  exists_admissibleFiltration (n := 2) T (by decide) h1 F₀

end HodgeFiltration

/-! ### 3. Ordinary Hodge Filtration and `μ_{p^n}` Cotangent Identification -/

section OrdinaryHodge

variable {A : Type u} [CommRing A] {J : Ideal A} (hJ : DividedPowers J)
  (S₀ : Type w) [CommRing S₀] [Algebra A S₀]

/-- Explicit `S₀`-linear identification
`(ordinaryCrystal hJ S₀ d c).baseEval T ≃ₗ[S₀] ((Fin d → S₀) × (Fin c → S₀))`. -/
def ordinaryBaseEvalEquiv (d c : ℕ) (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).baseEval T ≃ₗ[S₀]
      ((Fin d → S₀) × (Fin c → S₀)) := by
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  let f : (Fin d → T.S) × (Fin c → T.S) →ₛₗ[T.q.toRingHom] ((Fin d → S₀) × (Fin c → S₀)) :=
    { toFun := fun x ↦ (fun i ↦ T.q (x.1 i), fun j ↦ T.q (x.2 j))
      map_add' := fun x y ↦ Prod.ext (funext fun i ↦ map_add T.q (x.1 i) (y.1 i))
        (funext fun j ↦ map_add T.q (x.2 j) (y.2 j))
      map_smul' := fun r x ↦ Prod.ext (funext fun i ↦ map_mul T.q r (x.1 i))
        (funext fun j ↦ map_mul T.q r (x.2 j)) }
  have hf : IsBaseChangeAlong T.q.toRingHom f := by
    rw [isBaseChangeAlong_def]
    let _ : Module T.S ((Fin d → S₀) × (Fin c → S₀)) :=
      Module.compHom ((Fin d → S₀) × (Fin c → S₀)) T.q.toRingHom
    have _ : IsScalarTower T.S S₀ ((Fin d → S₀) × (Fin c → S₀)) := ⟨fun r s x ↦
      Prod.ext (funext fun i ↦ mul_assoc (T.q r) s (x.1 i))
        (funext fun j ↦ mul_assoc (T.q r) s (x.2 j))⟩
    refine IsBaseChange.of_lift_unique _ (fun Q _ mQ₁ mQ₂ _ g ↦ ?_)
    let g' : ((Fin d → S₀) × (Fin c → S₀)) →ₗ[S₀] Q :=
      { toFun := fun x ↦
          (∑ i : Fin d, x.1 i • g (Pi.single i (1 : T.S), 0)) +
          (∑ j : Fin c, x.2 j • g (0, Pi.single j (1 : T.S)))
        map_add' := fun x y ↦ by
          simp only [Prod.fst_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.snd_add]
          abel
        map_smul' := fun s x ↦ by
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum,
            mul_smul, Prod.smul_snd, RingHom.id_apply] }
    refine ⟨g', ?_, ?_⟩
    · apply LinearMap.ext; intro ⟨x₁, x₂⟩
      have hx₁ : x₁ = ∑ i : Fin d, x₁ i • Pi.single i (1 : T.S) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      have hx₂ : x₂ = ∑ j : Fin c, x₂ j • Pi.single j (1 : T.S) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hdecomp : (x₁, x₂) =
          (∑ i : Fin d, x₁ i • (Pi.single i (1 : T.S), (0 : Fin c → T.S))) +
          (∑ j : Fin c, x₂ j • ((0 : Fin d → T.S), Pi.single j (1 : T.S))) := by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
            add_zero]
          exact hx₁
        · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
            zero_add]
          exact hx₂
      conv_rhs => rw [hdecomp, map_add, map_sum, map_sum]
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.coe_mk,
        AddHom.coe_mk, g']
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · change T.q (x₁ i) • g (Pi.single i 1, 0) = g (x₁ i • (Pi.single i 1, 0))
        have hs : algebraMap T.S S₀ (x₁ i) = T.q (x₁ i) := rfl
        rw [← hs, algebraMap_smul]
        exact (g.map_smul (x₁ i) (Pi.single i 1, 0)).symm
      · change T.q (x₂ i) • g (0, Pi.single i 1) = g (x₂ i • (0, Pi.single i 1))
        have hs : algebraMap T.S S₀ (x₂ i) = T.q (x₂ i) := rfl
        rw [← hs, algebraMap_smul]
        exact (g.map_smul (x₂ i) (0, Pi.single i 1)).symm
    · intro h' hh'
      apply LinearMap.ext; intro ⟨y₁, y₂⟩
      have hdecomp : (y₁, y₂) =
          (∑ i : Fin d, y₁ i • (Pi.single i (1 : S₀), (0 : Fin c → S₀))) +
          (∑ j : Fin c, y₂ j • ((0 : Fin d → S₀), Pi.single j (1 : S₀))) := by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
            add_zero]
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
            zero_add]
          ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp, map_add, map_sum, map_sum]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, g']
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · rw [map_smul]
        have hs1 : (Pi.single i (1 : S₀), (0 : Fin c → S₀)) =
            f (Pi.single i (1 : T.S), 0) := by
          apply Prod.ext
          · ext k
            change (Pi.single i (1 : S₀) : Fin d → S₀) k =
              T.q ((Pi.single i (1 : T.S) : Fin d → T.S) k)
            by_cases hk : k = i
            · subst hk; simp
            · simp [hk]
          · ext k
            change (0 : S₀) = T.q 0
            simp
        rw [hs1]
        exact congrArg (y₁ i • ·) (LinearMap.congr_fun hh' (Pi.single i 1, 0))
      · rw [map_smul]
        have hs2 : ((0 : Fin d → S₀), Pi.single i (1 : S₀)) =
            f (0, Pi.single i (1 : T.S)) := by
          apply Prod.ext
          · ext k
            change (0 : S₀) = T.q 0
            simp
          · ext k
            change (Pi.single i (1 : S₀) : Fin c → S₀) k =
              T.q ((Pi.single i (1 : T.S) : Fin c → T.S) k)
            by_cases hk : k = i
            · subst hk; simp
            · simp [hk]
        rw [hs2]
        exact congrArg (y₂ i • ·) (LinearMap.congr_fun hh' (0, Pi.single i 1))
  let e₀ : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T ≃ₗ[T.S]
      ((Fin d → T.S) × (Fin c → T.S)) :=
    PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T
  have hf' : IsBaseChangeAlong T.q.toRingHom (f.comp e₀.toLinearMap) := hf.comp_equiv e₀
  exact ((PDCrystal.ordinaryCrystal hJ S₀ d c).isBaseChangeAlong_baseEvalMap T).equiv.symm.trans
    hf'.equiv

@[simp]
theorem ordinaryBaseEvalEquiv_baseEvalMap (d c : ℕ)
    (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    (x : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).eval T) :
    ordinaryBaseEvalEquiv hJ S₀ d c T
        ((PDCrystal.ordinaryCrystal hJ S₀ d c).baseEvalMap T x) =
      (fun i ↦ T.q ((PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).1 i),
       fun j ↦ T.q ((PDCrystal.ordinaryCrystalEvalEquiv hJ S₀ d c T x).2 j)) := by
  let _ : Algebra T.S S₀ := T.q.toRingHom.toAlgebra
  dsimp only [ordinaryBaseEvalEquiv]
  simp only [LinearEquiv.trans_apply]
  have hsym : ((PDCrystal.ordinaryCrystal hJ S₀ d c).isBaseChangeAlong_baseEvalMap
      T).equiv.symm ((PDCrystal.ordinaryCrystal hJ S₀ d c).baseEvalMap T x) =
      (1 : S₀) ⊗ₜ[T.S] x := by
    apply ((PDCrystal.ordinaryCrystal hJ S₀ d c).isBaseChangeAlong_baseEvalMap T).equiv.injective
    rw [LinearEquiv.apply_symm_apply, IsBaseChangeAlong.equiv_tmul, one_smul,
      PDCrystal.baseEvalMap_apply]
  rw [hsym, IsBaseChangeAlong.equiv_tmul, one_smul]
  rfl

/-- Canonical Hodge filtration `Fil¹ = {0} × S₀^c` on `ordinaryCrystal hJ S₀ d c` with
multiplicative Lie quotient `S₀^d`. -/
def ordinaryHodgeFiltration (d c : ℕ) (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    CrystalHodgeFiltration (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c) T :=
  let e := ordinaryBaseEvalEquiv hJ S₀ d c T
  let F₀ : Submodule S₀ ((Fin d → S₀) × (Fin c → S₀)) :=
    (⊥ : Submodule S₀ (Fin d → S₀)).prod (⊤ : Submodule S₀ (Fin c → S₀))
  let C₀ : Submodule S₀ ((Fin d → S₀) × (Fin c → S₀)) :=
    (⊤ : Submodule S₀ (Fin d → S₀)).prod (⊥ : Submodule S₀ (Fin c → S₀))
  have hcompl : IsCompl F₀ C₀ := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · ext ⟨x, y⟩
      simp only [F₀, C₀, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_bot,
        Submodule.mem_top, and_true, true_and]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · exact Prod.mk_eq_zero.mp
    · rw [eq_top_iff]; rintro ⟨x, y⟩ _
      have hxy : (x, y) = (0, y) + (x, 0) := by simp
      rw [hxy]
      exact Submodule.add_mem_sup ⟨rfl, trivial⟩ ⟨trivial, rfl⟩
  { fil := F₀.comap e.toLinearMap
    isDirectSummand := ⟨C₀.comap e.toLinearMap, isCompl_comap_equiv e hcompl⟩ }

@[simp]
theorem mem_ordinaryHodgeFiltration_iff (d c : ℕ)
    (T : FixedBasePDThickening.{u, v, w} hJ S₀)
    (z : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).baseEval T) :
    z ∈ (ordinaryHodgeFiltration hJ S₀ d c T).fil ↔
      (ordinaryBaseEvalEquiv hJ S₀ d c T z).1 = 0 := by
  dsimp [ordinaryHodgeFiltration]
  simp [Submodule.mem_prod]

/-- Quotient identification `(𝒟_ord(d, c).baseEval T) ⧸ Fil¹ ≃ₗ[S₀] (Fin d → S₀)` recovering
the Lie algebra of the multiplicative component. -/
def ordinaryHodgeFiltrationQuotEquiv (d c : ℕ) (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    ((PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).baseEval T ⧸
      (ordinaryHodgeFiltration hJ S₀ d c T).fil) ≃ₗ[S₀] (Fin d → S₀) := by
  let e := ordinaryBaseEvalEquiv hJ S₀ d c T
  let π : (PDCrystal.ordinaryCrystal.{u, v, w} hJ S₀ d c).baseEval T →ₗ[S₀] (Fin d → S₀) :=
    (LinearMap.fst S₀ (Fin d → S₀) (Fin c → S₀)).comp e.toLinearMap
  have hker : LinearMap.ker π = (ordinaryHodgeFiltration hJ S₀ d c T).fil := by
    ext z
    rw [LinearMap.mem_ker, mem_ordinaryHodgeFiltration_iff]
    rfl
  have hsurj : Function.Surjective π := fun x ↦ ⟨e.symm (x, 0), by simp [π]⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hsurj)

/-- Explicit cotangent-space derivation `MonoidAlgebra R (Multiplicative (ZMod m)) → R / (m)`
sending `[a] ↦ (a.val : R) mod m`. -/
private def diagLogDerivation (R : Type u) [CommRing R] (m : ℕ) [NeZero m] :
    Derivation R (MonoidAlgebra R (Multiplicative (ZMod m)))
      (TauCeti.Bialgebra.CounitAlgebra R (MonoidAlgebra R (Multiplicative (ZMod m)))
        (R ⧸ Ideal.span {(m : R)})) :=
  let B := R ⧸ Ideal.span {(m : R)}
  let toB : MonoidAlgebra R (Multiplicative (ZMod m)) →ₗ[R] B :=
    (Finsupp.linearCombination R fun g : Multiplicative (ZMod m) ↦
      Ideal.Quotient.mk (Ideal.span {(m : R)}) (g.toAdd.val : R)).comp
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have htoB : ∀ (k : Multiplicative (ZMod m)) (c : R),
      toB (MonoidAlgebra.single k c) =
        Ideal.Quotient.mk (Ideal.span {(m : R)}) (c * (k.toAdd.val : R)) := by
    intro k c
    change Finsupp.linearCombination R _
      ((MonoidAlgebra.coeffLinearEquiv R) (MonoidAlgebra.single k c)) = _
    have hc : (MonoidAlgebra.coeffLinearEquiv R) (MonoidAlgebra.single k c) =
        Finsupp.single k c := by
      ext a; simp [MonoidAlgebra.coeff_single]
    rw [hc, Finsupp.linearCombination_single]
    change algebraMap R B c * Ideal.Quotient.mk (Ideal.span {(m : R)}) (k.toAdd.val : R) = _
    change Ideal.Quotient.mk (Ideal.span {(m : R)}) c *
      Ideal.Quotient.mk (Ideal.span {(m : R)}) (k.toAdd.val : R) = _
    rw [← map_mul]
  { toLinearMap :=
      (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R _ B).symm.toLinearMap.comp toB
    map_one_eq_zero' := by
      rw [LinearMap.comp_apply, MonoidAlgebra.one_def, htoB]
      simp
      rfl
    leibniz' := fun x y ↦ by
      apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R _ B).injective
      rw [map_add, TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul,
        TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul]
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply]
      change toB (x * y) =
        Ideal.Quotient.mk (Ideal.span {(m : R)}) (Coalgebra.counit (R := R) x) * toB y +
        Ideal.Quotient.mk (Ideal.span {(m : R)}) (Coalgebra.counit (R := R) y) * toB x
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp [map_zero]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [add_mul, map_add, hx₁, hx₂, map_add, map_add, map_add]; ring
      | single g r =>
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp [map_zero]
        | add y₁ y₂ hy₁ hy₂ =>
          rw [mul_add, map_add, hy₁, hy₂, map_add, map_add, map_add]; ring
        | single h s =>
          rw [MonoidAlgebra.single_mul_single, htoB, htoB, htoB]
          have hval : ((g * h).toAdd.val : B) = (g.toAdd.val : B) + (h.toAdd.val : B) := by
            have hnat : (g.toAdd + h.toAdd).val + m * ((g.toAdd.val + h.toAdd.val) / m) =
                g.toAdd.val + h.toAdd.val := by
              rw [ZMod.val_add, Nat.mod_add_div]
            have hcast : ((g.toAdd + h.toAdd).val : B) +
                (m : B) * (((g.toAdd.val + h.toAdd.val) / m : ℕ) : B) =
                (g.toAdd.val : B) + (h.toAdd.val : B) := by
              simpa using congrArg (Nat.cast (R := B)) hnat
            have hm0 : (m : B) = 0 := by
              change Ideal.Quotient.mk (Ideal.span {(m : R)}) (m : R) = 0
              exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            rw [hm0, zero_mul, add_zero] at hcast
            exact hcast
          have hcg : Coalgebra.counit (R := R) (MonoidAlgebra.single g r) = r := by
            simp [MonoidAlgebra.counit_single]
          have hch : Coalgebra.counit (R := R) (MonoidAlgebra.single h s) = s := by
            simp [MonoidAlgebra.counit_single]
          rw [hcg, hch]
          simp only [map_mul]
          change Ideal.Quotient.mk _ r * Ideal.Quotient.mk _ s * ((g * h).toAdd.val : B) =
            Ideal.Quotient.mk _ r * (Ideal.Quotient.mk _ s * (h.toAdd.val : B)) +
            Ideal.Quotient.mk _ s * (Ideal.Quotient.mk _ r * (g.toAdd.val : B))
          rw [hval]; ring }

/-- Explicit `R`-linear isomorphism `CotangentSpace R (R[ℤ/mℤ]) ≃ₗ[R] R ⧸ (m)` for `m ≥ 1`. -/
def monoidAlgebraZModCotangentEquiv (R : Type u) [CommRing R] (m : ℕ) [NeZero m] :
    TauCeti.Bialgebra.CotangentSpace R (MonoidAlgebra R (Multiplicative (ZMod m))) ≃ₗ[R]
      (R ⧸ Ideal.span {(m : R)}) := by
  let A := MonoidAlgebra R (Multiplicative (ZMod m))
  let B := R ⧸ Ideal.span {(m : R)}
  let fwd : TauCeti.Bialgebra.CotangentSpace R A →ₗ[R] B :=
    (Derivation.cotangentLinearEquiv (R := R) (A := A) (B := B)).symm (diagLogDerivation R m)
  let g₁ : Multiplicative (ZMod m) := Multiplicative.ofAdd (1 : ZMod m)
  let ω₁ : TauCeti.Bialgebra.CotangentSpace R A :=
    TauCeti.Bialgebra.cotangentMap R A (MonoidAlgebra.single g₁ 1)
  have hpow : ∀ (k : ℕ), TauCeti.Bialgebra.cotangentMap R A (MonoidAlgebra.single (g₁ ^ k) 1) =
      k • ω₁ := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, zero_smul]
      exact TauCeti.Bialgebra.cotangentMap_one R A
    | succ k ih =>
      rw [pow_succ, ← one_mul (1 : R), ← MonoidAlgebra.single_mul_single,
        TauCeti.Bialgebra.cotangentMap_mul,
        show Coalgebra.counit (R := R) (MonoidAlgebra.single g₁ (1 : R)) = 1 by simp,
        show Coalgebra.counit (R := R) (MonoidAlgebra.single (g₁ ^ k) (1 : R)) = 1 by simp,
        one_smul, one_smul, ih, succ_nsmul']
  have hmω : (m : R) • ω₁ = 0 := by
    have hgm : g₁ ^ m = 1 := by
      change Multiplicative.ofAdd ((m : ℕ) • (1 : ZMod m)) = Multiplicative.ofAdd 0
      simp [nsmul_eq_mul]
    have h := hpow m
    rw [hgm, ← MonoidAlgebra.one_def, TauCeti.Bialgebra.cotangentMap_one,
      ← Nat.cast_smul_eq_nsmul R m ω₁] at h
    exact h.symm
  let bwd0 : R →ₗ[R] TauCeti.Bialgebra.CotangentSpace R A :=
    LinearMap.toSpanSingleton R _ ω₁
  have hker : Ideal.span {(m : R)} ≤ LinearMap.ker bwd0 := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
    change (m : R) • ω₁ = 0
    exact hmω
  let bwd : B →ₗ[R] TauCeti.Bialgebra.CotangentSpace R A :=
    Submodule.liftQ (Ideal.span {(m : R)}) bwd0 hker
  have hω₁ : fwd ω₁ = 1 := by
    have hε : Coalgebra.counit (R := R) (MonoidAlgebra.single g₁ (1 : R)) = 1 := by
      simp
    have hmem : MonoidAlgebra.single g₁ (1 : R) -
        algebraMap R A (Coalgebra.counit (R := R) (MonoidAlgebra.single g₁ (1 : R))) ∈
        TauCeti.Bialgebra.AugmentationIdeal R A := by
      change Bialgebra.counitAlgHom R A _ = 0
      rw [map_sub, AlgHom.commutes, Bialgebra.counitAlgHom_apply, hε, map_one, sub_self]
    have hev := Derivation.cotangentLinearEquiv_symm_toCotangent (R := R) (A := A) (B := B)
      (diagLogDerivation R m) ⟨_, hmem⟩
    change fwd (TauCeti.Bialgebra.cotangentMap R A (MonoidAlgebra.single g₁ 1)) = 1
    rw [TauCeti.Bialgebra.cotangentMap_apply, hev]
    change TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R A B
      (diagLogDerivation R m (MonoidAlgebra.single g₁ 1 - algebraMap R A _)) = 1
    rw [map_sub, hε, map_one, Derivation.map_one_eq_zero, sub_zero]
    change (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R A B)
      ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R A B).symm
        (Finsupp.linearCombination R (fun g : Multiplicative (ZMod m) ↦
          Ideal.Quotient.mk (Ideal.span {(m : R)}) (g.toAdd.val : R))
          ((MonoidAlgebra.coeffLinearEquiv R) (MonoidAlgebra.single g₁ 1)))) = 1
    rw [AlgEquiv.apply_symm_apply]
    have hc : (MonoidAlgebra.coeffLinearEquiv R) (MonoidAlgebra.single g₁ (1 : R)) =
        Finsupp.single g₁ 1 := by
      ext a; simp [MonoidAlgebra.coeff_single]
    rw [hc, Finsupp.linearCombination_single, one_smul]
    by_cases hm1 : m = 1
    · subst hm1
      rw [show g₁.toAdd = 0 from Subsingleton.elim _ _, ZMod.val_zero, Nat.cast_zero, map_zero]
      symm
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    · have _ : Fact (1 < m) := ⟨Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne m))
        (Ne.symm hm1)⟩
      rw [show g₁.toAdd.val = 1 from ZMod.val_one m, Nat.cast_one, map_one]
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext; intro b
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    change fwd (bwd (Submodule.Quotient.mk r)) = Submodule.Quotient.mk r
    change fwd (r • ω₁) = Submodule.Quotient.mk r
    rw [map_smul, hω₁, Algebra.smul_def, mul_one]
    rfl
  · apply LinearMap.ext; intro w
    obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A w
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single g r =>
      have hsingle : MonoidAlgebra.single g r = r • MonoidAlgebra.single g 1 := by
        rw [MonoidAlgebra.smul_single', mul_one]
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hsingle, map_smul, map_smul, map_smul]
      congr 1
      have hg : g = g₁ ^ g.toAdd.val := by
        change Multiplicative.ofAdd g.toAdd = Multiplicative.ofAdd (g.toAdd.val • (1 : ZMod m))
        simp [nsmul_eq_mul]
      have hbwd1 : bwd (1 : B) = ω₁ := by
        change bwd (Submodule.Quotient.mk (1 : R)) = ω₁
        change (1 : R) • ω₁ = ω₁
        exact one_smul R ω₁
      rw [hg, hpow, map_nsmul, hω₁, map_nsmul, hbwd1]

private def hopfEquivOfIso {R : Type u} [CommRing R]
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (e : H ≅ K) :
    H ≃ₐc[R] K :=
  BialgEquiv.ofBialgHom
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.hom)
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom e.inv)
    (by
      rw [← FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp, e.inv_hom_id,
        FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id])
    (by
      rw [← FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp, e.hom_inv_id,
        FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id])

/-- Canonical `R`-linear identification of the cotangent space of `μ_{p^n}` with `R / p^n R`. -/
def muPInfinityCotangentEquiv (R : Type u) [CommRing R] (p : ℕ) [NeZero p] (n : ℕ) :
    finiteGroupCotangent ((muPInfinity R p).level n) ≃ₗ[R]
      (R ⧸ Ideal.span {((p ^ n : ℕ) : R)}) := by
  let G := zmodCharGroup.{u} p n
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let H₀ := FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G)
  let isoAff : E.functor.obj (Opposite.op H₀) ≅
      (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj ((muPInfinity R p).level n) :=
    DiagonalizableGroup.finiteLocallyFreeGroupSchemeIso R G ≪≫
      eqToIso (FiniteFlatCommGroupScheme.toAffine_obj_fromAffine_obj (R := CommRingCat.of R)
        (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G)).symm ≪≫
      (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).mapIso
        (eqToIso (muPInfinity_level R p n).symm)
  let isoOp : Opposite.op H₀ ≅
      E.inverse.obj ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
        ((muPInfinity R p).level n)) :=
    E.unitIso.app (Opposite.op H₀) ≪≫ E.inverse.mapIso isoAff
  let eHopf : finiteGroupCoordHopf ((muPInfinity R p).level n) ≃ₐc[R] MonoidAlgebra R G :=
    hopfEquivOfIso isoOp.unop
  let uEquiv : G ≃* Multiplicative (ZMod (p ^ n)) :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eULift : MonoidAlgebra R G ≃ₐc[R] MonoidAlgebra R (Multiplicative (ZMod (p ^ n))) :=
    BialgEquiv.ofBialgHom
      (MonoidAlgebra.mapDomainBialgHom R uEquiv.toMonoidHom)
      (MonoidAlgebra.mapDomainBialgHom R uEquiv.symm.toMonoidHom)
      (by
        rw [← MonoidAlgebra.mapDomainBialgHom_comp]
        have hid : uEquiv.toMonoidHom.comp uEquiv.symm.toMonoidHom =
            MonoidHom.id (Multiplicative (ZMod (p ^ n))) := by
          ext; rfl
        rw [hid, MonoidAlgebra.mapDomainBialgHom_id])
      (by
        rw [← MonoidAlgebra.mapDomainBialgHom_comp]
        have hid : uEquiv.symm.toMonoidHom.comp uEquiv.toMonoidHom = MonoidHom.id G := by
          ext; rfl
        rw [hid, MonoidAlgebra.mapDomainBialgHom_id])
  let eAll := eHopf.trans eULift
  let eCot : finiteGroupCotangent ((muPInfinity R p).level n) ≃ₗ[R]
      TauCeti.Bialgebra.CotangentSpace R (MonoidAlgebra R (Multiplicative (ZMod (p ^ n)))) :=
    LinearEquiv.ofLinearMap
      (TauCeti.Bialgebra.cotangentSpaceMap eAll.toBialgHom)
      (TauCeti.Bialgebra.cotangentSpaceMap eAll.symm.toBialgHom)
      (by
        apply LinearMap.ext; intro x
        obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective _ _ x
        simp [TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap])
      (by
        apply LinearMap.ext; intro x
        obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective _ _ x
        simp [TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap])
  exact eCot.trans (monoidAlgebraZModCotangentEquiv R (p ^ n))

/-- Over any ring `R` killed by `p^n`, the cotangent space `ω_{μ_{p^n}}` is canonically free of
rank `1`. -/
def muPInfinityCotangentEquivOfPowEqZero (R : Type u) [CommRing R] (p : ℕ) [NeZero p]
    (n : ℕ) (hpn : ((p ^ n : ℕ) : R) = 0) :
    finiteGroupCotangent ((muPInfinity R p).level n) ≃ₗ[R] R :=
  let eI : (R ⧸ Ideal.span {((p ^ n : ℕ) : R)}) ≃ₗ[R] R :=
    Submodule.quotEquivOfEqBot _ (by rw [hpn, Ideal.span_singleton_zero])
  (muPInfinityCotangentEquiv R p n).trans eI

/-- Canonical fixed-base first-order PD thickening `DualNumber R ↠ R` over
`(R, ⊥, dividedPowersBot R)`. -/
@[expose]
def dualNumberFixedBasePDThickening (R : Type u) [CommRing R] :
    FixedBasePDThickening.{u, u, u} (dividedPowersBot R) R where
  S := DualNumber R
  q := TrivSqZeroExt.fstHom R R R
  q_surjective := fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩
  I := TrivSqZeroExt.kerIdeal R R
  ker_q := rfl
  dpow := dualNumberDividedPowers R
  base_compat := by
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨by simp, fun n hn a ha ↦ ?_⟩
    rw [Ideal.mem_bot.mp ha, map_zero, (dividedPowersBot R).dpow_eval_zero hn,
      (dualNumberDividedPowers R).dpow_eval_zero hn, map_zero]
  nilpotent := ⟨2, TrivSqZeroExt.kerIdeal_sq R R⟩

@[simp]
theorem dualNumberFixedBasePDThickening_I (R : Type u) [CommRing R] :
    (dualNumberFixedBasePDThickening R).I = TrivSqZeroExt.kerIdeal R R := by
  dsimp [dualNumberFixedBasePDThickening]

theorem isFirstOrder_dualNumberFixedBasePDThickening (R : Type u) [CommRing R] :
    (dualNumberFixedBasePDThickening R).I ^ 2 = ⊥ := by
  dsimp [dualNumberFixedBasePDThickening]
  exact TrivSqZeroExt.kerIdeal_sq R R

/-- Non-vacuity witness for Hodge filtrations and ordinary Hodge–Tate ranks over `ℤ/pℤ`:
both the admissible lift over `dualNumberFixedBasePDThickening (ZMod p)` and the rank-`1` vs
rank-`0` cotangent/Lie split between `μ_{p^n}` and `ℚ_p/ℤ_p` hold unconditionally. -/
theorem ordinary_hodgetate_witness (p : ℕ) [Fact p.Prime] :
    Nonempty (AdmissibleFiltration
      (PDCrystal.ordinaryCrystal (dividedPowersBot (ZMod p)) (ZMod p) 1 1)
      (dualNumberFixedBasePDThickening (ZMod p))
      (ordinaryHodgeFiltration (dividedPowersBot (ZMod p)) (ZMod p) 1 1
        (dualNumberFixedBasePDThickening (ZMod p)))) ∧
    Nontrivial (finiteGroupCotangent ((muPInfinity (ZMod p) p).level 1)) ∧
    Subsingleton (finiteGroupCotangent ((qpZp (ZMod p) p).level 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact exists_admissibleFiltration_of_isFirstOrder
      (dualNumberFixedBasePDThickening (ZMod p))
      (isFirstOrder_dualNumberFixedBasePDThickening (ZMod p)) _
  · let e := muPInfinityCotangentEquivOfPowEqZero (ZMod p) p 1 (by simp)
    exact e.symm.injective.nontrivial
  · exact subsingleton_finiteGroupCotangent_qpZp (ZMod p) p 1

end OrdinaryHodge

end MessingCrystal
