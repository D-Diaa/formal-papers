module

public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.ExactLogThickening.Exactification
public import PaperLib.AlgebraicGeometry.LogGeometry.KatoFan
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal

/-!
# Unit Lifting, Strict Logarithmic Morphisms, and Logarithmic Divided-Power Thickenings

This module develops unit-lifting along radical and divided-power thickenings, strict morphisms
of Kato logarithmic rings, automatic exactness and characteristic-monoid invariance along radical
thickenings, and the objects and morphisms of the logarithmic crystalline site
`PaperLib.DividedPowers.IsLogDPThickening` and `PaperLib.DividedPowers.LogDPThickeningHom`.

## Main declarations

- `PaperLib.RingHom.unitsMap_surjective_of_ker_le_jacobson`,
  `PaperLib.RingHom.oneAddKerSubgroup`, `PaperLib.RingHom.oneAddKerSubgroup_def`,
  `PaperLib.RingHom.mem_oneAddKerSubgroup_iff`,
  `PaperLib.RingHom.ker_unitsMap_eq_oneAddKerSubgroup`,
  `PaperLib.RingHom.ker_le_jacobson_of_pow_eq_bot`,
  `PaperLib.RingHom.ker_le_jacobson_of_dividedPowers_nsmul_eq_zero`: unit-group surjectivity,
  kernel identification `1 + ker(q)`, and nilpotence/divided-power Jacobson bridges.
- `PaperLib.MonoidHom.logifyMap`, `PaperLib.MonoidHom.strictLogMap`,
  `PaperLib.MonoidHom.IsStrictLogMorphism`,
  `PaperLib.MonoidHom.isStrictLogMorphism_iff_bijective_strictLogMap`,
  `PaperLib.MonoidHom.isStrictLogMorphism_iff_surjective_and_eq_iff`,
  `PaperLib.MonoidHom.IsStrictLogMorphism.surjective`,
  `PaperLib.MonoidHom.IsStrictLogMorphism.eq_iff_exists_ker_unit`,
  `PaperLib.MonoidHom.IsStrictLogMorphism.isExactHom`,
  `PaperLib.MonoidHom.IsStrictLogMorphism.characteristicEquiv`,
  `PaperLib.MonoidHom.isStrictLogMorphism_iff_isExactHom_and_surjective_characteristic`: strict
  logarithmic morphisms and their radical-thickening characterization, automatic exactness,
  characteristic monoid isomorphism, and integral converse criterion.
- `PaperLib.DividedPowers.IsLogDPThickening`,
  `PaperLib.DividedPowers.IsLogDPThickening.isSubDPIdeal_ker`,
  `PaperLib.DividedPowers.IsLogDPThickening.kerDividedPowers`,
  `PaperLib.DividedPowers.IsLogDPThickening.isExactHom`,
  `PaperLib.DividedPowers.IsLogDPThickening.characteristicEquiv`,
  `PaperLib.DividedPowers.LogDPThickeningHom`, `PaperLib.DividedPowers.LogDPThickeningHom.id`,
  `PaperLib.DividedPowers.LogDPThickeningHom.comp`: exact logarithmic divided-power thickenings
  and their morphisms.
-/

public section

namespace PaperLib

namespace RingHom
open _root_.RingHom
section UnitLifting
variable {C B : Type*} [CommRing C] [CommRing B]
/-- **Surjectivity on unit groups**: if `q : C →+* B` is surjective with
`RingHom.ker q ≤ Ideal.jacobson ⊥`, then `Units.map q.toMonoidHom : Cˣ →* Bˣ` is surjective. -/
theorem unitsMap_surjective_of_ker_le_jacobson {q : C →+* B} (hq : Function.Surjective q)
    (hker : RingHom.ker q ≤ Ideal.jacobson ⊥) : Function.Surjective (Units.map q.toMonoidHom) :=
  have := (RingHom.isLocalHom_iff_ker_le_jacobson hq).mpr (Ideal.jacobson_bot (R := C) ▸ hker)
  fun b ↦ let ⟨c, hc⟩ := hq b
    ⟨((isUnit_map_iff q c).mp (hc ▸ b.isUnit)).unit, Units.ext (by simpa using hc)⟩

/-- The subgroup `1 + ker(q) = { u : Cˣ | (u : C) - 1 ∈ RingHom.ker q } ≤ Cˣ`. -/
def oneAddKerSubgroup (q : C →+* B) : Subgroup Cˣ :=
  (MonoidHom.ker (Units.map q.toMonoidHom)).copy { u : Cˣ | (u : C) - 1 ∈ RingHom.ker q } <| by
    ext u; simp [MonoidHom.mem_ker, Units.ext_iff, RingHom.mem_ker, sub_eq_zero]

/-- Definitional carrier description of `PaperLib.RingHom.oneAddKerSubgroup`. -/
theorem oneAddKerSubgroup_def (q : C →+* B) :
    (oneAddKerSubgroup q : Set Cˣ) = { u : Cˣ | (u : C) - 1 ∈ RingHom.ker q } := by rfl

/-- A unit `u : Cˣ` lies in `oneAddKerSubgroup q` iff `(u : C) - 1 ∈ RingHom.ker q`. -/
@[simp, grind =] theorem mem_oneAddKerSubgroup_iff {q : C →+* B} {u : Cˣ} :
    u ∈ oneAddKerSubgroup q ↔ (u : C) - 1 ∈ RingHom.ker q := by rfl

/-- The kernel of `Units.map q.toMonoidHom : Cˣ →* Bˣ` equals `oneAddKerSubgroup q`. -/
theorem ker_unitsMap_eq_oneAddKerSubgroup (q : C →+* B) :
    MonoidHom.ker (Units.map q.toMonoidHom) = oneAddKerSubgroup q := (Subgroup.copy_eq _ _ _).symm

/-- If `RingHom.ker q ≤ K` and `K ^ N = ⊥`, then `RingHom.ker q ≤ Ideal.jacobson ⊥`. -/
theorem ker_le_jacobson_of_pow_eq_bot {q : C →+* B} {K : Ideal C} (hker : RingHom.ker q ≤ K)
    {N : ℕ} (hpow : K ^ N = ⊥) : RingHom.ker q ≤ Ideal.jacobson ⊥ :=
  fun _ hx ↦ Ideal.radical_le_jacobson
    (Ideal.mem_radical_iff.mpr ⟨N, Ideal.mem_bot.mpr
      (Ideal.mem_bot.mp (hpow ▸ Ideal.pow_mem_pow (hker hx) N))⟩)

/-- **Divided-power torsion nilpotence bridge**: if `RingHom.ker q ≤ K` for a divided-power ideal
`(K, hK)` killed by `n ≠ 0`, then `RingHom.ker q ≤ Ideal.jacobson ⊥`. -/
theorem ker_le_jacobson_of_dividedPowers_nsmul_eq_zero {q : C →+* B} {K : Ideal C}
    (hK : DividedPowers K) (hker : RingHom.ker q ≤ K) {n : ℕ} (hn : n ≠ 0)
    (htors : ∀ y ∈ K, n • y = 0) : RingHom.ker q ≤ Ideal.jacobson ⊥ :=
  fun _ hx ↦ Ideal.radical_le_jacobson
    (Ideal.mem_radical_iff.mpr
      ⟨n, Ideal.mem_bot.mpr (hK.nilpotent_of_mem_dpIdeal hn (fun hy ↦ htors _ hy) (hker hx))⟩)
end UnitLifting
end RingHom

namespace MonoidHom
open _root_.MonoidHom
section StrictLogMorphism
variable {M N C B : Type*} [CommMonoid M] [CommMonoid N] [CommSemiring C] [CommSemiring B]
  {α_C : M →* C} {β : N →* B} {q : C →+* B} {u : M →* N}
/-- Functorial logification homomorphism `(q ∘ α_C)^a →* β^a` induced by `(q, u)`. -/
noncomputable def logifyMap (hq : β.comp u = (q : C →* B).comp α_C) :
    ((q : C →* B).comp α_C).Logification →* β.Logification :=
  ((((q : C →* B).comp α_C).logifyLiftEquiv (isLogStructure_logify β)).symm
    ⟨β.toLogification.comp u, by rw [← MonoidHom.comp_assoc, logify_comp_toLogification, hq]⟩).1

/-- Evaluating `logifyMap hq` along `(q ∘ α_C).toLogification` recovers `β.toLogification ∘ u`. -/
@[simp, grind =] theorem logifyMap_toLogification (hq : β.comp u = (q : C →* B).comp α_C)
    (m : M) : logifyMap hq (((q : C →* B).comp α_C).toLogification m) = β.toLogification (u m) :=
  ((q : C →* B).comp α_C).logifyLiftEquiv_symm_toLogification (isLogStructure_logify β) _ m

/-- Evaluating `logifyMap hq` along `(q ∘ α_C).unitsToLogification` recovers
`β.unitsToLogification`. -/
@[simp, grind =] theorem logifyMap_unitsToLogification (hq : β.comp u = (q : C →* B).comp α_C)
    (b : Bˣ) : logifyMap hq (((q : C →* B).comp α_C).unitsToLogification b) =
      β.unitsToLogification b := by
  change ((((q : C →* B).comp α_C).logifyLiftEquiv (isLogStructure_logify β)).symm _).1
    (((q : C →* B).comp α_C).unitsToLogification b) = β.unitsToLogification b
  rw [((q : C →* B).comp α_C).logifyLiftEquiv_symm_unitsToLogification]
  exact (isLogStructure_logify β).injOn_isUnit
    (by rw [IsLogStructure.map_unitsEquiv_symm]; exact b.isUnit)
    (by rw [logify_unitsToLogification]; exact b.isUnit)
    (by rw [IsLogStructure.map_unitsEquiv_symm, logify_unitsToLogification])

/-- Induced homomorphism `(q ∘ α_C)^a →* N` into a Kato logarithmic target `(B, N, β)`. -/
noncomputable def strictLogMap (hβ : β.IsLogStructure) (hq : β.comp u = (q : C →* B).comp α_C) :
    ((q : C →* B).comp α_C).Logification →* N :=
  ((((q : C →* B).comp α_C).logifyLiftEquiv hβ).symm ⟨u, hq⟩).1

/-- Evaluating `strictLogMap hβ hq` along `(q ∘ α_C).toLogification` recovers `u m`. -/
@[simp, grind =] theorem strictLogMap_toLogification (hβ : β.IsLogStructure)
    (hq : β.comp u = (q : C →* B).comp α_C) (m : M) :
    strictLogMap hβ hq (((q : C →* B).comp α_C).toLogification m) = u m :=
  ((q : C →* B).comp α_C).logifyLiftEquiv_symm_toLogification hβ ⟨u, hq⟩ m

/-- Evaluating `strictLogMap hβ hq` along `(q ∘ α_C).unitsToLogification` recovers
`(hβ.unitsEquiv.symm b : N)`. -/
@[simp, grind =] theorem strictLogMap_unitsToLogification (hβ : β.IsLogStructure)
    (hq : β.comp u = (q : C →* B).comp α_C) (b : Bˣ) :
    strictLogMap hβ hq (((q : C →* B).comp α_C).unitsToLogification b) =
      (hβ.unitsEquiv.symm b : N) :=
  ((q : C →* B).comp α_C).logifyLiftEquiv_symm_unitsToLogification hβ ⟨u, hq⟩ b

/-- A morphism `(q, u) : (C, M, α_C) → (B, N, β)` of pre-logarithmic or logarithmic rings is
*strict* if `β ∘ u = q ∘ α_C` and `logifyMap : (q ∘ α_C)^a →* β^a` is bijective. -/
@[expose] def IsStrictLogMorphism (α_C : M →* C) (β : N →* B) (q : C →+* B) (u : M →* N) :
    Prop :=
  ∃ hq : β.comp u = (q : C →* B).comp α_C, Function.Bijective (logifyMap hq)

/-- Unfolding characterization of `PaperLib.MonoidHom.IsStrictLogMorphism`. -/
@[grind =] theorem isStrictLogMorphism_iff : IsStrictLogMorphism α_C β q u ↔
    ∃ hq : β.comp u = (q : C →* B).comp α_C, Function.Bijective (logifyMap hq) := by rfl

/-- Square commutativity `β.comp u = (q : C →* B).comp α_C` of a strict logarithmic morphism. -/
theorem IsStrictLogMorphism.comp_eq (h : IsStrictLogMorphism α_C β q u) :
    β.comp u = (q : C →* B).comp α_C := h.1

/-- When `(B, N, β)` is a Kato logarithmic ring, `(q, u)` is strict iff `strictLogMap` is
bijective. -/
theorem isStrictLogMorphism_iff_bijective_strictLogMap (hβ : β.IsLogStructure) :
    IsStrictLogMorphism α_C β q u ↔
      ∃ hq : β.comp u = (q : C →* B).comp α_C, Function.Bijective (strictLogMap hβ hq) := by
  let invHom : β.Logification →* N := ((β.logifyLiftEquiv hβ).symm ⟨MonoidHom.id N, rfl⟩).1
  have hleft : ∀ n : N, invHom (β.toLogification n) = n :=
    β.logifyLiftEquiv_symm_toLogification hβ ⟨MonoidHom.id N, rfl⟩
  have hright : ∀ y : β.Logification, β.toLogification (invHom y) = y := fun y ↦
    DFunLike.congr_fun (Logification.hom_ext
      (MonoidHom.ext fun n ↦ show β.toLogification (invHom (β.toLogification n)) =
        β.toLogification n by rw [hleft])
      (MonoidHom.ext fun b ↦ by
        change β.toLogification (invHom (β.unitsToLogification b)) = β.unitsToLogification b
        rw [show invHom (β.unitsToLogification b) = (hβ.unitsEquiv.symm b : N) from
          β.logifyLiftEquiv_symm_unitsToLogification hβ ⟨MonoidHom.id N, rfl⟩ b]
        exact β.toLogification_eq_unitsToLogification_of_eq (hβ.map_unitsEquiv_symm b)) :
      β.toLogification.comp invHom = MonoidHom.id _) y
  refine exists_congr fun hq ↦ ?_
  have hcomp : ∀ z, logifyMap hq z = β.toLogification (strictLogMap hβ hq z) := fun z ↦
    (DFunLike.congr_fun (Logification.hom_ext
      (MonoidHom.ext fun m ↦ by
        simp only [MonoidHom.comp_apply, strictLogMap_toLogification, logifyMap_toLogification])
      (MonoidHom.ext fun b ↦ by
        simp only [MonoidHom.comp_apply, strictLogMap_unitsToLogification,
          logifyMap_unitsToLogification]
        exact β.toLogification_eq_unitsToLogification_of_eq (hβ.map_unitsEquiv_symm b)) :
      β.toLogification.comp (strictLogMap hβ hq) = logifyMap hq) z).symm
  refine ⟨fun h ↦ ⟨fun x y hxy ↦ h.1 (by rw [hcomp, hcomp, hxy]), fun n ↦ ?_⟩,
    fun h ↦ ⟨fun x y hxy ↦
      h.1 (by rw [← hleft (strictLogMap hβ hq x), ← hcomp, hxy, hcomp, hleft]), fun y ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := h.2 (β.toLogification n)
    exact ⟨z, by rw [← hleft (strictLogMap hβ hq z), ← hcomp, hz, hleft]⟩
  · obtain ⟨z, hz⟩ := h.2 (invHom y); exact ⟨z, by rw [hcomp, hz, hright]⟩
end StrictLogMorphism

section RadicalThickeningStrictness
variable {M N : Type*} [CommMonoid M] [CommMonoid N] {C B : Type*} [CommRing C] [CommRing B]
  {α_C : M →* C} {β : N →* B} {q : C →+* B} {u : M →* N}
private lemma grothendieck_exists_eq_div_of (x : Algebra.GrothendieckGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckGroup.of a / Algebra.GrothendieckGroup.of b := by
  obtain ⟨⟨a, s⟩, h⟩ := (Localization.monoidOf (⊤ : Submonoid M)).surj x
  exact ⟨a, s, by
    change x = (Localization.monoidOf (⊤ : Submonoid M)) a /
      (Localization.monoidOf (⊤ : Submonoid M)) s; rw [← h, mul_div_cancel_right]⟩

private lemma map_eq_one_of_sub_one_mem_ker {c : C} (h : c - 1 ∈ RingHom.ker q) : q c = 1 := by
  rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h

private noncomputable def kerUnitCon (hα : α_C.IsLogStructure) (q : C →+* B) : Con M where
  r m₁ m₂ := ∃ v : Cˣ, (v : C) - 1 ∈ RingHom.ker q ∧ m₂ = (hα.unitsEquiv.symm v : M) * m₁
  iseqv :=
    { refl _ := ⟨1, by simp, by simp⟩
      symm := by
        rintro m₁ m₂ ⟨v, hv, rfl⟩
        refine ⟨v⁻¹, (RingHom.oneAddKerSubgroup q).inv_mem
          (RingHom.mem_oneAddKerSubgroup_iff.mpr hv), ?_⟩
        rw [map_inv, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      trans := by
        rintro m₁ m₂ m₃ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
        refine ⟨v₂ * v₁, (RingHom.oneAddKerSubgroup q).mul_mem
          (RingHom.mem_oneAddKerSubgroup_iff.mpr hv₂)
          (RingHom.mem_oneAddKerSubgroup_iff.mpr hv₁), ?_⟩
        rw [map_mul, Units.val_mul, mul_assoc] }
  mul' := by
    rintro m₁ m₂ n₁ n₂ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
    refine ⟨v₁ * v₂, (RingHom.oneAddKerSubgroup q).mul_mem
      (RingHom.mem_oneAddKerSubgroup_iff.mpr hv₁)
      (RingHom.mem_oneAddKerSubgroup_iff.mpr hv₂), ?_⟩
    rw [map_mul, Units.val_mul]; ac_rfl

private lemma kerUnitQuot_isLogStructure (hα : α_C.IsLogStructure)
    (hq_surj : Function.Surjective q) (hker : RingHom.ker q ≤ Ideal.jacobson ⊥) :
    ((kerUnitCon hα q).lift ((q : C →* B).comp α_C) fun m₁ m₂ ⟨v, hv, hm⟩ ↦ by
      change q (α_C m₁) = q (α_C m₂)
      rw [hm, map_mul, hα.map_unitsEquiv_symm, map_mul, map_eq_one_of_sub_one_mem_ker hv,
        one_mul]).IsLogStructure := by
  have := (RingHom.isLocalHom_iff_ker_le_jacobson hq_surj).mpr (Ideal.jacobson_bot (R := C) ▸ hker)
  refine isLogStructure_iff.mpr ⟨fun b ↦ ?_, fun x₁ x₂ hx₁ hx₂ heq ↦ ?_⟩
  · obtain ⟨c, hc⟩ := RingHom.unitsMap_surjective_of_ker_le_jacobson hq_surj hker b
    refine ⟨(kerUnitCon hα q).mk' (hα.unitsEquiv.symm c : M), ?_⟩
    change q (α_C (hα.unitsEquiv.symm c : M)) = (b : B)
    rw [hα.map_unitsEquiv_symm]; exact congrArg Units.val hc
  · obtain ⟨m₁, rfl⟩ := Con.mk'_surjective x₁; obtain ⟨m₂, rfl⟩ := Con.mk'_surjective x₂
    change IsUnit (q (α_C m₁)) at hx₁; change IsUnit (q (α_C m₂)) at hx₂
    change q (α_C m₁) = q (α_C m₂) at heq
    have hu₁ := (hα.isUnit_iff m₁).mp ((isUnit_map_iff q _).mp hx₁)
    have hu₂ := (hα.isUnit_iff m₂).mp ((isUnit_map_iff q _).mp hx₂)
    let w : Mˣ := hu₂.unit * hu₁.unit⁻¹
    have hw : (w : M) * m₁ = m₂ := (congrArg ((w : M) * ·) hu₁.unit_spec.symm).trans <| by
      change ((hu₂.unit * hu₁.unit⁻¹ * hu₁.unit : Mˣ) : M) = m₂
      rw [mul_assoc, inv_mul_cancel, mul_one, IsUnit.unit_spec]
    refine (kerUnitCon hα q).eq.mpr ⟨hα.unitsEquiv w, ?_, by rw [MulEquiv.symm_apply_apply, hw]⟩
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]; apply hx₁.mul_left_inj.mp
    have hval : (hα.unitsEquiv w : C) * α_C m₁ = α_C m₂ := by
      change α_C (w : M) * α_C m₁ = α_C m₂; rw [← map_mul, hw]
    rw [← map_mul, hval, one_mul, heq]

/-- **Strictness characterization along radical thickenings**: `(q, u)` is strict iff `u` is
surjective and its fibers are the `(1 + ker q)`-orbits in `M`. -/
theorem isStrictLogMorphism_iff_surjective_and_eq_iff (hα : α_C.IsLogStructure)
    (hβ : β.IsLogStructure) (hq_surj : Function.Surjective q)
    (hker : RingHom.ker q ≤ Ideal.jacobson ⊥) (hq : β.comp u = (q : C →* B).comp α_C) :
    IsStrictLogMorphism α_C β q u ↔ Function.Surjective u ∧ ∀ m₁ m₂ : M, u m₁ = u m₂ ↔
      ∃ v : Cˣ, (v : C) - 1 ∈ RingHom.ker q ∧ m₂ = (hα.unitsEquiv.symm v : M) * m₁ := by
  let α' : M →* B := (q : C →* B).comp α_C
  have hθ_surj : Function.Surjective α'.toLogification := fun z ↦ by
    obtain ⟨m, b, rfl⟩ := α'.exists_rep_logification z
    obtain ⟨c, hc⟩ := RingHom.unitsMap_surjective_of_ker_le_jacobson hq_surj hker b
    have heq : α'.toLogification (hα.unitsEquiv.symm c : M) = α'.unitsToLogification b :=
      α'.toLogification_eq_unitsToLogification_of_eq (u := b) <| by
        change q (α_C (hα.unitsEquiv.symm c : M)) = (b : B)
        rw [hα.map_unitsEquiv_symm]; exact congrArg Units.val hc
    exact ⟨m * (hα.unitsEquiv.symm c : M), by rw [map_mul, heq]⟩
  have hθ_eq : ∀ m₁ m₂ : M, α'.toLogification m₁ = α'.toLogification m₂ ↔
      ∃ v : Cˣ, (v : C) - 1 ∈ RingHom.ker q ∧ m₂ = (hα.unitsEquiv.symm v : M) * m₁ :=
    fun m₁ m₂ ↦ ⟨fun heq ↦ by
      have hγ := kerUnitQuot_isLogStructure hα hq_surj hker
      have hΨ := α'.logifyLiftEquiv_symm_toLogification hγ ⟨(kerUnitCon hα q).mk', rfl⟩
      exact (kerUnitCon hα q).eq.mp ((hΨ m₁).symm.trans ((congrArg _ heq).trans (hΨ m₂))),
      fun ⟨v, hv, hm₂⟩ ↦ by
        have h1 : α'.toLogification (hα.unitsEquiv.symm v : M) = 1 := by
          rw [α'.toLogification_eq_unitsToLogification_of_eq (u := 1) (by
            change q (α_C (hα.unitsEquiv.symm v : M)) = (1 : B)
            rw [hα.map_unitsEquiv_symm]; exact map_eq_one_of_sub_one_mem_ker hv), map_one]
        rw [hm₂, map_mul, h1, one_mul]⟩
  rw [isStrictLogMorphism_iff_bijective_strictLogMap hβ]
  have hΦ := strictLogMap_toLogification hβ hq
  refine ⟨fun ⟨hqu, hbij⟩ ↦ ⟨fun n ↦ ?_, fun m₁ m₂ ↦ ?_⟩, fun ⟨hu_surj, hu_eq⟩ ↦ ⟨hq, ?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := hbij.2 n; obtain ⟨m, rfl⟩ := hθ_surj z
    exact ⟨m, (strictLogMap_toLogification hβ hqu m).symm⟩
  · rw [← hθ_eq m₁ m₂, ← strictLogMap_toLogification hβ hqu m₁,
      ← strictLogMap_toLogification hβ hqu m₂]
    exact ⟨fun h ↦ hbij.1 h, congrArg _⟩
  · intro z₁ z₂ hz; obtain ⟨m₁, rfl⟩ := hθ_surj z₁; obtain ⟨m₂, rfl⟩ := hθ_surj z₂
    rw [hΦ, hΦ, hu_eq] at hz; exact (hθ_eq m₁ m₂).mpr hz
  · intro n; obtain ⟨m, rfl⟩ := hu_surj n; exact ⟨α'.toLogification m, hΦ m⟩

/-- Surjectivity of `u : M →* N` for a strict logarithmic morphism over a radical thickening. -/
theorem IsStrictLogMorphism.surjective (hα : α_C.IsLogStructure) (hβ : β.IsLogStructure)
    (hq_surj : Function.Surjective q) (hker : RingHom.ker q ≤ Ideal.jacobson ⊥)
    (hstrict : IsStrictLogMorphism α_C β q u) : Function.Surjective u :=
  ((isStrictLogMorphism_iff_surjective_and_eq_iff hα hβ hq_surj hker hstrict.comp_eq).mp hstrict).1

/-- Fiber characterization of `u : M →* N` for a strict logarithmic morphism over a radical
thickening. -/
theorem IsStrictLogMorphism.eq_iff_exists_ker_unit (hα : α_C.IsLogStructure)
    (hβ : β.IsLogStructure) (hq_surj : Function.Surjective q)
    (hker : RingHom.ker q ≤ Ideal.jacobson ⊥) (hstrict : IsStrictLogMorphism α_C β q u)
    (m₁ m₂ : M) : u m₁ = u m₂ ↔
      ∃ v : Cˣ, (v : C) - 1 ∈ RingHom.ker q ∧ m₂ = (hα.unitsEquiv.symm v : M) * m₁ :=
  ((isStrictLogMorphism_iff_surjective_and_eq_iff hα hβ hq_surj hker hstrict.comp_eq).mp hstrict).2
    m₁ m₂

private lemma exists_lift_of_mem_characteristic (hα : α_C.IsLogStructure)
    (hβ : β.IsLogStructure) (hq_surj : Function.Surjective q)
    (hker : RingHom.ker q ≤ Ideal.jacobson ⊥) (hq : β.comp u = (q : C →* B).comp α_C)
    {m : M} {n : N}
    (hchar : AddCommMonoid.CharacteristicMonoid.map u.toAdditive
      (AddCommMonoid.toCharacteristic (Additive M) (Additive.ofMul m)) =
      AddCommMonoid.toCharacteristic (Additive N) (Additive.ofMul n)) :
    ∃ wM : Mˣ, u (m * (wM : M)) = n := by
  rw [AddCommMonoid.CharacteristicMonoid.map_toCharacteristic,
    AddCommMonoid.toCharacteristic_eq_iff] at hchar
  obtain ⟨wAdd, hwAdd⟩ := hchar
  let wN : Nˣ := ⟨wAdd.val.toMul, (-wAdd).val.toMul,
    by rw [← toMul_add, AddUnits.add_neg, toMul_zero],
    by rw [← toMul_add, AddUnits.neg_add, toMul_zero]⟩
  obtain ⟨c, hc⟩ := RingHom.unitsMap_surjective_of_ker_le_jacobson hq_surj hker
    (hβ.unitsEquiv wN)
  have huw : u (hα.unitsEquiv.symm c : M) = (wN : N) :=
    hβ.injOn_isUnit
      (by rw [← MonoidHom.comp_apply, hq, MonoidHom.comp_apply, hα.map_unitsEquiv_symm];
          exact c.isUnit.map q.toMonoidHom)
      (wN.isUnit.map β)
      (by rw [← MonoidHom.comp_apply, hq, MonoidHom.comp_apply, hα.map_unitsEquiv_symm];
          simpa [IsLogStructure.unitsEquiv_apply] using congrArg Units.val hc)
  exact ⟨hα.unitsEquiv.symm c, by
    rw [map_mul, huw]; exact congrArg Additive.toMul hwAdd⟩

/-- **Automatic exactness of strict logarithmic morphisms** along surjective radical thickenings. -/
theorem IsStrictLogMorphism.isExactHom (hα : α_C.IsLogStructure) (hβ : β.IsLogStructure)
    (hq_surj : Function.Surjective q) (hker : RingHom.ker q ≤ Ideal.jacobson ⊥)
    (hstrict : IsStrictLogMorphism α_C β q u) : u.IsExactHom := by
  rintro z ⟨n, hn⟩; obtain ⟨m₁, m₂, rfl⟩ := grothendieck_exists_eq_div_of z
  obtain ⟨m₀, rfl⟩ := hstrict.surjective hα hβ hq_surj hker n
  obtain ⟨tN, htN⟩ := (Localization.monoidOf (⊤ : Submonoid N)).eq_iff_exists.mp
    (show Algebra.GrothendieckGroup.of (u (m₀ * m₂)) = Algebra.GrothendieckGroup.of (u m₁) by
      rw [map_mul, map_mul, hn, map_div, u.grothendieckMap_of, u.grothendieckMap_of,
        div_mul_cancel])
  obtain ⟨t, ht⟩ := hstrict.surjective hα hβ hq_surj hker (tN : N)
  have hut : u (m₀ * m₂ * t) = u (m₁ * t) := by
    rw [map_mul, ht, mul_comm, htN, mul_comm, ← ht, ← map_mul]
  obtain ⟨v, _, hv_eq⟩ := (hstrict.eq_iff_exists_ker_unit hα hβ hq_surj hker _ _).mp hut
  refine ⟨(hα.unitsEquiv.symm v : M) * m₀, ?_⟩
  apply mul_right_cancel (b := Algebra.GrothendieckGroup.of m₂)
  apply mul_right_cancel (b := Algebra.GrothendieckGroup.of t)
  rw [div_mul_cancel, ← map_mul, ← map_mul, ← map_mul, hv_eq]; ac_rfl

/-- **Characteristic monoid isomorphism**: a strict morphism `(q, u)` of Kato logarithmic rings
over a surjective radical thickening induces `M̅ ≃+ N̅`. -/
noncomputable def IsStrictLogMorphism.characteristicEquiv (hα : α_C.IsLogStructure)
    (hβ : β.IsLogStructure) (hq_surj : Function.Surjective q)
    (hker : RingHom.ker q ≤ Ideal.jacobson ⊥) (hstrict : IsStrictLogMorphism α_C β q u) :
    AddCommMonoid.CharacteristicMonoid (Additive M) ≃+
      AddCommMonoid.CharacteristicMonoid (Additive N) :=
  AddEquiv.ofBijective (AddCommMonoid.CharacteristicMonoid.map u.toAdditive) ⟨fun c₁ c₂ hc ↦ by
    obtain ⟨a₁, rfl⟩ := AddCommMonoid.toCharacteristic_surjective c₁
    obtain ⟨a₂, rfl⟩ := AddCommMonoid.toCharacteristic_surjective c₂
    rw [AddCommMonoid.CharacteristicMonoid.map_toCharacteristic (f := u.toAdditive) (x := a₂)] at hc
    obtain ⟨wM, hwM⟩ := exists_lift_of_mem_characteristic hα hβ hq_surj hker hstrict.comp_eq
      (m := a₁.toMul) (n := u a₂.toMul) (by simpa using hc)
    obtain ⟨v, _, hv_eq⟩ := (hstrict.eq_iff_exists_ker_unit hα hβ hq_surj hker _ _).mp hwM
    rw [AddCommMonoid.toCharacteristic_eq_iff]
    let uTot : Mˣ := hα.unitsEquiv.symm v * wM
    refine ⟨⟨Additive.ofMul (uTot : M), Additive.ofMul (↑uTot⁻¹ : M),
      by rw [← ofMul_mul, Units.mul_inv, ofMul_one],
      by rw [← ofMul_mul, Units.inv_mul, ofMul_one]⟩, Additive.toMul.injective ?_⟩
    rw [toMul_add, toMul_ofMul, Units.val_mul, mul_comm a₁.toMul]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hv_eq.symm, fun d ↦ by
    obtain ⟨b, rfl⟩ := AddCommMonoid.toCharacteristic_surjective d
    obtain ⟨m, hm⟩ := hstrict.surjective hα hβ hq_surj hker b.toMul
    exact ⟨AddCommMonoid.toCharacteristic (Additive M) (Additive.ofMul m), by
      rw [AddCommMonoid.CharacteristicMonoid.map_toCharacteristic]
      change AddCommMonoid.toCharacteristic (Additive N) (Additive.ofMul (u m)) = _
      rw [hm, ofMul_toMul]⟩⟩

/-- Evaluating `characteristicEquiv` agrees with `CharacteristicMonoid.map u.toAdditive`. -/
@[simp, grind =] theorem IsStrictLogMorphism.characteristicEquiv_apply (hα : α_C.IsLogStructure)
    (hβ : β.IsLogStructure) (hq_surj : Function.Surjective q)
    (hker : RingHom.ker q ≤ Ideal.jacobson ⊥) (hstrict : IsStrictLogMorphism α_C β q u)
    (c : AddCommMonoid.CharacteristicMonoid (Additive M)) :
    hstrict.characteristicEquiv hα hβ hq_surj hker c =
      AddCommMonoid.CharacteristicMonoid.map u.toAdditive c := by rfl

/-- **Integral converse criterion for strictness**: when `M` and `N` are integral, `(q, u)` is
strict iff `u` is exact and `CharacteristicMonoid.map u.toAdditive` is surjective. -/
theorem isStrictLogMorphism_iff_isExactHom_and_surjective_characteristic
    [IsCancelMul M] [IsCancelMul N] (hα : α_C.IsLogStructure) (hβ : β.IsLogStructure)
    (hq_surj : Function.Surjective q) (hker : RingHom.ker q ≤ Ideal.jacobson ⊥)
    (hq : β.comp u = (q : C →* B).comp α_C) : IsStrictLogMorphism α_C β q u ↔
      u.IsExactHom ∧ Function.Surjective (AddCommMonoid.CharacteristicMonoid.map u.toAdditive) := by
  refine ⟨fun hs ↦ ⟨hs.isExactHom hα hβ hq_surj hker,
      (hs.characteristicEquiv hα hβ hq_surj hker).surjective⟩, fun ⟨hu_ex, hchar_surj⟩ ↦
      (isStrictLogMorphism_iff_surjective_and_eq_iff hα hβ hq_surj hker hq).mpr ⟨?_, ?_⟩⟩
  · intro n
    obtain ⟨c, hc⟩ := hchar_surj (AddCommMonoid.toCharacteristic (Additive N) (Additive.ofMul n))
    obtain ⟨a, rfl⟩ := AddCommMonoid.toCharacteristic_surjective c
    obtain ⟨wM, hwM⟩ := exists_lift_of_mem_characteristic hα hβ hq_surj hker hq
      (m := a.toMul) (n := n) (by simpa using hc)
    exact ⟨a.toMul * (wM : M), hwM⟩
  · intro m₁ m₂; refine ⟨fun hum ↦ ?_, fun ⟨v, hv, hm₂⟩ ↦ ?_⟩
    · obtain ⟨k₁, hk₁⟩ := hu_ex (x := Algebra.GrothendieckGroup.of m₂ /
        Algebra.GrothendieckGroup.of m₁)
        ⟨1, by rw [map_one, map_div, u.grothendieckMap_of, u.grothendieckMap_of, hum, div_self']⟩
      obtain ⟨k₂, hk₂⟩ := hu_ex (x := Algebra.GrothendieckGroup.of m₁ /
        Algebra.GrothendieckGroup.of m₂)
        ⟨1, by rw [map_one, map_div, u.grothendieckMap_of, u.grothendieckMap_of, hum, div_self']⟩
      have hm₂_eq : m₂ = k₁ * m₁ := Algebra.GrothendieckGroup.of_injective <| by
        rw [map_mul, hk₁, div_mul_cancel]
      have hk_unit : IsUnit k₁ := .of_mul_eq_one k₂ <| Algebra.GrothendieckGroup.of_injective <| by
        rw [map_mul, map_one, hk₁, hk₂, div_mul_div_cancel', div_self']
      let v : Cˣ := hα.unitsEquiv hk_unit.unit
      refine ⟨v, ?_, ?_⟩
      · have huk₁ : u k₁ = 1 := mul_right_cancel (b := u m₁) <| by
          rw [← map_mul, ← hm₂_eq, one_mul, hum]
        rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero,
          show (v : C) = α_C k₁ from congrArg α_C hk_unit.unit_spec,
          show q (α_C k₁) = β (u k₁) from (DFunLike.congr_fun hq k₁).symm, huk₁, map_one]
      · rw [show (hα.unitsEquiv.symm v : M) = k₁ from by
          change (↑(hα.unitsEquiv.symm (hα.unitsEquiv hk_unit.unit)) : M) = k₁
          rw [MulEquiv.symm_apply_apply, IsUnit.unit_spec], hm₂_eq]
    · have hu_v : u (hα.unitsEquiv.symm v : M) = 1 := hβ.injOn_isUnit
        (by rw [← MonoidHom.comp_apply, hq, MonoidHom.comp_apply, hα.map_unitsEquiv_symm];
            exact v.isUnit.map q.toMonoidHom) (by rw [map_one]; exact isUnit_one)
        (by rw [← MonoidHom.comp_apply, hq, MonoidHom.comp_apply, hα.map_unitsEquiv_symm, map_one];
            exact map_eq_one_of_sub_one_mem_ker hv)
      rw [hm₂, map_mul, hu_v, one_mul]
end RadicalThickeningStrictness
end MonoidHom

namespace DividedPowers
open _root_.DividedPowers
section LogDPThickening
variable {A B C M₀ M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [CommRing C] [Algebra A C] [CommMonoid M₀] [CommMonoid M] [CommMonoid N]
  {I : Ideal A} {K : Ideal C}
/-- **Exact logarithmic divided-power thickening** (`Cris((B, N)/(A, M₀, I, γ_A))`), where
`RingHom.ker q ≤ K` is a sub-divided-power ideal of `(K, hK)`. -/
structure IsLogDPThickening (hI : DividedPowers I) (hK : DividedPowers K)
    (α₀ : M₀ →* A) (α_C : M →* C) (β : N →* B) (q : C →+* B) (v₀ : M₀ →* M) (u : M →* N) :
    Prop where
  /-- Surjectivity of `q : C →+* B`. -/
  surjective : Function.Surjective q
  /-- Inclusion `RingHom.ker q ≤ K` into the divided-power ideal `K`. -/
  ker_le : RingHom.ker q ≤ K
  /-- Divided-power closure of `RingHom.ker q` under `hK.dpow n` for `1 ≤ n`. -/
  dpow_mem_ker : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃x : C⦄, x ∈ RingHom.ker q → hK.dpow n x ∈ RingHom.ker q
  /-- Radical condition `RingHom.ker q ≤ Ideal.jacobson ⊥`. -/
  ker_le_jacobson : RingHom.ker q ≤ Ideal.jacobson ⊥
  /-- Divided-power compatibility of `algebraMap A C`. -/
  isDPMorphism_algebraMap : IsDPMorphism hI hK (algebraMap A C)
  /-- Kato logarithmic structure condition on `α_C : M →* C`. -/
  isLogStructure_source : α_C.IsLogStructure
  /-- Kato logarithmic structure condition on `β : N →* B`. -/
  isLogStructure_target : β.IsLogStructure
  /-- `A`-algebra compatibility `q ∘ algebraMap A C = algebraMap A B`. -/
  comp_algebraMap : q.comp (algebraMap A C) = algebraMap A B
  /-- Base pre-logarithmic compatibility `α_C ∘ v₀ = algebraMap A C ∘ α₀`. -/
  log_comp_base : α_C.comp v₀ = (algebraMap A C).toMonoidHom.comp α₀
  /-- Strictness of `(q, u) : (C, M, α_C) → (B, N, β)`. -/
  isStrict : PaperLib.MonoidHom.IsStrictLogMorphism α_C β q u

/-- Unfolding characterization of `PaperLib.DividedPowers.IsLogDPThickening`. -/
@[grind =] theorem isLogDPThickening_iff {hI : DividedPowers I} {hK : DividedPowers K}
    {α₀ : M₀ →* A} {α_C : M →* C} {β : N →* B} {q : C →+* B} {v₀ : M₀ →* M} {u : M →* N} :
    IsLogDPThickening hI hK α₀ α_C β q v₀ u ↔
      Function.Surjective q ∧ RingHom.ker q ≤ K ∧
        (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃x : C⦄, x ∈ RingHom.ker q → hK.dpow n x ∈ RingHom.ker q) ∧
        RingHom.ker q ≤ Ideal.jacobson ⊥ ∧
        IsDPMorphism hI hK (algebraMap A C) ∧ α_C.IsLogStructure ∧ β.IsLogStructure ∧
        q.comp (algebraMap A C) = algebraMap A B ∧
        α_C.comp v₀ = (algebraMap A C).toMonoidHom.comp α₀ ∧
        PaperLib.MonoidHom.IsStrictLogMorphism α_C β q u :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- Every `IsLogDPThickening` makes `RingHom.ker q` a sub-divided-power ideal of `(K, hK)`. -/
theorem IsLogDPThickening.isSubDPIdeal_ker {hI : DividedPowers I} {hK : DividedPowers K}
    {α₀ : M₀ →* A} {α_C : M →* C} {β : N →* B} {q : C →+* B} {v₀ : M₀ →* M} {u : M →* N}
    (h : IsLogDPThickening hI hK α₀ α_C β q v₀ u) : hK.IsSubDPIdeal (RingHom.ker q) where
  isSubideal := h.ker_le
  dpow_mem _ hn _ hx := h.dpow_mem_ker (Nat.one_le_iff_ne_zero.mpr hn) hx

/-- Induced divided-power structure on `RingHom.ker q` for any `IsLogDPThickening`. -/
noncomputable def IsLogDPThickening.kerDividedPowers {hI : DividedPowers I}
    {hK : DividedPowers K} {α₀ : M₀ →* A} {α_C : M →* C} {β : N →* B} {q : C →+* B}
    {v₀ : M₀ →* M} {u : M →* N} (h : IsLogDPThickening hI hK α₀ α_C β q v₀ u) :
    DividedPowers (RingHom.ker q) := by
  classical exact h.isSubDPIdeal_ker.dividedPowers

/-- Automatic exactness `u.IsExactHom` of every logarithmic divided-power thickening. -/
theorem IsLogDPThickening.isExactHom {hI : DividedPowers I} {hK : DividedPowers K} {α₀ : M₀ →* A}
    {α_C : M →* C} {β : N →* B} {q : C →+* B} {v₀ : M₀ →* M} {u : M →* N}
    (h : IsLogDPThickening hI hK α₀ α_C β q v₀ u) : u.IsExactHom :=
  h.isStrict.isExactHom h.isLogStructure_source h.isLogStructure_target
    h.surjective h.ker_le_jacobson

/-- Characteristic monoid isomorphism `M̅ ≃+ N̅` induced by `IsLogDPThickening`. -/
noncomputable def IsLogDPThickening.characteristicEquiv {hI : DividedPowers I}
    {hK : DividedPowers K} {α₀ : M₀ →* A} {α_C : M →* C} {β : N →* B} {q : C →+* B}
    {v₀ : M₀ →* M} {u : M →* N} (h : IsLogDPThickening hI hK α₀ α_C β q v₀ u) :
    AddCommMonoid.CharacteristicMonoid (Additive M) ≃+
      AddCommMonoid.CharacteristicMonoid (Additive N) :=
  h.isStrict.characteristicEquiv h.isLogStructure_source h.isLogStructure_target
    h.surjective h.ker_le_jacobson
end LogDPThickening

section LogDPThickeningHom
variable {A B C C' C'' M₀ M M' M'' N : Type*}
  [CommRing A] [CommRing B] [CommRing C] [Algebra A C]
  [CommRing C'] [Algebra A C'] [CommRing C''] [Algebra A C'']
  [CommMonoid M₀] [CommMonoid M] [CommMonoid M'] [CommMonoid M''] [CommMonoid N]
  {K : Ideal C} {K' : Ideal C'} {K'' : Ideal C''}
variable (A) in
/-- Bundled morphism `(h, w)` between logarithmic divided-power thickenings in
`Cris((B, N)/(A, M₀, I, γ_A))`. -/
@[ext] structure LogDPThickeningHom (hK : DividedPowers K) (hK' : DividedPowers K')
    (α_C : M →* C) (α_C' : M' →* C') (q : C →+* B) (q' : C' →+* B)
    (v₀ : M₀ →* M) (v₀' : M₀ →* M') (u : M →* N) (u' : M' →* N) where
  /-- Underlying divided-power ring morphism `(C, K, hK) → (C', K', hK')`. -/
  toDPMorphism : DPMorphism hK hK'
  /-- Underlying monoid homomorphism `M →* M'`. -/
  monoidHom : M →* M'
  /-- `A`-algebra compatibility `h ∘ algebraMap A C = algebraMap A C'`. -/
  algebraMap_comp : toDPMorphism.toRingHom.comp (algebraMap A C) = algebraMap A C'
  /-- Augmentation compatibility `q' ∘ h = q`. -/
  aug_comp : q'.comp toDPMorphism.toRingHom = q
  /-- Logarithmic structure compatibility `α_{C'} ∘ w = h ∘ α_C`. -/
  log_comp : α_C'.comp monoidHom = toDPMorphism.toRingHom.toMonoidHom.comp α_C
  /-- Base chart compatibility `w ∘ v₀ = v₀'`. -/
  baseMonoid_comp : monoidHom.comp v₀ = v₀'
  /-- Target logarithmic compatibility `u' ∘ w = u`. -/
  targetMonoid_comp : u'.comp monoidHom = u
namespace LogDPThickeningHom
variable (A) in
/-- Identity morphism on a logarithmic divided-power thickening. -/
@[expose] def id (hK : DividedPowers K) (α_C : M →* C) (q : C →+* B) (v₀ : M₀ →* M)
    (u : M →* N) : LogDPThickeningHom A hK hK α_C α_C q q v₀ v₀ u u :=
  ⟨DPMorphism.id hK, MonoidHom.id M, RingHom.id_comp _, RingHom.comp_id _,
    (MonoidHom.comp_id _).trans (MonoidHom.id_comp _).symm, MonoidHom.id_comp _,
    MonoidHom.comp_id _⟩

variable (A) in
/-- The underlying divided-power morphism of `LogDPThickeningHom.id` is `DPMorphism.id`. -/
@[simp, grind =] theorem id_toDPMorphism (hK : DividedPowers K) (α_C : M →* C) (q : C →+* B)
    (v₀ : M₀ →* M) (u : M →* N) : (id A hK α_C q v₀ u).toDPMorphism = DPMorphism.id hK := rfl

variable (A) in
/-- The underlying monoid homomorphism of `LogDPThickeningHom.id` is `MonoidHom.id`. -/
@[simp, grind =] theorem id_monoidHom (hK : DividedPowers K) (α_C : M →* C) (q : C →+* B)
    (v₀ : M₀ →* M) (u : M →* N) : (id A hK α_C q v₀ u).monoidHom = MonoidHom.id M := rfl
section Comp
variable {hK : DividedPowers K} {hK' : DividedPowers K'} {hK'' : DividedPowers K''}
  {α_C : M →* C} {α_C' : M' →* C'} {α_C'' : M'' →* C''} {q : C →+* B} {q' : C' →+* B}
  {q'' : C'' →+* B} {v₀ : M₀ →* M} {v₀' : M₀ →* M'} {v₀'' : M₀ →* M''}
  {u : M →* N} {u' : M' →* N} {u'' : M'' →* N}
/-- Composition of morphisms of logarithmic divided-power thickenings. -/
@[expose] def comp (g : LogDPThickeningHom A hK' hK'' α_C' α_C'' q' q'' v₀' v₀'' u' u'')
    (f : LogDPThickeningHom A hK hK' α_C α_C' q q' v₀ v₀' u u') :
    LogDPThickeningHom A hK hK'' α_C α_C'' q q'' v₀ v₀'' u u'' where
  toDPMorphism := g.toDPMorphism.comp f.toDPMorphism
  monoidHom := g.monoidHom.comp f.monoidHom
  algebraMap_comp := by
    rw [DPMorphism.comp_toRingHom, RingHom.comp_assoc, f.algebraMap_comp, g.algebraMap_comp]
  aug_comp := by rw [DPMorphism.comp_toRingHom, ← RingHom.comp_assoc, g.aug_comp, f.aug_comp]
  log_comp := by
    rw [← MonoidHom.comp_assoc, g.log_comp, MonoidHom.comp_assoc, f.log_comp,
      DPMorphism.comp_toRingHom, ← MonoidHom.comp_assoc]; rfl
  baseMonoid_comp := by rw [MonoidHom.comp_assoc, f.baseMonoid_comp, g.baseMonoid_comp]
  targetMonoid_comp := by rw [← MonoidHom.comp_assoc, g.targetMonoid_comp, f.targetMonoid_comp]

/-- The underlying divided-power morphism of `g.comp f` is `g.toDPMorphism.comp f.toDPMorphism`. -/
@[simp, grind =] theorem comp_toDPMorphism
    (g : LogDPThickeningHom A hK' hK'' α_C' α_C'' q' q'' v₀' v₀'' u' u'')
    (f : LogDPThickeningHom A hK hK' α_C α_C' q q' v₀ v₀' u u') :
    (g.comp f).toDPMorphism = g.toDPMorphism.comp f.toDPMorphism := rfl

/-- The underlying monoid homomorphism of `g.comp f` is `g.monoidHom.comp f.monoidHom`. -/
@[simp, grind =] theorem comp_monoidHom
    (g : LogDPThickeningHom A hK' hK'' α_C' α_C'' q' q'' v₀' v₀'' u' u'')
    (f : LogDPThickeningHom A hK hK' α_C α_C' q q' v₀ v₀' u u') :
    (g.comp f).monoidHom = g.monoidHom.comp f.monoidHom := rfl

/-- Right identity law for composition of `LogDPThickeningHom`. -/
@[simp] theorem comp_id (f : LogDPThickeningHom A hK hK' α_C α_C' q q' v₀ v₀' u u') :
    f.comp (id A hK α_C q v₀ u) = f := by ext <;> rfl

/-- Left identity law for composition of `LogDPThickeningHom`. -/
@[simp] theorem id_comp (f : LogDPThickeningHom A hK hK' α_C α_C' q q' v₀ v₀' u u') :
    (id A hK' α_C' q' v₀' u').comp f = f := by ext <;> rfl
end Comp
end LogDPThickeningHom
end LogDPThickeningHom
end DividedPowers

end PaperLib
