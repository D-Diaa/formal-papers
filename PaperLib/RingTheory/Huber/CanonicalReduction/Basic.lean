module

public import TauCeti.RingTheory.Huber.AdicHom.Basic
public import TauCeti.RingTheory.Huber.Padic.Field
public import TauCeti.RingTheory.Huber.Reduction
public import TauCeti.Topology.Algebra.Nonarchimedean.Quotient

/-!
# Functoriality, Automatic Preservation, and Adic/Discrete Canonical Reductions

For a nonarchimedean commutative ring `A` with continuous multiplication, the canonical reduction
`TauCeti.Huber.CanonicalReduction A` is the reduced quotient `A° ⧸ A°°` of the power-bounded
subring `A°` modulo its radical ideal `A°°` of topologically nilpotent elements. This module
establishes the quotient API, functoriality, automatic power-bounded preservation criteria (along
with discrete-to-`p`-adic sharpness witnesses), and explicit identifications for linearly
topologized, adic, and discrete rings.

## Main declarations

- `RingHom.restrictPowerBounded`, `RingHom.restrictPowerBounded_def`,
  `RingHom.coe_restrictPowerBounded`, `RingHom.restrictPowerBounded_id`,
  `RingHom.restrictPowerBounded_comp`, `RingHom.restrictPowerBounded_of_comp`: restriction of
  power-bounded-preserving ring homomorphisms to `A° →+* B°`.
- `TauCeti.Huber.isPowerBounded_of_isLinearTopology`: every element of a linearly topologized
  commutative ring is power-bounded.
- `TauCeti.Huber.mem_topologicallyNilpotentIdeal_restrictPowerBounded`,
  `TauCeti.Huber.map_topologicallyNilpotentIdeal_restrictPowerBounded_le`,
  `TauCeti.Huber.CanonicalReduction.mk`, `TauCeti.Huber.CanonicalReduction.mk_def`,
  `TauCeti.Huber.CanonicalReduction.mk_surjective`,
  `TauCeti.Huber.CanonicalReduction.mk_eq_mk_iff`,
  `TauCeti.Huber.CanonicalReduction.mk_eq_zero_iff`,
  `TauCeti.Huber.CanonicalReduction.map`, `TauCeti.Huber.CanonicalReduction.congr`: quotient API
  and functoriality of `CanonicalReduction`.
- `TauCeti.Huber.CanonicalReduction.ofIsOpenMap`,
  `TauCeti.Huber.CanonicalReduction.ofIsLinearTopology`,
  `TauCeti.Huber.IsAdicHom.canonicalReductionMap`,
  `TauCeti.Huber.CanonicalReduction.quotientMap`: automatic functoriality for open maps, linearly
  topologized targets, adic homomorphisms, and ideal quotients.
- `TauCeti.Huber.isTopologicalRing_bot`, `TauCeti.Huber.discreteRatCastHom_padic_sharpness`,
  `TauCeti.Huber.discreteRatCastHom_padic_two_sharpness`,
  `TauCeti.Huber.exists_topologicalSpace_rat_huber_not_isPowerBounded`: discrete-to-`p`-adic
  sharpness witnesses on `ℚ →+* ℚ_[p]` and `ℚ →+* ℚ_[2]`.
- `TauCeti.Huber.map_subtype_topologicallyNilpotentIdeal_of_isAdic`,
  `TauCeti.Huber.canonicalReductionEquivQuotientRadicalOfIsAdic`,
  `TauCeti.Huber.map_subtype_topologicallyNilpotentIdeal_of_discrete`,
  `TauCeti.Huber.canonicalReductionEquivQuotientNilradicalOfDiscrete`: canonical reductions of adic
  and discrete rings.
-/

public section

open Filter Topology

/-! ### Restriction of ring homomorphisms to power-bounded subrings -/

section RestrictPowerBounded

open TauCeti.Huber

variable {A B C : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A]
  [CommRing B] [TopologicalSpace B] [NonarchimedeanAddGroup B]
  [CommRing C] [TopologicalSpace C] [NonarchimedeanAddGroup C]

/-- A ring homomorphism `f : A →+* B` mapping every power-bounded element of `A` to a
power-bounded element of `B` restricts to a ring homomorphism `A° →+* B°`. -/
def RingHom.restrictPowerBounded (f : A →+* B)
    (hpb : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) :
    powerBoundedSubring A →+* powerBoundedSubring B :=
  f.restrict (powerBoundedSubring A) (powerBoundedSubring B) fun a ha ↦
    mem_powerBoundedSubring.mpr (hpb a (mem_powerBoundedSubring.mp ha))

/-- Unfolding equation for `RingHom.restrictPowerBounded`. -/
theorem RingHom.restrictPowerBounded_def (f : A →+* B)
    (hpb : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) :
    f.restrictPowerBounded hpb =
      f.restrict (powerBoundedSubring A) (powerBoundedSubring B) fun a ha ↦
        mem_powerBoundedSubring.mpr (hpb a (mem_powerBoundedSubring.mp ha)) := (rfl)

/-- Coercing `f.restrictPowerBounded hpb x` back to `B` recovers `f x`. -/
@[simp]
theorem RingHom.coe_restrictPowerBounded (f : A →+* B)
    (hpb : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) (x : powerBoundedSubring A) :
    (f.restrictPowerBounded hpb x : B) = f (x : A) := (rfl)

/-- Restricting the identity ring homomorphism to `A°` yields the identity on `A°`. -/
@[simp]
theorem RingHom.restrictPowerBounded_id
    (hpb : ∀ a : A, IsPowerBounded a → IsPowerBounded (RingHom.id A a)) :
    (RingHom.id A).restrictPowerBounded hpb = RingHom.id (powerBoundedSubring A) := by
  ext x; rfl

/-- Composition of restrictions to power-bounded subrings equals the restriction of the
composition. -/
@[simp]
theorem RingHom.restrictPowerBounded_comp (g : B →+* C) (f : A →+* B)
    (hg : ∀ b, IsPowerBounded b → IsPowerBounded (g b))
    (hf : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) :
    (g.restrictPowerBounded hg).comp (f.restrictPowerBounded hf) =
      (g.comp f).restrictPowerBounded (fun a ha ↦ hg (f a) (hf a ha)) := by
  ext x; rfl

/-- Restricting a composite homomorphism `g.comp f` to power-bounded subrings factors as the
composition of the restrictions of `g` and `f`. -/
theorem RingHom.restrictPowerBounded_of_comp (g : B →+* C) (f : A →+* B)
    (hg : ∀ b, IsPowerBounded b → IsPowerBounded (g b))
    (hf : ∀ a, IsPowerBounded a → IsPowerBounded (f a))
    (hgf : ∀ a, IsPowerBounded a → IsPowerBounded ((g.comp f) a)) :
    (g.comp f).restrictPowerBounded hgf =
      (g.restrictPowerBounded hg).comp (f.restrictPowerBounded hf) := by
  ext x; rfl

end RestrictPowerBounded

namespace TauCeti.Huber

/-! ### Linearly topologized power-boundedness -/

section LinearTopology

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsLinearTopology A A]

/-- In a linearly topologized commutative ring, every element is power-bounded because every subset
is bounded. -/
@[simp]
theorem isPowerBounded_of_isLinearTopology (a : A) : IsPowerBounded a :=
  isPowerBounded_iff.mpr (isBounded_of_isLinearTopology _)

end LinearTopology

/-! ### Functoriality of canonical reduction and automatic preservation criteria -/

section Functoriality

variable {A B C : Type*}
  [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A] [ContinuousMul A]
  [CommRing B] [TopologicalSpace B] [NonarchimedeanAddGroup B] [ContinuousMul B]
  [CommRing C] [TopologicalSpace C] [NonarchimedeanAddGroup C] [ContinuousMul C]

/-- A continuous ring homomorphism `f : A →+* B` mapping `A°` into `B°` carries the topologically
nilpotent ideal `A°°` into `B°°`. -/
theorem mem_topologicallyNilpotentIdeal_restrictPowerBounded {f : A →+* B} (hf : Continuous f)
    (hpb : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) {x : powerBoundedSubring A}
    (hx : x ∈ topologicallyNilpotentIdeal A) :
    f.restrictPowerBounded hpb x ∈ topologicallyNilpotentIdeal B := by
  rw [mem_topologicallyNilpotentIdeal, RingHom.coe_restrictPowerBounded]
  exact (mem_topologicallyNilpotentIdeal.mp hx).map hf

/-- Bundled ideal inclusion `(A°°).map f° ≤ B°°` for a continuous ring homomorphism `f : A →+* B`
preserving power-bounded elements. -/
theorem map_topologicallyNilpotentIdeal_restrictPowerBounded_le {f : A →+* B} (hf : Continuous f)
    (hpb : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) :
    (topologicallyNilpotentIdeal A).map (f.restrictPowerBounded hpb) ≤
      topologicallyNilpotentIdeal B :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx ↦
    mem_topologicallyNilpotentIdeal_restrictPowerBounded hf hpb hx

namespace CanonicalReduction

variable (A) in
/-- The canonical quotient ring homomorphism `A° →+* CanonicalReduction A` modulo `A°°`. -/
def mk : powerBoundedSubring A →+* CanonicalReduction A :=
  Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

variable (A) in
/-- Unfolding equation for `CanonicalReduction.mk`. -/
theorem mk_def : mk A = Ideal.Quotient.mk (topologicallyNilpotentIdeal A) := (rfl)

variable (A) in
/-- The canonical projection `A° →+* CanonicalReduction A` is surjective. -/
theorem mk_surjective : Function.Surjective (mk A) :=
  Ideal.Quotient.mk_surjective

/-- Two elements `x, y ∈ A°` have the same image in `CanonicalReduction A` if and only if
`(x : A) - (y : A)` is topologically nilpotent. -/
@[simp]
theorem mk_eq_mk_iff {x y : powerBoundedSubring A} :
    mk A x = mk A y ↔ IsTopologicallyNilpotent ((x : A) - (y : A)) := by
  rw [mk_def, Ideal.Quotient.eq, mem_topologicallyNilpotentIdeal, AddSubgroupClass.coe_sub]

/-- Two elements `x, y ∈ A°` have the same image in `CanonicalReduction A` if and only if
`x - y ∈ A°°`. -/
theorem mk_eq_mk_iff_mem {x y : powerBoundedSubring A} :
    mk A x = mk A y ↔ x - y ∈ topologicallyNilpotentIdeal A := by
  rw [mk_def, Ideal.Quotient.eq]

/-- An element `x ∈ A°` maps to `0` in `CanonicalReduction A` if and only if `(x : A)` is
topologically nilpotent. -/
@[simp]
theorem mk_eq_zero_iff {x : powerBoundedSubring A} :
    mk A x = 0 ↔ IsTopologicallyNilpotent (x : A) := by
  rw [mk_def, Ideal.Quotient.eq_zero_iff_mem, mem_topologicallyNilpotentIdeal]

/-- An element `x ∈ A°` maps to `0` in `CanonicalReduction A` if and only if `x ∈ A°°`. -/
theorem mk_eq_zero_iff_mem {x : powerBoundedSubring A} :
    mk A x = 0 ↔ x ∈ topologicallyNilpotentIdeal A := by
  rw [mk_def, Ideal.Quotient.eq_zero_iff_mem]

/-- Functorial action of a continuous power-bounded-preserving ring homomorphism `f : A →+* B` on
canonical reductions `CanonicalReduction A →+* CanonicalReduction B`. -/
def map (f : A →+* B) (hf : Continuous f) (hpb : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) :
    CanonicalReduction A →+* CanonicalReduction B :=
  Ideal.quotientMap (topologicallyNilpotentIdeal B) (f.restrictPowerBounded hpb)
    (Ideal.map_le_iff_le_comap.mp
      (map_topologicallyNilpotentIdeal_restrictPowerBounded_le hf hpb))

/-- Unfolding equation for `CanonicalReduction.map`. -/
theorem map_def (f : A →+* B) (hf : Continuous f)
    (hpb : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) :
    map f hf hpb =
      Ideal.quotientMap (topologicallyNilpotentIdeal B) (f.restrictPowerBounded hpb)
        (Ideal.map_le_iff_le_comap.mp
          (map_topologicallyNilpotentIdeal_restrictPowerBounded_le hf hpb)) := (rfl)

/-- Action of `CanonicalReduction.map f hf hpb` on a residue class `mk A x` (`x ∈ A°`). -/
@[simp]
theorem map_mk (f : A →+* B) (hf : Continuous f)
    (hpb : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) (x : powerBoundedSubring A) :
    map f hf hpb (mk A x) = mk B (f.restrictPowerBounded hpb x) := (rfl)

/-- `CanonicalReduction.map` intertwines the quotient projections `mk A` and `mk B` with
`f.restrictPowerBounded`. -/
theorem map_comp_mk (f : A →+* B) (hf : Continuous f)
    (hpb : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) :
    (map f hf hpb).comp (mk A) = (mk B).comp (f.restrictPowerBounded hpb) := by
  apply DFunLike.ext; intro _; rfl

/-- `CanonicalReduction.map` sends the identity ring homomorphism on `A` to the identity on
`CanonicalReduction A`. -/
@[simp]
theorem map_id (hf : Continuous (RingHom.id A))
    (hpb : ∀ a : A, IsPowerBounded a → IsPowerBounded (RingHom.id A a)) :
    map (RingHom.id A) hf hpb = RingHom.id (CanonicalReduction A) := by
  apply DFunLike.ext
  intro z
  obtain ⟨x, rfl⟩ := mk_surjective A z
  simp

/-- `CanonicalReduction.map` is functorial under composition of continuous
power-bounded-preserving ring homomorphisms. -/
@[simp]
theorem map_comp (g : B →+* C) (f : A →+* B) (hg : Continuous g) (hf : Continuous f)
    (hg_pb : ∀ b, IsPowerBounded b → IsPowerBounded (g b))
    (hf_pb : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) :
    (map g hg hg_pb).comp (map f hf hf_pb) =
      map (g.comp f) (hg.comp hf) (fun a ha ↦ hg_pb (f a) (hf_pb a ha)) := by
  apply DFunLike.ext
  intro z
  obtain ⟨x, rfl⟩ := mk_surjective A z
  simp only [RingHom.comp_apply, map_mk]
  exact congrArg (mk C) (Subtype.ext rfl)

/-- Pointwise composition law for `CanonicalReduction.map`. -/
@[simp]
theorem map_map (g : B →+* C) (f : A →+* B) (hg : Continuous g) (hf : Continuous f)
    (hg_pb : ∀ b, IsPowerBounded b → IsPowerBounded (g b))
    (hf_pb : ∀ a, IsPowerBounded a → IsPowerBounded (f a)) (z : CanonicalReduction A) :
    map g hg hg_pb (map f hf hf_pb z) =
      map (g.comp f) (hg.comp hf) (fun a ha ↦ hg_pb (f a) (hf_pb a ha)) z := by
  rw [← RingHom.comp_apply, map_comp]

/-- `CanonicalReduction.map` of a composite homomorphism `g.comp f` factors as the composition of
the induced maps on canonical reductions. -/
theorem map_of_comp (g : B →+* C) (f : A →+* B) (hg : Continuous g) (hf : Continuous f)
    (hgf : Continuous (g.comp f))
    (hg_pb : ∀ b, IsPowerBounded b → IsPowerBounded (g b))
    (hf_pb : ∀ a, IsPowerBounded a → IsPowerBounded (f a))
    (hgf_pb : ∀ a, IsPowerBounded a → IsPowerBounded ((g.comp f) a)) :
    map (g.comp f) hgf hgf_pb = (map g hg hg_pb).comp (map f hf hf_pb) := by
  apply DFunLike.ext
  intro z
  obtain ⟨x, rfl⟩ := mk_surjective A z
  simp only [RingHom.comp_apply, map_mk]
  exact congrArg (mk C) (Subtype.ext rfl)

/-- A topological ring isomorphism `e : A ≃+* B` induces a ring isomorphism of canonical reductions
`CanonicalReduction A ≃+* CanonicalReduction B` with inverse induced by `e.symm`. -/
def congr (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm) :
    CanonicalReduction A ≃+* CanonicalReduction B :=
  RingEquiv.ofRingHom
    (map (e : A →+* B) he fun _ ha ↦ (isPowerBounded_ringEquiv_iff e he he').mpr ha)
    (map (e.symm : B →+* A) he' fun _ hb ↦
      (isPowerBounded_ringEquiv_iff e.symm he' he).mpr hb)
    (by
      apply DFunLike.ext
      intro z
      obtain ⟨y, rfl⟩ := mk_surjective B z
      exact congrArg (mk B) (Subtype.ext (e.apply_symm_apply y)))
    (by
      apply DFunLike.ext
      intro z
      obtain ⟨x, rfl⟩ := mk_surjective A z
      exact congrArg (mk A) (Subtype.ext (e.symm_apply_apply x)))

/-- Coercing `CanonicalReduction.congr e he he'` to a ring homomorphism yields the corresponding
`CanonicalReduction.map`. -/
theorem coe_congr (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm) :
    (congr e he he' : CanonicalReduction A →+* CanonicalReduction B) =
      map (e : A →+* B) he fun _ ha ↦ (isPowerBounded_ringEquiv_iff e he he').mpr ha := (rfl)

/-- Action of `CanonicalReduction.congr e he he'` on a residue class `mk A x` (`x ∈ A°`). -/
@[simp]
theorem congr_mk (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm)
    (x : powerBoundedSubring A) :
    congr e he he' (mk A x) = mk B (powerBoundedSubringEquiv e he he' x) :=
  congrArg (mk B) (Subtype.ext (powerBoundedSubringEquiv_apply e he he' x).symm)

/-- The inverse of `CanonicalReduction.congr e he he'` is
`CanonicalReduction.congr e.symm he' he`. -/
@[simp]
theorem congr_symm (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm) :
    (congr e he he').symm = congr e.symm he' he := (rfl)

/-- `CanonicalReduction.congr` sends `RingEquiv.refl A` to
`RingEquiv.refl (CanonicalReduction A)`. -/
@[simp]
theorem congr_refl (he : Continuous (RingEquiv.refl A))
    (he' : Continuous (RingEquiv.refl A).symm) :
    congr (RingEquiv.refl A) he he' = RingEquiv.refl (CanonicalReduction A) := by
  apply DFunLike.ext
  intro z
  obtain ⟨x, rfl⟩ := mk_surjective A z
  exact congrArg (mk A) (Subtype.ext rfl)

/-- `CanonicalReduction.congr` preserves composition (`RingEquiv.trans`) of topological ring
isomorphisms. -/
@[simp]
theorem congr_trans (e₁ : A ≃+* B) (e₂ : B ≃+* C)
    (he₁ : Continuous e₁) (he₁' : Continuous e₁.symm)
    (he₂ : Continuous e₂) (he₂' : Continuous e₂.symm) :
    (congr e₁ he₁ he₁').trans (congr e₂ he₂ he₂') =
      congr (e₁.trans e₂) (he₂.comp he₁) (he₁'.comp he₂') := by
  apply DFunLike.ext
  intro z
  obtain ⟨x, rfl⟩ := mk_surjective A z
  exact congrArg (mk C) (Subtype.ext rfl)

/-- An open continuous ring homomorphism automatically preserves power-bounded elements and hence
induces a homomorphism on canonical reductions. -/
def ofIsOpenMap (f : A →+* B) (hf : Continuous f) (hopen : IsOpenMap f) :
    CanonicalReduction A →+* CanonicalReduction B :=
  map f hf fun _ ha ↦ ha.map_of_isOpenMap hf.continuousAt hopen

/-- Unfolding equation for `CanonicalReduction.ofIsOpenMap`. -/
theorem ofIsOpenMap_def (f : A →+* B) (hf : Continuous f) (hopen : IsOpenMap f) :
    ofIsOpenMap f hf hopen =
      map f hf (fun _ ha ↦ ha.map_of_isOpenMap hf.continuousAt hopen) := (rfl)

/-- Action of `CanonicalReduction.ofIsOpenMap f hf hopen` on a residue class `mk A x`. -/
@[simp]
theorem ofIsOpenMap_mk (f : A →+* B) (hf : Continuous f) (hopen : IsOpenMap f)
    (x : powerBoundedSubring A) :
    ofIsOpenMap f hf hopen (mk A x) =
      mk B (f.restrictPowerBounded (fun _ ha ↦ ha.map_of_isOpenMap hf.continuousAt hopen) x) :=
  (rfl)

/-- Any continuous ring homomorphism into a linearly topologized target automatically preserves
power-bounded elements and hence induces a homomorphism on canonical reductions. -/
def ofIsLinearTopology [IsLinearTopology B B] (f : A →+* B) (hf : Continuous f) :
    CanonicalReduction A →+* CanonicalReduction B :=
  map f hf fun a _ ↦ isPowerBounded_of_isLinearTopology (f a)

/-- Unfolding equation for `CanonicalReduction.ofIsLinearTopology`. -/
theorem ofIsLinearTopology_def [IsLinearTopology B B] (f : A →+* B) (hf : Continuous f) :
    ofIsLinearTopology f hf = map f hf (fun a _ ↦ isPowerBounded_of_isLinearTopology (f a)) :=
  (rfl)

/-- Action of `CanonicalReduction.ofIsLinearTopology f hf` on a residue class `mk A x`. -/
@[simp]
theorem ofIsLinearTopology_mk [IsLinearTopology B B] (f : A →+* B) (hf : Continuous f)
    (x : powerBoundedSubring A) :
    ofIsLinearTopology f hf (mk A x) =
      mk B (f.restrictPowerBounded (fun a _ ↦ isPowerBounded_of_isLinearTopology (f a)) x) :=
  (rfl)

end CanonicalReduction

end Functoriality

section AdicAndQuotientFunctoriality

/-- Every adic homomorphism `f : A →+* B` between nonarchimedean topological rings is continuous
and preserves power-bounded elements, inducing `CanonicalReduction A →+* CanonicalReduction B`. -/
def IsAdicHom.canonicalReductionMap {A B : Type*}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [NonarchimedeanAddGroup A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [NonarchimedeanAddGroup B]
    {f : A →+* B} (hf : IsAdicHom f) :
    CanonicalReduction A →+* CanonicalReduction B :=
  CanonicalReduction.map f hf.continuous fun _ ha ↦ hf.isPowerBounded_map ha

/-- Unfolding equation for `IsAdicHom.canonicalReductionMap`. -/
theorem IsAdicHom.canonicalReductionMap_def {A B : Type*}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [NonarchimedeanAddGroup A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [NonarchimedeanAddGroup B]
    {f : A →+* B} (hf : IsAdicHom f) :
    hf.canonicalReductionMap =
      CanonicalReduction.map f hf.continuous (fun _ ha ↦ hf.isPowerBounded_map ha) := (rfl)

/-- Action of `IsAdicHom.canonicalReductionMap` on a residue class `CanonicalReduction.mk A x`. -/
@[simp]
theorem IsAdicHom.canonicalReductionMap_mk {A B : Type*}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [NonarchimedeanAddGroup A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [NonarchimedeanAddGroup B]
    {f : A →+* B} (hf : IsAdicHom f) (x : powerBoundedSubring A) :
    hf.canonicalReductionMap (CanonicalReduction.mk A x) =
      CanonicalReduction.mk B (f.restrictPowerBounded (fun _ ha ↦ hf.isPowerBounded_map ha) x) :=
  (rfl)

/-- The quotient projection `A →+* A ⧸ J` onto an ideal quotient equipped with the quotient
topology induces a ring homomorphism `CanonicalReduction A →+* CanonicalReduction (A ⧸ J)`. -/
def CanonicalReduction.quotientMap {A : Type*}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [NonarchimedeanAddGroup A]
    (J : Ideal A) :
    CanonicalReduction A →+* CanonicalReduction (A ⧸ J) :=
  @CanonicalReduction.ofIsOpenMap A (A ⧸ J) _ _ _ _ _ _
    (Submodule.Quotient.instNonarchimedeanAddGroup J) (topologicalRing_quotient J).toContinuousMul
    (Ideal.Quotient.mk J) continuous_quot_mk (QuotientRing.isOpenMap_coe J)

/-- Unfolding equation for `CanonicalReduction.quotientMap`. -/
theorem CanonicalReduction.quotientMap_def {A : Type*}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [NonarchimedeanAddGroup A]
    (J : Ideal A) :
    CanonicalReduction.quotientMap J =
      @CanonicalReduction.ofIsOpenMap A (A ⧸ J) _ _ _ _ _ _
        (Submodule.Quotient.instNonarchimedeanAddGroup J)
        (topologicalRing_quotient J).toContinuousMul
        (Ideal.Quotient.mk J) continuous_quot_mk (QuotientRing.isOpenMap_coe J) := (rfl)

/-- Action of `CanonicalReduction.quotientMap J` on a residue class `CanonicalReduction.mk A x`. -/
@[simp]
theorem CanonicalReduction.quotientMap_mk {A : Type*}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [NonarchimedeanAddGroup A]
    (J : Ideal A) (x : powerBoundedSubring A) :
    CanonicalReduction.quotientMap J (CanonicalReduction.mk A x) =
      CanonicalReduction.mk (A ⧸ J)
        (@RingHom.restrictPowerBounded A (A ⧸ J) _ _ _ _ _
          (Submodule.Quotient.instNonarchimedeanAddGroup J)
          (Ideal.Quotient.mk J) (fun _ ha ↦ ha.quotientMk J) x) := (rfl)

end AdicAndQuotientFunctoriality

/-! ### Sharpness of power-bounded preservation for continuous homomorphisms of Huber rings -/

section DiscreteRatSharpness

/-- Every ring is a topological ring under the discrete topology `⊥`. -/
theorem isTopologicalRing_bot (R : Type*) [Ring R] : @IsTopologicalRing R ⊥ _ := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  exact inferInstance

/-- Equipping `ℚ` with the discrete topology `⊥` yields a continuous ring homomorphism
`Rat.castHom ℚ_[p]` between Huber rings that is not adic and maps the power-bounded element
`(p : ℚ)⁻¹ ∈ ℚ°` to a non-power-bounded element of `ℚ_[p]`. -/
theorem discreteRatCastHom_padic_sharpness (p : ℕ) [Fact p.Prime] :
    Continuous[⊥, _] (Rat.castHom ℚ_[p]) ∧
      @IsHuberRing ℚ _ ⊥ (isTopologicalRing_bot ℚ) ∧
      IsHuberRing ℚ_[p] ∧
      ¬ @IsAdicHom ℚ ℚ_[p] _ _ ⊥ _ (Rat.castHom ℚ_[p]) ∧
      @IsPowerBounded ℚ _ ⊥ ((p : ℚ)⁻¹) ∧
      ¬ IsPowerBounded (((p : ℚ)⁻¹ : ℚ) : ℚ_[p]) := by
  let _ : TopologicalSpace ℚ := ⊥
  have _ : DiscreteTopology ℚ := ⟨rfl⟩
  have _ : IsTopologicalRing ℚ := isTopologicalRing_bot ℚ
  refine ⟨continuous_of_discreteTopology, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [IsAdicHom.of_discrete_iff]
    intro hdisc
    have : DiscreteTopology ℚ_[p] := hdisc
    obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := ℚ_[p])
    have h0 : ∃ n : ℕ, ϖ ^ n = 0 := by
      simpa using hϖ.isTopologicallyNilpotent.exists_pow_mem_of_mem_nhds
        ((isOpen_discrete ({0} : Set ℚ_[p])).mem_nhds rfl)
    obtain ⟨n, hn⟩ := h0
    exact (hϖ.isUnit.pow n).ne_zero hn
  · exact isPowerBounded_iff.mpr (isBounded_of_discreteTopology _)
  · rw [isPowerBounded_iff_norm_le_one]
    push Not
    simp only [Rat.cast_inv, Rat.cast_natCast, norm_inv, _root_.Padic.norm_p, inv_inv]
    exact_mod_cast (Fact.out : p.Prime).one_lt

/-- Concrete `p = 2` sharpness witness: `Rat.castHom ℚ_[2]` from discrete `ℚ` to `2`-adic `ℚ_[2]`
is a continuous homomorphism between Huber rings that is not adic and fails to preserve
power-boundedness of `2⁻¹`. -/
theorem discreteRatCastHom_padic_two_sharpness :
    Continuous[⊥, _] (Rat.castHom ℚ_[2]) ∧
      @IsHuberRing ℚ _ ⊥ (isTopologicalRing_bot ℚ) ∧
      IsHuberRing ℚ_[2] ∧
      ¬ @IsAdicHom ℚ ℚ_[2] _ _ ⊥ _ (Rat.castHom ℚ_[2]) ∧
      @IsPowerBounded ℚ _ ⊥ (2⁻¹ : ℚ) ∧
      ¬ IsPowerBounded ((2⁻¹ : ℚ) : ℚ_[2]) := by
  simpa using discreteRatCastHom_padic_sharpness 2

/-- For every prime `p`, equipping `ℚ` with a suitable Huber ring topology (`⊥`) makes
`Rat.castHom ℚ_[p]` a continuous non-adic homomorphism between Huber rings that does not map
`(p : ℚ)⁻¹ ∈ ℚ°` into `(ℚ_[p])°`. -/
theorem exists_topologicalSpace_rat_huber_not_isPowerBounded (p : ℕ) [Fact p.Prime] :
    ∃ (tQ : TopologicalSpace ℚ) (hTopQ : @IsTopologicalRing ℚ tQ _),
      @DiscreteTopology ℚ tQ ∧
        @IsHuberRing ℚ _ tQ hTopQ ∧
        IsHuberRing ℚ_[p] ∧
        Continuous[tQ, _] (Rat.castHom ℚ_[p]) ∧
        ¬ @IsAdicHom ℚ ℚ_[p] _ _ tQ _ (Rat.castHom ℚ_[p]) ∧
        @IsPowerBounded ℚ _ tQ ((p : ℚ)⁻¹) ∧
        ¬ IsPowerBounded (((p : ℚ)⁻¹ : ℚ) : ℚ_[p]) := by
  obtain ⟨hcont, hHA, hHB, hnadic, ha, hfa⟩ := discreteRatCastHom_padic_sharpness p
  exact ⟨⊥, isTopologicalRing_bot ℚ, @DiscreteTopology.mk ℚ ⊥ rfl,
    hHA, hHB, hcont, hnadic, ha, hfa⟩

end DiscreteRatSharpness

/-! ### Canonical reductions of adic and discrete rings -/

section AdicAndDiscrete

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A] [ContinuousMul A]

/-- When the topology of `A` is `I`-adic (`IsAdic I`), the inclusion `A° →+* A` maps the
topologically nilpotent ideal `A°°` onto the radical `I.radical`. -/
theorem map_subtype_topologicallyNilpotentIdeal_of_isAdic {I : Ideal A} (hI : IsAdic I) :
    (topologicallyNilpotentIdeal A).map (powerBoundedSubring A).subtype = I.radical := by
  have : IsLinearTopology A A := hI.isLinearTopology
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) fun a ha ↦ ?_
  · exact hI.isTopologicallyNilpotent_iff_mem_radical.mp (mem_topologicallyNilpotentIdeal.mp hx)
  · have ha_pb : a ∈ powerBoundedSubring A :=
      mem_powerBoundedSubring.mpr (isPowerBounded_of_isLinearTopology a)
    have ha_nil : (⟨a, ha_pb⟩ : powerBoundedSubring A) ∈ topologicallyNilpotentIdeal A :=
      mem_topologicallyNilpotentIdeal.mpr (hI.isTopologicallyNilpotent_iff_mem_radical.mpr ha)
    exact Ideal.mem_map_of_mem (powerBoundedSubring A).subtype ha_nil

/-- Canonical ring isomorphism `CanonicalReduction A ≃+* A ⧸ I.radical` for any commutative ring
`A` whose topology is `I`-adic (`IsAdic I`). -/
def canonicalReductionEquivQuotientRadicalOfIsAdic {I : Ideal A} (hI : IsAdic I) :
    CanonicalReduction A ≃+* A ⧸ I.radical :=
  let _ : IsLinearTopology A A := hI.isLinearTopology
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift (topologicallyNilpotentIdeal A)
      ((Ideal.Quotient.mk I.radical).comp (powerBoundedSubring A).subtype)
      fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr <|
        hI.isTopologicallyNilpotent_iff_mem_radical.mp (mem_topologicallyNilpotentIdeal.mp hx))
    (Ideal.Quotient.lift I.radical
      ((CanonicalReduction.mk A).comp
        ((RingHom.id A).codRestrict (powerBoundedSubring A) fun a ↦
          mem_powerBoundedSubring.mpr (isPowerBounded_of_isLinearTopology a)))
      fun _ ha ↦ by
        simp only [RingHom.comp_apply, CanonicalReduction.mk_eq_zero_iff]
        exact hI.isTopologicallyNilpotent_iff_mem_radical.mpr ha)
    (by
      apply DFunLike.ext
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      rfl)
    (by
      apply DFunLike.ext
      intro z
      obtain ⟨x, rfl⟩ := CanonicalReduction.mk_surjective A z
      rfl)

/-- The forward map `canonicalReductionEquivQuotientRadicalOfIsAdic hI` sends `mk A x` (`x ∈ A°`)
to the class of `(x : A)` modulo `I.radical`. -/
@[simp]
theorem canonicalReductionEquivQuotientRadicalOfIsAdic_mk {I : Ideal A} (hI : IsAdic I)
    (x : powerBoundedSubring A) :
    canonicalReductionEquivQuotientRadicalOfIsAdic hI (CanonicalReduction.mk A x) =
      Ideal.Quotient.mk I.radical (x : A) := (rfl)

/-- The inverse map `(canonicalReductionEquivQuotientRadicalOfIsAdic hI).symm` sends the class of
`a : A` modulo `I.radical` to `CanonicalReduction.mk A a`. -/
@[simp]
theorem canonicalReductionEquivQuotientRadicalOfIsAdic_symm_mk {I : Ideal A} (hI : IsAdic I)
    (a : A) :
    (canonicalReductionEquivQuotientRadicalOfIsAdic hI).symm (Ideal.Quotient.mk I.radical a) =
      CanonicalReduction.mk A
        ⟨a, by
          have := hI.isLinearTopology
          exact mem_powerBoundedSubring.mpr (isPowerBounded_of_isLinearTopology a)⟩ := (rfl)

end AdicAndDiscrete

section DiscreteReduction

variable (A : Type*) [CommRing A] [TopologicalSpace A] [DiscreteTopology A]

/-- When `A` carries the discrete topology, the inclusion `A° →+* A` maps `A°°` onto the
nilradical `nilradical A`. -/
theorem map_subtype_topologicallyNilpotentIdeal_of_discrete :
    (topologicallyNilpotentIdeal A).map (powerBoundedSubring A).subtype = nilradical A :=
  map_subtype_topologicallyNilpotentIdeal_of_isAdic (I := (⊥ : Ideal A))
    (is_bot_adic_iff.mpr inferInstance)

/-- Canonical ring isomorphism `CanonicalReduction A ≃+* A ⧸ nilradical A` for a discrete
commutative ring `A`. -/
def canonicalReductionEquivQuotientNilradicalOfDiscrete :
    CanonicalReduction A ≃+* A ⧸ nilradical A :=
  canonicalReductionEquivQuotientRadicalOfIsAdic (I := (⊥ : Ideal A))
    (is_bot_adic_iff.mpr inferInstance)

/-- Unfolding equation for `canonicalReductionEquivQuotientNilradicalOfDiscrete`. -/
theorem canonicalReductionEquivQuotientNilradicalOfDiscrete_def :
    canonicalReductionEquivQuotientNilradicalOfDiscrete A =
      canonicalReductionEquivQuotientRadicalOfIsAdic (I := (⊥ : Ideal A))
        (is_bot_adic_iff.mpr inferInstance) := (rfl)

/-- The forward map `canonicalReductionEquivQuotientNilradicalOfDiscrete A` sends `mk A x` to the
class of `(x : A)` modulo `nilradical A`. -/
@[simp]
theorem canonicalReductionEquivQuotientNilradicalOfDiscrete_mk (x : powerBoundedSubring A) :
    canonicalReductionEquivQuotientNilradicalOfDiscrete A (CanonicalReduction.mk A x) =
      Ideal.Quotient.mk (nilradical A) (x : A) := (rfl)

/-- The inverse map `(canonicalReductionEquivQuotientNilradicalOfDiscrete A).symm` sends the class
of `a : A` modulo `nilradical A` to `CanonicalReduction.mk A a`. -/
@[simp]
theorem canonicalReductionEquivQuotientNilradicalOfDiscrete_symm_mk (a : A) :
    (canonicalReductionEquivQuotientNilradicalOfDiscrete A).symm
        (Ideal.Quotient.mk (nilradical A) a) =
      CanonicalReduction.mk A
        ⟨a, mem_powerBoundedSubring.mpr (isPowerBounded_of_isLinearTopology a)⟩ := (rfl)

end DiscreteReduction

end TauCeti.Huber
end
