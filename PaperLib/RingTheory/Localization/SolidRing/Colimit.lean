module

public import PaperLib.RingTheory.Localization.SolidRing.Defs
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Type (4) Solid Torsion Colimits and Sequential Tower Equivalence

This module constructs the canonical directed colimits of solid commutative rings of characteristic
zero with primary torsion (Type (4) in the Bousfield–Kan / Benabent Guerrero classification):

1. **Finite-subset colimit (`PaperLib.Ring.SolidStage`, `PaperLib.Ring.SolidColimit`)**: for sets
   of primes `J K : Set Nat.Primes` and exponents `e : Nat.Primes → ℕ`, the stage ring at each
   finite subset `F ⊆ K` is `IntInvPrimes ((J \ K) ∪ F) × ∀ p : F, ZMod (p ^ e p)`, connected by
   injective transition homomorphisms `PaperLib.Ring.solidStageMap` that project non-stage primes
   `p ∈ F₂ \ F₁` via `PaperLib.Ring.intInvPrimesToZMod`. We construct the colimit
   `PaperLib.Ring.SolidColimit J K e`, prove its solidity, establish stage injectivity, construct
   the surjective projection `SolidColimit.toIntInvPrimes`, the canonical orthogonal torsion
   idempotents `SolidColimit.idem`, and the projections `SolidColimit.toZModAtMemK` together with
   their exact kernels, and prove the canonical reductions `PaperLib.Ring.solidColimitEmptyEquiv`
   (`K = ∅`) and `PaperLib.Ring.solidColimitFinsetEquiv` (`K` finite).
2. **Sequential tower colimit (`PaperLib.Ring.SolidTowerStage`,
   `PaperLib.Ring.SolidTowerColimit`)**: for an injective prime sequence `q : ℕ → Nat.Primes` and
   `e : ℕ → ℕ`, we construct the `ℕ`-indexed tower colimit
   `PaperLib.Ring.SolidTowerColimit J q hq e` and establish the canonical ring isomorphism
   `PaperLib.Ring.solidColimitEquivTower` identifying `SolidColimit J (Set.range q) e'` with
   `SolidTowerColimit J q hq (fun i ↦ e' (q i))`.

## Main definitions

- `PaperLib.Ring.SolidStage`, `PaperLib.Ring.solidStageMap`, `PaperLib.Ring.SolidColimit`,
  `PaperLib.Ring.SolidColimit.of`, `PaperLib.Ring.SolidColimit.liftOfStage`,
  `PaperLib.Ring.SolidColimit.toIntInvPrimes`, `PaperLib.Ring.SolidColimit.idem`,
  `PaperLib.Ring.SolidColimit.toZModAtMemK`: finite-subset Type (4) solid colimit ring and API.
- `PaperLib.Ring.SolidTowerStage`, `PaperLib.Ring.solidTowerStageMap`,
  `PaperLib.Ring.SolidTowerColimit`, `PaperLib.Ring.solidColimitEquivTower`: sequential tower
  colimit and canonical ring isomorphism with `SolidColimit`.

## Main results

- `PaperLib.Ring.solidStageMap_injective`, `PaperLib.Ring.SolidColimit.of_injective`,
  `PaperLib.Ring.SolidColimit.toIntInvPrimes_surjective`,
  `PaperLib.Ring.SolidColimit.toZModAtMemK_surjective`,
  `PaperLib.Ring.SolidColimit.ker_toZModAtMemK`, `PaperLib.Ring.SolidColimit.ker_toIntInvPrimes`:
  injectivity of transition maps, surjectivity of projections, and kernel characterizations.
- `PaperLib.Ring.solidColimitEmptyEquiv`, `PaperLib.Ring.solidColimitFinsetEquiv`: empty and finite
  torsion reductions.

## References

- A. K. Bousfield and D. M. Kan, *The core of a ring*, J. Pure Appl. Algebra **2** (1972), 73–81,
  DOI `10.1016/0022-4049(72)90023-0`.
- J. Benabent Guerrero, *All solid rings*, arXiv:2502.02484 (2025).
-/

public section

open scoped Function

universe u

namespace PaperLib

namespace Ring

/-! ### Finite-subset colimit presentation `PaperLib.Ring.SolidColimit` -/

/-- Stage ring at a finite subset `F ⊆ K` in the canonical colimit presentation of a solid ring of
characteristic zero: `IntInvPrimes ((J \ K) ∪ F) × ∀ p : F, ZMod (p ^ e p)`. -/
@[expose] def SolidStage (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) : Type :=
  IntInvPrimes ((J \ K) ∪ (F.1 : Set Nat.Primes)) × (∀ p : F.1, ZMod ((p.1 : ℕ) ^ e p.1))

namespace SolidStage

/-- Commutative ring structure on `PaperLib.Ring.SolidStage J K e F`. -/
instance instCommRing (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) :
    CommRing (SolidStage J K e F) :=
  inferInstanceAs (CommRing
    (IntInvPrimes ((J \ K) ∪ (F.1 : Set Nat.Primes)) × (∀ p : F.1, ZMod ((p.1 : ℕ) ^ e p.1))))

/-- Constructor pairing an element of `IntInvPrimes ((J \ K) ∪ F)` with a torsion tuple. -/
def mk {J K : Set Nat.Primes} {e : Nat.Primes → ℕ}
    {F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}}
    (x : IntInvPrimes ((J \ K) ∪ (F.1 : Set Nat.Primes)))
    (y : ∀ p : F.1, ZMod ((p.1 : ℕ) ^ e p.1)) : SolidStage J K e F := (x, y)

/-- Definitional unfolding of `SolidStage.mk`. -/
theorem mk_def {J K : Set Nat.Primes} {e : Nat.Primes → ℕ}
    {F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}}
    (x : IntInvPrimes ((J \ K) ∪ (F.1 : Set Nat.Primes)))
    (y : ∀ p : F.1, ZMod ((p.1 : ℕ) ^ e p.1)) : mk x y = (x, y) := by rfl

/-- First projection `SolidStage J K e F →+* IntInvPrimes ((J \ K) ∪ F)`. -/
def fst (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) :
    SolidStage J K e F →+* IntInvPrimes ((J \ K) ∪ (F.1 : Set Nat.Primes)) := RingHom.fst _ _

/-- Coordinate projection `SolidStage J K e F →+* ZMod (p ^ e p)` for `p : F.1`. -/
def snd (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) (p : F.1) :
    SolidStage J K e F →+* ZMod ((p.1 : ℕ) ^ e p.1) :=
  (Pi.evalRingHom (fun q : F.1 ↦ ZMod ((q.1 : ℕ) ^ e q.1)) p).comp (RingHom.snd _ _)

@[ext]
theorem ext {J K : Set Nat.Primes} {e : Nat.Primes → ℕ}
    {F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}}
    {z₁ z₂ : SolidStage J K e F}
    (h1 : fst J K e F z₁ = fst J K e F z₂)
    (h2 : ∀ p : F.1, snd J K e F p z₁ = snd J K e F p z₂) : z₁ = z₂ :=
  Prod.ext h1 (funext h2)

@[simp, grind =]
theorem fst_mk {J K : Set Nat.Primes} {e : Nat.Primes → ℕ}
    {F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}}
    (x : IntInvPrimes ((J \ K) ∪ (F.1 : Set Nat.Primes)))
    (y : ∀ p : F.1, ZMod ((p.1 : ℕ) ^ e p.1)) : fst J K e F (mk x y) = x := by rfl

@[simp, grind =]
theorem snd_mk {J K : Set Nat.Primes} {e : Nat.Primes → ℕ}
    {F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}}
    (x : IntInvPrimes ((J \ K) ∪ (F.1 : Set Nat.Primes)))
    (y : ∀ p : F.1, ZMod ((p.1 : ℕ) ^ e p.1)) (p : F.1) : snd J K e F p (mk x y) = y p := by rfl

@[simp]
theorem mk_mul_mk {J K : Set Nat.Primes} {e : Nat.Primes → ℕ}
    {F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}}
    (x₁ x₂ : IntInvPrimes ((J \ K) ∪ (F.1 : Set Nat.Primes)))
    (y₁ y₂ : ∀ p : F.1, ZMod ((p.1 : ℕ) ^ e p.1)) :
    mk x₁ y₁ * mk x₂ y₂ = mk (x₁ * x₂) (y₁ * y₂) := by rfl

/-- Distinct primes in `F` give pairwise coprime prime powers. -/
theorem pairwise_coprime_finset (F : Finset Nat.Primes) (e : Nat.Primes → ℕ) :
    Pairwise (Nat.Coprime on fun p : F ↦ (p.1 : ℕ) ^ e p.1) := fun p q hpq ↦
  ((Nat.coprime_primes p.1.prop q.1.prop).mpr
    fun h ↦ hpq (Subtype.ext (Subtype.ext h))).pow (e p.1) (e q.1)

/-- Chinese Remainder Theorem isomorphism for the finite torsion factor of `SolidStage`. -/
noncomputable def torsionEquivZMod (F : Finset Nat.Primes) (e : Nat.Primes → ℕ) :
    ZMod (∏ p : F, (p.1 : ℕ) ^ e p.1) ≃+* (∀ p : F, ZMod ((p.1 : ℕ) ^ e p.1)) :=
  ZMod.prodEquivPi (fun p : F ↦ (p.1 : ℕ) ^ e p.1) (pairwise_coprime_finset F e)

/-- Every stage ring `Ring.SolidStage J K e F` is solid. -/
instance instIsSolid (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) :
    IsSolid (SolidStage J K e F) := by
  let N : ℕ := ∏ p : F.1, (p.1 : ℕ) ^ e p.1
  have hN_pos : 0 < N := Finset.prod_pos fun p _ ↦ pow_pos p.1.prop.pos _
  have hR₂ : IsSolid (∀ p : F.1, ZMod ((p.1 : ℕ) ^ e p.1)) :=
    IsSolid.of_ringEquiv (torsionEquivZMod F.1 e)
  refine @IsSolid.prod_of_isUnit_of_eq_zero _ _ _ _ inferInstance hR₂ ⟨(N : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast, IntInvPrimes.isUnit_natCast_iff]
    refine ⟨hN_pos, fun q hq ↦ Or.inr ?_⟩
    obtain ⟨p, -, hqp⟩ := Prime.exists_mem_finset_dvd q.prop.prime hq
    exact Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq q.prop p.1.prop).mp (q.prop.dvd_of_dvd_pow hqp)) ▸ p.2
  · ext p
    change ((N : ℤ) : ZMod ((p.1 : ℕ) ^ e p.1)) = 0
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact Finset.dvd_prod_of_mem (fun q : F.1 ↦ (q.1 : ℕ) ^ e q.1) (Finset.mem_univ p)

end SolidStage

/-- Transition homomorphism `SolidStage J K e F₁ →+* SolidStage J K e F₂` for `F₁ ≤ F₂`. -/
noncomputable def solidStageMap (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {F₁ F₂ : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}} (h : F₁ ≤ F₂) :
    SolidStage J K e F₁ →+* SolidStage J K e F₂ :=
  RingHom.prod
    ((intInvPrimesMapOfSubset
      (Set.union_subset_union_right (J \ K) (Finset.coe_subset.mpr h))).comp
      (SolidStage.fst J K e F₁))
    (RingHom.pi fun p : F₂.1 ↦
      if hp : p.1 ∈ F₁.1 then
        SolidStage.snd J K e F₁ ⟨p.1, hp⟩
      else
        (intInvPrimesToZMod
          (fun hmem : p.1 ∈ (J \ K) ∪ (F₁.1 : Set Nat.Primes) ↦
            hmem.elim (fun hJK ↦ hJK.2 (F₂.2 p.2)) hp) (e p.1)).comp
          (SolidStage.fst J K e F₁))

@[simp]
theorem solidStageMap_fst (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {F₁ F₂ : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}} (h : F₁ ≤ F₂)
    (z : SolidStage J K e F₁) :
    SolidStage.fst J K e F₂ (solidStageMap J K e h z) =
      intInvPrimesMapOfSubset (Set.union_subset_union_right (J \ K) (Finset.coe_subset.mpr h))
        (SolidStage.fst J K e F₁ z) := by rfl

@[simp]
theorem solidStageMap_snd_of_mem (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {F₁ F₂ : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}} (h : F₁ ≤ F₂)
    (z : SolidStage J K e F₁) {p : F₂.1} (hp : p.1 ∈ F₁.1) :
    SolidStage.snd J K e F₂ p (solidStageMap J K e h z) =
      SolidStage.snd J K e F₁ ⟨p.1, hp⟩ z :=
  RingHom.congr_fun (IsSolid.ringHom_ext
    ((SolidStage.snd J K e F₂ p).comp (solidStageMap J K e h))
    (SolidStage.snd J K e F₁ ⟨p.1, hp⟩)) z

@[simp]
theorem solidStageMap_snd_of_notMem (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {F₁ F₂ : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}} (h : F₁ ≤ F₂)
    (z : SolidStage J K e F₁) {p : F₂.1} (hp : p.1 ∉ F₁.1) :
    SolidStage.snd J K e F₂ p (solidStageMap J K e h z) =
      intInvPrimesToZMod
        (fun hmem : p.1 ∈ (J \ K) ∪ (F₁.1 : Set Nat.Primes) ↦
          hmem.elim (fun hJK ↦ hJK.2 (F₂.2 p.2)) hp) (e p.1)
        (SolidStage.fst J K e F₁ z) :=
  RingHom.congr_fun (IsSolid.ringHom_ext
    ((SolidStage.snd J K e F₂ p).comp (solidStageMap J K e h))
    ((intInvPrimesToZMod
      (fun hmem : p.1 ∈ (J \ K) ∪ (F₁.1 : Set Nat.Primes) ↦
        hmem.elim (fun hJK ↦ hJK.2 (F₂.2 p.2)) hp) (e p.1)).comp
      (SolidStage.fst J K e F₁))) z

/-- Every transition homomorphism `Ring.solidStageMap J K e h` is injective. -/
theorem solidStageMap_injective (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {F₁ F₂ : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}} (h : F₁ ≤ F₂) :
    Function.Injective (solidStageMap J K e h) := by
  intro z₁ z₂ hz
  refine SolidStage.ext ?_ fun p ↦ ?_
  · exact intInvPrimesMapOfSubset_injective _ (by
      simpa only [solidStageMap_fst] using congrArg (SolidStage.fst J K e F₂) hz)
  · have hp := congrArg (SolidStage.snd J K e F₂ ⟨p.1, h p.2⟩) hz
    rwa [solidStageMap_snd_of_mem J K e h z₁ (p := ⟨p.1, h p.2⟩) p.2,
      solidStageMap_snd_of_mem J K e h z₂ (p := ⟨p.1, h p.2⟩) p.2] at hp

/-- `Ring.solidStageMap` forms a directed system of commutative rings. -/
instance instDirectedSystemSolidStage (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) :
    DirectedSystem (SolidStage J K e) (fun _ _ h ↦ solidStageMap J K e h) where
  map_self _ z := RingHom.congr_fun
    (IsSolid.ringHom_ext (solidStageMap J K e (le_refl _)) (RingHom.id _)) z
  map_map _ _ _ h₁₂ h₂₃ z := RingHom.congr_fun
    (IsSolid.ringHom_ext ((solidStageMap J K e h₂₃).comp (solidStageMap J K e h₁₂))
      (solidStageMap J K e (h₁₂.trans h₂₃))) z

private theorem solidStageIdx_nonempty (K : Set Nat.Primes) :
    Nonempty {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K} := ⟨⟨∅, by simp⟩⟩

private theorem solidStageIdx_isDirectedOrder (K : Set Nat.Primes) :
    IsDirectedOrder {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K} :=
  ⟨fun F₁ F₂ ↦ ⟨⟨F₁.1 ∪ F₂.1, by simp [F₁.2, F₂.2]⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩⟩

/-- Canonical Type (4) solid ring `PaperLib.Ring.SolidColimit J K e`, defined as the directed
colimit of `PaperLib.Ring.SolidStage J K e F` over all finite subsets `F ⊆ K`. -/
@[expose] def SolidColimit (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) : Type :=
  Ring.DirectLimit (SolidStage J K e) (fun _ _ h ↦ solidStageMap J K e h)

namespace SolidColimit

/-- Commutative ring structure on `PaperLib.Ring.SolidColimit J K e`. -/
noncomputable instance instCommRing (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) :
    CommRing (SolidColimit J K e) :=
  inferInstanceAs (CommRing
    (Ring.DirectLimit (SolidStage J K e) (fun _ _ h ↦ solidStageMap J K e h)))

/-- Every `Ring.SolidColimit J K e` is a solid commutative ring. -/
instance instIsSolid (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) :
    IsSolid (SolidColimit J K e) :=
  inferInstanceAs (IsSolid
    (Ring.DirectLimit (SolidStage J K e) (fun _ _ h ↦ solidStageMap J K e h)))

/-- Canonical injection from stage `F` into `Ring.SolidColimit J K e`. -/
noncomputable def of (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) :
    SolidStage J K e F →+* SolidColimit J K e :=
  Ring.DirectLimit.of (SolidStage J K e) (fun _ _ h ↦ solidStageMap J K e h) F

@[simp]
theorem of_solidStageMap (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {F₁ F₂ : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}} (h : F₁ ≤ F₂)
    (z : SolidStage J K e F₁) :
    of J K e F₂ (solidStageMap J K e h z) = of J K e F₁ z :=
  Ring.DirectLimit.of_f h z

/-- Every element of `Ring.SolidColimit J K e` comes from some finite stage `F ⊆ K`. -/
theorem exists_of {J K : Set Nat.Primes} {e : Nat.Primes → ℕ} (z : SolidColimit J K e) :
    ∃ (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) (x : SolidStage J K e F),
      of J K e F x = z :=
  have := solidStageIdx_nonempty K
  have := solidStageIdx_isDirectedOrder K
  Ring.DirectLimit.exists_of z

/-- Every stage map `SolidColimit.of J K e F` is injective. -/
theorem of_injective (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) :
    Function.Injective (of J K e F) :=
  have := solidStageIdx_isDirectedOrder K
  Ring.DirectLimit.of_injective (fun _ _ h ↦ solidStageMap J K e h)
    (fun _ _ h ↦ solidStageMap_injective J K e h) F

/-- Universal lift out of `Ring.SolidColimit J K e` (stage compatibility automatic via solidity).
-/
noncomputable def liftOfStage {J K : Set Nat.Primes} {e : Nat.Primes → ℕ} {P : Type u}
    [CommRing P] (g : ∀ F, SolidStage J K e F →+* P) : SolidColimit J K e →+* P :=
  Ring.DirectLimit.lift (SolidStage J K e) (fun _ _ h ↦ solidStageMap J K e h) P g
    fun F₁ F₂ h x ↦ RingHom.congr_fun
      (IsSolid.ringHom_ext ((g F₂).comp (solidStageMap J K e h)) (g F₁)) x

@[simp]
theorem liftOfStage_of {J K : Set Nat.Primes} {e : Nat.Primes → ℕ} {P : Type u} [CommRing P]
    (g : ∀ F, SolidStage J K e F →+* P)
    (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) (x : SolidStage J K e F) :
    liftOfStage g (of J K e F x) = g F x := by
  unfold liftOfStage of
  exact Ring.DirectLimit.lift_of _ _ _ _ _

/-- If every stage map `g F` is injective, then `SolidColimit.liftOfStage g` is injective. -/
theorem liftOfStage_injective {J K : Set Nat.Primes} {e : Nat.Primes → ℕ} {P : Type u}
    [CommRing P] (g : ∀ F, SolidStage J K e F →+* P)
    (hg : ∀ F, Function.Injective (g F)) :
    Function.Injective (liftOfStage g) := by
  have := solidStageIdx_nonempty K
  have := solidStageIdx_isDirectedOrder K
  exact Ring.DirectLimit.lift_injective _ _ _ hg

/-- Canonical projection `SolidColimit J K e →+* IntInvPrimes J` when `K ⊆ J`. -/
noncomputable def toIntInvPrimes {J K : Set Nat.Primes} (hKJ : K ⊆ J) (e : Nat.Primes → ℕ) :
    SolidColimit J K e →+* IntInvPrimes J :=
  liftOfStage fun F ↦
    (intInvPrimesMapOfSubset (Set.union_subset Set.sdiff_subset (F.2.trans hKJ))).comp
      (SolidStage.fst J K e F)

@[simp]
theorem toIntInvPrimes_of {J K : Set Nat.Primes} (hKJ : K ⊆ J) (e : Nat.Primes → ℕ)
    (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) (z : SolidStage J K e F) :
    toIntInvPrimes hKJ e (of J K e F z) =
      intInvPrimesMapOfSubset (Set.union_subset Set.sdiff_subset (F.2.trans hKJ))
        (SolidStage.fst J K e F z) :=
  liftOfStage_of _ F z

private theorem exists_finset_mem_primeSubmonoid {J K : Set Nat.Primes} {m : ℤ}
    (hm : m ∈ primeSubmonoid J) :
    ∃ F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K},
      m ∈ primeSubmonoid ((J \ K) ∪ (F.1 : Set Nat.Primes)) := by
  rw [primeSubmonoid_def] at hm
  refine Submonoid.closure_induction ?_ ⟨⟨∅, by simp⟩, (primeSubmonoid _).one_mem⟩ ?_ hm
  · rintro _ ⟨p, hpJ, rfl⟩
    by_cases hpK : p ∈ K
    · exact ⟨⟨{p}, Finset.singleton_subset_set_iff.mpr hpK⟩,
        prime_mem_primeSubmonoid (Or.inr (Finset.mem_singleton_self p))⟩
    · exact ⟨⟨∅, by simp⟩, prime_mem_primeSubmonoid (Or.inl ⟨hpJ, hpK⟩)⟩
  · rintro a b _ _ ⟨F₁, ha⟩ ⟨F₂, hb⟩
    refine ⟨⟨F₁.1 ∪ F₂.1, by simp [F₁.2, F₂.2]⟩, (primeSubmonoid _).mul_mem ?_ ?_⟩
    · exact primeSubmonoid_mono
        (Set.union_subset_union_right _ (Finset.coe_subset.mpr Finset.subset_union_left)) ha
    · exact primeSubmonoid_mono
        (Set.union_subset_union_right _ (Finset.coe_subset.mpr Finset.subset_union_right)) hb

/-- `SolidColimit.toIntInvPrimes hKJ e` is surjective. -/
theorem toIntInvPrimes_surjective {J K : Set Nat.Primes} (hKJ : K ⊆ J) (e : Nat.Primes → ℕ) :
    Function.Surjective (toIntInvPrimes hKJ e) := by
  intro w
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (primeSubmonoid J) w
  dsimp only at hs
  obtain ⟨F, hsF⟩ := exists_finset_mem_primeSubmonoid (K := K) s.2
  let xF : IntInvPrimes ((J \ K) ∪ (F.1 : Set Nat.Primes)) := IsLocalization.mk' _ a ⟨s.1, hsF⟩
  refine ⟨of J K e F (SolidStage.mk xF 0), ?_⟩
  rw [toIntInvPrimes_of, SolidStage.fst_mk]
  obtain ⟨u, hu⟩ := IsLocalization.map_units (IntInvPrimes J) s
  apply (Units.mul_left_inj u).mp
  have hsub : (J \ K) ∪ (F.1 : Set Nat.Primes) ⊆ J :=
    Set.union_subset Set.sdiff_subset (F.2.trans hKJ)
  have hxF : xF * algebraMap ℤ _ s.1 = algebraMap ℤ _ a :=
    IsLocalization.mk'_spec _ a ⟨s.1, hsF⟩
  rw [hu, hs, ← intInvPrimesMapOfSubset_algebraMap hsub s.1, ← map_mul, hxF,
    intInvPrimesMapOfSubset_algebraMap]

/-- Canonical torsion idempotent `f_q` in `SolidColimit J K e` at a prime `q ∈ K`. -/
noncomputable def idem (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) (q : Nat.Primes) (hq : q ∈ K) :
    SolidColimit J K e :=
  of J K e ⟨{q}, Finset.singleton_subset_set_iff.mpr hq⟩ (SolidStage.mk 0 1)

/-- Definitional unfolding of `SolidColimit.idem`. -/
theorem idem_def (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) (q : Nat.Primes) (hq : q ∈ K) :
    idem J K e q hq =
      of J K e ⟨{q}, Finset.singleton_subset_set_iff.mpr hq⟩ (SolidStage.mk 0 1) := by
  rfl

/-- `SolidColimit.idem J K e q hq` is an idempotent element. -/
theorem isIdempotentElem_idem (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) (q : Nat.Primes)
    (hq : q ∈ K) : IsIdempotentElem (idem J K e q hq) := by
  change idem J K e q hq * idem J K e q hq = idem J K e q hq
  rw [idem, ← map_mul, SolidStage.mk_mul_mk, zero_mul, one_mul]

/-- Distinct primes `q₁ ≠ q₂` in `K` yield orthogonal idempotents in `SolidColimit J K e`. -/
theorem idem_mul_idem_of_ne (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    {q₁ q₂ : Nat.Primes} (hq₁ : q₁ ∈ K) (hq₂ : q₂ ∈ K) (hne : q₁ ≠ q₂) :
    idem J K e q₁ hq₁ * idem J K e q₂ hq₂ = 0 := by
  let F₁ : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K} :=
    ⟨{q₁}, Finset.singleton_subset_set_iff.mpr hq₁⟩
  let F₂ : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K} :=
    ⟨{q₂}, Finset.singleton_subset_set_iff.mpr hq₂⟩
  let F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K} :=
    ⟨{q₁, q₂}, fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp2
      · exact hq₁
      · exact Finset.mem_singleton.mp hp2 ▸ hq₂⟩
  have h1 : F₁ ≤ F := fun p hp ↦ Finset.mem_singleton.mp hp ▸ Finset.mem_insert_self q₁ {q₂}
  have h2 : F₂ ≤ F :=
    fun p hp ↦ Finset.mem_singleton.mp hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
  rw [idem, idem, ← of_solidStageMap J K e h1, ← of_solidStageMap J K e h2, ← map_mul]
  suffices solidStageMap J K e h1 (SolidStage.mk (F := F₁) 0 1) *
      solidStageMap J K e h2 (SolidStage.mk (F := F₂) 0 1) = 0 by rw [this, map_zero]
  refine SolidStage.ext ?_ fun ⟨p, hp⟩ ↦ ?_
  · simp only [map_mul, map_zero, solidStageMap_fst, SolidStage.fst_mk, mul_zero]
  · simp only [map_mul, map_zero]
    rcases Finset.mem_insert.mp hp with rfl | hp2
    · have hp' : p ∉ F₂.1 := by simp [F₂, hne]
      rw [solidStageMap_snd_of_notMem J K e h2 _ hp', SolidStage.fst_mk, map_zero, mul_zero]
    · obtain rfl := Finset.mem_singleton.mp hp2
      have hp' : p ∉ F₁.1 := by simp [F₁, hne.symm]
      rw [solidStageMap_snd_of_notMem J K e h1 _ hp', SolidStage.fst_mk, map_zero, zero_mul]

/-- Canonical surjective projection `SolidColimit J K e →+* ZMod (q ^ e q)` for `q ∈ K`. -/
noncomputable def toZModAtMemK (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) (q : Nat.Primes)
    (hq : q ∈ K) : SolidColimit J K e →+* ZMod ((q : ℕ) ^ e q) :=
  liftOfStage fun F ↦
    if hqF : q ∈ F.1 then
      SolidStage.snd J K e F ⟨q, hqF⟩
    else
      (intInvPrimesToZMod
        (fun hmem : q ∈ (J \ K) ∪ (F.1 : Set Nat.Primes) ↦
          hmem.elim (fun hJK ↦ hJK.2 hq) hqF) (e q)).comp
        (SolidStage.fst J K e F)

@[simp]
theorem toZModAtMemK_of_mem (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) (q : Nat.Primes)
    (hq : q ∈ K) (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) (hqF : q ∈ F.1)
    (z : SolidStage J K e F) :
    toZModAtMemK J K e q hq (of J K e F z) = SolidStage.snd J K e F ⟨q, hqF⟩ z := by
  simp only [toZModAtMemK, liftOfStage_of, hqF, ↓reduceDIte]

@[simp]
theorem toZModAtMemK_of_notMem (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) (q : Nat.Primes)
    (hq : q ∈ K) (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K}) (hqF : q ∉ F.1)
    (z : SolidStage J K e F) :
    toZModAtMemK J K e q hq (of J K e F z) =
      intInvPrimesToZMod
        (fun hmem : q ∈ (J \ K) ∪ (F.1 : Set Nat.Primes) ↦
          hmem.elim (fun hJK ↦ hJK.2 hq) hqF) (e q)
        (SolidStage.fst J K e F z) := by
  simp only [toZModAtMemK, liftOfStage_of, hqF, ↓reduceDIte, RingHom.comp_apply]

@[simp]
theorem toZModAtMemK_idem_self (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) (q : Nat.Primes)
    (hq : q ∈ K) : toZModAtMemK J K e q hq (idem J K e q hq) = 1 := by
  rw [idem, toZModAtMemK_of_mem _ _ _ _ _ _ (Finset.mem_singleton_self q), SolidStage.snd_mk]
  rfl

/-- `SolidColimit.toZModAtMemK J K e q hq` is surjective for every `q ∈ K`. -/
theorem toZModAtMemK_surjective (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) (q : Nat.Primes)
    (hq : q ∈ K) : Function.Surjective (toZModAtMemK J K e q hq) := fun y ↦ by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
  refine ⟨of J K e ⟨{q}, Finset.singleton_subset_set_iff.mpr hq⟩
    (SolidStage.mk 0 fun _ ↦ a), ?_⟩
  rw [toZModAtMemK_of_mem _ _ _ _ _ _ (Finset.mem_singleton_self q), SolidStage.snd_mk]

/-- Evaluating `toZModAtMemK` at `q ∈ K` gives `0` iff multiplying by `idem q` gives `0`. -/
theorem toZModAtMemK_eq_zero_iff_mul_idem_eq_zero (J K : Set Nat.Primes) (e : Nat.Primes → ℕ)
    (q : Nat.Primes) (hq : q ∈ K) (z : SolidColimit J K e) :
    toZModAtMemK J K e q hq z = 0 ↔ z * idem J K e q hq = 0 := by
  obtain ⟨F, w, rfl⟩ := exists_of z
  let Fq : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K} :=
    ⟨{q}, Finset.singleton_subset_set_iff.mpr hq⟩
  let F' : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K} :=
    ⟨insert q F.1, fun p hp ↦ (Finset.mem_insert.mp hp).elim (· ▸ hq) (F.2 ·)⟩
  have hFF' : F ≤ F' := Finset.subset_insert q F.1
  have hqF' : Fq ≤ F' := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self q F.1)
  have hq_mem : q ∈ F'.1 := Finset.mem_insert_self q F.1
  rw [← of_solidStageMap J K e hFF' w, idem,
    ← of_solidStageMap J K e hqF' (SolidStage.mk (F := Fq) 0 1), ← map_mul,
    toZModAtMemK_of_mem J K e q hq F' hq_mem, ← map_zero (of J K e F'),
    (of_injective J K e F').eq_iff]
  refine ⟨fun h0 ↦ SolidStage.ext ?_ fun ⟨p, hp⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · simp only [map_mul, map_zero, solidStageMap_fst, SolidStage.fst_mk, mul_zero]
  · simp only [map_mul, map_zero]
    by_cases hpq : p = q
    · subst hpq; rw [h0, zero_mul]
    · have hp' : p ∉ Fq.1 := by simp [Fq, hpq]
      rw [solidStageMap_snd_of_notMem J K e hqF' _ hp', SolidStage.fst_mk, map_zero, mul_zero]
  · have hq0 := congrArg (SolidStage.snd J K e F' ⟨q, hq_mem⟩) h0
    rw [map_mul, map_zero, solidStageMap_snd_of_mem J K e hqF' (p := ⟨q, hq_mem⟩) _
      (Finset.mem_singleton_self q), SolidStage.snd_mk, Pi.one_apply, mul_one] at hq0
    exact hq0

/-- The kernel of `toZModAtMemK J K e q hq` is generated by `1 - idem J K e q hq`. -/
theorem ker_toZModAtMemK (J K : Set Nat.Primes) (e : Nat.Primes → ℕ) (q : Nat.Primes)
    (hq : q ∈ K) :
    RingHom.ker (toZModAtMemK J K e q hq) = Ideal.span {1 - idem J K e q hq} := by
  ext z
  rw [RingHom.mem_ker, toZModAtMemK_eq_zero_iff_mul_idem_eq_zero, Ideal.mem_span_singleton]
  refine ⟨fun hz ↦ ⟨z, by rw [sub_mul, one_mul, mul_comm (idem J K e q hq) z, hz, sub_zero]⟩, ?_⟩
  rintro ⟨r, rfl⟩
  have hf : idem J K e q hq * idem J K e q hq = idem J K e q hq := isIdempotentElem_idem J K e q hq
  calc (1 - idem J K e q hq) * r * idem J K e q hq
      = r * (idem J K e q hq - idem J K e q hq * idem J K e q hq) := by ring
    _ = 0 := by rw [hf, sub_self, mul_zero]

/-- The kernel of `toIntInvPrimes hKJ e` is the ideal generated by `{idem J K e q hq | q ∈ K}`. -/
theorem ker_toIntInvPrimes {J K : Set Nat.Primes} (hKJ : K ⊆ J) (e : Nat.Primes → ℕ) :
    RingHom.ker (toIntInvPrimes hKJ e) =
      Ideal.span {f : SolidColimit J K e | ∃ (q : Nat.Primes) (hq : q ∈ K),
        f = idem J K e q hq} := by
  classical
  apply le_antisymm
  · intro z hz
    rw [RingHom.mem_ker] at hz
    obtain ⟨F, w, rfl⟩ := exists_of z
    rw [toIntInvPrimes_of] at hz
    have hw1 : SolidStage.fst J K e F w = 0 :=
      intInvPrimesMapOfSubset_injective _ (hz.trans (map_zero _).symm)
    let Fp (p : F.1) : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ K} :=
      ⟨{p.1}, Finset.singleton_subset_set_iff.mpr (F.2 p.2)⟩
    have hp_le (p : F.1) : Fp p ≤ F := Finset.singleton_subset_iff.mpr p.2
    let liftInt (p : F.1) : ℤ :=
      Classical.choose (ZMod.intCast_surjective (SolidStage.snd J K e F p w))
    have hliftInt (p : F.1) :
        (liftInt p : ZMod ((p.1 : ℕ) ^ e p.1)) = SolidStage.snd J K e F p w :=
      Classical.choose_spec (ZMod.intCast_surjective (SolidStage.snd J K e F p w))
    have hsum : of J K e F w =
        ∑ p : F.1, (liftInt p : SolidColimit J K e) * idem J K e p.1 (F.2 p.2) := by
      have hterm : ∀ p : F.1,
          (liftInt p : SolidColimit J K e) * idem J K e p.1 (F.2 p.2) =
          of J K e F ((liftInt p : SolidStage J K e F) *
            solidStageMap J K e (hp_le p) (SolidStage.mk (F := Fp p) 0 1)) := fun p ↦ by
        rw [idem, ← of_solidStageMap J K e (hp_le p), ← map_intCast (of J K e F), ← map_mul]
      simp_rw [hterm, ← map_sum]
      congr 1
      refine SolidStage.ext ?_ fun q ↦ ?_
      · simp only [hw1, map_sum, map_mul, solidStageMap_fst, SolidStage.fst_mk, map_zero,
          mul_zero, Finset.sum_const_zero]
      · rw [map_sum, Finset.sum_eq_single q]
        · rw [map_mul, map_intCast,
            solidStageMap_snd_of_mem J K e (hp_le q) (p := q) _ (Finset.mem_singleton_self q.1),
            SolidStage.snd_mk, Pi.one_apply, mul_one, hliftInt]
        · intro p _ hpq
          have hqp : q.1 ≠ p.1 := fun h ↦ hpq (Subtype.ext h.symm)
          have hnot : q.1 ∉ (Fp p).1 := by simp [Fp, hqp]
          rw [map_mul, solidStageMap_snd_of_notMem J K e (hp_le p) (p := q) _ hnot,
            SolidStage.fst_mk, map_zero, mul_zero]
        · intro hq_abs; exact absurd (Finset.mem_univ q) hq_abs
    rw [hsum]
    exact Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p.1, F.2 p.2, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, idem, toIntInvPrimes_of, SolidStage.fst_mk, map_zero]

end SolidColimit

/-- When `K = ∅`, `Ring.SolidColimit J ∅ e` reduces canonically to `Ring.IntInvPrimes J`. -/
noncomputable def solidColimitEmptyEquiv (J : Set Nat.Primes) (e : Nat.Primes → ℕ) :
    SolidColimit J ∅ e ≃+* IntInvPrimes J :=
  let F₀ : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ ∅} := ⟨∅, by simp⟩
  IsSolid.ringEquivOfRingHom
    (SolidColimit.toIntInvPrimes (Set.empty_subset J) e)
    ((SolidColimit.of J ∅ e F₀).comp
      (RingHom.prod (intInvPrimesMapOfSubset (by simp [F₀]))
        (RingHom.pi fun p : F₀.1 ↦ False.elim (Finset.notMem_empty p.1 p.2))))

/-- When `K = F₀` is a finite subset of `J`, `Ring.SolidColimit J F₀ e` is canonically
ring-isomorphic to `IntInvPrimes J × ZMod (∏ p : F₀, p ^ e p)`. -/
noncomputable def solidColimitFinsetEquiv (J : Set Nat.Primes) (F₀ : Finset Nat.Primes)
    (hF₀ : (F₀ : Set Nat.Primes) ⊆ J) (e : Nat.Primes → ℕ) :
    SolidColimit J (F₀ : Set Nat.Primes) e ≃+*
      IntInvPrimes J × ZMod (∏ p : F₀, (p.1 : ℕ) ^ e p.1) := by
  let topF : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ (F₀ : Set Nat.Primes)} :=
    ⟨F₀, Set.Subset.rfl⟩
  let eColimStage : SolidColimit J (F₀ : Set Nat.Primes) e ≃+*
      SolidStage J (F₀ : Set Nat.Primes) e topF :=
    IsSolid.ringEquivOfRingHom
      (SolidColimit.liftOfStage fun F ↦
        solidStageMap J (F₀ : Set Nat.Primes) e (Finset.coe_subset.mp F.2))
      (SolidColimit.of J (F₀ : Set Nat.Primes) e topF)
  exact eColimStage.trans
    ((intInvPrimesEquivOfEq (Set.sdiff_union_of_subset hF₀)).prodCongr
      (SolidStage.torsionEquivZMod F₀ e).symm)

/-! ### Sequential tower presentation `Ring.SolidTowerColimit` -/

/-- Stage `n` of the sequential tower presentation of a Type (4) solid ring along an enumeration
`q : ℕ → Nat.Primes`:
`IntInvPrimes ((J \ range q) ∪ q '' {i | i < n}) × ∀ i : Fin n, ZMod (q i ^ e i)`. -/
@[expose] def SolidTowerStage (J : Set Nat.Primes) (q : ℕ → Nat.Primes) (e : ℕ → ℕ) (n : ℕ) :
    Type :=
  IntInvPrimes ((J \ Set.range q) ∪ (q '' {i : ℕ | i < n})) ×
    (∀ i : Fin n, ZMod ((q i : ℕ) ^ e i))

namespace SolidTowerStage

/-- Commutative ring structure on `PaperLib.Ring.SolidTowerStage J q e n`. -/
instance instCommRing (J : Set Nat.Primes) (q : ℕ → Nat.Primes) (e : ℕ → ℕ) (n : ℕ) :
    CommRing (SolidTowerStage J q e n) :=
  inferInstanceAs (CommRing
    (IntInvPrimes ((J \ Set.range q) ∪ (q '' {i : ℕ | i < n})) ×
      (∀ i : Fin n, ZMod ((q i : ℕ) ^ e i))))

/-- Distinct indices in `Fin n` give coprime prime powers along an injective `q`. -/
theorem pairwise_coprime_fin {q : ℕ → Nat.Primes} (hq : Function.Injective q)
    (e : ℕ → ℕ) (n : ℕ) :
    Pairwise (Nat.Coprime on fun i : Fin n ↦ (q i : ℕ) ^ e i) := fun i j hij ↦
  ((Nat.coprime_primes (q i).prop (q j).prop).mpr
    fun h ↦ hij (Fin.ext (hq (Subtype.ext h)))).pow (e i) (e j)

/-- When `q` is injective, every `SolidTowerStage J q e n` is a solid commutative ring. -/
theorem isSolid (J : Set Nat.Primes) {q : ℕ → Nat.Primes} (hq : Function.Injective q)
    (e : ℕ → ℕ) (n : ℕ) : IsSolid (SolidTowerStage J q e n) := by
  let N : ℕ := ∏ i : Fin n, (q i : ℕ) ^ e i
  have hN_pos : 0 < N := Finset.prod_pos fun i _ ↦ pow_pos (q i).prop.pos _
  have hR₂ : IsSolid (∀ i : Fin n, ZMod ((q i : ℕ) ^ e i)) :=
    IsSolid.of_ringEquiv (ZMod.prodEquivPi _ (pairwise_coprime_fin hq e n))
  refine @IsSolid.prod_of_isUnit_of_eq_zero _ _ _ _ inferInstance hR₂ ⟨(N : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast, IntInvPrimes.isUnit_natCast_iff]
    refine ⟨hN_pos, fun p hp ↦ Or.inr ?_⟩
    obtain ⟨i, -, hpi⟩ := Prime.exists_mem_finset_dvd p.prop.prime hp
    exact ⟨i, i.2, (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq p.prop (q i).prop).mp (p.prop.dvd_of_dvd_pow hpi))).symm⟩
  · ext i
    change ((N : ℤ) : ZMod ((q i : ℕ) ^ e i)) = 0
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact Finset.dvd_prod_of_mem (fun j : Fin n ↦ (q j : ℕ) ^ e j) (Finset.mem_univ i)

end SolidTowerStage

/-- Transition map `SolidTowerStage J q e m →+* SolidTowerStage J q e n` for `m ≤ n` along an
injective sequence `q : ℕ → Nat.Primes`. -/
noncomputable def solidTowerStageMap (J : Set Nat.Primes) {q : ℕ → Nat.Primes}
    (hq : Function.Injective q) (e : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    SolidTowerStage J q e m →+* SolidTowerStage J q e n :=
  RingHom.prod
    ((intInvPrimesMapOfSubset
      (Set.union_subset_union_right _ (Set.image_mono fun _ hi ↦ lt_of_lt_of_le hi h))).comp
      (RingHom.fst _ _))
    (RingHom.pi fun i : Fin n ↦
      if hi : (i : ℕ) < m then
        (Pi.evalRingHom (fun j : Fin m ↦ ZMod ((q j : ℕ) ^ e j)) ⟨i, hi⟩).comp (RingHom.snd _ _)
      else
        (intInvPrimesToZMod
          (fun hqi : q i ∈ (J \ Set.range q) ∪ (q '' {j : ℕ | j < m}) ↦
            hqi.elim (fun hnr ↦ hnr.2 ⟨i, rfl⟩) fun ⟨_, hj, hjq⟩ ↦ hi (hq hjq ▸ hj))
          (e i)).comp (RingHom.fst _ _))

/-- `Ring.solidTowerStageMap J hq e` forms a directed system of commutative rings. -/
theorem directedSystem_solidTowerStage (J : Set Nat.Primes) {q : ℕ → Nat.Primes}
    (hq : Function.Injective q) (e : ℕ → ℕ) :
    DirectedSystem (SolidTowerStage J q e) (fun _ _ h ↦ solidTowerStageMap J hq e h) where
  map_self _ z := RingHom.congr_fun
    (@IsSolid.ringHom_ext _ _ _ _ (SolidTowerStage.isSolid J hq e _)
      (solidTowerStageMap J hq e (le_refl _)) (RingHom.id _)) z
  map_map _ _ _ h₁₂ h₂₃ z := RingHom.congr_fun
    (@IsSolid.ringHom_ext _ _ _ _ (SolidTowerStage.isSolid J hq e _)
      ((solidTowerStageMap J hq e h₂₃).comp (solidTowerStageMap J hq e h₁₂))
      (solidTowerStageMap J hq e (h₁₂.trans h₂₃))) z

/-- Sequential tower colimit `PaperLib.Ring.SolidTowerColimit J q hq e` over `ℕ`. -/
@[expose] def SolidTowerColimit (J : Set Nat.Primes) (q : ℕ → Nat.Primes)
    (hq : Function.Injective q) (e : ℕ → ℕ) : Type :=
  Ring.DirectLimit (SolidTowerStage J q e) (fun _ _ h ↦ solidTowerStageMap J hq e h)

namespace SolidTowerColimit

/-- Commutative ring structure on `PaperLib.Ring.SolidTowerColimit J q hq e`. -/
noncomputable instance instCommRing (J : Set Nat.Primes) (q : ℕ → Nat.Primes)
    (hq : Function.Injective q) (e : ℕ → ℕ) : CommRing (SolidTowerColimit J q hq e) :=
  inferInstanceAs (CommRing
    (Ring.DirectLimit (SolidTowerStage J q e) (fun _ _ h ↦ solidTowerStageMap J hq e h)))

/-- Every `Ring.SolidTowerColimit J q hq e` is a solid commutative ring. -/
instance instIsSolid (J : Set Nat.Primes) (q : ℕ → Nat.Primes) (hq : Function.Injective q)
    (e : ℕ → ℕ) : IsSolid (SolidTowerColimit J q hq e) :=
  have : ∀ n, IsSolid (SolidTowerStage J q e n) := SolidTowerStage.isSolid J hq e
  inferInstanceAs (IsSolid
    (Ring.DirectLimit (SolidTowerStage J q e) (fun _ _ h ↦ solidTowerStageMap J hq e h)))

/-- Canonical map from stage `n` into `Ring.SolidTowerColimit J q hq e`. -/
noncomputable def of (J : Set Nat.Primes) (q : ℕ → Nat.Primes) (hq : Function.Injective q)
    (e : ℕ → ℕ) (n : ℕ) : SolidTowerStage J q e n →+* SolidTowerColimit J q hq e :=
  Ring.DirectLimit.of (SolidTowerStage J q e) (fun _ _ h ↦ solidTowerStageMap J hq e h) n

/-- Universal lift out of `Ring.SolidTowerColimit J q hq e` (compatibility automatic via solidity).
-/
noncomputable def liftOfStage {J : Set Nat.Primes} {q : ℕ → Nat.Primes}
    (hq : Function.Injective q) {e : ℕ → ℕ} {P : Type u} [CommRing P]
    (g : ∀ n, SolidTowerStage J q e n →+* P) :
    SolidTowerColimit J q hq e →+* P :=
  Ring.DirectLimit.lift (SolidTowerStage J q e) (fun _ _ h ↦ solidTowerStageMap J hq e h) P g
    fun m n h x ↦ RingHom.congr_fun
      (@IsSolid.ringHom_ext _ _ _ _ (SolidTowerStage.isSolid J hq e m)
        ((g n).comp (solidTowerStageMap J hq e h)) (g m)) x

end SolidTowerColimit

/-- Canonical ring isomorphism between the finite-subset colimit `SolidColimit J (Set.range q) e'`
and the sequential tower colimit `SolidTowerColimit J q hq (fun i ↦ e' (q i))` for any injective
sequence `q : ℕ → Nat.Primes`. -/
noncomputable def solidColimitEquivTower (J : Set Nat.Primes) (q : ℕ → Nat.Primes)
    (hq : Function.Injective q) (e' : Nat.Primes → ℕ) :
    SolidColimit J (Set.range q) e' ≃+* SolidTowerColimit J q hq (fun i ↦ e' (q i)) := by
  classical
  let Fn (n : ℕ) : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ Set.range q} :=
    ⟨(Finset.range n).image q, fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨i, -, rfl⟩; exact ⟨i, rfl⟩⟩
  have hFn_set (n : ℕ) : ((Fn n).1 : Set Nat.Primes) = q '' {i : ℕ | i < n} := by
    ext p; simp [Fn]
  let towerToColimStage (n : ℕ) :
      SolidTowerStage J q (fun i ↦ e' (q i)) n →+* SolidColimit J (Set.range q) e' :=
    (SolidColimit.of J (Set.range q) e' (Fn n)).comp
      (RingHom.prod
        ((intInvPrimesMapOfSubset (by rw [hFn_set])).comp (RingHom.fst _ _))
        (RingHom.pi fun p : (Fn n).1 ↦
          let idx : ℕ := Classical.choose (Finset.mem_image.mp p.2)
          have hidx_lt : idx < n :=
            Finset.mem_range.mp (Classical.choose_spec (Finset.mem_image.mp p.2)).1
          have hidx_eq : q idx = p.1 := (Classical.choose_spec (Finset.mem_image.mp p.2)).2
          (ZMod.ringEquivCongr (by rw [hidx_eq])).toRingHom.comp
            ((Pi.evalRingHom (fun i : Fin n ↦ ZMod ((q i : ℕ) ^ e' (q i))) ⟨idx, hidx_lt⟩).comp
              (RingHom.snd _ _))))
  let colimStageToTower (F : {F : Finset Nat.Primes // (F : Set Nat.Primes) ⊆ Set.range q}) :
      SolidStage J (Set.range q) e' F →+* SolidTowerColimit J q hq (fun i ↦ e' (q i)) := by
    let idxOf (p : F.1) : ℕ := Classical.choose (F.2 p.2)
    let N : ℕ := F.1.attach.sup fun p ↦ idxOf p + 1
    have hF_sub : F ≤ Fn N := fun p hp ↦ Finset.mem_image.mpr
      ⟨idxOf ⟨p, hp⟩, Finset.mem_range.mpr <| Nat.lt_of_succ_le <|
        Finset.le_sup (f := fun r : F.1 ↦ idxOf r + 1) (Finset.mem_attach F.1 ⟨p, hp⟩),
        Classical.choose_spec (F.2 hp)⟩
    let fnToTowerN : SolidStage J (Set.range q) e' (Fn N) →+*
        SolidTowerStage J q (fun i ↦ e' (q i)) N :=
      RingHom.prod
        ((intInvPrimesMapOfSubset (by rw [hFn_set])).comp
          (SolidStage.fst J (Set.range q) e' (Fn N)))
        (RingHom.pi fun i : Fin N ↦
          SolidStage.snd J (Set.range q) e' (Fn N)
            ⟨q i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr i.2, rfl⟩⟩)
    exact (SolidTowerColimit.of J q hq (fun i ↦ e' (q i)) N).comp
      (fnToTowerN.comp (solidStageMap J (Set.range q) e' hF_sub))
  exact IsSolid.ringEquivOfRingHom
    (SolidColimit.liftOfStage colimStageToTower)
    (SolidTowerColimit.liftOfStage hq towerToColimStage)

end Ring

end PaperLib
