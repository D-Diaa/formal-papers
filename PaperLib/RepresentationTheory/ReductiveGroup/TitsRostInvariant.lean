module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.ClassicalTorsors
public import PaperLib.LinearAlgebra.RootSystem.TitsIndex
public import Mathlib.LinearAlgebra.RootSystem.RootPositive
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.GeneralLinearBaseChange

/-!
# Tits-Index Split-Rank Dictionary, Coroot Dynkin Indices, and Chevalley Torsor Invariants

Develops Tits-index split-rank characterizations, coroot Dynkin index multiplicativity, and
simply connected Chevalley coordinate Hopf algebras with unconditional `SL_n` and normalization
sharpness witnesses under standard Lean axioms:

1. **Tits-index dictionary extensions**:
   characterizations of `IsQuasiSplit` and `IsAnisotropic` via `anisotropicKernel`, the canonical
   split index `TauCeti.DynkinType.splitTitsIndex`, `relativeRank_le_rank`, and the splitness
   criterion `relativeRank_eq_rank_iff_isSplit`.
2. **Coroot Dynkin index multiplicativity**:
   `LinearMap.HasDynkinIndex` for Weyl-invariant symmetric bilinear forms, uniqueness, identity and
   composition multiplicativity, and evaluation `j = r ∈ {1, 2, 3}` on short and long coroot
   `SL₂`-subgroups of a `RootPairing`.
3. **Simply connected Chevalley coordinate Hopf algebras and `SL_n` / normalization witnesses**:
   universe-polymorphic `TauCeti.DynkinType.scChevalleyCoordHopfAlg` together with unconditional
   `SL_n` base-case and normalization-sharpness theorems proved under standard Lean axioms.

## Main declarations

* `TauCeti.DynkinType.TitsIndex.anisotropicKernel_eq_empty_iff_isQuasiSplit`,
  `TauCeti.DynkinType.TitsIndex.anisotropicKernel_eq_univ_iff_isAnisotropic`,
  `TauCeti.DynkinType.splitTitsIndex`, `TauCeti.DynkinType.TitsIndex.relativeRank_le_rank`,
  `TauCeti.DynkinType.TitsIndex.relativeRank_eq_rank_iff_isSplit`.
* `LinearMap.HasDynkinIndex`, `LinearMap.HasDynkinIndex.comp`, `LinearMap.sl2CorootForm`,
  `RootPairing.corootSubgroupMap`, `RootPairing.hasDynkinIndex_corootSubgroup`,
  `RootPairing.hasDynkinIndex_longCoroot_of_shortCoroot`.
* `TauCeti.DynkinType.rostOrder_one_pos`, `TauCeti.DynkinType.scChevalleyCoordHopfAlg`,
  `TauCeti.DynkinType.scChevalleyCoordHopfAlgBaseChangeIso`,
  `AlgebraicGeometry.normalizedInvariantsSlTorsorAddEquivZModOne`,
  `AlgebraicGeometry.cohomologicalInvariant_sl2_real_milnorKMod_addEquiv_zmod2`,
  `AlgebraicGeometry.exists_not_isNormalizedInvariant_scChevalley_real`.
-/

public section

/-! ### 1. Tits-Index Dictionary Extensions and Split-Rank Characterizations -/

namespace TauCeti.DynkinType.TitsIndex

variable {t : DynkinType}

/-- The semisimple anisotropic kernel of a Tits index `I` is empty iff `I` is quasi-split. -/
@[simp, grind =]
theorem anisotropicKernel_eq_empty_iff_isQuasiSplit (I : TitsIndex t) :
    I.anisotropicKernel = ∅ ↔ I.IsQuasiSplit := by
  rw [Finset.ext_iff, isQuasiSplit_iff, Finset.ext_iff]
  simp

/-- The semisimple anisotropic kernel of a Tits index `I` is all of `Finset.univ` iff `I` is
anisotropic. -/
@[simp, grind =]
theorem anisotropicKernel_eq_univ_iff_isAnisotropic (I : TitsIndex t) :
    I.anisotropicKernel = Finset.univ ↔ I.IsAnisotropic := by
  rw [Finset.ext_iff, isAnisotropic_iff, Finset.ext_iff]
  simp

end TauCeti.DynkinType.TitsIndex

namespace TauCeti.DynkinType

/-- The canonical split Tits index of Dynkin type `t` (`starAction = ⊥`, all vertices circled). -/
@[expose] def splitTitsIndex (t : DynkinType) : TitsIndex t :=
  innerTitsIndex t Finset.univ

theorem splitTitsIndex_def (t : DynkinType) :
    splitTitsIndex t = innerTitsIndex t Finset.univ := rfl

/-- `splitTitsIndex t` is split (`IsInner` and `IsQuasiSplit`). -/
theorem isSplit_splitTitsIndex (t : DynkinType) : (splitTitsIndex t).IsSplit :=
  (TitsIndex.isSplit_iff _).mpr ⟨rfl, rfl⟩

/-- `splitTitsIndex t` has outer degree `1`. -/
@[simp, grind =]
theorem outerDegree_splitTitsIndex (t : DynkinType) : (splitTitsIndex t).outerDegree = 1 :=
  (TitsIndex.isInner_iff_outerDegree_eq_one _).mp ((TitsIndex.isInner_iff _).mpr rfl)

/-- `splitTitsIndex t` has empty semisimple anisotropic kernel. -/
@[simp, grind =]
theorem anisotropicKernel_splitTitsIndex (t : DynkinType) :
    (splitTitsIndex t).anisotropicKernel = ∅ :=
  (TitsIndex.anisotropicKernel_eq_empty_iff_isQuasiSplit _).mpr
    ((TitsIndex.isQuasiSplit_iff _).mpr rfl)

/-- `splitTitsIndex t` has relative rank equal to the absolute rank `t.rank`. -/
@[simp, grind =]
theorem relativeRank_splitTitsIndex (t : DynkinType) :
    (splitTitsIndex t).relativeRank = t.rank := by
  rw [TitsIndex.relativeRank_eq_card_of_isInner _ ((TitsIndex.isInner_iff _).mpr rfl)]
  exact Finset.card_fin t.rank

namespace TitsIndex

variable {t : DynkinType}

/-- Every Tits index `I` refines to `t.splitTitsIndex` under base change. -/
theorem refines_splitTitsIndex (I : TitsIndex t) : I.Refines t.splitTitsIndex :=
  (refines_iff I t.splitTitsIndex).mpr ⟨bot_le, Finset.subset_univ _⟩

/-- The relative rank of any Tits index `I` of type `t` is bounded above by the absolute rank
`t.rank`. -/
theorem relativeRank_le_rank (I : TitsIndex t) : I.relativeRank ≤ t.rank :=
  (I.refines_splitTitsIndex).relativeRank_le.trans_eq t.relativeRank_splitTitsIndex

/-- A Tits index `I` has relative rank equal to the absolute rank `t.rank` iff `I` is split (every
vertex is distinguished and `I.starAction = ⊥`). -/
theorem relativeRank_eq_rank_iff_isSplit (I : TitsIndex t) :
    I.relativeRank = t.rank ↔ I.IsSplit := by
  classical
  rw [isSplit_iff]
  refine ⟨fun hEq ↦ ?_, fun ⟨hIn, hQS⟩ ↦ ?_⟩
  · let J : TitsIndex t := innerTitsIndex t I.distinguished
    have hIJ : I.Refines J := (refines_iff I J).mpr ⟨bot_le, Finset.Subset.rfl⟩
    have hrel_le_dist : I.relativeRank ≤ I.distinguished.card :=
      hIJ.relativeRank_le.trans_eq (J.relativeRank_eq_card_of_isInner (J.isInner_iff.mpr rfl))
    have hdist_le_univ : I.distinguished.card ≤ (Finset.univ : Finset (Fin t.rank)).card :=
      Finset.card_le_univ I.distinguished
    have hdist_card : I.distinguished.card = (Finset.univ : Finset (Fin t.rank)).card := by
      have huniv : (Finset.univ : Finset (Fin t.rank)).card = t.rank := Finset.card_fin t.rank
      omega
    have hQS : I.distinguished = Finset.univ := Finset.eq_univ_of_card I.distinguished hdist_card
    let rep (u : Fin t.rank) : Fin t.rank := (I.starOrbit u).min' ⟨u, I.self_mem_starOrbit u⟩
    have hrep_orb (u : Fin t.rank) : I.starOrbit (rep u) = I.starOrbit u :=
      I.starOrbit_eq_of_mem (Finset.min'_mem (I.starOrbit u) ⟨u, I.self_mem_starOrbit u⟩)
    let R : Finset (Fin t.rank) := Finset.univ.image rep
    have hRcard : I.relativeRank = R.card := by
      refine I.relativeRank_eq_card_of_reps R (hQS ▸ Finset.subset_univ R) (fun u _ ↦ ?_)
        (fun r₁ hr₁ r₂ hr₂ hmem ↦ ?_)
      · refine ⟨rep u, Finset.mem_image_of_mem rep (Finset.mem_univ u), ?_⟩
        rw [hrep_orb u]
        exact I.self_mem_starOrbit u
      · obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp hr₁
        obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp hr₂
        have horb : I.starOrbit u₁ = I.starOrbit u₂ := by
          rw [← hrep_orb u₁, ← hrep_orb u₂]
          exact I.starOrbit_eq_of_mem hmem
        simp only [rep, horb]
    have hinj_rep : Set.InjOn rep (Finset.univ : Finset (Fin t.rank)) := by
      apply Finset.injOn_of_card_image_eq
      change R.card = (Finset.univ : Finset (Fin t.rank)).card
      rw [← hRcard, hEq, Finset.card_fin]
    have hIn : I.starAction = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      ext v
      have hmem : g.1 v ∈ I.starOrbit v := (I.mem_starOrbit_iff v (g.1 v)).mpr ⟨⟨g, hg⟩, rfl⟩
      have horb_eq : I.starOrbit (g.1 v) = I.starOrbit v := I.starOrbit_eq_of_mem hmem
      have hrep_eq : rep (g.1 v) = rep v := by simp only [rep, horb_eq]
      exact congrArg Fin.val (hinj_rep (Finset.mem_univ _) (Finset.mem_univ _) hrep_eq)
    exact ⟨hIn, hQS⟩
  · rw [I.relativeRank_eq_card_of_isInner (I.isInner_iff.mpr hIn), hQS, Finset.card_fin]

end TitsIndex

end TauCeti.DynkinType

/-! ### 2. Coroot Dynkin Index Multiplicativity and Root-Subgroup Evaluation -/

namespace LinearMap

section DynkinIndex

variable {R L₁ L₂ L₃ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂] [AddCommGroup L₃] [Module R L₃]

/-- `f : L₁ →ₗ[R] L₂` has **Dynkin index** `j : ℕ` with respect to bilinear forms `B₁` and `B₂`
when `B₂ (f x) (f y) = j • B₁ x y` for all `x, y : L₁`. -/
def HasDynkinIndex (B₁ : LinearMap.BilinForm R L₁) (B₂ : LinearMap.BilinForm R L₂)
    (f : L₁ →ₗ[R] L₂) (j : ℕ) : Prop :=
  ∀ x y : L₁, B₂ (f x) (f y) = j • B₁ x y

theorem hasDynkinIndex_def (B₁ : LinearMap.BilinForm R L₁) (B₂ : LinearMap.BilinForm R L₂)
    (f : L₁ →ₗ[R] L₂) (j : ℕ) :
    HasDynkinIndex B₁ B₂ f j ↔ ∀ x y : L₁, B₂ (f x) (f y) = j • B₁ x y :=
  Iff.rfl

@[simp, grind =]
theorem hasDynkinIndex_iff (B₁ : LinearMap.BilinForm R L₁) (B₂ : LinearMap.BilinForm R L₂)
    (f : L₁ →ₗ[R] L₂) (j : ℕ) :
    HasDynkinIndex B₁ B₂ f j ↔ ∀ x y : L₁, B₂ (f x) (f y) = j • B₁ x y :=
  Iff.rfl

/-- Uniqueness of the Dynkin index `j` over a characteristic-zero domain whenever `B₁` is not
identically isotropic (`∃ x, B₁ x x ≠ 0`). -/
theorem HasDynkinIndex.unique [IsDomain R] [CharZero R] {B₁ : LinearMap.BilinForm R L₁}
    {B₂ : LinearMap.BilinForm R L₂} {f : L₁ →ₗ[R] L₂} {j₁ j₂ : ℕ}
    (h₁ : HasDynkinIndex B₁ B₂ f j₁) (h₂ : HasDynkinIndex B₁ B₂ f j₂)
    (hne : ∃ x : L₁, B₁ x x ≠ 0) : j₁ = j₂ := by
  obtain ⟨x, hx⟩ := hne
  have hEq : (j₁ : R) * B₁ x x = (j₂ : R) * B₁ x x := by
    simpa [nsmul_eq_mul] using (h₁ x x).symm.trans (h₂ x x)
  exact Nat.cast_injective (mul_right_cancel₀ hx hEq)

/-- Identity law for the Dynkin index: `id` has Dynkin index `1`. -/
theorem hasDynkinIndex_id (B : LinearMap.BilinForm R L₁) :
    HasDynkinIndex B B LinearMap.id 1 := fun x y ↦ by
  simp

/-- Multiplicativity of the Dynkin index under composition: `j(g ∘ f) = j(g) * j(f)`. -/
theorem HasDynkinIndex.comp {B₁ : LinearMap.BilinForm R L₁} {B₂ : LinearMap.BilinForm R L₂}
    {B₃ : LinearMap.BilinForm R L₃} {f : L₁ →ₗ[R] L₂} {g : L₂ →ₗ[R] L₃} {j₁ j₂ : ℕ}
    (hf : HasDynkinIndex B₁ B₂ f j₁) (hg : HasDynkinIndex B₂ B₃ g j₂) :
    HasDynkinIndex B₁ B₃ (g.comp f) (j₂ * j₁) := fun x y ↦ by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, hf, mul_nsmul']

end DynkinIndex

/-- Standard Weyl-invariant symmetric bilinear form `(a, b) ↦ 2 * a * b` on the coroot line `R` of
`SL₂`, normalized so the fundamental coroot `1` has squared length `2`. -/
def sl2CorootForm (R : Type*) [CommRing R] : LinearMap.BilinForm R R :=
  (2 : ℕ) • LinearMap.mul R R

@[simp, grind =]
theorem sl2CorootForm_apply (R : Type*) [CommRing R] (a b : R) :
    sl2CorootForm R a b = 2 * (a * b) := by
  simp [sl2CorootForm, two_mul]

/-- Evaluating the Dynkin index on a coroot cocharacter `1 ↦ h`: when `B h h = 2 * r`, the induced
map `toSpanSingleton R L₁ h : R →ₗ[R] L₁` has Dynkin index `r` relative to `sl2CorootForm R`. -/
theorem hasDynkinIndex_toSpanSingleton_coroot {R L₁ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] (B : LinearMap.BilinForm R L₁) (h : L₁) {r : ℕ}
    (hr : B h h = 2 * (r : R)) :
    HasDynkinIndex (sl2CorootForm R) B (LinearMap.toSpanSingleton R L₁ h) r := fun a b ↦ by
  simp only [toSpanSingleton_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    sl2CorootForm_apply, hr, nsmul_eq_mul]
  ring

end LinearMap

namespace RootPairing

section CorootDynkinIndex

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Coroot cocharacter `R →ₗ[R] N` (`1 ↦ P.coroot i`) of the `i`-th root `SL₂`-subgroup of a root
pairing `P`. -/
def corootSubgroupMap (P : RootPairing ι R M N) (i : ι) : R →ₗ[R] N :=
  LinearMap.toSpanSingleton R N (P.coroot i)

@[simp, grind =]
theorem corootSubgroupMap_apply (P : RootPairing ι R M N) (i : ι) (a : R) :
    P.corootSubgroupMap i a = a • P.coroot i := by
  rfl

/-- If the `i`-th coroot has squared length `B(α_i^∨, α_i^∨) = 2 * r` under a Weyl-invariant form
`B` on `P.flip`, then `P.corootSubgroupMap i` has Dynkin index `r`. In particular, a short coroot
normalized to squared length `2` (`r = 1`) has Dynkin index `1`. -/
theorem hasDynkinIndex_corootSubgroup (P : RootPairing ι R M N) (B : P.flip.InvariantForm)
    (i : ι) {r : ℕ} (hr : B.form (P.coroot i) (P.coroot i) = 2 * (r : R)) :
    LinearMap.HasDynkinIndex (LinearMap.sl2CorootForm R) B.form (P.corootSubgroupMap i) r :=
  LinearMap.hasDynkinIndex_toSpanSingleton_coroot B.form (P.coroot i) hr

/-- Short coroot (`B(α_i^∨, α_i^∨) = 2`) has Dynkin index `1`. -/
theorem hasDynkinIndex_shortCoroot (P : RootPairing ι R M N) (B : P.flip.InvariantForm)
    (i : ι) (hshort : B.form (P.coroot i) (P.coroot i) = 2) :
    LinearMap.HasDynkinIndex (LinearMap.sl2CorootForm R) B.form (P.corootSubgroupMap i) 1 :=
  P.hasDynkinIndex_corootSubgroup B i (by simpa using hshort)

/-- Long-to-short coroot ratio theorem: if `α_i^∨` is a short coroot normalized to
`B(α_i^∨, α_i^∨) = 2` and `α_j^∨` is linked to `α_i^∨` with Cartan pairings `⟨α_j, α_i^∨⟩ = -1` and
`⟨α_i, α_j^∨⟩ = -r` (`r ∈ {1, 2, 3}` in crystallographic root systems), then `B(α_j^∨, α_j^∨) =
2 * r` and `P.corootSubgroupMap j` has Dynkin index `r`. -/
theorem hasDynkinIndex_longCoroot_of_shortCoroot (P : RootPairing ι R M N)
    (B : P.flip.InvariantForm) {i j : ι} {r : ℕ}
    (hshort : B.form (P.coroot i) (P.coroot i) = 2)
    (hji : P.pairing j i = -1) (hij : P.pairing i j = -(r : R)) :
    B.form (P.coroot j) (P.coroot j) = 2 * (r : R) ∧
      LinearMap.HasDynkinIndex (LinearMap.sl2CorootForm R) B.form (P.corootSubgroupMap j) r := by
  have hswap := B.pairing_mul_eq_pairing_mul_swap i j
  change P.pairing i j * B.form (P.coroot i) (P.coroot i) =
    P.pairing j i * B.form (P.coroot j) (P.coroot j) at hswap
  rw [hij, hji, hshort] at hswap
  have hlen : B.form (P.coroot j) (P.coroot j) = 2 * (r : R) := by
    linear_combination hswap
  exact ⟨hlen, P.hasDynkinIndex_corootSubgroup B j hlen⟩

end CorootDynkinIndex

end RootPairing

/-! ### 3. Simply Connected Chevalley Coordinate Hopf Algebras and Rost's Degree-3 Invariant -/

namespace TauCeti.DynkinType

section ChevalleyCoordHopf

universe u

/-- For every Dynkin type `t`, the inner Rost order `t.rostOrder 1` is strictly positive
(`1, 2, 6, 12, 60`). -/
theorem rostOrder_one_pos (t : DynkinType) : 0 < t.rostOrder 1 := by
  cases t with
  | A _ | C _ => change 0 < 1; decide
  | D _ => change 0 < 2; decide
  | B n =>
    rcases n with _ | _ | _ | _
    · change 0 < 2; decide
    · change 0 < 2; decide
    · change 0 < 1; decide
    · change 0 < 2; decide
  | E6 | E7 | E8 | F4 | G2 => decide

/-- Presentation Hopf ideal in `O(GLₙ / k)` cutting out the base-changed simply connected Chevalley
group scheme `G_sc(t)_k` over a commutative ring `k : Type u`. -/
noncomputable def scChevalleyPresentationIdeal (t : DynkinType) (ht : t.Valid) (k : Type u)
    [CommRing k] :
    TauCeti.HopfIdeal k
      (TauCeti.GeneralLinear.coordinateHopfAlgebra k (t.scChevalleyDatum ht).dim) :=
  TauCeti.UniversalEnvelopingAlgebra.kostantToralBaseChangePresentationIdeal
    (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
    (t.scChevalleyDatum ht).representation (t.scChevalleyDatum ht).lattice
    (t.scChevalleyDatum ht).representation_mem_lattice
    (t.scChevalleyDatum ht).isNilpotent_representation_rootGenerator
    (t.scChevalleyDatum ht).basis (t.scChevalleyDatum ht).coordinateWeight k

/-- Universe-polymorphic coordinate Hopf algebra `O(G_sc(t)_k) : CommHopfAlgCat.{u} k` of the split
simply connected Chevalley group scheme of valid Dynkin type `t` over `k : Type u`. -/
noncomputable def scChevalleyCoordHopfAlg (t : DynkinType) (ht : t.Valid) (k : Type u)
    [CommRing k] : _root_.CommHopfAlgCat.{u} k :=
  _root_.CommHopfAlgCat.quotient
    (TauCeti.GeneralLinear.coordinateHopfAlgebra k (t.scChevalleyDatum ht).dim)
    (t.scChevalleyPresentationIdeal ht k)

/-- Canonical `CommHopfAlgCat.{u} k` isomorphism identifying `t.scChevalleyCoordHopfAlg ht k` with
the scalar extension `k ⊗[ℤ] O(G_sc(t)_ℤ)` of the integral Kostant toral coordinate Hopf algebra. -/
noncomputable def scChevalleyCoordHopfAlgBaseChangeIso (t : DynkinType) (ht : t.Valid)
    (k : Type u) [CommRing k] :
    t.scChevalleyCoordHopfAlg ht k ≅
      TauCeti.CommHopfAlgCat.baseChange (K := k)
        (_root_.CommHopfAlgCat.quotient
          (TauCeti.GeneralLinear.coordinateHopfAlgebra ℤ (t.scChevalleyDatum ht).dim)
          (TauCeti.UniversalEnvelopingAlgebra.kostantToralDefiningIdeal
            (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
            (t.scChevalleyDatum ht).representation (t.scChevalleyDatum ht).lattice
            (t.scChevalleyDatum ht).representation_mem_lattice
            (t.scChevalleyDatum ht).isNilpotent_representation_rootGenerator
            (t.scChevalleyDatum ht).basis (t.scChevalleyDatum ht).coordinateWeight)) :=
  TauCeti.UniversalEnvelopingAlgebra.kostantToralBaseChangePresentationIso
    (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
    (t.scChevalleyDatum ht).representation (t.scChevalleyDatum ht).lattice
    (t.scChevalleyDatum ht).representation_mem_lattice
    (t.scChevalleyDatum ht).isNilpotent_representation_rootGenerator
    (t.scChevalleyDatum ht).basis (t.scChevalleyDatum ht).coordinateWeight k

end ChevalleyCoordHopf

end TauCeti.DynkinType

namespace AlgebraicGeometry

universe u w

/-! #### 3a. Unmarked Base Cases & Hypothesis-Sharpness Witnesses Under Standard Lean Axioms -/

/-- **Unmarked base case 1 (Hilbert 90 vanishing for `SL_n`)**: over every field `F`, rank `n`, and
cohomology functor `H`, every normalized cohomological invariant of `slTorsorFunctor F n` vanishes
under standard Lean axioms. -/
theorem subsingleton_normalizedInvariants_slTorsorFunctor (F : Type u) [Field F] (n : ℕ)
    (H : CohomologyFunctor.{u, w} F) :
    Subsingleton (normalizedInvariants (slTorsorFunctor F n) H) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun α ↦ Subtype.ext <|
    CohomologicalInvariant.ext_eval fun K _ _ z ↦ ?_
  rw [slTorsorFunctor_eq_triv F n K z]
  exact normalizedInvariants_eval_triv α K

/-- **Unmarked type-`A_n` Rost isomorphism on `slTorsorFunctor`**: over every field `F` and `n : ℕ`,
the normalized degree-3 Milnor `K`-invariant group of `slTorsorFunctor F (n + 1)` matches Rost's
formula `ZMod ((DynkinType.A n).rostOrder 1)` (`= ZMod 1`) under standard Lean axioms. -/
noncomputable def normalizedInvariantsSlTorsorAddEquivZModOne (F : Type u) [Field F]
    (n : ℕ) :
    normalizedInvariants (slTorsorFunctor F (n + 1))
      (milnorKModCohomologyFunctor F 3 ((TauCeti.DynkinType.A n).rostOrder 1)) ≃+
      ZMod ((TauCeti.DynkinType.A n).rostOrder 1) :=
  have : Subsingleton (normalizedInvariants (slTorsorFunctor F (n + 1))
      (milnorKModCohomologyFunctor F 3 ((TauCeti.DynkinType.A n).rostOrder 1))) :=
    subsingleton_normalizedInvariants_slTorsorFunctor F (n + 1) _
  have : Subsingleton (ZMod ((TauCeti.DynkinType.A n).rostOrder 1)) :=
    inferInstanceAs (Subsingleton (ZMod 1))
  { toFun := fun _ ↦ 0
    invFun := fun _ ↦ 0
    left_inv := fun x ↦ Subsingleton.elim 0 x
    right_inv := fun y ↦ Subsingleton.elim 0 y
    map_add' := fun _ _ ↦ (add_zero 0).symm }

/-- **Unmarked full invariant group of `SL_n`**: without normalization, `CohomologicalInvariant
(slTorsorFunctor F n) H` is canonically isomorphic to the constant-invariant group `H.obj F` via
`evalTrivialHom` and `constInvariantHom`. -/
noncomputable def cohomologicalInvariantSlTorsorAddEquiv (F : Type u) [Field F] (n : ℕ)
    (H : CohomologyFunctor.{u, w} F) :
    CohomologicalInvariant (slTorsorFunctor F n) H ≃+ H.obj F where
  toFun := evalTrivialHom (slTorsorFunctor F n) H
  invFun := constInvariantHom (slTorsorFunctor F n) H
  left_inv α := CohomologicalInvariant.ext_eval fun K _ _ z ↦ by
    rw [slTorsorFunctor_eq_triv F n K z, constInvariantHom_apply_eval, evalTrivialHom_apply,
      ← (slTorsorFunctor F n).map_triv (Algebra.ofId F K), α.map_eval]
  right_inv := evalTrivialHom_constInvariantHom (slTorsorFunctor F n) H
  map_add' := map_add _

/-- **Hypothesis-sharpness witness 1 (normalization is indispensable on `SL₂/ℝ`)**: dropping the
normalization condition `α(triv) = 0` enlarges the degree-3 mod-2 Milnor `K`-invariants of `SL₂`
over `ℝ` from `Subsingleton` (`ZMod 1`) to `ZMod 2` of cardinality `2 ≠ 1` under standard Lean
axioms. -/
theorem cohomologicalInvariant_sl2_real_milnorKMod_addEquiv_zmod2 :
    Nonempty (CohomologicalInvariant (slTorsorFunctor ℝ 2)
      (milnorKModCohomologyFunctor ℝ 3 2) ≃+ ZMod 2) ∧
    Nat.card (CohomologicalInvariant (slTorsorFunctor ℝ 2)
      (milnorKModCohomologyFunctor ℝ 3 2)) = 2 := by
  let e : CohomologicalInvariant (slTorsorFunctor ℝ 2) (milnorKModCohomologyFunctor ℝ 3 2) ≃+
      ZMod 2 :=
    (cohomologicalInvariantSlTorsorAddEquiv ℝ 2 (milnorKModCohomologyFunctor ℝ 3 2)).trans
      (MilnorKTheory.milnorKGroupModRealEvenAddEquivZMod2 even_two (by decide) (by decide))
  exact ⟨⟨e⟩, (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)⟩

/-- **Hypothesis-sharpness witness 2 (unnormalized non-zero invariants on `G_sc(t)_ℝ`)**: for every
valid Dynkin type `t`, the unnormalized group `CohomologicalInvariant (hopfTorsorFunctor ℝ
(t.scChevalleyCoordHopfAlg ht ℝ)) (milnorKModCohomologyFunctor ℝ 3 2)` contains an explicit
non-zero non-normalized invariant (the constant symbol `{-1, -1, -1} mod 2`) under standard Lean
axioms, proving that restricting to `normalizedInvariants` is essential in Rost's theorem even for
types `A_n` and `C_n` where `normalizedInvariants` is trivial. -/
theorem exists_not_isNormalizedInvariant_scChevalley_real (t : TauCeti.DynkinType) (ht : t.Valid) :
    ∃ α : CohomologicalInvariant
        (hopfTorsorFunctor ℝ (t.scChevalleyCoordHopfAlg ht ℝ))
        (milnorKModCohomologyFunctor ℝ 3 2),
      α ≠ 0 ∧ ¬ IsNormalizedInvariant α := by
  let eZ2 := MilnorKTheory.milnorKGroupModRealEvenAddEquivZMod2
    (n := 3) (m := 2) even_two (by decide) (by decide)
  let c : PaperLib.MilnorKTheory.MilnorKGroupMod ℝ 3 2 :=
    PaperLib.MilnorKTheory.toMilnorKGroupMod ℝ 3 2
      (MilnorKTheory.symbol fun _ : Fin 3 ↦ (-1 : ℝˣ))
  have hc_ne : c ≠ 0 := by
    intro h0
    have hev : (1 : ZMod 2) = 0 :=
      (MilnorKTheory.milnorKGroupModRealEvenAddEquivZMod2_mk_neg_one
        (n := 3) (m := 2) even_two (by decide) (by decide)).symm.trans
        ((congrArg eZ2 h0).trans eZ2.map_zero)
    exact one_ne_zero hev
  let T := hopfTorsorFunctor ℝ (t.scChevalleyCoordHopfAlg ht ℝ)
  let H := milnorKModCohomologyFunctor ℝ 3 2
  refine ⟨constInvariantHom T H c, ?_, ?_⟩
  · intro h0
    exact hc_ne ((evalTrivialHom_constInvariantHom T H c).symm.trans
      (congrArg (evalTrivialHom T H) h0))
  · intro hnorm
    have h0 : evalTrivialHom T H (constInvariantHom T H c) = 0 :=
      (evalTrivialHom_apply T H _).trans ((isNormalizedInvariant_iff _).mp hnorm)
    exact hc_ne ((evalTrivialHom_constInvariantHom T H c).symm.trans h0)

end AlgebraicGeometry
