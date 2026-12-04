module

public import PaperLib.AlgebraicGeometry.Scheme.Monoscheme.LocallyMonoidalSpace
public import PaperLib.AlgebraicGeometry.LogGeometry.KatoFan
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.MonoidLocalization.Away

import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.Stalks

/-!
# Affine Monoschemes and the Spectrum Functor

This module constructs the structure sheaf of commutative monoids on the Kato spectrum
`_root_.KatoSpectrum Q` and the contravariant affine spectrum functor
`PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.spec`. All results in this module are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.KatoSpectrum.basicOpenOpens`: the basic face-localization open `D(m)` as an `Opens`.
* `PaperLib.KatoSpectrum.dividesPowPrimeIdeal`: the prime monoid ideal of elements not dividing
  any power of `q`.
* `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specStructurePresheaf` and
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specStructureSheaf`: the structure presheaf
  and sheaf of commutative monoids on `_root_.KatoSpectrum Q`.
* `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specObj`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specMap`, and
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.spec`: the contravariant affine spectrum
  functor `CommMonCat.{u}ᵒᵖ ⥤ PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.{u}`.
* `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specConst`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specToOpen`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specBasicOpenSectionsEquiv`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specΓEquiv`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specΓIso`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specStalkIso`, and
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.specRestrictBasicOpenIso`: constant fractions,
  basic-open sections, global sections, stalks, and restrictions to basic opens.

## Main results

* `PaperLib.KatoSpectrum.isTopologicalBasis_basicOpen`,
  `PaperLib.KatoSpectrum.eq_univ_of_isOpen_of_maximalIdeal_mem`,
  `PaperLib.KatoSpectrum.exists_le_basicOpen_of_iSup`, and
  `PaperLib.KatoSpectrum.isOpenEmbedding_comap_of_awayMap`: topological basis, compactness of
  basic opens, and open embeddings induced by away localizations.
* `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isSheaf_specStructurePresheaf`: the structure
  presheaf is a sheaf of commutative monoids.
* `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.spec_basicOpen_specToOpen`: the distinguished
  open locus of `specToOpen Q ⊤ q` agrees with `basicOpenOpens q`.
* `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isOpenImmersion_spec_map_of_awayMap` and
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.opensRange_spec_map_of_awayMap`: localizations
  away from an element induce open immersions on `spec` with range `basicOpenOpens q`.
* `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isAwayMap_inclusion_subgroupClosure_of_fg` and
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isOpenImmersion_spec_map_subgroupClosure_of_fg`:
  inclusion of a finitely generated submonoid of a commutative group into its generated subgroup
  is an away localization and induces an open immersion on `spec`.

## References

* Kazuya Kato, *Toric Singularities*, Amer. J. Math. 116 (1994), 1073–1099,
  doi:10.2307/2374941.
* Alain Connes and Caterina Consani, *Schemes over 𝔽₁ and zeta functions*, Compos. Math. 146
  (2010), no. 6, 1383–1415, doi:10.1112/s0010437x09004692.
* Arthur Ogus, *Lectures on Logarithmic Algebraic Geometry*, Cambridge University Press, 2018,
  doi:10.1017/9781316941614.
* David A. Cox, John B. Little, and Henry K. Schenck, *Toric Varieties*, Graduate Studies in
  Mathematics 124, AMS, 2011, doi:10.1090/gsm/124.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace PaperLib

namespace KatoSpectrum

open _root_.KatoSpectrum

section TopologyAndLocal

variable {M : Type u} [CommMonoid M]

/-- The basic face-localization open subset `D(m)` as a `TopologicalSpace.Opens`. -/
@[expose] def basicOpenOpens (m : M) : Opens (TopCat.of (_root_.KatoSpectrum M)) :=
  ⟨basicOpen m, isOpen_basicOpen m⟩

@[simp] theorem coe_basicOpenOpens (m : M) :
    (basicOpenOpens m : Set (_root_.KatoSpectrum M)) = basicOpen m := rfl

@[simp] theorem mem_basicOpenOpens_iff {m : M} {p : _root_.KatoSpectrum M} :
    p ∈ basicOpenOpens m ↔ m ∉ p := Iff.rfl

@[simp] theorem basicOpenOpens_one : basicOpenOpens (1 : M) = ⊤ := Opens.ext basicOpen_one

theorem basicOpenOpens_mul (m₁ m₂ : M) :
    basicOpenOpens (m₁ * m₂) = basicOpenOpens m₁ ⊓ basicOpenOpens m₂ :=
  Opens.ext (basicOpen_mul m₁ m₂)

@[simp] theorem preimage_basicOpenOpens {N : Type u} [CommMonoid N] (f : M →* N) (m : M) :
    (Opens.map (TopCat.ofHom (comap f))).obj (basicOpenOpens m) = basicOpenOpens (f m) := rfl

/-- The family `{basicOpen m | m : M}` forms a topological basis for `KatoSpectrum M`. -/
theorem isTopologicalBasis_basicOpen : IsTopologicalBasis (Set.range (basicOpen (M := M))) := by
  have hInter : ∀ ⦃s⦄, s ∈ Set.range (basicOpen (M := M)) →
      ∀ ⦃t⦄, t ∈ Set.range (basicOpen (M := M)) → s ∩ t ∈ Set.range (basicOpen (M := M)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, basicOpen_mul a b⟩
  have hB := isTopologicalBasis_of_subbasis_of_inter (t := instTopologicalSpace) rfl hInter
  rwa [Set.insert_eq_of_mem (⟨1, basicOpen_one⟩ : Set.univ ∈ Set.range (basicOpen (M := M)))] at hB

theorem mem_basicOpen_maximalIdeal_iff {c : M} :
    (maximalIdeal : _root_.KatoSpectrum M) ∈ basicOpen c ↔ IsUnit c := not_not

/-- If `c : M` is a unit, then `basicOpen c` is the entire spectrum. -/
theorem basicOpen_eq_univ_of_isUnit {c : M} (hc : IsUnit c) : basicOpen c = Set.univ :=
  Set.eq_univ_of_forall fun p => p.notMem_of_isUnit hc

/-- If `maximalIdeal ∈ basicOpen c`, then `basicOpen c = Set.univ`. -/
theorem basicOpen_eq_univ_of_maximalIdeal_mem {c : M}
    (hc : (maximalIdeal : _root_.KatoSpectrum M) ∈ basicOpen c) : basicOpen c = Set.univ :=
  basicOpen_eq_univ_of_isUnit (mem_basicOpen_maximalIdeal_iff.mp hc)

/-- Any open subset of `KatoSpectrum M` containing `maximalIdeal` equals `Set.univ`. -/
theorem eq_univ_of_isOpen_of_maximalIdeal_mem {U : Set (_root_.KatoSpectrum M)}
    (hU : IsOpen U) (hmax : (maximalIdeal : _root_.KatoSpectrum M) ∈ U) : U = Set.univ := by
  obtain ⟨_, ⟨c, rfl⟩, hcmax, hcU⟩ := isTopologicalBasis_basicOpen.isOpen_iff.mp hU _ hmax
  exact Set.eq_univ_of_subset hcU (basicOpen_eq_univ_of_maximalIdeal_mem hcmax)

/-- Powers of an element outside a prime monoid ideal remain outside the ideal. -/
theorem pow_notMem_of_notMem (p : _root_.KatoSpectrum M) {q : M} (hq : q ∉ p) (n : ℕ)
    : q ^ n ∉ p := by
  induction n with
  | zero => simpa using p.one_notMem
  | succ n ih => exact fun h => (p.mem_or_mem (pow_succ q n ▸ h)).elim ih hq

theorem basicOpen_le_basicOpen_pow (q : M) (n : ℕ) : basicOpen q ⊆ basicOpen (q ^ n) :=
  fun p hp => pow_notMem_of_notMem p hp n

theorem basicOpenOpens_le_basicOpenOpens_pow (q : M) (n : ℕ) :
    basicOpenOpens q ≤ basicOpenOpens (q ^ n) := basicOpen_le_basicOpen_pow q n

private theorem isPrimeMonoidIdeal_dividesPow (q : M) :
    Monoid.IsPrimeMonoidIdeal {x : M | ∀ (n : ℕ) (m : M), x * m ≠ q ^ n} := by
  refine ⟨fun h => h 0 1 (by simp), fun a x hx n m h => hx n (a * m) (by rw [← h]; ac_rfl), ?_⟩
  intro a b hab
  classical
  by_contra h
  rw [not_or] at h
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at h
  rcases h with ⟨⟨n₁, m₁, h₁⟩, ⟨n₂, m₂, h₂⟩⟩
  exact hab (n₁ + n₂) (m₁ * m₂) (by rw [pow_add, ← h₁, ← h₂]; ac_rfl)

/-- The prime monoid ideal `{x : M | ∀ n m, x * m ≠ q ^ n}` of elements not dividing any power
of `q`. -/
def dividesPowPrimeIdeal (q : M) : _root_.KatoSpectrum M :=
  mk {x : M | ∀ (n : ℕ) (m : M), x * m ≠ q ^ n} (isPrimeMonoidIdeal_dividesPow q)

theorem mem_dividesPowPrimeIdeal_iff {q x : M} :
    x ∈ dividesPowPrimeIdeal q ↔ ∀ (n : ℕ) (m : M), x * m ≠ q ^ n := Iff.rfl

theorem notMem_dividesPowPrimeIdeal_iff {q x : M} :
    x ∉ dividesPowPrimeIdeal q ↔ ∃ (n : ℕ) (m : M), x * m = q ^ n := by
  classical
  simp [mem_dividesPowPrimeIdeal_iff]

theorem dividesPowPrimeIdeal_mem_basicOpen (q : M) :
    dividesPowPrimeIdeal q ∈ basicOpen q := notMem_dividesPowPrimeIdeal_iff.mpr ⟨1, 1, by simp⟩

theorem basicOpen_subset_basicOpen_iff_exists_mul_eq_pow {q b : M} :
    basicOpen q ⊆ basicOpen b ↔ ∃ (n : ℕ) (m : M), b * m = q ^ n :=
  ⟨fun h => notMem_dividesPowPrimeIdeal_iff.mp (h (dividesPowPrimeIdeal_mem_basicOpen q)),
   fun ⟨n, m, hbm⟩ p hp hb => pow_notMem_of_notMem p hp n (hbm ▸ p.mul_mem_right hb m)⟩

/-- Every open subset of `KatoSpectrum M` containing `dividesPowPrimeIdeal q` contains
`basicOpen q`. -/
theorem basicOpen_subset_of_isOpen_of_dividesPow_mem {q : M} {U : Set (_root_.KatoSpectrum M)}
    (hU : IsOpen U) (hqU : dividesPowPrimeIdeal q ∈ U) : basicOpen q ⊆ U := by
  obtain ⟨_, ⟨b, rfl⟩, hqb, hbU⟩ := isTopologicalBasis_basicOpen.isOpen_iff.mp hU _ hqU
  exact (basicOpen_subset_basicOpen_iff_exists_mul_eq_pow.mpr
    (notMem_dividesPowPrimeIdeal_iff.mp hqb)).trans hbU

/-- Any open cover of `basicOpenOpens q` contains a single open set containing
`basicOpenOpens q`. -/
theorem exists_le_basicOpen_of_iSup {ι : Sort*} {q : M}
    {U : ι → Opens (TopCat.of (_root_.KatoSpectrum M))} (h : basicOpenOpens q ≤ iSup U) :
    ∃ i : ι, basicOpenOpens q ≤ U i := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (h (dividesPowPrimeIdeal_mem_basicOpen q))
  exact ⟨i, basicOpen_subset_of_isOpen_of_dividesPow_mem (U i).isOpen hi⟩

end TopologyAndLocal

section AwayComap

variable {Q Q' : Type u} [CommMonoid Q] [CommMonoid Q'] {q : Q}

/-- The comap of a localization away from `q` is injective on `KatoSpectrum`. -/
theorem comap_injective_of_awayMap (f : Submonoid.LocalizationMap.AwayMap q Q') :
    Function.Injective (comap f.toMonoidHom) := by
  intro p₁ p₂ hp; ext z
  obtain ⟨⟨a, _, n, rfl⟩, hz⟩ := f.surj z
  have hUnit : IsUnit (f (q ^ n)) := f.map_units ⟨q ^ n, n, rfl⟩
  have hMem : ∀ p : _root_.KatoSpectrum Q', z ∈ p ↔ f a ∈ p := fun p =>
    ⟨fun h => hz ▸ p.mul_mem_right h _, fun h =>
      (p.mem_or_mem (hz.symm ▸ h)).elim id fun hu => False.elim (p.notMem_of_isUnit hUnit hu)⟩
  have hfa : f a ∈ p₁ ↔ f a ∈ p₂ := by
    simpa [mem_comap_iff] using congrArg (fun p : _root_.KatoSpectrum Q => a ∈ p) hp
  exact (hMem p₁).trans (hfa.trans (hMem p₂).symm)

/-- The range of `comap f` for a localization away from `q` equals `basicOpen q`. -/
theorem range_comap_of_awayMap (f : Submonoid.LocalizationMap.AwayMap q Q') :
    Set.range (comap f.toMonoidHom) = basicOpen q := by
  ext p; constructor
  · rintro ⟨p', rfl⟩; exact p'.notMem_of_isUnit (f.map_units ⟨q, Submonoid.mem_powers q⟩)
  · intro hp
    let S : Set Q' := {z : Q' | ∃ (a : Q) (n : ℕ), z * f (q ^ n) = f a ∧ a ∈ p}
    have hS : Monoid.IsPrimeMonoidIdeal S := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨a, n, h1, ha⟩; rw [one_mul] at h1
        obtain ⟨⟨_, k, rfl⟩, hk⟩ := f.eq_iff_exists.mp h1
        exact pow_notMem_of_notMem p hp (k + n) (by rw [pow_add, hk]; exact p.mul_mem_left _ ha)
      · rintro w z ⟨a, n, hz, ha⟩; obtain ⟨⟨b, _, m, rfl⟩, hw⟩ := f.surj w
        refine ⟨b * a, m + n, ?_, p.mul_mem_left b ha⟩
        calc w * z * f (q ^ (m + n)) = (w * f (q ^ m)) * (z * f (q ^ n)) := by
              rw [pow_add, map_mul]; ac_rfl
          _ = f (b * a) := by rw [hw, hz, map_mul]
      · rintro z₁ z₂ ⟨a, n, h12, ha⟩
        obtain ⟨⟨a₁, _, n₁, rfl⟩, hz₁⟩ := f.surj z₁
        obtain ⟨⟨a₂, _, n₂, rfl⟩, hz₂⟩ := f.surj z₂
        have heq : f (a₁ * a₂ * q ^ n) = f (a * q ^ (n₁ + n₂)) := by
          calc f (a₁ * a₂ * q ^ n) = (z₁ * f (q ^ n₁)) * (z₂ * f (q ^ n₂)) * f (q ^ n) := by
                simp only [map_mul, hz₁, hz₂]
            _ = (z₁ * z₂ * f (q ^ n)) * (f (q ^ n₁) * f (q ^ n₂)) := by ac_rfl
            _ = f (a * q ^ (n₁ + n₂)) := by rw [h12, pow_add, map_mul, map_mul]
        obtain ⟨⟨_, k, rfl⟩, hk⟩ := f.eq_iff_exists.mp heq
        have hmem : q ^ k * (a₁ * a₂ * q ^ n) ∈ p :=
          hk.symm ▸ p.mul_mem_left (q ^ k) (p.mul_mem_right ha _)
        have h12mem : a₁ * a₂ ∈ p := by
          rcases p.mem_or_mem hmem with hkmem | hrest
          · exact False.elim (pow_notMem_of_notMem p hp k hkmem)
          · exact (p.mem_or_mem hrest).elim id fun hn => False.elim (pow_notMem_of_notMem p hp n hn)
        exact (p.mem_or_mem h12mem).elim (fun h1 => Or.inl ⟨a₁, n₁, hz₁, h1⟩)
          (fun h2 => Or.inr ⟨a₂, n₂, hz₂, h2⟩)
    refine ⟨mk S hS, ?_⟩; ext x
    simp only [mem_comap_iff, mem_mk, S, Set.mem_ofPred_eq]; constructor
    · rintro ⟨a, n, hx, ha⟩
      have hx' : f (x * q ^ n) = f a := by rw [map_mul]; exact hx
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := f.eq_iff_exists.mp hx'
      have hmem : q ^ k * (x * q ^ n) ∈ p := hk.symm ▸ p.mul_mem_left (q ^ k) ha
      rcases p.mem_or_mem hmem with hkmem | hrest
      · exact False.elim (pow_notMem_of_notMem p hp k hkmem)
      · exact (p.mem_or_mem hrest).elim id fun hn => False.elim (pow_notMem_of_notMem p hp n hn)
    · exact fun hx => ⟨x, 0, by simp, hx⟩

/-- Image of a basic open `basicOpen z` under `comap f` for an `AwayMap`. -/
theorem image_basicOpen_comap_of_awayMap (f : Submonoid.LocalizationMap.AwayMap q Q')
    (z : Q') {a : Q} {n : ℕ} (hz : z * f (q ^ n) = f a) :
    comap f.toMonoidHom '' basicOpen z = basicOpen (a * q) := by
  ext p; constructor
  · rintro ⟨p', hp', rfl⟩
    rw [basicOpen_mul, Set.mem_inter_iff, mem_basicOpen_iff, mem_basicOpen_iff, mem_comap_iff,
      mem_comap_iff]
    refine ⟨fun ha => ?_, p'.notMem_of_isUnit (f.map_units ⟨q, Submonoid.mem_powers q⟩)⟩
    exact (p'.mem_or_mem (hz.symm ▸ ha)).elim hp'
      (p'.notMem_of_isUnit (f.map_units ⟨q ^ n, n, rfl⟩))
  · intro hp; rw [basicOpen_mul, Set.mem_inter_iff] at hp
    obtain ⟨p', rfl⟩ := show p ∈ Set.range (comap f.toMonoidHom) from
      (range_comap_of_awayMap f).symm ▸ hp.2
    exact ⟨p', fun hzp' => hp.1 ((mem_comap_iff _ _ _).mpr (hz ▸ p'.mul_mem_right hzp' _)), rfl⟩

/-- `comap f` is an open map for any localization away from `q`. -/
theorem isOpenMap_comap_of_awayMap (f : Submonoid.LocalizationMap.AwayMap q Q') :
    IsOpenMap (comap f.toMonoidHom) := by
  intro U hU; obtain ⟨S, hSB, rfl⟩ := isTopologicalBasis_basicOpen.open_eq_sUnion hU
  rw [Set.image_sUnion]; refine isOpen_sUnion ?_; rintro _ ⟨V, hVS, rfl⟩
  obtain ⟨z, rfl⟩ := hSB hVS; obtain ⟨⟨a, _, n, rfl⟩, hz⟩ := f.surj z
  rw [image_basicOpen_comap_of_awayMap f z hz]; exact isOpen_basicOpen (a * q)

/-- `comap f` is a topological open embedding for any localization away from `q`. -/
theorem isOpenEmbedding_comap_of_awayMap (f : Submonoid.LocalizationMap.AwayMap q Q') :
    IsOpenEmbedding (comap f.toMonoidHom) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (comap f.toMonoidHom).continuous
    (comap_injective_of_awayMap f) (isOpenMap_comap_of_awayMap f)

end AwayComap

end KatoSpectrum

namespace AlgebraicGeometry.LocallyMonoidalSpace

open _root_.AlgebraicGeometry
open _root_.KatoSpectrum
open PaperLib.KatoSpectrum
open scoped PaperLib.CommMonCat.Colimits

section StructureSheaf

/-- A dependent function into localizations at prime monoid ideals is a constant fraction on `U`. -/
@[expose] def IsFraction (Q : Type u) [CommMonoid Q] {U : Opens (TopCat.of (_root_.KatoSpectrum Q))}
    (f : ∀ x : U, Localization x.1.faceSubmonoid) : Prop :=
  ∃ (a s : Q), ∀ x : U, ∃ hs : s ∈ x.1.faceSubmonoid, f x = Localization.mk a ⟨s, hs⟩

/-- A dependent function into localizations at prime monoid ideals is locally a fraction on `U`. -/
@[expose] def IsLocallyFraction (Q : Type u) [CommMonoid Q]
    {U : Opens (TopCat.of (_root_.KatoSpectrum Q))} (f : ∀ x : U, Localization x.1.faceSubmonoid) :
    Prop :=
  ∀ x : U, ∃ (V : Opens (TopCat.of (_root_.KatoSpectrum Q))) (_ : x.1 ∈ V) (i : V ⟶ U),
    IsFraction Q fun y : V => f ⟨y.1, i.le y.2⟩

/-- Sections satisfying `IsLocallyFraction` form a submonoid of dependent functions. -/
@[expose] def sectionsSubmonoid (Q : Type u) [CommMonoid Q]
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) :
    Submonoid (∀ x : U, Localization x.1.faceSubmonoid) where
  carrier := {f | IsLocallyFraction Q f}
  one_mem' x := ⟨U, x.2, 𝟙 _, 1, 1, fun y => ⟨y.1.one_notMem, Localization.mk_one.symm⟩⟩
  mul_mem' {f g} hf hg x := by
    obtain ⟨Va, ma, ia, a, s, wa⟩ := hf x; obtain ⟨Vb, mb, ib, b, t, wb⟩ := hg x
    refine ⟨Va ⊓ Vb, ⟨ma, mb⟩, homOfLE (inf_le_left.trans ia.le), a * b, s * t, fun y => ?_⟩
    have hy : y.1 ∈ Va ∧ y.1 ∈ Vb := y.2
    obtain ⟨hsy, hfy⟩ := wa ⟨y.1, hy.1⟩; obtain ⟨hty, hgy⟩ := wb ⟨y.1, hy.2⟩
    dsimp only at hfy hgy
    refine ⟨y.1.faceSubmonoid.mul_mem hsy hty, ?_⟩
    change f ⟨y.1, ia.le hy.1⟩ * g ⟨y.1, ib.le hy.2⟩ = Localization.mk (a * b) ⟨s * t, _⟩
    rw [hfy, hgy, Localization.mk_mul]; rfl

/-- Structure presheaf of `KatoSpectrum Q` valued in `CommMonCat`. -/
@[expose] noncomputable def specStructurePresheaf (Q : Type u) [CommMonoid Q] :
    TopCat.Presheaf CommMonCat.{u} (TopCat.of (_root_.KatoSpectrum Q)) where
  obj U := CommMonCat.of (sectionsSubmonoid Q U.unop)
  map {X Y} i := CommMonCat.ofHom
    { toFun := fun f => ⟨fun x => f.1 ⟨x.1, i.unop.le x.2⟩, fun x => by
        obtain ⟨W, hxW, _, a, s, hw⟩ := f.2 ⟨x.1, i.unop.le x.2⟩
        refine ⟨unop Y ⊓ W, ⟨x.2, hxW⟩, homOfLE inf_le_left, a, s, fun y => ?_⟩
        have hy : y.1 ∈ unop Y ∧ y.1 ∈ W := y.2
        exact hw ⟨y.1, hy.2⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

/-- The structure presheaf on `KatoSpectrum Q` is a sheaf of commutative monoids. -/
theorem isSheaf_specStructurePresheaf (Q : Type u) [CommMonoid Q] :
    (specStructurePresheaf Q).IsSheaf := by
  let T : TopCat.of (_root_.KatoSpectrum Q) → Type u := fun p => Localization p.faceSubmonoid
  let P : TopCat.PrelocalPredicate T :=
    { pred := fun {_} f => IsFraction Q f
      res := fun {_ _} i _ ⟨a, s, hw⟩ => ⟨a, s, fun x => hw ⟨x.1, i.le x.2⟩⟩ }
  let L : TopCat.LocalPredicate T := P.sheafify
  have hIso : specStructurePresheaf Q ⋙ forget CommMonCat.{u} ≅ (TopCat.subsheafToTypes L).1 :=
    NatIso.ofComponents (fun U => { hom := ↾fun f => ⟨f.1, f.2⟩, inv := ↾fun f => ⟨f.1, f.2⟩ })
      fun _ => rfl
  exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommMonCat.{u}) _).mpr
    (TopCat.Presheaf.isSheaf_of_iso hIso.symm (TopCat.subsheafToTypes L).2)

/-- The structure sheaf of commutative monoids on `KatoSpectrum Q`. -/
@[expose, implicit_reducible] noncomputable def specStructureSheaf (Q : Type u) [CommMonoid Q] :
    TopCat.Sheaf CommMonCat.{u} (TopCat.of (_root_.KatoSpectrum Q)) :=
  ⟨specStructurePresheaf Q, isSheaf_specStructurePresheaf Q⟩

/-- The affine locally monoidal space associated to a commutative monoid `Q`. -/
@[expose, implicit_reducible] noncomputable def specObj (Q : Type u) [CommMonoid Q] :
    LocallyMonoidalSpace.{u} where
  toSheafedSpace :=
    { carrier := TopCat.of (_root_.KatoSpectrum Q)
      presheaf := (specStructureSheaf Q).1
      IsSheaf := (specStructureSheaf Q).2 }

/-- Constant fraction section `a / s` on an open subset `U ≤ basicOpenOpens s` of `specObj Q`. -/
@[expose] noncomputable def specConst {Q : Type u} [CommMonoid Q] (a s : Q)
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) (hs : U ≤ basicOpenOpens s) :
    (specObj Q).presheaf.obj (op U) :=
  ⟨fun x => Localization.mk a ⟨s, hs x.2⟩,
    fun x => ⟨U, x.2, 𝟙 _, a, s, fun y => ⟨hs y.2, rfl⟩⟩⟩

@[simp] theorem specConst_res {Q : Type u} [CommMonoid Q] (a s : Q)
    {U V : Opens (TopCat.of (_root_.KatoSpectrum Q))} (i : V ⟶ U) (hu : U ≤ basicOpenOpens s) :
    (specObj Q).presheaf.map i.op (specConst a s U hu) = specConst a s V (i.le.trans hu) := rfl

@[simp] theorem specConst_self {Q : Type u} [CommMonoid Q] (s : Q)
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) (hs : U ≤ basicOpenOpens s) :
    specConst s s U hs = 1 :=
  Subtype.ext <| funext fun x => Localization.mk_self_mk s (hs x.2)

theorem specConst_one {Q : Type u} [CommMonoid Q]
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) : specConst (1 : Q) 1 U (by simp) = 1 :=
  specConst_self 1 U (by simp)

theorem specConst_mul {Q : Type u} [CommMonoid Q] (a₁ a₂ s₁ s₂ : Q)
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) (hs₁ : U ≤ basicOpenOpens s₁)
    (hs₂ : U ≤ basicOpenOpens s₂) :
    specConst a₁ s₁ U hs₁ * specConst a₂ s₂ U hs₂ =
      specConst (a₁ * a₂) (s₁ * s₂) U (by rw [basicOpenOpens_mul]; exact le_inf hs₁ hs₂) :=
  Subtype.ext <| funext fun _ => Localization.mk_mul _ _ _ _

theorem specConst_eq_of_mul_eq {Q : Type u} [CommMonoid Q] {a₁ a₂ s₁ s₂ : Q}
    {U : Opens (TopCat.of (_root_.KatoSpectrum Q))} (hs₁ : U ≤ basicOpenOpens s₁)
    (hs₂ : U ≤ basicOpenOpens s₂) (h : s₂ * a₁ = s₁ * a₂) :
    specConst a₁ s₁ U hs₁ = specConst a₂ s₂ U hs₂ :=
  Subtype.ext <| funext fun _ => Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq h)

/-- The canonical monoid homomorphism `Q →* Γ(specObj Q, U)`. -/
@[expose] noncomputable def specToOpen (Q : Type u) [CommMonoid Q]
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) : Q →* (specObj Q).presheaf.obj (op U) where
  toFun a := specConst a 1 U (by simp)
  map_one' := specConst_one U
  map_mul' a b := by
    rw [specConst_mul]; exact specConst_eq_of_mul_eq _ _ (by simp)

theorem specToOpen_apply {Q : Type u} [CommMonoid Q]
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) (a : Q) :
    specToOpen Q U a = specConst a 1 U (by simp) := rfl

@[simp] theorem specToOpen_res {Q : Type u} [CommMonoid Q]
    {U V : Opens (TopCat.of (_root_.KatoSpectrum Q))} (i : V ⟶ U) (a : Q) :
    (specObj Q).presheaf.map i.op (specToOpen Q U a) = specToOpen Q V a := rfl

theorem isUnit_specToOpen_on_basicOpen {Q : Type u} [CommMonoid Q] (q : Q) :
    IsUnit (specToOpen Q (basicOpenOpens q) q) :=
  isUnit_iff_exists_inv.mpr ⟨specConst 1 q (basicOpenOpens q) le_rfl, by
    rw [specToOpen_apply, specConst_mul]
    exact (specConst_eq_of_mul_eq _ _ (by ac_rfl)).trans (specConst_self q _ le_rfl)⟩

/-- Every section over a basic open `basicOpenOpens q` is globally equal to a constant fraction
with denominator `q ^ n`. -/
theorem forall_eq_const_on_basicOpen {Q : Type u} [CommMonoid Q] (q : Q)
    (s : (specObj Q).presheaf.obj (op (basicOpenOpens q))) :
    ∃ (a : Q) (n : ℕ),
      s = specConst a (q ^ n) (basicOpenOpens q) (basicOpenOpens_le_basicOpenOpens_pow q n) := by
  obtain ⟨V, hqV, iV, a₀, h, hw⟩ :=
    s.2 ⟨dividesPowPrimeIdeal q, dividesPowPrimeIdeal_mem_basicOpen q⟩
  have hqSubV : basicOpenOpens q ≤ V :=
    basicOpen_subset_of_isOpen_of_dividesPow_mem V.isOpen hqV
  obtain ⟨n, m, hhm⟩ := notMem_dividesPowPrimeIdeal_iff.mp (hw ⟨dividesPowPrimeIdeal q, hqV⟩).1
  refine ⟨a₀ * m, n, Subtype.ext <| funext fun ⟨p, hp⟩ => ?_⟩
  obtain ⟨hhp, hsEq⟩ := hw ⟨p, hqSubV hp⟩
  change s.1 ⟨p, iV.le (hqSubV hp)⟩ = Localization.mk a₀ ⟨h, hhp⟩ at hsEq
  rw [hsEq]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  dsimp only
  rw [← hhm]
  ac_rfl

end StructureSheaf

section BasicOpenAndGlobalSections

private noncomputable def localizationAwayToSpecBasicOpen (Q : Type u) [CommMonoid Q] (q : Q) :
    Localization.Away q →* (specObj Q).presheaf.obj (op (basicOpenOpens q)) :=
  (Localization.Away.monoidOf q).lift q (isUnit_specToOpen_on_basicOpen q)

private theorem localizationAwayToSpecBasicOpen_mk (Q : Type u) [CommMonoid Q] (q a : Q)
    (n : ℕ) :
    localizationAwayToSpecBasicOpen Q q (Localization.mk a ⟨q ^ n, n, rfl⟩) =
      specConst a (q ^ n) (basicOpenOpens q) (basicOpenOpens_le_basicOpenOpens_pow q n) := by
  let qPow : Submonoid.powers q := ⟨q ^ n, n, rfl⟩
  have hMul : Localization.mk a qPow * Localization.Away.monoidOf q (q ^ n) =
      Localization.Away.monoidOf q a := by
    rw [← Localization.mk_one_eq_monoidOf_mk, ← Localization.mk_one_eq_monoidOf_mk,
      Localization.mk_mul, mul_one]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by ac_rfl))
  have hUnit : IsUnit (specToOpen Q (basicOpenOpens q) (q ^ n)) := by
    rw [map_pow]
    exact (isUnit_specToOpen_on_basicOpen q).pow n
  refine hUnit.mul_right_cancel ?_
  calc localizationAwayToSpecBasicOpen Q q (Localization.mk a qPow) *
        specToOpen Q (basicOpenOpens q) (q ^ n)
      = localizationAwayToSpecBasicOpen Q q
          (Localization.mk a qPow * Localization.Away.monoidOf q (q ^ n)) := by
          rw [map_mul, localizationAwayToSpecBasicOpen,
            Submonoid.LocalizationMap.AwayMap.lift_eq]
    _ = specToOpen Q (basicOpenOpens q) a := by
          rw [hMul, localizationAwayToSpecBasicOpen, Submonoid.LocalizationMap.AwayMap.lift_eq]
    _ = specConst a (q ^ n) (basicOpenOpens q) (basicOpenOpens_le_basicOpenOpens_pow q n) *
          specToOpen Q (basicOpenOpens q) (q ^ n) := by
          rw [specToOpen_apply, specToOpen_apply, specConst_mul]
          exact specConst_eq_of_mul_eq _ _ (by ac_rfl)

private theorem bijective_localizationAwayToSpecBasicOpen (Q : Type u) [CommMonoid Q] (q : Q) :
    Function.Bijective (localizationAwayToSpecBasicOpen Q q) := by
  constructor
  · intro z₁ z₂ hEq
    obtain ⟨a₁, ⟨_, n₁, rfl⟩, rfl⟩ := (Localization.Away.monoidOf q).mk'_surjective z₁
    obtain ⟨a₂, ⟨_, n₂, rfl⟩, rfl⟩ := (Localization.Away.monoidOf q).mk'_surjective z₂
    rw [← Localization.mk_eq_monoidOf_mk'] at hEq ⊢
    rw [localizationAwayToSpecBasicOpen_mk, localizationAwayToSpecBasicOpen_mk] at hEq
    have hPoint := congrArg (fun f : (specObj Q).presheaf.obj (op (basicOpenOpens q)) =>
      f.1 ⟨dividesPowPrimeIdeal q, dividesPowPrimeIdeal_mem_basicOpen q⟩) hEq
    change Localization.mk a₁ ⟨q ^ n₁, _⟩ = Localization.mk a₂ ⟨q ^ n₂, _⟩ at hPoint
    obtain ⟨⟨c, hc⟩, hcEq⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp hPoint)
    obtain ⟨k, m, hcm⟩ := notMem_dividesPowPrimeIdeal_iff.mp hc
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨⟨q ^ k, k, rfl⟩, ?_⟩)
    dsimp only at hcEq ⊢
    calc q ^ k * (q ^ n₂ * a₁) = m * (c * (q ^ n₂ * a₁)) := by rw [← hcm]; ac_rfl
      _ = m * (c * (q ^ n₁ * a₂)) := by rw [hcEq]
      _ = q ^ k * (q ^ n₁ * a₂) := by rw [← hcm]; ac_rfl
  · intro s; obtain ⟨a, n, rfl⟩ := forall_eq_const_on_basicOpen q s
    exact ⟨Localization.mk a ⟨q ^ n, n, rfl⟩, localizationAwayToSpecBasicOpen_mk Q q a n⟩

/-- The sections of `specObj Q` on `basicOpenOpens q` are canonically isomorphic to
`Localization.Away q`. -/
noncomputable def specBasicOpenSectionsEquiv (Q : Type u) [CommMonoid Q] (q : Q) :
    (specObj Q).presheaf.obj (op (basicOpenOpens q)) ≃* Localization.Away q :=
  (MulEquiv.ofBijective _ (bijective_localizationAwayToSpecBasicOpen Q q)).symm

@[simp] theorem specBasicOpenSectionsEquiv_symm_mk (Q : Type u) [CommMonoid Q] (q a : Q)
    (n : ℕ) :
    (specBasicOpenSectionsEquiv Q q).symm (Localization.mk a ⟨q ^ n, n, rfl⟩) =
      specConst a (q ^ n) (basicOpenOpens q) (basicOpenOpens_le_basicOpenOpens_pow q n) :=
  localizationAwayToSpecBasicOpen_mk Q q a n

@[simp] theorem specBasicOpenSectionsEquiv_symm_monoidOf (Q : Type u) [CommMonoid Q] (q a : Q) :
    (specBasicOpenSectionsEquiv Q q).symm (Localization.Away.monoidOf q a) =
      specToOpen Q (basicOpenOpens q) a :=
  (Localization.Away.monoidOf q).lift_eq q (isUnit_specToOpen_on_basicOpen q) a

@[simp] theorem specBasicOpenSectionsEquiv_specToOpen (Q : Type u) [CommMonoid Q] (q a : Q) :
    specBasicOpenSectionsEquiv Q q (specToOpen Q (basicOpenOpens q) a) =
      Localization.Away.monoidOf q a := by
  rw [← specBasicOpenSectionsEquiv_symm_monoidOf Q q a, MulEquiv.apply_symm_apply]

/-- Categorical isomorphism in `CommMonCat` between sections on `basicOpenOpens q` and
`CommMonCat.of (Localization.Away q)`. -/
noncomputable def specBasicOpenSectionsIso (Q : Type u) [CommMonoid Q] (q : Q) :
    (specObj Q).presheaf.obj (op (basicOpenOpens q)) ≅
      CommMonCat.of (Localization.Away q) :=
  (specBasicOpenSectionsEquiv Q q).toCommMonCatIso

private def awayOneLocalizationMap (Q : Type u) [CommMonoid Q] :
    Submonoid.LocalizationMap.AwayMap (1 : Q) Q where
  toFun := _root_.id
  map_mul' _ _ := rfl
  isLocalizationMap :=
    { map_units := fun y => by
        obtain ⟨n, hn⟩ := y.2
        dsimp only at hn; rw [← hn, one_pow]; exact isUnit_one
      surj := fun z => ⟨⟨z, 1⟩, mul_one z⟩
      exists_of_eq := fun h => ⟨1, congrArg (1 * ·) h⟩ }

private noncomputable def awayOneMulEquiv (Q : Type u) [CommMonoid Q] :
    Localization.Away (1 : Q) ≃* Q :=
  Localization.Away.mulEquivOfQuotient (1 : Q) (awayOneLocalizationMap Q)

private theorem awayOneMulEquiv_symm_apply (Q : Type u) [CommMonoid Q] (a : Q) :
    (awayOneMulEquiv Q).symm a = Localization.Away.monoidOf (1 : Q) a := by
  rw [MulEquiv.symm_apply_eq]
  exact ((Localization.monoidOf (Submonoid.powers (1 : Q))).lift_eq
    (awayOneLocalizationMap Q).map_units a).symm

/-- The global sections of `specObj Q` are canonically isomorphic to `Q`. -/
noncomputable def specΓEquiv (Q : Type u) [CommMonoid Q] :
    (specObj Q).presheaf.obj (op ⊤) ≃* Q :=
  let iso : (specObj Q).presheaf.obj (op ⊤) ≅
      (specObj Q).presheaf.obj (op (basicOpenOpens 1)) :=
    (specObj Q).presheaf.mapIso (eqToIso (congrArg op basicOpenOpens_one.symm))
  iso.commMonCatIsoToMulEquiv.trans ((specBasicOpenSectionsEquiv Q 1).trans (awayOneMulEquiv Q))

@[simp] theorem specΓEquiv_symm_apply (Q : Type u) [CommMonoid Q] (a : Q) :
    (specΓEquiv Q).symm a = specToOpen Q ⊤ a := by
  have h1 : (specBasicOpenSectionsEquiv Q 1).symm ((awayOneMulEquiv Q).symm a) =
      specToOpen Q (basicOpenOpens 1) a := by
    rw [awayOneMulEquiv_symm_apply, specBasicOpenSectionsEquiv_symm_monoidOf]
  change (specObj Q).presheaf.map (eqToHom (congrArg op basicOpenOpens_one))
      ((specBasicOpenSectionsEquiv Q 1).symm ((awayOneMulEquiv Q).symm a)) = specToOpen Q ⊤ a
  rw [h1, ← eqToHom_op basicOpenOpens_one.symm]
  exact specToOpen_res (eqToHom basicOpenOpens_one.symm) a

@[simp] theorem specΓEquiv_specToOpen (Q : Type u) [CommMonoid Q] (a : Q) :
    specΓEquiv Q (specToOpen Q ⊤ a) = a := by
  rw [← specΓEquiv_symm_apply Q a, MulEquiv.apply_symm_apply]

/-- Categorical isomorphism `Γ(specObj Q, ⊤) ≅ Q` in `CommMonCat`. -/
noncomputable def specΓIso (Q : CommMonCat.{u}) :
    (specObj Q).presheaf.obj (op ⊤) ≅ Q :=
  (specΓEquiv Q).toCommMonCatIso

end BasicOpenAndGlobalSections

section Stalks

/-- Evaluation of a section of `specObj Q` over `U` at a point `p ∈ U`. -/
@[expose] noncomputable def specOpenToLocalization (Q : Type u) [CommMonoid Q]
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) (p : _root_.KatoSpectrum Q) (hp : p ∈ U) :
    (specObj Q).presheaf.obj (op U) ⟶ CommMonCat.of (Localization p.faceSubmonoid) :=
  CommMonCat.ofHom { toFun := fun s => s.1 ⟨p, hp⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }

@[simp] theorem specOpenToLocalization_specConst {Q : Type u} [CommMonoid Q]
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) (p : _root_.KatoSpectrum Q) (hp : p ∈ U)
    (a s : Q) (hs : U ≤ basicOpenOpens s) :
    specOpenToLocalization Q U p hp (specConst a s U hs) = Localization.mk a ⟨s, hs hp⟩ := rfl

@[simp] theorem specOpenToLocalization_specToOpen (Q : Type u) [CommMonoid Q]
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) (p : _root_.KatoSpectrum Q) (hp : p ∈ U) (a : Q)
      :
    specOpenToLocalization Q U p hp (specToOpen Q U a) =
      Localization.monoidOf p.faceSubmonoid a := rfl

private noncomputable def specStalkCocone (Q : Type u) [CommMonoid Q] (p : _root_.KatoSpectrum Q) :
    Cocone ((OpenNhds.inclusion (X := (specObj Q).toTopCat) p).op ⋙ (specObj Q).presheaf) where
  pt := CommMonCat.of (Localization p.faceSubmonoid)
  ι :=
    { app := fun U => specOpenToLocalization Q (unop U).1 p (unop U).2
      naturality := fun _ _ _ => rfl }

private noncomputable def specStalkToLocalization (Q : Type u) [CommMonoid Q]
    (p : _root_.KatoSpectrum Q) :
    (specObj Q).stalk p ⟶ CommMonCat.of (Localization p.faceSubmonoid) :=
  Limits.colimit.desc
    ((OpenNhds.inclusion (X := (specObj Q).toTopCat) p).op ⋙ (specObj Q).presheaf)
    (specStalkCocone Q p)

@[reassoc (attr := simp)]
private theorem germ_specStalkToLocalization (Q : Type u) [CommMonoid Q]
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) (p : _root_.KatoSpectrum Q) (hp : p ∈ U) :
    (specObj Q).presheaf.germ U p hp ≫ specStalkToLocalization Q p =
      specOpenToLocalization Q U p hp :=
  Limits.colimit.ι_desc (specStalkCocone Q p) (op ⟨U, hp⟩)

/-- The canonical specialization homomorphism `Q →* (specObj Q).stalk p`. -/
noncomputable def specToStalk (Q : Type u) [CommMonoid Q] (p : _root_.KatoSpectrum Q) :
    Q →* (specObj Q).stalk p :=
  ((specObj Q).presheaf.germ ⊤ p (Set.mem_univ p)).hom.comp (specToOpen Q ⊤)

private theorem isUnit_specToStalk (Q : Type u) [CommMonoid Q] (p : _root_.KatoSpectrum Q)
    (s : p.faceSubmonoid) : IsUnit (specToStalk Q p s.1) := by
  have hG := (isUnit_specToOpen_on_basicOpen s.1).map
    ((specObj Q).presheaf.germ (basicOpenOpens s.1) p s.2).hom
  have hRes : (specObj Q).presheaf.germ (basicOpenOpens s.1) p s.2
      (specToOpen Q (basicOpenOpens s.1) s.1) = specToStalk Q p s.1 := by
    change _ = (specObj Q).presheaf.germ ⊤ p (Set.mem_univ p) (specToOpen Q ⊤ s.1)
    rw [← TopCat.Presheaf.germ_res_apply (specObj Q).presheaf
      (homOfLE (le_top : basicOpenOpens s.1 ≤ ⊤)) p s.2]
    rfl
  rwa [hRes] at hG

private noncomputable def localizationToSpecStalk (Q : Type u) [CommMonoid Q]
    (p : _root_.KatoSpectrum Q) :
    CommMonCat.of (Localization p.faceSubmonoid) ⟶ (specObj Q).stalk p :=
  CommMonCat.ofHom ((Localization.monoidOf p.faceSubmonoid).lift (isUnit_specToStalk Q p))

private theorem localizationToSpecStalk_mk (Q : Type u) [CommMonoid Q]
    (p : _root_.KatoSpectrum Q) (a : Q) (s : p.faceSubmonoid) :
    localizationToSpecStalk Q p (Localization.mk a s) =
      (specObj Q).presheaf.germ (basicOpenOpens s.1) p s.2
        (specConst a s.1 (basicOpenOpens s.1) le_rfl) := by
  refine (isUnit_specToStalk Q p s).mul_right_cancel ?_
  have hMul : Localization.mk a s * Localization.monoidOf p.faceSubmonoid s.1 =
      Localization.monoidOf p.faceSubmonoid a := by
    rw [← Localization.mk_one_eq_monoidOf_mk, ← Localization.mk_one_eq_monoidOf_mk,
      Localization.mk_mul, mul_one]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by ac_rfl))
  have hStalk : specToStalk Q p s.1 =
      (specObj Q).presheaf.germ (basicOpenOpens s.1) p s.2
        (specToOpen Q (basicOpenOpens s.1) s.1) := by
    change (specObj Q).presheaf.germ ⊤ p (Set.mem_univ p) (specToOpen Q ⊤ s.1) = _
    rw [← TopCat.Presheaf.germ_res_apply (specObj Q).presheaf
      (homOfLE (le_top : basicOpenOpens s.1 ≤ ⊤)) p s.2]; rfl
  calc localizationToSpecStalk Q p (Localization.mk a s) * specToStalk Q p s.1
      = (Localization.monoidOf p.faceSubmonoid).lift (isUnit_specToStalk Q p)
          (Localization.mk a s * Localization.monoidOf p.faceSubmonoid s.1) := by
          rw [map_mul]; congr 1
          exact ((Localization.monoidOf p.faceSubmonoid).lift_eq _ _).symm
    _ = specToStalk Q p a := by
          rw [hMul]; exact (Localization.monoidOf p.faceSubmonoid).lift_eq _ _
    _ = (specObj Q).presheaf.germ (basicOpenOpens s.1) p s.2
          (specToOpen Q (basicOpenOpens s.1) a) := by
          change (specObj Q).presheaf.germ ⊤ p (Set.mem_univ p) (specToOpen Q ⊤ a) = _
          rw [← TopCat.Presheaf.germ_res_apply (specObj Q).presheaf
            (homOfLE (le_top : basicOpenOpens s.1 ≤ ⊤)) p s.2]; rfl
    _ = (specObj Q).presheaf.germ (basicOpenOpens s.1) p s.2
          (specConst a s.1 (basicOpenOpens s.1) le_rfl *
            specToOpen Q (basicOpenOpens s.1) s.1) := by
          congr 1
          rw [specToOpen_apply, specToOpen_apply, specConst_mul]
          exact specConst_eq_of_mul_eq _ _ (by ac_rfl)
    _ = (specObj Q).presheaf.germ (basicOpenOpens s.1) p s.2
          (specConst a s.1 (basicOpenOpens s.1) le_rfl) * specToStalk Q p s.1 := by
          rw [map_mul, ← hStalk]

/-- The stalk of `specObj Q` at `p : KatoSpectrum Q` is canonically isomorphic to
`CommMonCat.of (Localization p.faceSubmonoid)`. -/
noncomputable def specStalkIso (Q : Type u) [CommMonoid Q] (p : _root_.KatoSpectrum Q) :
    (specObj Q).stalk p ≅ CommMonCat.of (Localization p.faceSubmonoid) where
  hom := specStalkToLocalization Q p
  inv := localizationToSpecStalk Q p
  hom_inv_id := by
    apply TopCat.Presheaf.stalk_hom_ext; intro U hpU; ext s
    obtain ⟨V, hpV, iVU, a, b, hw⟩ := s.2 ⟨p, hpU⟩
    have hbp : b ∈ p.faceSubmonoid := (hw ⟨p, hpV⟩).1
    let W : Opens (TopCat.of (_root_.KatoSpectrum Q)) := V ⊓ basicOpenOpens b
    have hpW : p ∈ W := ⟨hpV, hbp⟩
    have hWU : W ≤ U := inf_le_left.trans iVU.le
    have hResS : (specObj Q).presheaf.map (homOfLE hWU).op s = specConst a b W inf_le_right :=
      Subtype.ext <| funext fun ⟨x, hx⟩ => (hw ⟨x, (hx : x ∈ V ∧ x ∈ basicOpenOpens b).1⟩).2
    rw [Category.comp_id, germ_specStalkToLocalization_assoc]
    change localizationToSpecStalk Q p (s.1 ⟨p, hpU⟩) = _
    have hsP : s.1 ⟨p, hpU⟩ = Localization.mk a ⟨b, hbp⟩ := (hw ⟨p, hpV⟩).2
    rw [hsP, localizationToSpecStalk_mk Q p a ⟨b, hbp⟩,
      ← TopCat.Presheaf.germ_res_apply (specObj Q).presheaf (homOfLE inf_le_right) p hpW,
      ← TopCat.Presheaf.germ_res_apply (specObj Q).presheaf (homOfLE hWU) p hpW,
      specConst_res, hResS]
  inv_hom_id := by
    apply CommMonCat.hom_ext
    refine (Localization.monoidOf p.faceSubmonoid).epic_of_localizationMap
      (MonoidHom.ext fun a => ?_)
    change specStalkToLocalization Q p (localizationToSpecStalk Q p
      (Localization.monoidOf p.faceSubmonoid a)) = Localization.monoidOf p.faceSubmonoid a
    rw [show localizationToSpecStalk Q p (Localization.monoidOf p.faceSubmonoid a) =
        specToStalk Q p a from
      (Localization.monoidOf p.faceSubmonoid).lift_eq (isUnit_specToStalk Q p) a]
    change specStalkToLocalization Q p
        ((specObj Q).presheaf.germ ⊤ p (Set.mem_univ p) (specToOpen Q ⊤ a)) = _
    rw [← CommMonCat.comp_apply, germ_specStalkToLocalization]
    rfl

/-- `MulEquiv` version of `specStalkIso`. -/
noncomputable def specStalkEquiv (Q : Type u) [CommMonoid Q] (p : _root_.KatoSpectrum Q) :
    (specObj Q).stalk p ≃* Localization p.faceSubmonoid :=
  (specStalkIso Q p).commMonCatIsoToMulEquiv

@[simp] theorem specStalkIso_hom_germ (Q : Type u) [CommMonoid Q]
    (U : Opens (TopCat.of (_root_.KatoSpectrum Q))) (p : _root_.KatoSpectrum Q) (hp : p ∈ U) :
    (specObj Q).presheaf.germ U p hp ≫ (specStalkIso Q p).hom =
      specOpenToLocalization Q U p hp :=
  germ_specStalkToLocalization Q U p hp

@[simp] theorem specStalkIso_inv_monoidOf (Q : Type u) [CommMonoid Q] (p : _root_.KatoSpectrum Q)
  (a : Q) :
    (specStalkIso Q p).inv (Localization.monoidOf p.faceSubmonoid a) = specToStalk Q p a :=
  (Localization.monoidOf p.faceSubmonoid).lift_eq (isUnit_specToStalk Q p) a

theorem spec_basicOpen_specToOpen (Q : Type u) [CommMonoid Q] (q : Q) :
    (specObj Q).basicOpen (specToOpen Q ⊤ q) = basicOpenOpens q := by
  ext p
  rw [SetLike.mem_coe, SetLike.mem_coe, LocallyMonoidalSpace.mem_basicOpen_iff,
    mem_basicOpenOpens_iff]
  constructor
  · rintro ⟨_, hUnit⟩ hq
    have hUnit' := hUnit.map (specStalkIso Q p).hom.hom
    rw [← CommMonCat.comp_apply, specStalkIso_hom_germ] at hUnit'
    obtain ⟨z, hz⟩ := hUnit'.exists_right_inv
    obtain ⟨a, s, rfl⟩ := (Localization.monoidOf p.faceSubmonoid).mk'_surjective z
    rw [← Localization.mk_eq_monoidOf_mk'] at hz
    change Localization.monoidOf p.faceSubmonoid q * Localization.mk a s = 1 at hz
    rw [← Localization.mk_one_eq_monoidOf_mk, Localization.mk_mul, one_mul,
      ← Localization.mk_one (S := p.faceSubmonoid),
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hz
    obtain ⟨c, hc⟩ := hz; dsimp only at hc
    simp only [OneMemClass.coe_one, one_mul, mul_one] at hc
    exact p.faceSubmonoid.mul_mem c.2 s.2 (hc ▸ p.mul_mem_left c.1 (p.mul_mem_right hq a))
  · intro hq; refine ⟨Set.mem_univ p, ?_⟩
    have hUnit := (Localization.monoidOf p.faceSubmonoid).map_units ⟨q, hq⟩
    have hStalk : ((specObj Q).presheaf.germ ⊤ p (Set.mem_univ p) (specToOpen Q ⊤ q)) =
        (specStalkIso Q p).inv (Localization.monoidOf p.faceSubmonoid q) := by
      rw [specStalkIso_inv_monoidOf]; rfl
    rw [hStalk]; exact hUnit.map (specStalkIso Q p).inv.hom

end Stalks

section Functor

/-- Induced map on localizations at face submonoids along `f : P →* Q`. -/
@[expose] noncomputable def specLocalizationsComap {P Q : Type u} [CommMonoid P] [CommMonoid Q]
    (f : P →* Q) (p : _root_.KatoSpectrum Q) :
    Localization (comap f p).faceSubmonoid →* Localization p.faceSubmonoid :=
  (Localization.monoidOf (comap f p).faceSubmonoid).map
    (fun (y : (comap f p).faceSubmonoid) => (y.2 : f y.1 ∈ p.faceSubmonoid))
    (Localization.monoidOf p.faceSubmonoid)

@[simp] theorem specLocalizationsComap_mk {P Q : Type u} [CommMonoid P] [CommMonoid Q]
    (f : P →* Q) (p : _root_.KatoSpectrum Q) (a : P) (b : (comap f p).faceSubmonoid) :
    specLocalizationsComap f p (Localization.mk a b) = Localization.mk (f a) ⟨f b.1, b.2⟩ := by
  rw [Localization.mk_eq_monoidOf_mk', Localization.mk_eq_monoidOf_mk']
  exact Submonoid.LocalizationMap.map_mk' _ _ a b

@[simp] theorem specLocalizationsComap_id {Q : Type u} [CommMonoid Q] (p : _root_.KatoSpectrum Q) :
    specLocalizationsComap (MonoidHom.id Q) p = MonoidHom.id _ :=
  (Localization.monoidOf _).epic_of_localizationMap <| MonoidHom.ext fun m =>
    Submonoid.LocalizationMap.map_eq _ (fun y => y.2) m

theorem specLocalizationsComap_comp {P Q R : Type u} [CommMonoid P] [CommMonoid Q]
    [CommMonoid R] (f : P →* Q) (g : Q →* R) (p : _root_.KatoSpectrum R) :
    specLocalizationsComap (g.comp f) p =
      (specLocalizationsComap g p).comp (specLocalizationsComap f (comap g p)) := by
  refine (Localization.monoidOf (comap (g.comp f) p).faceSubmonoid).epic_of_localizationMap <|
    MonoidHom.ext fun m => ?_
  have h1 : (Localization.monoidOf (comap (g.comp f) p).faceSubmonoid) m =
      Localization.mk m (1 : (comap (g.comp f) p).faceSubmonoid) :=
    (Localization.mk_one_eq_monoidOf_mk m).symm
  have h2 : (Localization.monoidOf (comap f (comap g p)).faceSubmonoid) m =
      Localization.mk m (1 : (comap f (comap g p)).faceSubmonoid) :=
    (Localization.mk_one_eq_monoidOf_mk m).symm
  change specLocalizationsComap (g.comp f) p
      (Localization.monoidOf (comap (g.comp f) p).faceSubmonoid m) =
    specLocalizationsComap g p (specLocalizationsComap f (comap g p)
      (Localization.monoidOf (comap f (comap g p)).faceSubmonoid m))
  rw [h1, h2, specLocalizationsComap_mk, specLocalizationsComap_mk, specLocalizationsComap_mk]
  rfl

private theorem isUnit_monoidOf_iff {Q : Type u} [CommMonoid Q] (p : _root_.KatoSpectrum Q) (x : Q)
    :
    IsUnit (Localization.monoidOf p.faceSubmonoid x) ↔ x ∈ p.faceSubmonoid := by
  constructor
  · intro hx hxMem; obtain ⟨z, hz⟩ := hx.exists_right_inv
    obtain ⟨a, s, rfl⟩ := (Localization.monoidOf p.faceSubmonoid).mk'_surjective z
    rw [← Localization.mk_eq_monoidOf_mk', ← Localization.mk_one_eq_monoidOf_mk,
      Localization.mk_mul, one_mul, ← Localization.mk_one (S := p.faceSubmonoid),
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hz
    obtain ⟨c, hc⟩ := hz; dsimp only at hc
    simp only [OneMemClass.coe_one, one_mul, mul_one] at hc
    exact p.faceSubmonoid.mul_mem c.2 s.2 (hc ▸ p.mul_mem_left c.1 (p.mul_mem_right hxMem a))
  · exact fun hx => (Localization.monoidOf p.faceSubmonoid).map_units ⟨x, hx⟩

theorem isLocalHom_specLocalizationsComap {P Q : Type u} [CommMonoid P] [CommMonoid Q]
    (f : P →* Q) (p : _root_.KatoSpectrum Q) : IsLocalHom (specLocalizationsComap f p) where
  map_nonunit z hz := by
    obtain ⟨a, b, rfl⟩ := (Localization.monoidOf (comap f p).faceSubmonoid).mk'_surjective z
    rw [← Localization.mk_eq_monoidOf_mk', specLocalizationsComap_mk] at hz
    have hb := (Localization.monoidOf p.faceSubmonoid).map_units ⟨f b.1, b.2⟩
    have hfa : IsUnit (Localization.monoidOf p.faceSubmonoid (f a)) := by
      have hMul : Localization.mk (f a) ⟨f b.1, b.2⟩ *
          Localization.monoidOf p.faceSubmonoid (f b.1) =
            Localization.monoidOf p.faceSubmonoid (f a) := by
        rw [← Localization.mk_one_eq_monoidOf_mk, Localization.mk_mul, mul_one]
        exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by ac_rfl))
      exact hMul ▸ hz.mul hb
    have hInvB : IsUnit (Localization.mk (1 : P) b) :=
      isUnit_iff_exists_inv.mpr ⟨Localization.mk b.1 1, by
        rw [Localization.mk_mul, one_mul, mul_one, Localization.mk_self]⟩
    have hMkA := (Localization.monoidOf (comap f p).faceSubmonoid).map_units
      ⟨a, (isUnit_monoidOf_iff p (f a)).mp hfa⟩
    rw [← Localization.mk_eq_monoidOf_mk', show Localization.mk a b =
      Localization.monoidOf (comap f p).faceSubmonoid a * Localization.mk (1 : P) b from by
      rw [← Localization.mk_one_eq_monoidOf_mk, Localization.mk_mul, mul_one, one_mul]]
    exact hMkA.mul hInvB

/-- Comorphism on structure sheaves induced by `f : P ⟶ Q` in `CommMonCat`. -/
@[expose] noncomputable def specMapC {P Q : CommMonCat.{u}} (f : P ⟶ Q) :
    (specObj P).presheaf ⟶ TopCat.ofHom (comap f.hom) _* (specObj Q).presheaf where
  app U := CommMonCat.ofHom
    { toFun := fun s =>
        ⟨fun y => specLocalizationsComap f.hom y.1 (s.1 ⟨comap f.hom y.1, y.2⟩), by
          rintro ⟨p, hp⟩
          obtain ⟨W, hpW, iWU, a, b, hw⟩ := s.2 ⟨comap f.hom p, hp⟩
          refine ⟨(Opens.map (TopCat.ofHom (comap f.hom))).obj W ⊓
              (Opens.map (TopCat.ofHom (comap f.hom))).obj (unop U),
            ⟨hpW, hp⟩, homOfLE inf_le_right, f.hom a, f.hom b, fun y => ?_⟩
          have hy : y.1 ∈ (Opens.map (TopCat.ofHom (comap f.hom))).obj W ∧
              y.1 ∈ (Opens.map (TopCat.ofHom (comap f.hom))).obj (unop U) := y.2
          obtain ⟨hby, hsy⟩ := hw ⟨comap f.hom y.1, hy.1⟩
          dsimp only at hsy
          refine ⟨hby, ?_⟩
          have hsi : iWU.le hy.1 = hy.2 := rfl
          change specLocalizationsComap f.hom y.1 (s.1 ⟨comap f.hom y.1, hy.2⟩) = _
          rw [← hsi, hsy, specLocalizationsComap_mk]⟩
      map_one' := Subtype.ext <| funext fun _ => map_one _
      map_mul' := fun _ _ => Subtype.ext <| funext fun _ => map_mul _ _ _ }
  naturality _ _ _ := rfl

theorem specMapC_stalkMap_comp_specStalkIso {P Q : CommMonCat.{u}} (f : P ⟶ Q)
    (p : _root_.KatoSpectrum Q) :
    (PresheafedSpace.Hom.mk (TopCat.ofHom (comap f.hom)) (specMapC f) :
        (specObj Q).toPresheafedSpace ⟶ (specObj P).toPresheafedSpace).stalkMap p ≫
      (specStalkIso Q p).hom =
      (specStalkIso P (comap f.hom p)).hom ≫ CommMonCat.ofHom (specLocalizationsComap f.hom p) := by
  let φ : (specObj Q).toPresheafedSpace ⟶ (specObj P).toPresheafedSpace :=
    PresheafedSpace.Hom.mk (TopCat.ofHom (comap f.hom)) (specMapC f)
  apply TopCat.Presheaf.stalk_hom_ext
  intro (U : Opens (TopCat.of (_root_.KatoSpectrum P))) hpU
  have hL : (specObj P).presheaf.germ U (φ.base p) hpU ≫ φ.stalkMap p ≫ (specStalkIso Q p).hom =
      φ.c.app (op U) ≫ specOpenToLocalization Q ((Opens.map φ.base).obj U) p hpU := by
    rw [PresheafedSpace.stalkMap_germ_assoc φ U p hpU]
    congr 1
    exact specStalkIso_hom_germ Q ((Opens.map φ.base).obj U) p hpU
  have hR : (specObj P).presheaf.germ U (comap f.hom p) hpU ≫
        (specStalkIso P (comap f.hom p)).hom ≫
          CommMonCat.ofHom (specLocalizationsComap f.hom p) =
      specOpenToLocalization P U (comap f.hom p) hpU ≫
        CommMonCat.ofHom (specLocalizationsComap f.hom p) := by
    rw [← Category.assoc, specStalkIso_hom_germ]
  change (specObj P).presheaf.germ U (φ.base p) hpU ≫ φ.stalkMap p ≫ (specStalkIso Q p).hom =
    (specObj P).presheaf.germ U (comap f.hom p) hpU ≫
      (specStalkIso P (comap f.hom p)).hom ≫ CommMonCat.ofHom (specLocalizationsComap f.hom p)
  rw [hL, hR]
  apply CommMonCat.hom_ext
  ext s
  rfl

theorem isLocalHom_specMapC_stalkMap {P Q : CommMonCat.{u}} (f : P ⟶ Q) (p : _root_.KatoSpectrum Q)
    :
    IsLocalHom ((PresheafedSpace.Hom.mk (TopCat.ofHom (comap f.hom))
      (specMapC f) : (specObj Q).toPresheafedSpace ⟶
        (specObj P).toPresheafedSpace).stalkMap p).hom := by
  have hEq : (PresheafedSpace.Hom.mk (TopCat.ofHom (comap f.hom)) (specMapC f) :
      (specObj Q).toPresheafedSpace ⟶ (specObj P).toPresheafedSpace).stalkMap p =
      (specStalkIso P (comap f.hom p)).hom ≫
        CommMonCat.ofHom (specLocalizationsComap f.hom p) ≫ (specStalkIso Q p).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact specMapC_stalkMap_comp_specStalkIso f p
  rw [hEq, CommMonCat.hom_comp, CommMonCat.hom_comp]
  have _ : IsLocalHom (specStalkIso P (comap f.hom p)).hom.hom := commMonCat_isLocalHom_of_isIso _
  have _ : IsLocalHom (specLocalizationsComap f.hom p) := isLocalHom_specLocalizationsComap f.hom p
  have _ : IsLocalHom (specStalkIso Q p).inv.hom := commMonCat_isLocalHom_of_isIso _
  exact MonoidHom.isLocalHom_comp _ _

/-- Induced morphism `specObj Q ⟶ specObj P` from a commutative monoid homomorphism `P ⟶ Q`. -/
@[expose, implicit_reducible] noncomputable def specMap {P Q : CommMonCat.{u}} (f : P ⟶ Q) :
    specObj Q ⟶ specObj P :=
  homMk ⟨⟨TopCat.ofHom (comap f.hom), specMapC f⟩⟩ (isLocalHom_specMapC_stalkMap f)

theorem specMap_id (Q : CommMonCat.{u}) : specMap (𝟙 Q) = 𝟙 (specObj Q) := by
  apply Hom.ext'; refine PresheafedSpace.ext _ _ (by ext; rfl) ?_; ext U s
  rw [NatTrans.comp_app, Functor.whiskerRight_app]
  refine Subtype.ext <| funext fun ⟨y, _⟩ => ?_
  change specLocalizationsComap (MonoidHom.id Q) y (s.1 ⟨y, _⟩) = s.1 ⟨y, _⟩
  rw [specLocalizationsComap_id]
  rfl

theorem specMap_comp {P Q R : CommMonCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    specMap (f ≫ g) = specMap g ≫ specMap f := by
  apply Hom.ext'; refine PresheafedSpace.ext _ _ (by ext; rfl) ?_; ext U s
  rw [NatTrans.comp_app, Functor.whiskerRight_app]
  refine Subtype.ext <| funext fun ⟨y, _⟩ => ?_
  change specLocalizationsComap (g.hom.comp f.hom) y (s.1 ⟨_, _⟩) =
    specLocalizationsComap g.hom y (specLocalizationsComap f.hom (comap g.hom y) (s.1 ⟨_, _⟩))
  rw [specLocalizationsComap_comp]
  rfl

/-- The contravariant affine spectrum functor `CommMonCat.{u}ᵒᵖ ⥤ LocallyMonoidalSpace.{u}`. -/
@[expose, implicit_reducible] noncomputable def spec :
    CommMonCat.{u}ᵒᵖ ⥤ LocallyMonoidalSpace.{u} where
  obj Q := specObj Q.unop
  map f := specMap f.unop
  map_id Q := specMap_id Q.unop
  map_comp f g := specMap_comp g.unop f.unop

@[simp] theorem spec_obj_carrier (Q : CommMonCat.{u}ᵒᵖ) :
    (spec.obj Q).toTopCat = TopCat.of (_root_.KatoSpectrum Q.unop) := rfl

@[simp] theorem spec_map_base {P Q : CommMonCat.{u}ᵒᵖ} (f : P ⟶ Q) :
    (spec.map f).base = TopCat.ofHom (comap f.unop.hom) := rfl

theorem spec_map_c_specConst {P Q : CommMonCat.{u}} (f : P ⟶ Q) (a s : P)
    (U : Opens (TopCat.of (_root_.KatoSpectrum P))) (hs : U ≤ basicOpenOpens s) :
    (spec.map f.op).c.app (op U) (specConst a s U hs) =
      specConst (f.hom a) (f.hom s) ((Opens.map (spec.map f.op).base).obj U)
        (fun _ hx => hs hx) := by
  refine Subtype.ext <| funext fun y => ?_
  exact specLocalizationsComap_mk f.hom y.1 a ⟨s, hs y.2⟩

theorem spec_map_c_specToOpen {P Q : CommMonCat.{u}} (f : P ⟶ Q)
    (U : Opens (TopCat.of (_root_.KatoSpectrum P))) (a : P) :
    (spec.map f.op).c.app (op U) (specToOpen P U a) =
      specToOpen Q ((Opens.map (spec.map f.op).base).obj U) (f.hom a) := by
  rw [specToOpen_apply, spec_map_c_specConst]
  refine Subtype.ext <| funext fun _ => ?_
  simp only [specToOpen_apply, specConst, map_one]

theorem spec_map_stalkMap_comp_specStalkIso {P Q : Type u} [CommMonoid P] [CommMonoid Q]
    (f : P →* Q) (p : _root_.KatoSpectrum Q) :
    (spec.map (CommMonCat.ofHom f).op).stalkMap p ≫ (specStalkIso Q p).hom =
      (specStalkIso P (comap f p)).hom ≫ CommMonCat.ofHom (specLocalizationsComap f p) :=
  specMapC_stalkMap_comp_specStalkIso (CommMonCat.ofHom f) p

end Functor

section OpenImmersionAway

private noncomputable def specLocalizationsComapIsoOfAwayMap {Q Q' : Type u} [CommMonoid Q]
    [CommMonoid Q'] {q : Q} (f : Submonoid.LocalizationMap.AwayMap q Q')
    (p' : _root_.KatoSpectrum Q') :
    CommMonCat.of (Localization (comap f.toMonoidHom p').faceSubmonoid) ≅
      CommMonCat.of (Localization p'.faceSubmonoid) := by
  have hqFace : q ∈ (comap f.toMonoidHom p').faceSubmonoid :=
    p'.notMem_of_isUnit (f.map_units ⟨q, Submonoid.mem_powers q⟩)
  have hqUnit :=
    (Localization.monoidOf (comap f.toMonoidHom p').faceSubmonoid).map_units ⟨q, hqFace⟩
  let g : Q' →* Localization (comap f.toMonoidHom p').faceSubmonoid := f.lift q hqUnit
  have hgUnits : ∀ y : p'.faceSubmonoid, IsUnit (g y.1) := by
    rintro ⟨y, hy⟩; obtain ⟨⟨a, _, n, rfl⟩, hyz⟩ := f.surj y
    have hqnUnit : IsUnit (f (q ^ n)) := f.map_units ⟨q ^ n, n, rfl⟩
    have haFace : a ∈ (comap f.toMonoidHom p').faceSubmonoid := fun ha =>
      (p'.mem_or_mem (hyz.symm ▸ (ha : f a ∈ p'))).elim hy (p'.notMem_of_isUnit hqnUnit)
    have hga : IsUnit (g (f a)) := by
      rw [f.lift_eq q hqUnit a]; exact (Localization.monoidOf _).map_units ⟨a, haFace⟩
    rw [← hyz, map_mul] at hga; exact (IsUnit.mul_iff.mp hga).1
  let invHom := (Localization.monoidOf p'.faceSubmonoid).lift hgUnits
  refine
    { hom := CommMonCat.ofHom (specLocalizationsComap f.toMonoidHom p')
      inv := CommMonCat.ofHom invHom
      hom_inv_id := CommMonCat.hom_ext <| (Localization.monoidOf _).epic_of_localizationMap <|
        MonoidHom.ext fun a => by
          change invHom (specLocalizationsComap f.toMonoidHom p' (Localization.monoidOf _ a)) = _
          rw [show specLocalizationsComap f.toMonoidHom p' (Localization.monoidOf _ a) =
              Localization.monoidOf p'.faceSubmonoid (f a) from
            Submonoid.LocalizationMap.map_eq _ (fun y => y.2) a]
          exact ((Localization.monoidOf p'.faceSubmonoid).lift_eq hgUnits (f a)).trans
            (f.lift_eq q hqUnit a)
      inv_hom_id := CommMonCat.hom_ext <| (Localization.monoidOf _).epic_of_localizationMap <|
        MonoidHom.ext fun z => by
          change specLocalizationsComap f.toMonoidHom p'
              (invHom (Localization.monoidOf p'.faceSubmonoid z)) = _
          rw [(Localization.monoidOf p'.faceSubmonoid).lift_eq hgUnits z]
          obtain ⟨⟨a, _, n, rfl⟩, hz⟩ := f.surj z
          have hUnit := (Localization.monoidOf p'.faceSubmonoid).map_units
            ⟨f (q ^ n), p'.notMem_of_isUnit (f.map_units ⟨q ^ n, n, rfl⟩)⟩
          have hLift : g (f (q ^ n)) = Localization.monoidOf _ (q ^ n) :=
            f.lift_eq q hqUnit (q ^ n)
          refine hUnit.mul_right_cancel ?_
          calc specLocalizationsComap f.toMonoidHom p' (g z) *
                Localization.monoidOf p'.faceSubmonoid (f (q ^ n))
              = specLocalizationsComap f.toMonoidHom p'
                  (g z * Localization.monoidOf _ (q ^ n)) := by
                  rw [map_mul]; congr 1
                  exact (Submonoid.LocalizationMap.map_eq _ (fun y => y.2) (q ^ n)).symm
            _ = specLocalizationsComap f.toMonoidHom p' (g (z * f (q ^ n))) := by
                  rw [← hLift, ← map_mul g]
            _ = Localization.monoidOf p'.faceSubmonoid (f a) := by
                  rw [hz, f.lift_eq q hqUnit a]
                  exact Submonoid.LocalizationMap.map_eq _ (fun y => y.2) a
            _ = Localization.monoidOf p'.faceSubmonoid z *
                  Localization.monoidOf p'.faceSubmonoid (f (q ^ n)) := by rw [← map_mul, hz] }

/-- Every localization map away from `q : Q` induces an open immersion on `spec`. -/
theorem isOpenImmersion_spec_map_of_awayMap {Q Q' : Type u} [CommMonoid Q] [CommMonoid Q']
    {q : Q} (f : Submonoid.LocalizationMap.AwayMap q Q') :
    IsOpenImmersion (spec.map (CommMonCat.ofHom f.toMonoidHom).op) := by
  refine SheafedSpace.IsOpenImmersion.of_stalk_iso _ (isOpenEmbedding_comap_of_awayMap f) (H := ?_)
  intro (p' : _root_.KatoSpectrum Q')
  have hComm := spec_map_stalkMap_comp_specStalkIso f.toMonoidHom p'
  have _ : IsIso (CommMonCat.ofHom (specLocalizationsComap f.toMonoidHom p')) :=
    (specLocalizationsComapIsoOfAwayMap f p').isIso_hom
  have hStalk : (spec.map (CommMonCat.ofHom f.toMonoidHom).op).toShHom.hom.stalkMap p' =
      (specStalkIso Q (comap f.toMonoidHom p')).hom ≫
        CommMonCat.ofHom (specLocalizationsComap f.toMonoidHom p') ≫ (specStalkIso Q' p').inv := by
    change (spec.map (CommMonCat.ofHom f.toMonoidHom).op).stalkMap p' = _
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hComm
  rw [hStalk]; infer_instance

/-- The canonical localization away from `q : Q` induces an open immersion on `spec`. -/
@[instance] theorem isOpenImmersion_spec_map_of_away (Q : Type u) [CommMonoid Q] (q : Q) :
    IsOpenImmersion (spec.map (CommMonCat.ofHom (Localization.Away.monoidOf q).toMonoidHom).op) :=
  isOpenImmersion_spec_map_of_awayMap (Localization.Away.monoidOf q)

theorem range_spec_map_of_awayMap {Q Q' : Type u} [CommMonoid Q] [CommMonoid Q']
    {q : Q} (f : Submonoid.LocalizationMap.AwayMap q Q') :
    Set.range (spec.map (CommMonCat.ofHom f.toMonoidHom).op).base =
      _root_.KatoSpectrum.basicOpen q :=
  range_comap_of_awayMap f

/-- The topological range of `spec.map (AwayMap q Q')` equals `basicOpenOpens q`. -/
theorem opensRange_spec_map_of_awayMap {Q Q' : Type u} [CommMonoid Q] [CommMonoid Q']
    {q : Q} (f : Submonoid.LocalizationMap.AwayMap q Q') :
    let _ := isOpenImmersion_spec_map_of_awayMap f
    IsOpenImmersion.opensRange (spec.map (CommMonCat.ofHom f.toMonoidHom).op) =
      basicOpenOpens q :=
  Opens.ext (range_comap_of_awayMap f)

/-- Restricting `specObj Q` to a basic open `basicOpenOpens q` is canonically isomorphic to
`specObj (Localization.Away q)`. -/
noncomputable def specRestrictBasicOpenIso (Q : Type u) [CommMonoid Q] (q : Q) :
    (spec.obj (op (CommMonCat.of Q))).restrict (basicOpenOpens q) ≅
      spec.obj (op (CommMonCat.of (Localization.Away q))) where
  hom := IsOpenImmersion.lift
    (spec.map (CommMonCat.ofHom (Localization.Away.monoidOf q).toMonoidHom).op)
    ((spec.obj (op (CommMonCat.of Q))).ofRestrict (basicOpenOpens q))
    (le_of_eq <| by
      rw [range_ofRestrict, coe_basicOpenOpens,
        range_spec_map_of_awayMap (Localization.Away.monoidOf q)])
  inv := IsOpenImmersion.lift
    ((spec.obj (op (CommMonCat.of Q))).ofRestrict (basicOpenOpens q))
    (spec.map (CommMonCat.ofHom (Localization.Away.monoidOf q).toMonoidHom).op)
    (le_of_eq <| by
      rw [range_ofRestrict, coe_basicOpenOpens,
        range_spec_map_of_awayMap (Localization.Away.monoidOf q)])
  hom_inv_id := by
    rw [← cancel_mono ((spec.obj (op (CommMonCat.of Q))).ofRestrict (basicOpenOpens q))]
    simp
  inv_hom_id := by
    rw [← cancel_mono
      (spec.map (CommMonCat.ofHom (Localization.Away.monoidOf q).toMonoidHom).op)]
    simp

@[reassoc (attr := simp)]
theorem specRestrictBasicOpenIso_hom_comp (Q : Type u) [CommMonoid Q] (q : Q) :
    (specRestrictBasicOpenIso Q q).hom ≫
        spec.map (CommMonCat.ofHom (Localization.Away.monoidOf q).toMonoidHom).op =
      (spec.obj (op (CommMonCat.of Q))).ofRestrict (basicOpenOpens q) :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem specRestrictBasicOpenIso_inv_comp (Q : Type u) [CommMonoid Q] (q : Q) :
    (specRestrictBasicOpenIso Q q).inv ≫
        (spec.obj (op (CommMonCat.of Q))).ofRestrict (basicOpenOpens q) =
      spec.map (CommMonCat.ofHom (Localization.Away.monoidOf q).toMonoidHom).op :=
  IsOpenImmersion.lift_fac _ _ _

end OpenImmersionAway

section SubgroupClosure

/-- If `N` is a finitely generated submonoid of a commutative group `M`, then the inclusion
`N →* (Subgroup.closure (N : Set M)).toSubmonoid` is a localization away from a single element
`q : N`. -/
theorem isAwayMap_inclusion_subgroupClosure_of_fg {M : Type u} [CommGroup M]
    (N : Submonoid M) (hN : N.FG) :
    ∃ (q : N) (f : Submonoid.LocalizationMap.AwayMap q
        (Subgroup.closure (N : Set M)).toSubmonoid),
      f.toMonoidHom =
        N.inclusion (Subgroup.subset_closure : N ≤ (Subgroup.closure (N : Set M)).toSubmonoid) := by
  classical
  obtain ⟨s, hsClos, hsFin⟩ := (Submonoid.fg_iff N).mp hN
  let t : Finset M := hsFin.toFinset
  have htClos : Submonoid.closure (t : Set M) = N := by simpa [t] using hsClos
  have hProdMem : ∀ u : Finset M, (∀ x ∈ u, x ∈ N) → ∏ x ∈ u, x ∈ N := by
    intro u hu; induction u using Finset.induction with
    | empty => simp
    | @insert a u ha ih =>
      rw [Finset.prod_insert ha]
      exact N.mul_mem (hu a (Finset.mem_insert_self a u))
        (ih fun x hx => hu x (Finset.mem_insert_of_mem hx))
  let q : N := ⟨∏ x ∈ t, x, hProdMem t fun x hx => htClos ▸ Submonoid.subset_closure hx⟩
  have hSubDiv : ∀ b : M, b ∈ Submonoid.closure (t : Set M) →
      ∃ (c : N) (k : ℕ), b * c.1 = q.1 ^ k := by
    intro b hb; induction hb using Submonoid.closure_induction with
    | mem x hx =>
      refine ⟨⟨∏ y ∈ t.erase x, y,
          hProdMem _ fun y hy => htClos ▸ Submonoid.subset_closure (Finset.erase_subset x t hy)⟩,
        1, ?_⟩
      simpa [q] using Finset.mul_prod_erase t _root_.id hx
    | one => exact ⟨1, 0, by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨cx, kx, hxEq⟩ := ihx; obtain ⟨cy, ky, hyEq⟩ := ihy
      refine ⟨cx * cy, kx + ky, ?_⟩
      change (x * y) * (cx.1 * cy.1) = q.1 ^ (kx + ky); rw [pow_add, ← hxEq, ← hyEq]; ac_rfl
  have hGrpDiv : ∀ z ∈ Subgroup.closure (N : Set M), ∃ (a : N) (k : ℕ), z * (q.1 ^ k) = a.1 := by
    intro z hz; induction hz using Subgroup.closure_induction with
    | mem x hx => exact ⟨⟨x, hx⟩, 0, by simp⟩
    | one => exact ⟨1, 0, by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨ax, kx, hxq⟩ := ihx; obtain ⟨ay, ky, hyq⟩ := ihy
      refine ⟨ax * ay, kx + ky, ?_⟩
      calc x * y * q.1 ^ (kx + ky) = (x * q.1 ^ kx) * (y * q.1 ^ ky) := by rw [pow_add]; ac_rfl
        _ = ax.1 * ay.1 := by rw [hxq, hyq]
    | inv x _ ihx =>
      obtain ⟨a, k, hxq⟩ := ihx; obtain ⟨c, m, hcm⟩ := hSubDiv a.1 (htClos.symm ▸ a.2)
      refine ⟨⟨q.1 ^ k * c.1, N.mul_mem (pow_mem q.2 k) c.2⟩, m, ?_⟩
      calc x⁻¹ * q.1 ^ m = x⁻¹ * (a.1 * c.1) := by rw [hcm]
        _ = x⁻¹ * ((x * q.1 ^ k) * c.1) := by rw [hxq]
        _ = (x⁻¹ * x) * (q.1 ^ k * c.1) := by ac_rfl
        _ = q.1 ^ k * c.1 := by rw [inv_mul_cancel, one_mul]
  let incl := N.inclusion
    (Subgroup.subset_closure : N ≤ (Subgroup.closure (N : Set M)).toSubmonoid)
  have hLoc : Submonoid.IsLocalizationMap (Submonoid.powers q) incl :=
    { map_units := fun y =>
        isUnit_iff_exists_inv.mpr ⟨⟨(incl y).1⁻¹, Subgroup.inv_mem _ (incl y).2⟩,
          Subtype.ext (mul_inv_cancel (incl y).1)⟩
      surj := fun z => by
        obtain ⟨a, k, hz⟩ := hGrpDiv z.1 z.2
        exact ⟨⟨a, ⟨q ^ k, k, rfl⟩⟩, Subtype.ext hz⟩
      exists_of_eq := fun {x y} hxy =>
        ⟨1, by
          simp only [OneMemClass.coe_one, one_mul]
          exact Subtype.ext (congrArg (fun z : (Subgroup.closure (N : Set M)).toSubmonoid =>
            (z : M)) hxy)⟩ }
  exact ⟨q, ⟨incl.toMulHom, hLoc⟩, rfl⟩

/-- For a finitely generated submonoid `N` of a commutative group `M`, the inclusion of `N` into
its generated subgroup induces an open immersion on `spec`. -/
theorem isOpenImmersion_spec_map_subgroupClosure_of_fg {M : Type u} [CommGroup M]
    (N : Submonoid M) (hN : N.FG) :
    IsOpenImmersion
      (spec.map (CommMonCat.ofHom (N.inclusion
        (Subgroup.subset_closure : N ≤ (Subgroup.closure (N : Set M)).toSubmonoid))).op) := by
  obtain ⟨_, f, hf⟩ := isAwayMap_inclusion_subgroupClosure_of_fg N hN
  rw [← hf]; exact isOpenImmersion_spec_map_of_awayMap f

end SubgroupClosure

end AlgebraicGeometry.LocallyMonoidalSpace

end PaperLib
