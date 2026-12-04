module

public import PaperLib.Algebra.Order.BCKAlgebra.Ideal
public import Mathlib.Order.Irreducible
public import Mathlib.Topology.QuasiSeparated
public import Mathlib.Topology.Sober
public import Mathlib.Topology.Spectral.Prespectral

import Mathlib.Order.Zorn

/-!
# Prime Ideals, Zariski Prime Spectrum, Aslam–Deeba–Thaheem Isomorphism, and Sobriety

This module develops the prime ideal theory and spectral topology of commutative BCK-algebras
(`PaperLib.CommBCKAlgebra`), establishing the principal-meet ideal formula, Krull–Stone prime ideal
separation, the Zariski prime spectrum, the Aslam–Deeba–Thaheem open-frame isomorphism, sober
reconstruction from open frames, and concrete spectral witnesses.

## Main definitions

- `PaperLib.TopologicalSpace.Opens.complClosure`: complement of a singleton closure as an open set.
- `PaperLib.TopologicalSpace.homeomorphOfOpensOrderIso`: homeomorphism between sober spaces
  reconstructed from an order isomorphism of their lattices of open sets.
- `PaperLib.CommBCKAlgebra.Ideal.IsProper`: proper ideals (`I ≠ ⊤`) of a commutative BCK-algebra.
- `PaperLib.CommBCKAlgebra.Ideal.IsPrime`: prime ideals of a commutative BCK-algebra.
- `PaperLib.CommBCKAlgebra.PrimeSpectrum`: the prime spectrum type of all prime ideals.
- `PaperLib.CommBCKAlgebra.PrimeSpectrum.basicOpenSet`,
  `PaperLib.CommBCKAlgebra.PrimeSpectrum.instTopologicalSpace`,
  `PaperLib.CommBCKAlgebra.PrimeSpectrum.basicOpen`: the Zariski basic open loci and topology.
- `PaperLib.CommBCKAlgebra.PrimeSpectrum.idealOrderIsoOpens`: the Aslam–Deeba–Thaheem frame
  isomorphism `Ideal A ≃o TopologicalSpace.Opens (PrimeSpectrum A)`.

## Main results

- `PaperLib.CommBCKAlgebra.Ideal.span_singleton_inf_span_singleton`:
  `Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {bckInf a b}`.
- `PaperLib.CommBCKAlgebra.Ideal.isPrime_iff_infPrime_ideal`,
  `PaperLib.CommBCKAlgebra.Ideal.isPrime_iff_infPrime`: lattice-theoretic primality equivalence.
- `PaperLib.CommBCKAlgebra.Ideal.exists_isPrime_ge_notMem`,
  `PaperLib.CommBCKAlgebra.Ideal.eq_sInf_isPrime_ge`: Krull–Stone Prime Ideal Separation Theorem.
- `PaperLib.CommBCKAlgebra.PrimeSpectrum.isTopologicalBasis_basicOpenSet_singleton`,
  `PaperLib.CommBCKAlgebra.PrimeSpectrum.isCompact_basicOpen_singleton`,
  `PaperLib.CommBCKAlgebra.PrimeSpectrum.isCompact_basicOpen_span_singleton`: basis of
  quasi-compact principal basic open sets.
- `PaperLib.CommBCKAlgebra.PrimeSpectrum.instT0Space`,
  `PaperLib.CommBCKAlgebra.PrimeSpectrum.instQuasiSober`,
  `PaperLib.CommBCKAlgebra.PrimeSpectrum.instQuasiSeparatedSpace`,
  `PaperLib.CommBCKAlgebra.PrimeSpectrum.instPrespectralSpace`: spectrality properties of the
  prime spectrum.
- `PaperLib.CommBCKAlgebra.PrimeSpectrum.nonempty_homeomorph_iff_nonempty_opensOrderIso`:
  Evans–Stone homeomorphism characterization for sober spaces.
- `PaperLib.NNReal.instUniquePrimeSpectrum`,
  `PaperLib.CommBCKAlgebra.exists_nontrivial_unique_primeSpectrum`,
  `PaperLib.CommBCKAlgebra.exists_nontrivial_two_points_primeSpectrum`: spectral witnesses on
  `NNReal` and `Bool × Bool`.

## References

- K. Iséki, *On Ideals in BCK-Algebras*, Mathematics Seminar Notes 3 (1975), 1–12,
  DOI: 10.24546/0100491929.
- H. A. Priestley, *Representation of Distributive Lattices by means of ordered Stone Spaces*,
  Bull. London Math. Soc. 2 (1970), 186–190, DOI: 10.1112/blms/2.2.186.
- P. T. Johnstone, *The point of pointless topology*, Bull. Amer. Math. Soc. 8 (1983), 41–53,
  DOI: 10.1090/s0273-0979-1983-15080-2.
- A. Dvurečenskij and M. G. Graziano, *On representations of commutative BCK-algebras*,
  Demonstratio Math. 32 (1999), 227–246, DOI: 10.1515/dema-1999-0202.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, Cambridge University
  Press, 2002, DOI: 10.1017/cbo9780511809088.
- R. Cignoli, E. J. Dubuc, and D. Mundici, *Extending Stone duality to multisets and locally finite
  MV-algebras*, J. Pure Appl. Algebra 189 (2004), 37–59, DOI: 10.1016/j.jpaa.2003.10.021.
- J. Picado and A. Pultr, *Frames and Locales*, Springer, Basel, 2011,
  DOI: 10.1007/978-3-0348-0154-6.
- M. Dickmann, N. Schwartz, and M. Tressl, *Spectral Spaces*, Cambridge University Press, 2019,
  DOI: 10.1017/9781316543870.
-/

public section

namespace PaperLib

universe u

/-! ### General Sober Reconstruction From an Isomorphism of Open Frames -/

namespace TopologicalSpace

section SoberReconstruction

/-- Complement of the singleton closure `(closure {x})ᶜ` as an open subset of `X`. -/
@[expose]
def Opens.complClosure {X : Type*} [_root_.TopologicalSpace X] (x : X) :
    _root_.TopologicalSpace.Opens X :=
  ⟨(closure ({x} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩

private lemma le_complClosure_iff {X : Type*} [_root_.TopologicalSpace X]
    {U : _root_.TopologicalSpace.Opens X} {x : X} : U ≤ Opens.complClosure x ↔ x ∉ U := by
  refine ⟨fun h hxU ↦ ?_, fun hxU ↦ ?_⟩
  · have hmem : x ∈ (closure ({x} : Set X))ᶜ := h hxU
    exact hmem (subset_closure (Set.mem_singleton x))
  · intro y hyU hcl
    have hsub : closure ({x} : Set X) ⊆ (U : Set X)ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hxU) U.isOpen.isClosed_compl
    exact hsub hcl hyU

/-- For any order isomorphism `e : Opens Y ≃o Opens Z` and point `y : Y`, the closed subset
`(e (Opens.complClosure y))ᶜ` of `Z` is irreducible. -/
theorem isIrreducible_compl_map_complClosure {Y Z : Type*}
    [_root_.TopologicalSpace Y] [_root_.TopologicalSpace Z]
    (e : _root_.TopologicalSpace.Opens Y ≃o _root_.TopologicalSpace.Opens Z) (y : Y) :
    IsIrreducible (((e (Opens.complClosure y) : _root_.TopologicalSpace.Opens Z) : Set Z)ᶜ) := by
  refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.mpr fun A B hA hB hAB ↦ ?_⟩
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    have htop : e (Opens.complClosure y) = ⊤ := _root_.TopologicalSpace.Opens.ext hempty
    have hy : Opens.complClosure y = ⊤ := by
      simpa only [e.symm_apply_apply, map_top] using congrArg e.symm htop
    have hnot : y ∉ (⊤ : _root_.TopologicalSpace.Opens Y) := by
      rw [← hy]
      exact le_complClosure_iff.mp le_rfl
    exact hnot (_root_.TopologicalSpace.Opens.mem_top y)
  · let VA : _root_.TopologicalSpace.Opens Z := ⟨Aᶜ, hA.isOpen_compl⟩
    let VB : _root_.TopologicalSpace.Opens Z := ⟨Bᶜ, hB.isOpen_compl⟩
    have hsub : VA ⊓ VB ≤ e (Opens.complClosure y) := by
      intro z ⟨hzA, hzB⟩
      by_contra hz
      have hmem : z ∈ A ∪ B := hAB hz
      exact hmem.elim hzA hzB
    have hpre : e.symm VA ⊓ e.symm VB ≤ Opens.complClosure y := by
      rw [← map_inf]
      exact (e.symm.monotone hsub).trans_eq (e.symm_apply_apply _)
    have hnot : y ∉ e.symm VA ⊓ e.symm VB := le_complClosure_iff.mp hpre
    rw [_root_.TopologicalSpace.Opens.mem_inf, not_and_or] at hnot
    rcases hnot with hyA | hyB
    · left
      have hle : VA ≤ e (Opens.complClosure y) := by
        simpa only [e.apply_symm_apply] using e.monotone (le_complClosure_iff.mpr hyA)
      intro z hz
      by_contra hzA
      exact hz (hle hzA)
    · right
      have hle : VB ≤ e (Opens.complClosure y) := by
        simpa only [e.apply_symm_apply] using e.monotone (le_complClosure_iff.mpr hyB)
      intro z hz
      by_contra hzB
      exact hz (hle hzB)

private lemma mem_open_genericPoint_compl_iff {Y Z : Type*} [_root_.TopologicalSpace Y]
    [_root_.TopologicalSpace Z] [QuasiSober Z]
    (e : _root_.TopologicalSpace.Opens Y ≃o _root_.TopologicalSpace.Opens Z)
    (y : Y) (W : _root_.TopologicalSpace.Opens Z) :
    (isIrreducible_compl_map_complClosure e y).genericPoint ∈ W ↔ y ∈ e.symm W := by
  have hgen : IsGenericPoint (isIrreducible_compl_map_complClosure e y).genericPoint
      (((e (Opens.complClosure y) : _root_.TopologicalSpace.Opens Z) : Set Z)ᶜ) :=
    (isIrreducible_compl_map_complClosure e y).isGenericPoint_genericPoint
      (e (Opens.complClosure y)).isOpen.isClosed_compl
  rw [← SetLike.mem_coe, hgen.mem_open_set_iff W.isOpen]
  have hne : ((((e (Opens.complClosure y) : _root_.TopologicalSpace.Opens Z) : Set Z)ᶜ) ∩
      (W : Set Z)).Nonempty ↔ ¬ W ≤ e (Opens.complClosure y) := by
    refine ⟨fun ⟨z, hzcompl, hzW⟩ hle ↦ hzcompl (hle hzW), fun hnot ↦ ?_⟩
    rw [← SetLike.coe_subset_coe, Set.not_subset] at hnot
    obtain ⟨z, hzW, hzcompl⟩ := hnot
    exact ⟨z, hzcompl, hzW⟩
  rw [hne, ← e.symm.le_iff_le, e.symm_apply_apply, le_complClosure_iff, Classical.not_not]

/-- Reconstruction of a homeomorphism `Y ≃ₜ Z` between sober (`T₀` and quasi-sober) topological
spaces from an order isomorphism `TopologicalSpace.Opens Y ≃o TopologicalSpace.Opens Z` between
their lattices of open subsets. -/
@[expose]
noncomputable def homeomorphOfOpensOrderIso {Y Z : Type*} [_root_.TopologicalSpace Y]
    [_root_.TopologicalSpace Z] [T0Space Y] [QuasiSober Y] [T0Space Z] [QuasiSober Z]
    (e : _root_.TopologicalSpace.Opens Y ≃o _root_.TopologicalSpace.Opens Z) : Y ≃ₜ Z where
  toFun y := (isIrreducible_compl_map_complClosure e y).genericPoint
  invFun z := (isIrreducible_compl_map_complClosure e.symm z).genericPoint
  left_inv y := (inseparable_iff_forall_isOpen.mpr fun U hU ↦ by
    have h1 : (isIrreducible_compl_map_complClosure e.symm
        (isIrreducible_compl_map_complClosure e y).genericPoint).genericPoint ∈
        (⟨U, hU⟩ : _root_.TopologicalSpace.Opens Y) ↔
        (isIrreducible_compl_map_complClosure e y).genericPoint ∈ e ⟨U, hU⟩ :=
      mem_open_genericPoint_compl_iff e.symm _ ⟨U, hU⟩
    have h2 : (isIrreducible_compl_map_complClosure e y).genericPoint ∈ e ⟨U, hU⟩ ↔
        y ∈ e.symm (e ⟨U, hU⟩) :=
      mem_open_genericPoint_compl_iff e y (e ⟨U, hU⟩)
    rw [e.symm_apply_apply] at h2
    exact h1.trans h2).eq
  right_inv z := (inseparable_iff_forall_isOpen.mpr fun W hW ↦ by
    have h1 : (isIrreducible_compl_map_complClosure e
        (isIrreducible_compl_map_complClosure e.symm z).genericPoint).genericPoint ∈
        (⟨W, hW⟩ : _root_.TopologicalSpace.Opens Z) ↔
        (isIrreducible_compl_map_complClosure e.symm z).genericPoint ∈ e.symm ⟨W, hW⟩ :=
      mem_open_genericPoint_compl_iff e _ ⟨W, hW⟩
    have h2 : (isIrreducible_compl_map_complClosure e.symm z).genericPoint ∈ e.symm ⟨W, hW⟩ ↔
        z ∈ e (e.symm ⟨W, hW⟩) :=
      mem_open_genericPoint_compl_iff e.symm z (e.symm ⟨W, hW⟩)
    rw [e.apply_symm_apply] at h2
    exact h1.trans h2).eq
  continuous_toFun := continuous_def.mpr fun W hW ↦ by
    have hpre : (fun y : Y ↦ (isIrreducible_compl_map_complClosure e y).genericPoint) ⁻¹' W =
        (e.symm ⟨W, hW⟩ : Set Y) :=
      Set.ext fun y ↦ mem_open_genericPoint_compl_iff e y ⟨W, hW⟩
    rw [hpre]
    exact (e.symm ⟨W, hW⟩).isOpen
  continuous_invFun := continuous_def.mpr fun U hU ↦ by
    have hpre : (fun z : Z ↦ (isIrreducible_compl_map_complClosure e.symm z).genericPoint) ⁻¹'
        U = (e ⟨U, hU⟩ : Set Z) :=
      Set.ext fun z ↦ mem_open_genericPoint_compl_iff e.symm z ⟨U, hU⟩
    rw [hpre]
    exact (e ⟨U, hU⟩).isOpen

/-- Taking the inverse of `PaperLib.TopologicalSpace.homeomorphOfOpensOrderIso e` corresponds to
applying `homeomorphOfOpensOrderIso` to `e.symm`. -/
@[simp]
theorem homeomorphOfOpensOrderIso_symm {Y Z : Type*} [_root_.TopologicalSpace Y]
    [_root_.TopologicalSpace Z] [T0Space Y] [QuasiSober Y] [T0Space Z] [QuasiSober Z]
    (e : _root_.TopologicalSpace.Opens Y ≃o _root_.TopologicalSpace.Opens Z) :
    (homeomorphOfOpensOrderIso e).symm = homeomorphOfOpensOrderIso e.symm := rfl

/-- Membership characterization for `PaperLib.TopologicalSpace.homeomorphOfOpensOrderIso`:
`homeomorphOfOpensOrderIso e y ∈ W ↔ y ∈ e.symm W`. -/
@[simp, grind =]
theorem mem_open_homeomorphOfOpensOrderIso_iff {Y Z : Type*} [_root_.TopologicalSpace Y]
    [_root_.TopologicalSpace Z] [T0Space Y] [QuasiSober Y] [T0Space Z] [QuasiSober Z]
    (e : _root_.TopologicalSpace.Opens Y ≃o _root_.TopologicalSpace.Opens Z)
    (y : Y) (W : _root_.TopologicalSpace.Opens Z) :
    homeomorphOfOpensOrderIso e y ∈ W ↔ y ∈ e.symm W :=
  mem_open_genericPoint_compl_iff e y W

/-- Applying `Homeomorph.opensCongr` to `PaperLib.TopologicalSpace.homeomorphOfOpensOrderIso e`
recovers `e`. -/
@[simp]
theorem opensCongr_homeomorphOfOpensOrderIso {Y Z : Type*} [_root_.TopologicalSpace Y]
    [_root_.TopologicalSpace Z] [T0Space Y] [QuasiSober Y] [T0Space Z] [QuasiSober Z]
    (e : _root_.TopologicalSpace.Opens Y ≃o _root_.TopologicalSpace.Opens Z) :
    (homeomorphOfOpensOrderIso e).opensCongr = e := by
  ext U z
  have hmem : (homeomorphOfOpensOrderIso e).symm z ∈ U ↔ z ∈ e.symm.symm U :=
    mem_open_homeomorphOfOpensOrderIso_iff e.symm z U
  rw [e.symm_symm] at hmem
  exact hmem

end SoberReconstruction

end TopologicalSpace

/-! ### Proper Ideals, Prime Ideals, and Krull–Stone Separation -/

namespace CommBCKAlgebra

namespace Ideal

section PrimeTheory
variable {A : Type u} [CommBCKAlgebra A]

/-- An ideal `I` of a commutative BCK-algebra `A` is *proper* if `I ≠ ⊤`. -/
@[expose]
def IsProper (I : Ideal A) : Prop := I ≠ ⊤

/-- Definitional expansion of `PaperLib.CommBCKAlgebra.Ideal.IsProper`. -/
theorem isProper_def (I : Ideal A) : I.IsProper = (I ≠ ⊤) := rfl

/-- Equivalence characterizing `PaperLib.CommBCKAlgebra.Ideal.IsProper`. -/
@[simp, grind =]
theorem isProper_iff {I : Ideal A} : I.IsProper ↔ I ≠ ⊤ := Iff.rfl

/-- Every proper ideal is strictly distinct from `⊤`. -/
theorem IsProper.ne_top {I : Ideal A} (hI : I.IsProper) : I ≠ ⊤ := hI

/-- An ideal `I` is proper if and only if some element of `A` does not lie in `I`. -/
theorem isProper_iff_exists_notMem {I : Ideal A} : I.IsProper ↔ ∃ x : A, x ∉ I := by
  rw [isProper_iff, ne_eq, eq_top_iff_forall]
  push Not
  rfl

/-- An element whose principal ideal equals `⊤` cannot belong to any proper ideal `I`. -/
theorem IsProper.notMem_of_eq_top {I : Ideal A} (hI : I.IsProper) {x : A}
    (hx : span ({x} : Set A) = ⊤) : x ∉ I :=
  fun hxI ↦ hI.ne_top (top_unique (hx ▸ span_le.mpr (Set.singleton_subset_iff.mpr hxI)))

/-- A *prime ideal* `P` of a commutative BCK-algebra `A`: a proper ideal (`P ≠ ⊤`) such that
`bckInf x y ∈ P` implies `x ∈ P ∨ y ∈ P` for all `x, y : A`. -/
structure IsPrime (P : Ideal A) : Prop where
  /-- A prime ideal is proper (`P ≠ ⊤`). -/
  ne_top : P ≠ ⊤
  /-- Primality condition: `bckInf x y ∈ P → x ∈ P ∨ y ∈ P`. -/
  mem_or_mem' : ∀ {x y : A}, bckInf x y ∈ P → x ∈ P ∨ y ∈ P

/-- Definitional expansion of `PaperLib.CommBCKAlgebra.Ideal.IsPrime`. -/
theorem isPrime_def (P : Ideal A) :
    P.IsPrime = (P ≠ ⊤ ∧ ∀ {x y : A}, bckInf x y ∈ P → x ∈ P ∨ y ∈ P) :=
  propext ⟨fun h ↦ ⟨h.ne_top, h.mem_or_mem'⟩, fun ⟨hne, hmem⟩ ↦ ⟨hne, hmem⟩⟩

/-- Equivalence characterizing `PaperLib.CommBCKAlgebra.Ideal.IsPrime`. -/
@[grind =]
theorem isPrime_iff {P : Ideal A} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ {x y : A}, bckInf x y ∈ P → x ∈ P ∨ y ∈ P :=
  ⟨fun h ↦ ⟨h.ne_top, h.mem_or_mem'⟩, fun ⟨hne, hmem⟩ ↦ ⟨hne, hmem⟩⟩

/-- Every prime ideal is proper. -/
theorem IsPrime.isProper {P : Ideal A} (hP : P.IsPrime) : P.IsProper := hP.ne_top

/-- Primality disjunction: if `bckInf x y ∈ P` for a prime ideal `P`, then `x ∈ P ∨ y ∈ P`. -/
theorem IsPrime.mem_or_mem {P : Ideal A} (hP : P.IsPrime) {x y : A} (h : bckInf x y ∈ P) :
    x ∈ P ∨ y ∈ P :=
  hP.mem_or_mem' h

/-- Characterization of meet membership in a prime ideal:
`bckInf x y ∈ P ↔ x ∈ P ∨ y ∈ P`. -/
theorem IsPrime.mem_bckInf_iff {P : Ideal A} (hP : P.IsPrime) {x y : A} :
    bckInf x y ∈ P ↔ x ∈ P ∨ y ∈ P :=
  ⟨hP.mem_or_mem, fun h ↦ h.elim (fun hx ↦ P.bckInf_mem_left hx y)
    (fun hy ↦ P.bckInf_mem_right x hy)⟩

private lemma mem_span_bckInf_of_bckSub_mem {a b : A} {K : Ideal A}
    (hK : bckInf a b ∈ K) :
    ∀ {z : A}, bckSub z a ∈ K → bckSub z b ∈ K → z ∈ K := by
  intro z hza hzb
  have hinf_mem : bckInf (bckInf z a) b ∈ K := by
    have hle_a : bckLe (bckInf (bckInf z a) b) a :=
      bckLe_trans (bckInf_le_left (bckInf z a) b) (bckInf_le_right z a)
    have hle_b : bckLe (bckInf (bckInf z a) b) b := bckInf_le_right (bckInf z a) b
    exact K.mem_of_bckLe (le_bckInf hle_a hle_b) hK
  have hsub_mem : bckSub (bckInf z a) b ∈ K :=
    K.mem_of_bckLe (bckLe_bckSub_mono_left (bckInf_le_left z a) b) hzb
  have hza_inf : bckInf z a ∈ K := by
    rw [bckInf_def'] at hinf_mem
    exact K.mem_of_bckSub_mem hinf_mem hsub_mem
  rw [bckInf_def'] at hza_inf
  exact K.mem_of_bckSub_mem hza_inf hza

private lemma mem_span_bckInf_of_bckSub_of_bckIterSub {a b : A} {K : Ideal A}
    (hK : bckInf a b ∈ K) :
    ∀ (n : ℕ) {z : A}, bckSub z a ∈ K → bckIterSub z b n ∈ K → z ∈ K
  | 0, _, _, hz => hz
  | n + 1, z, hza, hzb => by
    have hwa : bckSub (bckSub z b) a ∈ K := by
      rw [bck_comm_right]
      exact K.bckSub_mem hza b
    have hwb : bckIterSub (bckSub z b) b n ∈ K := by
      rwa [← bckIterSub_bckSub_comm, ← bckIterSub_succ]
    have hzb_mem : bckSub z b ∈ K := mem_span_bckInf_of_bckSub_of_bckIterSub hK n hwa hwb
    exact mem_span_bckInf_of_bckSub_mem hK hza hzb_mem

private lemma mem_span_bckInf_of_bckIterSub {a b : A} {K : Ideal A}
    (hK : bckInf a b ∈ K) (n : ℕ) :
    ∀ (m : ℕ) {z : A}, bckIterSub z a m ∈ K → bckIterSub z b n ∈ K → z ∈ K
  | 0, _, hz, _ => hz
  | m + 1, z, hza, hzb => by
    have hya : bckIterSub (bckSub z a) a m ∈ K := by
      rwa [← bckIterSub_bckSub_comm, ← bckIterSub_succ]
    have hyb : bckIterSub (bckSub z a) b n ∈ K :=
      K.mem_of_bckLe (bckIterSub_mono_left (bckSub_le_self z a) b n) hzb
    have hza_mem : bckSub z a ∈ K := mem_span_bckInf_of_bckIterSub hK n m hya hyb
    exact mem_span_bckInf_of_bckSub_of_bckIterSub hK n hza_mem hzb

/-- Intersection of two principal ideals equals the principal ideal generated by their meet:
`Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {bckInf a b}`. -/
theorem span_singleton_inf_span_singleton (a b : A) :
    span ({a} : Set A) ⊓ span ({b} : Set A) = span ({bckInf a b} : Set A) := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · intro x ⟨hxa, hxb⟩
    obtain ⟨m, hm⟩ := mem_span_singleton_iff.mp hxa
    obtain ⟨n, hn⟩ := mem_span_singleton_iff.mp hxb
    let K : Ideal A := span ({bckInf a b} : Set A)
    have hK : bckInf a b ∈ K := mem_span_of_mem (Set.mem_singleton (bckInf a b))
    exact mem_span_bckInf_of_bckIterSub hK n m (hm.symm ▸ K.bckZero_mem) (hn.symm ▸ K.bckZero_mem)
  · rw [span_le, Set.singleton_subset_iff]
    exact (span {a}).bckInf_mem_left (mem_span_of_mem (Set.mem_singleton a)) b
  · rw [span_le, Set.singleton_subset_iff]
    exact (span {b}).bckInf_mem_right a (mem_span_of_mem (Set.mem_singleton b))

/-- Lattice-theoretic characterization of prime ideals: `P.IsPrime` holds if and only if
`P ≠ ⊤` and `I ⊓ J ≤ P → I ≤ P ∨ J ≤ P` for all ideals `I, J` of `A`. -/
theorem isPrime_iff_infPrime_ideal {P : Ideal A} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ I J : Ideal A, I ⊓ J ≤ P → I ≤ P ∨ J ≤ P := by
  refine ⟨fun hP ↦ ⟨hP.ne_top, fun I J hIJ ↦ ?_⟩, fun ⟨hne, hinf⟩ ↦ ⟨hne, fun {x y} hxy ↦ ?_⟩⟩
  · by_contra hnot
    rw [not_or] at hnot
    rcases hnot with ⟨hIP, hJP⟩
    rw [IsConcreteLE.not_le_iff_exists] at hIP hJP
    obtain ⟨x, hxI, hxP⟩ := hIP
    obtain ⟨y, hyJ, hyP⟩ := hJP
    have hmem : bckInf x y ∈ I ⊓ J := ⟨I.bckInf_mem_left hxI y, J.bckInf_mem_right x hyJ⟩
    exact (hP.mem_or_mem (hIJ hmem)).elim hxP hyP
  · have hsub : span ({x} : Set A) ⊓ span ({y} : Set A) ≤ P := by
      rw [span_singleton_inf_span_singleton, span_le, Set.singleton_subset_iff]
      exact hxy
    rcases hinf (span {x}) (span {y}) hsub with hx | hy
    · exact Or.inl (hx (mem_span_of_mem (Set.mem_singleton x)))
    · exact Or.inr (hy (mem_span_of_mem (Set.mem_singleton y)))

/-- Identification of prime ideals with meet-prime elements of the complete lattice `Ideal A`:
`P.IsPrime ↔ InfPrime P`. -/
theorem isPrime_iff_infPrime {P : Ideal A} : P.IsPrime ↔ InfPrime P := by
  rw [isPrime_iff_infPrime_ideal]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun hne hmax ↦ hne (top_unique (hmax le_top)), fun hnot htop ↦ hnot (htop ▸ isMax_top)⟩

/-- **Krull–Stone Prime Ideal Separation Theorem**: for every ideal `I` of `A` and every element
`x ∉ I`, there exists a prime ideal `P` containing `I` with `x ∉ P`. -/
theorem exists_isPrime_ge_notMem (I : Ideal A) {x : A} (hx : x ∉ I) :
    ∃ P : Ideal A, P.IsPrime ∧ I ≤ P ∧ x ∉ P := by
  let S : Set (Ideal A) := {J : Ideal A | I ≤ J ∧ x ∉ J}
  obtain ⟨P, hIP, hPmax⟩ := zorn_le_nonempty₀ S
    (fun c hc hchain J₀ hJ₀ ↦ by
      refine ⟨sSup c, ⟨le_trans (hc hJ₀).1 (le_sSup hJ₀), ?_⟩, fun K hK ↦ le_sSup hK⟩
      intro hxSup
      rw [sSup_eq_iSup'] at hxSup
      have _ : Nonempty c := ⟨⟨J₀, hJ₀⟩⟩
      have hdir : Directed (· ≤ ·) (fun J : c ↦ (J : Ideal A)) := fun ⟨J₁, h₁⟩ ⟨J₂, h₂⟩ ↦ by
        by_cases heq : J₁ = J₂
        · subst heq; exact ⟨⟨J₁, h₁⟩, le_rfl, le_rfl⟩
        · rcases hchain h₁ h₂ heq with hle | hle
          · exact ⟨⟨J₂, h₂⟩, hle, le_rfl⟩
          · exact ⟨⟨J₁, h₁⟩, le_rfl, hle⟩
      obtain ⟨⟨K, hKc⟩, hxK⟩ := (mem_iSup_of_directed hdir).mp hxSup
      exact (hc hKc).2 hxK)
    I ⟨le_rfl, hx⟩
  obtain ⟨_, hxP⟩ := hPmax.prop
  have hPne : P ≠ ⊤ := fun htop ↦ hxP (htop ▸ mem_top x)
  refine ⟨P, ⟨hPne, fun {a b} hab ↦ ?_⟩, hIP, hxP⟩
  by_contra! hnot
  obtain ⟨haP, hbP⟩ := hnot
  have hxa : x ∈ P ⊔ span ({a} : Set A) := by
    by_contra hnot_a
    have heq := hPmax.eq_of_le ⟨hIP.trans le_sup_left, hnot_a⟩ le_sup_left
    have ha_mem : a ∈ P ⊔ span ({a} : Set A) :=
      (@le_sup_right (Ideal A) _ P (span {a})) (mem_span_of_mem (Set.mem_singleton a))
    exact haP (heq ▸ ha_mem)
  have hxb : x ∈ P ⊔ span ({b} : Set A) := by
    by_contra hnot_b
    have heq := hPmax.eq_of_le ⟨hIP.trans le_sup_left, hnot_b⟩ le_sup_left
    have hb_mem : b ∈ P ⊔ span ({b} : Set A) :=
      (@le_sup_right (Ideal A) _ P (span {b})) (mem_span_of_mem (Set.mem_singleton b))
    exact hbP (heq ▸ hb_mem)
  have hboth : x ∈ (P ⊔ span ({a} : Set A)) ⊓ (P ⊔ span ({b} : Set A)) := ⟨hxa, hxb⟩
  rw [← sup_inf_left, span_singleton_inf_span_singleton,
    sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hab))] at hboth
  exact hxP hboth

/-- Every ideal `I` of a commutative BCK-algebra equals the intersection of all prime ideals
containing `I`. -/
theorem eq_sInf_isPrime_ge (I : Ideal A) : I = sInf {P : Ideal A | P.IsPrime ∧ I ≤ P} := by
  refine le_antisymm (le_sInf fun _ hP ↦ hP.2) fun x hx ↦ ?_
  by_contra hxI
  obtain ⟨P, hP, hIP, hxP⟩ := exists_isPrime_ge_notMem I hxI
  exact hxP (mem_sInf.mp hx P ⟨hP, hIP⟩)

/-- In a simple commutative BCK-algebra, the zero ideal `⊥` is prime. -/
theorem isPrime_bot_of_isSimple [IsSimple A] : (⊥ : Ideal A).IsPrime := by
  have hbot_ne : (⊥ : Ideal A) ≠ ⊤ := by
    obtain ⟨x, hx⟩ := exists_ne (bckZero : A)
    intro h
    exact hx (mem_bot.mp (h ▸ mem_top x))
  refine ⟨hbot_ne, fun {x y} hxy ↦ ?_⟩
  have hinf : span ({x} : Set A) ⊓ span ({y} : Set A) = ⊥ := by
    rw [span_singleton_inf_span_singleton]
    have h0 : bckInf x y = bckZero := mem_bot.mp hxy
    rw [h0, span_singleton_bckZero]
  rcases IsSimple.eq_bot_or_eq_top (span ({x} : Set A)) with hx | hx
  · exact Or.inl (hx ▸ mem_span_of_mem (Set.mem_singleton x))
  · rcases IsSimple.eq_bot_or_eq_top (span ({y} : Set A)) with hy | hy
    · exact Or.inr (hy ▸ mem_span_of_mem (Set.mem_singleton y))
    · rw [hx, hy, top_inf_eq] at hinf
      exact False.elim (hbot_ne hinf.symm)

end PrimeTheory

end Ideal

/-! ### Prime Spectrum Space and Zariski Basic Opens -/

/-- The prime spectrum `PaperLib.CommBCKAlgebra.PrimeSpectrum A` of a commutative BCK-algebra
`A`: the type of all prime ideals of `A`. -/
@[ext]
structure PrimeSpectrum (A : Type u) [CommBCKAlgebra A] where
  /-- Underlying prime ideal of a point in the prime spectrum. -/
  asIdeal : Ideal A
  /-- Primality proof for `asIdeal`. -/
  isPrime : asIdeal.IsPrime

namespace PrimeSpectrum

section Basic
variable {A : Type u} [CommBCKAlgebra A]

/-- `SetLike` instance viewing each point `P : PrimeSpectrum A` as its carrier subset in `A`. -/
instance instSetLike : SetLike (PrimeSpectrum A) A where
  coe P := (P.asIdeal : Set A)
  coe_injective P Q h := by
    cases P
    cases Q
    congr
    exact SetLike.coe_injective h

/-- Coercion from `PrimeSpectrum A` to `Ideal A`. -/
instance instCoeOutIdeal : CoeOut (PrimeSpectrum A) (Ideal A) where
  coe P := P.asIdeal

/-- Membership in `P.asIdeal` coincides with membership in `P`. -/
@[simp]
theorem mem_asIdeal {P : PrimeSpectrum A} {x : A} : x ∈ P.asIdeal ↔ x ∈ P := Iff.rfl

/-- Forgetful map `PrimeSpectrum.asIdeal` is injective. -/
theorem asIdeal_injective : Function.Injective (asIdeal (A := A)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

/-- The underlying ideal `P.asIdeal` of any point `P : PrimeSpectrum A` is prime. -/
theorem isPrime_asIdeal (P : PrimeSpectrum A) : P.asIdeal.IsPrime := P.isPrime

/-- Zariski basic open subset `σ(S) = {P : PrimeSpectrum A | ¬ S ⊆ (P.asIdeal : Set A)}` associated
to a subset `S : Set A`. -/
@[expose]
def basicOpenSet (S : Set A) : Set (PrimeSpectrum A) :=
  {P : PrimeSpectrum A | ¬ S ⊆ (P.asIdeal : Set A)}

/-- Definitional expansion of `PrimeSpectrum.basicOpenSet`. -/
theorem basicOpenSet_def (S : Set A) :
    basicOpenSet S = {P : PrimeSpectrum A | ¬ S ⊆ (P.asIdeal : Set A)} := rfl

/-- Membership in `basicOpenSet S`: `P ∈ basicOpenSet S ↔ ¬ S ⊆ (P.asIdeal : Set A)`. -/
@[simp, grind =]
theorem mem_basicOpenSet_iff {S : Set A} {P : PrimeSpectrum A} :
    P ∈ basicOpenSet S ↔ ¬ S ⊆ (P.asIdeal : Set A) := Iff.rfl

/-- `basicOpenSet` of the ideal span of `S` coincides with `basicOpenSet S`. -/
theorem basicOpenSet_span (S : Set A) : basicOpenSet (Ideal.span S : Set A) = basicOpenSet S := by
  ext P
  simp only [mem_basicOpenSet_iff, SetLike.coe_subset_coe, Ideal.span_le]

/-- `basicOpenSet` of the empty set is empty. -/
@[simp]
theorem basicOpenSet_empty : basicOpenSet (∅ : Set A) = ∅ := by
  ext P
  simp

/-- `basicOpenSet` of `{bckZero}` is empty. -/
@[simp]
theorem basicOpenSet_singleton_bckZero : basicOpenSet ({bckZero} : Set A) = ∅ := by
  ext P
  simp [Ideal.bckZero_mem]

/-- `basicOpenSet` of the zero ideal `⊥` is empty. -/
theorem basicOpenSet_bot : basicOpenSet ((⊥ : Ideal A) : Set A) = ∅ := by
  ext P
  simp

/-- `basicOpenSet` of `Set.univ` is `Set.univ`. -/
@[simp]
theorem basicOpenSet_univ : basicOpenSet (Set.univ : Set A) = Set.univ := by
  ext P
  simp only [mem_basicOpenSet_iff, Set.mem_univ, iff_true]
  intro hsub
  exact P.isPrime.ne_top (top_unique (SetLike.coe_subset_coe.mp hsub))

/-- `basicOpenSet` of the top ideal `⊤` is `Set.univ`. -/
theorem basicOpenSet_top : basicOpenSet ((⊤ : Ideal A) : Set A) = Set.univ := by
  rw [Ideal.coe_top, basicOpenSet_univ]

/-- `basicOpenSet` sends binary ideal intersection to set intersection:
`basicOpenSet (I ⊓ J : Ideal A) = basicOpenSet I ∩ basicOpenSet J`. -/
theorem basicOpenSet_inf (I J : Ideal A) :
    basicOpenSet ((I ⊓ J : Ideal A) : Set A) =
      basicOpenSet (I : Set A) ∩ basicOpenSet (J : Set A) := by
  ext P
  simp only [mem_basicOpenSet_iff, Set.mem_inter_iff, SetLike.coe_subset_coe]
  have hiff : I ⊓ J ≤ P.asIdeal ↔ I ≤ P.asIdeal ∨ J ≤ P.asIdeal :=
    ⟨(Ideal.isPrime_iff_infPrime_ideal.mp P.isPrime).2 I J,
      fun h ↦ h.elim inf_le_left.trans inf_le_right.trans⟩
  rw [hiff, not_or]

/-- `basicOpenSet` sends arbitrary ideal suprema to set unions. -/
theorem basicOpenSet_sSup (S : Set (Ideal A)) :
    basicOpenSet ((sSup S : Ideal A) : Set A) = ⋃ I ∈ S, basicOpenSet (I : Set A) := by
  ext P
  simp only [mem_basicOpenSet_iff, SetLike.coe_subset_coe, sSup_le_iff, not_forall,
    Set.mem_iUnion, exists_prop]

/-- `basicOpenSet` sends indexed ideal suprema to indexed set unions. -/
theorem basicOpenSet_iSup {ι : Sort*} (I : ι → Ideal A) :
    basicOpenSet ((⨆ i, I i : Ideal A) : Set A) = ⋃ i, basicOpenSet (I i : Set A) := by
  ext P
  simp only [mem_basicOpenSet_iff, SetLike.coe_subset_coe, iSup_le_iff, not_forall,
    Set.mem_iUnion]

/-- `basicOpenSet` preserves and reflects inclusion between ideals. -/
theorem basicOpenSet_le_iff {I J : Ideal A} :
    basicOpenSet (I : Set A) ⊆ basicOpenSet (J : Set A) ↔ I ≤ J := by
  refine ⟨fun hsub x hxI ↦ ?_, fun hIJ P hPI hJP ↦ hPI (hIJ.trans hJP)⟩
  by_contra hxJ
  obtain ⟨P, hP, hJP, hxP⟩ := Ideal.exists_isPrime_ge_notMem J hxJ
  let Q : PrimeSpectrum A := ⟨P, hP⟩
  have hQ_not : Q ∉ basicOpenSet (J : Set A) := by
    rw [mem_basicOpenSet_iff, Classical.not_not]
    exact hJP
  have hQI_not : Q ∉ basicOpenSet (I : Set A) := fun hmem ↦ hQ_not (hsub hmem)
  rw [mem_basicOpenSet_iff, Classical.not_not] at hQI_not
  exact hxP (hQI_not hxI)

/-- `basicOpenSet` is injective on `Ideal A`. -/
theorem basicOpenSet_injective :
    Function.Injective (fun I : Ideal A ↦ basicOpenSet (I : Set A)) :=
  fun _ _ h ↦ le_antisymm (basicOpenSet_le_iff.mp h.subset) (basicOpenSet_le_iff.mp h.superset)

/-- Zariski topology `𝒯(A) = {basicOpenSet I | I : Ideal A}` on `PrimeSpectrum A`. -/
instance instTopologicalSpace : _root_.TopologicalSpace (PrimeSpectrum A) where
  IsOpen U := ∃ I : Ideal A, basicOpenSet (I : Set A) = U
  isOpen_univ := ⟨⊤, basicOpenSet_top⟩
  isOpen_inter := by
    rintro U V ⟨I, rfl⟩ ⟨J, rfl⟩
    exact ⟨I ⊓ J, basicOpenSet_inf I J⟩
  isOpen_sUnion S hS := by
    choose f hf using hS
    refine ⟨⨆ U : S, f U U.2, ?_⟩
    rw [basicOpenSet_iSup]
    ext P
    simp only [Set.mem_iUnion, Set.mem_sUnion, Subtype.exists]
    exact ⟨fun ⟨U, hUS, hP⟩ ↦ ⟨U, hUS, hf U hUS ▸ hP⟩,
      fun ⟨U, hUS, hP⟩ ↦ ⟨U, hUS, (hf U hUS).symm ▸ hP⟩⟩

/-- A subset of `PrimeSpectrum A` is open if and only if it equals `basicOpenSet I` for some
ideal `I : Ideal A`. -/
theorem isOpen_iff_exists_ideal {U : Set (PrimeSpectrum A)} :
    IsOpen U ↔ ∃ I : Ideal A, basicOpenSet (I : Set A) = U := Iff.rfl

/-- Every `basicOpenSet I` for an ideal `I : Ideal A` is open in `PrimeSpectrum A`. -/
theorem isOpen_basicOpenSet (I : Ideal A) : IsOpen (basicOpenSet (I : Set A)) := ⟨I, rfl⟩

/-- Every `basicOpenSet S` for an arbitrary subset `S : Set A` is open in `PrimeSpectrum A`. -/
theorem isOpen_basicOpenSet_set (S : Set A) : IsOpen (basicOpenSet S) :=
  ⟨Ideal.span S, basicOpenSet_span S⟩

/-- Bundled open subset `basicOpen I : TopologicalSpace.Opens (PrimeSpectrum A)` associated to an
ideal `I : Ideal A`. -/
@[expose]
def basicOpen (I : Ideal A) : _root_.TopologicalSpace.Opens (PrimeSpectrum A) :=
  ⟨basicOpenSet (I : Set A), isOpen_basicOpenSet I⟩

/-- Definitional expansion of `PrimeSpectrum.basicOpen`. -/
theorem basicOpen_def (I : Ideal A) :
    basicOpen I = ⟨basicOpenSet (I : Set A), isOpen_basicOpenSet I⟩ := rfl

/-- Underlying set of `basicOpen I` is `basicOpenSet (I : Set A)`. -/
@[simp, grind =]
theorem coe_basicOpen (I : Ideal A) :
    (basicOpen I : Set (PrimeSpectrum A)) = basicOpenSet (I : Set A) := rfl

/-- Membership in `basicOpen I`: `P ∈ basicOpen I ↔ ¬ I ≤ P.asIdeal`. -/
@[simp, grind =]
theorem mem_basicOpen_iff {I : Ideal A} {P : PrimeSpectrum A} :
    P ∈ basicOpen I ↔ ¬ I ≤ P.asIdeal := Iff.rfl

/-- `basicOpen ⊥ = ⊥`. -/
@[simp]
theorem basicOpen_bot : basicOpen (⊥ : Ideal A) = ⊥ :=
  _root_.TopologicalSpace.Opens.ext basicOpenSet_bot

/-- `basicOpen ⊤ = ⊤`. -/
@[simp]
theorem basicOpen_top : basicOpen (⊤ : Ideal A) = ⊤ :=
  _root_.TopologicalSpace.Opens.ext basicOpenSet_top

/-- `basicOpen` preserves binary meets: `basicOpen (I ⊓ J) = basicOpen I ⊓ basicOpen J`. -/
theorem basicOpen_inf (I J : Ideal A) : basicOpen (I ⊓ J) = basicOpen I ⊓ basicOpen J :=
  _root_.TopologicalSpace.Opens.ext (basicOpenSet_inf I J)

/-- `basicOpen` preserves arbitrary suprema. -/
theorem basicOpen_sSup (S : Set (Ideal A)) :
    basicOpen (sSup S) = sSup (basicOpen '' S) := by
  apply _root_.TopologicalSpace.Opens.ext
  rw [coe_basicOpen, basicOpenSet_sSup, _root_.TopologicalSpace.Opens.coe_sSup]
  ext P
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop, exists_exists_and_eq_and, coe_basicOpen]

/-- `basicOpen` preserves indexed suprema. -/
theorem basicOpen_iSup {ι : Sort*} (I : ι → Ideal A) :
    basicOpen (⨆ i, I i) = ⨆ i, basicOpen (I i) := by
  apply _root_.TopologicalSpace.Opens.ext
  rw [coe_basicOpen, basicOpenSet_iSup, _root_.TopologicalSpace.Opens.coe_iSup]
  rfl

/-- `basicOpen` is strictly monotone on `Ideal A`. -/
theorem basicOpen_strictMono : StrictMono (basicOpen (A := A)) :=
  fun _ _ h ↦ lt_of_le_not_ge (basicOpenSet_le_iff.mpr h.le) (mt basicOpenSet_le_iff.mp h.not_ge)

/-- `basicOpen` is injective on `Ideal A`. -/
theorem basicOpen_injective : Function.Injective (basicOpen (A := A)) :=
  fun _ _ h ↦ basicOpenSet_injective (congrArg SetLike.coe h)

/-- `basicOpen` is surjective onto `TopologicalSpace.Opens (PrimeSpectrum A)`. -/
theorem basicOpen_surjective : Function.Surjective (basicOpen (A := A)) := by
  rintro ⟨U, hU⟩
  obtain ⟨I, rfl⟩ := isOpen_iff_exists_ideal.mp hU
  exact ⟨I, rfl⟩

/-! ### Aslam–Deeba–Thaheem Isomorphism, Sobriety, and Generalized Spectrality -/

variable (A) in
/-- **Aslam–Deeba–Thaheem Frame Isomorphism**: `Ideal A ≃o TopologicalSpace.Opens (PrimeSpectrum A)`
sending each ideal `I` to the Zariski open set `basicOpen I`, with inverse
`U ↦ sSup {I : Ideal A | basicOpen I ≤ U}`. -/
@[expose]
noncomputable def idealOrderIsoOpens :
    Ideal A ≃o _root_.TopologicalSpace.Opens (PrimeSpectrum A) where
  toFun := basicOpen
  invFun U := sSup {I : Ideal A | basicOpen I ≤ U}
  left_inv I := le_antisymm (sSup_le fun _ hJ ↦ basicOpenSet_le_iff.mp hJ)
    (le_sSup (Set.mem_ofPred_eq.mpr (le_refl (basicOpen I))))
  right_inv U := by
    obtain ⟨I, rfl⟩ := basicOpen_surjective U
    dsimp only
    have hEq : sSup {J : Ideal A | basicOpen J ≤ basicOpen I} = I :=
      le_antisymm (sSup_le fun _ hJ ↦ basicOpenSet_le_iff.mp hJ)
        (le_sSup (Set.mem_ofPred_eq.mpr (le_refl (basicOpen I))))
    rw [hEq]
  map_rel_iff' := basicOpenSet_le_iff

variable (A) in
/-- Underlying forward function of `PrimeSpectrum.idealOrderIsoOpens` is `basicOpen`. -/
theorem idealOrderIsoOpens_def : ⇑(idealOrderIsoOpens A) = basicOpen := rfl

/-- Forward application of `PrimeSpectrum.idealOrderIsoOpens` is `basicOpen`. -/
@[simp, grind =]
theorem idealOrderIsoOpens_apply (I : Ideal A) : idealOrderIsoOpens A I = basicOpen I := rfl

/-- Inverse application of `PrimeSpectrum.idealOrderIsoOpens` is
`sSup {I : Ideal A | basicOpen I ≤ U}`. -/
@[simp, grind =]
theorem idealOrderIsoOpens_symm_apply (U : _root_.TopologicalSpace.Opens (PrimeSpectrum A)) :
    (idealOrderIsoOpens A).symm U = sSup {I : Ideal A | basicOpen I ≤ U} := rfl

/-- The singleton basic open sets `{basicOpenSet {a} | a : A}` form a topological basis for
`PrimeSpectrum A`. -/
theorem isTopologicalBasis_basicOpenSet_singleton :
    _root_.TopologicalSpace.IsTopologicalBasis
      (Set.range fun a : A ↦ basicOpenSet ({a} : Set A)) := by
  refine _root_.TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact isOpen_basicOpenSet_set {a}
  · intro P U hPU hU
    obtain ⟨I, rfl⟩ := isOpen_iff_exists_ideal.mp hU
    rw [mem_basicOpenSet_iff, Set.not_subset] at hPU
    obtain ⟨a, haI, haP⟩ := hPU
    refine ⟨basicOpenSet {a}, ⟨a, rfl⟩, ?_, fun Q hQa ↦ ?_⟩
    · rw [mem_basicOpenSet_iff, Set.singleton_subset_iff]
      exact haP
    · rw [mem_basicOpenSet_iff, Set.singleton_subset_iff] at hQa
      rw [mem_basicOpenSet_iff]
      exact fun hIQ ↦ hQa (hIQ haI)

private lemma exists_finset_mem_iSup_of_list {ι : Type*} (I : ι → Ideal A) :
    ∀ (l : List A), (∀ b ∈ l, ∃ i, b ∈ I i) →
      ∃ t : Finset ι, ∀ b ∈ l, b ∈ (⨆ i ∈ t, I i : Ideal A)
  | [], _ => ⟨∅, by simp⟩
  | b :: l, hl => by
    classical
    obtain ⟨i, hi⟩ := hl b List.mem_cons_self
    obtain ⟨t, ht⟩ := exists_finset_mem_iSup_of_list I l fun c hc ↦ hl c (List.mem_cons_of_mem b hc)
    refine ⟨insert i t, fun c hc ↦ ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact le_biSup I (Finset.mem_insert_self i t) hi
    · exact IsConcreteLE.le_iff.mp (biSup_mono (f := I) (Finset.subset_insert i t)) (ht c hc')

/-- Every singleton basic open set `basicOpenSet {a}` is quasi-compact in `PrimeSpectrum A`. -/
theorem isCompact_basicOpen_singleton (a : A) : IsCompact (basicOpenSet ({a} : Set A)) := by
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU hcov ↦ ?_
  choose I hI using fun i ↦ isOpen_iff_exists_ideal.mp (hU i)
  have hsub : basicOpenSet (Ideal.span ({a} : Set A) : Set A) ⊆
      basicOpenSet ((⨆ i, I i : Ideal A) : Set A) := by
    rw [basicOpenSet_span, basicOpenSet_iSup]
    exact hcov.trans (Set.iUnion_mono fun i ↦ (hI i).ge)
  rw [basicOpenSet_le_iff] at hsub
  have ha_mem : a ∈ ⨆ i, I i := hsub (Ideal.mem_span_of_mem (Set.mem_singleton a))
  rw [← sSup_range, Ideal.sSup_eq_span_sUnion, Ideal.mem_span_iff] at ha_mem
  obtain ⟨l, hl, hfold⟩ := ha_mem
  have hl_ex : ∀ b ∈ l, ∃ i, b ∈ I i := fun b hb ↦ by
    obtain ⟨_, ⟨i, rfl⟩, hbi⟩ := Set.mem_iUnion₂.mp (hl b hb)
    exact ⟨i, hbi⟩
  obtain ⟨t, ht⟩ := exists_finset_mem_iSup_of_list I l hl_ex
  let K : Ideal A := ⨆ i ∈ t, I i
  have haK : a ∈ K := K.mem_of_bckFoldSub_mem (hfold.symm ▸ K.bckZero_mem) ht
  have hspan_le : Ideal.span ({a} : Set A) ≤ K :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haK)
  have hcov_fin : basicOpenSet ({a} : Set A) ⊆ basicOpenSet (K : Set A) := by
    rw [← basicOpenSet_span]
    exact basicOpenSet_le_iff.mpr hspan_le
  refine ⟨t, hcov_fin.trans ?_⟩
  dsimp only [K]
  rw [basicOpenSet_iSup]
  refine Set.iUnion_subset fun i ↦ ?_
  rw [basicOpenSet_iSup]
  refine Set.iUnion_subset fun hi ↦ ?_
  rw [hI i]
  exact Set.subset_biUnion_of_mem hi

/-- Every principal basic open set `basicOpenSet (Ideal.span {a})` is quasi-compact. -/
theorem isCompact_basicOpen_span_singleton (a : A) :
    IsCompact (basicOpenSet (Ideal.span ({a} : Set A) : Set A)) := by
  rw [basicOpenSet_span]
  exact isCompact_basicOpen_singleton a

/-- The prime spectrum `PrimeSpectrum A` is a `T₀` space. -/
instance instT0Space : T0Space (PrimeSpectrum A) :=
  (t0Space_iff_inseparable (PrimeSpectrum A)).mpr fun P Q hPQ ↦ by
    refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
    have hopen : IsOpen (basicOpenSet ({a} : Set A)) := isOpen_basicOpenSet_set {a}
    have hiff : P ∈ basicOpenSet ({a} : Set A) ↔ Q ∈ basicOpenSet ({a} : Set A) :=
      hPQ.mem_open_iff hopen
    simp only [mem_basicOpenSet_iff, Set.singleton_subset_iff] at hiff
    exact not_iff_not.mp hiff

/-- The prime spectrum `PrimeSpectrum A` is quasi-sober (hence sober). -/
instance instQuasiSober : QuasiSober (PrimeSpectrum A) where
  sober {Z} hZ hZc := by
    let U : _root_.TopologicalSpace.Opens (PrimeSpectrum A) := ⟨Zᶜ, hZc.isOpen_compl⟩
    let P : Ideal A := (idealOrderIsoOpens A).symm U
    have hPU : basicOpen P = U := by
      rw [← idealOrderIsoOpens_apply]
      exact (idealOrderIsoOpens A).apply_symm_apply U
    have hZ_eq : Z = (basicOpenSet (P : Set A))ᶜ := by
      have hcoe : (basicOpen P : Set (PrimeSpectrum A)) = Zᶜ := congrArg SetLike.coe hPU
      rw [coe_basicOpen] at hcoe
      rw [← compl_compl Z, ← hcoe]
    have hPne : P ≠ ⊤ := by
      intro htop
      rw [htop, basicOpenSet_top, Set.compl_univ] at hZ_eq
      exact hZ.nonempty.ne_empty hZ_eq
    have hPprime : P.IsPrime := by
      refine Ideal.isPrime_iff_infPrime_ideal.mpr ⟨hPne, fun I J hIJ ↦ ?_⟩
      have hIJ_open : basicOpen (I ⊓ J) ≤ basicOpen P := by
        rw [← idealOrderIsoOpens_apply, ← idealOrderIsoOpens_apply]
        exact (idealOrderIsoOpens A).monotone hIJ
      rw [basicOpen_inf, hPU] at hIJ_open
      have hcov : Z ⊆ (basicOpenSet (I : Set A))ᶜ ∪ (basicOpenSet (J : Set A))ᶜ := by
        intro Q hQZ
        by_contra hnot
        rw [Set.mem_union, not_or, Set.mem_compl_iff, Set.mem_compl_iff, not_not, not_not] at hnot
        have hmem :
            Q ∈ (basicOpen I ⊓ basicOpen J : _root_.TopologicalSpace.Opens (PrimeSpectrum A)) :=
          hnot
        have hQ_compl : Q ∈ Zᶜ := hIJ_open hmem
        exact hQ_compl hQZ
      have hdisj := (isPreirreducible_iff_isClosed_union_isClosed.mp hZ.isPreirreducible)
        (basicOpenSet (I : Set A))ᶜ (basicOpenSet (J : Set A))ᶜ
        (isOpen_basicOpenSet I).isClosed_compl (isOpen_basicOpenSet J).isClosed_compl hcov
      rcases hdisj with hI | hJ
      · left
        refine basicOpenSet_le_iff.mp fun Q hQI ↦ ?_
        rw [mem_basicOpenSet_iff]
        intro hQP
        have hQZ : Q ∈ Z := by
          rw [hZ_eq, Set.mem_compl_iff, mem_basicOpenSet_iff, not_not]
          exact hQP
        exact hI hQZ hQI
      · right
        refine basicOpenSet_le_iff.mp fun Q hQJ ↦ ?_
        rw [mem_basicOpenSet_iff]
        intro hQP
        have hQZ : Q ∈ Z := by
          rw [hZ_eq, Set.mem_compl_iff, mem_basicOpenSet_iff, not_not]
          exact hQP
        exact hJ hQZ hQJ
    let Q₀ : PrimeSpectrum A := ⟨P, hPprime⟩
    have hQ₀Z : Q₀ ∈ Z := by
      rw [hZ_eq, Set.mem_compl_iff, mem_basicOpenSet_iff, not_not]
    refine ⟨Q₀, (isGenericPoint_iff_forall_closed hZc hQ₀Z).mpr fun C hC hQ₀C ↦ ?_⟩
    obtain ⟨I, hI⟩ := isOpen_iff_exists_ideal.mp hC.isOpen_compl
    have hC_eq : C = (basicOpenSet (I : Set A))ᶜ := by
      rw [← compl_compl C, ← hI]
    have hIP : I ≤ P := by
      rw [hC_eq, Set.mem_compl_iff, mem_basicOpenSet_iff, not_not] at hQ₀C
      exact hQ₀C
    intro Q hQZ
    rw [hZ_eq, Set.mem_compl_iff, mem_basicOpenSet_iff, not_not] at hQZ
    rw [hC_eq, Set.mem_compl_iff, mem_basicOpenSet_iff, not_not]
    exact hIP.trans hQZ

/-- The prime spectrum `PrimeSpectrum A` is quasi-separated. -/
instance instQuasiSeparatedSpace : QuasiSeparatedSpace (PrimeSpectrum A) :=
  QuasiSeparatedSpace.of_isTopologicalBasis isTopologicalBasis_basicOpenSet_singleton
    fun a b ↦ by
      rw [← basicOpenSet_span {a}, ← basicOpenSet_span {b}, ← basicOpenSet_inf,
        Ideal.span_singleton_inf_span_singleton, basicOpenSet_span]
      exact isCompact_basicOpen_singleton (bckInf a b)

/-- The prime spectrum `PrimeSpectrum A` is prespectral (compact opens form a basis). -/
instance instPrespectralSpace : PrespectralSpace (PrimeSpectrum A) :=
  PrespectralSpace.of_isTopologicalBasis' isTopologicalBasis_basicOpenSet_singleton
    isCompact_basicOpen_singleton

/-- A sober (`T₀` and quasi-sober) topological space `Y` is homeomorphic to `PrimeSpectrum A` if
and only if its open-set frame `TopologicalSpace.Opens Y` is order-isomorphic to `Ideal A`. -/
theorem nonempty_homeomorph_iff_nonempty_opensOrderIso {Y : Type*} [_root_.TopologicalSpace Y]
    [T0Space Y] [QuasiSober Y] :
    Nonempty (Y ≃ₜ PrimeSpectrum A) ↔ Nonempty (_root_.TopologicalSpace.Opens Y ≃o Ideal A) :=
  ⟨fun ⟨h⟩ ↦ ⟨h.opensCongr.trans (idealOrderIsoOpens A).symm⟩,
    fun ⟨e⟩ ↦
      ⟨PaperLib.TopologicalSpace.homeomorphOfOpensOrderIso (e.trans (idealOrderIsoOpens A))⟩⟩

end Basic

end PrimeSpectrum

end CommBCKAlgebra

/-! ### Nontrivial Spectral Witnesses -/

namespace NNReal

open scoped _root_.NNReal in
/-- The prime spectrum of `ℝ≥0` has a unique point, corresponding to the zero ideal `⊥`. -/
instance instUniquePrimeSpectrum : Unique (CommBCKAlgebra.PrimeSpectrum ℝ≥0) where
  default := ⟨⊥, CommBCKAlgebra.Ideal.isPrime_bot_of_isSimple⟩
  uniq P := CommBCKAlgebra.PrimeSpectrum.ext
    ((CommBCKAlgebra.IsSimple.eq_bot_or_eq_top P.asIdeal).resolve_right P.isPrime.ne_top)

end NNReal

namespace CommBCKAlgebra

open scoped _root_.NNReal in
/-- Positive witness: `ℝ≥0` is a nontrivial commutative BCK-algebra whose prime spectrum has a
unique point. -/
theorem exists_nontrivial_unique_primeSpectrum :
    ∃ (A : Type) (_ : CommBCKAlgebra A), Nontrivial A ∧ Nonempty (Unique (PrimeSpectrum A)) :=
  ⟨ℝ≥0, NNReal.instCommBCKAlgebra, inferInstance, ⟨NNReal.instUniquePrimeSpectrum⟩⟩

/-- Positive witness: `Bool × Bool` equipped with `BooleanAlgebra.toCommBCKAlgebra` is a
nontrivial commutative BCK-algebra whose prime spectrum has at least two distinct points. -/
theorem exists_nontrivial_two_points_primeSpectrum :
    ∃ (A : Type) (_ : CommBCKAlgebra A), Nontrivial A ∧ Nontrivial (PrimeSpectrum A) := by
  let _ : CommBCKAlgebra (Bool × Bool) := BooleanAlgebra.toCommBCKAlgebra (Bool × Bool)
  let P₁ : Ideal (Bool × Bool) :=
    { carrier := {x : Bool × Bool | x.2 = false}
      bckZero_mem' := rfl
      mem_of_bckSub_mem' := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab hb
        rw [Set.mem_ofPred_eq, BooleanAlgebra.toCommBCKAlgebra_bckSub] at hab
        rw [Set.mem_ofPred_eq] at hb ⊢
        cases a₂ <;> cases b₂ <;> simp_all }
  let P₂ : Ideal (Bool × Bool) :=
    { carrier := {x : Bool × Bool | x.1 = false}
      bckZero_mem' := rfl
      mem_of_bckSub_mem' := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab hb
        rw [Set.mem_ofPred_eq, BooleanAlgebra.toCommBCKAlgebra_bckSub] at hab
        rw [Set.mem_ofPred_eq] at hb ⊢
        cases a₁ <;> cases b₁ <;> simp_all }
  have hP₁ : P₁.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · have hmem : (false, true) ∈ P₁ := htop.symm ▸ Ideal.mem_top (false, true)
      have heq : (false, true).2 = false := hmem
      exact Bool.false_ne_true heq.symm
    · rw [BooleanAlgebra.toCommBCKAlgebra_bckInf_eq] at hxy
      have hand : (x.2 && y.2) = false := hxy
      rcases Bool.and_eq_false_iff.mp hand with hx | hy
      · exact Or.inl hx
      · exact Or.inr hy
  have hP₂ : P₂.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · have hmem : (true, false) ∈ P₂ := htop.symm ▸ Ideal.mem_top (true, false)
      have heq : (true, false).1 = false := hmem
      exact Bool.false_ne_true heq.symm
    · rw [BooleanAlgebra.toCommBCKAlgebra_bckInf_eq] at hxy
      have hand : (x.1 && y.1) = false := hxy
      rcases Bool.and_eq_false_iff.mp hand with hx | hy
      · exact Or.inl hx
      · exact Or.inr hy
  refine ⟨Bool × Bool, BooleanAlgebra.toCommBCKAlgebra (Bool × Bool), inferInstance,
    ⟨⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩, fun h ↦ ?_⟩⟩⟩
  have hmem₁ : (true, false) ∈ (⟨P₁, hP₁⟩ : PrimeSpectrum (Bool × Bool)) := rfl
  have hmem₂ : (true, false) ∈ (⟨P₂, hP₂⟩ : PrimeSpectrum (Bool × Bool)) := h ▸ hmem₁
  have heq : (true, false).1 = false := hmem₂
  exact Bool.false_ne_true heq.symm

end CommBCKAlgebra

end PaperLib
