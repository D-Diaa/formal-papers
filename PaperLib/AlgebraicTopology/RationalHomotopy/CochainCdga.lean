module

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import PaperLib.AlgebraicTopology.RationalHomotopy.SullivanAlgebra
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology

import TauCeti.Algebra.CharP.Invertible
import TauCeti.Algebra.Module.GradedModule.Finsupp

/-!
# Cochain CDGAs, Minimal Sullivan Algebras, and Homogeneous Nilpotence Filtration

This module establishes the foundational carrier structures and homological algebra of commutative
differential graded algebras (`CochainCDGA`), quasi-isomorphisms (`QuasiIso`), formal CDGAs
(`IsFormalCdga`), homogeneous Sullivan nilpotence filtrations (`sullivanFiltration`,
`IsSullivanNilpotent`), and minimal Sullivan algebras (`MinimalSullivanAlgebra`, `SullivanModel`),
following Sullivan (1977) and Félix–Halperin–Thomas (*Rational Homotopy Theory*, GTM 205, 2001,
§§10–12). It also proves automatic Sullivan nilpotence in the simply connected case
($V^{\le 1} = 0$) and exhibits the non-nilpotent Chevalley–Eilenberg minimal algebra of
$\mathfrak{so}(3)$ showing sharpness of the Sullivan nilpotence condition when $V^1 \ne 0$.

## Main declarations

* `RationalHomotopy.CochainCDGA`, `RationalHomotopy.cohomology`,
  `RationalHomotopy.IsUnitCohomologyZero`, `RationalHomotopy.IsQuasiIso`,
  `RationalHomotopy.QuasiIso`, `RationalHomotopy.cohomologyCdga`.
* `RationalHomotopy.sullivanFiltration`, `RationalHomotopy.IsSullivanNilpotent`,
  `RationalHomotopy.isSullivanNilpotent_of_piece_le_one_eq_bot`.
* `RationalHomotopy.MinimalSullivanAlgebra`, `RationalHomotopy.SullivanModel`,
  `RationalHomotopy.IsFormalCdga`, `RationalHomotopy.cdgaGradedLift`, `RationalHomotopy.cdgaDGLift`.
* `RationalHomotopy.soThree_minimal_not_sullivanNilpotent`: sharpness of Sullivan nilpotence on
  degree-`1` generators.
-/

@[expose] public section

noncomputable section

open scoped DirectSum TensorProduct

namespace RationalHomotopy

universe u

private theorem eq_zero_of_mem_bot {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : Submodule R M} (hS : S = ⊥) {x : M} (hx : x ∈ S) : x = 0 :=
  (Submodule.eq_bot_iff S).mp hS x hx

/-! ### 1. Cochain CDGAs, Cohomology, Quasi-Isomorphisms, and Cohomology CDGAs -/

/-- A nonnegatively graded commutative differential graded `K`-algebra (cochain CDGA), built on
`TauCeti.IsCommDGAlgebra` with homogeneous pieces vanishing in negative degrees. -/
structure CochainCDGA (K : Type u) [CommRing K] : Type (u + 1) where
  /-- Underlying `K`-algebra carrier. -/
  Carrier : Type u
  /-- Ring structure on `Carrier`. -/
  [instRing : Ring Carrier]
  /-- `K`-algebra structure on `Carrier`. -/
  [instAlgebra : Algebra K Carrier]
  /-- Internal `ℤ`-grading of homogeneous cochain pieces. -/
  piece : ℤ → Submodule K Carrier
  /-- Graded `K`-algebra instance on `piece`. -/
  [instGradedAlgebra : GradedAlgebra piece]
  /-- Degree-`+1` `K`-linear differential. -/
  d : Carrier →ₗ[K] Carrier
  /-- Proof that `(piece, d)` is a Koszul graded-commutative DG `K`-algebra. -/
  isCommDG : TauCeti.IsCommDGAlgebra piece d
  /-- Concentration in nonnegative cohomological degrees (`p < 0 → piece p = ⊥`). -/
  piece_neg : ∀ ⦃p : ℤ⦄, p < 0 → piece p = ⊥

attribute [instance] CochainCDGA.instRing CochainCDGA.instAlgebra CochainCDGA.instGradedAlgebra

section CochainAPI

variable {K : Type u} [CommRing K]

/-- Underlying `TauCeti.IsDGAlgebra` structure of a `CochainCDGA`. -/
theorem CochainCDGA.isDG (A : CochainCDGA K) : TauCeti.IsDGAlgebra A.piece A.d :=
  A.isCommDG.isDGAlgebra

/-- Underlying `TauCeti.IsGradedCommutative` instance of a `CochainCDGA`. -/
instance instIsGradedCommutativeCochainCDGA (A : CochainCDGA K) :
    TauCeti.IsGradedCommutative A.piece :=
  A.isCommDG.isGradedCommutative

/-- Morphisms of cochain CDGAs are graded DG `K`-algebra homomorphisms `TauCeti.DGAlgHom`. -/
abbrev CochainCDGA.Hom (A B : CochainCDGA K) : Type u :=
  TauCeti.DGAlgHom A.isDG B.isDG

/-- The `n`-th cohomology `K`-module $H^n(A)$ of a cochain CDGA `A`. -/
abbrev cohomology (A : CochainCDGA K) (n : ℕ) : Type u :=
  ↥(A.isDG.cohomologyGrading (n : ℤ))

/-- Explicit unfolding of `RationalHomotopy.cohomology`. -/
theorem cohomology_def (A : CochainCDGA K) (n : ℕ) :
    cohomology A n = ↥(A.isDG.cohomologyGrading (n : ℤ)) := rfl

/-- Construct a cohomology class in `cohomology A n` from a homogeneous cocycle `z ∈ A.piece n`. -/
def mkCohomologyClass (A : CochainCDGA K) {n : ℕ} (z : A.Carrier)
    (hmem : z ∈ A.piece (n : ℤ)) (hdz : A.d z = 0) : cohomology A n :=
  ⟨Ideal.Quotient.mk A.isDG.boundaries.asIdeal ⟨z, A.isDG.mem_cycles.mpr hdz⟩,
    A.isDG.mem_cohomologyGrading.mpr ⟨⟨z, A.isDG.mem_cycles.mpr hdz⟩, hmem, rfl⟩⟩

@[simp]
theorem mkCohomologyClass_zero (A : CochainCDGA K) (n : ℕ) :
    mkCohomologyClass A 0 (zero_mem (A.piece (n : ℤ))) (map_zero A.d) = 0 := by
  ext; change Ideal.Quotient.mk A.isDG.boundaries.asIdeal 0 = 0; simp

theorem mkCohomologyClass_add (A : CochainCDGA K) {n : ℕ} {x y : A.Carrier}
    (hx : x ∈ A.piece (n : ℤ)) (hy : y ∈ A.piece (n : ℤ))
    (hdx : A.d x = 0) (hdy : A.d y = 0) :
    mkCohomologyClass A (x + y) (add_mem hx hy) (by simp [hdx, hdy]) =
      mkCohomologyClass A x hx hdx + mkCohomologyClass A y hy hdy := by
  ext
  change Ideal.Quotient.mk A.isDG.boundaries.asIdeal
    (⟨x, A.isDG.mem_cycles.mpr hdx⟩ + ⟨y, A.isDG.mem_cycles.mpr hdy⟩) = _
  rw [map_add]; rfl

theorem mkCohomologyClass_sub (A : CochainCDGA K) {n : ℕ} {x y : A.Carrier}
    (hx : x ∈ A.piece (n : ℤ)) (hy : y ∈ A.piece (n : ℤ))
    (hdx : A.d x = 0) (hdy : A.d y = 0) :
    mkCohomologyClass A (x - y) (sub_mem hx hy) (by simp [hdx, hdy]) =
      mkCohomologyClass A x hx hdx - mkCohomologyClass A y hy hdy := by
  ext
  change Ideal.Quotient.mk A.isDG.boundaries.asIdeal
    (⟨x, A.isDG.mem_cycles.mpr hdx⟩ - ⟨y, A.isDG.mem_cycles.mpr hdy⟩) = _
  rw [map_sub]; rfl

theorem mkCohomologyClass_smul (A : CochainCDGA K) {n : ℕ} (r : K) {x : A.Carrier}
    (hx : x ∈ A.piece (n : ℤ)) (hdx : A.d x = 0) :
    mkCohomologyClass A (r • x) (Submodule.smul_mem _ r hx) (by simp [hdx]) =
      r • mkCohomologyClass A x hx hdx := by
  ext
  exact map_smul (Ideal.Quotient.mkₐ K A.isDG.boundaries.asIdeal) r ⟨x, A.isDG.mem_cycles.mpr hdx⟩

/-- Every class in `cohomology A n` is represented by a homogeneous cocycle in `A.piece n`. -/
theorem exists_rep_cohomology (A : CochainCDGA K) {n : ℕ} (c : cohomology A n) :
    ∃ (z : A.Carrier) (hz : z ∈ A.piece (n : ℤ)) (hdz : A.d z = 0),
      mkCohomologyClass A z hz hdz = c := by
  obtain ⟨zc, hmem, heq⟩ := A.isDG.mem_cohomologyGrading.mp c.2
  exact ⟨zc.1, hmem, A.isDG.mem_cycles.mp zc.2, Subtype.ext heq⟩

/-- `mkCohomologyClass A z hz hdz = 0` iff `z = A.d u` for some `u ∈ A.piece ((n : ℤ) - 1)`. -/
theorem mkCohomologyClass_eq_zero_iff (A : CochainCDGA K) {n : ℕ} {z : A.Carrier}
    (hz : z ∈ A.piece (n : ℤ)) (hdz : A.d z = 0) :
    mkCohomologyClass A z hz hdz = 0 ↔ ∃ u ∈ A.piece ((n : ℤ) - 1), A.d u = z := by
  refine ⟨fun h0 ↦ ?_, fun ⟨u, _, hdu⟩ ↦ ?_⟩
  · have hq : Ideal.Quotient.mk A.isDG.boundaries.asIdeal ⟨z, A.isDG.mem_cycles.mpr hdz⟩ = 0 :=
      congrArg Subtype.val h0
    rw [A.isDG.quotientMk_eq_zero_iff, A.isDG.mem_boundaries] at hq
    obtain ⟨u, hu⟩ := hq
    refine ⟨(DirectSum.decompose A.piece u ((n : ℤ) - 1) : A.Carrier),
      (DirectSum.decompose A.piece u ((n : ℤ) - 1)).2, ?_⟩
    have hmap := A.isDG.toIsNonUnitalDGAlgebra.map_decompose ((n : ℤ) - 1) u
    have h1 : (n : ℤ) - 1 + 1 = (n : ℤ) := by ring
    rw [h1, hu] at hmap
    have hdec : (DirectSum.decompose A.piece z (n : ℤ) : A.Carrier) = z := by
      simpa using congrArg (fun f ↦ (f (n : ℤ) : A.Carrier)) (DirectSum.decompose_of_mem A.piece hz)
    exact hmap.trans hdec
  · subst hdu; ext; exact A.isDG.quotientMk_map_eq_zero u

/-- Canonical `K`-linear unit map $K \to H^0(A)$ sending $r \in K$ to $[\eta(r)] \in H^0(A)$. -/
def unitCohomologyZero (A : CochainCDGA K) : K →ₗ[K] cohomology A 0 where
  toFun r := mkCohomologyClass A (algebraMap K A.Carrier r)
    (SetLike.algebraMap_mem_graded A.piece r) (A.isDG.map_algebraMap r)
  map_add' r s := by
    simpa [map_add] using mkCohomologyClass_add A
      (SetLike.algebraMap_mem_graded A.piece r) (SetLike.algebraMap_mem_graded A.piece s)
      (A.isDG.map_algebraMap r) (A.isDG.map_algebraMap s)
  map_smul' r s := by
    simpa [Algebra.smul_def] using mkCohomologyClass_smul A r
      (SetLike.algebraMap_mem_graded A.piece s) (A.isDG.map_algebraMap s)

@[simp]
theorem unitCohomologyZero_apply (A : CochainCDGA K) (r : K) :
    unitCohomologyZero A r = mkCohomologyClass A (algebraMap K A.Carrier r)
      (SetLike.algebraMap_mem_graded A.piece r) (A.isDG.map_algebraMap r) :=
  rfl

/-- `A` has unit zeroth cohomology ($H^0(A) \cong K$) when `unitCohomologyZero A` is bijective. -/
def IsUnitCohomologyZero (A : CochainCDGA K) : Prop :=
  Function.Bijective (unitCohomologyZero A)

@[simp, grind =]
theorem isUnitCohomologyZero_iff (A : CochainCDGA K) :
    IsUnitCohomologyZero A ↔ Function.Bijective (unitCohomologyZero A) := Iff.rfl

/-- Degree-`n` `K`-linear map on cohomology induced by a CDGA morphism `f : A.Hom B`. -/
def cohomologyLinearMap {A B : CochainCDGA K} (f : A.Hom B) (n : ℕ) :
    cohomology A n →ₗ[K] cohomology B n where
  toFun x := ⟨f.cohomologyMap x.1, f.cohomologyMap.map_mem x.2⟩
  map_add' x y := Subtype.ext (map_add f.cohomologyMap x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul f.cohomologyMap r x.1)

@[simp, grind =]
theorem cohomologyLinearMap_coe {A B : CochainCDGA K} (f : A.Hom B) (n : ℕ) (x : cohomology A n) :
    (cohomologyLinearMap f n x : B.isDG.Cohomology) = f.cohomologyMap x.1 := rfl

@[simp]
theorem cohomologyLinearMap_mk {A B : CochainCDGA K} (f : A.Hom B) {n : ℕ}
    (z : A.Carrier) (hz : z ∈ A.piece (n : ℤ)) (hdz : A.d z = 0) :
    cohomologyLinearMap f n (mkCohomologyClass A z hz hdz) =
      mkCohomologyClass B (f z) (f.toGradedAlgHom.map_mem hz) (by rw [f.map_d, hdz, map_zero]) := by
  ext
  exact (f.cohomologyMap_mk ⟨z, A.isDG.mem_cycles.mpr hdz⟩).trans
    (congrArg (Ideal.Quotient.mk _) (Subtype.ext (f.cyclesMap_apply_coe _)))

@[simp]
theorem cohomologyLinearMap_id (A : CochainCDGA K) (n : ℕ) :
    cohomologyLinearMap (TauCeti.DGAlgHom.id A.isDG) n = LinearMap.id := by
  ext x; simp [TauCeti.DGAlgHom.cohomologyMap_id]

@[simp]
theorem cohomologyLinearMap_comp {A B C : CochainCDGA K} (g : B.Hom C) (f : A.Hom B) (n : ℕ) :
    cohomologyLinearMap (g.comp f) n =
      (cohomologyLinearMap g n).comp (cohomologyLinearMap f n) := by
  ext x; simp [TauCeti.DGAlgHom.cohomologyMap_comp]

/-- A CDGA morphism `f : A.Hom B` is a quasi-isomorphism when `H^n(f)` is bijective for all `n`. -/
def IsQuasiIso {A B : CochainCDGA K} (f : A.Hom B) : Prop :=
  ∀ n : ℕ, Function.Bijective (cohomologyLinearMap f n)

@[simp, grind =]
theorem isQuasiIso_iff {A B : CochainCDGA K} (f : A.Hom B) :
    IsQuasiIso f ↔ ∀ n : ℕ, Function.Bijective (cohomologyLinearMap f n) := Iff.rfl

/-- Bundled quasi-isomorphism $f : A \xrightarrow{\sim} B$ between cochain CDGAs. -/
structure QuasiIso (A B : CochainCDGA K) : Type u where
  /-- Underlying CDGA homomorphism. -/
  hom : A.Hom B
  /-- Proof that `hom` induces cohomology isomorphisms in all degrees. -/
  isQuasiIso : IsQuasiIso hom

/-- Induced `K`-linear equivalence $H^n(A) \simeq_K H^n(B)$ of a `QuasiIso`. -/
def QuasiIso.cohomologyEquiv {A B : CochainCDGA K} (e : QuasiIso A B) (n : ℕ) :
    cohomology A n ≃ₗ[K] cohomology B n :=
  LinearEquiv.ofBijective (cohomologyLinearMap e.hom n) (e.isQuasiIso n)

/-- Identity quasi-isomorphism on a cochain CDGA. -/
def QuasiIso.refl (A : CochainCDGA K) : QuasiIso A A where
  hom := TauCeti.DGAlgHom.id A.isDG
  isQuasiIso n := by rw [cohomologyLinearMap_id]; exact Function.bijective_id

/-- Composition of quasi-isomorphisms of cochain CDGAs. -/
def QuasiIso.trans {A B C : CochainCDGA K} (f : QuasiIso A B) (g : QuasiIso B C) :
    QuasiIso A C where
  hom := g.hom.comp f.hom
  isQuasiIso n := by rw [cohomologyLinearMap_comp]; exact (g.isQuasiIso n).comp (f.isQuasiIso n)

variable (K) in
/-- Ground ring `K` viewed as a cochain CDGA concentrated in degree `0` with `d = 0`. -/
def groundCdga : CochainCDGA K where
  Carrier := K
  piece := TauCeti.trivialGrading K K
  d := 0
  isCommDG := TauCeti.isCommDGAlgebra_trivialGrading K
  piece_neg _ hp := by
    rw [Submodule.eq_bot_iff]; intro x hx
    rcases (TauCeti.mem_trivialGrading_iff K K).mp hx with _ | rfl
    · omega
    · rfl

/-- Canonical unit CDGA morphism `groundCdga K → A`. -/
def groundToCdga (A : CochainCDGA K) : (groundCdga K).Hom A where
  toGradedAlgHom :=
    { toAlgHom := Algebra.ofId K A.Carrier
      map_mem := fun {i x} hx ↦ by
        rcases (TauCeti.mem_trivialGrading_iff K K).mp hx with rfl | rfl
        · exact SetLike.algebraMap_mem_graded A.piece x
        · exact (map_zero (algebraMap K A.Carrier)).symm ▸ zero_mem (A.piece i) }
  map_d' r := (A.isDG.map_algebraMap (r : K)).trans (map_zero (algebraMap K A.Carrier)).symm

/-- `groundCdga K` has unit zeroth cohomology and vanishing positive cohomology. -/
theorem groundCdga_cohomology :
    IsUnitCohomologyZero (groundCdga K) ∧
      ∀ k : ℕ, 1 ≤ k → Subsingleton (cohomology (groundCdga K) k) := by
  refine ⟨⟨fun r s h ↦ ?_, fun c ↦ ?_⟩, fun k hk ↦ ⟨fun a b ↦ ?_⟩⟩
  · have h0 : mkCohomologyClass (groundCdga K) (n := 0) (r - s)
        (SetLike.algebraMap_mem_graded (groundCdga K).piece (r - s)) rfl = 0 := by
      have hr : unitCohomologyZero (groundCdga K) (r - s) = 0 := by
        rw [(unitCohomologyZero (groundCdga K)).map_sub, sub_eq_zero.mpr h]
      exact hr
    obtain ⟨_, _, hu⟩ := (mkCohomologyClass_eq_zero_iff (groundCdga K) _ rfl).mp h0
    exact sub_eq_zero.mp hu.symm
  · obtain ⟨z, _, _, rfl⟩ := exists_rep_cohomology (groundCdga K) c; exact ⟨z, rfl⟩
  · obtain ⟨za, hza, _, rfl⟩ := exists_rep_cohomology (groundCdga K) a
    obtain ⟨zb, hzb, _, rfl⟩ := exists_rep_cohomology (groundCdga K) b
    rcases (TauCeti.mem_trivialGrading_iff K K).mp hza with _ | rfl
    · omega
    · rcases (TauCeti.mem_trivialGrading_iff K K).mp hzb with _ | rfl
      · omega
      · rfl

/-- The canonical cohomology CDGA $(H^*(A), 0)$ of a cochain CDGA `A`. -/
def cohomologyCdga (A : CochainCDGA K) : CochainCDGA K where
  Carrier := A.isDG.Cohomology
  piece := A.isDG.cohomologyGrading
  d := 0
  isCommDG :=
    have : TauCeti.IsGradedCommutative A.isDG.cohomologyGrading :=
      TauCeti.IsDGAlgebra.instIsGradedCommutativeCohomologyGrading A.isDG
    TauCeti.isCommDGAlgebra_zero A.isDG.cohomologyGrading
  piece_neg _ hp := by
    rw [Submodule.eq_bot_iff]; intro x hx
    obtain ⟨z, hz, rfl⟩ := A.isDG.mem_cohomologyGrading.mp hx
    have hzc : z = 0 := Subtype.ext (eq_zero_of_mem_bot (A.piece_neg hp) hz)
    simp [hzc]

/-- Canonical CDGA morphism `A → cohomologyCdga A` when `A.d = 0`. -/
def toCohomologyCdgaHom (A : CochainCDGA K) (hd : A.d = 0) : A.Hom (cohomologyCdga A) where
  toGradedAlgHom :=
    { toAlgHom :=
        { toFun := fun a ↦ Ideal.Quotient.mk A.isDG.boundaries.asIdeal
            ⟨a, A.isDG.mem_cycles.mpr (by simp [hd])⟩
          map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl
          map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      map_mem := fun {i a} ha ↦ A.isDG.mem_cohomologyGrading.mpr
        ⟨⟨a, A.isDG.mem_cycles.mpr (by simp [hd])⟩, ha, rfl⟩ }
  map_d' a := by
    change (0 : A.isDG.Cohomology) = Ideal.Quotient.mk A.isDG.boundaries.asIdeal
      ⟨A.d a, A.isDG.mem_cycles.mpr (by simp [hd])⟩
    have hda : (⟨A.d a, A.isDG.mem_cycles.mpr (by simp [hd])⟩ : A.isDG.cycles) = 0 :=
      Subtype.ext (by simp [hd])
    rw [hda, map_zero]

/-- When `A.d = 0`, `A` is canonically quasi-isomorphic to `cohomologyCdga A`. -/
def quasiIsoCohomologyCdgaOfZeroDiff (A : CochainCDGA K) (hd : A.d = 0) :
    QuasiIso A (cohomologyCdga A) where
  hom := toCohomologyCdgaHom A hd
  isQuasiIso n := by
    refine ⟨fun x y hxy ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨zx, hzx, hdzx, rfl⟩ := exists_rep_cohomology A x
      obtain ⟨zy, hzy, hdzy, rfl⟩ := exists_rep_cohomology A y
      have hmk := mkCohomologyClass_sub A hzx hzy hdzx hdzy
      have hmap0 : cohomologyLinearMap (toCohomologyCdgaHom A hd) n
          (mkCohomologyClass A (zx - zy) (sub_mem hzx hzy) (by simp [hdzx, hdzy])) = 0 := by
        rw [hmk, (cohomologyLinearMap (toCohomologyCdgaHom A hd) n).map_sub,
          sub_eq_zero.mpr hxy]
      rw [cohomologyLinearMap_mk] at hmap0
      obtain ⟨_, _, hu⟩ := (mkCohomologyClass_eq_zero_iff (cohomologyCdga A) _ _).mp hmap0
      change (0 : A.isDG.Cohomology) = _ at hu
      obtain ⟨v, hv⟩ := A.isDG.mem_boundaries.mp (A.isDG.quotientMk_eq_zero_iff.mp hu.symm)
      change A.d v = zx - zy at hv
      rw [hd, LinearMap.zero_apply] at hv
      obtain rfl : zx = zy := sub_eq_zero.mp hv.symm; rfl
    · obtain ⟨w, hw, _, rfl⟩ := exists_rep_cohomology (cohomologyCdga A) c
      obtain ⟨z, hz, rfl⟩ := A.isDG.mem_cohomologyGrading.mp hw
      refine ⟨mkCohomologyClass A z.1 hz (A.isDG.mem_cycles.mp z.2), ?_⟩
      rw [cohomologyLinearMap_mk]; rfl

/-- Every quasi-isomorphism `e : QuasiIso A B` induces an inverse quasi-isomorphism
`cohomologyCdga B → cohomologyCdga A` on cohomology CDGAs. -/
def QuasiIso.cohomologyCdgaSymm {A B : CochainCDGA K} (e : QuasiIso A B) :
    QuasiIso (cohomologyCdga B) (cohomologyCdga A) :=
  let φ := e.hom.cohomologyMap
  have hinj_piece : ∀ {p : ℤ} {a : A.isDG.Cohomology},
      a ∈ A.isDG.cohomologyGrading p → φ a = 0 → a = 0 := by
    intro p a ha hφa
    rcases lt_or_ge p 0 with hp | hp
    · exact eq_zero_of_mem_bot ((cohomologyCdga A).piece_neg hp) ha
    · have hdeg : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
      have ha' : a ∈ A.isDG.cohomologyGrading (p.toNat : ℤ) := hdeg ▸ ha
      have h0 : cohomologyLinearMap e.hom p.toNat ⟨a, ha'⟩ = 0 := Subtype.ext hφa
      exact congrArg Subtype.val ((e.isQuasiIso p.toNat).1 (h0.trans (map_zero _).symm))
  have hsurj_piece : ∀ (p : ℤ) {b : B.isDG.Cohomology},
      b ∈ B.isDG.cohomologyGrading p →
        ∃ a ∈ A.isDG.cohomologyGrading p, φ a = b := by
    intro p b hb
    rcases lt_or_ge p 0 with hp | hp
    · rw [eq_zero_of_mem_bot ((cohomologyCdga B).piece_neg hp) hb]
      exact ⟨0, zero_mem _, map_zero _⟩
    · have hdeg : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
      have hb' : b ∈ B.isDG.cohomologyGrading (p.toNat : ℤ) := hdeg ▸ hb
      obtain ⟨⟨a, ha'⟩, hab⟩ := (e.isQuasiIso p.toNat).2 ⟨b, hb'⟩
      exact ⟨a, hdeg ▸ ha', congrArg Subtype.val hab⟩
  have hinj : Function.Injective φ.toAlgHom := fun x y hxy ↦ by
    classical
    have hz : φ (x - y) = 0 := by
      change φ.toAlgHom (x - y) = 0; rw [map_sub, sub_eq_zero.mpr hxy]
    suffices x - y = 0 from sub_eq_zero.mp this
    rw [← DirectSum.sum_support_decompose A.isDG.cohomologyGrading (x - y)] at hz ⊢
    rw [map_sum] at hz
    refine Finset.sum_eq_zero fun p hp ↦ hinj_piece (SetLike.coe_mem _) ?_
    have hproj : GradedRing.proj B.isDG.cohomologyGrading p
        (∑ q ∈ (DirectSum.decompose A.isDG.cohomologyGrading (x - y)).support,
          φ (DirectSum.decompose A.isDG.cohomologyGrading (x - y) q)) = 0 := by
      rw [hz, map_zero]
    rw [map_sum, Finset.sum_eq_single p] at hproj
    · have hmem_p : φ (DirectSum.decompose A.isDG.cohomologyGrading (x - y) p) ∈
          B.isDG.cohomologyGrading p := φ.map_mem (SetLike.coe_mem _)
      rwa [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hmem_p] at hproj
    · intro q _ hqp
      have hmem_q : φ (DirectSum.decompose A.isDG.cohomologyGrading (x - y) q) ∈
          B.isDG.cohomologyGrading q := φ.map_mem (SetLike.coe_mem _)
      rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne B.isDG.cohomologyGrading hmem_q (by omega)
    · intro hnot; exact absurd hp hnot
  have hsurj : Function.Surjective φ.toAlgHom := fun b ↦ by
    induction b using DirectSum.Decomposition.inductionOn B.isDG.cohomologyGrading with
    | zero => exact ⟨0, map_zero _⟩
    | @homogeneous p u =>
      obtain ⟨a, _, ha⟩ := hsurj_piece p u.2; exact ⟨a, ha⟩
    | add _ _ hx hy =>
      obtain ⟨a₁, rfl⟩ := hx; obtain ⟨a₂, rfl⟩ := hy
      exact ⟨a₁ + a₂, map_add _ a₁ a₂⟩
  let eqv := AlgEquiv.ofBijective φ.toAlgHom ⟨hinj, hsurj⟩
  let fDG : (cohomologyCdga A).Hom (cohomologyCdga B) :=
    { toGradedAlgHom := φ
      map_d' := fun _ ↦ (map_zero φ).symm }
  let gGraded : (cohomologyCdga B).piece →ₐᵍ[K] (cohomologyCdga A).piece :=
    { toAlgHom := eqv.symm.toAlgHom
      map_mem := fun {p b} hb ↦ by
        obtain ⟨a, ha, rfl⟩ := hsurj_piece p hb
        change eqv.symm (eqv a) ∈ A.isDG.cohomologyGrading p
        rw [eqv.symm_apply_apply]; exact ha }
  let gDG : (cohomologyCdga B).Hom (cohomologyCdga A) :=
    { toGradedAlgHom := gGraded
      map_d' := fun _ ↦ (map_zero gGraded).symm }
  have hgf : gDG.comp fDG = TauCeti.DGAlgHom.id (cohomologyCdga A).isDG :=
    TauCeti.DGAlgHom.ext fun a ↦ by
      rw [TauCeti.DGAlgHom.comp_apply, TauCeti.DGAlgHom.id_apply]
      exact eqv.symm_apply_apply a
  have hfg : fDG.comp gDG = TauCeti.DGAlgHom.id (cohomologyCdga B).isDG :=
    TauCeti.DGAlgHom.ext fun b ↦ by
      rw [TauCeti.DGAlgHom.comp_apply, TauCeti.DGAlgHom.id_apply]
      exact eqv.apply_symm_apply b
  { hom := gDG
    isQuasiIso := fun n ↦
      ⟨Function.LeftInverse.injective (g := cohomologyLinearMap fDG n) fun x ↦ by
          rw [← LinearMap.comp_apply, ← cohomologyLinearMap_comp, hfg, cohomologyLinearMap_id]
          rfl,
        Function.RightInverse.surjective (g := cohomologyLinearMap fDG n) fun y ↦ by
          rw [← LinearMap.comp_apply, ← cohomologyLinearMap_comp, hgf, cohomologyLinearMap_id]
          rfl⟩ }

/-- If an injective CDGA morphism `ι : B.Hom C` is surjective on cochain pieces in degrees `≤ n`,
then `cohomologyLinearMap ι n` is bijective. -/
theorem cohomologyLinearMap_bijective_of_surj_le {B C : CochainCDGA K} (ι : B.Hom C)
    (hinj : Function.Injective ι) (n : ℕ)
    (hsurj : ∀ ⦃q : ℤ⦄, q ≤ (n : ℤ) → ∀ w ∈ C.piece q, ∃ z ∈ B.piece q, ι z = w) :
    Function.Bijective (cohomologyLinearMap ι n) := by
  refine ⟨fun x y hxy ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨zx, hzx, hdzx, rfl⟩ := exists_rep_cohomology B x
    obtain ⟨zy, hzy, hdzy, rfl⟩ := exists_rep_cohomology B y
    have hmk := mkCohomologyClass_sub B hzx hzy hdzx hdzy
    have hmap0 : cohomologyLinearMap ι n
        (mkCohomologyClass B (zx - zy) (sub_mem hzx hzy) (by simp [hdzx, hdzy])) = 0 := by
      rw [hmk, (cohomologyLinearMap ι n).map_sub, sub_eq_zero.mpr hxy]
    rw [cohomologyLinearMap_mk] at hmap0
    obtain ⟨v, hv_mem, hv_eq⟩ := (mkCohomologyClass_eq_zero_iff C _ _).mp hmap0
    obtain ⟨u, hu_mem, rfl⟩ := hsurj (by omega : (n : ℤ) - 1 ≤ (n : ℤ)) v hv_mem
    have hdu : B.d u = zx - zy := hinj (by rw [← ι.map_d, hv_eq, map_sub])
    have h0 : mkCohomologyClass B (zx - zy) (sub_mem hzx hzy) (by simp [hdzx, hdzy]) = 0 :=
      (mkCohomologyClass_eq_zero_iff B _ _).mpr ⟨u, hu_mem, hdu⟩
    exact sub_eq_zero.mp (hmk.symm.trans h0)
  · obtain ⟨w, hw_mem, hdw, rfl⟩ := exists_rep_cohomology C c
    obtain ⟨z, hz_mem, rfl⟩ := hsurj le_rfl w hw_mem
    have hdz : B.d z = 0 := hinj (by rw [← ι.map_d, hdw, map_zero])
    exact ⟨mkCohomologyClass B z hz_mem hdz, by rw [cohomologyLinearMap_mk]⟩

end CochainAPI

/-! ### 2. Minimal Sullivan Algebras and Homogeneous Nilpotence Filtration -/

section SullivanDefs

variable {K : Type u} [CommRing K]

/-- Canonical `TauCeti.IsGradedCommutative` instance on `signedSymPiece G`. -/
instance instIsGradedCommutativeSignedSymPiece {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) :
    TauCeti.IsGradedCommutative (TauCeti.signedSymPiece G) where
  mul_comm_koszul _ _ _ _ ha hb := by
    rw [Int.negOnePow_def]; exact TauCeti.SignedSym.mul_eq_uzpow_smul_mul G ha hb

/-- Subalgebra of `SignedSym G` generated by a submodule `U ≤ V` of generators. -/
def signedSymSubalgebra {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (U : Submodule K V) :
    Subalgebra K (TauCeti.SignedSym G) :=
  Algebra.adjoin K ((TauCeti.SignedSym.generator G) '' (U : Set V))

/-- Ascending homogeneous Sullivan nilpotence filtration $V(0) = 0$, $V(n + 1) = \bigoplus_{p}
(V^p \cap \delta^{-1}(\Lambda(V(n))))$ of `(G, δ)` (Félix–Halperin–Thomas, GTM 205, §12). -/
def sullivanFiltration {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (δ : V →ₗ[K] TauCeti.SignedSym G) (n : ℕ) :
    Submodule K V :=
  match n with
  | 0 => ⊥
  | m + 1 => ⨆ p : ℤ,
      G.piece p ⊓ (signedSymSubalgebra G (sullivanFiltration G δ m)).toSubmodule.comap δ

@[simp, grind =]
theorem sullivanFiltration_zero {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (δ : V →ₗ[K] TauCeti.SignedSym G) :
    sullivanFiltration G δ 0 = ⊥ := rfl

theorem mem_sullivanFiltration_succ_of_mem_piece {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (δ : V →ₗ[K] TauCeti.SignedSym G)
    {n : ℕ} {p : ℤ} {v : V} (hv : v ∈ G.piece p)
    (hδ : δ v ∈ signedSymSubalgebra G (sullivanFiltration G δ n)) :
    v ∈ sullivanFiltration G δ (n + 1) :=
  Submodule.mem_iSup_of_mem p ⟨hv, hδ⟩

/-- `(G, δ)` satisfies the Sullivan nilpotence condition when `(⨆ n, V(n)) = ⊤`. -/
def IsSullivanNilpotent {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (δ : V →ₗ[K] TauCeti.SignedSym G) : Prop :=
  (⨆ n : ℕ, sullivanFiltration G δ n) = ⊤

@[simp, grind =]
theorem isSullivanNilpotent_iff {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (δ : V →ₗ[K] TauCeti.SignedSym G) :
    IsSullivanNilpotent G δ ↔ (⨆ n : ℕ, sullivanFiltration G δ n) = ⊤ := Iff.rfl

private def cutoffLinearMap {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (m : ℤ) : V →ₗ[K] V :=
  (DirectSum.toModule K ℤ V fun q ↦ if q ≤ m then (G.piece q).subtype else 0).comp
    (DirectSum.decomposeLinearEquiv G.piece).toLinearMap

private theorem cutoffLinearMap_of_mem {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (m q : ℤ) {x : V} (hx : x ∈ G.piece q) :
    cutoffLinearMap G m x = if q ≤ m then x else 0 := by
  change DirectSum.toModule K ℤ V _ (DirectSum.decompose G.piece x) = _
  rw [DirectSum.decompose_of_mem G.piece hx, ← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
  split_ifs <;> rfl

private theorem isHomogeneous_cutoffLinearMap {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (m : ℤ) :
    TauCeti.LinearMap.IsHomogeneous (cutoffLinearMap G m) G.piece G.piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun q _ hx ↦ by
    rw [cutoffLinearMap_of_mem G m q hx, add_zero]; split_ifs; exacts [hx, zero_mem _]

private theorem cutoffLinearMap_mem_of_le {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (m : ℤ) (U : Submodule K V)
    (hU : ∀ ⦃q : ℤ⦄, q ≤ m → G.piece q ≤ U) (x : V) :
    cutoffLinearMap G m x ∈ U := by
  induction x using DirectSum.Decomposition.inductionOn G.piece with
  | zero => simp
  | @homogeneous q z =>
    rw [cutoffLinearMap_of_mem G m q z.2]; split_ifs with hqm; exacts [hU hqm z.2, zero_mem U]
  | add _ _ hu hv => rw [map_add]; exact add_mem hu hv

/-- Every zero differential is Sullivan nilpotent at stage `1`. -/
theorem isSullivanNilpotent_zero {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) :
    IsSullivanNilpotent G (0 : V →ₗ[K] TauCeti.SignedSym G) := by
  suffices ∀ v : V, v ∈ sullivanFiltration G 0 1 by
    rw [isSullivanNilpotent_iff, eq_top_iff]; exact fun v _ ↦ Submodule.mem_iSup_of_mem 1 (this v)
  intro v; induction v using DirectSum.Decomposition.inductionOn G.piece with
  | zero => exact zero_mem _
  | @homogeneous _ x => exact mem_sullivanFiltration_succ_of_mem_piece G 0 x.2 (by simp)
  | add _ _ hx hy => exact add_mem hx hy

/-- Every two-stage differential `twoStageDifferential G_ev G_odd δ_odd` is Sullivan nilpotent. -/
theorem isSullivanNilpotent_twoStageDifferential {V_ev V_odd : Type u}
    [AddCommGroup V_ev] [Module K V_ev] [AddCommGroup V_odd] [Module K V_odd]
    (G_ev : TauCeti.InternalGrading K V_ev ℤ) (G_odd : TauCeti.InternalGrading K V_odd ℤ)
    (δ_odd : V_odd →ₗ[K] TauCeti.SignedSym G_ev) :
    IsSullivanNilpotent (G_ev.prod G_odd)
      (TauCeti.SignedSym.twoStageDifferential G_ev G_odd δ_odd) := by
  let G := G_ev.prod G_odd
  let δ := TauCeti.SignedSym.twoStageDifferential G_ev G_odd δ_odd
  have hx1 : ∀ x : V_ev, (x, (0 : V_odd)) ∈ sullivanFiltration G δ 1 := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn G_ev.piece with
    | zero => exact zero_mem _
    | @homogeneous p u =>
      have hmem : ((u : V_ev), (0 : V_odd)) ∈ G.piece p := by
        rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]; exact ⟨u.2, zero_mem _⟩
      have h0 : δ (u, 0) = 0 := by simp [δ]
      exact mem_sullivanFiltration_succ_of_mem_piece G δ hmem (by rw [h0]; exact zero_mem _)
    | add _ _ hu hv => simpa [Prod.mk_add_mk] using add_mem hu hv
  have hinl : ∀ a : TauCeti.SignedSym G_ev,
      TauCeti.SignedSym.inl G_ev G_odd a ∈ signedSymSubalgebra G (sullivanFiltration G δ 1) := by
    intro a
    let S1 := signedSymSubalgebra G (sullivanFiltration G δ 1)
    change (TauCeti.SignedSym.inl G_ev G_odd).toAlgHom a ∈ S1
    refine TauCeti.SignedSym.induction G_ev (fun r ↦ ?_) (fun u ↦ ?_)
      (fun _ _ hu hv ↦ by rw [map_mul]; exact mul_mem hu hv)
      (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv) a
    · rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      exact Subalgebra.smul_mem S1 (one_mem S1) r
    · change TauCeti.SignedSym.inl G_ev G_odd (TauCeti.SignedSym.generator G_ev u) ∈ S1
      rw [TauCeti.SignedSym.inl_generator]; exact Algebra.subset_adjoin ⟨(u, 0), hx1 u, rfl⟩
  suffices ∀ z : V_ev × V_odd, z ∈ sullivanFiltration G δ 2 by
    rw [isSullivanNilpotent_iff, eq_top_iff]; exact fun z _ ↦ Submodule.mem_iSup_of_mem 2 (this z)
  intro z; induction z using DirectSum.Decomposition.inductionOn G.piece with
  | zero => exact zero_mem _
  | @homogeneous _ w =>
    exact mem_sullivanFiltration_succ_of_mem_piece G δ w.2 (hinl (δ_odd (w : V_ev × V_odd).2))
  | add _ _ hu hv => exact add_mem hu hv

/-- If `G` is concentrated in positive degrees and `f : V →ₗ[K] V` is homogeneous of degree `0`
fixing pieces `≤ m`, then `gradedMap G G f hf` fixes `signedSymPiece G r` for `r ≤ m`. -/
theorem gradedMap_eq_self_of_le {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (hpos : ∀ ⦃p : ℤ⦄, p ≤ 0 → G.piece p = ⊥)
    {f : V →ₗ[K] V} (hf : TauCeti.LinearMap.IsHomogeneous f G.piece G.piece 0) (m : ℤ)
    (hfix : ∀ ⦃q : ℤ⦄, q ≤ m → ∀ x ∈ G.piece q, f x = x) {r : ℤ} (hr : r ≤ m)
    {a : TauCeti.SignedSym G} (ha : a ∈ TauCeti.signedSymPiece G r) :
    TauCeti.SignedSym.gradedMap G G f hf a = a := by
  have hpos' : ∀ p ≤ 0, G.piece p = ⊥ := fun _ hp ↦ hpos hp
  refine (TauCeti.SignedSym.homogeneous_induction G
    (P := fun p b ↦ b ∈ TauCeti.signedSymPiece G p ∧
      (p ≤ m → TauCeti.SignedSym.gradedMap G G f hf b = b))
    ⟨SetLike.GradedOne.one_mem, fun _ ↦ map_one _⟩
    (fun _ x hx ↦ ⟨TauCeti.generator_mem_signedSymPiece G hx, fun hpm ↦ by
      simp [TauCeti.SignedSym.map_generator, hfix hpm x hx]⟩)
    (fun p q u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, fun hpq ↦ by
      rcases lt_or_ge p 0 with hp0 | hp0
      · rw [eq_zero_of_mem_bot
          (TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg hpos' hp0) hu.1, zero_mul, map_zero]
      · rcases lt_or_ge q 0 with hq0 | hq0
        · rw [eq_zero_of_mem_bot
            (TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg hpos' hq0) hv.1, mul_zero, map_zero]
        · rw [map_mul, hu.2 (by omega), hv.2 (by omega)]⟩)
    (fun _ ↦ ⟨zero_mem _, fun _ ↦ map_zero _⟩)
    (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, fun hp ↦ by rw [map_add, hu.2 hp, hv.2 hp]⟩)
    (fun _ c _ hu ↦ ⟨Submodule.smul_mem _ c hu.1, fun hp ↦ by rw [map_smul, hu.2 hp]⟩)
    ha).2 hr

/-- When `G` has no generators in degrees `≤ 1`, `signedSymPiece G 1 = ⊥`. -/
theorem signedSymPiece_one_eq_bot_of_le_one {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (h1 : ∀ ⦃p : ℤ⦄, p ≤ 1 → G.piece p = ⊥) :
    TauCeti.signedSymPiece G 1 = ⊥ := by
  have hpos' : ∀ p ≤ 0, G.piece p = ⊥ := fun _ hp ↦ h1 (by omega)
  rw [Submodule.eq_bot_iff]; intro a ha
  refine (TauCeti.SignedSym.homogeneous_induction G
    (P := fun p b ↦ b ∈ TauCeti.signedSymPiece G p ∧ (p = 1 → b = 0))
    ⟨SetLike.GradedOne.one_mem, by omega⟩
    (fun p x hx ↦ ⟨TauCeti.generator_mem_signedSymPiece G hx, fun hp1 ↦ by
      rw [eq_zero_of_mem_bot (h1 (by omega : p ≤ 1)) hx, map_zero]⟩)
    (fun p q u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, fun hpq ↦ by
      rcases lt_or_ge p 0 with hp0 | hp0
      · rw [eq_zero_of_mem_bot
          (TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg hpos' hp0) hu.1, zero_mul]
      · rcases lt_or_ge q 0 with hq0 | hq0
        · rw [eq_zero_of_mem_bot
            (TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg hpos' hq0) hv.1, mul_zero]
        · rcases eq_or_ne p 0 with rfl | _
          · rw [hv.2 (by omega), mul_zero]
          · rw [hu.2 (by omega), zero_mul]⟩)
    (fun _ ↦ ⟨zero_mem _, fun _ ↦ rfl⟩)
    (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, fun hp ↦ by rw [hu.2 hp, hv.2 hp, add_zero]⟩)
    (fun _ c _ hu ↦ ⟨Submodule.smul_mem _ c hu.1, fun hp ↦ by rw [hu.2 hp, smul_zero]⟩)
    ha).2 rfl

/-- When `G.piece p = ⊥` for `p ≤ 1` and `f : V →ₗ[K] V` is homogeneous of degree `0` fixing pieces
`≤ m`, for every `r ≤ m + 2` and `w ∈ signedSymPiece G r` the difference `w - gradedMap f w` equals
`generator G (linearRetract G w - f (linearRetract G w))`. -/
theorem sub_gradedMap_eq_generator_linearRetract {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (h1 : ∀ ⦃p : ℤ⦄, p ≤ 1 → G.piece p = ⊥)
    {f : V →ₗ[K] V} (hf : TauCeti.LinearMap.IsHomogeneous f G.piece G.piece 0) (m : ℤ)
    (hfix : ∀ ⦃q : ℤ⦄, q ≤ m → ∀ x ∈ G.piece q, f x = x) {r : ℤ} (hr : r ≤ m + 2)
    {w : TauCeti.SignedSym G} (hw : w ∈ TauCeti.signedSymPiece G r) :
    w - TauCeti.SignedSym.gradedMap G G f hf w =
      TauCeti.SignedSym.generator G
        (TauCeti.SignedSym.linearRetract G w - f (TauCeti.SignedSym.linearRetract G w)) := by
  have hpos : ∀ ⦃p : ℤ⦄, p ≤ 0 → G.piece p = ⊥ := fun _ hp ↦ h1 (by omega)
  have hpos' : ∀ p ≤ 0, G.piece p = ⊥ := fun _ hp ↦ h1 (by omega)
  have hpiece1 := signedSymPiece_one_eq_bot_of_le_one G h1
  have hlen1 : w - TauCeti.SignedSym.gradedMap G G f hf w ∈ TauCeti.SignedSym.lengthPiece G 1 :=
    (TauCeti.SignedSym.homogeneous_induction G
      (P := fun p b ↦ b ∈ TauCeti.signedSymPiece G p ∧
        (p ≤ m + 2 →
          b - TauCeti.SignedSym.gradedMap G G f hf b ∈ TauCeti.SignedSym.lengthPiece G 1))
      ⟨SetLike.GradedOne.one_mem, fun _ ↦ by rw [map_one, sub_self]; exact zero_mem _⟩
      (fun _ y hy ↦ ⟨TauCeti.generator_mem_signedSymPiece G hy, fun _ ↦ by
        have hgen : TauCeti.SignedSym.generator G y -
            TauCeti.SignedSym.gradedMap G G f hf (TauCeti.SignedSym.generator G y) =
            TauCeti.SignedSym.generator G (y - f y) := by
          simp [TauCeti.SignedSym.map_generator, map_sub]
        rw [hgen]; exact TauCeti.SignedSym.generator_mem_lengthPiece G _⟩)
      (fun p s u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, fun hps ↦ by
        rcases lt_or_ge p 0 with hp0 | hp0
        · rw [eq_zero_of_mem_bot
            (TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg hpos' hp0) hu.1,
            zero_mul, map_zero, sub_self]; exact zero_mem _
        · rcases lt_or_ge s 0 with hs0 | hs0
          · rw [eq_zero_of_mem_bot
              (TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg hpos' hs0) hv.1,
              mul_zero, map_zero, sub_self]; exact zero_mem _
          · rcases eq_or_ne p 1 with rfl | hp1
            · rw [eq_zero_of_mem_bot hpiece1 hu.1, zero_mul, map_zero, sub_self]; exact zero_mem _
            · rcases eq_or_ne s 1 with rfl | hs1
              · rw [eq_zero_of_mem_bot hpiece1 hv.1, mul_zero, map_zero, sub_self]; exact zero_mem _
              · rcases eq_or_ne p 0 with rfl | hp0'
                · obtain ⟨c, rfl⟩ := Submodule.mem_one.mp
                    (TauCeti.SignedSym.signedSymPiece_zero_eq_one hpos' ▸ hu.1)
                  rw [← Algebra.smul_def, map_smul, ← smul_sub]
                  exact Submodule.smul_mem _ c (hv.2 (by omega))
                · rcases eq_or_ne s 0 with rfl | hs0'
                  · obtain ⟨c, rfl⟩ := Submodule.mem_one.mp
                      (TauCeti.SignedSym.signedSymPiece_zero_eq_one hpos' ▸ hv.1)
                    rw [← Algebra.commutes c u, ← Algebra.smul_def, map_smul, ← smul_sub]
                    exact Submodule.smul_mem _ c (hu.2 (by omega))
                  · rw [map_mul, gradedMap_eq_self_of_le G hpos hf m hfix (by omega) hu.1,
                      gradedMap_eq_self_of_le G hpos hf m hfix (by omega) hv.1, sub_self]
                    exact zero_mem _⟩)
      (fun _ ↦ ⟨zero_mem _, fun _ ↦ by rw [map_zero, sub_self]; exact zero_mem _⟩)
      (fun _ b₁ b₂ h₁ h₂ ↦ ⟨add_mem h₁.1 h₂.1, fun hp ↦ by
        have heq : b₁ + b₂ - TauCeti.SignedSym.gradedMap G G f hf (b₁ + b₂) =
            (b₁ - TauCeti.SignedSym.gradedMap G G f hf b₁) +
              (b₂ - TauCeti.SignedSym.gradedMap G G f hf b₂) := by rw [map_add]; abel
        rw [heq]; exact add_mem (h₁.2 hp) (h₂.2 hp)⟩)
      (fun _ c b hb ↦ ⟨Submodule.smul_mem _ c hb.1, fun hp ↦ by
        rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ c (hb.2 hp)⟩)
      hw).2 hr
  rw [← TauCeti.SignedSym.generator_linearRetract_of_mem_lengthPiece_one G hlen1, map_sub,
    TauCeti.SignedSym.gradedMap_apply, TauCeti.SignedSym.linearRetract_map]

/-- Whenever `G` has no generators in degrees `≤ 1` and `δ` is homogeneous of degree `+1` and
minimal (`δ(V) ⊆ Λ^{≥ 2} V`), `(G, δ)` is automatically Sullivan nilpotent (`V^{≤ m} ≤ V(m)`). -/
theorem isSullivanNilpotent_of_piece_le_one_eq_bot {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (h1 : ∀ ⦃p : ℤ⦄, p ≤ 1 → G.piece p = ⊥)
    {δ : V →ₗ[K] TauCeti.SignedSym G}
    (hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1)
    (hmin : TauCeti.SignedSym.IsMinimalDifferential G δ) :
    IsSullivanNilpotent G δ := by
  have hpos : ∀ ⦃p : ℤ⦄, p ≤ 0 → G.piece p = ⊥ := fun _ hp ↦ h1 (by omega)
  have hmin_lr := (TauCeti.SignedSym.isMinimalDifferential_iff_linearRetract G δ).mp hmin
  have hstage : ∀ (m : ℕ) ⦃q : ℤ⦄, q ≤ (m : ℤ) → G.piece q ≤ sullivanFiltration G δ m := by
    intro m; induction m with
    | zero => intro q hq; rw [hpos hq]; exact bot_le
    | succ m ih =>
      intro q hq x hx
      have hfix : ∀ ⦃s : ℤ⦄, s ≤ (m : ℤ) → ∀ y ∈ G.piece s, cutoffLinearMap G m y = y := by
        intro s hs y hy; rw [cutoffLinearMap_of_mem G m s hy]; split_ifs; rfl
      have hsub := sub_gradedMap_eq_generator_linearRetract G h1
        (isHomogeneous_cutoffLinearMap G m) m hfix (by omega : q + 1 ≤ (m : ℤ) + 2) (hδ.map_mem hx)
      rw [(hmin_lr x).2, map_zero, sub_self, map_zero] at hsub
      let Sm := signedSymSubalgebra G (sullivanFiltration G δ m)
      have hψ_mem : ∀ b : TauCeti.SignedSym G,
          TauCeti.SignedSym.gradedMap G G (cutoffLinearMap G m)
            (isHomogeneous_cutoffLinearMap G m) b ∈ Sm := fun b ↦ by
        refine TauCeti.SignedSym.induction G (fun c ↦ ?_) (fun y ↦ ?_)
          (fun _ _ hu hv ↦ by rw [map_mul]; exact mul_mem hu hv)
          (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv) b
        · rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
          exact Subalgebra.smul_mem Sm (one_mem Sm) c
        · rw [TauCeti.SignedSym.gradedMap_apply, TauCeti.SignedSym.map_generator]
          exact Algebra.subset_adjoin ⟨cutoffLinearMap G m y,
            cutoffLinearMap_mem_of_le G m (sullivanFiltration G δ m) ih y, rfl⟩
      refine mem_sullivanFiltration_succ_of_mem_piece G δ hx ?_
      rw [sub_eq_zero.mp hsub]; exact hψ_mem (δ x)
  suffices ∀ v : V, v ∈ ⨆ n : ℕ, sullivanFiltration G δ n by
    rw [isSullivanNilpotent_iff, eq_top_iff]; exact fun v _ ↦ this v
  intro v; induction v using DirectSum.Decomposition.inductionOn G.piece with
  | zero => exact zero_mem _
  | @homogeneous p x =>
    rcases le_or_gt p 0 with hp0 | hp0
    · rw [eq_zero_of_mem_bot (hpos hp0) x.2]; exact zero_mem _
    · exact Submodule.mem_iSup_of_mem p.toNat (hstage p.toNat (by omega) x.2)
  | add _ _ hu hw => exact add_mem hu hw

variable (K) in
/-- A **minimal Sullivan algebra** $(\Lambda V, d)$ over `K`: a free graded-commutative algebra
`TauCeti.SignedSym grading` on a positively graded `K`-module `Gen` equipped with a degree-`+1`
derivation `liftDerivation δ` satisfying $d^2 = 0$, $\delta(V) \subseteq \Lambda^{\ge 2} V$, and
homogeneous Sullivan nilpotence $\bigcup_n V(n) = V$. -/
structure MinimalSullivanAlgebra : Type (u + 1) where
  /-- Underlying `K`-module of generators $V$. -/
  Gen : Type u
  /-- Additive group structure on `Gen`. -/
  [instAddCommGroup : AddCommGroup Gen]
  /-- `K`-module structure on `Gen`. -/
  [instModule : Module K Gen]
  /-- Positive `ℤ`-grading on `Gen`. -/
  grading : TauCeti.InternalGrading K Gen ℤ
  /-- Vanishing of generator pieces in nonpositive degrees (`p ≤ 0 → grading.piece p = ⊥`). -/
  piece_nonpos : ∀ ⦃p : ℤ⦄, p ≤ 0 → grading.piece p = ⊥
  /-- Generator differential assignment $\delta : V \to \Lambda V$. -/
  δ : Gen →ₗ[K] TauCeti.SignedSym grading
  /-- Homogeneity of `δ` of cohomological degree `+1`. -/
  isHomogeneous_δ :
    TauCeti.LinearMap.IsHomogeneous δ grading.piece (TauCeti.signedSymPiece grading) 1
  /-- Differential graded algebra structure ($d^2 = 0$) on `SignedSym grading`. -/
  isDG : TauCeti.IsDGAlgebra (TauCeti.signedSymPiece grading)
    (TauCeti.SignedSym.liftDerivation δ isHomogeneous_δ (uzpow_one (-1)))
  /-- Decomposability / minimality ($\delta(V) \subseteq \Lambda^{\ge 2} V$). -/
  isMinimal : TauCeti.SignedSym.IsMinimalDifferential grading δ
  /-- Homogeneous Sullivan nilpotence ($\bigcup_n V(n) = V$). -/
  isNilpotent : IsSullivanNilpotent grading δ

attribute [instance] MinimalSullivanAlgebra.instAddCommGroup MinimalSullivanAlgebra.instModule

/-- Underlying `CochainCDGA K` of a `MinimalSullivanAlgebra K`. -/
abbrev MinimalSullivanAlgebra.toCDGA (M : MinimalSullivanAlgebra K) : CochainCDGA K where
  Carrier := TauCeti.SignedSym M.grading
  piece := TauCeti.signedSymPiece M.grading
  d := TauCeti.SignedSym.liftDerivation M.δ M.isHomogeneous_δ (uzpow_one (-1))
  isCommDG := ⟨M.isDG, instIsGradedCommutativeSignedSymPiece M.grading⟩
  piece_neg _ hp :=
    TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg (fun _ hp0 ↦ M.piece_nonpos hp0) hp

/-- Every `MinimalSullivanAlgebra K` has unit zeroth cohomology $H^0(\Lambda V, d) \cong K$. -/
theorem MinimalSullivanAlgebra.isUnitCohomologyZero (M : MinimalSullivanAlgebra K) :
    IsUnitCohomologyZero M.toCDGA := by
  refine ⟨fun r s h ↦ ?_, fun c ↦ ?_⟩
  · have h0 : mkCohomologyClass M.toCDGA (n := 0) (algebraMap K M.toCDGA.Carrier (r - s))
        (SetLike.algebraMap_mem_graded M.toCDGA.piece (r - s))
        (M.toCDGA.isDG.map_algebraMap (r - s)) = 0 := by
      have hr : unitCohomologyZero M.toCDGA (r - s) = 0 := by
        rw [(unitCohomologyZero M.toCDGA).map_sub, sub_eq_zero.mpr h]
      exact hr
    obtain ⟨u, hu_mem, hu_eq⟩ := (mkCohomologyClass_eq_zero_iff M.toCDGA _ _).mp h0
    have hu0 : u = 0 := eq_zero_of_mem_bot (M.toCDGA.piece_neg (by omega : (0 : ℤ) - 1 < 0)) hu_mem
    rw [hu0, map_zero] at hu_eq
    change (0 : TauCeti.SignedSym M.grading) =
      algebraMap K (TauCeti.SignedSym M.grading) (r - s) at hu_eq
    have haug := congrArg (TauCeti.SignedSym.augmentation M.grading).toLinearMap hu_eq.symm
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_zero] at haug
    have h1 : (TauCeti.SignedSym.augmentation M.grading).toLinearMap 1 = (1 : K) :=
      map_one (TauCeti.SignedSym.augmentation M.grading)
    rw [h1, smul_eq_mul, mul_one] at haug
    exact sub_eq_zero.mp haug
  · obtain ⟨z, hz, hdz, rfl⟩ := exists_rep_cohomology M.toCDGA c
    have hz' : z ∈ (1 : Submodule K (TauCeti.SignedSym M.grading)) := by
      change z ∈ TauCeti.signedSymPiece M.grading 0 at hz
      rwa [TauCeti.SignedSym.signedSymPiece_zero_eq_one (fun _ hp0 ↦ M.piece_nonpos hp0)] at hz
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp hz'
    refine ⟨r, ?_⟩
    dsimp only [unitCohomologyZero, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1

/-- A **minimal Sullivan model** of a cochain CDGA `A`, given by a minimal Sullivan algebra
`M : MinimalSullivanAlgebra K` together with a quasi-isomorphism `QuasiIso M.toCDGA A`. -/
abbrev SullivanModel (A : CochainCDGA K) : Type (u + 1) :=
  Σ M : MinimalSullivanAlgebra K, QuasiIso M.toCDGA A

/-- A cochain CDGA `A` is **formal** if it admits a minimal Sullivan model `M` that is also
quasi-isomorphic to `(H^*(A), 0)`. -/
def IsFormalCdga (A : CochainCDGA K) : Prop :=
  ∃ M : MinimalSullivanAlgebra K,
    Nonempty (QuasiIso M.toCDGA A) ∧ Nonempty (QuasiIso M.toCDGA (cohomologyCdga A))

@[simp, grind =]
theorem isFormalCdga_iff (A : CochainCDGA K) :
    IsFormalCdga A ↔ ∃ M : MinimalSullivanAlgebra K,
      Nonempty (QuasiIso M.toCDGA A) ∧ Nonempty (QuasiIso M.toCDGA (cohomologyCdga A)) := Iff.rfl

/-- Any graded algebra map `φ : signedSymPiece G →ₐᵍ[K] B.piece` into a `CochainCDGA K` intertwines
`liftDerivation δ` with `B.d` when `B.d (φ (generator G x)) = φ (δ x)` for all `x : V`. -/
theorem d_comp_gradedAlgHom {V : Type u} [AddCommGroup V] [Module K V]
    {G : TauCeti.InternalGrading K V ℤ} {δ : V →ₗ[K] TauCeti.SignedSym G}
    (hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1)
    (B : CochainCDGA K) (φ : TauCeti.signedSymPiece G →ₐᵍ[K] B.piece)
    (hgen : ∀ x : V, B.d (φ (TauCeti.SignedSym.generator G x)) = φ (δ x))
    (a : TauCeti.SignedSym G) :
    B.d (φ a) = φ (TauCeti.SignedSym.liftDerivation δ hδ (uzpow_one (-1)) a) := by
  induction a using DirectSum.Decomposition.inductionOn (TauCeti.signedSymPiece G) with
  | zero => simp
  | @homogeneous _ b =>
    refine (TauCeti.SignedSym.homogeneous_induction G
      (P := fun q c ↦ c ∈ TauCeti.signedSymPiece G q ∧
        B.d (φ c) = φ (TauCeti.SignedSym.liftDerivation δ hδ (uzpow_one (-1)) c))
      ⟨SetLike.GradedOne.one_mem, by
        rw [map_one, TauCeti.SignedSym.liftDerivation_one, map_zero]
        simpa using B.isDG.map_algebraMap 1⟩
      (fun _ x hx ↦ ⟨TauCeti.generator_mem_signedSymPiece G hx, by
        rw [TauCeti.SignedSym.liftDerivation_generator, hgen x]⟩)
      (fun q _ u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, by
        have hφu : φ u ∈ B.piece q := φ.map_mem hu.1
        rw [map_mul, B.isDG.leibniz hφu,
          TauCeti.SignedSym.liftDerivation_mul hδ (uzpow_one (-1)) hu.1, map_add, map_mul,
          ← Int.negOnePow_def, Units.smul_def, Units.smul_def, map_zsmul, map_mul, hu.2, hv.2]⟩)
      (fun _ ↦ ⟨zero_mem _, by simp⟩)
      (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, by simp [map_add, hu.2, hv.2]⟩)
      (fun _ r _ hu ↦ ⟨Submodule.smul_mem _ r hu.1, by simp [map_smul, hu.2]⟩)
      b.2).2
  | add _ _ hx hy => simp [map_add, hx, hy]

/-- Universal graded algebra homomorphism `SignedSym G → A` into any `CochainCDGA K`. -/
def cdgaGradedLift {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (A : CochainCDGA K) (f : V →ₗ[K] A.Carrier)
    (hf : TauCeti.LinearMap.IsHomogeneous f G.piece A.piece 0) :
    TauCeti.signedSymPiece G →ₐᵍ[K] A.piece :=
  TauCeti.SignedSym.gradedLift G A.piece f
    (fun p q x y hx hy ↦ by
      have hfx : f x ∈ A.piece p := by simpa using hf.map_mem hx
      have hfy : f y ∈ A.piece q := by simpa using hf.map_mem hy
      exact A.isCommDG.2.mul_comm_koszul_uzpow hfx hfy)
    hf

@[simp]
theorem cdgaGradedLift_generator {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (A : CochainCDGA K) (f : V →ₗ[K] A.Carrier)
    (hf : TauCeti.LinearMap.IsHomogeneous f G.piece A.piece 0) (v : V) :
    cdgaGradedLift G A f hf (TauCeti.SignedSym.generator G v) = f v :=
  TauCeti.SignedSym.gradedLift_generator G A.piece f _ hf v

/-- Universal DG algebra homomorphism from `(SignedSym G, liftDerivation δ)` into a
`CochainCDGA K`. -/
def cdgaDGLift {V : Type u} [AddCommGroup V] [Module K V]
    {G : TauCeti.InternalGrading K V ℤ} {δ : V →ₗ[K] TauCeti.SignedSym G}
    {hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1}
    (hDG : TauCeti.IsDGAlgebra (TauCeti.signedSymPiece G)
      (TauCeti.SignedSym.liftDerivation δ hδ (uzpow_one (-1))))
    (A : CochainCDGA K) (f : V →ₗ[K] A.Carrier)
    (hf : TauCeti.LinearMap.IsHomogeneous f G.piece A.piece 0)
    (hcomm : ∀ v : V, A.d (f v) = cdgaGradedLift G A f hf (δ v)) :
    TauCeti.DGAlgHom hDG A.isDG where
  toGradedAlgHom := cdgaGradedLift G A f hf
  map_d' := d_comp_gradedAlgHom hδ A (cdgaGradedLift G A f hf)
    fun x ↦ by rw [cdgaGradedLift_generator, hcomm x]

/-- On a positively graded module `G`, `linearRetract G` maps `signedSymPiece G p` into
`G.piece p`. -/
theorem linearRetract_mem_piece {V : Type u} [AddCommGroup V] [Module K V]
    (G : TauCeti.InternalGrading K V ℤ) (hpos : ∀ ⦃p : ℤ⦄, p ≤ 0 → G.piece p = ⊥)
    {p : ℤ} {a : TauCeti.SignedSym G} (ha : a ∈ TauCeti.signedSymPiece G p) :
    TauCeti.SignedSym.linearRetract G a ∈ G.piece p := by
  have hpos' : ∀ q ≤ 0, G.piece q = ⊥ := fun _ hq ↦ hpos hq
  refine (TauCeti.SignedSym.homogeneous_induction G
    (P := fun q b ↦ b ∈ TauCeti.signedSymPiece G q ∧
      TauCeti.SignedSym.linearRetract G b ∈ G.piece q)
    ⟨SetLike.GradedOne.one_mem, by simp⟩
    (fun _ x hx ↦ ⟨TauCeti.generator_mem_signedSymPiece G hx, by simpa using hx⟩)
    (fun q s u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, by
      rw [TauCeti.SignedSym.linearRetract_mul]
      rcases le_or_gt q 0 with hq0 | hq0
      · rcases lt_or_eq_of_le hq0 with hqneg | rfl
        · simp [eq_zero_of_mem_bot
            (TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg hpos' hqneg) hu.1]
        · rw [zero_add, eq_zero_of_mem_bot (hpos le_rfl) hu.2, smul_zero, add_zero]
          exact Submodule.smul_mem _ _ hv.2
      · rw [TauCeti.SignedSym.augmentation_eq_zero_of_mem_signedSymPiece_pos hq0 hu.1,
          zero_smul, zero_add]
        rcases le_or_gt s 0 with hs0 | hs0
        · rcases lt_or_eq_of_le hs0 with hsneg | rfl
          · simp [eq_zero_of_mem_bot
              (TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg hpos' hsneg) hv.1]
          · rw [add_zero]; exact Submodule.smul_mem _ _ hu.2
        · rw [TauCeti.SignedSym.augmentation_eq_zero_of_mem_signedSymPiece_pos hs0 hv.1, zero_smul]
          exact zero_mem _⟩)
    (fun _ ↦ ⟨zero_mem _, by simp⟩)
    (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, by rw [map_add]; exact add_mem hu.2 hv.2⟩)
    (fun _ r _ hu ↦ ⟨Submodule.smul_mem _ r hu.1, by
      rw [map_smul]; exact Submodule.smul_mem _ r hu.2⟩)
    ha).2

end SullivanDefs

/-! ### 3. Sharpness of Homogeneous Nilpotence in Degree One ($\mathfrak{so}(3)$) -/

section NilpotenceSharpness

private abbrev soThreeGrading (K : Type u) [CommRing K] :
    TauCeti.InternalGrading K (Fin 3 →₀ K) ℤ :=
  TauCeti.InternalGrading.finsupp K (fun _ : Fin 3 ↦ (1 : ℤ))

private abbrev soThreeGen (K : Type u) [CommRing K] (i : Fin 3) :
    TauCeti.SignedSym (soThreeGrading K) :=
  TauCeti.SignedSym.generator (soThreeGrading K) (Finsupp.single i 1)

private abbrev soThreeDiff (K : Type u) [CommRing K] :
    (Fin 3 →₀ K) →ₗ[K] TauCeti.SignedSym (soThreeGrading K) :=
  Finsupp.linearCombination K
    ![soThreeGen K 1 * soThreeGen K 2, soThreeGen K 2 * soThreeGen K 0,
      soThreeGen K 0 * soThreeGen K 1]

private abbrev extEnd₁ (K : Type u) [CommRing K] : Module.End K (Bool × Bool → K) where
  toFun f p := if p.1 then f (false, p.2) else 0
  map_add' _ _ := by ext ⟨b₁, _⟩; cases b₁ <;> simp
  map_smul' _ _ := by ext ⟨b₁, _⟩; cases b₁ <;> simp

private abbrev extEnd₂ (K : Type u) [CommRing K] : Module.End K (Bool × Bool → K) where
  toFun f p := if p.2 then (if p.1 then -f (p.1, false) else f (p.1, false)) else 0
  map_add' _ _ := by ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [neg_add_rev, add_comm]
  map_smul' _ _ := by ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp

/-- Sharpness of the degree-`1` hypothesis in `isSullivanNilpotent_of_piece_le_one_eq_bot`: on three
generators $x, y, z$ in degree $1$ with $dx = yz, dy = zx, dz = xy$ (the Chevalley–Eilenberg algebra
of $\mathfrak{so}(3, K)$), the differential satisfies $d^2 = 0$ and `IsMinimalDifferential`, yet its
Sullivan nilpotence filtration vanishes identically ($V(n) = 0$ for all $n$). -/
theorem soThree_minimal_not_sullivanNilpotent (K : Type u) [Field K] [CharZero K] :
    ∃ (G : TauCeti.InternalGrading K (Fin 3 →₀ K) ℤ)
      (δ : (Fin 3 →₀ K) →ₗ[K] TauCeti.SignedSym G)
      (hδ : TauCeti.LinearMap.IsHomogeneous δ G.piece (TauCeti.signedSymPiece G) 1),
      (∀ ⦃p : ℤ⦄, p ≤ 0 → G.piece p = ⊥) ∧
      TauCeti.IsDGAlgebra (TauCeti.signedSymPiece G)
        (TauCeti.SignedSym.liftDerivation δ hδ (uzpow_one (-1))) ∧
      TauCeti.SignedSym.IsMinimalDifferential G δ ∧
      ¬ IsSullivanNilpotent G δ := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let G := soThreeGrading K
  have he_mem : ∀ i : Fin 3, soThreeGen K i ∈ TauCeti.signedSymPiece G 1 := fun i ↦
    TauCeti.generator_mem_signedSymPiece G (TauCeti.InternalGrading.single_mem_finsupp_piece i 1)
  have hδ : TauCeti.LinearMap.IsHomogeneous (soThreeDiff K)
      G.piece (TauCeti.signedSymPiece G) 1 := by
    refine TauCeti.LinearMap.isHomogeneous_def.mpr fun p c hc ↦ ?_
    rw [soThreeDiff, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hp : (1 : ℤ) = p :=
      (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hc) i (Finsupp.mem_support_iff.mp hi)
    subst hp
    fin_cases i <;> exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded (he_mem _) (he_mem _))
  have hpos : ∀ ⦃p : ℤ⦄, p ≤ 0 → G.piece p = ⊥ := fun p hp ↦ by
    rw [Submodule.eq_bot_iff]; intro c hc; ext i
    by_contra hne
    have hdeg := (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hc) i hne
    omega
  have he_sq : ∀ i : Fin 3, soThreeGen K i ^ 2 = 0 := fun i ↦
    TauCeti.sq_eq_zero_of_odd_of_invertible_two (R := K) (p := 1) ⟨0, by ring⟩ (he_mem i)
  have he_anti : ∀ i j : Fin 3, soThreeGen K i * soThreeGen K j =
      -(soThreeGen K j * soThreeGen K i) := fun i j ↦
    TauCeti.mul_comm_neg_of_odd ⟨0, by ring⟩ ⟨0, by ring⟩ (he_mem i) (he_mem j)
  have htriple : ∀ i j : Fin 3,
      (soThreeGen K i * soThreeGen K j) * soThreeGen K i = 0 ∧
        soThreeGen K i * (soThreeGen K j * soThreeGen K i) = 0 := fun i j ↦ by
    refine ⟨?_, ?_⟩
    · rw [he_anti i j, neg_mul, mul_assoc, ← pow_two, he_sq i, mul_zero, neg_zero]
    · rw [he_anti j i, mul_neg, ← mul_assoc, ← pow_two, he_sq i, zero_mul, neg_zero]
  have hDG : TauCeti.IsDGAlgebra (TauCeti.signedSymPiece G)
      (TauCeti.SignedSym.liftDerivation (soThreeDiff K) hδ (uzpow_one (-1))) := by
    rw [TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff]
    intro c
    have hc_eq : soThreeDiff K c =
        c 0 • (soThreeGen K 1 * soThreeGen K 2) +
          c 1 • (soThreeGen K 2 * soThreeGen K 0) +
          c 2 • (soThreeGen K 0 * soThreeGen K 1) := by
      have hc_sum : c = c 0 • Finsupp.single 0 1 + c 1 • Finsupp.single 1 1 +
          c 2 • Finsupp.single 2 1 := by
        ext r; fin_cases r <;> simp
      conv_lhs => rw [hc_sum]
      simp [soThreeDiff]
    have hd_pair : ∀ (i j : Fin 3),
        TauCeti.SignedSym.liftDerivation (soThreeDiff K) hδ (uzpow_one (-1))
          (soThreeGen K i * soThreeGen K j) =
          ![soThreeGen K 1 * soThreeGen K 2, soThreeGen K 2 * soThreeGen K 0,
            soThreeGen K 0 * soThreeGen K 1] i * soThreeGen K j -
            soThreeGen K i *
              ![soThreeGen K 1 * soThreeGen K 2, soThreeGen K 2 * soThreeGen K 0,
                soThreeGen K 0 * soThreeGen K 1] j := fun i j ↦ by
      rw [TauCeti.SignedSym.liftDerivation_mul hδ (uzpow_one (-1)) (he_mem i), uzpow_one,
        Units.neg_smul, one_smul, TauCeti.SignedSym.liftDerivation_generator,
        TauCeti.SignedSym.liftDerivation_generator, sub_eq_add_neg]
      simp [soThreeDiff]
    rw [hc_eq, map_add, map_add, map_smul, map_smul, map_smul,
      hd_pair 1 2, hd_pair 2 0, hd_pair 0 1]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [(htriple 2 0).1, (htriple 1 0).2, (htriple 0 1).1, (htriple 2 1).2,
      (htriple 1 2).1, (htriple 0 2).2]
    simp
  have hmin : TauCeti.SignedSym.IsMinimalDifferential G (soThreeDiff K) := by
    rw [TauCeti.SignedSym.isMinimalDifferential_iff_decomposableSubmodule]
    intro c
    rw [soThreeDiff, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    fin_cases i <;> exact TauCeti.SignedSym.mul_mem_decomposableSubmodule_of_augmentation_eq_zero G
      (TauCeti.SignedSym.augmentation_generator G _)
      (TauCeti.SignedSym.augmentation_generator G _)
  have hε11 : extEnd₁ K * extEnd₁ K = 0 := by
    ext f ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [extEnd₁]
  have hε22 : extEnd₂ K * extEnd₂ K = 0 := by
    ext f ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [extEnd₂]
  have hε12 : extEnd₁ K * extEnd₂ K = -(extEnd₂ K * extEnd₁ K) := by
    ext f ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [extEnd₁, extEnd₂]
  have hε12_ne : extEnd₁ K * extEnd₂ K ≠ 0 := fun h ↦
    zero_ne_one ((congrFun (LinearMap.congr_fun h (fun _ ↦ (1 : K))) (true, true)).symm.trans
      (by simp [extEnd₁, extEnd₂]))
  have hpair_lin : ∀ i j : Fin 3,
      let f : (Fin 3 →₀ K) →ₗ[K] Module.End K (Bool × Bool → K) :=
        Finsupp.linearCombination K (fun r ↦ if r = i then extEnd₁ K else
          if r = j then extEnd₂ K else 0)
      ∀ (p q : ℤ) (x y : Fin 3 →₀ K), x ∈ G.piece p → y ∈ G.piece q →
        f x * f y = ((-1 : ℤˣ) ^ (p * q)) • (f y * f x) := by
    intro i j f p q x y hx hy
    by_cases hx0 : x = 0
    · simp [hx0]
    · by_cases hy0 : y = 0
      · simp [hy0]
      · obtain ⟨ix, hix⟩ := Finsupp.support_nonempty_iff.mpr hx0
        obtain ⟨iy, hiy⟩ := Finsupp.support_nonempty_iff.mpr hy0
        have hp : (1 : ℤ) = p :=
          (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hx) ix (Finsupp.mem_support_iff.mp hix)
        have hq : (1 : ℤ) = q :=
          (TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hy) iy (Finsupp.mem_support_iff.mp hiy)
        subst hp hq
        rw [one_mul, uzpow_one, Units.neg_smul, one_smul]
        have hexp : ∀ z : Fin 3 →₀ K, ∃ a b : K, f z = a • extEnd₁ K + b • extEnd₂ K := fun z ↦ by
          refine ⟨∑ r ∈ z.support, if r = i then z r else 0,
            ∑ r ∈ z.support, if r ≠ i ∧ r = j then z r else 0, ?_⟩
          rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
          simp only [f, Finsupp.linearCombination_apply, Finsupp.sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hri : r = i
          · simp [hri]
          · by_cases hrj : r = j
            · subst hrj; simp [hri]
            · simp [hri, hrj]
        obtain ⟨ax, bx, hfx⟩ := hexp x
        obtain ⟨ay, by_, hfy⟩ := hexp y
        rw [hfx, hfy]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hε11, hε22, smul_zero,
          zero_add, add_zero, smul_smul]
        rw [hε12]
        simp only [smul_neg, neg_add_rev, neg_neg, mul_comm bx ay, mul_comm ax by_]
  have hker_δ : ∀ v : Fin 3 →₀ K, soThreeDiff K v = 0 → v = 0 := fun v hv ↦ by
    have hδ_expand : soThreeDiff K v =
        v 0 • (soThreeGen K 1 * soThreeGen K 2) +
          v 1 • (soThreeGen K 2 * soThreeGen K 0) +
          v 2 • (soThreeGen K 0 * soThreeGen K 1) := by
      have hv_eq : v = v 0 • Finsupp.single 0 1 + v 1 • Finsupp.single 1 1 +
          v 2 • Finsupp.single 2 1 := by
        ext r; fin_cases r <;> simp
      conv_lhs => rw [hv_eq]
      simp [soThreeDiff]
    have eval_pair : ∀ (i j : Fin 3),
        ∃ φ : TauCeti.SignedSym G →ₐ[K] Module.End K (Bool × Bool → K),
          ∀ r : Fin 3, φ (soThreeGen K r) =
            if r = i then extEnd₁ K else if r = j then extEnd₂ K else 0 := fun i j ↦ by
      let f : (Fin 3 →₀ K) →ₗ[K] Module.End K (Bool × Bool → K) :=
        Finsupp.linearCombination K fun r ↦
          if r = i then extEnd₁ K else if r = j then extEnd₂ K else 0
      refine ⟨TauCeti.SignedSym.lift G f (hpair_lin i j), fun r ↦ ?_⟩
      change TauCeti.SignedSym.lift G f (hpair_lin i j)
        (TauCeti.SignedSym.generator G (Finsupp.single r 1)) = _
      rw [TauCeti.SignedSym.lift_generator]
      simp [f]
    ext k
    fin_cases k
    · obtain ⟨φ, hφ⟩ := eval_pair 1 2
      have h0 : φ (soThreeDiff K v) = 0 := by rw [hv, map_zero]
      rw [hδ_expand, map_add, map_add, map_smul, map_smul, map_smul, map_mul, map_mul, map_mul,
        hφ 0, hφ 1, hφ 2] at h0
      dsimp at h0
      rw [mul_zero, zero_mul, smul_zero, smul_zero, add_zero, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_right hε12_ne
    · obtain ⟨φ, hφ⟩ := eval_pair 2 0
      have h0 : φ (soThreeDiff K v) = 0 := by rw [hv, map_zero]
      rw [hδ_expand, map_add, map_add, map_smul, map_smul, map_smul, map_mul, map_mul, map_mul,
        hφ 0, hφ 1, hφ 2] at h0
      dsimp at h0
      rw [zero_mul, mul_zero, smul_zero, smul_zero, zero_add, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_right hε12_ne
    · obtain ⟨φ, hφ⟩ := eval_pair 0 1
      have h0 : φ (soThreeDiff K v) = 0 := by rw [hv, map_zero]
      rw [hδ_expand, map_add, map_add, map_smul, map_smul, map_smul, map_mul, map_mul, map_mul,
        hφ 0, hφ 1, hφ 2] at h0
      dsimp at h0
      rw [mul_zero, zero_mul, smul_zero, smul_zero, add_zero, zero_add] at h0
      exact (smul_eq_zero.mp h0).resolve_right hε12_ne
  have hfilt_bot : ∀ n : ℕ, sullivanFiltration G (soThreeDiff K) n = ⊥ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Submodule.eq_bot_iff]; intro v hv
      have hsub_bot : signedSymSubalgebra G (sullivanFiltration G (soThreeDiff K) n) = ⊥ := by
        rw [ih, signedSymSubalgebra, eq_bot_iff]
        refine Algebra.adjoin_le ?_
        rintro _ ⟨w, hw, rfl⟩
        rw [eq_zero_of_mem_bot rfl hw, map_zero]
        exact zero_mem ⊥
      have hle : sullivanFiltration G (soThreeDiff K) (n + 1) ≤
          (signedSymSubalgebra G (sullivanFiltration G (soThreeDiff K) n)).toSubmodule.comap
            (soThreeDiff K) :=
        iSup_le fun _ ↦ inf_le_right
      have hmem_bot : soThreeDiff K v ∈ (⊥ : Subalgebra K (TauCeti.SignedSym G)) :=
        hsub_bot ▸ (hle hv)
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem_bot
      have haug0 : TauCeti.SignedSym.augmentation G (soThreeDiff K v) = 0 :=
        ((TauCeti.SignedSym.isMinimalDifferential_iff_linearRetract G (soThreeDiff K)).mp
          hmin v).1
      rw [← hc, Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_eq_mul, mul_one] at haug0
      rw [haug0, map_zero] at hc
      exact hker_δ v hc.symm
  refine ⟨G, soThreeDiff K, hδ, hpos, hDG, hmin, fun hnil ↦ ?_⟩
  rw [isSullivanNilpotent_iff, iSup_eq_bot.mpr hfilt_bot] at hnil
  have hmem : (Finsupp.single 0 (1 : K) : Fin 3 →₀ K) ∈ (⊥ : Submodule K (Fin 3 →₀ K)) :=
    hnil ▸ Submodule.mem_top
  exact Finsupp.single_ne_zero.mpr one_ne_zero (eq_zero_of_mem_bot rfl hmem)

end NilpotenceSharpness

end RationalHomotopy
