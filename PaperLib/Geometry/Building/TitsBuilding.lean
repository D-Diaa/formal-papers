module

public import PaperLib.Geometry.Building.GateProjection
public import PaperLib.GroupTheory.Coxeter.TitsSystem.Chamber
public import Mathlib.Algebra.Order.Group.Action.Flag
public import Mathlib.LinearAlgebra.Basis.Flag

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.GroupTheory.TitsSystem.Parabolic.Classification
import TauCeti.LinearAlgebra.Basis.Flag

/-!
# The Tits Building of a Group with a $(B, N)$-Pair
Let `T : TauCeti.TitsSystem G` be a Tits system in a group `G` with Weyl group `T.WeylGroup`,
Coxeter system `T.coxeterSystem`, Bruhat cells `T.bruhatCell w`, and standard parabolics
`T.standardParabolic J`. This module constructs the Weyl-distance Tits building on
`G ⧸ T.subgroupB`, the parabolic poset `T.ParabolicPoset`, the standard apartment system, and the
`GL (Fin (m + 2)) k` realization of Coxeter type `A_{m+1}`.

## Main declarations

* `TauCeti.TitsSystem.Chamber`, `TauCeti.TitsSystem.titsDist`,
  `PaperLib.TitsSystem.standardApartment`, `TauCeti.TitsSystem.ParabolicPoset`: chamber space
  `G ⧸ B`, Bruhat Weyl distance `δ_T`, standard apartment `Σ₀`, and parabolic poset `Δ(G, B)`.
* `TauCeti.TitsSystem.instIsWeylBuildingTitsDist`,
  `TauCeti.TitsSystem.buildingResidueEquivQuotient`, `TauCeti.TitsSystem.isThickBuilding_titsDist`:
  `(WD1)`–`(WD3)`, residue–parabolic bijection, face order, and unconditional thickness (`≥ 3`).
* `TauCeti.TitsSystem.standardApartmentFixer`, `TauCeti.TitsSystem.stabilizer_standardApartment`,
  `TauCeti.TitsSystem.exists_smul_standardApartment_and_chamber`: apartment stabilizers `K` and
  `N K = K N`, coverage, and strong transitivity.
* `TauCeti.glTitsSystem_coxeterMatrix_eq_A`, `TauCeti.encard_panel_glTitsSystem`,
  `TauCeti.glChamberEquivFlag`, `TauCeti.glTwoRat_thick_building_witness`: `GL (Fin (m + 2)) k`
  realization of type `A_{m+1}`, panel size `ENat.card k + 1 ≥ 4`, flag bijection, and `ℚ` witness.
-/

@[expose] public section

open Matrix
open scoped Pointwise

namespace TauCeti.TitsSystem

/-! ### 1. Tits chamber space, Bruhat Weyl distance, standard apartment, and parabolic poset -/

section CoreDefinitions
variable {G : Type*} [Group G] (T : TitsSystem G)
/-- The **Tits chamber space** `C(G, B) = G ⧸ B` of a Tits system `(G, B, N, S)`. -/
abbrev Chamber : Type _ := G ⧸ T.subgroupB

/-- The **Bruhat Weyl distance** `δ_T : G ⧸ B → G ⧸ B → W`, sending `(g B, h B)` to the unique
`w : T.WeylGroup` satisfying `g⁻¹ * h ∈ T.bruhatCell w`. -/
noncomputable def titsDist (x y : G ⧸ T.subgroupB) : T.WeylGroup :=
  Quotient.liftOn₂' x y (fun g h ↦ (T.existsUnique_mem_bruhatCell (g⁻¹ * h)).choose)
    fun g₁ h₁ g₂ h₂ hg hh ↦ by
      rw [QuotientGroup.leftRel_apply] at hg hh
      refine (T.existsUnique_mem_bruhatCell (g₂⁻¹ * h₂)).unique ?_
        (T.existsUnique_mem_bruhatCell (g₂⁻¹ * h₂)).choose_spec.1
      rw [show g₂⁻¹ * h₂ = (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * h₁) * (h₁⁻¹ * h₂) by group,
        ← T.bruhatCell_mul_subgroupB, ← T.subgroupB_mul_bruhatCell]
      exact Set.mul_mem_mul (Set.mul_mem_mul (inv_mem hg)
        (T.existsUnique_mem_bruhatCell (g₁⁻¹ * h₁)).choose_spec.1) hh

/-- Definitional unfolding of `T.titsDist` on coset representatives `g B` and `h B`. -/
theorem titsDist_def (g h : G) : T.titsDist (g : G ⧸ T.subgroupB) (h : G ⧸ T.subgroupB) =
    (T.existsUnique_mem_bruhatCell (g⁻¹ * h)).choose := (rfl)

/-- `g⁻¹ * h` lies in the Bruhat cell indexed by `T.titsDist (g B) (h B)`. -/
theorem mem_bruhatCell_titsDist (g h : G) :
    g⁻¹ * h ∈ T.bruhatCell (T.titsDist (g : G ⧸ T.subgroupB) (h : G ⧸ T.subgroupB)) :=
  (T.existsUnique_mem_bruhatCell (g⁻¹ * h)).choose_spec.1

/-- Characterization of `T.titsDist` on coset representatives via Bruhat cell membership. -/
@[simp] theorem titsDist_mk_eq_iff {g h : G} {w : T.WeylGroup} :
    T.titsDist (g : G ⧸ T.subgroupB) (h : G ⧸ T.subgroupB) = w ↔ g⁻¹ * h ∈ T.bruhatCell w :=
  ⟨fun hw ↦ hw ▸ T.mem_bruhatCell_titsDist g h,
   fun hw ↦ (T.existsUnique_mem_bruhatCell (g⁻¹ * h)).unique (T.mem_bruhatCell_titsDist g h) hw⟩

/-- Left `G`-invariance of the Bruhat Weyl distance: `δ_T(g • x, g • y) = δ_T(x, y)`. -/
@[simp, grind =] theorem titsDist_smul (g : G) (x y : G ⧸ T.subgroupB) :
    T.titsDist (g • x) (g • y) = T.titsDist x y := by
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y₀, rfl⟩ := QuotientGroup.mk_surjective y
  change T.titsDist ((g * x₀ : G) : G ⧸ T.subgroupB) ((g * y₀ : G) : G ⧸ T.subgroupB) = _
  rw [T.titsDist_mk_eq_iff, show (g * x₀)⁻¹ * (g * y₀) = x₀⁻¹ * y₀ by group]
  exact T.mem_bruhatCell_titsDist x₀ y₀

/-- If `g ∈ T.bruhatCell w`, then `T.titsDist (1 B) (g B) = w`. -/
theorem titsDist_one_mk_of_mem_bruhatCell {g : G} {w : T.WeylGroup} (hg : g ∈ T.bruhatCell w) :
    T.titsDist ((1 : G) : G ⧸ T.subgroupB) (g : G ⧸ T.subgroupB) = w := by
  rwa [T.titsDist_mk_eq_iff, inv_one, one_mul]

/-- The **standard apartment map** `α₀ : W → G ⧸ B`, sending `n (B ∩ N)` (`n ∈ N`) to `n B`. -/
noncomputable def standardApartmentMap (w : T.WeylGroup) : G ⧸ T.subgroupB :=
  Quotient.liftOn' w (fun n : T.subgroupN ↦ ((n : G) : G ⧸ T.subgroupB)) fun n m h ↦ by
    rw [QuotientGroup.leftRel_apply, T.mem_intersection] at h
    exact QuotientGroup.eq.mpr (by simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h)

/-- Evaluation of `T.standardApartmentMap` on `QuotientGroup.mk n` is `(n : G) B`. -/
@[simp, grind =] theorem standardApartmentMap_mk (n : T.subgroupN) :
    T.standardApartmentMap (QuotientGroup.mk n) = ((n : G) : G ⧸ T.subgroupB) := (rfl)

/-- `T.standardApartmentMap` sends `1 : T.WeylGroup` to the base chamber `1 B`. -/
@[simp, grind =] theorem standardApartmentMap_one :
    T.standardApartmentMap 1 = ((1 : G) : G ⧸ T.subgroupB) := by
  rw [← QuotientGroup.mk_one, T.standardApartmentMap_mk, Subgroup.coe_one]

/-- The range of `T.standardApartmentMap` coincides with `T.standardApartment`. -/
theorem range_standardApartmentMap :
    Set.range T.standardApartmentMap = PaperLib.TitsSystem.standardApartment T := by
  ext c
  rw [Set.mem_range, PaperLib.TitsSystem.mem_standardApartment_iff T]
  exact ⟨fun ⟨w, hw⟩ ↦ let ⟨n, hn⟩ := QuotientGroup.mk_surjective w; ⟨n, by rwa [← hn] at hw⟩,
    fun ⟨n, hn⟩ ↦ ⟨QuotientGroup.mk n, hn⟩⟩

/-- Equivalence relation on `Set T.simple × G` identifying `(J, g)` and `(K, h)` when `J = K` and
`g⁻¹ * h ∈ T.standardParabolic J`. -/
def parabolicSimplexSetoid : Setoid (Set T.simple × G) where
  r p q := p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ T.standardParabolic p.1
  iseqv :=
    { refl := fun ⟨_, _⟩ ↦ ⟨rfl, by simp⟩
      symm := fun {_ _} ⟨hJK, hgh⟩ ↦ ⟨hJK.symm, hJK ▸ by simpa using inv_mem hgh⟩
      trans := fun {_ _ _} ⟨h₁, hgh⟩ ⟨h₂, hhk⟩ ↦
        ⟨h₁.trans h₂, by rw [← h₁] at hhk; simpa [mul_assoc] using mul_mem hgh hhk⟩ }

/-- Relation characterization for `T.parabolicSimplexSetoid`. -/
theorem parabolicSimplexSetoid_rel_iff {p q : Set T.simple × G} :
    T.parabolicSimplexSetoid p q ↔ p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ T.standardParabolic p.1 := Iff.rfl

/-- The **parabolic simplex poset** `Δ(G, B)`, quotient of `Set T.simple × G` by
`T.parabolicSimplexSetoid`. -/
def ParabolicPoset : Type _ := Quotient T.parabolicSimplexSetoid

/-- Constructs the simplex `(J, g P_J)` in `T.ParabolicPoset`. -/
def mkParabolicSimplex (J : Set T.simple) (g : G) : T.ParabolicPoset :=
  Quotient.mk T.parabolicSimplexSetoid (J, g)

/-- Definitional unfolding of `T.mkParabolicSimplex J g`. -/
theorem mkParabolicSimplex_def (J : Set T.simple) (g : G) :
    T.mkParabolicSimplex J g = Quotient.mk T.parabolicSimplexSetoid (J, g) := (rfl)

/-- Induction principle on `T.ParabolicPoset` via `T.mkParabolicSimplex`. -/
@[elab_as_elim] theorem ParabolicPoset.ind {motive : T.ParabolicPoset → Prop}
    (mk : ∀ (J : Set T.simple) (g : G), motive (T.mkParabolicSimplex J g))
    (σ : T.ParabolicPoset) : motive σ := Quotient.ind (fun ⟨J, g⟩ ↦ mk J g) σ

/-- Equality criterion for simplices in `T.ParabolicPoset`. -/
@[simp, grind =] theorem mkParabolicSimplex_eq_iff {J K : Set T.simple} {g h : G} :
    T.mkParabolicSimplex J g = T.mkParabolicSimplex K h ↔
      J = K ∧ g⁻¹ * h ∈ T.standardParabolic J := Quotient.eq

/-- The cotype `J : Set T.simple` of a simplex `(J, g P_J)` in `T.ParabolicPoset`. -/
def ParabolicPoset.cotype {T : TitsSystem G} (σ : T.ParabolicPoset) : Set T.simple :=
  Quotient.liftOn σ Prod.fst fun _ _ h ↦ h.1

/-- The underlying left coset `{x : G | g⁻¹ * x ∈ T.standardParabolic J}` of `σ` in `G`. -/
def ParabolicPoset.cosetCarrier {T : TitsSystem G} (σ : T.ParabolicPoset) : Set G :=
  Quotient.liftOn σ (fun p ↦ {x : G | p.2⁻¹ * x ∈ T.standardParabolic p.1})
    fun ⟨_, _⟩ ⟨_, _⟩ ⟨hJK, hgh⟩ ↦ by
      subst hJK; ext x; simp only [Set.mem_ofPred_eq]
      exact ⟨fun hgx ↦ by simpa [mul_assoc] using mul_mem (inv_mem hgh) hgx,
        fun hhx ↦ by simpa [mul_assoc] using mul_mem hgh hhx⟩

/-- The cotype of `T.mkParabolicSimplex J g` is `J`. -/
@[simp, grind =] theorem cotype_mkParabolicSimplex (J : Set T.simple) (g : G) :
    (T.mkParabolicSimplex J g).cotype = J := (rfl)

/-- The coset carrier of `T.mkParabolicSimplex J g` is
`{x : G | g⁻¹ * x ∈ T.standardParabolic J}`. -/
@[simp, grind =] theorem cosetCarrier_mkParabolicSimplex (J : Set T.simple) (g : G) :
    (T.mkParabolicSimplex J g).cosetCarrier = {x : G | g⁻¹ * x ∈ T.standardParabolic J} := (rfl)

/-- Membership in `(T.mkParabolicSimplex J g).cosetCarrier` holds iff
`g⁻¹ * x ∈ T.standardParabolic J`. -/
@[grind =] theorem mem_cosetCarrier_mkParabolicSimplex {J : Set T.simple} {g x : G} :
    x ∈ (T.mkParabolicSimplex J g).cosetCarrier ↔ g⁻¹ * x ∈ T.standardParabolic J := Iff.rfl

/-- Every representative `g` belongs to the coset carrier of `T.mkParabolicSimplex J g`. -/
theorem self_mem_cosetCarrier_mkParabolicSimplex (J : Set T.simple) (g : G) :
    g ∈ (T.mkParabolicSimplex J g).cosetCarrier := by simp

/-- Left action of `G` on `T.ParabolicPoset` via `x • (J, g P_J) = (J, (x * g) P_J)`. -/
instance ParabolicPoset.instMulAction {T : TitsSystem G} : MulAction G T.ParabolicPoset where
  smul x := Quotient.map' (fun p : Set T.simple × G ↦ (p.1, x * p.2))
    fun ⟨_, _⟩ ⟨_, _⟩ ⟨hJK, hgh⟩ ↦ by subst hJK; exact ⟨rfl, by simpa [mul_assoc] using hgh⟩
  one_smul σ := ParabolicPoset.ind T (fun J g ↦ congrArg (T.mkParabolicSimplex J) (one_mul g)) σ
  mul_smul x y σ :=
    ParabolicPoset.ind T (fun J g ↦ congrArg (T.mkParabolicSimplex J) (mul_assoc x y g)) σ

/-- Left action of `x : G` on `T.mkParabolicSimplex J g` yields `T.mkParabolicSimplex J (x * g)`. -/
@[simp, grind =] theorem smul_mkParabolicSimplex (x : G) (J : Set T.simple) (g : G) :
    x • T.mkParabolicSimplex J g = T.mkParabolicSimplex J (x * g) := (rfl)

/-- Left `G`-translation preserves the cotype of every parabolic simplex. -/
@[simp, grind =] theorem cotype_smul_parabolicPoset (x : G) (σ : T.ParabolicPoset) :
    (x • σ).cotype = σ.cotype := by induction σ using ParabolicPoset.ind with | mk J g => rfl

end CoreDefinitions

/-! ### 2. Weyl-building axioms, residue–parabolic correspondence, and unconditional thickness -/

section WeylBuildingAndResidues
variable {G : Type*} [Group G] (T : TitsSystem G)
/-- **The Tits building of a `(B, N)`-pair**: `(G ⧸ T.subgroupB, T.titsDist)` satisfies `(WD1)`,
`(WD2)`, and `(WD3)`, forming a Weyl-distance building of Coxeter type `T.coxeterSystem`. -/
instance instIsWeylBuildingTitsDist : T.coxeterSystem.IsWeylBuilding T.titsDist where
  dist_eq_one_iff x y := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    rw [T.titsDist_mk_eq_iff, T.bruhatCell_one, SetLike.mem_coe, QuotientGroup.eq]
  dist_step_right {x y z} {s} hyz := by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g₃, rfl⟩ := QuotientGroup.mk_surjective z
    rw [T.coxeterSystem_simple] at hyz ⊢
    have hprod : g₁⁻¹ * g₃ = (g₁⁻¹ * g₂) * (g₂⁻¹ * g₃) := by group
    exact (T.bruhatCell_mul_subset_union_of_mem_simple_right _ s.2
      (hprod ▸ Set.mul_mem_mul (T.mem_bruhatCell_titsDist g₁ g₂) (T.titsDist_mk_eq_iff.mp hyz))).imp
      T.titsDist_mk_eq_iff.mpr T.titsDist_mk_eq_iff.mpr
  dist_step_right_of_not_isRightDescent {x y z} {s} hnd hyz := by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g₃, rfl⟩ := QuotientGroup.mk_surjective z
    set w := T.titsDist (g₁ : G ⧸ T.subgroupB) (g₂ : G ⧸ T.subgroupB)
    have hnd' : T.simpleGenerators.wordLength w ≤ T.simpleGenerators.wordLength (w * s.1) := by
      have hlt := (T.coxeterSystem.not_isRightDescent_iff (w := w) (i := s)).mp hnd
      rw [T.coxeterSystem_simple, T.coxeterSystem_length, T.coxeterSystem_length] at hlt; omega
    rw [T.coxeterSystem_simple] at hyz ⊢
    refine T.titsDist_mk_eq_iff.mpr ?_
    rw [← T.bruhatCell_mul_eq_of_wordLength_le_right w s.2 hnd',
      show g₁⁻¹ * g₃ = (g₁⁻¹ * g₂) * (g₂⁻¹ * g₃) by group]
    exact Set.mul_mem_mul (T.mem_bruhatCell_titsDist g₁ g₂) (T.titsDist_mk_eq_iff.mp hyz)
  exists_step_right x y s := by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨n_w, hnw, hcell⟩ := T.mem_bruhatCell_iff.mp (T.mem_bruhatCell_titsDist g₁ g₂)
    obtain ⟨b₁, hb₁, b₂, hb₂, hfac⟩ := DoubleCoset.mem_doubleCoset.mp hcell
    obtain ⟨n_s, hns⟩ := QuotientGroup.mk_surjective s.1
    refine ⟨((g₂ * b₂⁻¹ * n_s : G) : G ⧸ T.subgroupB), ?_, ?_⟩
    · rw [T.coxeterSystem_simple, T.titsDist_mk_eq_iff, ← hns, T.bruhatCell_mk]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨b₂⁻¹, inv_mem hb₂, 1, one_mem _, by group⟩
    · rw [T.coxeterSystem_simple, T.titsDist_mk_eq_iff, ← hnw, ← hns, ← QuotientGroup.mk_mul,
        T.bruhatCell_mk]
      refine DoubleCoset.mem_doubleCoset.mpr ⟨b₁, hb₁, 1, one_mem _, ?_⟩
      rw [show g₁⁻¹ * (g₂ * b₂⁻¹ * (n_s : G)) = (g₁⁻¹ * g₂) * b₂⁻¹ * (n_s : G) by group, hfac]
      simp [Subgroup.coe_mul, mul_assoc]

/-- **Residue–parabolic correspondence**: `h B` lies in the `J`-residue of `g B` in
`(G ⧸ B, T.titsDist)` if and only if `g P_J = h P_J` in `G ⧸ T.standardParabolic J`. -/
theorem mem_buildingResidue_titsDist_iff (J : Set T.simple) (g h : G) :
    (h : G ⧸ T.subgroupB) ∈ T.coxeterSystem.buildingResidue T.titsDist J (g : G ⧸ T.subgroupB) ↔
      (g : G ⧸ T.standardParabolic J) = (h : G ⧸ T.standardParabolic J) := by
  rw [CoxeterSystem.mem_buildingResidue_iff,
    ← (PaperLib.TitsSystem.weylDist_eq_iff_mem_bruhatCell T).mpr (T.mem_bruhatCell_titsDist g h),
    ← PaperLib.TitsSystem.residueProj_eq_iff_weylDist_mem T,
    PaperLib.TitsSystem.residueProj_mk T, PaperLib.TitsSystem.residueProj_mk T]

private lemma buildingResidue_smul_titsDist (J : Set T.simple) (g : G) (c : G ⧸ T.subgroupB) :
    T.coxeterSystem.buildingResidue T.titsDist J (g • c) =
      g • T.coxeterSystem.buildingResidue T.titsDist J c := by
  ext y; simp only [Set.mem_smul_set_iff_inv_smul_mem, CoxeterSystem.mem_buildingResidue_iff]
  rw [← T.titsDist_smul g⁻¹ (g • c) y, inv_smul_smul]

/-- Left action of `G` on `J`-residues of `(G ⧸ B, T.titsDist)` by chamber translation. -/
instance instMulActionBuildingResidueSubtype (J : Set T.simple) :
    MulAction G {R : Set (G ⧸ T.subgroupB) //
      ∃ c, R = T.coxeterSystem.buildingResidue T.titsDist J c} where
  smul g R := ⟨g • R.1, let ⟨c, hc⟩ := R.2; ⟨g • c, by rw [hc, buildingResidue_smul_titsDist]⟩⟩
  one_smul R := Subtype.ext (one_smul G R.1)
  mul_smul g h R := Subtype.ext (mul_smul g h R.1)

/-- Coercion of `g • R` for a `J`-residue subtype agrees with set translation `g • R.1`. -/
@[simp] theorem coe_smul_buildingResidueSubtype (J : Set T.simple) (g : G)
    (R : {R : Set (G ⧸ T.subgroupB) // ∃ c, R = T.coxeterSystem.buildingResidue T.titsDist J c}) :
    (g • R).1 = g • R.1 := (rfl)

/-- **Canonical `G`-equivariant bijection** between `J`-residues of `(G ⧸ B, T.titsDist)` and
standard parabolic cosets `G ⧸ T.standardParabolic J`. -/
noncomputable def buildingResidueEquivQuotient (J : Set T.simple) :
    {R : Set (G ⧸ T.subgroupB) // ∃ c, R = T.coxeterSystem.buildingResidue T.titsDist J c} ≃
      G ⧸ T.standardParabolic J where
  toFun R :=
    let c := R.2.choose
    let g := (QuotientGroup.mk_surjective c).choose
    (g : G ⧸ T.standardParabolic J)
  invFun q :=
    ⟨Quotient.liftOn' q
        (fun g : G ↦ T.coxeterSystem.buildingResidue T.titsDist J (g : G ⧸ T.subgroupB))
        fun g₁ g₂ hrel ↦ by
          rw [T.coxeterSystem.buildingResidue_eq_iff T.titsDist, CoxeterSystem.residueEquiv_iff,
            ← CoxeterSystem.mem_buildingResidue_iff, T.mem_buildingResidue_titsDist_iff]
          exact QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp hrel),
      let ⟨g, hg⟩ := QuotientGroup.mk_surjective q
      ⟨(g : G ⧸ T.subgroupB), by rw [← hg]; dsimp only [Quotient.liftOn'_mk'']⟩⟩
  left_inv := fun ⟨R, hR⟩ ↦ by
    apply Subtype.ext
    dsimp only [Quotient.liftOn'_mk'']
    have hc : R = T.coxeterSystem.buildingResidue T.titsDist J hR.choose := hR.choose_spec
    have hg : ((QuotientGroup.mk_surjective hR.choose).choose : G ⧸ T.subgroupB) = hR.choose :=
      (QuotientGroup.mk_surjective hR.choose).choose_spec
    rw [hg, ← hc]
  right_inv q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    dsimp only [Quotient.liftOn'_mk'']
    set R₀ : {R : Set (G ⧸ T.subgroupB) //
        ∃ c, R = T.coxeterSystem.buildingResidue T.titsDist J c} :=
      ⟨T.coxeterSystem.buildingResidue T.titsDist J (g : G ⧸ T.subgroupB),
        ⟨(g : G ⧸ T.subgroupB), rfl⟩⟩
    have hc : R₀.1 = T.coxeterSystem.buildingResidue T.titsDist J R₀.2.choose := R₀.2.choose_spec
    have hg' : ((QuotientGroup.mk_surjective R₀.2.choose).choose : G ⧸ T.subgroupB) =
        R₀.2.choose :=
      (QuotientGroup.mk_surjective R₀.2.choose).choose_spec
    refine ((T.mem_buildingResidue_titsDist_iff J _ g).mp ?_)
    rw [hg', ← hc]
    exact T.coxeterSystem.self_mem_buildingResidue T.titsDist J (g : G ⧸ T.subgroupB)

/-- Inverse evaluation of `T.buildingResidueEquivQuotient J` on a parabolic coset `g P_J`. -/
@[simp] theorem buildingResidueEquivQuotient_symm_apply (J : Set T.simple) (g : G) :
    ((T.buildingResidueEquivQuotient J).symm (g : G ⧸ T.standardParabolic J) :
        Set (G ⧸ T.subgroupB)) =
      T.coxeterSystem.buildingResidue T.titsDist J (g : G ⧸ T.subgroupB) := (rfl)

/-- Forward evaluation of `T.buildingResidueEquivQuotient J` on the `J`-residue of `g B`. -/
@[simp] theorem buildingResidueEquivQuotient_apply (J : Set T.simple) (g : G) :
    T.buildingResidueEquivQuotient J
        ⟨T.coxeterSystem.buildingResidue T.titsDist J (g : G ⧸ T.subgroupB),
          ⟨(g : G ⧸ T.subgroupB), rfl⟩⟩ = (g : G ⧸ T.standardParabolic J) :=
  (T.buildingResidueEquivQuotient J).symm.injective <| by
    apply Subtype.ext
    rw [Equiv.symm_apply_apply, buildingResidueEquivQuotient_symm_apply]

/-- `G`-equivariance of `T.buildingResidueEquivQuotient J`. -/
@[simp, grind =] theorem buildingResidueEquivQuotient_smul (J : Set T.simple) (g : G)
    (R : {R : Set (G ⧸ T.subgroupB) // ∃ c, R = T.coxeterSystem.buildingResidue T.titsDist J c}) :
    T.buildingResidueEquivQuotient J (g • R) = g • T.buildingResidueEquivQuotient J R := by
  obtain ⟨_, ⟨c, rfl⟩⟩ := R; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective c
  have hsmul : g • (⟨T.coxeterSystem.buildingResidue T.titsDist J (h : G ⧸ T.subgroupB),
      ⟨(h : G ⧸ T.subgroupB), rfl⟩⟩ :
      {R : Set (G ⧸ T.subgroupB) // ∃ c, R = T.coxeterSystem.buildingResidue T.titsDist J c}) =
      ⟨T.coxeterSystem.buildingResidue T.titsDist J ((g * h : G) : G ⧸ T.subgroupB),
        ⟨((g * h : G) : G ⧸ T.subgroupB), rfl⟩⟩ :=
    Subtype.ext (buildingResidue_smul_titsDist T J g (h : G ⧸ T.subgroupB)).symm
  rw [hsmul, T.buildingResidueEquivQuotient_apply, T.buildingResidueEquivQuotient_apply]; rfl

/-- `ParabolicPoset.cosetCarrier` is injective on `T.ParabolicPoset`. -/
theorem cosetCarrier_injective : Function.Injective (ParabolicPoset.cosetCarrier (T := T)) := by
  intro σ τ hEq
  induction σ using ParabolicPoset.ind with
  | mk J g => induction τ using ParabolicPoset.ind with | mk K h =>
    have hgK : h⁻¹ * g ∈ T.standardParabolic K := T.mem_cosetCarrier_mkParabolicSimplex.mp
      (hEq ▸ T.self_mem_cosetCarrier_mkParabolicSimplex J g)
    have hsub : T.standardParabolic J = T.standardParabolic K := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hgx : g * x ∈ (T.mkParabolicSimplex J g).cosetCarrier := by simp [hx]
        rw [hEq] at hgx; simpa [mul_assoc] using mul_mem (inv_mem hgK)
          (T.mem_cosetCarrier_mkParabolicSimplex.mp hgx)
      · have hgx : g * x ∈ (T.mkParabolicSimplex K h).cosetCarrier := by
          simp only [mem_cosetCarrier_mkParabolicSimplex]; simpa [mul_assoc] using mul_mem hgK hx
        rw [← hEq] at hgx; simpa using T.mem_cosetCarrier_mkParabolicSimplex.mp hgx
    have hJK : J = K := Set.Subset.antisymm
      ((T.standardParabolic_le_standardParabolic_iff J K).mp hsub.le)
      ((T.standardParabolic_le_standardParabolic_iff K J).mp hsub.ge)
    exact T.mkParabolicSimplex_eq_iff.mpr ⟨hJK, hJK ▸ by simpa using inv_mem hgK⟩

/-- Two simplices in `T.ParabolicPoset` coincide iff their coset carriers coincide. -/
@[simp, grind =] theorem ParabolicPoset.cosetCarrier_inj {T : TitsSystem G}
    {σ τ : T.ParabolicPoset} : σ.cosetCarrier = τ.cosetCarrier ↔ σ = τ :=
  T.cosetCarrier_injective.eq_iff

/-- Reverse-inclusion partial order on `T.ParabolicPoset`. -/
instance ParabolicPoset.instPartialOrder {T : TitsSystem G} : PartialOrder T.ParabolicPoset :=
  PartialOrder.lift (fun σ ↦ OrderDual.toDual σ.cosetCarrier) T.cosetCarrier_injective

/-- Order characterization in `T.ParabolicPoset`: `σ ≤ τ` iff
`τ.cosetCarrier ⊆ σ.cosetCarrier`. -/
theorem ParabolicPoset.le_iff_cosetCarrier_subset {T : TitsSystem G} {σ τ : T.ParabolicPoset} :
    σ ≤ τ ↔ τ.cosetCarrier ⊆ σ.cosetCarrier := Iff.rfl

/-- Face order in `T.ParabolicPoset`: `(J, g P_J) ≤ (K, h P_K) ↔ K ⊆ J ∧ g⁻¹ * h ∈ P_J`. -/
@[simp, grind =] theorem mkParabolicSimplex_le_iff {J K : Set T.simple} {g h : G} :
    T.mkParabolicSimplex J g ≤ T.mkParabolicSimplex K h ↔
      K ⊆ J ∧ g⁻¹ * h ∈ T.standardParabolic J := by
  rw [ParabolicPoset.le_iff_cosetCarrier_subset]
  refine ⟨fun hsub ↦ ?_, fun ⟨hKJ, hgh⟩ x hx ↦ ?_⟩
  · have hhJ : g⁻¹ * h ∈ T.standardParabolic J := T.mem_cosetCarrier_mkParabolicSimplex.mp
      (hsub (T.self_mem_cosetCarrier_mkParabolicSimplex K h))
    refine ⟨(T.standardParabolic_le_standardParabolic_iff K J).mp fun x hx ↦ ?_, hhJ⟩
    have hhx : h * x ∈ (T.mkParabolicSimplex K h).cosetCarrier := by simp [hx]
    simpa [mul_assoc] using mul_mem (inv_mem hhJ)
      (T.mem_cosetCarrier_mkParabolicSimplex.mp (hsub hhx))
  · exact T.mem_cosetCarrier_mkParabolicSimplex.mpr (by
      simpa [mul_assoc] using mul_mem hgh
        (T.standardParabolic_monotone hKJ (T.mem_cosetCarrier_mkParabolicSimplex.mp hx)))

/-- Bottom element `⊥ = (Set.univ, 1 P_S) = G` of `T.ParabolicPoset`. -/
instance ParabolicPoset.instOrderBot {T : TitsSystem G} : OrderBot T.ParabolicPoset where
  bot := T.mkParabolicSimplex Set.univ 1
  bot_le σ := by induction σ using ParabolicPoset.ind with | mk J g => simp

/-- Definitional unfolding of `⊥ : T.ParabolicPoset` as `T.mkParabolicSimplex Set.univ 1`. -/
theorem bot_eq_mkParabolicSimplex_univ :
    (⊥ : T.ParabolicPoset) = T.mkParabolicSimplex Set.univ 1 := (rfl)

/-- Left multiplication by `g : G` induces an order automorphism of `T.ParabolicPoset`. -/
def parabolicSmulOrderIso (g : G) : T.ParabolicPoset ≃o T.ParabolicPoset where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := fun {σ τ} ↦ ParabolicPoset.ind T (fun J x ↦ ParabolicPoset.ind T (fun K y ↦ by
    rw [MulAction.toPerm_apply, MulAction.toPerm_apply, smul_mkParabolicSimplex,
      smul_mkParabolicSimplex]; simp [mul_assoc]) τ) σ

/-- Evaluation of `T.parabolicSmulOrderIso g` at `σ` is `g • σ`. -/
@[simp, grind =] theorem parabolicSmulOrderIso_apply (g : G) (σ : T.ParabolicPoset) :
    T.parabolicSmulOrderIso g σ = g • σ := (rfl)

/-- Inverse evaluation of `T.parabolicSmulOrderIso g` at `σ` is `g⁻¹ • σ`. -/
@[simp, grind =] theorem parabolicSmulOrderIso_symm_apply (g : G) (σ : T.ParabolicPoset) :
    (T.parabolicSmulOrderIso g).symm σ = g⁻¹ • σ := (rfl)

/-- **Unconditional thickness of Tits buildings**: every Tits system `(G, B, N, S)` yields a thick
building `(G ⧸ T.subgroupB, T.titsDist)`, with at least three chambers `g B`, `g r B`, `g b r B`
in every `s`-panel. -/
theorem isThickBuilding_titsDist : T.coxeterSystem.IsThickBuilding T.titsDist := by
  rw [CoxeterSystem.isThickBuilding_iff]; intro s x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨r, hr, b, hb⟩ := T.exists_conj_not_mem s.1 s.2
  let c₁ : G ⧸ T.subgroupB := (g : G ⧸ T.subgroupB)
  let c₂ : G ⧸ T.subgroupB := ((g * r : G) : G ⧸ T.subgroupB)
  let c₃ : G ⧸ T.subgroupB := ((g * b * r : G) : G ⧸ T.subgroupB)
  have hr2 : ((r * r : T.subgroupN) : G) ∈ T.subgroupB := by
    rw [← T.mem_intersection, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hr]
    exact T.simple_mul_simple_self s.2
  have hc₂ : T.titsDist c₁ c₂ = s.1 := T.titsDist_mk_eq_iff.mpr <| by
    rw [← hr, T.bruhatCell_mk]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, 1, one_mem _, by group⟩
  have hc₃ : T.titsDist c₁ c₃ = s.1 := T.titsDist_mk_eq_iff.mpr <| by
    rw [← hr, T.bruhatCell_mk]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨b, b.2, 1, one_mem _, by group⟩
  have h12 : c₁ ≠ c₂ := fun h ↦ T.simple_ne_one s.2 (hc₂.symm.trans
    ((CoxeterSystem.IsWeylBuilding.dist_eq_one_iff (cs := T.coxeterSystem) c₁ c₂).mpr h))
  have h13 : c₁ ≠ c₃ := fun h ↦ T.simple_ne_one s.2 (hc₃.symm.trans
    ((CoxeterSystem.IsWeylBuilding.dist_eq_one_iff (cs := T.coxeterSystem) c₁ c₃).mpr h))
  have h23 : c₂ ≠ c₃ := fun h ↦ hb <| by
    have hmem : (g * (r : G))⁻¹ * (g * (b : G) * (r : G)) ∈ T.subgroupB := QuotientGroup.eq.mp h
    rw [show (g * (r : G))⁻¹ * (g * (b : G) * (r : G)) = (r : G)⁻¹ * (b : G) * (r : G) by
      group] at hmem
    have hconj := mul_mem (mul_mem hr2 hmem) (inv_mem hr2)
    rwa [show ((r * r : T.subgroupN) : G) * ((r : G)⁻¹ * (b : G) * (r : G)) *
      ((r * r : T.subgroupN) : G)⁻¹ = (r : G) * (b : G) * (r : G)⁻¹ by
        simp only [Subgroup.coe_mul]; group] at hconj
  have hsub : ({c₁, c₂, c₃} : Set (G ⧸ T.subgroupB)) ⊆ T.coxeterSystem.panel T.titsDist s c₁ := by
    rintro u (rfl | rfl | rfl)
    · exact T.coxeterSystem.self_mem_panel T.titsDist s c₁
    · rw [CoxeterSystem.mem_panel_iff, T.coxeterSystem_simple]; exact Or.inr hc₂
    · rw [CoxeterSystem.mem_panel_iff, T.coxeterSystem_simple]; exact Or.inr hc₃
  exact (Set.encard_eq_three.mpr ⟨c₁, c₂, c₃, h12, h13, h23, rfl⟩).symm.le.trans
    (Set.encard_mono hsub)

end WeylBuildingAndResidues

/-! ### 3. Apartments, apartment coverage, stabilizers, and strong transitivity -/

section ApartmentsAndStrongTransitivity
variable {G : Type*} [Group G] (T : TitsSystem G)
/-- **Global Weyl isometry of the standard apartment**: `δ_T(α₀(u), α₀(v)) = u⁻¹ * v`. -/
@[simp, grind =] theorem titsDist_standardApartmentMap (u v : T.WeylGroup) :
    T.titsDist (T.standardApartmentMap u) (T.standardApartmentMap v) = u⁻¹ * v := by
  obtain ⟨n_u, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨n_v, rfl⟩ := QuotientGroup.mk_surjective v
  rw [T.standardApartmentMap_mk, T.standardApartmentMap_mk, T.titsDist_mk_eq_iff,
    ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, T.bruhatCell_mk]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

/-- The standard apartment map `α₀ : W → G ⧸ B` is injective. -/
theorem standardApartmentMap_injective : Function.Injective T.standardApartmentMap := fun _ _ h ↦ by
  have hd : T.titsDist (T.standardApartmentMap _) (T.standardApartmentMap _) = 1 :=
    (CoxeterSystem.IsWeylBuilding.dist_eq_one_iff (cs := T.coxeterSystem) _ _).mpr h
  rw [T.titsDist_standardApartmentMap] at hd; exact inv_mul_eq_one.mp hd

/-- `T.standardApartmentMap` is a global Weyl isometry (`CoxeterSystem.IsWeylIsometry`) of
`(G ⧸ T.subgroupB, T.titsDist)`. -/
theorem isWeylIsometry_standardApartmentMap :
    T.coxeterSystem.IsWeylIsometry T.titsDist T.standardApartmentMap :=
  T.coxeterSystem.isWeylIsometry_iff.mpr T.titsDist_standardApartmentMap

/-- The standard apartment `T.standardApartment` is an apartment (`CoxeterSystem.IsApartment`) of
`(G ⧸ T.subgroupB, T.titsDist)`. -/
theorem isApartment_standardApartment :
    T.coxeterSystem.IsApartment T.titsDist (PaperLib.TitsSystem.standardApartment T) :=
  T.coxeterSystem.isApartment_iff.mpr
    ⟨T.standardApartmentMap, T.isWeylIsometry_standardApartmentMap, T.range_standardApartmentMap⟩

/-- Every translated apartment map `w ↦ g • α₀(w)` is a global Weyl isometry onto `g • Σ₀`. -/
@[grind =] theorem titsDist_smul_standardApartmentMap (g : G) (u v : T.WeylGroup) :
    T.titsDist (g • T.standardApartmentMap u) (g • T.standardApartmentMap v) = u⁻¹ * v := by
  rw [T.titsDist_smul, T.titsDist_standardApartmentMap]

/-- Every translated standard apartment map `w ↦ g • α₀(w)` satisfies
`CoxeterSystem.IsWeylIsometry`. -/
theorem isWeylIsometry_smul_standardApartmentMap (g : G) :
    T.coxeterSystem.IsWeylIsometry T.titsDist (fun w ↦ g • T.standardApartmentMap w) :=
  T.coxeterSystem.isWeylIsometry_iff.mpr (T.titsDist_smul_standardApartmentMap g)

/-- Every translated standard apartment `g • T.standardApartment` is an apartment
(`CoxeterSystem.IsApartment`) of `(G ⧸ T.subgroupB, T.titsDist)`. -/
theorem isApartment_smul_standardApartment (g : G) :
    T.coxeterSystem.IsApartment T.titsDist (g • PaperLib.TitsSystem.standardApartment T) :=
  T.coxeterSystem.isApartment_iff.mpr
    ⟨fun w ↦ g • T.standardApartmentMap w, T.isWeylIsometry_smul_standardApartmentMap g, by
      ext c; simp only [Set.mem_range, ← T.range_standardApartmentMap, Set.mem_smul_set]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨T.standardApartmentMap w, ⟨w, rfl⟩, hw⟩,
        fun ⟨_, ⟨w, rfl⟩, hw⟩ ↦ ⟨w, hw⟩⟩⟩

/-- Explicit double-coset apartment witness: if `g₁⁻¹ * g₂ = b₁ * n * b₂` with `b₁, b₂ ∈ B` and
`n ∈ N`, then both `g₁ B` and `g₂ B` belong to `(g₁ * b₁) • T.standardApartment`. -/
theorem mem_smul_standardApartment_of_doubleCoset {g₁ g₂ b₁ b₂ : G} {n : T.subgroupN}
    (hb₁ : b₁ ∈ T.subgroupB) (hb₂ : b₂ ∈ T.subgroupB) (hfac : g₁⁻¹ * g₂ = b₁ * (n : G) * b₂) :
    (g₁ : G ⧸ T.subgroupB) ∈ (g₁ * b₁) • PaperLib.TitsSystem.standardApartment T ∧
      (g₂ : G ⧸ T.subgroupB) ∈ (g₁ * b₁) • PaperLib.TitsSystem.standardApartment T := by
  rw [← T.range_standardApartmentMap]
  refine ⟨⟨T.standardApartmentMap 1, ⟨1, rfl⟩, ?_⟩,
    ⟨T.standardApartmentMap (QuotientGroup.mk n), ⟨QuotientGroup.mk n, rfl⟩, ?_⟩⟩
  · rw [T.standardApartmentMap_one]
    change ((g₁ * b₁ * 1 : G) : G ⧸ T.subgroupB) = (g₁ : G ⧸ T.subgroupB)
    rw [QuotientGroup.eq, show (g₁ * b₁ * 1)⁻¹ * g₁ = b₁⁻¹ by group]; exact inv_mem hb₁
  · rw [T.standardApartmentMap_mk]
    change ((g₁ * b₁ * n : G) : G ⧸ T.subgroupB) = (g₂ : G ⧸ T.subgroupB)
    rw [QuotientGroup.eq, eq_mul_of_inv_mul_eq hfac,
      show (g₁ * b₁ * (n : G))⁻¹ * (g₁ * (b₁ * (n : G) * b₂)) = b₂ by group]; exact hb₂

/-- **Apartment coverage**: every pair of chambers `x, y : G ⧸ T.subgroupB` lies in a common
translated apartment `g • T.standardApartment`. -/
theorem exists_mem_smul_standardApartment (x y : G ⧸ T.subgroupB) :
    ∃ g : G, x ∈ g • PaperLib.TitsSystem.standardApartment T ∧
      y ∈ g • PaperLib.TitsSystem.standardApartment T := by
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨n, hn⟩ := T.exists_mem_doubleCoset (g₁⁻¹ * g₂)
  obtain ⟨b₁, hb₁, b₂, hb₂, hfac⟩ := DoubleCoset.mem_doubleCoset.mp hn
  exact ⟨g₁ * b₁, T.mem_smul_standardApartment_of_doubleCoset hb₁ hb₂ hfac⟩

/-- The **pointwise stabilizer** `K = ⋂_{n ∈ N} n B n⁻¹` of the standard apartment `Σ₀` in `G`. -/
def standardApartmentFixer : Subgroup G :=
  ⨅ n : T.subgroupN, T.subgroupB.map (MulAut.conj (n : G)).toMonoidHom

/-- Definitional unfolding of `T.standardApartmentFixer`. -/
theorem standardApartmentFixer_def : T.standardApartmentFixer =
    ⨅ n : T.subgroupN, T.subgroupB.map (MulAut.conj (n : G)).toMonoidHom := (rfl)

/-- Membership in `T.standardApartmentFixer` holds iff `n⁻¹ * g * n ∈ B` for all `n ∈ N`. -/
theorem mem_standardApartmentFixer_iff_forall_subgroupN {g : G} :
    g ∈ T.standardApartmentFixer ↔ ∀ n : T.subgroupN, (n : G)⁻¹ * g * (n : G) ∈ T.subgroupB := by
  rw [T.standardApartmentFixer_def, Subgroup.mem_iInf]
  exact forall_congr' fun n ↦ by rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mul_assoc]

/-- `T.standardApartmentFixer` is the exact pointwise stabilizer of `T.standardApartment` in `G`. -/
@[simp, grind =] theorem mem_standardApartmentFixer_iff {g : G} :
    g ∈ T.standardApartmentFixer ↔
      ∀ c ∈ PaperLib.TitsSystem.standardApartment T, g • c = c := by
  rw [T.mem_standardApartmentFixer_iff_forall_subgroupN]
  refine ⟨fun hg c hc ↦ ?_, fun hg n ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := (PaperLib.TitsSystem.mem_standardApartment_iff T).mp hc
    exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using inv_mem (hg n))
  · simpa [mul_assoc] using inv_mem (QuotientGroup.eq.mp
      (hg _ ((PaperLib.TitsSystem.mem_standardApartment_iff T).mpr ⟨n, rfl⟩)))

/-- The pointwise apartment fixer `K` is contained in `B`. -/
theorem standardApartmentFixer_le_subgroupB : T.standardApartmentFixer ≤ T.subgroupB :=
  fun _ hg ↦ by simpa using T.mem_standardApartmentFixer_iff_forall_subgroupN.mp hg 1

/-- The intersection `B ∩ N` is contained in `K ∩ N` (`B ∩ N ≤ K`). -/
theorem subgroupOf_standardApartmentFixer_ge_intersection :
    T.intersection ≤ T.standardApartmentFixer.subgroupOf T.subgroupN := fun h hh ↦ by
  rw [Subgroup.mem_subgroupOf, T.mem_standardApartmentFixer_iff_forall_subgroupN]
  intro n
  have hnorm : n⁻¹ * h * n ∈ T.intersection := by
    simpa [mul_assoc] using T.intersection_normal.conj_mem h hh n⁻¹
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using (T.mem_intersection _).mp hnorm

/-- `N` normalizes the pointwise apartment fixer `K`. -/
theorem subgroupN_le_normalizer_standardApartmentFixer :
    T.subgroupN ≤ Subgroup.normalizer (T.standardApartmentFixer : Set G) := fun n₀ hn₀ ↦ by
  rw [Subgroup.mem_normalizer_iff]; intro g
  simp only [T.mem_standardApartmentFixer_iff_forall_subgroupN]
  exact ⟨fun hg n ↦ by simpa [mul_assoc] using hg (⟨n₀, hn₀⟩⁻¹ * n),
    fun hg n ↦ by simpa [mul_assoc] using hg (⟨n₀, hn₀⟩ * n)⟩

/-- The subgroup join `N ⊔ K` has underlying set `N * K`. -/
theorem coe_subgroupN_sup_standardApartmentFixer :
    ((T.subgroupN ⊔ T.standardApartmentFixer : Subgroup G) : Set G) =
      (T.subgroupN : Set G) * (T.standardApartmentFixer : Set G) :=
  Subgroup.coe_mul_of_left_le_normalizer_right T.subgroupN T.standardApartmentFixer
    T.subgroupN_le_normalizer_standardApartmentFixer

/-- Set-level commutativity of the product `N * K = K * N`. -/
theorem subgroupN_mul_standardApartmentFixer_comm :
    (T.subgroupN : Set G) * (T.standardApartmentFixer : Set G) =
      (T.standardApartmentFixer : Set G) * (T.subgroupN : Set G) :=
  Subgroup.set_mul_normalizer_comm (T.subgroupN : Set G) T.standardApartmentFixer
    T.subgroupN_le_normalizer_standardApartmentFixer

/-- Normality of `K` inside the subgroup `N ⊔ K`. -/
instance instNormalStandardApartmentFixerSubgroupOfSup :
    (T.standardApartmentFixer.subgroupOf (T.subgroupN ⊔ T.standardApartmentFixer)).Normal where
  conj_mem k hk g := by
    rw [Subgroup.mem_subgroupOf] at hk ⊢
    obtain ⟨n, hn, k₀, hk₀, hgk⟩ :
        (g : G) ∈ (T.subgroupN : Set G) * (T.standardApartmentFixer : Set G) := by
      rw [← T.coe_subgroupN_sup_standardApartmentFixer]; exact g.2
    change (g : G) * (k : G) * (g : G)⁻¹ ∈ T.standardApartmentFixer
    rw [← hgk, show n * k₀ * (k : G) * (n * k₀)⁻¹ = n * (k₀ * (k : G) * k₀⁻¹) * n⁻¹ by group]
    exact (Subgroup.mem_normalizer_iff.mp
      (T.subgroupN_le_normalizer_standardApartmentFixer hn) _).mp
      (mul_mem (mul_mem hk₀ hk) (inv_mem hk₀))

/-- **Rigidity of `B` on `Σ₀`**: every `b ∈ B` with `b • Σ₀ ⊆ Σ₀` fixes `Σ₀` pointwise (`b ∈ K`). -/
theorem mem_standardApartmentFixer_of_mem_subgroupB_of_subset {b : G} (hb : b ∈ T.subgroupB)
    (hsub : b • PaperLib.TitsSystem.standardApartment T ⊆
      PaperLib.TitsSystem.standardApartment T) : b ∈ T.standardApartmentFixer := by
  rw [T.mem_standardApartmentFixer_iff]; intro c hc
  obtain ⟨n, rfl⟩ := (PaperLib.TitsSystem.mem_standardApartment_iff T).mp hc
  obtain ⟨n', hn'⟩ := (PaperLib.TitsSystem.mem_standardApartment_iff T).mp
    (hsub (Set.smul_mem_smul_set hc))
  have hn'_cell : (n' : G) ∈ T.bruhatCell (QuotientGroup.mk n) := by
    rw [T.bruhatCell_mk]
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨b, hb, (b * (n : G))⁻¹ * (n' : G), QuotientGroup.eq.mp hn'.symm, by group⟩
  have hn'_self : (n' : G) ∈ T.bruhatCell (QuotientGroup.mk n') := by
    rw [T.bruhatCell_mk]; exact DoubleCoset.mem_doubleCoset_self _ _ _
  rw [← hn', ← T.standardApartmentMap_mk, ← T.standardApartmentMap_mk,
    T.eq_of_mem_bruhatCell_of_mem hn'_self hn'_cell]

/-- Every element `n ∈ N` stabilizes `T.standardApartment` setwise. -/
theorem smul_standardApartment_of_mem_subgroupN {n : G} (hn : n ∈ T.subgroupN) :
    n • PaperLib.TitsSystem.standardApartment T = PaperLib.TitsSystem.standardApartment T := by
  ext c
  simp only [Set.mem_smul_set_iff_inv_smul_mem, PaperLib.TitsSystem.mem_standardApartment_iff T]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨⟨n, hn⟩ * m, by change n • ((m : G) : G ⧸ _) = c; rw [hm, smul_inv_smul]⟩,
    fun ⟨m, hm⟩ ↦ ⟨⟨n, hn⟩⁻¹ * m, by change n⁻¹ • ((m : G) : G ⧸ _) = n⁻¹ • c; rw [hm]⟩⟩

/-- Setwise stabilizer characterization: `g • Σ₀ = Σ₀` iff `g ∈ N * K`. -/
theorem smul_standardApartment_eq_self_iff {g : G} :
    g • PaperLib.TitsSystem.standardApartment T = PaperLib.TitsSystem.standardApartment T ↔
      g ∈ (T.subgroupN : Set G) * (T.standardApartmentFixer : Set G) := by
  refine ⟨fun hstab ↦ ?_, fun ⟨n, hn, k, hk, hgk⟩ ↦ ?_⟩
  · have h1 : g • ((1 : G) : G ⧸ T.subgroupB) ∈ PaperLib.TitsSystem.standardApartment T :=
      hstab ▸ Set.smul_mem_smul_set
        ((PaperLib.TitsSystem.mem_standardApartment_iff T).mpr ⟨1, rfl⟩)
    obtain ⟨n₀, hn₀⟩ := (PaperLib.TitsSystem.mem_standardApartment_iff T).mp h1
    have hb : (n₀ : G)⁻¹ * g ∈ T.subgroupB := QuotientGroup.eq.mp (by simpa using hn₀)
    have hb_stab : ((n₀ : G)⁻¹ * g) • PaperLib.TitsSystem.standardApartment T =
        PaperLib.TitsSystem.standardApartment T := by
      rw [mul_smul, hstab, ← inv_inv (n₀ : G), inv_smul_eq_iff, inv_inv]
      exact (T.smul_standardApartment_of_mem_subgroupN n₀.2).symm
    exact ⟨n₀, n₀.2, (n₀ : G)⁻¹ * g,
      T.mem_standardApartmentFixer_of_mem_subgroupB_of_subset hb hb_stab.le, by group⟩
  · rw [← hgk, mul_smul]
    have hk_eq : k • PaperLib.TitsSystem.standardApartment T =
        PaperLib.TitsSystem.standardApartment T := by
      ext c; simp only [Set.mem_smul_set_iff_inv_smul_mem]
      refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
      · have hfix := T.mem_standardApartmentFixer_iff.mp hk (k⁻¹ • c) hc
        rw [smul_inv_smul] at hfix; exact hfix ▸ hc
      · rwa [T.mem_standardApartmentFixer_iff.mp (inv_mem hk) c hc]
    rw [hk_eq, T.smul_standardApartment_of_mem_subgroupN hn]

/-- The setwise stabilizer of `T.standardApartment` is `T.subgroupN ⊔ T.standardApartmentFixer`. -/
@[simp, grind =] theorem stabilizer_standardApartment :
    MulAction.stabilizer G (PaperLib.TitsSystem.standardApartment T) =
      T.subgroupN ⊔ T.standardApartmentFixer := by
  ext g; rw [MulAction.mem_stabilizer_iff, T.smul_standardApartment_eq_self_iff,
    ← T.coe_subgroupN_sup_standardApartmentFixer, SetLike.mem_coe]

/-- **Strong transitivity**: `G` acts transitively on pairs `(gᵢ • Σ₀, cᵢ)` consisting of a
translated standard apartment and a chamber belonging to it. -/
theorem exists_smul_standardApartment_and_chamber {g₁ g₂ : G} {c₁ c₂ : G ⧸ T.subgroupB}
    (hc₁ : c₁ ∈ g₁ • PaperLib.TitsSystem.standardApartment T)
    (hc₂ : c₂ ∈ g₂ • PaperLib.TitsSystem.standardApartment T) :
    ∃ g : G, g • (g₁ • PaperLib.TitsSystem.standardApartment T) =
        g₂ • PaperLib.TitsSystem.standardApartment T ∧ g • c₁ = c₂ := by
  rcases hc₁ with ⟨_, hc₁', rfl⟩; rcases hc₂ with ⟨_, hc₂', rfl⟩
  obtain ⟨n₁, rfl⟩ := (PaperLib.TitsSystem.mem_standardApartment_iff T).mp hc₁'
  obtain ⟨n₂, rfl⟩ := (PaperLib.TitsSystem.mem_standardApartment_iff T).mp hc₂'
  refine ⟨g₂ * n₂ * (g₁ * n₁)⁻¹, ?_, ?_⟩
  · simp only [mul_smul, _root_.mul_inv_rev, inv_smul_smul,
      T.smul_standardApartment_of_mem_subgroupN (inv_mem n₁.2),
      T.smul_standardApartment_of_mem_subgroupN n₂.2]
  · change ((g₂ * n₂ * (g₁ * n₁)⁻¹ * (g₁ * n₁) : G) : G ⧸ T.subgroupB) =
      ((g₂ * n₂ : G) : G ⧸ T.subgroupB)
    exact congrArg QuotientGroup.mk (by group)

end ApartmentsAndStrongTransitivity

end TauCeti.TitsSystem

/-! ### 4. General linear realization `GL_{m+2}(k)` of type `A_{m+1}` and flag correspondence -/

namespace TauCeti

section GeneralLinearFlags
variable {k : Type*} [Field k]
private lemma exists_basis_toFlag {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (hdim : Module.finrank k V = n) (F : Flag (Submodule k V)) :
    ∃ b : Module.Basis (Fin n) k V, b.toFlag = F := by
  have step : ∀ {W : Submodule k V}, W ∈ F → Module.finrank k W < n →
      ∃ U ∈ F, Module.finrank k U = Module.finrank k W + 1 := fun {W} hWF hWlt ↦ by
    let S : Set ℕ := {d | Module.finrank k W < d ∧ ∃ U ∈ F, Module.finrank k U = d}
    have hS : S.Nonempty := ⟨n, hWlt, ⊤, F.top_mem, by rw [finrank_top, hdim]⟩
    classical
    obtain ⟨hd_gt, U, hUF, hUd⟩ : Nat.find hS ∈ S := Nat.find_spec hS
    refine ⟨U, hUF, hUd.trans (by_contra fun hne ↦ ?_)⟩
    have hWU : W ≤ U := (F.le_or_le hWF hUF).resolve_right fun hUW ↦ by
      have := Submodule.finrank_mono hUW; omega
    obtain ⟨v, hvU, hvW⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hWU fun h ↦ by subst h; omega)
    let M := W ⊔ Submodule.span k {v}
    have hMU : M ≤ U := sup_le hWU ((Submodule.span_singleton_le_iff_mem v U).mpr hvU)
    have hMF : M ∈ F := Flag.mem_iff_forall_le_or_ge.mpr fun Z hZF ↦
      (le_or_gt (Module.finrank k Z) (Module.finrank k W)).elim
        (fun _ ↦ Or.inr <| (F.le_or_le hZF hWF).elim (·.trans le_sup_left) fun hWZ ↦ by
          have := Submodule.finrank_mono hWZ
          exact (Submodule.eq_of_le_of_finrank_eq hWZ (by omega)) ▸ le_sup_left)
        (fun hWZ_dim ↦ Or.inl <| by
          have := Nat.find_min' hS ⟨hWZ_dim, Z, hZF, rfl⟩
          exact (F.le_or_le hUF hZF).elim (hMU.trans ·) fun hZU ↦ by
            have := Submodule.finrank_mono hZU
            exact (Submodule.eq_of_le_of_finrank_eq hZU (by omega)) ▸ hMU)
    have := Nat.find_min' hS ⟨Nat.lt_succ_self _, M, hMF, Submodule.finrank_sup_span_singleton hvW⟩
    omega
  choose W hWF hWdim using fun r : Fin (n + 1) ↦ (Fin.induction
    (motive := fun r : Fin (n + 1) ↦ ∃ W ∈ F, Module.finrank k W = r.val)
    ⟨⊥, F.bot_mem, finrank_bot k V⟩
    (fun j ⟨W, hWF, hWr⟩ ↦ let ⟨U, hUF, hUr⟩ := step hWF (by rw [hWr]; exact j.isLt)
      ⟨U, hUF, hUr.trans (by rw [hWr, Fin.val_castSucc, Fin.val_succ])⟩) r)
  have hW_mono : Monotone W := fun i j hij ↦ hij.eq_or_lt.elim (· ▸ le_rfl) fun hlt ↦
    (F.le_or_le (hWF i) (hWF j)).resolve_right fun hji ↦ by
      have := Submodule.finrank_mono hji; have := hWdim i; have := hWdim j; omega
  choose v hv_mem hv_notMem using fun i : Fin n ↦
    IsConcreteLE.exists_of_lt (lt_of_le_of_ne (hW_mono Fin.castSucc_lt_succ.le) fun hEq ↦ by
      have h1 := hWdim i.castSucc; have h2 := hWdim i.succ; rw [hEq] at h1; simp at h1 h2; omega)
  have hspan : ∀ r : Fin (n + 1), Submodule.span k (v '' {i : Fin n | i.castSucc < r}) = W r := by
    intro r; induction r using Fin.induction with
    | zero =>
      rw [show {i : Fin n | i.castSucc < (0 : Fin (n + 1))} = ∅ by ext i; simp,
        Set.image_empty, Submodule.span_empty]
      exact (Submodule.finrank_eq_zero.mp (hWdim 0)).symm
    | succ j ih =>
      rw [show {i : Fin n | i.castSucc < j.succ} = insert j {i | i.castSucc < j.castSucc} by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.lt_def, Fin.ext_iff,
          Fin.val_castSucc, Fin.val_succ]; omega,
        Set.image_insert_eq, Submodule.span_insert, ih, sup_comm]
      refine Submodule.eq_of_le_of_finrank_eq (sup_le (hW_mono Fin.castSucc_lt_succ.le)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hv_mem j))) ?_
      rw [Submodule.finrank_sup_span_singleton (hv_notMem j), hWdim j.castSucc, hWdim j.succ,
        Fin.val_castSucc, Fin.val_succ]
  have htop : ⊤ ≤ Submodule.span k (Set.range v) := by
    rw [show Set.range v = v '' {i : Fin n | i.castSucc < Fin.last n} by
      ext x; simp [Fin.castSucc_lt_last], hspan (Fin.last n)]
    exact (Submodule.eq_top_of_finrank_eq ((hWdim (Fin.last n)).trans hdim.symm)).ge
  let b : Module.Basis (Fin n) k V :=
    basisOfTopLeSpanOfCardEqFinrank v htop (by rw [Fintype.card_fin, hdim])
  refine ⟨b, SetLike.coe_injective (b.toFlag.max_chain' F.chain_le fun U hU ↦ ?_)⟩
  obtain ⟨r, rfl⟩ := (Module.Basis.mem_toFlag b).mp hU
  rw [Module.Basis.flag, coe_basisOfTopLeSpanOfCardEqFinrank v htop _, hspan r]; exact hWF r

private lemma map_stdBasis_flag_le_of_isUpperTriangular {n : ℕ} {g : GL (Fin n) k}
    (hg : (g : Matrix (Fin n) (Fin n) k).IsUpperTriangular) (i : Fin (n + 1)) :
    ((Pi.basisFun k (Fin n)).flag i).map (g : Matrix (Fin n) (Fin n) k).mulVecLin ≤
      (Pi.basisFun k (Fin n)).flag i := by
  rw [Submodule.map_le_iff_le_comap, (Pi.basisFun k (Fin n)).flag_le_iff]
  intro j hj; rw [Submodule.mem_comap, (Pi.basisFun k (Fin n)).mem_flag_iff_repr_eq_zero]
  intro r hr
  simp only [Pi.basisFun_apply, Pi.basisFun_repr, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  exact hg (Fin.castSucc_lt_castSucc_iff.mp (hj.trans_le hr))

variable (k) in
/-- Monoid homomorphism sending `g : GL (Fin n) k` to the induced order automorphism of
`Submodule k (Fin n → k)`. -/
noncomputable def glSubmoduleOrderIsoHom (n : ℕ) :
    GL (Fin n) k →* (Submodule k (Fin n → k) ≃o Submodule k (Fin n → k)) where
  toFun g := Submodule.orderIsoMapComap (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  map_one' := by ext U x; change x ∈ U.map (1 : Matrix (Fin n) (Fin n) k).mulVecLin ↔ x ∈ U; simp
  map_mul' g₁ g₂ := by
    ext U x; change x ∈ U.map (g₁ * g₂ : Matrix (Fin n) (Fin n) k).mulVecLin ↔
      x ∈ (U.map (g₂ : Matrix (Fin n) (Fin n) k).mulVecLin).map
        (g₁ : Matrix (Fin n) (Fin n) k).mulVecLin
    simp [Matrix.mulVecLin_mul, Submodule.map_comp]

/-- Left action of `GL (Fin n) k` on complete flags `Flag (Submodule k (Fin n → k))`. -/
noncomputable instance instMulActionGLFlag {n : ℕ} :
    MulAction (GL (Fin n) k) (Flag (Submodule k (Fin n → k))) :=
  MulAction.compHom (Flag (Submodule k (Fin n → k))) (glSubmoduleOrderIsoHom k n)

variable (k) in
/-- The standard complete linear flag `0 ⊂ ⟨e₁⟩ ⊂ ⋯ ⊂ kⁿ` in `Fin n → k`. -/
noncomputable def stdSubmoduleFlag (n : ℕ) : Flag (Submodule k (Fin n → k)) :=
  (Pi.basisFun k (Fin n)).toFlag

private lemma smul_basis_toFlag {n : ℕ} (g : GL (Fin n) k)
    (b : Module.Basis (Fin n) k (Fin n → k)) :
    g • b.toFlag = (b.map (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv).toFlag := by
  ext U
  change U ∈ (Submodule.orderIsoMapComap (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv) ''
    (b.toFlag : Set _) ↔ U ∈ (b.map (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv).toFlag
  simp only [Set.mem_image, SetLike.mem_coe, Module.Basis.mem_toFlag]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hU⟩ ↦ ⟨i, (b.flag_map _ i).trans hU⟩,
    fun ⟨i, hU⟩ ↦ ⟨b.flag i, ⟨i, rfl⟩, (b.flag_map _ i).symm.trans hU⟩⟩

/-- The stabilizer in `GL (Fin n) k` of `stdSubmoduleFlag k n` is
`upperTriangularGroup (Fin n) k`. -/
theorem smul_stdSubmoduleFlag_eq_iff {n : ℕ} (g : GL (Fin n) k) :
    g • stdSubmoduleFlag k n = stdSubmoduleFlag k n ↔ g ∈ upperTriangularGroup (Fin n) k := by
  rw [stdSubmoduleFlag, smul_basis_toFlag, UpperTriangularGroup.mem_iff]
  refine ⟨fun hEq r c hcr ↦ ?_, fun hg ↦ ?_⟩
  · have hmem : ((Pi.basisFun k (Fin n)).map (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv).flag
        c.succ ∈ (Pi.basisFun k (Fin n)).toFlag := by rw [← hEq]; exact ⟨c.succ, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    have hi_eq : i = c.succ := Fin.ext <| by
      rw [← (Pi.basisFun k (Fin n)).finrank_flag i, hi,
        ((Pi.basisFun k (Fin n)).map _).finrank_flag]
    rw [hi_eq, (Pi.basisFun k (Fin n)).flag_map] at hi
    have himg : (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv (Pi.basisFun k (Fin n) c) ∈
        (Pi.basisFun k (Fin n)).flag c.succ := hi.symm ▸ Submodule.mem_map_of_mem
      ((Pi.basisFun k (Fin n)).self_mem_flag Fin.castSucc_lt_succ)
    simpa [Pi.basisFun_apply, Pi.basisFun_repr, Matrix.mulVec_single_one] using
      ((Pi.basisFun k (Fin n)).mem_flag_iff_repr_eq_zero.mp himg) r
        (Fin.succ_le_castSucc_iff.mpr hcr)
  · apply SetLike.coe_injective; ext U; simp only [SetLike.mem_coe, Module.Basis.mem_toFlag]
    refine exists_congr fun i ↦ ?_
    have hmap : ((Pi.basisFun k (Fin n)).map
        (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv).flag i =
        (Pi.basisFun k (Fin n)).flag i := by
      rw [(Pi.basisFun k (Fin n)).flag_map]
      exact Submodule.eq_of_le_of_finrank_eq (map_stdBasis_flag_le_of_isUpperTriangular hg i)
        ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.finrank_map_eq _)
    rw [hmap]

/-- `GL (Fin n) k` acts transitively on complete linear flags `Flag (Submodule k (Fin n → k))`. -/
theorem exists_gl_smul_stdSubmoduleFlag {n : ℕ} (F : Flag (Submodule k (Fin n → k))) :
    ∃ g : GL (Fin n) k, g • stdSubmoduleFlag k n = F := by
  obtain ⟨b, rfl⟩ := exists_basis_toFlag (Module.finrank_fin_fun k) F
  let e := (Pi.basisFun k (Fin n)).equiv b (Equiv.refl (Fin n))
  refine ⟨Matrix.GeneralLinearGroup.toLin.symm (.ofLinearEquiv e), ?_⟩
  have he : (Matrix.GeneralLinearGroup.toLin
      (Matrix.GeneralLinearGroup.toLin.symm (.ofLinearEquiv e))).toLinearEquiv = e := by
    simp only [MulEquiv.apply_symm_apply]; rfl
  rw [stdSubmoduleFlag, smul_basis_toFlag, he, show (Pi.basisFun k (Fin n)).map e = b by
    ext j; simp [e]]

private lemma swap_lt_swap_of_lt_adj {n : ℕ} {i : Fin n} {r c : Fin (n + 1)}
    (hcr : c < r) (hne : ¬ (c = i.castSucc ∧ r = i.succ)) :
    Equiv.swap i.castSucc i.succ c < Equiv.swap i.castSucc i.succ r := by
  simp only [Equiv.swap_apply_def]; simp only [Fin.lt_def, Fin.ext_iff] at hcr hne ⊢
  split_ifs <;> simp_all <;> omega

private lemma mem_doubleCoset_simple_iff_transvection {n : ℕ} (i : Fin n)
    (g : GL (Fin (n + 1)) k) :
    g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) (Equiv.swap i.castSucc i.succ))
          (upperTriangularGroup (Fin (n + 1)) k) (upperTriangularGroup (Fin (n + 1)) k) ↔
      ∃ a : k, ∃ b ∈ upperTriangularGroup (Fin (n + 1)) k,
        g = transvectionUnit (Fin.castSucc_lt_succ (i := i)).ne a *
          permutationGL (k := k) (Equiv.swap i.castSucc i.succ) * b := by
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  refine ⟨fun hg ↦ ?_, fun ⟨a, b, hb, hgb⟩ ↦ hgb ▸ DoubleCoset.mem_doubleCoset.mpr
    ⟨transvectionUnit hlt.ne a, transvectionUnit_mem_upperTriangularGroup hlt a, b, hb, rfl⟩⟩
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  let d := UpperTriangularGroup.diag ⟨b₁, hb₁⟩ i.succ
  let a : k := (b₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i.castSucc i.succ * (d : k)⁻¹
  let y : GL (Fin (n + 1)) k := transvectionUnit hlt.ne (-a) * b₁
  have hy_mem : y ∈ upperTriangularGroup (Fin (n + 1)) k :=
    mul_mem (transvectionUnit_mem_upperTriangularGroup hlt (-a)) hb₁
  have hy_zero : (y : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i.castSucc i.succ = 0 := by
    rw [Units.val_mul, coe_transvectionUnit, Matrix.transvection_mul_apply_same,
      ← UpperTriangularGroup.diag_apply_val ⟨b₁, hb₁⟩ i.succ, neg_mul,
      inv_mul_cancel_right₀ d.ne_zero, add_neg_cancel]
  set s := permutationGL (k := k) (Equiv.swap i.castSucc i.succ)
  have hs_inv : s⁻¹ = s := by rw [← map_inv, Equiv.swap_inv]
  have hs_mul : s * s = 1 := by rw [← map_mul, Equiv.swap_mul_self, map_one]
  have hsys : s⁻¹ * y * s ∈ upperTriangularGroup (Fin (n + 1)) k := by
    rw [UpperTriangularGroup.permutationGL_inv_mul_mul_permutationGL_mem_iff]; intro r c hcr
    by_cases hrc : c = i.castSucc ∧ r = i.succ
    · obtain ⟨rfl, rfl⟩ := hrc; simpa using hy_zero
    · exact (UpperTriangularGroup.mem_iff.mp hy_mem) (swap_lt_swap_of_lt_adj hcr hrc)
  refine ⟨a, s⁻¹ * y * s * b₂, mul_mem hsys hb₂, ?_⟩
  have hb₁_eq : b₁ = transvectionUnit hlt.ne a * y := by
    simp only [y, ← mul_assoc, ← transvectionUnit_add, add_neg_cancel, transvectionUnit_zero,
      one_mul]
  have hss : ∀ z : GL (Fin (n + 1)) k, s * (s * z) = z := fun z ↦ by
    rw [← mul_assoc, hs_mul, one_mul]
  rw [hb₁_eq, hs_inv]; simp only [mul_assoc, hss]

end GeneralLinearFlags

section GeneralLinearBuilding
variable (k : Type*) [Field k] [Nontrivial kˣ]
/-- Canonical bijection between `Fin n` and `(glTitsSystem k n).simple` in `GL (Fin (n + 1)) k`. -/
noncomputable def glSimpleIndexEquiv (n : ℕ) : Fin n ≃ (glTitsSystem k n).simple :=
  Equiv.ofBijective
    (fun i : Fin n ↦ ⟨QuotientGroup.mk (glTitsSystemSimpleRep k n i),
      by rw [glTitsSystem_simple]; exact ⟨i, rfl⟩⟩)
    ⟨fun i j hij ↦ by
      have hab : Equiv.swap i.castSucc i.succ = Equiv.swap j.castSucc j.succ := by
        simpa only [glTitsSystemWeylGroupMulEquivPerm_simpleRep] using
          congrArg (glTitsSystemWeylGroupMulEquivPerm k n) (congrArg Subtype.val hij)
      have step : ∀ {a b : Fin n}, a < b →
          Equiv.swap a.castSucc a.succ ≠ Equiv.swap b.castSucc b.succ := fun {a b} hlt hEq ↦ by
        have h1 := Equiv.Perm.ext_iff.mp hEq a.castSucc
        have h3 : a.castSucc ≠ b.succ := fun heq ↦ by
          have hv := congrArg Fin.val heq; simp only [Fin.val_castSucc, Fin.val_succ] at hv
          have : a.val < b.val := hlt; omega
        rw [Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective n).ne hlt.ne) h3] at h1
        exact (Fin.castSucc_lt_succ (i := a)).ne' h1
      by_contra hne
      exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ step hlt hab) (fun hgt ↦ step hgt hab.symm),
     fun ⟨s, hs⟩ ↦ by rw [glTitsSystem_simple] at hs; obtain ⟨i, rfl⟩ := hs; exact ⟨i, rfl⟩⟩

/-- Underlying Weyl-group element of `glSimpleIndexEquiv k n i`. -/
@[simp, grind =] theorem coe_glSimpleIndexEquiv (n : ℕ) (i : Fin n) :
    (glSimpleIndexEquiv k n i : (glTitsSystem k n).WeylGroup) =
      QuotientGroup.mk (glTitsSystemSimpleRep k n i) := (rfl)

/-- The Coxeter matrix of `glTitsSystem k n` agrees under `glSimpleIndexEquiv k n` with
`CoxeterMatrix.A n`. -/
theorem glTitsSystem_coxeterMatrix_eq_A (n : ℕ) (i j : Fin n) :
    (glTitsSystem k n).coxeterMatrix (glSimpleIndexEquiv k n i) (glSimpleIndexEquiv k n j) =
      CoxeterMatrix.A n i j := by
  rw [TitsSystem.coxeterMatrix_apply]
  have hstrand : ∀ r : Fin n, Equiv.swap r.castSucc r.succ =
      (permCoxeterSystem (n + 1)).simple (Fin.cast (Nat.add_sub_cancel n 1).symm r) := fun r ↦ by
    rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]
    congr 1 <;> apply Fin.ext <;> simp [BraidGroup.val_strand, BraidGroup.val_strandSucc]
  rw [← MulEquiv.orderOf_eq (glTitsSystemWeylGroupMulEquivPerm k n), map_mul,
    coe_glSimpleIndexEquiv, coe_glSimpleIndexEquiv,
    glTitsSystemWeylGroupMulEquivPerm_simpleRep, glTitsSystemWeylGroupMulEquivPerm_simpleRep,
    hstrand i, hstrand j, (permCoxeterSystem (n + 1)).orderOf_simple_mul_simple]; rfl

/-- Positive Coxeter rank `m + 1 ≥ 1`: `(glTitsSystem k (m + 1)).simple` is nonempty. -/
instance instNonemptyGLSimple (m : ℕ) : Nonempty (glTitsSystem k (m + 1)).simple :=
  ⟨glSimpleIndexEquiv k (m + 1) 0⟩

/-- Nontriviality of the Tits chamber space `GL (Fin (m + 2)) k ⧸ B` for all `m : ℕ`. -/
instance instNontrivialGLChamber (m : ℕ) :
    Nontrivial (GL (Fin (m + 2)) k ⧸ (glTitsSystem k (m + 1)).subgroupB) := by
  let T := glTitsSystem k (m + 1); let s := glSimpleIndexEquiv k (m + 1) 0
  let c₀ : GL (Fin (m + 2)) k ⧸ T.subgroupB := ((1 : GL (Fin (m + 2)) k) : _)
  obtain ⟨z, hz, -⟩ := CoxeterSystem.IsWeylBuilding.exists_step_right
    (cs := T.coxeterSystem) (δ := T.titsDist) c₀ c₀ s
  exact ⟨c₀, z, fun h ↦ T.coxeterSystem.simple_ne_one s (hz.symm.trans
    ((CoxeterSystem.IsWeylBuilding.dist_eq_one_iff (cs := T.coxeterSystem) _ _).mpr h))⟩

/-- The Tits building of `GL (Fin (m + 2)) k` is thick. -/
theorem isThickBuilding_glTitsSystem (m : ℕ) :
    (glTitsSystem k (m + 1)).coxeterSystem.IsThickBuilding (glTitsSystem k (m + 1)).titsDist :=
  (glTitsSystem k (m + 1)).isThickBuilding_titsDist

/-- The Tits building of `GL (Fin (m + 2)) k` is not thin. -/
theorem not_isThinBuilding_glTitsSystem (m : ℕ) :
    ¬ (glTitsSystem k (m + 1)).coxeterSystem.IsThinBuilding (glTitsSystem k (m + 1)).titsDist :=
  fun hthin ↦ hthin.not_isThickBuilding (isThickBuilding_glTitsSystem k m)

/-- Every panel in the Tits building of `GL (Fin (n + 1)) k` has exact extended cardinality
`ENat.card k + 1` (parametrized over `1 B` by `{1 B} ⊔ {uᵢ(a) sᵢ B | a ∈ k}`). -/
theorem encard_panel_glTitsSystem (n : ℕ) (s : (glTitsSystem k n).simple)
    (x : GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) :
    ((glTitsSystem k n).coxeterSystem.panel (glTitsSystem k n).titsDist s x).encard =
      ENat.card k + 1 := by
  let T := glTitsSystem k n
  obtain ⟨i, rfl⟩ := (glSimpleIndexEquiv k n).surjective s
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let c₀ : GL (Fin (n + 1)) k ⧸ T.subgroupB := ((1 : GL (Fin (n + 1)) k) : _)
  have hgc₀ : g • c₀ = (g : _) := congrArg QuotientGroup.mk (mul_one g)
  rw [show T.coxeterSystem.panel T.titsDist (glSimpleIndexEquiv k n i) (g : _) =
      (g • ·) '' T.coxeterSystem.panel T.titsDist (glSimpleIndexEquiv k n i) c₀ by
    ext y; simp only [Set.mem_image, CoxeterSystem.mem_panel_iff]
    exact ⟨fun hy ↦ ⟨g⁻¹ • y, by rwa [← T.titsDist_smul g c₀, smul_inv_smul, hgc₀],
      smul_inv_smul g y⟩, fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, ← hgc₀, T.titsDist_smul]⟩,
    (MulAction.injective g).encard_image]
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  set P_mat := permutationGL (k := k) (Equiv.swap i.castSucc i.succ)
  let φ : k → GL (Fin (n + 1)) k ⧸ T.subgroupB :=
    fun a ↦ ((transvectionUnit hlt.ne a * P_mat : GL (Fin (n + 1)) k) : _)
  have hφ_dist : ∀ a : k, T.titsDist c₀ (φ a) = (glSimpleIndexEquiv k n i : T.WeylGroup) :=
    fun a ↦ by
      rw [T.titsDist_mk_eq_iff, inv_one, one_mul, coe_glSimpleIndexEquiv, T.bruhatCell_mk,
        coe_glTitsSystemSimpleRep, glTitsSystem_subgroupB]
      exact DoubleCoset.mem_doubleCoset.mpr
        ⟨transvectionUnit hlt.ne a, transvectionUnit_mem_upperTriangularGroup hlt a,
          1, one_mem _, by simp [P_mat]⟩
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have hmem : (transvectionUnit hlt.ne a * P_mat)⁻¹ * (transvectionUnit hlt.ne b * P_mat) ∈
        upperTriangularGroup (Fin (n + 1)) k :=
      glTitsSystem_subgroupB k n ▸ QuotientGroup.eq.mp hab
    have hsimpl : (transvectionUnit hlt.ne a * P_mat)⁻¹ * (transvectionUnit hlt.ne b * P_mat) =
        P_mat⁻¹ * transvectionUnit hlt.ne (-a + b) * P_mat := by
      simp only [_root_.mul_inv_rev, mul_assoc]; congr 1
      rw [← mul_assoc, transvectionUnit_inv, transvectionUnit_add]
    rw [hsimpl, UpperTriangularGroup.permutationGL_inv_mul_mul_permutationGL_mem_iff] at hmem
    have hentry := hmem hlt
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left, coe_transvectionUnit, Matrix.transvection,
      Matrix.add_apply, Matrix.one_apply_ne hlt.ne, zero_add, Matrix.single_apply_same] at hentry
    exact neg_add_eq_zero.mp hentry
  have hc₀_notMem : c₀ ∉ Set.range φ := fun ⟨a, ha⟩ ↦
    T.simple_ne_one (glSimpleIndexEquiv k n i).2 ((hφ_dist a).symm.trans
      ((CoxeterSystem.IsWeylBuilding.dist_eq_one_iff (cs := T.coxeterSystem) _ _).mpr ha.symm))
  have hpanel_eq :
      T.coxeterSystem.panel T.titsDist (glSimpleIndexEquiv k n i) c₀ = insert c₀ (Set.range φ) := by
    ext y; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    rw [CoxeterSystem.mem_panel_iff, T.coxeterSystem_simple, Set.mem_insert_iff, Set.mem_range,
      CoxeterSystem.IsWeylBuilding.dist_eq_one_iff (cs := T.coxeterSystem), eq_comm (a := c₀)]
    refine or_congr_right ⟨fun hs ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ hφ_dist a⟩
    rw [T.titsDist_mk_eq_iff, inv_one, one_mul, coe_glSimpleIndexEquiv, T.bruhatCell_mk,
      coe_glTitsSystemSimpleRep, glTitsSystem_subgroupB,
      mem_doubleCoset_simple_iff_transvection] at hs
    obtain ⟨a, b, hb, rfl⟩ := hs
    exact ⟨a, QuotientGroup.eq.mpr <| by
      rwa [glTitsSystem_subgroupB, show (transvectionUnit hlt.ne a * P_mat)⁻¹ *
        (transvectionUnit hlt.ne a * P_mat * b) = b by group]⟩
  rw [hpanel_eq, Set.encard_insert_of_notMem hc₀_notMem, ← Set.image_univ, hφ_inj.encard_image,
    Set.encard_univ]

/-- Over any field `k` with `[Nontrivial kˣ]`, every panel in `glTitsSystem k n` has `Set.encard`
at least `4`. -/
theorem four_le_encard_panel_glTitsSystem (n : ℕ) (s : (glTitsSystem k n).simple)
    (x : GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) :
    4 ≤ ((glTitsSystem k n).coxeterSystem.panel (glTitsSystem k n).titsDist s x).encard := by
  rw [encard_panel_glTitsSystem]; obtain ⟨u, v, huv⟩ := exists_pair_ne kˣ
  have h3 : (3 : ℕ∞) ≤ ENat.card k := by
    rw [← Set.encard_univ,
      ← Set.encard_eq_three.mpr ⟨(0 : k), u, v, u.ne_zero.symm, v.ne_zero.symm,
        Units.val_inj.not.mpr huv, rfl⟩]
    exact Set.encard_mono (Set.subset_univ _)
  exact (by norm_num : (4 : ℕ∞) = 3 + 1).trans_le (add_le_add h3 le_rfl)

/-- Canonical `GL (Fin (n + 1)) k`-equivariant bijection between the Tits chamber space
`GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB` and complete linear flags
`Flag (Submodule k (Fin (n + 1) → k))`. -/
noncomputable def glChamberEquivFlag (n : ℕ) :
    (GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) ≃
      Flag (Submodule k (Fin (n + 1) → k)) :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn' q (fun g ↦ g • stdSubmoduleFlag k (n + 1)) fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply, glTitsSystem_subgroupB,
        ← smul_stdSubmoduleFlag_eq_iff] at hab
      simpa [mul_smul] using congrArg (a • ·) hab.symm)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂' q₁ q₂
      (fun a b (hab : a • stdSubmoduleFlag k (n + 1) = b • stdSubmoduleFlag k (n + 1)) ↦
        Quotient.sound' <| by
          rw [QuotientGroup.leftRel_apply, glTitsSystem_subgroupB,
            ← smul_stdSubmoduleFlag_eq_iff, mul_smul, ← hab, inv_smul_smul]) h,
     fun F ↦ let ⟨g, hg⟩ := exists_gl_smul_stdSubmoduleFlag F; ⟨(g : _), hg⟩⟩

/-- Evaluation of `glChamberEquivFlag k n` on a coset `g B` is `g • stdSubmoduleFlag k (n + 1)`. -/
@[simp] theorem glChamberEquivFlag_mk (n : ℕ) (g : GL (Fin (n + 1)) k) :
    glChamberEquivFlag k n (g : GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) =
      g • stdSubmoduleFlag k (n + 1) := (rfl)

/-- `GL (Fin (n + 1)) k`-equivariance of `TauCeti.glChamberEquivFlag`. -/
@[simp, grind =] theorem glChamberEquivFlag_smul (n : ℕ) (g : GL (Fin (n + 1)) k)
    (q : GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) :
    glChamberEquivFlag k n (g • q) = g • glChamberEquivFlag k n q := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  change glChamberEquivFlag k n ((g * h : GL (Fin (n + 1)) k) : _) = _
  rw [glChamberEquivFlag_mk, glChamberEquivFlag_mk, mul_smul]

end GeneralLinearBuilding

section ConcreteRatWitness

/-- `ℚˣ` is nontrivial, witnessed by `1` and `-1`. -/
private instance instNontrivialRatUnits : Nontrivial ℚˣ where
  exists_pair_ne := ⟨1, -1, by decide⟩

/-- Concrete unconditional `[Nontrivial]` witness on `GL (Fin 2) ℚ` with zero uninstantiated
typeclasses: `glTitsSystem ℚ 1` yields a nontrivial thick Tits building with infinite panels. -/
theorem glTwoRat_thick_building_witness :
    let T := @glTitsSystem ℚ _ ⟨1, -1, by decide⟩ 1
    Nonempty T.simple ∧ Nontrivial (GL (Fin 2) ℚ ⧸ T.subgroupB) ∧
      T.coxeterSystem.IsWeylBuilding T.titsDist ∧ T.coxeterSystem.IsThickBuilding T.titsDist ∧
      ¬ T.coxeterSystem.IsThinBuilding T.titsDist ∧
      ∀ s x, (T.coxeterSystem.panel T.titsDist s x).encard = ⊤ :=
  ⟨inferInstanceAs (Nonempty (glTitsSystem ℚ (0 + 1)).simple),
   inferInstanceAs (Nontrivial (GL (Fin (0 + 2)) ℚ ⧸ (glTitsSystem ℚ (0 + 1)).subgroupB)),
   (glTitsSystem ℚ 1).instIsWeylBuildingTitsDist, isThickBuilding_glTitsSystem ℚ 0,
   not_isThinBuilding_glTitsSystem ℚ 0, fun s x ↦ by
     rw [encard_panel_glTitsSystem ℚ 1 s x, ENat.card_eq_top_of_infinite]; rfl⟩

end ConcreteRatWitness

end TauCeti

end
