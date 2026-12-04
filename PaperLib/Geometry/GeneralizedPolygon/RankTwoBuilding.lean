module

public import PaperLib.Geometry.GeneralizedPolygon.Basic
public import PaperLib.Geometry.Building.TitsBuilding
public import PaperLib.GroupTheory.Coxeter.TitsSystem.Index

import TauCeti.GroupTheory.Coxeter.Dihedral

/-!
# Generalized Polygons from Rank-Two Spherical Tits Systems

Given a Tits system `T : TauCeti.TitsSystem G` of rank two (`s₁ ≠ s₂`, `∀ s, s = s₁ ∨ s = s₂`) with
dihedral parameter `m = orderOf ((s₁ : T.WeylGroup) * s₂) ≥ 3`, the point-line incidence
configuration `(RankTwoPoint T s₁, RankTwoLine T s₁ s₂)` of maximal parabolic cosets `G / P_{s₁}`
and `G / P_{s₂}` connected through chambers `G / B` has polygon order `(T.rankOneParam s₂,
T.rankOneParam s₁)` whenever both rank-one parameters are positive, and forms a thick generalized
`m`-gon (`Configuration.IsGeneralizedPolygon`) whenever `2 ≤ T.rankOneParam s₁` and
`2 ≤ T.rankOneParam s₂`.

## Main declarations

- `Configuration.RankTwoPoint`, `Configuration.RankTwoLine`,
  `Configuration.instMembershipRankTwoPointRankTwoLine`: point and line coset carriers and
  chamber-incidence relation for a Tits system.
- `Configuration.RankTwoPoint.pointCount_eq`, `Configuration.RankTwoPoint.lineCount_eq`,
  `Configuration.RankTwoPoint.hasPolygonOrder`: exact point/line fiber counts and polygon order
  `(T.rankOneParam s₂, T.rankOneParam s₁)`.
- `Configuration.RankTwoPoint.connected_leviGraph`,
  `Configuration.RankTwoPoint.ediam_leviGraph`, `Configuration.RankTwoPoint.egirth_leviGraph`,
  `Configuration.RankTwoPoint.isGeneralizedPolygon`: Levi incidence graph connectedness, extended
  diameter `m`, extended girth `2 * m`, and thick generalized `m`-gon theorem.
-/

public section

namespace Configuration

/-! ### Section 1: Point-Line Parabolic Coset Geometry -/

section Carriers

/-- Point carrier `G ⧸ T.standardParabolic {s}` associated to a simple reflection `s` of a Tits
system `T`. -/
@[ext]
structure RankTwoPoint {G : Type*} [Group G] (T : TauCeti.TitsSystem G) (s : T.simple) where
  /-- Underlying left coset in `G ⧸ T.standardParabolic {s}`. -/
  coset : G ⧸ T.standardParabolic {s}

/-- Line carrier `G ⧸ T.standardParabolic {s₂}` associated to a pair `(s₁, s₂)` of simple
reflections of a Tits system `T`, carrying `s₁` so `Membership` determines its point carrier. -/
@[ext]
structure RankTwoLine {G : Type*} [Group G] (T : TauCeti.TitsSystem G) (s₁ s₂ : T.simple) where
  /-- Underlying left coset in `G ⧸ T.standardParabolic {s₂}`. -/
  coset : G ⧸ T.standardParabolic {s₂}

/-- A point `p : RankTwoPoint T s₁` is incident with a line `l : RankTwoLine T s₁ s₂` iff some
chamber `c : G ⧸ T.subgroupB` projects onto both `p.coset` and `l.coset`. -/
instance instMembershipRankTwoPointRankTwoLine {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    {s₁ s₂ : T.simple} : Membership (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂) where
  mem l p := ∃ c : G ⧸ T.subgroupB,
    PaperLib.TitsSystem.residueProj T {s₁} c = p.coset ∧
      PaperLib.TitsSystem.residueProj T {s₂} c = l.coset

/-- Characterization of incidence between `RankTwoPoint T s₁` and `RankTwoLine T s₁ s₂`. -/
@[simp, grind =]
theorem mem_rankTwoLine_iff {G : Type*} [Group G] {T : TauCeti.TitsSystem G} {s₁ s₂ : T.simple}
    (p : RankTwoPoint T s₁) (l : RankTwoLine T s₁ s₂) :
    p ∈ l ↔ ∃ c : G ⧸ T.subgroupB,
      PaperLib.TitsSystem.residueProj T {s₁} c = p.coset ∧
        PaperLib.TitsSystem.residueProj T {s₂} c = l.coset :=
  Iff.rfl

end Carriers

/-! ### Section 2: Dihedral Coxeter Lemmas and Chamber-Residue Helpers -/

section DihedralHelpers

private lemma weylDist_eq_titsDist {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    (c d : G ⧸ T.subgroupB) : PaperLib.TitsSystem.weylDist T c d = T.titsDist c d := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective d
  symm
  rw [T.titsDist_mk_eq_iff]
  exact PaperLib.TitsSystem.mem_bruhatCell_weylDist T x y

private lemma isPanelAdj_iff_simpleAdj {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    (s : T.simple) (c d : G ⧸ T.subgroupB) :
    PaperLib.TitsSystem.IsPanelAdj T s c d ↔ T.coxeterSystem.SimpleAdj T.titsDist s c d := by
  rw [PaperLib.TitsSystem.isPanelAdj_iff T, CoxeterSystem.simpleAdj_iff, T.coxeterSystem_simple,
    weylDist_eq_titsDist]

private lemma orderOf_swap_simple {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    (s₁ s₂ : T.simple) :
    orderOf ((s₂ : T.WeylGroup) * s₁) = orderOf ((s₁ : T.WeylGroup) * s₂) := by
  rw [← orderOf_inv ((s₁ : T.WeylGroup) * s₂), mul_inv_rev, T.inv_simple s₁.2, T.inv_simple s₂.2]

private lemma isReduced_alternatingWord_of_le {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {a b : T.simple} (_hne : a ≠ b) (hcover : ∀ s : T.simple, s = a ∨ s = b)
    (_hm : 0 < orderOf ((a : T.WeylGroup) * b))
    {k : ℕ} (hk : k ≤ orderOf ((a : T.WeylGroup) * b)) :
    T.coxeterSystem.IsReduced (CoxeterSystem.alternatingWord a b k) := by
  set cs := T.coxeterSystem
  set m := orderOf ((a : T.WeylGroup) * b)
  set ω := CoxeterSystem.alternatingWord a b k
  have hle : cs.length (cs.wordProd ω) ≤ k := by
    simpa only [ω, CoxeterSystem.length_alternatingWord] using cs.length_wordProd_le ω
  by_contra hnot
  have hlt : cs.length (cs.wordProd ω) < k :=
    Nat.lt_of_le_of_ne hle fun h ↦ hnot (by simpa [CoxeterSystem.IsReduced, ω] using h)
  obtain ⟨ω', hω'red, hω'prod⟩ := cs.exists_isReduced (cs.wordProd ω)
  set l := ω'.length
  have hlk : l < k := by dsimp [l]; rw [← hω'red.eq, ← hω'prod]; exact hlt
  have hpar : Even k ↔ Even l := by
    have hmod : cs.lengthParity (cs.wordProd ω) = Multiplicative.ofAdd (k : ZMod 2) := by
      simp only [ω, CoxeterSystem.wordProd, map_list_prod, List.map_map,
        cs.lengthParity_comp_simple, List.map_const', List.prod_replicate,
        CoxeterSystem.length_alternatingWord, ← ofAdd_nsmul, nsmul_one]
    have hmod' : cs.lengthParity (cs.wordProd ω') = Multiplicative.ofAdd (l : ZMod 2) := by
      simp only [l, CoxeterSystem.wordProd, map_list_prod, List.map_map,
        cs.lengthParity_comp_simple, List.map_const', List.prod_replicate,
        ← ofAdd_nsmul, nsmul_one]
    have heq : (k : ZMod 2) = (l : ZMod 2) := by
      have h' : Multiplicative.ofAdd (k : ZMod 2) = Multiplicative.ofAdd (l : ZMod 2) := by
        rw [← hmod, hω'prod, hmod']
      exact Multiplicative.ofAdd.injective h'
    rw [ZMod.natCast_eq_natCast_iff] at heq
    rw [Nat.even_iff, Nat.even_iff]
    simp only [Nat.ModEq] at heq
    rw [heq]
  have hω'alt := cs.eq_alternatingWord_or_of_isReduced hω'red (fun j _ ↦ hcover j)
  have hwp : cs.wordProd ω = cs.wordProd ω' := hω'prod
  have hm_eq : orderOf (cs.simple a * cs.simple b) = m := by
    dsimp [cs, m]; simp only [T.coxeterSystem_simple]
  rcases hω'alt with hA | hB
  · rw [hA] at hwp
    have h1 := cs.prod_alternatingWord_eq_mul_pow a b k
    have h2 := cs.prod_alternatingWord_eq_mul_pow a b l
    rw [hwp, h2] at h1
    have hpow : (cs.simple a * cs.simple b) ^ (k / 2) =
        (cs.simple a * cs.simple b) ^ (l / 2) := by
      by_cases hk_even : Even k
      · have hl_even : Even l := hpar.mp hk_even
        simpa [hk_even, hl_even] using h1.symm
      · have hl_odd : ¬ Even l := mt hpar.mpr hk_even
        simp only [hk_even, hl_odd, ↓reduceIte] at h1
        exact mul_left_cancel h1.symm
    have hdiff : (cs.simple a * cs.simple b) ^ (k / 2 - l / 2) = 1 := by
      have hdiv : l / 2 ≤ k / 2 := Nat.div_le_div_right hlk.le
      have : (cs.simple a * cs.simple b) ^ (k / 2) =
          (cs.simple a * cs.simple b) ^ (k / 2 - l / 2) *
            (cs.simple a * cs.simple b) ^ (l / 2) := by
        rw [← pow_add, Nat.sub_add_cancel hdiv]
      rw [this] at hpow
      exact mul_right_cancel (by simpa only [one_mul] using hpow)
    have hdvd : m ∣ k / 2 - l / 2 := hm_eq ▸ orderOf_dvd_of_pow_eq_one hdiff
    have hpos : 0 < k / 2 - l / 2 := by
      have hkmod : k % 2 = l % 2 := by simp only [Nat.even_iff] at hpar; omega
      omega
    have hle_m : m ≤ k / 2 - l / 2 := Nat.le_of_dvd hpos hdvd
    omega
  · rw [hB] at hwp
    have h1 := cs.prod_alternatingWord_eq_mul_pow a b k
    have h2 := cs.prod_alternatingWord_eq_mul_pow b a l
    rw [hwp, h2] at h1
    have hinv_ba : cs.simple b * cs.simple a = (cs.simple a * cs.simple b)⁻¹ := by
      simp [mul_inv_rev, cs.inv_simple]
    by_cases hk_even : Even k
    · have hl_even : Even l := hpar.mp hk_even
      simp only [hk_even, hl_even, ↓reduceIte, one_mul] at h1
      have hpow : (cs.simple a * cs.simple b) ^ (k / 2 + l / 2) = 1 := by
        calc (cs.simple a * cs.simple b) ^ (k / 2 + l / 2)
            = (cs.simple a * cs.simple b) ^ (k / 2) * (cs.simple a * cs.simple b) ^ (l / 2) :=
              pow_add _ _ _
          _ = (cs.simple b * cs.simple a) ^ (l / 2) * (cs.simple a * cs.simple b) ^ (l / 2) := by
              rw [h1]
          _ = ((cs.simple a * cs.simple b)⁻¹) ^ (l / 2) *
                (cs.simple a * cs.simple b) ^ (l / 2) := by rw [hinv_ba]
          _ = 1 := by rw [inv_pow, inv_mul_cancel]
      have hdvd : m ∣ k / 2 + l / 2 := hm_eq ▸ orderOf_dvd_of_pow_eq_one hpow
      have hkpos : 2 ≤ k := by rcases hk_even with ⟨t, ht⟩; omega
      have hle_m : m ≤ k / 2 + l / 2 := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hl_odd : ¬ Even l := mt hpar.mpr hk_even
      simp only [hk_even, hl_odd, ↓reduceIte] at h1
      have hmul : (cs.simple a * cs.simple b) ^ (k / 2 + 1) =
          ((cs.simple a * cs.simple b) ^ (l / 2))⁻¹ := by
        calc (cs.simple a * cs.simple b) ^ (k / 2 + 1)
            = cs.simple a * cs.simple b * (cs.simple a * cs.simple b) ^ (k / 2) := by
              rw [pow_succ']
          _ = cs.simple a * (cs.simple b * (cs.simple a * cs.simple b) ^ (k / 2)) := by
              rw [mul_assoc]
          _ = cs.simple a * (cs.simple a * (cs.simple b * cs.simple a) ^ (l / 2)) := by
              rw [← h1]
          _ = (cs.simple b * cs.simple a) ^ (l / 2) := by
              rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]
          _ = ((cs.simple a * cs.simple b) ^ (l / 2))⁻¹ := by rw [hinv_ba, inv_pow]
      have hpow : (cs.simple a * cs.simple b) ^ (k / 2 + 1 + l / 2) = 1 := by
        rw [pow_add, hmul, inv_mul_cancel]
      have hdvd : m ∣ k / 2 + 1 + l / 2 := hm_eq ▸ orderOf_dvd_of_pow_eq_one hpow
      have hkmod : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hk_even)
      have hlmod : l % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hl_odd)
      have hle_m : m ≤ k / 2 + 1 + l / 2 := Nat.le_of_dvd (by omega) hdvd
      omega

private lemma wordProd_alternatingWord_ne_of_lt {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {a b : T.simple} (_hne : a ≠ b) (_hcover : ∀ s : T.simple, s = a ∨ s = b)
    (_hm : 0 < orderOf ((a : T.WeylGroup) * b))
    {k : ℕ} (hk0 : 0 < k) (hkm : k < orderOf ((a : T.WeylGroup) * b)) :
    T.coxeterSystem.wordProd (CoxeterSystem.alternatingWord a b k) ≠
      T.coxeterSystem.wordProd (CoxeterSystem.alternatingWord b a k) := by
  intro h
  rw [T.coxeterSystem.wordProd_alternatingWord_eq_comm_iff, T.coxeterSystem_simple,
    T.coxeterSystem_simple] at h
  have hle : orderOf ((a : T.WeylGroup) * b) ≤ k :=
    Nat.le_of_dvd hk0 (orderOf_dvd_of_pow_eq_one h)
  omega

private lemma le_orderOf_length_of_rankTwo {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {s₁ s₂ : T.simple} (_hne : s₁ ≠ s₂) (hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂)
    (hm : 0 < orderOf ((s₁ : T.WeylGroup) * s₂)) (w : T.WeylGroup) :
    T.coxeterSystem.length w ≤ orderOf ((s₁ : T.WeylGroup) * s₂) := by
  set cs := T.coxeterSystem
  obtain ⟨ω, hred, rfl⟩ := cs.exists_isReduced w
  rcases cs.eq_alternatingWord_or_of_isReduced hred (fun j _ ↦ hcover j) with h | h
  · by_contra! hgt
    have hM : T.coxeterMatrix s₁ s₂ ≠ 0 := by rw [T.coxeterMatrix_apply]; omega
    rw [hred.eq] at hgt
    have hgt' : ω.length > T.coxeterMatrix s₁ s₂ := by rw [T.coxeterMatrix_apply]; exact hgt
    exact cs.not_isReduced_alternatingWord s₁ s₂ hM hgt' (h ▸ hred)
  · by_contra! hgt
    have hM : T.coxeterMatrix s₂ s₁ ≠ 0 := by
      rw [T.coxeterMatrix.symmetric s₂ s₁, T.coxeterMatrix_apply]; omega
    rw [hred.eq] at hgt
    have hgt' : ω.length > T.coxeterMatrix s₂ s₁ := by
      rw [T.coxeterMatrix.symmetric s₂ s₁, T.coxeterMatrix_apply]; exact hgt
    exact cs.not_isReduced_alternatingWord s₂ s₁ hM hgt' (h ▸ hred)

end DihedralHelpers

/-! ### Section 3: Point/Line Fiber Counts and Polygon Order -/

section PolygonOrder

private noncomputable def residuePointEquiv {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (l : RankTwoLine T s₁ s₂) :
    PaperLib.TitsSystem.chamberResidue T {s₂} l.coset ≃ {p : RankTwoPoint T s₁ // p ∈ l} :=
  Equiv.ofBijective
    (fun c ↦ ⟨⟨PaperLib.TitsSystem.residueProj T {s₁} c.1⟩, c.1, rfl,
      (PaperLib.TitsSystem.mem_chamberResidue_iff T).mp c.2⟩)
    ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq ↦ by
      have h1 : PaperLib.TitsSystem.residueProj T {s₁} c₁ =
          PaperLib.TitsSystem.residueProj T {s₁} c₂ :=
        congrArg (fun x : {p : RankTwoPoint T s₁ // p ∈ l} ↦ x.1.coset) heq
      have h2 : PaperLib.TitsSystem.residueProj T {s₂} c₁ =
          PaperLib.TitsSystem.residueProj T {s₂} c₂ :=
        ((PaperLib.TitsSystem.mem_chamberResidue_iff T).mp hc₁).trans
          ((PaperLib.TitsSystem.mem_chamberResidue_iff T).mp hc₂).symm
      rw [PaperLib.TitsSystem.residueProj_singleton_eq_iff T] at h1 h2
      have hw : PaperLib.TitsSystem.weylDist T c₁ c₂ = 1 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact h1
        · exact h1
        · exact h2
        · exfalso
          exact hne (Subtype.ext (h1.symm.trans h2))
      exact Subtype.ext ((PaperLib.TitsSystem.weylDist_eq_one_iff T).mp hw),
     fun ⟨p, c, hc₁, hc₂⟩ ↦ ⟨⟨c, (PaperLib.TitsSystem.mem_chamberResidue_iff T).mpr hc₂⟩,
      Subtype.ext (RankTwoPoint.ext hc₁)⟩⟩

private noncomputable def residueLineEquiv {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (p : RankTwoPoint T s₁) :
    PaperLib.TitsSystem.chamberResidue T {s₁} p.coset ≃ {l : RankTwoLine T s₁ s₂ // p ∈ l} :=
  Equiv.ofBijective
    (fun c ↦ ⟨⟨PaperLib.TitsSystem.residueProj T {s₂} c.1⟩, c.1,
      (PaperLib.TitsSystem.mem_chamberResidue_iff T).mp c.2, rfl⟩)
    ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq ↦ by
      have h2 : PaperLib.TitsSystem.residueProj T {s₂} c₁ =
          PaperLib.TitsSystem.residueProj T {s₂} c₂ :=
        congrArg (fun x : {l : RankTwoLine T s₁ s₂ // p ∈ l} ↦ x.1.coset) heq
      have h1 : PaperLib.TitsSystem.residueProj T {s₁} c₁ =
          PaperLib.TitsSystem.residueProj T {s₁} c₂ :=
        ((PaperLib.TitsSystem.mem_chamberResidue_iff T).mp hc₁).trans
          ((PaperLib.TitsSystem.mem_chamberResidue_iff T).mp hc₂).symm
      rw [PaperLib.TitsSystem.residueProj_singleton_eq_iff T] at h1 h2
      have hw : PaperLib.TitsSystem.weylDist T c₁ c₂ = 1 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact h1
        · exact h1
        · exact h2
        · exfalso
          exact hne (Subtype.ext (h1.symm.trans h2))
      exact Subtype.ext ((PaperLib.TitsSystem.weylDist_eq_one_iff T).mp hw),
     fun ⟨l, c, hc₁, hc₂⟩ ↦ ⟨⟨c, (PaperLib.TitsSystem.mem_chamberResidue_iff T).mpr hc₁⟩,
      Subtype.ext (RankTwoLine.ext hc₂)⟩⟩

private noncomputable def parabolicQuotientEquivResidueOne {G : Type*} [Group G]
    (T : TauCeti.TitsSystem G) (s : T.simple) :
    (T.standardParabolic {s} ⧸ T.subgroupB.subgroupOf (T.standardParabolic {s})) ≃
      PaperLib.TitsSystem.chamberResidue T {s} ((1 : G) : G ⧸ T.standardParabolic {s}) :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn' q
      (fun p ↦ ⟨((p : G) : G ⧸ T.subgroupB), by
        rw [PaperLib.TitsSystem.mem_chamberResidue_iff T, PaperLib.TitsSystem.residueProj_mk T,
          QuotientGroup.eq, mul_one, inv_mem_iff]
        exact p.2⟩)
      (fun p₁ p₂ h ↦ Subtype.ext <| QuotientGroup.eq.mpr <|
        Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)))
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using QuotientGroup.induction_on with | H p₁ =>
      induction q₂ using QuotientGroup.induction_on with | H p₂ =>
      exact QuotientGroup.eq.mpr <| Subgroup.mem_subgroupOf.mpr <|
        QuotientGroup.eq.mp (congrArg Subtype.val h),
     fun ⟨c, hc⟩ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
      have hg : g ∈ T.standardParabolic {s} := by
        rw [PaperLib.TitsSystem.mem_chamberResidue_iff T, PaperLib.TitsSystem.residueProj_mk T,
          QuotientGroup.eq, mul_one, inv_mem_iff] at hc
        exact hc
      exact ⟨QuotientGroup.mk ⟨g, hg⟩, rfl⟩⟩

private lemma natCard_chamberResidue_singleton {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    (s : T.simple) (R : G ⧸ T.standardParabolic {s}) :
    Nat.card (PaperLib.TitsSystem.chamberResidue T {s} R) =
      (T.subgroupB.subgroupOf (T.standardParabolic {s})).index := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective R
  have e : PaperLib.TitsSystem.chamberResidue T {s} (g : G ⧸ T.standardParabolic {s}) ≃
      PaperLib.TitsSystem.chamberResidue T {s} ((1 : G) : G ⧸ T.standardParabolic {s}) :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨g⁻¹ • c, by
        rw [PaperLib.TitsSystem.mem_chamberResidue_iff T, PaperLib.TitsSystem.residueProj_smul T,
          (PaperLib.TitsSystem.mem_chamberResidue_iff T).mp hc,
          MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel]⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨g • c, by
        rw [PaperLib.TitsSystem.mem_chamberResidue_iff T, PaperLib.TitsSystem.residueProj_smul T,
          (PaperLib.TitsSystem.mem_chamberResidue_iff T).mp hc,
          MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (smul_inv_smul g c)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (inv_smul_smul g c) }
  rw [Nat.card_congr e, ← Nat.card_congr (parabolicQuotientEquivResidueOne T s)]
  rfl

namespace RankTwoPoint

/-- Every line `l : RankTwoLine T s₁ s₂` is incident with `T.rankOneParam s₂ + 1` points whenever
`s₁ ≠ s₂` and `0 < T.rankOneParam s₂`. -/
theorem pointCount_eq {G : Type*} [Group G] {T : TauCeti.TitsSystem G} {s₁ s₂ : T.simple}
    (hne : s₁ ≠ s₂) (hs₂ : 0 < PaperLib.TitsSystem.rankOneParam T s₂)
    (l : RankTwoLine T s₁ s₂) :
    pointCount (RankTwoPoint T s₁) l = PaperLib.TitsSystem.rankOneParam T s₂ + 1 := by
  rw [pointCount, ← Nat.card_congr (residuePointEquiv hne l),
    natCard_chamberResidue_singleton,
    PaperLib.TitsSystem.index_subgroupB_subgroupOf_standardParabolic_singleton hs₂, add_comm]

/-- Every point `p : RankTwoPoint T s₁` lies on `T.rankOneParam s₁ + 1` lines whenever `s₁ ≠ s₂`
and `0 < T.rankOneParam s₁`. -/
theorem lineCount_eq {G : Type*} [Group G] {T : TauCeti.TitsSystem G} {s₁ s₂ : T.simple}
    (hne : s₁ ≠ s₂) (hs₁ : 0 < PaperLib.TitsSystem.rankOneParam T s₁)
    (p : RankTwoPoint T s₁) :
    lineCount (RankTwoLine T s₁ s₂) p = PaperLib.TitsSystem.rankOneParam T s₁ + 1 := by
  rw [lineCount, ← Nat.card_congr (residueLineEquiv hne p),
    natCard_chamberResidue_singleton,
    PaperLib.TitsSystem.index_subgroupB_subgroupOf_standardParabolic_singleton hs₁, add_comm]

/-- When `s₁ ≠ s₂` and both rank-one parameters are positive, the coset geometry
`(RankTwoPoint T s₁, RankTwoLine T s₁ s₂)` has polygon order `(T.rankOneParam s₂,
T.rankOneParam s₁)`. -/
theorem hasPolygonOrder {G : Type*} [Group G] {T : TauCeti.TitsSystem G} {s₁ s₂ : T.simple}
    (hne : s₁ ≠ s₂) (hs₁ : 0 < PaperLib.TitsSystem.rankOneParam T s₁)
    (hs₂ : 0 < PaperLib.TitsSystem.rankOneParam T s₂) :
    HasPolygonOrder (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)
      (PaperLib.TitsSystem.rankOneParam T s₂) (PaperLib.TitsSystem.rankOneParam T s₁) :=
  HasPolygonOrder.of_pointCount_eq_of_lineCount_eq
    (pointCount_eq hne hs₂) (lineCount_eq hne hs₁)

/-- Line thickness: when `s₁ ≠ s₂` and `2 ≤ T.rankOneParam s₂`, every line contains at least three
pairwise distinct points. -/
theorem three_le_pointsOn {G : Type*} [Group G] {T : TauCeti.TitsSystem G} {s₁ s₂ : T.simple}
    (hne : s₁ ≠ s₂) (hs₂ : 2 ≤ PaperLib.TitsSystem.rankOneParam T s₂)
    (l : RankTwoLine T s₁ s₂) :
    ∃ p₁ p₂ p₃ : RankTwoPoint T s₁,
      p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  have hs2pos : 0 < PaperLib.TitsSystem.rankOneParam T s₂ := by omega
  have hcard : Nat.card {p : RankTwoPoint T s₁ // p ∈ l} =
      PaperLib.TitsSystem.rankOneParam T s₂ + 1 := by
    have h := pointCount_eq hne hs2pos l
    rwa [pointCount] at h
  have hfin : Finite {p : RankTwoPoint T s₁ // p ∈ l} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  have h3 : (3 : ℕ∞) ≤ ENat.card {p : RankTwoPoint T s₁ // p ∈ l} := by
    rw [@ENat.card_eq_coe_natCard _ hfin, hcard]
    exact_mod_cast (by omega : 3 ≤ PaperLib.TitsSystem.rankOneParam T s₂ + 1)
  obtain ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, ⟨p₃, hp₃⟩, h₁₂, h₁₃, h₂₃⟩ := ENat.three_le_card_iff.mp h3
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃,
    fun h ↦ h₁₂ (Subtype.ext h), fun h ↦ h₁₃ (Subtype.ext h), fun h ↦ h₂₃ (Subtype.ext h)⟩

/-- Point thickness: when `s₁ ≠ s₂` and `2 ≤ T.rankOneParam s₁`, every point lies on at least three
pairwise distinct lines. -/
theorem three_le_linesThrough {G : Type*} [Group G] {T : TauCeti.TitsSystem G} {s₁ s₂ : T.simple}
    (hne : s₁ ≠ s₂) (hs₁ : 2 ≤ PaperLib.TitsSystem.rankOneParam T s₁)
    (p : RankTwoPoint T s₁) :
    ∃ l₁ l₂ l₃ : RankTwoLine T s₁ s₂,
      p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := by
  have hs1pos : 0 < PaperLib.TitsSystem.rankOneParam T s₁ := by omega
  have hcard : Nat.card {l : RankTwoLine T s₁ s₂ // p ∈ l} =
      PaperLib.TitsSystem.rankOneParam T s₁ + 1 := by
    have h := lineCount_eq hne hs1pos p
    rwa [lineCount] at h
  have hfin : Finite {l : RankTwoLine T s₁ s₂ // p ∈ l} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  have h3 : (3 : ℕ∞) ≤ ENat.card {l : RankTwoLine T s₁ s₂ // p ∈ l} := by
    rw [@ENat.card_eq_coe_natCard _ hfin, hcard]
    exact_mod_cast (by omega : 3 ≤ PaperLib.TitsSystem.rankOneParam T s₁ + 1)
  obtain ⟨⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩, ⟨l₃, hl₃⟩, h₁₂, h₁₃, h₂₃⟩ := ENat.three_le_card_iff.mp h3
  exact ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃,
    fun h ↦ h₁₂ (Subtype.ext h), fun h ↦ h₁₃ (Subtype.ext h), fun h ↦ h₂₃ (Subtype.ext h)⟩

end RankTwoPoint

end PolygonOrder

/-! ### Section 4: Levi Incidence Graph Connectedness, Diameter, and Girth -/

section LeviGeometry

section WalkGalleryPrimitives

private def simpOf {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    (s₁ s₂ : T.simple) : Bool → T.simple
  | false => s₁
  | true => s₂

private lemma simpOf_false {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    (s₁ s₂ : T.simple) : simpOf s₁ s₂ false = s₁ := rfl

private lemma simpOf_true {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    (s₁ s₂ : T.simple) : simpOf s₁ s₂ true = s₂ := rfl

private noncomputable def leviVtx {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    (s₁ s₂ : T.simple) : Bool → G ⧸ T.subgroupB →
    RankTwoPoint T s₁ ⊕ RankTwoLine T s₁ s₂
  | false, c => Sum.inl ⟨PaperLib.TitsSystem.residueProj T {s₁} c⟩
  | true, c => Sum.inr ⟨PaperLib.TitsSystem.residueProj T {s₂} c⟩

private lemma leviVtx_adj_not {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    (s₁ s₂ : T.simple) (b : Bool) (c : G ⧸ T.subgroupB) :
    (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).Adj
      (leviVtx s₁ s₂ b c) (leviVtx s₁ s₂ (!b) c) := by
  cases b
  · exact leviGraph_adj_inl_inr.mpr ⟨c, rfl, rfl⟩
  · exact leviGraph_adj_inr_inl.mpr ⟨c, rfl, rfl⟩

private lemma leviVtx_eq_of_isPanelAdj {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    (s₁ s₂ : T.simple) (b : Bool) {c c' : G ⧸ T.subgroupB}
    (hadj : PaperLib.TitsSystem.IsPanelAdj T (simpOf s₁ s₂ b) c c') :
    leviVtx s₁ s₂ b c = leviVtx s₁ s₂ b c' := by
  rw [PaperLib.TitsSystem.isPanelAdj_iff T] at hadj
  cases b
  · simp only [leviVtx, Sum.inl.injEq, RankTwoPoint.ext_iff]
    exact (PaperLib.TitsSystem.residueProj_singleton_eq_iff T s₁ c c').mpr (Or.inr hadj)
  · simp only [leviVtx, Sum.inr.injEq, RankTwoLine.ext_iff]
    exact (PaperLib.TitsSystem.residueProj_singleton_eq_iff T s₂ c c').mpr (Or.inr hadj)

private lemma isPanelAdj_of_leviVtx_eq_ne {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    {s₁ s₂ : T.simple} (_hne : s₁ ≠ s₂) (b : Bool) {c c' : G ⧸ T.subgroupB}
    (heq : leviVtx s₁ s₂ b c = leviVtx s₁ s₂ b c')
    (hne' : leviVtx s₁ s₂ (!b) c ≠ leviVtx s₁ s₂ (!b) c') :
    PaperLib.TitsSystem.IsPanelAdj T (simpOf s₁ s₂ b) c c' := by
  rw [PaperLib.TitsSystem.isPanelAdj_iff T]
  cases b
  · simp only [leviVtx, Sum.inl.injEq, RankTwoPoint.ext_iff] at heq
    rcases (PaperLib.TitsSystem.residueProj_singleton_eq_iff T s₁ c c').mp heq with h1 | hs
    · exfalso
      have hc : c = c' := (PaperLib.TitsSystem.weylDist_eq_one_iff T).mp h1
      exact hne' (by simp [hc])
    · exact hs
  · simp only [leviVtx, Sum.inr.injEq, RankTwoLine.ext_iff] at heq
    rcases (PaperLib.TitsSystem.residueProj_singleton_eq_iff T s₂ c c').mp heq with h1 | hs
    · exfalso
      have hc : c = c' := (PaperLib.TitsSystem.weylDist_eq_one_iff T).mp h1
      exact hne' (by simp [hc])
    · exact hs

private def altList {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    (s₁ s₂ : T.simple) : Bool → ℕ → List T.simple
  | _, 0 => []
  | b, k + 1 => simpOf s₁ s₂ b :: altList s₁ s₂ (!b) k

@[simp]
private lemma altList_length {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    (s₁ s₂ : T.simple) (b : Bool) (k : ℕ) : (altList s₁ s₂ b k).length = k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [altList, ih]

private lemma altList_eq_alternatingWord {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    (s₁ s₂ : T.simple) (b : Bool) (k : ℕ) :
    altList s₁ s₂ b k =
      CoxeterSystem.alternatingWord (if Even k then simpOf s₁ s₂ b else simpOf s₁ s₂ (!b))
        (if Even k then simpOf s₁ s₂ (!b) else simpOf s₁ s₂ b) k := by
  induction k generalizing b with
  | zero => simp [altList, CoxeterSystem.alternatingWord]
  | succ k ih =>
    rw [altList, ih (!b)]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [CoxeterSystem.alternatingWord_succ']
      simp [hk, hk1]
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [CoxeterSystem.alternatingWord_succ']
      simp [hk, hk1]

private lemma alternatingWord_eq_altList_or {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    {s₁ s₂ : T.simple} (b : Bool) (r : ℕ) {ω : List T.simple}
    (h : ω = CoxeterSystem.alternatingWord s₁ s₂ r ∨
         ω = CoxeterSystem.alternatingWord s₂ s₁ r) :
    ω = altList s₁ s₂ b r ∨ ω = altList s₁ s₂ (!b) r := by
  have hb1 := altList_eq_alternatingWord s₁ s₂ b r
  have hb2 := altList_eq_alternatingWord s₁ s₂ (!b) r
  cases b <;> by_cases hr : Even r <;>
    simp only [Bool.not_false, Bool.not_true, simpOf_false, simpOf_true, hr, ↓reduceIte] at hb1 hb2
  · rw [← hb1, ← hb2] at h; exact h
  · rw [← hb1, ← hb2] at h; exact h.symm
  · rw [← hb1, ← hb2] at h; exact h.symm
  · rw [← hb1, ← hb2] at h; exact h

private lemma isReduced_altList_of_le {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂)
    (hm : 0 < orderOf ((s₁ : T.WeylGroup) * s₂)) (b : Bool) {k : ℕ}
    (hk : k ≤ orderOf ((s₁ : T.WeylGroup) * s₂)) :
    T.coxeterSystem.IsReduced (altList s₁ s₂ b k) := by
  rw [altList_eq_alternatingWord]
  split_ifs
  · cases b
    · exact isReduced_alternatingWord_of_le T hne hcover hm hk
    · exact isReduced_alternatingWord_of_le T hne.symm (fun s ↦ (hcover s).symm)
        (by rw [orderOf_swap_simple]; exact hm) (by rw [orderOf_swap_simple]; exact hk)
  · cases b
    · exact isReduced_alternatingWord_of_le T hne.symm (fun s ↦ (hcover s).symm)
        (by rw [orderOf_swap_simple]; exact hm) (by rw [orderOf_swap_simple]; exact hk)
    · exact isReduced_alternatingWord_of_le T hne hcover hm hk

private lemma wordProd_altList_ne_of_lt {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂)
    (hm : 0 < orderOf ((s₁ : T.WeylGroup) * s₂)) (b : Bool) {k : ℕ}
    (hk0 : 0 < k) (hkm : k < orderOf ((s₁ : T.WeylGroup) * s₂)) :
    T.coxeterSystem.wordProd (altList s₁ s₂ b k) ≠
      T.coxeterSystem.wordProd (altList s₁ s₂ (!b) k) := by
  rw [altList_eq_alternatingWord, altList_eq_alternatingWord]
  split_ifs
  · cases b
    · exact wordProd_alternatingWord_ne_of_lt T hne hcover hm hk0 hkm
    · exact wordProd_alternatingWord_ne_of_lt T hne.symm (fun s ↦ (hcover s).symm)
        (by rw [orderOf_swap_simple]; exact hm) hk0 (by rw [orderOf_swap_simple]; exact hkm)
  · cases b
    · exact wordProd_alternatingWord_ne_of_lt T hne.symm (fun s ↦ (hcover s).symm)
        (by rw [orderOf_swap_simple]; exact hm) hk0 (by rw [orderOf_swap_simple]; exact hkm)
    · exact wordProd_alternatingWord_ne_of_lt T hne hcover hm hk0 hkm

private def endBool (b : Bool) : ℕ → Bool
  | 0 => b
  | k + 1 => endBool (!b) k

private lemma walk_of_strictGallery_altList {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    (s₁ s₂ : T.simple) :
    ∀ (r : ℕ) (b : Bool) (c₀ c₁ : G ⧸ T.subgroupB) (γ : List (G ⧸ T.subgroupB)),
      T.coxeterSystem.IsStrictGalleryChain T.titsDist (altList s₁ s₂ (!b) r) c₀ c₁ γ →
      ∃ w : (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).Walk
          (leviVtx s₁ s₂ b c₀) (leviVtx s₁ s₂ (endBool b r) c₁), w.length = r
  | 0, b, c₀, c₁, γ, hγ => by
    rw [altList, CoxeterSystem.isStrictGalleryChain_nil] at hγ
    rcases hγ with ⟨-, rfl⟩
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | r + 1, b, c₀, c₁, γ, hγ => by
    rw [altList, CoxeterSystem.isStrictGalleryChain_cons] at hγ
    rcases hγ with ⟨d, γ', -, hc₀d, hγ'⟩
    have hc₀d' : PaperLib.TitsSystem.IsPanelAdj T (simpOf s₁ s₂ (!b)) c₀ d :=
      (isPanelAdj_iff_simpleAdj T _ c₀ d).mpr hc₀d
    have heq : leviVtx s₁ s₂ (!b) c₀ = leviVtx s₁ s₂ (!b) d :=
      leviVtx_eq_of_isPanelAdj s₁ s₂ (!b) hc₀d'
    have hadj : (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).Adj
        (leviVtx s₁ s₂ b c₀) (leviVtx s₁ s₂ (!b) d) :=
      heq ▸ leviVtx_adj_not s₁ s₂ b c₀
    obtain ⟨w', hw'⟩ := walk_of_strictGallery_altList s₁ s₂ r (!b) d c₁ γ' hγ'
    change ∃ w : (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).Walk
        (leviVtx s₁ s₂ b c₀) (leviVtx s₁ s₂ (endBool (!b) r) c₁), w.length = r + 1
    exact ⟨SimpleGraph.Walk.cons hadj w', by simp [hw']⟩

private lemma exists_longest_head_eq {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂)
    (hm : 1 ≤ orderOf ((s₁ : T.WeylGroup) * s₂)) (w : T.WeylGroup)
    (hw : T.coxeterSystem.length w = orderOf ((s₁ : T.WeylGroup) * s₂))
    (x : T.simple) :
    ∃ ω : List T.simple, T.coxeterSystem.IsReduced ω ∧
      T.coxeterSystem.wordProd ω = w ∧ ω.head? = some x := by
  set cs := T.coxeterSystem
  set m := orderOf ((s₁ : T.WeylGroup) * s₂)
  obtain ⟨ω₀, hred₀, hprod₀⟩ := cs.exists_isReduced w
  have hlen₀ : ω₀.length = m := by rw [← hred₀.eq, ← hprod₀, hw]
  have hbraid : cs.wordProd (CoxeterSystem.alternatingWord s₁ s₂ m) =
      cs.wordProd (CoxeterSystem.alternatingWord s₂ s₁ m) := by
    have hb := cs.wordProd_braidWord_eq s₁ s₂
    simpa only [CoxeterSystem.braidWord, T.coxeterMatrix_apply, orderOf_swap_simple] using hb
  have heq_both : cs.wordProd (CoxeterSystem.alternatingWord s₁ s₂ m) = w ∧
      cs.wordProd (CoxeterSystem.alternatingWord s₂ s₁ m) = w := by
    rcases cs.eq_alternatingWord_or_of_isReduced hred₀ (fun j _ ↦ hcover j) with hA | hB
    · rw [hlen₀] at hA
      have h1 : cs.wordProd (CoxeterSystem.alternatingWord s₁ s₂ m) = w := hA ▸ hprod₀.symm
      exact ⟨h1, hbraid.symm.trans h1⟩
    · rw [hlen₀] at hB
      have h2 : cs.wordProd (CoxeterSystem.alternatingWord s₂ s₁ m) = w := hB ▸ hprod₀.symm
      exact ⟨hbraid.trans h2, h2⟩
  have hred1 := isReduced_alternatingWord_of_le T hne hcover hm le_rfl
  have hred2 := isReduced_alternatingWord_of_le T hne.symm (fun s ↦ (hcover s).symm)
    (by rw [orderOf_swap_simple]; exact hm) (by rw [orderOf_swap_simple])
  have hm_ne : m ≠ 0 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  rcases hcover x with hx | hx
  · by_cases hk_even : Even k
    · refine ⟨CoxeterSystem.alternatingWord s₂ s₁ m, hred2, heq_both.2, ?_⟩
      rw [hk, CoxeterSystem.alternatingWord_succ']
      simp [hk_even, hx]
    · refine ⟨CoxeterSystem.alternatingWord s₁ s₂ m, hred1, heq_both.1, ?_⟩
      rw [hk, CoxeterSystem.alternatingWord_succ']
      simp [hk_even, hx]
  · by_cases hk_even : Even k
    · refine ⟨CoxeterSystem.alternatingWord s₁ s₂ m, hred1, heq_both.1, ?_⟩
      rw [hk, CoxeterSystem.alternatingWord_succ']
      simp [hk_even, hx]
    · refine ⟨CoxeterSystem.alternatingWord s₂ s₁ m, hred2, heq_both.2, ?_⟩
      rw [hk, CoxeterSystem.alternatingWord_succ']
      simp [hk_even, hx]

private lemma exists_walk_le_of_rankTwo {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂)
    (hm : 3 ≤ orderOf ((s₁ : T.WeylGroup) * s₂))
    (u v : RankTwoPoint T s₁ ⊕ RankTwoLine T s₁ s₂) :
    ∃ w : (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).Walk u v,
      w.length ≤ orderOf ((s₁ : T.WeylGroup) * s₂) := by
  classical
  set cs := T.coxeterSystem
  set m := orderOf ((s₁ : T.WeylGroup) * s₂)
  let sideOf : RankTwoPoint T s₁ ⊕ RankTwoLine T s₁ s₂ → Bool
    | Sum.inl _ => false
    | Sum.inr _ => true
  let over (x : RankTwoPoint T s₁ ⊕ RankTwoLine T s₁ s₂) (c : G ⧸ T.subgroupB) : Prop :=
    leviVtx s₁ s₂ (sideOf x) c = x
  have hover_ne (x : RankTwoPoint T s₁ ⊕ RankTwoLine T s₁ s₂) : ∃ c, over x c := by
    rcases x with p | l
    · obtain ⟨c, hc⟩ := PaperLib.TitsSystem.residueProj_surjective T {s₁} p.coset
      exact ⟨c, by simp [over, sideOf, leviVtx, hc]⟩
    · obtain ⟨c, hc⟩ := PaperLib.TitsSystem.residueProj_surjective T {s₂} l.coset
      exact ⟨c, by simp [over, sideOf, leviVtx, hc]⟩
  let D : Set ℕ :=
    {r | ∃ c₀ c₁, over u c₀ ∧ over v c₁ ∧ PaperLib.TitsSystem.galleryDist T c₀ c₁ = r}
  have hDne : D.Nonempty := by
    obtain ⟨c₀, hc₀⟩ := hover_ne u
    obtain ⟨c₁, hc₁⟩ := hover_ne v
    exact ⟨PaperLib.TitsSystem.galleryDist T c₀ c₁, c₀, c₁, hc₀, hc₁, rfl⟩
  let r := Nat.find hDne
  obtain ⟨c₀, c₁, hc₀, hc₁, hr⟩ := Nat.find_spec hDne
  have hrmin : ∀ c₀' c₁', over u c₀' → over v c₁' →
      r ≤ PaperLib.TitsSystem.galleryDist T c₀' c₁' :=
    fun c₀' c₁' h₀ h₁ ↦ Nat.find_min' hDne ⟨c₀', c₁', h₀, h₁, rfl⟩
  have hno_left :
      ¬ cs.IsLeftDescent (PaperLib.TitsSystem.weylDist T c₀ c₁) (simpOf s₁ s₂ (sideOf u)) := by
    intro hdesc
    have hlt : T.coxeterSystem.length
        ((simpOf s₁ s₂ (sideOf u) : T.WeylGroup) * PaperLib.TitsSystem.weylDist T c₀ c₁) <
        T.coxeterSystem.length (PaperLib.TitsSystem.weylDist T c₀ c₁) := by
      have h := cs.isLeftDescent_iff.mp hdesc
      rw [T.coxeterSystem_simple] at h
      exact Nat.lt_of_add_one_le h.le
    obtain ⟨c₀', hc₀'c₀, hc₀'c₁⟩ :=
      PaperLib.TitsSystem.exists_isPanelAdj_and_weylDist_eq_mul_of_length_lt T
        (simpOf s₁ s₂ (sideOf u)) c₀ c₁ rfl hlt
    have hc₀' : over u c₀' :=
      (leviVtx_eq_of_isPanelAdj s₁ s₂ (sideOf u) hc₀'c₀).trans hc₀
    have hle := hrmin c₀' c₁ hc₀' hc₁
    rw [PaperLib.TitsSystem.galleryDist_def T, hc₀'c₁] at hle
    rw [PaperLib.TitsSystem.galleryDist_def T] at hr
    omega
  have hr_lt : r < m := by
    have hle_m := le_orderOf_length_of_rankTwo T hne hcover (by omega)
      (PaperLib.TitsSystem.weylDist T c₀ c₁)
    rw [PaperLib.TitsSystem.galleryDist_def T] at hr
    rcases Nat.lt_or_eq_of_le (hr ▸ hle_m) with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨ω₀, hω₀red, hω₀prod, hhead⟩ := exists_longest_head_eq T hne hcover (by omega)
        (PaperLib.TitsSystem.weylDist T c₀ c₁) (hr.trans heq) (simpOf s₁ s₂ (sideOf u))
      cases ω₀ with
      | nil => simp at hhead
      | cons x₀ xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hdesc : cs.IsLeftDescent (PaperLib.TitsSystem.weylDist T c₀ c₁)
            (simpOf s₁ s₂ (sideOf u)) := by
          change cs.length (cs.simple (simpOf s₁ s₂ (sideOf u)) *
              PaperLib.TitsSystem.weylDist T c₀ c₁) <
            cs.length (PaperLib.TitsSystem.weylDist T c₀ c₁)
          conv_lhs => rw [← hω₀prod, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
          conv_rhs => rw [← hω₀prod, hω₀red.eq, List.length_cons]
          exact Nat.lt_succ_of_le (cs.length_wordProd_le xs)
        exact hno_left hdesc
  have halt : ∃ ω, cs.IsReduced ω ∧ ω = altList s₁ s₂ (!(sideOf u)) r ∧
      cs.wordProd ω = T.titsDist c₀ c₁ := by
    rw [← weylDist_eq_titsDist]
    by_cases hr0 : r = 0
    · have hlen0 : cs.length (PaperLib.TitsSystem.weylDist T c₀ c₁) = 0 := by
        rw [← PaperLib.TitsSystem.galleryDist_def T, hr]; exact hr0
      have hw1 : PaperLib.TitsSystem.weylDist T c₀ c₁ = 1 := cs.length_eq_zero_iff.mp hlen0
      refine ⟨[], by simp [CoxeterSystem.IsReduced], by simp [hr0, altList], by simp [hw1]⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced (PaperLib.TitsSystem.weylDist T c₀ c₁)
      rw [PaperLib.TitsSystem.galleryDist_def T] at hr
      have hωlen : ω.length = r := by rw [← hred.eq, ← hprod, hr]
      rcases alternatingWord_eq_altList_or (sideOf u) r
          (by simpa [hωlen] using cs.eq_alternatingWord_or_of_isReduced hred (fun j _ ↦ hcover j))
          with hA | hB
      · exfalso
        rw [hk, altList] at hA
        have hdesc : cs.IsLeftDescent (PaperLib.TitsSystem.weylDist T c₀ c₁)
            (simpOf s₁ s₂ (sideOf u)) := by
          change cs.length (cs.simple (simpOf s₁ s₂ (sideOf u)) *
              PaperLib.TitsSystem.weylDist T c₀ c₁) <
            cs.length (PaperLib.TitsSystem.weylDist T c₀ c₁)
          conv_lhs => rw [hprod, hA, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
          conv_rhs => rw [hprod, hred.eq, hA, List.length_cons]
          exact Nat.lt_succ_of_le (cs.length_wordProd_le _)
        exact hno_left hdesc
      · exact ⟨ω, hred, hB, hprod.symm⟩
  obtain ⟨ω, hred, rfl, hprod⟩ := halt
  obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hred hprod
  obtain ⟨w₁, hw₁⟩ := walk_of_strictGallery_altList s₁ s₂ r (sideOf u) c₀ c₁ γ hγ
  by_cases hside : endBool (sideOf u) r = sideOf v
  · refine ⟨w₁.copy hc₀ (by rw [hside, hc₁]), by simp [hw₁]; omega⟩
  · have hnot : (!endBool (sideOf u) r) = sideOf v := by
      cases h1 : endBool (sideOf u) r <;> cases h2 : sideOf v <;> simp_all
    have hadj : (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).Adj
        (leviVtx s₁ s₂ (endBool (sideOf u) r) c₁) v := by
      rw [← hc₁, ← hnot]
      exact leviVtx_adj_not s₁ s₂ (endBool (sideOf u) r) c₁
    exact ⟨(w₁.copy hc₀ rfl).concat hadj, by simp [hw₁]; omega⟩

end WalkGalleryPrimitives

section GirthAndDiameter

private def vtxColor {P L : Type*} : P ⊕ L → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

private lemma vtxColor_getVert {P L : Type*} [Membership P L] {u v : P ⊕ L}
    (w : (leviGraph P L).Walk u v) :
    ∀ t ≤ w.length, vtxColor (w.getVert t) = if Even t then vtxColor u else !(vtxColor u) := by
  induction w with
  | nil =>
    intro t ht
    rw [SimpleGraph.Walk.length_nil] at ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp
  | @cons x y z hadj q ih =>
    intro t ht
    cases t with
    | zero => simp
    | succ t =>
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons] at ht ⊢
      rw [ih t (by omega)]
      have hflip : vtxColor y = !(vtxColor x) := by
        rcases x with p | l <;> rcases y with p' | l'
        · exact False.elim hadj
        · rfl
        · rfl
        · exact False.elim hadj
      simp only [hflip, Nat.even_add_one]
      split_ifs <;> simp

private lemma adj_exists_chamber {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    {s₁ s₂ : T.simple} {x y : RankTwoPoint T s₁ ⊕ RankTwoLine T s₁ s₂}
    (hadj : (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).Adj x y) :
    ∃ c : G ⧸ T.subgroupB,
      leviVtx s₁ s₂ (vtxColor x) c = x ∧ leviVtx s₁ s₂ (vtxColor y) c = y := by
  rcases x with p | l <;> rcases y with p' | l'
  · exact False.elim hadj
  · obtain ⟨c, hc₁, hc₂⟩ := leviGraph_adj_inl_inr.mp hadj
    exact ⟨c, by simp [vtxColor, leviVtx, hc₁], by simp [vtxColor, leviVtx, hc₂]⟩
  · obtain ⟨c, hc₁, hc₂⟩ := leviGraph_adj_inr_inl.mp hadj
    exact ⟨c, by simp [vtxColor, leviVtx, hc₂], by simp [vtxColor, leviVtx, hc₁]⟩
  · exact False.elim hadj

private lemma two_mul_le_egirth_of_rankTwo {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂)
    (hm : 3 ≤ orderOf ((s₁ : T.WeylGroup) * s₂)) :
    (2 * orderOf ((s₁ : T.WeylGroup) * s₂) : ℕ∞) ≤
      (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).egirth := by
  classical
  set m := orderOf ((s₁ : T.WeylGroup) * s₂)
  refine SimpleGraph.le_egirth.mpr fun u₀ w hw ↦ ?_
  change ((2 * m : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
  rw [Nat.cast_le]
  by_contra! hlt
  obtain ⟨k, hk⟩ := even_length_of_isCycle_leviGraph hw
  have hk4 := four_le_length_of_isCycle_leviGraph hw
  have hk2 : 2 ≤ k := by omega
  have hkm : k < m := by omega
  have hwlen : w.length = 2 * k := by omega
  let b₀ : Bool := vtxColor u₀
  let colorAt (t : ℕ) : Bool := if Even t then b₀ else !b₀
  have hcolor (t : ℕ) (ht : t ≤ 2 * k) : vtxColor (w.getVert t) = colorAt t :=
    vtxColor_getVert w t (hwlen ▸ ht)
  have hadj_edge (t : ℕ) (ht : t < 2 * k) :
      ∃ c : G ⧸ T.subgroupB,
        leviVtx s₁ s₂ (colorAt t) c = w.getVert t ∧
        leviVtx s₁ s₂ (colorAt (t + 1)) c = w.getVert (t + 1) := by
    have hadj : (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).Adj
        (w.getVert t) (w.getVert (t + 1)) := w.adj_getVert_succ (by omega)
    obtain ⟨c, hc₁, hc₂⟩ := adj_exists_chamber hadj
    rw [hcolor t (by omega)] at hc₁
    rw [hcolor (t + 1) (by omega)] at hc₂
    exact ⟨c, hc₁, hc₂⟩
  let d : ℕ → G ⧸ T.subgroupB := fun t ↦
    if ht : t < 2 * k then (hadj_edge t ht).choose
    else (hadj_edge 0 (by omega)).choose
  have hd_left {t : ℕ} (ht : t < 2 * k) :
      leviVtx s₁ s₂ (colorAt t) (d t) = w.getVert t := by
    simp only [d, ht, ↓reduceDIte]
    exact (hadj_edge t ht).choose_spec.1
  have hd_right {t : ℕ} (ht : t < 2 * k) :
      leviVtx s₁ s₂ (colorAt (t + 1)) (d t) = w.getVert (t + 1) := by
    simp only [d, ht, ↓reduceDIte]
    exact (hadj_edge t ht).choose_spec.2
  have hd_wrap : d (2 * k) = d 0 := by simp [d]
  have hcolor_not (t : ℕ) : (!colorAt (t + 1)) = colorAt t := by
    simp only [colorAt, Nat.even_add_one]
    split_ifs <;> simp
  have hstep {t : ℕ} (ht : t < 2 * k) :
      PaperLib.TitsSystem.IsPanelAdj T (simpOf s₁ s₂ (colorAt (t + 1))) (d t) (d (t + 1)) := by
    apply isPanelAdj_of_leviVtx_eq_ne hne (colorAt (t + 1))
    · by_cases ht1 : t + 1 < 2 * k
      · rw [hd_right ht, hd_left ht1]
      · have ht_eq : t + 1 = 2 * k := by omega
        have hcol2k : colorAt (2 * k) = colorAt 0 := by
          simp only [colorAt, show Even (2 * k) from ⟨k, two_mul k⟩, Even.zero, ↓reduceIte]
        rw [hd_right ht, ht_eq, hd_wrap, hcol2k, hd_left (by omega : 0 < 2 * k), ← hwlen,
          w.getVert_length, w.getVert_zero]
    · rw [hcolor_not t]
      by_cases ht1 : t + 1 < 2 * k
      · have hnot : colorAt t = colorAt (t + 1 + 1) := by
          simp only [colorAt, Nat.even_add_one]
          split_ifs <;> simp
        rw [hd_left ht, hnot, hd_right ht1]
        have hne_v := hw.getVert_sub_one_ne_getVert_add_one (i := t + 1) (by omega)
        simpa only [Nat.add_sub_cancel] using hne_v
      · have ht_eq : t = 2 * k - 1 := by omega
        have hcol_odd : colorAt (2 * k - 1) = colorAt 1 := by
          have hne_even : ¬ Even (2 * k - 1) := by rw [Nat.even_iff]; omega
          have h1 : ¬ Even 1 := by decide
          simp only [colorAt, hne_even, h1, ↓reduceIte]
        rw [hd_left ht, show t + 1 = 2 * k by omega, hd_wrap, ht_eq, hcol_odd,
          hd_right (by omega : 0 < 2 * k)]
        rw [show (0 + 1 : ℕ) = 1 by rfl, show w.getVert 1 = w.snd from by simp,
          show w.getVert (2 * k - 1) = w.penultimate from by rw [← hwlen]]
        exact hw.snd_ne_penultimate.symm
  have hfwd : ∀ len a : ℕ, a + len ≤ 2 * k →
      ∃ γ, T.coxeterSystem.IsStrictGalleryChain T.titsDist
        (altList s₁ s₂ (colorAt (a + 1)) len) (d a) (d (a + len)) γ := by
    intro len
    induction len with
    | zero =>
      intro a _
      refine ⟨[d a], ?_⟩
      rw [altList, CoxeterSystem.isStrictGalleryChain_nil]
      exact ⟨rfl, rfl⟩
    | succ len ih =>
      intro a ha
      obtain ⟨γ', hγ'⟩ := ih (a + 1) (by omega)
      have hcolor_step : colorAt (a + 1 + 1) = (!colorAt (a + 1)) := by
        simp only [colorAt, Nat.even_add_one]
        split_ifs <;> simp
      rw [hcolor_step] at hγ'
      have ha1 : T.coxeterSystem.SimpleAdj T.titsDist (simpOf s₁ s₂ (colorAt (a + 1)))
          (d a) (d (a + 1)) := (isPanelAdj_iff_simpleAdj T _ _ _).mp (hstep (by omega))
      refine ⟨d a :: γ', ?_⟩
      rw [altList, CoxeterSystem.isStrictGalleryChain_cons]
      refine ⟨d (a + 1), γ', rfl, ha1, ?_⟩
      simpa [add_assoc, Nat.add_comm 1 len] using hγ'
  have hbwd : ∀ len b : ℕ, b + len ≤ 2 * k →
      ∃ γ, T.coxeterSystem.IsStrictGalleryChain T.titsDist
        (altList s₁ s₂ (colorAt (b + len)) len) (d (b + len)) (d b) γ := by
    intro len
    induction len with
    | zero =>
      intro b _
      refine ⟨[d b], ?_⟩
      rw [altList, CoxeterSystem.isStrictGalleryChain_nil]
      exact ⟨rfl, rfl⟩
    | succ len ih =>
      intro b hb
      obtain ⟨γ', hγ'⟩ := ih b (by omega)
      have hcolor_step : (!colorAt (b + len + 1)) = colorAt (b + len) :=
        hcolor_not (b + len)
      rw [← hcolor_step] at hγ'
      have hstep_bwd : T.coxeterSystem.SimpleAdj T.titsDist (simpOf s₁ s₂ (colorAt (b + len + 1)))
          (d (b + len + 1)) (d (b + len)) :=
        (isPanelAdj_iff_simpleAdj T _ _ _).mp (hstep (by omega)).symm
      refine ⟨d (b + len + 1) :: γ', ?_⟩
      rw [← add_assoc, altList, CoxeterSystem.isStrictGalleryChain_cons]
      exact ⟨d (b + len), γ', rfl, hstep_bwd, hγ'⟩
  obtain ⟨γ₁, hγ₁⟩ := hfwd k 0 (by omega)
  obtain ⟨γ₂, hγ₂⟩ := hbwd k k (by omega)
  have hc₁ : colorAt (0 + 1) = !b₀ := by simp [colorAt]
  have hc₂ : colorAt (k + k) = b₀ := by
    simp only [colorAt, show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte]
  rw [hc₁, zero_add] at hγ₁
  rw [hc₂, show k + k = 2 * k by omega, hd_wrap] at hγ₂
  have hred1 := isReduced_altList_of_le T hne hcover (by omega) (!b₀) hkm.le
  have hred2 := isReduced_altList_of_le T hne hcover (by omega) b₀ hkm.le
  have hdist1 := T.coxeterSystem.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced hred1 hγ₁
  have hdist2 := T.coxeterSystem.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced hred2 hγ₂
  have hne_wp := wordProd_altList_ne_of_lt T hne hcover (by omega) (!b₀) (by omega) hkm
  rw [Bool.not_not] at hne_wp
  exact hne_wp (hdist1.symm.trans hdist2)

private lemma altN_even_mul {G : Type*} [Group G] {T : TauCeti.TitsSystem G}
    (n₁ n₂ : T.subgroupN) :
    let altN : ℕ → T.subgroupN := fun t ↦ Nat.rec 1
      (fun k acc ↦ acc * (if Even k then n₁ else n₂)) t
    (∀ d : ℕ, altN (2 * d) = (n₁ * n₂) ^ d) ∧
    (∀ i d : ℕ, altN (i + 2 * d) =
      altN i * (if Even i then (n₁ * n₂) ^ d else (n₂ * n₁) ^ d)) := by
  intro altN
  have hstep (t : ℕ) : altN (t + 1) = altN t * (if Even t then n₁ else n₂) := rfl
  have h2 (i d : ℕ) : altN (i + 2 * d) =
      altN i * (if Even i then (n₁ * n₂) ^ d else (n₂ * n₁) ^ d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hstep (i + 2 * d + 1)
      have h2 := hstep (i + 2 * d)
      rw [show i + 2 * (d + 1) = (i + 2 * d + 1) + 1 by omega, h1, h2, ih]
      have hpar1 : Even (i + 2 * d) ↔ Even i := by simp [Nat.even_add]
      have hpar2 : Even (i + 2 * d + 1) ↔ ¬ Even i := by
        rw [Nat.even_add_one, hpar1]
      by_cases hi : Even i <;> simp [hi, hpar1, hpar2, pow_succ, mul_assoc]
  exact ⟨fun d ↦ by simpa [altN] using h2 0 d, h2⟩

private def rankTwoCycWalk {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ t : ℕ, G.Adj (v t) (v (t + 1))) : ∀ d : ℕ, G.Walk (v 0) (v d)
  | 0 => SimpleGraph.Walk.nil
  | d + 1 => (rankTwoCycWalk v hadj d).concat (hadj d)

private lemma rankTwoCycWalk_length {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ t : ℕ, G.Adj (v t) (v (t + 1))) (d : ℕ) :
    (rankTwoCycWalk v hadj d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [rankTwoCycWalk, ih]

private lemma rankTwoCycWalk_getVert {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ t : ℕ, G.Adj (v t) (v (t + 1))) (d t : ℕ) (ht : t ≤ d) :
    (rankTwoCycWalk v hadj d).getVert t = v t := by
  induction d generalizing t with
  | zero =>
    have : t = 0 := by omega
    subst this; rfl
  | succ d ih =>
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simpa only [rankTwoCycWalk_length] using
        (rankTwoCycWalk v hadj (d + 1)).getVert_length
    · have hle : t ≤ (rankTwoCycWalk v hadj d).length := by
        rw [rankTwoCycWalk_length]
        omega
      rw [rankTwoCycWalk, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
      simp only [hle, ↓reduceIte]
      exact ih t (Nat.lt_succ_iff.mp hlt)

private lemma egirth_and_ediam_of_rankTwo {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂)
    (hm : 3 ≤ orderOf ((s₁ : T.WeylGroup) * s₂)) :
    (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).Connected ∧
    (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).ediam =
      orderOf ((s₁ : T.WeylGroup) * s₂) ∧
    (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).egirth =
      (2 * orderOf ((s₁ : T.WeylGroup) * s₂) : ℕ) := by
  set m := orderOf ((s₁ : T.WeylGroup) * s₂)
  set LG := leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)
  have : Nonempty (RankTwoPoint T s₁ ⊕ RankTwoLine T s₁ s₂) :=
    ⟨Sum.inl ⟨((1 : G) : G ⧸ T.standardParabolic {s₁})⟩⟩
  have hconn : LG.Connected := by
    refine SimpleGraph.Connected.mk ?_
    intro u v
    exact ⟨(exists_walk_le_of_rankTwo T hne hcover hm u v).choose⟩
  have hediam_le : LG.ediam ≤ m :=
    SimpleGraph.ediam_le_of_edist_le fun u v ↦ by
      obtain ⟨w, hw⟩ := exists_walk_le_of_rankTwo T hne hcover hm u v
      exact w.edist_le.trans (Nat.cast_le.mpr hw)
  have hegirth_ge : ((2 * m : ℕ) : ℕ∞) ≤ LG.egirth :=
    two_mul_le_egirth_of_rankTwo T hne hcover hm
  obtain ⟨n₁, hn₁⟩ := QuotientGroup.mk_surjective (s₁ : T.WeylGroup)
  obtain ⟨n₂, hn₂⟩ := QuotientGroup.mk_surjective (s₂ : T.WeylGroup)
  let altN : ℕ → T.subgroupN := fun t ↦ Nat.rec 1
    (fun k acc ↦ acc * (if Even k then n₁ else n₂)) t
  obtain ⟨halt0, halt_add⟩ := altN_even_mul n₁ n₂
  change ∀ d : ℕ, altN (2 * d) = (n₁ * n₂) ^ d at halt0
  change ∀ i d : ℕ, altN (i + 2 * d) =
    altN i * (if Even i then (n₁ * n₂) ^ d else (n₂ * n₁) ^ d) at halt_add
  let cham (t : ℕ) : G ⧸ T.subgroupB := ((altN t).1 : G ⧸ T.subgroupB)
  let cycVtx (t : ℕ) : RankTwoPoint T s₁ ⊕ RankTwoLine T s₁ s₂ :=
    leviVtx s₁ s₂ (decide (Odd t)) (cham t)
  have hcham_2m : cham (2 * m) = cham 0 := by
    dsimp [cham]
    rw [halt0 m, show altN 0 = 1 from rfl, Subgroup.coe_one, QuotientGroup.eq, mul_one]
    have hmk : (QuotientGroup.mk ((n₁ * n₂) ^ m) : T.WeylGroup) = 1 := by
      rw [QuotientGroup.mk_pow, QuotientGroup.mk_mul, hn₁, hn₂]
      exact pow_orderOf_eq_one _
    rw [QuotientGroup.eq_one_iff, T.mem_intersection] at hmk
    exact inv_mem hmk
  have hcyc_2m : cycVtx (2 * m) = cycVtx 0 := by
    dsimp [cycVtx]
    have hodd2m : ¬ Odd (2 * m) := by simp [Nat.not_odd_iff_even]
    have hodd0 : ¬ Odd (0 : ℕ) := by decide
    rw [hcham_2m]
    simp only [hodd2m, hodd0, decide_false]
  have hadj_step (t : ℕ) : LG.Adj (cycVtx t) (cycVtx (t + 1)) := by
    dsimp [cycVtx]
    have hstep_n : ((altN t).1 : G)⁻¹ * ((altN (t + 1)).1 : G) =
        (if Even t then (n₁ : G) else (n₂ : G)) := by
      change ((altN t).1 : G)⁻¹ * ((altN t * if Even t then n₁ else n₂ : T.subgroupN).1 : G) = _
      split_ifs <;> simp [Subgroup.coe_mul]
    have hwd : PaperLib.TitsSystem.weylDist T (cham t) (cham (t + 1)) =
        if Even t then (s₁ : T.WeylGroup) else s₂ := by
      rw [PaperLib.TitsSystem.weylDist_eq_iff_mem_bruhatCell T, hstep_n]
      split_ifs
      · rw [← hn₁, T.bruhatCell_mk]; exact DoubleCoset.mem_doubleCoset_self _ _ _
      · rw [← hn₂, T.bruhatCell_mk]; exact DoubleCoset.mem_doubleCoset_self _ _ _
    by_cases ht : Even t
    · have ht1 : Odd (t + 1) := ht.add_one
      have ht_nodd : ¬ Odd t := Nat.not_odd_iff_even.mpr ht
      simp only [ht_nodd, decide_false, ht1, decide_true]
      have hpa : PaperLib.TitsSystem.IsPanelAdj T s₁ (cham t) (cham (t + 1)) := by
        simp only [PaperLib.TitsSystem.isPanelAdj_iff T, hwd, ht, ↓reduceIte]
      rw [leviVtx_eq_of_isPanelAdj s₁ s₂ false hpa]
      exact leviVtx_adj_not s₁ s₂ false (cham (t + 1))
    · have ht_odd : Odd t := Nat.not_even_iff_odd.mp ht
      have ht1 : ¬ Odd (t + 1) := Nat.not_odd_iff_even.mpr (ht_odd.add_one)
      simp only [ht_odd, decide_true, ht1, decide_false]
      have hpa : PaperLib.TitsSystem.IsPanelAdj T s₂ (cham t) (cham (t + 1)) := by
        simp only [PaperLib.TitsSystem.isPanelAdj_iff T, hwd, ht, ↓reduceIte]
      rw [leviVtx_eq_of_isPanelAdj s₁ s₂ true hpa]
      exact leviVtx_adj_not s₁ s₂ true (cham (t + 1))
  let cycWalk := rankTwoCycWalk cycVtx hadj_step
  have hcycWalk_len (d : ℕ) : (cycWalk d).length = d :=
    rankTwoCycWalk_length cycVtx hadj_step d
  have hcycWalk_getVert (d t : ℕ) (ht : t ≤ d) : (cycWalk d).getVert t = cycVtx t :=
    rankTwoCycWalk_getVert cycVtx hadj_step d t ht
  let γ : LG.Walk (cycVtx 0) (cycVtx 0) := (cycWalk (2 * m)).copy rfl hcyc_2m
  have hγ_len : γ.length = 2 * m := by simp [γ, hcycWalk_len]
  have hγ_getVert (t : ℕ) (ht : t ≤ 2 * m) : γ.getVert t = cycVtx t := by
    dsimp [γ]
    rw [SimpleGraph.Walk.getVert_copy]
    exact hcycWalk_getVert (2 * m) t ht
  have hcyc_inj : ∀ i j : ℕ, 1 ≤ i → i ≤ 2 * m → 1 ≤ j → j ≤ 2 * m →
      cycVtx i = cycVtx j → i = j := by
    suffices key : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 2 * m → cycVtx i ≠ cycVtx j by
      intro i j hi₁ hi₂ hj₁ hj₂ hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (key i j hi₁ hlt hj₂ hij)
      · rfl
      · exact False.elim (key j i hj₁ hgt hi₂ hij.symm)
    intro i j hi hlt hj heq
    have hside : decide (Odd i) = decide (Odd j) := by
      by_contra hne_s
      dsimp [cycVtx] at heq
      cases h1 : decide (Odd i) <;> cases h2 : decide (Odd j) <;> simp_all [leviVtx]
    have hpar : Even i ↔ Even j := by
      simp only [decide_eq_decide, Nat.odd_iff, Nat.even_iff] at hside ⊢
      omega
    have hdiv : 2 ∣ j - i := by
      simp only [Nat.even_iff] at hpar
      omega
    obtain ⟨d, hd⟩ := hdiv
    have hj_eq : j = i + 2 * d := by omega
    have hd1 : 1 ≤ d := by omega
    have hdm : d < m := by omega
    subst hj_eq
    have hres : PaperLib.TitsSystem.weylDist T (cham i) (cham (i + 2 * d)) = 1 ∨
        PaperLib.TitsSystem.weylDist T (cham i) (cham (i + 2 * d)) =
          (simpOf s₁ s₂ (decide (Odd i)) : T.WeylGroup) := by
      rw [← PaperLib.TitsSystem.residueProj_singleton_eq_iff T]
      have hodd_add : decide (Odd (i + 2 * d)) = decide (Odd i) := by
        simp only [decide_eq_decide, Nat.odd_iff]
        omega
      dsimp [cycVtx] at heq
      rw [hodd_add] at heq
      cases hb : decide (Odd i)
      · simp only [hb, leviVtx, Sum.inl.injEq, RankTwoPoint.ext_iff] at heq
        simpa only [simpOf_false] using heq
      · simp only [hb, leviVtx, Sum.inr.injEq, RankTwoLine.ext_iff] at heq
        simpa only [simpOf_true] using heq
    have hdist_val : PaperLib.TitsSystem.weylDist T (cham i) (cham (i + 2 * d)) =
        if Even i then ((s₁ : T.WeylGroup) * s₂) ^ d else ((s₂ : T.WeylGroup) * s₁) ^ d := by
      dsimp [cham]
      rw [PaperLib.TitsSystem.weylDist_eq_iff_mem_bruhatCell T]
      have hmul_eq : ((altN i).1 : G)⁻¹ * ((altN (i + 2 * d)).1 : G) =
          ((if Even i then (n₁ * n₂) ^ d else (n₂ * n₁) ^ d : T.subgroupN) : G) := by
        rw [halt_add i d]
        split_ifs <;> simp [Subgroup.coe_mul]
      rw [hmul_eq]
      split_ifs
      · rw [← hn₁, ← hn₂, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, T.bruhatCell_mk]
        exact DoubleCoset.mem_doubleCoset_self _ _ _
      · rw [← hn₁, ← hn₂, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, T.bruhatCell_mk]
        exact DoubleCoset.mem_doubleCoset_self _ _ _
    rw [hdist_val] at hres
    rcases hres with h1 | hs
    · by_cases hi_even : Even i
      · simp only [hi_even, ↓reduceIte] at h1
        have hle := Nat.le_of_dvd hd1 (orderOf_dvd_of_pow_eq_one h1)
        omega
      · simp only [hi_even, ↓reduceIte] at h1
        have hle : orderOf ((s₂ : T.WeylGroup) * s₁) ≤ d :=
          Nat.le_of_dvd hd1 (orderOf_dvd_of_pow_eq_one h1)
        rw [orderOf_swap_simple] at hle
        omega
    · have hsimple_par : T.coxeterSystem.lengthParity
          (simpOf s₁ s₂ (decide (Odd i)) : T.WeylGroup) = Multiplicative.ofAdd (1 : ZMod 2) := by
        rw [← T.coxeterSystem_simple]
        exact T.coxeterSystem.lengthParity_simple _
      have hpow_par : T.coxeterSystem.lengthParity
          (if Even i then ((s₁ : T.WeylGroup) * s₂) ^ d
           else ((s₂ : T.WeylGroup) * s₁) ^ d) = 1 := by
        have hpar_s : ∀ a b : T.simple,
            T.coxeterSystem.lengthParity ((a : T.WeylGroup) * b) = 1 := by
          intro a b
          rw [map_mul, ← T.coxeterSystem_simple a, ← T.coxeterSystem_simple b,
            T.coxeterSystem.lengthParity_simple, T.coxeterSystem.lengthParity_simple,
            ← ofAdd_add]
          change Multiplicative.ofAdd ((1 + 1 : ZMod 2)) = 1
          have : (1 + 1 : ZMod 2) = 0 := by decide
          rw [this]; rfl
        split_ifs <;> rw [map_pow, hpar_s, one_pow]
      have hbad : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := by
        rw [← hpow_par, hs, hsimple_par]
      have h01 : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective hbad
      exact absurd h01 (by decide)
  have hγ_cyc : γ.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by rw [hγ_len]; omega⟩
    rw [← SimpleGraph.Walk.IsPath.getVert_injOn_iff]
    intro a ha b hb heq
    simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_tail, hγ_len] at ha hb
    have ha' : a ≤ 2 * m - 1 := by omega
    have hb' : b ≤ 2 * m - 1 := by omega
    have hga : γ.tail.getVert a = γ.getVert (a + 1) := SimpleGraph.Walk.getVert_tail γ
    have hgb : γ.tail.getVert b = γ.getVert (b + 1) := SimpleGraph.Walk.getVert_tail γ
    rw [hga, hgb, hγ_getVert (a + 1) (by omega), hγ_getVert (b + 1) (by omega)] at heq
    have := hcyc_inj (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega) heq
    omega
  have hegirth_le : LG.egirth ≤ ((2 * m : ℕ) : ℕ∞) := by
    simpa only [hγ_len] using hγ_cyc.egirth_le_length
  have hegirth_eq : LG.egirth = (2 * m : ℕ) := le_antisymm hegirth_le hegirth_ge
  have hediam_ge : (m : ℕ∞) ≤ LG.ediam := by
    by_contra! hlt_diam
    have hlt_dist : LG.edist (cycVtx 0) (cycVtx m) < m :=
      lt_of_le_of_lt SimpleGraph.edist_le_ediam hlt_diam
    have hreach : LG.Reachable (cycVtx 0) (cycVtx m) :=
      SimpleGraph.reachable_of_edist_ne_top (lt_of_lt_of_le hlt_dist (by simp)).ne
    obtain ⟨q, hq_path, hq_len⟩ := hreach.exists_path_of_dist
    have hq_lt : q.length < m := by
      rw [hq_len]
      have hdist_eq : (LG.dist (cycVtx 0) (cycVtx m) : ℕ∞) = LG.edist (cycVtx 0) (cycVtx m) :=
        hreach.coe_dist_eq_edist
      exact Nat.cast_lt.mp (hdist_eq ▸ hlt_dist)
    have htake_path : (γ.take m).IsPath :=
      hγ_cyc.isPath_take (by rw [hγ_len]; omega)
    let p₁ : LG.Walk (cycVtx 0) (cycVtx m) :=
      (γ.take m).copy rfl (hγ_getVert m (by omega))
    have hp₁_path : p₁.IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).mpr htake_path
    have hp₁_len : p₁.length = m := by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, hγ_len]
      exact min_eq_left (by omega)
    have hne_qp : q ≠ p₁ := fun h ↦ by
      have := congrArg SimpleGraph.Walk.length h
      rw [hp₁_len] at this
      omega
    obtain ⟨_, _, -, c, hc_cyc, hc_len⟩ :=
      hq_path.exists_isCycle_length_le_add_of_ne hp₁_path hne_qp
    have hc_ge : 2 * m ≤ c.length := Nat.cast_le.mp (hegirth_ge.trans hc_cyc.egirth_le_length)
    omega
  exact ⟨hconn, le_antisymm hediam_le hediam_ge, hegirth_eq⟩

end GirthAndDiameter

namespace RankTwoPoint

/-- In a rank-two Tits system `T` (`s₁ ≠ s₂`, `∀ s, s = s₁ ∨ s = s₂`) with
`m = orderOf ((s₁ : T.WeylGroup) * s₂) ≥ 3`, the Levi graph of
`(RankTwoPoint T s₁, RankTwoLine T s₁ s₂)` is connected. -/
theorem connected_leviGraph {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂)
    (hm : 3 ≤ orderOf ((s₁ : T.WeylGroup) * s₂)) :
    (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).Connected :=
  (egirth_and_ediam_of_rankTwo T hne hcover hm).1

/-- In a rank-two Tits system `T` (`s₁ ≠ s₂`, `∀ s, s = s₁ ∨ s = s₂`) with
`m = orderOf ((s₁ : T.WeylGroup) * s₂) ≥ 3`, the Levi graph of
`(RankTwoPoint T s₁, RankTwoLine T s₁ s₂)` has extended diameter `m`. -/
theorem ediam_leviGraph {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂)
    (hm : 3 ≤ orderOf ((s₁ : T.WeylGroup) * s₂)) :
    (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).ediam =
      orderOf ((s₁ : T.WeylGroup) * s₂) :=
  (egirth_and_ediam_of_rankTwo T hne hcover hm).2.1

/-- In a rank-two Tits system `T` (`s₁ ≠ s₂`, `∀ s, s = s₁ ∨ s = s₂`) with
`m = orderOf ((s₁ : T.WeylGroup) * s₂) ≥ 3`, the Levi graph of
`(RankTwoPoint T s₁, RankTwoLine T s₁ s₂)` has extended girth `2 * m`. -/
theorem egirth_leviGraph {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂)
    (hm : 3 ≤ orderOf ((s₁ : T.WeylGroup) * s₂)) :
    (leviGraph (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)).egirth =
      (2 * orderOf ((s₁ : T.WeylGroup) * s₂) : ℕ) :=
  (egirth_and_ediam_of_rankTwo T hne hcover hm).2.2

/-- **Rank-two Tits buildings are thick generalized polygons**: for any rank-two Tits system `T`
with `m = orderOf ((s₁ : T.WeylGroup) * s₂) ≥ 3` and `2 ≤ T.rankOneParam s₁`,
`2 ≤ T.rankOneParam s₂`, `(RankTwoPoint T s₁, RankTwoLine T s₁ s₂)` is a thick generalized `m`-gon
of polygon order `(T.rankOneParam s₂, T.rankOneParam s₁)`. -/
theorem isGeneralizedPolygon {G : Type*} [Group G] (T : TauCeti.TitsSystem G)
    {s₁ s₂ : T.simple} (hne : s₁ ≠ s₂) (hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂)
    (hm : 3 ≤ orderOf ((s₁ : T.WeylGroup) * s₂))
    (hs₁ : 2 ≤ PaperLib.TitsSystem.rankOneParam T s₁)
    (hs₂ : 2 ≤ PaperLib.TitsSystem.rankOneParam T s₂) :
    IsGeneralizedPolygon (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)
        (orderOf ((s₁ : T.WeylGroup) * s₂)) ∧
      HasPolygonOrder (RankTwoPoint T s₁) (RankTwoLine T s₁ s₂)
        (PaperLib.TitsSystem.rankOneParam T s₂) (PaperLib.TitsSystem.rankOneParam T s₁) :=
  ⟨{ three_le_gonality := hm
     connected_leviGraph := connected_leviGraph T hne hcover hm
     ediam_leviGraph := ediam_leviGraph T hne hcover hm
     egirth_leviGraph := egirth_leviGraph T hne hcover hm
     three_le_pointsOn := three_le_pointsOn hne hs₂
     three_le_linesThrough := three_le_linesThrough hne hs₁ },
   hasPolygonOrder hne (by omega) (by omega)⟩

end RankTwoPoint

end LeviGeometry

end Configuration
end
