module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.AffineWeylAction

/-!
# Affine Weyl Kernel and Rank-One Iwahori Factorizations

This module proves that the kernel of `affineWeylHom D k htame` is the arc torus
`arcTorusPoints D k = iwahoriAmb D k ⊓ affineWeylAmb D k`, and establishes the rank-one Iwahori
factorizations (`iwahoriAmb_factor_right`, `iwahoriAmb_factor_left_coeff`,
`affineSimpleRep_mul_root_rankOne`, `affineSimpleRep_inv_mul_rootElem_mul_mem`) used both to
verify the affine Bruhat–Tits Tits system axioms and to decompose affine Bruhat cells.
-/

public section

open Multiplicative
open TauCeti TauCeti.DynkinType
open scoped Pointwise

namespace AlgebraicGeometry.Parahoric

universe v

section AffineWeylHom

variable {t : DynkinType} {ht : t.Valid}

theorem ker_affineWeylHom (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    (affineWeylHom D k htame).ker = (arcTorusPoints D k).subgroupOf (affineWeylAmb D k) := by
  let K := LaurentSeries k
  let P := t.rationalRootSystem ht
  have hunit_K : IsUnit ((Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice) : ℕ) : K) := by
    refine isUnit_fundamentalGroupCard_of_not_dvd_ringChar D K ?_
    rwa [ringChar_laurentSeries]
  ext n
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hn1
    have hperm : ∀ γ : Fin t.numRoots,
        (t.simplyConnectedRootDatum ht).weylGroupToPerm (prAffWeylProj D k n) γ = γ := fun γ => by
      have hspec := (affineWeylHom_spec D k htame n γ).1
      rw [hn1] at hspec
      have hroot : (t.simplyConnectedRootDatum ht).root
            ((t.simplyConnectedRootDatum ht).weylGroupToPerm (prAffWeylProj D k n) γ) =
            (t.simplyConnectedRootDatum ht).root γ := by
        ext j
        have h := hspec (Pi.single j 1)
        change (t.rationalRootSystem ht).toLinearMap ((t.rationalRootSystem ht).root _)
            (Pi.single j 1) =
          (t.rationalRootSystem ht).toLinearMap ((t.rationalRootSystem ht).root γ)
            (Pi.single j 1) at h
        rw [t.toLinearMap_rationalRootSystem ht, t.toLinearMap_rationalRootSystem ht] at h
        simp only [dotProduct_single, mul_one, t.root_rationalRootSystem ht] at h
        exact_mod_cast h
      exact (t.simplyConnectedRootDatum ht).root.injective hroot
    have hw1 : prAffWeylProj D k n = 1 :=
      Subtype.ext (RootPairing.Equiv.indexHom_injective_of_corootSpan_eq_top
        (t.simplyConnectedRootDatum ht) (t.span_coroot_simplyConnectedRootDatum ht)
        (Equiv.ext hperm))
    have hnT : n.1 ∈ (D.torusPoints K).range := (affineWeylProj_eq_one_iff D k n).mp hw1
    have hn_inf : n.1 ∈ (D.torusPoints K).range ⊓ kottwitzKernel D k :=
      ⟨hnT, affineWeylAmb_le_kottwitzKernel D k n.2⟩
    rw [torusPoints_inf_kottwitzKernel D k] at hn_inf
    have hnorm_ca : arcTorusPoints D k ≤
        Subgroup.normalizer (corootTorusPoints D K : Set _) := fun a ha => by
      rw [Subgroup.mem_normalizer_iff]
      intro g
      have hcomm : ∀ x ∈ corootTorusPoints D K, ∀ y ∈ arcTorusPoints D k, x * y = y * x := by
        intro x hx y hy
        obtain ⟨sx, rfl⟩ := corootTorusPoints_le_range_torusPoints D K hx
        obtain ⟨sy, rfl⟩ := arcTorusPoints_le_range_torusPoints D k hy
        rw [← map_mul, ← map_mul, mul_comm]
      constructor
      · intro hg; rw [← hcomm g hg a ha]; simpa [mul_assoc] using hg
      · intro hg
        have h1 := hcomm _ hg a⁻¹ (inv_mem ha)
        have heq : g = a⁻¹ * (a * g * a⁻¹) * a := by group
        rw [heq, ← h1]; simpa [mul_assoc] using hg
    obtain ⟨c_cor, hc_cor, a_arc, ha_arc, hn_eq⟩ :=
      (Subgroup.mem_sup_of_right_le_normalizer_left hnorm_ca).mp hn_inf
    obtain ⟨u, rfl⟩ := (mem_corootTorusPoints_iff_exists_prod D K c_cor).mp hc_cor
    have ha_ker : affineWeylHom D k htame
        ⟨a_arc, arcTorusPoints_le_affineWeylAmb D k ha_arc⟩ = 1 := by
      refine affineWeylHom_eq_of_spec D k htame _ 1 fun γ => ?_
      obtain ⟨sa, rfl⟩ := (mem_arcTorusPoints_iff D k a_arc).mp ha_arc
      have hproj : prAffWeylProj D k
          ⟨arcToLoopPoints D k (D.torusPoints (PowerSeries k) sa),
            arcTorusPoints_le_affineWeylAmb D k
              ((mem_arcTorusPoints_iff D k _).mpr ⟨sa, rfl⟩)⟩ = 1 :=
        (affineWeylProj_eq_one_iff D k _).mpr
          ⟨fun j => Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (sa j),
            (arcToLoopPoints_torusPoints D k sa).symm⟩
      dsimp only
      rw [hproj, map_one, Equiv.Perm.one_apply]
      refine ⟨fun x => rfl, fun c hc => ?_⟩
      have h1 := hc 1
      have h2 := D.torusPoints_conj_rootSubgroupPoints γ K
        (fun j => Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (sa j)) 1
      rw [← arcToLoopPoints_torusPoints D k sa] at h2
      have hinj := prRootSubgpPts_injective D hunit_K γ (h1.symm.trans h2)
      have hc_eq : c = torusCharacter
          (fun j => Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (sa j))
            (D.coordinateRoot γ) := Units.ext (by simpa using congrArg toAdd hinj)
      have hmem : c ∈ (laurentUnitsOrderHom k).ker := by
        rw [hc_eq, ker_laurentUnitsOrderHom]
        exact ⟨torusCharacter sa (D.coordinateRoot γ),
          map_torusCharacter (HahnSeries.ofPowerSeries ℤ k) sa (D.coordinateRoot γ)⟩
      have hord : (c : K).order = 0 := by
        simpa [MonoidHom.mem_ker, laurentUnitsOrderHom_apply] using congrArg toAdd hmem
      simp [hord]
    have hc_mem_N : D.torusPoints K (∏ i : Fin t.rank, D.simpleCorootParameter i K (u i)) ∈
        affineWeylAmb D k :=
      (mem_affineWeylAmb_iff D k _).mpr
        ⟨D.torusPoints_mem_weylSubgroup K _,
          rootClosurePoints_le_kottwitzKernel D k
            (corootTorusPoints_le_rootClosurePoints D K hc_cor)⟩
    have hc_ker : affineWeylHom D k htame ⟨_, hc_mem_N⟩ = 1 := by
      have hmul : n = ⟨_, hc_mem_N⟩ * ⟨a_arc, arcTorusPoints_le_affineWeylAmb D k ha_arc⟩ :=
        Subtype.ext hn_eq.symm
      rw [hmul, map_mul, ha_ker, mul_one] at hn1
      exact hn1
    let hi : Fin t.rank → affineWeylAmb D k := fun i => simpleCorootAffineWeylAmb D k i (u i)
    have hprod_eq : (⟨_, hc_mem_N⟩ : affineWeylAmb D k) =
        (List.finRange t.rank |>.map hi).prod := by
      apply Subtype.ext
      change D.torusPoints K _ =
        (affineWeylAmb D k).subtype (List.map hi (List.finRange t.rank)).prod
      rw [map_list_prod, List.map_map]
      have hfin : (∏ i : Fin t.rank, D.simpleCorootParameter i K (u i)) =
          ((List.finRange t.rank).map fun i => D.simpleCorootParameter i K (u i)).prod := by
        rw [← Fin.prod_univ_def]
      rw [hfin, map_list_prod (D.torusPoints K), List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Subgroup.coe_subtype, hi, simpleCorootAffineWeylAmb_val]
      exact (D.simpleCorootPoints_eq_torusPoints i K (u i)).symm
    have hlist_aff : ∀ l : List (Fin t.rank),
        ((l.map fun i => (affineWeylHom D k htame (hi i)).1).prod) 0 =
          (l.map fun i => (-(u i : K).order : ℤ) • P.coroot (t.simpleIndex ht i)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, AffineEquiv.coe_mul,
          Function.comp_apply, ih]
        rw [affineWeylHom_simpleCorootPoints D k htame i (u i), AffineEquiv.constVAdd_apply,
          vadd_eq_add]
    have hsum0 :
        (∑ i : Fin t.rank, (-(u i : K).order : ℤ) • P.coroot (t.simpleIndex ht i)) = 0 := by
      have h0 := congrArg (fun f : P.affineWeylGroup => f.1 0) hc_ker
      rw [hprod_eq, map_list_prod (affineWeylHom D k htame)] at h0
      have hcoe :
          ((List.map (affineWeylHom D k htame) (List.map hi (List.finRange t.rank))).prod).1 =
          ((List.finRange t.rank).map fun i => (affineWeylHom D k htame (hi i)).1).prod := by
        change P.affineWeylGroup.subtype _ = _
        rw [map_list_prod, List.map_map, List.map_map]
        rfl
      rw [hcoe, hlist_aff] at h0
      have hsum_eq : ∑ i : Fin t.rank, (-(u i : K).order : ℤ) • P.coroot (t.simpleIndex ht i) =
          ((List.finRange t.rank).map fun i =>
            (-(u i : K).order : ℤ) • P.coroot (t.simpleIndex ht i)).sum := by
        rw [← Fin.sum_univ_def]
      rw [hsum_eq]
      exact h0
    have hu_arc : ∀ i : Fin t.rank,
        u i ∈ (Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom).range := fun i => by
      rw [← ker_laurentUnitsOrderHom, MonoidHom.mem_ker, laurentUnitsOrderHom_apply]
      have hcoord := congrFun hsum0 i
      rw [Finset.sum_apply, Pi.zero_apply] at hcoord
      have hord0 : (u i : K).order = 0 := by
        have hsingle : ∑ x : Fin t.rank,
            ((-(u x : K).order : ℤ) • P.coroot (t.simpleIndex ht x)) i =
            -((u i : K).order : ℚ) := by
          rw [Finset.sum_eq_single i]
          · simp [P]
          · intro b _ hbi
            simp [P, hbi]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsingle] at hcoord
        have hq : ((u i : K).order : ℚ) = 0 := by linarith
        exact_mod_cast hq
      rw [hord0, ofAdd_zero]
    choose v hv using hu_arc
    have hc_arc : D.torusPoints K (∏ i : Fin t.rank, D.simpleCorootParameter i K (u i)) ∈
        arcTorusPoints D k := by
      rw [mem_arcTorusPoints_iff]
      refine ⟨∏ i : Fin t.rank, D.simpleCorootParameter i (PowerSeries k) (v i), ?_⟩
      rw [arcToLoopPoints_torusPoints]
      congr 1
      funext j
      rw [Finset.prod_apply, Finset.prod_apply, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [D.simpleCorootParameter_apply, D.simpleCorootParameter_apply, map_zpow, hv i]
    rw [← hn_eq]
    exact mul_mem hc_arc ha_arc
  · intro ha
    refine affineWeylHom_eq_of_spec D k htame n 1 fun γ => ?_
    obtain ⟨sa, hna⟩ := (mem_arcTorusPoints_iff D k n.1).mp ha
    have hproj : prAffWeylProj D k n = 1 :=
      (affineWeylProj_eq_one_iff D k n).mpr
        ⟨fun j => Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (sa j),
          (arcToLoopPoints_torusPoints D k sa).symm.trans hna⟩
    dsimp only
    rw [hproj, map_one, Equiv.Perm.one_apply]
    refine ⟨fun x => rfl, fun c hc => ?_⟩
    have h1 := hc 1
    have h2 := D.torusPoints_conj_rootSubgroupPoints γ K
      (fun j => Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (sa j)) 1
    rw [← arcToLoopPoints_torusPoints D k sa, hna] at h2
    have hinj := prRootSubgpPts_injective D hunit_K γ (h1.symm.trans h2)
    have hc_eq : c = torusCharacter
        (fun j => Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom (sa j))
          (D.coordinateRoot γ) := Units.ext (by simpa using congrArg toAdd hinj)
    have hmem : c ∈ (laurentUnitsOrderHom k).ker := by
      rw [hc_eq, ker_laurentUnitsOrderHom]
      exact ⟨torusCharacter sa (D.coordinateRoot γ),
        map_torusCharacter (HahnSeries.ofPowerSeries ℤ k) sa (D.coordinateRoot γ)⟩
    have hord : (c : K).order = 0 := by
      simpa [MonoidHom.mem_ker, laurentUnitsOrderHom_apply] using congrArg toAdd hmem
    simp [hord]

/-- **Iwahori-Weyl intersection**: `iwahoriAmb D k ⊓ affineWeylAmb D k = arcTorusPoints D k`. -/
theorem iwahoriAmb_inf_affineWeylAmb (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    iwahoriAmb D k ⊓ affineWeylAmb D k = arcTorusPoints D k := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let K := LaurentSeries k
  refine le_antisymm ?_
    (le_inf (arcTorusPoints_le_iwahoriAmb D k) (arcTorusPoints_le_affineWeylAmb D k))
  rintro g ⟨hgB, hgN⟩
  have hker : (⟨g, hgN⟩ : affineWeylAmb D k) ∈ (affineWeylHom D k htame).ker := by
    rw [MonoidHom.mem_ker]
    let f := affineWeylHom D k htame ⟨g, hgN⟩
    obtain ⟨x₀, hx₀⟩ := RootPairing.fundamentalAlcove_nonempty b
    have hfx₀ : f.1 x₀ ∈ RootPairing.fundamentalAlcove P b := by
      rw [RootPairing.mem_fundamentalAlcove_iff_forall_isPos]
      intro δ hδ
      let wP := prAffWeylProj D k ⟨g, hgN⟩
      let γ := ((t.simplyConnectedRootDatum ht).weylGroupToPerm wP).symm δ
      have hγδ : (t.simplyConnectedRootDatum ht).weylGroupToPerm wP γ = δ :=
        ((t.simplyConnectedRootDatum ht).weylGroupToPerm wP).apply_symm_apply δ
      obtain ⟨c, hc⟩ := affineWeylAmb_conj_rootSubgroupPoints D k ⟨g, hgN⟩ γ
      have hiff : ∀ m : ℤ,
          0 < P.root' δ (f.1 x₀) + (m : ℚ) ↔ 0 < P.root' δ x₀ + (m : ℚ) := fun m => by
        let m₀ : ℤ := m - (c : K).order
        have hm_eq : m₀ + (c : K).order = m := sub_add_cancel m _
        have heval := affineWeylHom_conj_affine_eval D k htame ⟨g, hgN⟩ γ c hc x₀ m₀
        rw [hγδ, hm_eq] at heval
        rw [heval, ← isAffineRootPos_iff_pos_on_fundamentalAlcove γ m₀ hx₀,
          ← isAffineRootPos_iff_pos_on_fundamentalAlcove δ m hx₀]
        let a : K := HahnSeries.single m₀ 1
        have ha0 : a ≠ 0 := fun h => by
          have := congrArg (fun z : K => z.coeff m₀) h
          simp [a] at this
        have ha_ord : a.order = m₀ := HahnSeries.order_single one_ne_zero
        have hca0 : (c : K) * a ≠ 0 := mul_ne_zero c.ne_zero ha0
        have hca_ord : ((c : K) * a).order = m := by
          rw [HahnSeries.order_mul c.ne_zero ha0, ha_ord, add_comm, hm_eq]
        have hconj_iff : D.rootSubgroupPoints γ K (ofAdd a) ∈ iwahoriAmb D k ↔
            D.rootSubgroupPoints δ K (ofAdd ((c : K) * a)) ∈ iwahoriAmb D k := by
          have h := hc a
          rw [hγδ] at h
          rw [← h]
          constructor
          · intro hmem; exact mul_mem (mul_mem hgB hmem) (inv_mem hgB)
          · intro hmem
            have heq : D.rootSubgroupPoints γ K (ofAdd a) =
                g⁻¹ * (g * D.rootSubgroupPoints γ K (ofAdd a) * g⁻¹) * g := by group
            rw [heq]
            exact mul_mem (mul_mem (inv_mem hgB) hmem) hgB
        rw [mem_iwahoriAmb_rootSubgroupPoints_iff D k htame,
          mem_iwahoriAmb_rootSubgroupPoints_iff D k htame] at hconj_iff
        simpa [ha0, hca0, ha_ord, hca_ord] using hconj_iff
      have h0 : 0 < P.root' δ (f.1 x₀) := by
        have hpos_δ : 0 < P.root' δ x₀ :=
          (RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ δ hδ).1
        have := (hiff 0).mpr (by simpa using hpos_δ)
        simpa using this
      have h1_le : P.root' δ (f.1 x₀) ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hpos1 : 0 < P.root' δ (f.1 x₀) + ((-1 : ℤ) : ℚ) := by push_cast; linarith
        have := (hiff (-1)).mp hpos1
        have hlt : P.root' δ x₀ < 1 :=
          (RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ δ hδ).2
        push_cast at this
        linarith
      have hne1 : P.root' δ (f.1 x₀) ≠ 1 := by
        simpa using P.root'_apply_ne_intCast_of_mem_affineWeylGroup f.2
          (RootPairing.root'_ne_intCast_of_mem_fundamentalAlcove hx₀) δ 1
      exact ⟨h0, lt_of_le_of_ne h1_le hne1⟩
    exact Subtype.ext
      (RootPairing.eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove b f.2 hx₀ hfx₀)
  rw [ker_affineWeylHom D k htame] at hker
  exact hker

theorem affineWeylAmb_le_normalizer_arcTorusPoints (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    affineWeylAmb D k ≤ Subgroup.normalizer (arcTorusPoints D k : Set _) := fun n hn => by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  have hnorm : ((arcTorusPoints D k).subgroupOf (affineWeylAmb D k)).Normal := by
    rw [← ker_affineWeylHom D k htame]
    exact MonoidHom.normal_ker _
  constructor
  · intro hg
    exact hnorm.conj_mem ⟨g, arcTorusPoints_le_affineWeylAmb D k hg⟩ hg ⟨n, hn⟩
  · intro hng
    have hng' : n * g * n⁻¹ ∈ affineWeylAmb D k := arcTorusPoints_le_affineWeylAmb D k hng
    have hgN : g ∈ affineWeylAmb D k := by
      have : g = n⁻¹ * (n * g * n⁻¹) * n := by group
      rw [this]
      exact mul_mem (mul_mem (inv_mem hn) hng') hn
    have hback := hnorm.conj_mem ⟨n * g * n⁻¹, hng'⟩ hng ⟨n⁻¹, inv_mem hn⟩
    rw [Subgroup.mem_subgroupOf] at hback
    simpa [mul_assoc] using hback

end AffineWeylHom

/-! ### 4. Rank-One Iwahori Factorization, Affine Tits System, and Coxeter Group -/

section AffineTitsConstruction

variable {t : DynkinType} {ht : t.Valid}

/-- The finite root index underlying each simple affine root (`αᵢ` for `some i`, `-θ` for `none`).
-/
noncomputable def affineSimpleRoot (t : DynkinType) (ht : t.Valid) :
    Option (Fin t.rank) → Fin t.numRoots
  | some i => t.simpleIndex ht i
  | none =>
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
      (t.rationalRootSystem ht).reflectionPerm
        (t.rationalBase ht).highestRoot (t.rationalBase ht).highestRoot

@[simp]
theorem affineSimpleRoot_some (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    affineSimpleRoot t ht (some i) = t.simpleIndex ht i := (rfl)

@[simp]
theorem affineSimpleRoot_none (t : DynkinType) (ht : t.Valid) :
    affineSimpleRoot t ht none =
      (let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
       (t.rationalRootSystem ht).reflectionPerm
         (t.rationalBase ht).highestRoot (t.rationalBase ht).highestRoot) := (rfl)

/-- The Laurent valuation shift of each simple affine root (`0` for `some i`, `1` for `none`). -/
def affineSimpleShift {α : Type*} : Option α → ℤ
  | some _ => 0
  | none => 1

@[simp]
theorem affineSimpleShift_some {α : Type*} (i : α) : affineSimpleShift (some i) = 0 := (rfl)

@[simp]
theorem affineSimpleShift_none {α : Type*} : affineSimpleShift (none : Option α) = 1 := (rfl)

/-- The one-parameter root subgroup element `x_{γ_s}(c X^{m_s}) ∈ iwahoriAmb D k` attached to a
simple affine root `s` and field scalar `c : k`. -/
noncomputable def affineSimpleRootElem (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (s : Option (Fin t.rank)) (c : k) : D.points (LaurentSeries k) :=
  D.rootSubgroupPoints (affineSimpleRoot t ht s) (LaurentSeries k)
    (ofAdd (HahnSeries.single (affineSimpleShift s) c))

theorem affineSimpleRootElem_def (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (s : Option (Fin t.rank)) (c : k) :
    affineSimpleRootElem D k s c =
      D.rootSubgroupPoints (affineSimpleRoot t ht s) (LaurentSeries k)
        (ofAdd (HahnSeries.single (affineSimpleShift s) c)) := (rfl)

theorem affineSimpleRootElem_mem_iwahoriAmb (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (s : Option (Fin t.rank)) (c : k) :
    affineSimpleRootElem D k s c ∈ iwahoriAmb D k := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  refine rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k _ _ ?_
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · right
    rw [HahnSeries.order_single hc]
    cases s with
    | some i =>
      rw [affineSimpleRoot_some, affineSimpleShift_some,
        isAffineRootPos_of_isPos ((t.rationalBase ht).isPos_of_mem_support
          (t.simpleIndex_mem_support i))]
    | none =>
      have hneg : ¬ (t.rationalBase ht).IsPos
          ((t.rationalRootSystem ht).reflectionPerm
            (t.rationalBase ht).highestRoot (t.rationalBase ht).highestRoot) := by
        rw [(t.rationalBase ht).isPos_iff, (t.rationalBase ht).height_reflectionPerm,
          (t.rationalRootSystem ht).pairingIn_same]
        have := (t.rationalBase ht).isPos_highestRoot
        rw [(t.rationalBase ht).isPos_iff] at this
        omega
      rw [affineSimpleRoot_none, affineSimpleShift_none, isAffineRootPos_of_not_isPos hneg]

theorem conj_by_affineSimpleRep_mem_iwahoriAmb (D : t.ChevalleyDatum ht) (k : Type v)
    [Field k] (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (s : Option (Fin t.rank)) (γ : Fin t.numRoots) (a : LaurentSeries k)
    (ha : a = 0 ∨ IsAffineRootPos t ht γ a.order)
    (hdiff : a = 0 ∨ γ ≠ affineSimpleRoot t ht s ∨ affineSimpleShift s + 1 ≤ a.order) :
    (prAffSimpleRep D k s).1 * D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd a) *
        (prAffSimpleRep D k s).1⁻¹ ∈ iwahoriAmb D k := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let K := LaurentSeries k
  rcases hdiff with rfl | hne_or_ord
  · simp
  by_cases ha0 : a = 0
  · subst ha0; simp
  have ha_pos : IsAffineRootPos t ht γ a.order := ha.resolve_left ha0
  obtain ⟨c, hc⟩ := affineWeylAmb_conj_rootSubgroupPoints D k (prAffSimpleRep D k s) γ
  rw [hc a]
  refine rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k _ _ (Or.inr ?_)
  obtain ⟨x₀, hx₀⟩ := RootPairing.fundamentalAlcove_nonempty b
  rw [isAffineRootPos_iff_pos_on_fundamentalAlcove _ _ hx₀,
    HahnSeries.order_mul c.ne_zero ha0, add_comm (c : LaurentSeries k).order a.order]
  have h1 := affineWeylHom_conj_affine_eval D k htame (prAffSimpleRep D k s) γ c hc
    ((affineWallRefl t ht s) x₀) a.order
  have hwall_eq : (affineWeylHom D k htame (prAffSimpleRep D k s)).1
      ((affineWallRefl t ht s) x₀) = x₀ := by
    rw [affineWeylHom_affineSimpleRep]
    cases s with
    | some i => simp [affineWallRefl_some]
    | none => simp [affineWallRefl_none]
  rw [hwall_eq] at h1
  rw [h1]
  -- Evaluate `P.root' γ (affineWallRefl s x₀) + a.order` directly from `root'_affineCoreflection`.
  have hpos_x0 : 0 < P.root' γ x₀ + (a.order : ℚ) :=
    (isAffineRootPos_iff_pos_on_fundamentalAlcove γ a.order hx₀).mp ha_pos
  cases s with
  | some i =>
    rw [affineWallRefl_some]
    have hcr := P.root'_affineCoreflection_intCast (t.simpleIndex ht i) γ 0 x₀
    simp only [Int.cast_zero, mul_zero, add_zero] at hcr
    dsimp only [P] at hcr
    rw [hcr]
    by_cases hγi : γ = t.simpleIndex ht i
    · subst hγi
      have hord1 : 1 ≤ a.order := by
        rcases hne_or_ord with hne | hord
        · exact absurd rfl hne
        · simpa using hord
      have hneg1 : -1 < P.root' (P.reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)) x₀ :=
        RootPairing.neg_one_lt_root'_of_mem_fundamentalAlcove hx₀ _
      have hordQ : (1 : ℚ) ≤ (a.order : ℚ) := by exact_mod_cast hord1
      linarith
    · by_cases hγni : γ = P.reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)
      · subst hγni
        rw [P.reflectionPerm_self]
        have hpos_i : 0 < P.root' (t.simpleIndex ht i) x₀ :=
          (RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ _
            (b.isPos_of_mem_support (t.simpleIndex_mem_support i))).1
        have hord0 : 0 ≤ a.order := by
          rw [isAffineRootPos_iff] at ha_pos
          split_ifs at ha_pos <;> omega
        have hordQ : (0 : ℚ) ≤ (a.order : ℚ) := by exact_mod_cast hord0
        linarith
      · have hiff := RootPairing.Base.isPos_reflectionPerm_iff P b
          (t.simpleIndex_mem_support i) hγi hγni
        rw [← isAffineRootPos_iff_pos_on_fundamentalAlcove _ _ hx₀]
        rw [isAffineRootPos_iff] at ha_pos ⊢
        dsimp only [P, b] at hiff
        rw [RootPairing.Base.isPos_iff, RootPairing.Base.isPos_iff] at hiff
        by_cases h1 : 0 < (t.rationalBase ht).height γ
        · simp only [h1, hiff.mpr h1, ↓reduceIte] at ha_pos ⊢
          exact ha_pos
        · simp only [h1, mt hiff.mp h1, ↓reduceIte] at ha_pos ⊢
          exact ha_pos
  | none =>
    rw [affineWallRefl_none]
    have hcr := P.root'_affineCoreflection_intCast b.highestRoot γ 1 x₀
    simp only [Int.cast_one, mul_one] at hcr
    dsimp only [P, b] at hcr
    rw [hcr]
    have hstep : IsAffineRootPos t ht (P.reflectionPerm b.highestRoot γ)
        (a.order + P.pairingIn ℤ γ b.highestRoot) := by
      have hθ : 0 < b.height b.highestRoot := b.isPos_highestRoot
      have hlo := b.neg_height_highestRoot_le_height γ
      have hhi := b.height_le_height_highestRoot γ
      have hlo' := b.neg_height_highestRoot_le_height (P.reflectionPerm b.highestRoot γ)
      have hhi' := b.height_le_height_highestRoot (P.reflectionPerm b.highestRoot γ)
      have hht_refl := b.height_reflectionPerm b.highestRoot γ
      rw [hht_refl] at hlo' hhi'
      have h₀ := b.height_ne_zero γ
      dsimp only [P, b] at hht_refl hθ hlo hhi hlo' hhi' h₀ ⊢
      set m := (t.rationalRootSystem ht).pairingIn ℤ γ (t.rationalBase ht).highestRoot with hm_def
      have hm₁ : m ≤ 2 := by nlinarith
      have hm₂ : -2 ≤ m := by nlinarith
      rw [isAffineRootPos_iff] at ha_pos ⊢
      rw [hht_refl]
      by_cases hnegθ : γ = P.reflectionPerm b.highestRoot b.highestRoot
      · have hord2 : 2 ≤ a.order := by
          rcases hne_or_ord with hne | hord
          · exact absurd hnegθ hne
          · simpa using hord
        have hm_eq : m = -2 := by
          rw [hm_def]
          dsimp only [P, b] at hnegθ
          rw [hnegθ, RootPairing.pairingIn_reflectionPerm_self_left, RootPairing.pairingIn_same]
        have hht_eq : (t.rationalBase ht).height γ =
            -(t.rationalBase ht).height (t.rationalBase ht).highestRoot := by
          dsimp only [P, b] at hnegθ
          rw [hnegθ, (t.rationalBase ht).height_reflectionPerm, RootPairing.pairingIn_same]
          omega
        rw [hm_eq, hht_eq]
        split_ifs <;> omega
      · have hbot : (t.rationalBase ht).height γ ≠
            -(t.rationalBase ht).height (t.rationalBase ht).highestRoot := fun h =>
          hnegθ (by
            by_contra hne
            have hlt := b.neg_height_highestRoot_lt_height hne
            dsimp only [b] at hlt
            omega)
        interval_cases m <;> split_ifs at ha_pos ⊢ <;> omega
    have hpos' := (isAffineRootPos_iff_pos_on_fundamentalAlcove _ _ hx₀).mp hstep
    push_cast at hpos' ⊢
    linarith

theorem iwahoriAmb_factor_right (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (s : Option (Fin t.rank)) {g : D.points (LaurentSeries k)} (hg : g ∈ iwahoriAmb D k) :
    ∃ b₀ ∈ iwahoriAmb D k, ∃ a : LaurentSeries k,
      (a = 0 ∨ affineSimpleShift s ≤ a.order) ∧
      (prAffSimpleRep D k s).1 * b₀ * (prAffSimpleRep D k s).1⁻¹ ∈ iwahoriAmb D k ∧
      g = b₀ * D.rootSubgroupPoints (affineSimpleRoot t ht s) (LaurentSeries k) (ofAdd a) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  let K := LaurentSeries k
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  have hconj_tor : ∀ x ∈ arcTorusPoints D k,
      (prAffSimpleRep D k s).1 * x * (prAffSimpleRep D k s).1⁻¹ ∈ iwahoriAmb D k :=
    fun x hx => arcTorusPoints_le_iwahoriAmb D k
      ((Subgroup.mem_normalizer_iff.mp
        (affineWeylAmb_le_normalizer_arcTorusPoints D k htame (prAffSimpleRep D k s).2) x).mp hx)
  cases s with
  | some i =>
    obtain ⟨g₀, hg₀, rfl⟩ := (mem_iwahoriAmb_iff D k g).mp hg
    obtain ⟨u, st, hu0, rfl⟩ := (mem_arcIwahori_iff_bigCell D k htame g₀).mp hg₀
    rw [bigCellParam_def, map_mul, map_mul]
    let uNeg : D.points (PowerSeries k) :=
      ((negRootOrderedList t ht).map fun γ =>
        D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod
    let uPos : D.points (PowerSeries k) :=
      ((posRootOrderedList t ht).map fun γ =>
        D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod
    obtain ⟨uPos', huPos', a₀, huPos_eq⟩ :=
      exists_positiveExcludingSimple_mul_rootSubgroupPoints D i (PowerSeries k)
        (bigCellParam_pos_mem D (PowerSeries k) u)
    have hneg_in : arcToLoopPoints D k uNeg ∈ iwahoriAmb D k ∧
        (prAffSimpleRep D k (some i)).1 * arcToLoopPoints D k uNeg *
          (prAffSimpleRep D k (some i)).1⁻¹ ∈ iwahoriAmb D k := by
      have hlist : ∀ l : List (Fin t.numRoots),
          (∀ γ ∈ l, γ ∈ negRoots P b) →
          arcToLoopPoints D k (l.map fun γ =>
              D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod ∈ iwahoriAmb D k ∧
            (prAffSimpleRep D k (some i)).1 *
              arcToLoopPoints D k (l.map fun γ =>
                D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod *
              (prAffSimpleRep D k (some i)).1⁻¹ ∈ iwahoriAmb D k := by
        intro l hl
        induction l with
        | nil => simp
        | cons γ rest ih =>
          rw [List.map_cons, List.prod_cons, map_mul]
          have hγ : γ ∈ negRoots P b := hl γ List.mem_cons_self
          have hrest := ih fun δ hδ => hl δ (List.mem_cons_of_mem _ hδ)
          have hγ_aff : HahnSeries.ofPowerSeries ℤ k (u γ) = 0 ∨
              IsAffineRootPos t ht γ (HahnSeries.ofPowerSeries ℤ k (u γ)).order := by
            by_cases h0 : HahnSeries.ofPowerSeries ℤ k (u γ) = 0
            · exact Or.inl h0
            · right
              have hneg_pos : ¬ b.IsPos γ := (mem_negRoots P b γ).mp hγ
              rw [isAffineRootPos_of_not_isPos hneg_pos,
                ← constantCoeff_eq_zero_iff_one_le_order (u γ) h0]
              exact hu0 γ hγ
          have hne_i : γ ≠ t.simpleIndex ht i := fun h =>
            ((mem_negRoots P b γ).mp hγ)
              (h ▸ b.isPos_of_mem_support (t.simpleIndex_mem_support i))
          have h1 : arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) ∈
              iwahoriAmb D k := by
            rw [arcToLoopPoints_rootSubgroupPoints, toAdd_ofAdd]
            exact rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k γ _ hγ_aff
          have h2 : (prAffSimpleRep D k (some i)).1 *
              arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) *
              (prAffSimpleRep D k (some i)).1⁻¹ ∈ iwahoriAmb D k := by
            rw [arcToLoopPoints_rootSubgroupPoints, toAdd_ofAdd]
            exact conj_by_affineSimpleRep_mem_iwahoriAmb D k htame (some i) γ _ hγ_aff
              (Or.inr (Or.inl hne_i))
          refine ⟨mul_mem h1 hrest.1, ?_⟩
          have hmul : (prAffSimpleRep D k (some i)).1 *
              (arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) *
                arcToLoopPoints D k (rest.map fun δ =>
                  D.rootSubgroupPoints δ (PowerSeries k) (ofAdd (u δ))).prod) *
              (prAffSimpleRep D k (some i)).1⁻¹ =
              ((prAffSimpleRep D k (some i)).1 *
                arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) *
                (prAffSimpleRep D k (some i)).1⁻¹) *
              ((prAffSimpleRep D k (some i)).1 *
                arcToLoopPoints D k (rest.map fun δ =>
                  D.rootSubgroupPoints δ (PowerSeries k) (ofAdd (u δ))).prod *
                (prAffSimpleRep D k (some i)).1⁻¹) := by group
          rw [hmul]
          exact mul_mem h2 hrest.2
      exact hlist (negRootOrderedList t ht) fun γ hγ => (mem_negRootOrderedList t ht γ).mp hγ
    have hpos'_in : arcToLoopPoints D k uPos' ∈ iwahoriAmb D k ∧
        (prAffSimpleRep D k (some i)).1 * arcToLoopPoints D k uPos' *
          (prAffSimpleRep D k (some i)).1⁻¹ ∈ iwahoriAmb D k := by
      have huPos'_pos : uPos' ∈ D.positivePoints (PowerSeries k) :=
        positiveExcludingSimple_le_positivePoints D i (PowerSeries k) huPos'
      have h1 : arcToLoopPoints D k uPos' ∈ iwahoriAmb D k := by
        rw [mem_iwahoriAmb_iff]
        refine ⟨uPos', ?_, rfl⟩
        rw [mem_arcIwahori_iff]
        have hmap : (D.pointsPresentation (PowerSeries k)).map (D.pointsPresentation k)
            PowerSeries.constantCoeff uPos' ∈ D.positivePoints k := by
          have hle : (D.positivePoints (PowerSeries k)).map
              ((D.pointsPresentation (PowerSeries k)).map (D.pointsPresentation k)
                PowerSeries.constantCoeff) ≤ D.positivePoints k := by
            rw [Subgroup.map_le_iff_le_comap, D.positivePoints_le_iff]
            intro γ hγ v
            change (D.pointsPresentation (PowerSeries k)).map (D.pointsPresentation k)
              PowerSeries.constantCoeff (D.rootSubgroupPoints γ (PowerSeries k) v) ∈
              D.positivePoints k
            rw [D.map_rootSubgroupPoints]
            exact D.rootSubgroupPoints_mem_positivePoints k hγ _
          exact hle ⟨uPos', huPos'_pos, rfl⟩
        exact D.positivePoints_le_borelSubgroup k hmap
      have h2 : (prAffSimpleRep D k (some i)).1 * arcToLoopPoints D k uPos' *
          (prAffSimpleRep D k (some i)).1⁻¹ ∈ iwahoriAmb D k := by
        have hconj_O := weylElement_conj_mem_positiveExcludingSimple D i (PowerSeries k) huPos'
        have hmap_weyl :
            arcToLoopPoints D k (D.weylElement (t.simpleIndex ht i) (PowerSeries k) 1) =
            (prAffSimpleRep D k (some i)).1 := by
          apply Subtype.ext
          rw [arcToLoopPoints_def, GeneralLinear.IntegralPointsPresentation.coe_map,
            D.map_weylElement, map_one, affineSimpleRep_some_val]
        have heq : (prAffSimpleRep D k (some i)).1 * arcToLoopPoints D k uPos' *
            (prAffSimpleRep D k (some i)).1⁻¹ =
            arcToLoopPoints D k (D.weylElement (t.simpleIndex ht i) (PowerSeries k) 1 *
              uPos' * (D.weylElement (t.simpleIndex ht i) (PowerSeries k) 1)⁻¹) := by
          rw [map_mul, map_mul, map_inv, hmap_weyl]
        rw [heq, mem_iwahoriAmb_iff]
        refine ⟨_, ?_, rfl⟩
        rw [mem_arcIwahori_iff]
        have hpos_conj := positiveExcludingSimple_le_positivePoints D i (PowerSeries k) hconj_O
        have hle : (D.positivePoints (PowerSeries k)).map
            ((D.pointsPresentation (PowerSeries k)).map (D.pointsPresentation k)
              PowerSeries.constantCoeff) ≤ D.positivePoints k := by
          rw [Subgroup.map_le_iff_le_comap, D.positivePoints_le_iff]
          intro γ hγ v
          change (D.pointsPresentation (PowerSeries k)).map (D.pointsPresentation k)
            PowerSeries.constantCoeff (D.rootSubgroupPoints γ (PowerSeries k) v) ∈
            D.positivePoints k
          rw [D.map_rootSubgroupPoints]
          exact D.rootSubgroupPoints_mem_positivePoints k hγ _
        exact D.positivePoints_le_borelSubgroup k (hle ⟨_, hpos_conj, rfl⟩)
      exact ⟨h1, h2⟩
    have htor_arc : arcToLoopPoints D k (D.torusPoints (PowerSeries k) st) ∈ arcTorusPoints D k :=
      (mem_arcTorusPoints_iff D k _).mpr ⟨st, rfl⟩
    refine ⟨arcToLoopPoints D k uNeg * arcToLoopPoints D k (D.torusPoints (PowerSeries k) st) *
        arcToLoopPoints D k uPos',
      mul_mem (mul_mem hneg_in.1 (arcTorusPoints_le_iwahoriAmb D k htor_arc)) hpos'_in.1,
      HahnSeries.ofPowerSeries ℤ k a₀, ?_, ?_, ?_⟩
    · by_cases h0 : HahnSeries.ofPowerSeries ℤ k a₀ = 0
      · exact Or.inl h0
      · exact Or.inr (order_ofPowerSeries_nonneg a₀ h0)
    · have hmul : (prAffSimpleRep D k (some i)).1 *
          (arcToLoopPoints D k uNeg * arcToLoopPoints D k (D.torusPoints (PowerSeries k) st) *
            arcToLoopPoints D k uPos') * (prAffSimpleRep D k (some i)).1⁻¹ =
          ((prAffSimpleRep D k (some i)).1 * arcToLoopPoints D k uNeg *
            (prAffSimpleRep D k (some i)).1⁻¹) *
          ((prAffSimpleRep D k (some i)).1 *
            arcToLoopPoints D k (D.torusPoints (PowerSeries k) st) *
            (prAffSimpleRep D k (some i)).1⁻¹) *
          ((prAffSimpleRep D k (some i)).1 * arcToLoopPoints D k uPos' *
            (prAffSimpleRep D k (some i)).1⁻¹) := by group
      rw [hmul]
      exact mul_mem (mul_mem hneg_in.2 (hconj_tor _ htor_arc)) hpos'_in.2
    · change arcToLoopPoints D k uNeg * arcToLoopPoints D k (D.torusPoints (PowerSeries k) st) *
          arcToLoopPoints D k uPos = _
      dsimp only [uPos]
      rw [huPos_eq, map_mul, arcToLoopPoints_rootSubgroupPoints, toAdd_ofAdd, affineSimpleRoot_some]
      group
  | none =>
    obtain ⟨g₀, hg₀, hg_inv⟩ := (mem_iwahoriAmb_iff D k g⁻¹).mp (inv_mem hg)
    obtain ⟨u, st, hu0, rfl⟩ := (mem_arcIwahori_iff_bigCell D k htame g₀).mp hg₀
    let negθ := P.reflectionPerm b.highestRoot b.highestRoot
    have hcomm_negθ : ∀ γ ∈ negRoots P b, ∀ a₁ a₂ : PowerSeries k,
        Commute (D.rootSubgroupPoints negθ (PowerSeries k) (ofAdd a₁))
          (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd a₂)) := fun γ hγ a₁ a₂ => by
      have hneg_ht : b.height γ < 0 := height_neg_of_mem_negRoots P b hγ
      have hθ_ht : 0 < b.height b.highestRoot := b.isPos_highestRoot
      have hnegθ_ht : b.height negθ = -b.height b.highestRoot := by
        dsimp only [negθ]
        rw [b.height_reflectionPerm, P.pairingIn_same]
        omega
      apply D.commute_rootSubgroup
      · rintro ⟨δ, hδ⟩
        have hsum_ht := height_add_of_root_eq_add hδ
        have hlo := b.neg_height_highestRoot_le_height δ
        dsimp only [b] at hneg_ht hnegθ_ht hlo
        omega
      · intro h0
        have hdeg := congrArg (t.weightDegree ht) h0
        simp only [map_add, map_zero, weightDegree_root] at hdeg
        have hdeg_eq : (b.height negθ : ℤ) + (b.height γ : ℤ) = 0 := by
          have h1 : (b.height negθ : ℤ) = (t.simplyConnectedBase ht).height negθ :=
            height_rationalBase t ht negθ
          have h2 : (b.height γ : ℤ) = (t.simplyConnectedBase ht).height γ :=
            height_rationalBase t ht γ
          have : (t.rationalBase ht).height negθ + (t.rationalBase ht).height γ = 0 := by
            exact_mod_cast hdeg
          omega
        omega
    -- Pull `x_{-θ}(u(-θ))` out to the left of the negative-root ordered product.
    have hpull : ∀ l : List (Fin t.numRoots), l.Nodup → (∀ γ ∈ l, γ ∈ negRoots P b) →
        negθ ∈ l →
        (l.map fun γ => D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod =
          D.rootSubgroupPoints negθ (PowerSeries k) (ofAdd (u negθ)) *
            ((l.filter (· ≠ negθ)).map fun γ =>
              D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod := by
      intro l hnd hl hmem
      induction l with
      | nil => simp at hmem
      | cons γ rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, List.filter_cons]
        by_cases hγ : γ = negθ
        · subst hγ
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          congr 1
          have hfilt : rest.filter (· ≠ negθ) = rest :=
            List.filter_eq_self.mpr fun x hx => by
              simp only [decide_eq_true_eq]
              intro hx_eq
              exact hnd.1 (hx_eq ▸ hx)
          rw [hfilt]
        · have hmem' : negθ ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hγ)
          have hih := ih hnd.2 (fun δ hδ => hl δ (List.mem_cons_of_mem _ hδ)) hmem'
          simp only [ne_eq, hγ, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
            List.prod_cons]
          rw [hih, ← mul_assoc, ← (hcomm_negθ γ (hl γ List.mem_cons_self) (u negθ) (u γ)).eq,
            mul_assoc]
    have hnegθ_mem : negθ ∈ negRoots P b := by
      rw [mem_negRoots, b.isPos_iff]
      dsimp only [negθ]
      rw [b.height_reflectionPerm, P.pairingIn_same]
      have := b.isPos_highestRoot
      rw [b.isPos_iff] at this
      omega
    have hneg_pull := hpull (negRootOrderedList t ht) (negRootOrderedList_nodup t ht)
      (fun γ hγ => (mem_negRootOrderedList t ht γ).mp hγ)
      ((mem_negRootOrderedList t ht negθ).mpr hnegθ_mem)
    let restNeg : D.points (PowerSeries k) :=
      (((negRootOrderedList t ht).filter (· ≠ negθ)).map fun γ =>
        D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod
    let uPos : D.points (PowerSeries k) :=
      ((posRootOrderedList t ht).map fun γ =>
        D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod
    let b1 : D.points K := arcToLoopPoints D k restNeg *
      arcToLoopPoints D k (D.torusPoints (PowerSeries k) st) * arcToLoopPoints D k uPos
    have hrest_in : arcToLoopPoints D k restNeg ∈ iwahoriAmb D k ∧
        (prAffSimpleRep D k none).1 * arcToLoopPoints D k restNeg *
          (prAffSimpleRep D k none).1⁻¹ ∈ iwahoriAmb D k := by
      have hlist : ∀ l : List (Fin t.numRoots), (∀ γ ∈ l, γ ∈ negRoots P b ∧ γ ≠ negθ) →
          arcToLoopPoints D k (l.map fun γ =>
              D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod ∈ iwahoriAmb D k ∧
            (prAffSimpleRep D k none).1 *
              arcToLoopPoints D k (l.map fun γ =>
                D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod *
              (prAffSimpleRep D k none).1⁻¹ ∈ iwahoriAmb D k := by
        intro l hl
        induction l with
        | nil => simp
        | cons γ rest ih =>
          rw [List.map_cons, List.prod_cons, map_mul]
          obtain ⟨hγ, hγ_ne⟩ := hl γ List.mem_cons_self
          have hrest := ih fun δ hδ => hl δ (List.mem_cons_of_mem _ hδ)
          have hγ_aff : HahnSeries.ofPowerSeries ℤ k (u γ) = 0 ∨
              IsAffineRootPos t ht γ (HahnSeries.ofPowerSeries ℤ k (u γ)).order := by
            by_cases h0 : HahnSeries.ofPowerSeries ℤ k (u γ) = 0
            · exact Or.inl h0
            · right
              rw [isAffineRootPos_of_not_isPos ((mem_negRoots P b γ).mp hγ),
                ← constantCoeff_eq_zero_iff_one_le_order (u γ) h0]
              exact hu0 γ hγ
          have h1 : arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) ∈
              iwahoriAmb D k := by
            rw [arcToLoopPoints_rootSubgroupPoints, toAdd_ofAdd]
            exact rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k γ _ hγ_aff
          have h2 : (prAffSimpleRep D k none).1 *
              arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) *
              (prAffSimpleRep D k none).1⁻¹ ∈ iwahoriAmb D k := by
            rw [arcToLoopPoints_rootSubgroupPoints, toAdd_ofAdd]
            exact conj_by_affineSimpleRep_mem_iwahoriAmb D k htame none γ _ hγ_aff
              (Or.inr (Or.inl hγ_ne))
          refine ⟨mul_mem h1 hrest.1, ?_⟩
          have hmul : (prAffSimpleRep D k none).1 *
              (arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) *
                arcToLoopPoints D k (rest.map fun δ =>
                  D.rootSubgroupPoints δ (PowerSeries k) (ofAdd (u δ))).prod) *
              (prAffSimpleRep D k none).1⁻¹ =
              ((prAffSimpleRep D k none).1 *
                arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) *
                (prAffSimpleRep D k none).1⁻¹) *
              ((prAffSimpleRep D k none).1 *
                arcToLoopPoints D k (rest.map fun δ =>
                  D.rootSubgroupPoints δ (PowerSeries k) (ofAdd (u δ))).prod *
                (prAffSimpleRep D k none).1⁻¹) := by group
          rw [hmul]
          exact mul_mem h2 hrest.2
      refine hlist ((negRootOrderedList t ht).filter (· ≠ negθ)) fun γ hγ => ?_
      rw [List.mem_filter] at hγ
      exact ⟨(mem_negRootOrderedList t ht γ).mp hγ.1, by simpa using hγ.2⟩
    have hpos_in : arcToLoopPoints D k uPos ∈ iwahoriAmb D k ∧
        (prAffSimpleRep D k none).1 * arcToLoopPoints D k uPos *
          (prAffSimpleRep D k none).1⁻¹ ∈ iwahoriAmb D k := by
      have hlist : ∀ l : List (Fin t.numRoots), (∀ γ ∈ l, γ ∈ posRoots P b) →
          arcToLoopPoints D k (l.map fun γ =>
              D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod ∈ iwahoriAmb D k ∧
            (prAffSimpleRep D k none).1 *
              arcToLoopPoints D k (l.map fun γ =>
                D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))).prod *
              (prAffSimpleRep D k none).1⁻¹ ∈ iwahoriAmb D k := by
        intro l hl
        induction l with
        | nil => simp
        | cons γ rest ih =>
          rw [List.map_cons, List.prod_cons, map_mul]
          have hγ : γ ∈ posRoots P b := hl γ List.mem_cons_self
          have hrest := ih fun δ hδ => hl δ (List.mem_cons_of_mem _ hδ)
          have hγ_aff : HahnSeries.ofPowerSeries ℤ k (u γ) = 0 ∨
              IsAffineRootPos t ht γ (HahnSeries.ofPowerSeries ℤ k (u γ)).order := by
            by_cases h0 : HahnSeries.ofPowerSeries ℤ k (u γ) = 0
            · exact Or.inl h0
            · right
              rw [isAffineRootPos_of_isPos ((mem_posRoots P b γ).mp hγ)]
              exact order_ofPowerSeries_nonneg (u γ) h0
          have hγ_ne : γ ≠ negθ := fun h =>
            ((mem_negRoots P b negθ).mp hnegθ_mem) (h ▸ (mem_posRoots P b γ).mp hγ)
          have h1 : arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) ∈
              iwahoriAmb D k := by
            rw [arcToLoopPoints_rootSubgroupPoints, toAdd_ofAdd]
            exact rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k γ _ hγ_aff
          have h2 : (prAffSimpleRep D k none).1 *
              arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) *
              (prAffSimpleRep D k none).1⁻¹ ∈ iwahoriAmb D k := by
            rw [arcToLoopPoints_rootSubgroupPoints, toAdd_ofAdd]
            exact conj_by_affineSimpleRep_mem_iwahoriAmb D k htame none γ _ hγ_aff
              (Or.inr (Or.inl hγ_ne))
          refine ⟨mul_mem h1 hrest.1, ?_⟩
          have hmul : (prAffSimpleRep D k none).1 *
              (arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) *
                arcToLoopPoints D k (rest.map fun δ =>
                  D.rootSubgroupPoints δ (PowerSeries k) (ofAdd (u δ))).prod) *
              (prAffSimpleRep D k none).1⁻¹ =
              ((prAffSimpleRep D k none).1 *
                arcToLoopPoints D k (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (u γ))) *
                (prAffSimpleRep D k none).1⁻¹) *
              ((prAffSimpleRep D k none).1 *
                arcToLoopPoints D k (rest.map fun δ =>
                  D.rootSubgroupPoints δ (PowerSeries k) (ofAdd (u δ))).prod *
                (prAffSimpleRep D k none).1⁻¹) := by group
          rw [hmul]
          exact mul_mem h2 hrest.2
      exact hlist (posRootOrderedList t ht) fun γ hγ => (mem_posRootOrderedList t ht γ).mp hγ
    have htor_arc : arcToLoopPoints D k (D.torusPoints (PowerSeries k) st) ∈ arcTorusPoints D k :=
      (mem_arcTorusPoints_iff D k _).mpr ⟨st, rfl⟩
    have hb1_in : b1 ∈ iwahoriAmb D k :=
      mul_mem (mul_mem hrest_in.1 (arcTorusPoints_le_iwahoriAmb D k htor_arc)) hpos_in.1
    have hb1_conj : (prAffSimpleRep D k none).1 * b1 * (prAffSimpleRep D k none).1⁻¹ ∈
        iwahoriAmb D k := by
      have hmul : (prAffSimpleRep D k none).1 * b1 * (prAffSimpleRep D k none).1⁻¹ =
          ((prAffSimpleRep D k none).1 * arcToLoopPoints D k restNeg *
            (prAffSimpleRep D k none).1⁻¹) *
          ((prAffSimpleRep D k none).1 *
            arcToLoopPoints D k (D.torusPoints (PowerSeries k) st) *
            (prAffSimpleRep D k none).1⁻¹) *
          ((prAffSimpleRep D k none).1 * arcToLoopPoints D k uPos *
            (prAffSimpleRep D k none).1⁻¹) := by dsimp only [b1]; group
      rw [hmul]
      exact mul_mem (mul_mem hrest_in.2 (hconj_tor _ htor_arc)) hpos_in.2
    refine ⟨b1⁻¹, inv_mem hb1_in, -HahnSeries.ofPowerSeries ℤ k (u negθ), ?_, ?_, ?_⟩
    · by_cases h0 : HahnSeries.ofPowerSeries ℤ k (u negθ) = 0
      · exact Or.inl (by simp [h0])
      · right
        rw [affineSimpleShift_none, HahnSeries.order_neg,
          ← constantCoeff_eq_zero_iff_one_le_order (u negθ) h0]
        exact hu0 negθ hnegθ_mem
    · have hinv_conj : (prAffSimpleRep D k none).1 * b1⁻¹ * (prAffSimpleRep D k none).1⁻¹ =
          ((prAffSimpleRep D k none).1 * b1 * (prAffSimpleRep D k none).1⁻¹)⁻¹ := by group
      rw [hinv_conj]
      exact inv_mem hb1_conj
    · have hg_inv_eq : g⁻¹ =
          D.rootSubgroupPoints negθ K (ofAdd (HahnSeries.ofPowerSeries ℤ k (u negθ))) * b1 := by
        rw [← hg_inv, bigCellParam_def, hneg_pull, map_mul, map_mul, map_mul,
          arcToLoopPoints_rootSubgroupPoints, toAdd_ofAdd]
        dsimp only [K, b1, restNeg, uPos]
        group
      have hinv := congrArg Inv.inv hg_inv_eq
      rw [inv_inv, mul_inv_rev, ← map_inv, ← ofAdd_neg] at hinv
      exact hinv

theorem affineSimpleRep_mul_self_mem_arcTorus (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (s : Option (Fin t.rank)) :
    (prAffSimpleRep D k s * prAffSimpleRep D k s).1 ∈ arcTorusPoints D k := by
  have hker : prAffSimpleRep D k s * prAffSimpleRep D k s ∈ (affineWeylHom D k htame).ker := by
    rw [MonoidHom.mem_ker, map_mul]
    apply Subtype.ext
    change (affineWeylHom D k htame (prAffSimpleRep D k s)).1 *
        (affineWeylHom D k htame (prAffSimpleRep D k s)).1 = 1
    rw [affineWeylHom_affineSimpleRep]
    cases s with
    | some i =>
      rw [affineWallRefl_some]
      exact (t.rationalRootSystem ht).affineCoreflection_mul_self _ _
    | none =>
      rw [affineWallRefl_none]
      exact (t.rationalRootSystem ht).affineCoreflection_mul_self _ _
  rw [ker_affineWeylHom D k htame] at hker
  exact hker

/-- **Left coefficient factorization of the Iwahori subgroup**: every `b ∈ iwahoriAmb D k` factors
as `b = affineSimpleRootElem D k s c * b'` with `c : k`, `b' ∈ iwahoriAmb D k`, and
`r_s⁻¹ * b' * r_s ∈ iwahoriAmb D k`. -/
theorem iwahoriAmb_factor_left_coeff (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (s : Option (Fin t.rank)) {b : D.points (LaurentSeries k)} (hb : b ∈ iwahoriAmb D k) :
    ∃ (c : k), ∃ b' ∈ iwahoriAmb D k,
      (prAffSimpleRep D k s).1⁻¹ * b' * (prAffSimpleRep D k s).1 ∈ iwahoriAmb D k ∧
      b = affineSimpleRootElem D k s c * b' := by
  let K := LaurentSeries k
  obtain ⟨b₀, hb₀, a, ha_ord, hconj_b₀, hb_inv⟩ :=
    iwahoriAmb_factor_right D k htame s (inv_mem hb)
  have hb_eq : b = D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd (-a)) * b₀⁻¹ := by
    have h := congrArg Inv.inv hb_inv
    rw [inv_inv, mul_inv_rev, ← map_inv, ← ofAdd_neg] at h
    exact h
  let a' : K := -a
  let c : k := a'.coeff (affineSimpleShift s)
  let rem : K := a' - HahnSeries.single (affineSimpleShift s) c
  have hrem_ord : rem = 0 ∨ affineSimpleShift s + 1 ≤ rem.order := by
    by_cases h0 : rem = 0
    · exact Or.inl h0
    · right
      by_contra hlt
      have hle : rem.order ≤ affineSimpleShift s := by omega
      have hne := HahnSeries.coeff_order_eq_zero.not.mpr h0
      have hcoeff0 : rem.coeff rem.order = 0 := by
        have hsub : rem.coeff rem.order =
            a'.coeff rem.order - (HahnSeries.single (affineSimpleShift s) c).coeff rem.order :=
          HahnSeries.coeff_sub
        rw [hsub]
        rcases eq_or_lt_of_le hle with heq | hstrict
        · rw [heq, HahnSeries.coeff_single_same, sub_self]
        · have ha'_0 : a'.coeff rem.order = 0 := by
            rcases ha_ord with rfl | hord
            · simp [a']
            · exact HahnSeries.coeff_eq_zero_of_lt_order (by
                simpa [a', HahnSeries.order_neg] using lt_of_lt_of_le hstrict hord)
          rw [ha'_0, HahnSeries.coeff_single_of_ne (ne_of_lt hstrict), sub_zero]
      exact hne hcoeff0
  have hrem_aff : rem = 0 ∨ IsAffineRootPos t ht (affineSimpleRoot t ht s) rem.order :=
    hrem_ord.imp_right fun h => by
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
      cases s with
      | some i =>
        rw [affineSimpleRoot_some,
          isAffineRootPos_of_isPos ((t.rationalBase ht).isPos_of_mem_support
            (t.simpleIndex_mem_support i))]
        simp only [affineSimpleShift_some] at h
        omega
      | none =>
        have hneg : ¬ (t.rationalBase ht).IsPos
            ((t.rationalRootSystem ht).reflectionPerm
              (t.rationalBase ht).highestRoot (t.rationalBase ht).highestRoot) := by
          rw [(t.rationalBase ht).isPos_iff, (t.rationalBase ht).height_reflectionPerm,
            (t.rationalRootSystem ht).pairingIn_same]
          have := (t.rationalBase ht).isPos_highestRoot
          rw [(t.rationalBase ht).isPos_iff] at this
          omega
        rw [affineSimpleRoot_none, isAffineRootPos_of_not_isPos hneg]
        simp only [affineSimpleShift_none] at h
        omega
  have hrem_in : D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd rem) ∈ iwahoriAmb D k :=
    rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k _ rem hrem_aff
  have hrem_conj_pos : (prAffSimpleRep D k s).1 *
      D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd rem) *
      (prAffSimpleRep D k s).1⁻¹ ∈ iwahoriAmb D k :=
    conj_by_affineSimpleRep_mem_iwahoriAmb D k htame s _ rem hrem_aff
      (hrem_ord.imp_right fun h => Or.inr h)
  have hconj_flip : ∀ x : D.points K,
      (prAffSimpleRep D k s).1 * x * (prAffSimpleRep D k s).1⁻¹ ∈ iwahoriAmb D k →
      (prAffSimpleRep D k s).1⁻¹ * x * (prAffSimpleRep D k s).1 ∈ iwahoriAmb D k := fun x hx => by
    have hsq : (prAffSimpleRep D k s).1 * (prAffSimpleRep D k s).1 ∈ iwahoriAmb D k :=
      arcTorusPoints_le_iwahoriAmb D k (affineSimpleRep_mul_self_mem_arcTorus D k htame s)
    have heq : (prAffSimpleRep D k s).1⁻¹ * x * (prAffSimpleRep D k s).1 =
        ((prAffSimpleRep D k s).1 * (prAffSimpleRep D k s).1)⁻¹ *
          ((prAffSimpleRep D k s).1 * x * (prAffSimpleRep D k s).1⁻¹) *
          ((prAffSimpleRep D k s).1 * (prAffSimpleRep D k s).1) := by group
    rw [heq]
    exact mul_mem (mul_mem (inv_mem hsq) hx) hsq
  refine ⟨c, D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd rem) * b₀⁻¹,
    mul_mem hrem_in (inv_mem hb₀), ?_, ?_⟩
  · have hmul : (prAffSimpleRep D k s).1⁻¹ *
        (D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd rem) * b₀⁻¹) *
        (prAffSimpleRep D k s).1 =
        ((prAffSimpleRep D k s).1⁻¹ *
          D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd rem) *
          (prAffSimpleRep D k s).1) *
        ((prAffSimpleRep D k s).1⁻¹ * b₀ * (prAffSimpleRep D k s).1)⁻¹ := by group
    rw [hmul]
    exact mul_mem (hconj_flip _ hrem_conj_pos) (inv_mem (hconj_flip _ hconj_b₀))
  · rw [hb_eq, ← mul_assoc]
    congr 1
    rw [affineSimpleRootElem, ← map_mul, ← ofAdd_add]
    congr 2
    simp [rem, a']

private lemma simpleWeylElement_eq_coroot_mul_one (D : t.ChevalleyDatum ht) (i : Fin t.rank)
    (A : Type v) [CommRing A] (s : Aˣ) :
    D.weylElement (t.simpleIndex ht i) A s =
      D.simpleCorootPoints i A s * D.weylElement (t.simpleIndex ht i) A 1 := by
  have h := D.coe_simpleCorootPoints_eq_root_word i A s
  have hword : D.simpleCorootPoints i A s =
      D.weylElement (t.simpleIndex ht i) A s * (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ := by
    apply Subtype.ext
    simpa only [D.weylElement_def, Subgroup.coe_mul, Subgroup.coe_inv,
      D.coe_rootSubgroupPoints_simpleIndex, D.coe_rootSubgroupPoints_reflectionPerm_simpleIndex,
      inv_one, Units.val_one] using h
  rw [hword]; group

/-- **Rank-one exchange identity at valuation `m_s`**: for `a ∈ Kˣ` with `a.order = m_s`,
`r_s * x_{γ_s}(a) = b_L * x_{-γ_s}(c)` where `b_L ∈ iwahoriAmb D k` and `c.order = -m_s`. -/
theorem affineSimpleRep_mul_root_rankOne (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (s : Option (Fin t.rank)) {a : (LaurentSeries k)ˣ}
    (ha : (a : LaurentSeries k).order = affineSimpleShift s) :
    ∃ bL ∈ iwahoriAmb D k, ∃ c : (LaurentSeries k)ˣ,
      (c : LaurentSeries k).order = -affineSimpleShift s ∧
      (prAffSimpleRep D k s).1 *
          D.rootSubgroupPoints (affineSimpleRoot t ht s) (LaurentSeries k)
            (ofAdd (a : LaurentSeries k)) =
        bL * D.rootSubgroupPoints
          ((t.rationalRootSystem ht).reflectionPerm (affineSimpleRoot t ht s)
            (affineSimpleRoot t ht s)) (LaurentSeries k) (ofAdd (c : LaurentSeries k)) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  let K := LaurentSeries k
  let P := t.rationalRootSystem ht
  have hcor_arc : ∀ (j : Fin t.rank) (u : Kˣ), (u : K).order = 0 →
      D.simpleCorootPoints j K u ∈ arcTorusPoints D k := fun j u hu => by
    have hmem : u ∈ (laurentUnitsOrderHom k).ker := by
      rw [MonoidHom.mem_ker, laurentUnitsOrderHom_apply, hu, ofAdd_zero]
    rw [ker_laurentUnitsOrderHom] at hmem
    obtain ⟨u₀, rfl⟩ := hmem
    rw [mem_arcTorusPoints_iff]
    refine ⟨D.simpleCorootParameter j (PowerSeries k) u₀, ?_⟩
    rw [D.simpleCorootPoints_eq_torusPoints, arcToLoopPoints_torusPoints]
    congr 1; funext m
    rw [D.simpleCorootParameter_apply, D.simpleCorootParameter_apply, map_zpow]
  cases s with
  | some i =>
    have ha0 : (a : K).order = 0 := ha
    have hrank := D.weylElement_mul_rootSubgroup_mul_weylElement i K a
    dsimp only at hrank
    let ni := D.weylElement (t.simpleIndex ht i) K 1
    let ε := t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i)
    let c : Kˣ := Units.map (Int.castRingHom K).toMonoidHom ε * (-a⁻¹)
    have hord_ainv : ((-a⁻¹ : Kˣ) : K).order = 0 := by
      have h1 := congrArg toAdd (map_inv (laurentUnitsOrderHom k) a)
      rw [toAdd_inv, laurentUnitsOrderHom_apply, laurentUnitsOrderHom_apply,
        toAdd_ofAdd, toAdd_ofAdd, ha0, neg_zero] at h1
      rw [Units.val_neg, HahnSeries.order_neg]
      exact h1
    have hord_ε : ((Units.map (Int.castRingHom K).toMonoidHom ε : Kˣ) : K).order = 0 := by
      rcases Int.units_eq_one_or ε with h | h
      · rw [h]; simp [HahnSeries.order_one]
      · rw [h]
        have hneg1 : ((Units.map (Int.castRingHom K).toMonoidHom (-1 : ℤˣ) : Kˣ) : K) = -1 := by
          simp
        rw [hneg1, HahnSeries.order_neg, HahnSeries.order_one]
    have hord_c : (c : K).order = 0 := by
      rw [Units.val_mul, HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _),
        hord_ε, hord_ainv, add_zero]
    have hx_in : D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd (-((a⁻¹ : Kˣ) : K))) ∈
        iwahoriAmb D k := by
      refine rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k _ _ (Or.inr ?_)
      rw [isAffineRootPos_of_isPos
        ((t.rationalBase ht).isPos_of_mem_support (t.simpleIndex_mem_support i))]
      have : (-((a⁻¹ : Kˣ) : K)).order = 0 := by rw [← Units.val_neg]; exact hord_ainv
      omega
    have hh_in : D.simpleCorootPoints i K (-a⁻¹) ∈ iwahoriAmb D k :=
      arcTorusPoints_le_iwahoriAmb D k (hcor_arc i (-a⁻¹) hord_ainv)
    refine ⟨D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd (-((a⁻¹ : Kˣ) : K))) *
        D.simpleCorootPoints i K (-a⁻¹), mul_mem hx_in hh_in, c, by simpa using hord_c, ?_⟩
    have hconj := D.weylElement_conj_rootSubgroupPoints i (t.simpleIndex ht i) K (-((a⁻¹ : Kˣ) : K))
    rw [affineSimpleRep_some_val, affineSimpleRoot_some]
    calc ni * D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd (a : K))
        = (ni * D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd (a : K)) * ni) * ni⁻¹ := by
          group
      _ = D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd (-((a⁻¹ : Kˣ) : K))) *
            D.simpleCorootPoints i K (-a⁻¹) *
            (ni * D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd (-((a⁻¹ : Kˣ) : K))) *
              ni⁻¹) := by dsimp only [ni]; rw [hrank]; group
      _ = _ := by
          rw [hconj, reflectionPerm_rationalRootSystem]
          congr 3
  | none =>
    have ha1 : (a : K).order = 1 := ha
    let iθ := Classical.choose (exists_simple_word_highestRoot t ht)
    let lθ := Classical.choose (Classical.choose_spec (exists_simple_word_highestRoot t ht))
    have hlθ : (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht lθ)
        (t.simpleIndex ht iθ) = (t.rationalBase ht).highestRoot :=
      Classical.choose_spec (Classical.choose_spec (exists_simple_word_highestRoot t ht))
    let nl : D.points K := (lθ.map fun j => D.weylElement (t.simpleIndex ht j) K 1).prod
    have hnl_N : nl ∈ affineWeylAmb D k :=
      (mem_affineWeylAmb_iff D k _).mpr
        ⟨Subgroup.list_prod_mem _ fun _ hx => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact D.weylElement_mem_weylSubgroup K j,
          rootClosurePoints_le_kottwitzKernel D k (Subgroup.list_prod_mem _ fun _ hx => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
            exact weylElement_mem_rootClosurePoints D K _ _)⟩
    let negi := (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht iθ)
      (t.simpleIndex ht iθ)
    let negθ := P.reflectionPerm (t.rationalBase ht).highestRoot (t.rationalBase ht).highestRoot
    have hperm_neg : (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht lθ)
        negi = negθ := by
      apply (t.simplyConnectedRootDatum ht).root.injective
      rw [← RootPairing.weylGroup_apply_root, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_self, smul_neg, RootPairing.weylGroup_apply_root, hlθ]
      change -(t.simplyConnectedRootDatum ht).root (t.rationalBase ht).highestRoot = _
      dsimp only [negθ]
      rw [reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_self]
    obtain ⟨ε₁, hε₁⟩ := weylWord_conj_rootSubgroupPoints D K lθ (t.simpleIndex ht iθ)
    obtain ⟨ε₂, hε₂⟩ := weylWord_conj_rootSubgroupPoints D K lθ negi
    rw [hlθ] at hε₁
    rw [hperm_neg] at hε₂
    have hord_intUnit : ∀ ε : ℤˣ,
        ((Units.map (Int.castRingHom K).toMonoidHom ε : Kˣ) : K).order = 0 := fun ε => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp [HahnSeries.order_one]
      · have hneg1 : ((Units.map (Int.castRingHom K).toMonoidHom (-1 : ℤˣ) : Kˣ) : K) = -1 := by
          simp
        rw [hneg1, HahnSeries.order_neg, HahnSeries.order_one]
    let v : Kˣ := (Units.map (Int.castRingHom K).toMonoidHom ε₂)⁻¹ * a
    have hv_ord : (v : K).order = 1 := by
      have hinv_ord : (((Units.map (Int.castRingHom K).toMonoidHom ε₂)⁻¹ : Kˣ) : K).order = 0 := by
        rw [← map_inv]; exact hord_intUnit ε₂⁻¹
      rw [Units.val_mul, HahnSeries.order_mul (Units.ne_zero _) a.ne_zero, hinv_ord, ha1, zero_add]
    have hx_negθ : D.rootSubgroupPoints negθ K (ofAdd (a : K)) =
        nl * D.rootSubgroupPoints negi K (ofAdd (v : K)) * nl⁻¹ := by
      rw [hε₂ (v : K)]
      congr 2
      have : ((ε₂ : ℤ) : K) * (v : K) = (a : K) := by
        change ((Units.map (Int.castRingHom K).toMonoidHom ε₂ : Kˣ) : K) *
          ((((Units.map (Int.castRingHom K).toMonoidHom ε₂)⁻¹ : Kˣ) : K) * (a : K)) = (a : K)
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      exact this.symm
    let sU : Kˣ := -v⁻¹
    have hsU_inv : -((sU⁻¹ : Kˣ) : K) = (v : K) := by
      have h1 : sU⁻¹ = -v := by
        apply Units.ext
        dsimp only [sU]
        rw [Units.val_inv_eq_inv_val, Units.val_neg, Units.val_inv_eq_inv_val, inv_neg, inv_inv,
          Units.val_neg]
      rw [h1]; simp
    have hsU_ord : (sU : K).order = -1 := by
      have h1 := congrArg toAdd (map_inv (laurentUnitsOrderHom k) v)
      rw [toAdd_inv, laurentUnitsOrderHom_apply, laurentUnitsOrderHom_apply,
        toAdd_ofAdd, toAdd_ofAdd, hv_ord] at h1
      dsimp only [sU]
      rw [Units.val_neg, HahnSeries.order_neg]
      exact h1
    let ni := D.weylElement (t.simpleIndex ht iθ) K 1
    let hX := D.simpleCorootPoints iθ K (laurentXUnit k)⁻¹
    have hx_fact : D.rootSubgroupPoints negi K (ofAdd (v : K)) =
        D.rootSubgroupPoints (t.simpleIndex ht iθ) K (ofAdd (-(sU : K))) *
          D.simpleCorootPoints iθ K sU * ni *
          D.rootSubgroupPoints (t.simpleIndex ht iθ) K (ofAdd (-(sU : K))) := by
      have hw := simpleWeylElement_eq_coroot_mul_one D iθ K sU
      conv_lhs at hw => rw [D.weylElement_def, hsU_inv]
      have hcancel : (D.rootSubgroupPoints (t.simpleIndex ht iθ) K (ofAdd (sU : K)))⁻¹ =
          D.rootSubgroupPoints (t.simpleIndex ht iθ) K (ofAdd (-(sU : K))) := by
        rw [← map_inv, ← ofAdd_neg]
      calc D.rootSubgroupPoints negi K (ofAdd (v : K))
          = (D.rootSubgroupPoints (t.simpleIndex ht iθ) K (ofAdd (sU : K)))⁻¹ *
              (D.rootSubgroupPoints (t.simpleIndex ht iθ) K (ofAdd (sU : K)) *
                D.rootSubgroupPoints negi K (ofAdd (v : K)) *
                D.rootSubgroupPoints (t.simpleIndex ht iθ) K (ofAdd (sU : K))) *
              (D.rootSubgroupPoints (t.simpleIndex ht iθ) K (ofAdd (sU : K)))⁻¹ := by group
        _ = _ := by rw [hw, hcancel]; dsimp only [ni]; group
    -- Compute the three brackets inside `nl * (...) * nl⁻¹`.
    let ε₀ := t.chevalleyWeylSign ht (t.simpleIndex ht iθ) (t.simpleIndex ht iθ)
    let br1_coeff : K := ((laurentXUnit k : K) ^ 2) * (((ε₀ : ℤ) : K) * -(sU : K))
    have hbr1_eq : hX * (ni * D.rootSubgroupPoints (t.simpleIndex ht iθ) K (ofAdd (-(sU : K))) *
        ni⁻¹) * hX⁻¹ = D.rootSubgroupPoints negi K (ofAdd br1_coeff) := by
      rw [D.weylElement_conj_rootSubgroupPoints iθ (t.simpleIndex ht iθ) K (-(sU : K))]
      dsimp only [hX, negi]
      rw [D.simpleCorootPoints_eq_torusPoints, D.torusPoints_conj_rootSubgroupPoints,
        D.coordinateRoot_reflectionPerm_self, torusCharacter_neg, D.coordinateRoot_def,
        D.torusCharacter_simpleCorootParameter iθ K (laurentXUnit k)⁻¹
          ⟨_, D.root_mem_weightLattice (t.simpleIndex ht iθ)⟩]
      have h2 : (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht iθ) iθ = 2 := by
        rw [← t.coroot'_simpleIndex_apply ht iθ
            ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht iθ)),
          RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same]
      congr 2
      simp only [h2, zpow_ofNat, inv_pow, inv_inv, Units.val_pow_eq_pow_val, br1_coeff, ε₀]
    have hbr2_eq : hX * ni * D.simpleCorootPoints iθ K sU * ni =
        D.simpleCorootPoints iθ K ((laurentXUnit k)⁻¹ * v) := by
      have hswap := D.weylElement_mul_simpleCorootPoints iθ K sU
      have hsq := D.weylElement_mul_self iθ K
      calc hX * ni * D.simpleCorootPoints iθ K sU * ni
          = hX * (ni * D.simpleCorootPoints iθ K sU) * ni := by group
        _ = hX * (D.simpleCorootPoints iθ K sU⁻¹ * ni) * ni := by rw [hswap]
        _ = hX * D.simpleCorootPoints iθ K sU⁻¹ * (ni * ni) := by group
        _ = hX * D.simpleCorootPoints iθ K sU⁻¹ * D.simpleCorootPoints iθ K (-1) := by rw [hsq]
        _ = D.simpleCorootPoints iθ K ((laurentXUnit k)⁻¹ * sU⁻¹ * (-1)) := by
            dsimp only [hX]; rw [← map_mul, ← map_mul]
        _ = _ := by
            congr 1; apply Units.ext
            simp [sU]
    have hbr1_in : nl * (hX * (ni * D.rootSubgroupPoints (t.simpleIndex ht iθ) K
        (ofAdd (-(sU : K))) *
        ni⁻¹) * hX⁻¹) * nl⁻¹ ∈ iwahoriAmb D k := by
      rw [hbr1_eq, hε₂ br1_coeff]
      refine rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k _ _ (Or.inr ?_)
      have hneg : ¬ (t.rationalBase ht).IsPos negθ := by
        rw [(t.rationalBase ht).isPos_iff]
        dsimp only [negθ]
        rw [(t.rationalBase ht).height_reflectionPerm, P.pairingIn_same]
        have := (t.rationalBase ht).isPos_highestRoot
        rw [(t.rationalBase ht).isPos_iff] at this
        omega
      rw [isAffineRootPos_of_not_isPos hneg]
      have hbr1_u : ((ε₂ : ℤ) : K) * br1_coeff =
          ((Units.map (Int.castRingHom K).toMonoidHom ε₂ * (laurentXUnit k) ^ 2 *
            Units.map (Int.castRingHom K).toMonoidHom ε₀ * (-sU) : Kˣ) : K) := by
        dsimp only [br1_coeff]
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.coe_map,
          RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, eq_intCast]
        ring
      rw [hbr1_u]
      have hord :
          (((Units.map (Int.castRingHom K).toMonoidHom ε₂ * (laurentXUnit k) ^ 2 *
            Units.map (Int.castRingHom K).toMonoidHom ε₀ * (-sU) : Kˣ) : K).order) = 1 := by
        have h1 : toAdd (laurentUnitsOrderHom k
            (Units.map (Int.castRingHom K).toMonoidHom ε₂ * (laurentXUnit k) ^ 2 *
              Units.map (Int.castRingHom K).toMonoidHom ε₀ * (-sU))) =
            toAdd (laurentUnitsOrderHom k (Units.map (Int.castRingHom K).toMonoidHom ε₂)) +
            2 * toAdd (laurentUnitsOrderHom k (laurentXUnit k)) +
            toAdd (laurentUnitsOrderHom k (Units.map (Int.castRingHom K).toMonoidHom ε₀)) +
            toAdd (laurentUnitsOrderHom k (-sU)) := by
          simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat]
        simp only [laurentUnitsOrderHom_apply, toAdd_ofAdd, hord_intUnit,
          order_laurentXUnit] at h1
        have hneg_sU : ((-sU : Kˣ) : K).order = -1 := by
          rw [Units.val_neg, HahnSeries.order_neg, hsU_ord]
        rw [hneg_sU] at h1
        omega
      omega
    have hbr2_in : nl * (hX * ni * D.simpleCorootPoints iθ K sU * ni) * nl⁻¹ ∈ iwahoriAmb D k := by
      rw [hbr2_eq]
      have hord0 : (((laurentXUnit k)⁻¹ * v : Kˣ) : K).order = 0 := by
        have h1 := congrArg toAdd (map_mul (laurentUnitsOrderHom k) (laurentXUnit k)⁻¹ v)
        rw [map_inv, toAdd_mul, toAdd_inv, laurentUnitsOrderHom_apply, laurentUnitsOrderHom_apply,
          laurentUnitsOrderHom_apply, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd,
          order_laurentXUnit, hv_ord] at h1
        omega
      exact arcTorusPoints_le_iwahoriAmb D k
        ((Subgroup.mem_normalizer_iff.mp
          (affineWeylAmb_le_normalizer_arcTorusPoints D k htame hnl_N) _).mp
          (hcor_arc iθ _ hord0))
    let c : Kˣ := Units.map (Int.castRingHom K).toMonoidHom ε₁ * (-sU)
    have hc_ord : (c : K).order = -1 := by
      rw [Units.val_mul, HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _),
        hord_intUnit ε₁, zero_add, Units.val_neg, HahnSeries.order_neg, hsU_ord]
    refine ⟨(nl * (hX * (ni * D.rootSubgroupPoints (t.simpleIndex ht iθ) K (ofAdd (-(sU : K))) *
          ni⁻¹) * hX⁻¹) * nl⁻¹) * (nl * (hX * ni * D.simpleCorootPoints iθ K sU * ni) * nl⁻¹),
      mul_mem hbr1_in hbr2_in, c, by rw [affineSimpleShift_none]; exact hc_ord, ?_⟩
    have hθ_eq : P.reflectionPerm (affineSimpleRoot t ht none) (affineSimpleRoot t ht none) =
        (t.rationalBase ht).highestRoot := by
      apply P.root.injective
      rw [affineSimpleRoot_none, P.root_reflectionPerm, RootPairing.reflection_apply_self,
        P.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]
    rw [hθ_eq]
    have hbr3 : nl * D.rootSubgroupPoints (t.simpleIndex ht iθ) K (ofAdd (-(sU : K))) * nl⁻¹ =
        D.rootSubgroupPoints (t.rationalBase ht).highestRoot K (ofAdd (c : K)) := by
      rw [hε₁ (-(sU : K))]
      congr 2
    rw [← hbr3]
    have hnone : (prAffSimpleRep D k none).1 = nl * (hX * ni) * nl⁻¹ :=
      affineSimpleRep_none_val D k
    rw [hnone, affineSimpleRoot_none, hx_negθ, hx_fact]
    group

/-- **Rank-one Bruhat cell containment**: for `c ≠ 0`, `r_s⁻¹ * X_s(c) * r_s ∈ B_aff * r_s * B_aff`.
-/
theorem affineSimpleRep_inv_mul_rootElem_mul_mem (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (s : Option (Fin t.rank)) {c : k} (hc : c ≠ 0) :
    (prAffSimpleRep D k s).1⁻¹ * affineSimpleRootElem D k s c * (prAffSimpleRep D k s).1 ∈
      DoubleCoset.doubleCoset (prAffSimpleRep D k s).1 (iwahoriAmb D k) (iwahoriAmb D k) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  let K := LaurentSeries k
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let a : Kˣ := Units.mk0 (HahnSeries.single (affineSimpleShift s) c) (fun h => by
    have := congrArg (fun z : K => z.coeff (affineSimpleShift s)) h
    simp [hc] at this)
  have ha_ord : (a : K).order = affineSimpleShift s := HahnSeries.order_single hc
  obtain ⟨bL, hbL, u, hu_ord, hrank⟩ := affineSimpleRep_mul_root_rankOne D k htame s ha_ord
  have hsq : (prAffSimpleRep D k s).1 * (prAffSimpleRep D k s).1 ∈ iwahoriAmb D k :=
    arcTorusPoints_le_iwahoriAmb D k (affineSimpleRep_mul_self_mem_arcTorus D k htame s)
  -- Show `r_s⁻¹ * x_{-γ_s}(u) * r_s ∈ iwahoriAmb D k`.
  have hright : (prAffSimpleRep D k s).1⁻¹ *
      D.rootSubgroupPoints
        (P.reflectionPerm (affineSimpleRoot t ht s) (affineSimpleRoot t ht s)) K (ofAdd (u : K)) *
      (prAffSimpleRep D k s).1 ∈ iwahoriAmb D k := by
    let δ := P.reflectionPerm (affineSimpleRoot t ht s) (affineSimpleRoot t ht s)
    let rInv : affineWeylAmb D k := (prAffSimpleRep D k s)⁻¹
    obtain ⟨sc, hsc⟩ := affineWeylAmb_conj_rootSubgroupPoints D k rInv δ
    have hconj : (prAffSimpleRep D k s).1⁻¹ * D.rootSubgroupPoints δ K (ofAdd (u : K)) *
        (prAffSimpleRep D k s).1 =
        D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).weylGroupToPerm
          (prAffWeylProj D k rInv)
          δ) K (ofAdd ((sc : K) * (u : K))) := by
      simpa [rInv, inv_inv] using hsc (u : K)
    rw [hconj]
    refine rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k _ _ (Or.inr ?_)
    obtain ⟨x₀, hx₀⟩ := RootPairing.fundamentalAlcove_nonempty b
    rw [isAffineRootPos_iff_pos_on_fundamentalAlcove _ _ hx₀,
      HahnSeries.order_mul sc.ne_zero u.ne_zero, add_comm (sc : K).order (u : K).order]
    have h1 := affineWeylHom_conj_affine_eval D k htame rInv δ sc
      (by simpa [rInv, inv_inv] using hsc) ((affineWallRefl t ht s) x₀) (u : K).order
    have hwall_inv : (affineWeylHom D k htame rInv).1
        ((affineWallRefl t ht s) x₀) = x₀ := by
      dsimp only [rInv]
      rw [map_inv]
      change ((affineWeylHom D k htame (prAffSimpleRep D k s)).1)⁻¹
        ((affineWallRefl t ht s) x₀) = x₀
      rw [affineWeylHom_affineSimpleRep]
      exact (affineWallRefl t ht s).symm_apply_apply x₀
    rw [hwall_inv] at h1
    rw [h1, hu_ord]
    cases s with
    | some i =>
      rw [affineWallRefl_some]
      have hcr := P.root'_affineCoreflection_intCast (t.simpleIndex ht i) δ 0 x₀
      simp only [Int.cast_zero, mul_zero, add_zero] at hcr
      dsimp only [P] at hcr
      rw [hcr, affineSimpleShift_some, neg_zero, Int.cast_zero, add_zero]
      change 0 < P.root' (P.reflectionPerm (t.simpleIndex ht i)
        (P.reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i))) x₀
      rw [P.reflectionPerm_self]
      exact (RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ _
        (b.isPos_of_mem_support (t.simpleIndex_mem_support i))).1
    | none =>
      rw [affineWallRefl_none]
      have hcr := P.root'_affineCoreflection_intCast b.highestRoot δ 1 x₀
      simp only [Int.cast_one, mul_one] at hcr
      dsimp only [P, b] at hcr
      rw [hcr, affineSimpleShift_none]
      have hδ_eq : δ = b.highestRoot := by
        apply P.root.injective
        dsimp only [δ]
        rw [affineSimpleRoot_none, P.root_reflectionPerm, RootPairing.reflection_apply_self,
          P.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]
      rw [hδ_eq, P.pairingIn_same]
      have hneg1 : -1 < P.root' (P.reflectionPerm b.highestRoot b.highestRoot) x₀ :=
        RootPairing.neg_one_lt_root'_of_mem_fundamentalAlcove hx₀ _
      push_cast
      linarith
  rw [DoubleCoset.mem_doubleCoset]
  refine ⟨((prAffSimpleRep D k s).1 * (prAffSimpleRep D k s).1)⁻¹ * bL,
    mul_mem (inv_mem hsq) hbL,
    (prAffSimpleRep D k s).1⁻¹ *
      D.rootSubgroupPoints
        (P.reflectionPerm (affineSimpleRoot t ht s) (affineSimpleRoot t ht s)) K (ofAdd (u : K)) *
      (prAffSimpleRep D k s).1,
    hright, ?_⟩
  have h1 : (prAffSimpleRep D k s).1 * affineSimpleRootElem D k s c =
      bL * D.rootSubgroupPoints
        (P.reflectionPerm (affineSimpleRoot t ht s) (affineSimpleRoot t ht s)) K
        (ofAdd (u : K)) := hrank
  symm
  calc ((prAffSimpleRep D k s).1 * (prAffSimpleRep D k s).1)⁻¹ * bL *
        (prAffSimpleRep D k s).1 *
        ((prAffSimpleRep D k s).1⁻¹ *
          D.rootSubgroupPoints
            (P.reflectionPerm (affineSimpleRoot t ht s) (affineSimpleRoot t ht s)) K
            (ofAdd (u : K)) *
          (prAffSimpleRep D k s).1)
      = ((prAffSimpleRep D k s).1 * (prAffSimpleRep D k s).1)⁻¹ *
          (bL * D.rootSubgroupPoints
            (P.reflectionPerm (affineSimpleRoot t ht s) (affineSimpleRoot t ht s)) K
            (ofAdd (u : K))) * (prAffSimpleRep D k s).1 := by group
    _ = ((prAffSimpleRep D k s).1 * (prAffSimpleRep D k s).1)⁻¹ *
          ((prAffSimpleRep D k s).1 * affineSimpleRootElem D k s c) *
          (prAffSimpleRep D k s).1 := by rw [← h1]
    _ = _ := by group

end AffineTitsConstruction

end AlgebraicGeometry.Parahoric
