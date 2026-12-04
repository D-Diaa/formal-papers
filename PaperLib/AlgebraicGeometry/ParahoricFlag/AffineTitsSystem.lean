module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.AffineRankOne

/-!
# Affine Bruhat–Tits Tits System for Split Chevalley Loop Groups

This module constructs the affine Bruhat–Tits Tits system `affineTitsSystem D k htame` on the
Kottwitz kernel `kottwitzKernel D k`, proves that its Coxeter matrix coincides with
`affineCoxeterMatrix t ht`, identifies its Weyl group with `(affineCoxeterMatrix t ht).Group`
(`affineTitsWeylMulEquiv`), and deduces `infinite_affineCoxeterGroup`.
-/

public section

open Multiplicative
open TauCeti TauCeti.DynkinType
open scoped Pointwise

namespace AlgebraicGeometry.Parahoric

universe v

section AffineTitsConstruction

variable {t : DynkinType} {ht : t.Valid}

private theorem affineTits_intersection_normal (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    (((iwahoriAmb D k).subgroupOf (kottwitzKernel D k)).subgroupOf
      ((affineWeylAmb D k).subgroupOf (kottwitzKernel D k))).Normal := by
  let G₀ := kottwitzKernel D k
  let B : Subgroup G₀ := (iwahoriAmb D k).subgroupOf G₀
  let N : Subgroup G₀ := (affineWeylAmb D k).subgroupOf G₀
  have hBN_eq : B.subgroupOf N = ((arcTorusPoints D k).subgroupOf G₀).subgroupOf N := by
    ext ⟨⟨g, hgG⟩, hgN⟩
    have hgN' : g ∈ affineWeylAmb D k := Subgroup.mem_subgroupOf.mp hgN
    change g ∈ iwahoriAmb D k ↔ g ∈ arcTorusPoints D k
    exact ⟨fun hgB => (iwahoriAmb_inf_affineWeylAmb D k htame).le ⟨hgB, hgN'⟩,
      fun hgT => arcTorusPoints_le_iwahoriAmb D k hgT⟩
  rw [hBN_eq]
  constructor
  intro ⟨⟨g, hgG⟩, hgN⟩ hgT ⟨⟨n, hnG⟩, hnN⟩
  have hnN' : n ∈ affineWeylAmb D k := Subgroup.mem_subgroupOf.mp hnN
  change n * g * n⁻¹ ∈ arcTorusPoints D k
  exact (Subgroup.mem_normalizer_iff.mp
    (affineWeylAmb_le_normalizer_arcTorusPoints D k htame hnN') g).mp hgT

private theorem affineTits_closure_B_union_N (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    Subgroup.closure
      ((((iwahoriAmb D k).subgroupOf (kottwitzKernel D k) : Set (kottwitzKernel D k)) ∪
        ((affineWeylAmb D k).subgroupOf (kottwitzKernel D k) : Set (kottwitzKernel D k)))) = ⊤ := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  let K := LaurentSeries k
  let G₀ := kottwitzKernel D k
  let B : Subgroup G₀ := (iwahoriAmb D k).subgroupOf G₀
  let N : Subgroup G₀ := (affineWeylAmb D k).subgroupOf G₀
  refine eq_top_iff.mpr ?_
  rintro ⟨g, hg⟩ _
  have hle : kottwitzKernel D k ≤ (Subgroup.closure ((B : Set G₀) ∪ N)).map G₀.subtype := by
    rw [kottwitzKernel_def, sup_le_iff]
    constructor
    · rw [rootClosurePoints_def, Subgroup.closure_le]
      rintro _ hx
      obtain ⟨γ, u, rfl⟩ := Set.mem_iUnion.mp hx
      have hmem_simp := D.rootSubgroupPoints_mem_closure γ K u
      have hle_simp : Subgroup.closure (⋃ i : Fin t.rank,
            Set.range (D.rootSubgroupPoints (t.simpleIndex ht i) K) ∪
              Set.range (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
                (t.simpleIndex ht i) (t.simpleIndex ht i)) K)) ≤
          (Subgroup.closure ((B : Set G₀) ∪ N)).map G₀.subtype := by
        rw [Subgroup.closure_le]
        rintro x hx'
        obtain ⟨i, hx''⟩ := Set.mem_iUnion.mp hx'
        have hpos_mem : ∀ v : K, D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd v) ∈
            (Subgroup.closure ((B : Set G₀) ∪ N)).map G₀.subtype := fun v => by
          let m : ℤ := max 0 (-v.order)
          let hm_cor : D.points K := D.simpleCorootPoints i K ((laurentXUnit k) ^ m)
          have hcor_amb : hm_cor ∈ affineWeylAmb D k :=
            (mem_affineWeylAmb_iff D k hm_cor).mpr
              ⟨by dsimp only [hm_cor]
                  rw [D.simpleCorootPoints_eq_torusPoints]
                  exact D.torusPoints_mem_weylSubgroup K _,
                rootClosurePoints_le_kottwitzKernel D k
                  (simpleCorootPoints_mem_rootClosurePoints D K i _)⟩
          have hcor_N : hm_cor ∈ (Subgroup.closure ((B : Set G₀) ∪ N)).map G₀.subtype :=
            ⟨⟨hm_cor, affineWeylAmb_le_kottwitzKernel D k hcor_amb⟩,
              Subgroup.subset_closure (Or.inr (Subgroup.mem_subgroupOf.mpr hcor_amb)), rfl⟩
          have hconj_B : hm_cor * D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd v) *
              hm_cor⁻¹ ∈ (Subgroup.closure ((B : Set G₀) ∪ N)).map G₀.subtype := by
            rw [D.simpleCorootPoints_conj_rootSubgroup]
            have hmemB : D.rootSubgroupPoints (t.simpleIndex ht i) K
                (ofAdd ((((laurentXUnit k) ^ m : Kˣ) : K) ^ 2 * v)) ∈ iwahoriAmb D k := by
              refine rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k _ _ ?_
              by_cases hv : v = 0
              · exact Or.inl (by simp [hv])
              · right
                have hpos_i : 0 < (t.rationalBase ht).height (t.simpleIndex ht i) :=
                  ((t.rationalBase ht).isPos_iff).mp
                    ((t.rationalBase ht).isPos_of_mem_support (t.simpleIndex_mem_support i))
                rw [isAffineRootPos_iff, ite_eq_left hpos_i]
                have hordX : ((((laurentXUnit k) ^ m : Kˣ) : K) ^ 2).order = 2 * m := by
                  have h := congrArg toAdd (map_pow (laurentUnitsOrderHom k)
                    ((laurentXUnit k) ^ m) 2)
                  simp only [map_zpow, toAdd_pow, toAdd_zpow, laurentUnitsOrderHom_apply,
                    toAdd_ofAdd, order_laurentXUnit, Units.val_pow_eq_pow_val, nsmul_eq_mul,
                    zsmul_eq_mul, mul_one] at h
                  simpa using h
                rw [HahnSeries.order_mul (pow_ne_zero 2 (Units.ne_zero _)) hv, hordX]
                omega
            exact ⟨⟨_, iwahoriAmb_le_kottwitzKernel D k htame hmemB⟩,
              Subgroup.subset_closure (Or.inl (Subgroup.mem_subgroupOf.mpr hmemB)), rfl⟩
          have heq : D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd v) =
              hm_cor⁻¹ * (hm_cor * D.rootSubgroupPoints (t.simpleIndex ht i) K (ofAdd v) *
                hm_cor⁻¹) * hm_cor := by group
          rw [heq]
          exact mul_mem (mul_mem (inv_mem hcor_N) hconj_B) hcor_N
        rcases hx'' with ⟨v, rfl⟩ | ⟨v, rfl⟩
        · rw [← ofAdd_toAdd v]
          exact hpos_mem v.toAdd
        · let ni := D.weylElement (t.simpleIndex ht i) K 1
          let ε := t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i)
          have hconj := D.weylElement_conj_rootSubgroupPoints i (t.simpleIndex ht i) K
            (((ε : ℤ) : K) * v.toAdd)
          have hε2 : (((ε : ℤ) : K) * (((ε : ℤ) : K) * v.toAdd)) = v.toAdd := by
            rcases Int.units_eq_one_or ε with h | h <;> simp [h]
          rw [hε2, ofAdd_toAdd] at hconj
          have hni_amb : ni ∈ affineWeylAmb D k := by
            dsimp only [ni, K]
            rw [← affineSimpleRep_some_val D k i]
            exact (prAffSimpleRep D k (some i)).2
          have hni_N : ni ∈ (Subgroup.closure ((B : Set G₀) ∪ N)).map G₀.subtype :=
            ⟨⟨ni, affineWeylAmb_le_kottwitzKernel D k hni_amb⟩,
              Subgroup.subset_closure (Or.inr (Subgroup.mem_subgroupOf.mpr hni_amb)), rfl⟩
          rw [← hconj]
          exact mul_mem (mul_mem hni_N (hpos_mem _)) (inv_mem hni_N)
      exact hle_simp hmem_simp
    · intro x hx
      exact ⟨⟨x, arcTorusPoints_le_kottwitzKernel D k hx⟩,
        Subgroup.subset_closure
          (Or.inl (Subgroup.mem_subgroupOf.mpr (arcTorusPoints_le_iwahoriAmb D k hx))), rfl⟩
  obtain ⟨y, hy, hyEq⟩ := hle hg
  have : y = ⟨g, hg⟩ := Subtype.ext hyEq
  exact this ▸ hy

private theorem affineTits_closure_simple (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    let G₀ := kottwitzKernel D k
    let B : Subgroup G₀ := (iwahoriAmb D k).subgroupOf G₀
    let N : Subgroup G₀ := (affineWeylAmb D k).subgroupOf G₀
    let _ := affineTits_intersection_normal D k htame
    let rs : Option (Fin t.rank) → N := fun s =>
      ⟨⟨(prAffSimpleRep D k s).1, affineWeylAmb_le_kottwitzKernel D k
        (prAffSimpleRep D k s).2⟩, Subgroup.mem_subgroupOf.mpr (prAffSimpleRep D k s).2⟩
    Subgroup.closure (Set.range fun s => (QuotientGroup.mk (rs s) : N ⧸ B.subgroupOf N)) = ⊤ := by
  intro G₀ B N _ rs
  let S : Set (N ⧸ B.subgroupOf N) := Set.range fun s => QuotientGroup.mk (rs s)
  let toAmb : N →* affineWeylAmb D k :=
    { toFun := fun n => ⟨n.1.1, Subgroup.mem_subgroupOf.mp n.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine eq_top_iff.mpr ?_
  intro q _
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
  have hmemW : (affineWeylHom D k htame (toAmb n)).1 ∈
      Subgroup.closure (Set.range (affineWallRefl t ht)) := by
    rw [← affineWeylGroup_eq_closure_affineWallRefl t ht]
    exact (affineWeylHom D k htame (toAmb n)).2
  have hreach : ∀ f ∈ Subgroup.closure (Set.range (affineWallRefl t ht)),
      ∃ m : N, (affineWeylHom D k htame (toAmb m)).1 = f ∧
        QuotientGroup.mk m ∈ Subgroup.closure S := by
    intro f hf
    induction hf using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact ⟨rs s, affineWeylHom_affineSimpleRep D k htame s, Subgroup.subset_closure ⟨s, rfl⟩⟩
    | one =>
      refine ⟨1, ?_, one_mem _⟩
      rw [map_one, map_one]
      rfl
    | mul x y _ _ hx hy =>
      obtain ⟨m₁, hm₁, hq₁⟩ := hx
      obtain ⟨m₂, hm₂, hq₂⟩ := hy
      refine ⟨m₁ * m₂, ?_, by rw [QuotientGroup.mk_mul]; exact mul_mem hq₁ hq₂⟩
      rw [map_mul, map_mul, Subgroup.coe_mul, hm₁, hm₂]
    | inv x _ hx =>
      obtain ⟨m, hm, hq⟩ := hx
      refine ⟨m⁻¹, ?_, by rw [QuotientGroup.mk_inv]; exact inv_mem hq⟩
      rw [map_inv, map_inv, Subgroup.coe_inv, hm]
  obtain ⟨m, hm_eq, hm_mem⟩ := hreach _ hmemW
  have hdiff : toAmb (m⁻¹ * n) ∈ (affineWeylHom D k htame).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv]
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hm_eq, inv_mul_cancel]
    rfl
  rw [ker_affineWeylHom D k htame] at hdiff
  have hq_eq : (QuotientGroup.mk n : N ⧸ B.subgroupOf N) = QuotientGroup.mk m := by
    symm
    rw [QuotientGroup.eq]
    exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mpr
      (arcTorusPoints_le_iwahoriAmb D k hdiff))
  rwa [hq_eq]

private theorem affineTits_mul_doubleCoset_step (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (s : Option (Fin t.rank)) (nAmb : affineWeylAmb D k) (a : LaurentSeries k)
    (ha_ord : a = 0 ∨ affineSimpleShift s ≤ a.order) :
    (prAffSimpleRep D k s).1 *
        D.rootSubgroupPoints (affineSimpleRoot t ht s) (LaurentSeries k) (ofAdd a) * nAmb.1 ∈
      DoubleCoset.doubleCoset ((prAffSimpleRep D k s).1 * nAmb.1) (iwahoriAmb D k)
          (iwahoriAmb D k) ∪
        DoubleCoset.doubleCoset nAmb.1 (iwahoriAmb D k) (iwahoriAmb D k) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  let K := LaurentSeries k
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  obtain ⟨x₀, hx₀⟩ := RootPairing.fundamentalAlcove_nonempty b
  have hne_wall : P.root' (affineSimpleRoot t ht s) ((affineWeylHom D k htame nAmb).1 x₀) +
      (affineSimpleShift s : ℚ) ≠ 0 := by
    have h := P.root'_apply_ne_intCast_of_mem_affineWeylGroup
      (affineWeylHom D k htame nAmb).2
      (RootPairing.root'_ne_intCast_of_mem_fundamentalAlcove hx₀)
      (affineSimpleRoot t ht s) (-affineSimpleShift s)
    intro heq
    apply h
    push_cast
    linarith
  rcases lt_or_gt_of_ne hne_wall with hneg_side | hpos_side
  · by_cases hgt : a = 0 ∨ affineSimpleShift s + 1 ≤ a.order
    · left
      have hconj_a : (prAffSimpleRep D k s).1 *
          D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd a) *
          (prAffSimpleRep D k s).1⁻¹ ∈ iwahoriAmb D k := by
        refine conj_by_affineSimpleRep_mem_iwahoriAmb D k htame s _ a ?_
          (hgt.imp_right fun h => Or.inr h)
        exact ha_ord.imp_right fun h => by
          cases s with
          | some i =>
            have hpos_i : 0 < (t.rationalBase ht).height (t.simpleIndex ht i) :=
              ((t.rationalBase ht).isPos_iff).mp
                ((t.rationalBase ht).isPos_of_mem_support (t.simpleIndex_mem_support i))
            rw [affineSimpleRoot_some, isAffineRootPos_iff, ite_eq_left hpos_i]
            simpa using h
          | none =>
            have hneg : ¬ 0 < (t.rationalBase ht).height
                ((t.rationalRootSystem ht).reflectionPerm (t.rationalBase ht).highestRoot
                  (t.rationalBase ht).highestRoot) := by
              rw [(t.rationalBase ht).height_reflectionPerm, RootPairing.pairingIn_same]
              have hθ : 0 < (t.rationalBase ht).height (t.rationalBase ht).highestRoot :=
                ((t.rationalBase ht).isPos_iff).mp (t.rationalBase ht).isPos_highestRoot
              omega
            rw [affineSimpleRoot_none, isAffineRootPos_iff, ite_eq_right hneg]
            simpa using h
      rw [DoubleCoset.mem_doubleCoset]
      refine ⟨_, hconj_a, 1, one_mem _, by dsimp only [K]; group⟩
    · right
      push Not at hgt
      have ha_eq : a.order = affineSimpleShift s := by
        have := ha_ord.resolve_left hgt.1
        omega
      let aU : Kˣ := Units.mk0 a hgt.1
      obtain ⟨bL, hbL, c, hc_ord, hrank⟩ :=
        affineSimpleRep_mul_root_rankOne D k htame s (a := aU) ha_eq
      let negγ := P.reflectionPerm (affineSimpleRoot t ht s) (affineSimpleRoot t ht s)
      obtain ⟨sc, hsc⟩ := affineWeylAmb_conj_rootSubgroupPoints D k nAmb⁻¹ negγ
      have hn_conj : nAmb.1⁻¹ * D.rootSubgroupPoints negγ K (ofAdd (c : K)) * nAmb.1 ∈
          iwahoriAmb D k := by
        have hconj : nAmb.1⁻¹ * D.rootSubgroupPoints negγ K (ofAdd (c : K)) * nAmb.1 =
            D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).weylGroupToPerm
              (prAffWeylProj D k nAmb⁻¹) negγ) K (ofAdd ((sc : K) * (c : K))) := by
          have h := hsc (c : K)
          change nAmb.1⁻¹ * D.rootSubgroupPoints negγ K (ofAdd (c : K)) * (nAmb.1⁻¹)⁻¹ = _ at h
          rwa [inv_inv] at h
        rw [hconj]
        refine rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k _ _ (Or.inr ?_)
        rw [isAffineRootPos_iff_pos_on_fundamentalAlcove _ _ hx₀,
          HahnSeries.order_mul sc.ne_zero c.ne_zero,
          add_comm (HahnSeries.order (sc : K)) (HahnSeries.order (c : K))]
        have h1 := affineWeylHom_conj_affine_eval D k htame nAmb⁻¹ negγ sc
          (fun u => hsc u) ((affineWeylHom D k htame nAmb).1 x₀) (c : K).order
        have hinv_act : (affineWeylHom D k htame nAmb⁻¹).1
            ((affineWeylHom D k htame nAmb).1 x₀) = x₀ := by
          rw [map_inv]
          exact ((affineWeylHom D k htame nAmb).1).symm_apply_apply x₀
        rw [hinv_act] at h1
        rw [h1, hc_ord]
        have hneg_eval : P.root' negγ ((affineWeylHom D k htame nAmb).1 x₀) =
            -P.root' (affineSimpleRoot t ht s) ((affineWeylHom D k htame nAmb).1 x₀) := by
          simp [negγ, RootPairing.root'_reflectionPerm_self]
        dsimp only [P] at hneg_eval hneg_side
        rw [hneg_eval]
        push_cast
        linarith
      rw [DoubleCoset.mem_doubleCoset]
      refine ⟨bL, hbL, nAmb.1⁻¹ * D.rootSubgroupPoints negγ K (ofAdd (c : K)) * nAmb.1,
        hn_conj, ?_⟩
      have h1 : (prAffSimpleRep D k s).1 *
          D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd a) =
          bL * D.rootSubgroupPoints negγ K (ofAdd (c : K)) := hrank
      calc (prAffSimpleRep D k s).1 *
            D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd a) * nAmb.1
          = bL * D.rootSubgroupPoints negγ K (ofAdd (c : K)) * nAmb.1 := by rw [h1]
        _ = bL * nAmb.1 * (nAmb.1⁻¹ * D.rootSubgroupPoints negγ K (ofAdd (c : K)) * nAmb.1) := by
            group
  · left
    have hn_conj : nAmb.1⁻¹ *
        D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd a) * nAmb.1 ∈
        iwahoriAmb D k := by
      rcases ha_ord with rfl | hord
      · simp
      by_cases ha0 : a = 0
      · subst ha0; simp
      obtain ⟨sc, hsc⟩ :=
        affineWeylAmb_conj_rootSubgroupPoints D k nAmb⁻¹ (affineSimpleRoot t ht s)
      have hconj : nAmb.1⁻¹ *
          D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd a) * nAmb.1 =
          D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).weylGroupToPerm
            (prAffWeylProj D k nAmb⁻¹) (affineSimpleRoot t ht s)) K (ofAdd ((sc : K) * a)) := by
        have h := hsc a
        change nAmb.1⁻¹ * D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd a) *
            (nAmb.1⁻¹)⁻¹ = _ at h
        rwa [inv_inv] at h
      rw [hconj]
      refine rootSubgroupPoints_mem_iwahoriAmb_of_isAffineRootPos D k _ _ (Or.inr ?_)
      rw [isAffineRootPos_iff_pos_on_fundamentalAlcove _ _ hx₀,
        HahnSeries.order_mul sc.ne_zero ha0, add_comm (HahnSeries.order (sc : K)) a.order]
      have h1 := affineWeylHom_conj_affine_eval D k htame nAmb⁻¹ (affineSimpleRoot t ht s) sc
        (fun u => hsc u) ((affineWeylHom D k htame nAmb).1 x₀) a.order
      have hinv_act : (affineWeylHom D k htame nAmb⁻¹).1
          ((affineWeylHom D k htame nAmb).1 x₀) = x₀ := by
        rw [map_inv]
        exact ((affineWeylHom D k htame nAmb).1).symm_apply_apply x₀
      rw [hinv_act] at h1
      rw [h1]
      have hordQ : (affineSimpleShift s : ℚ) ≤ (a.order : ℚ) := by exact_mod_cast hord
      dsimp only [P] at hpos_side
      linarith
    rw [DoubleCoset.mem_doubleCoset]
    refine ⟨1, one_mem _, nAmb.1⁻¹ *
      D.rootSubgroupPoints (affineSimpleRoot t ht s) K (ofAdd a) * nAmb.1, hn_conj,
      by dsimp only [K]; group⟩

private theorem affineTits_exists_conj_not_mem (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (s : Option (Fin t.rank)) :
    (prAffSimpleRep D k s).1 * affineSimpleRootElem D k s 1 * (prAffSimpleRep D k s).1⁻¹ ∉
      iwahoriAmb D k := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  let K := LaurentSeries k
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  obtain ⟨c, hc⟩ := affineWeylAmb_conj_rootSubgroupPoints D k
    (prAffSimpleRep D k s) (affineSimpleRoot t ht s)
  rw [affineSimpleRootElem_def, hc, mem_iwahoriAmb_rootSubgroupPoints_iff D k htame]
  have h1_ne : (HahnSeries.single (affineSimpleShift s) (1 : k)) ≠ 0 := fun h => by
    have := congrArg (fun z : K => z.coeff (affineSimpleShift s)) h
    simp at this
  have hprod_ne : (c : K) * HahnSeries.single (affineSimpleShift s) 1 ≠ 0 :=
    mul_ne_zero c.ne_zero h1_ne
  rintro (h0 | hpos)
  · exact hprod_ne h0
  · obtain ⟨x₀, hx₀⟩ := RootPairing.fundamentalAlcove_nonempty b
    rw [isAffineRootPos_iff_pos_on_fundamentalAlcove _ _ hx₀,
      HahnSeries.order_mul c.ne_zero h1_ne, HahnSeries.order_single one_ne_zero,
      add_comm (HahnSeries.order (c : K)) (affineSimpleShift s)] at hpos
    have h1 := affineWeylHom_conj_affine_eval D k htame (prAffSimpleRep D k s)
      (affineSimpleRoot t ht s) c hc ((affineWallRefl t ht s) x₀) (affineSimpleShift s)
    have hwall_eq : (affineWeylHom D k htame (prAffSimpleRep D k s)).1
        ((affineWallRefl t ht s) x₀) = x₀ := by
      rw [affineWeylHom_affineSimpleRep]
      cases s with
      | some i => simp [affineWallRefl_some]
      | none => simp [affineWallRefl_none]
    rw [hwall_eq] at h1
    rw [h1] at hpos
    cases s with
    | some i =>
      rw [affineWallRefl_some, affineSimpleRoot_some, affineSimpleShift_some,
        (t.rationalRootSystem ht).root'_affineCoreflection_self, mul_zero, zero_sub, Int.cast_zero,
        add_zero] at hpos
      have hpos_i : 0 < P.root' (t.simpleIndex ht i) x₀ :=
        (RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ _
          (b.isPos_of_mem_support (t.simpleIndex_mem_support i))).1
      dsimp only [P] at hpos_i
      linarith
    | none =>
      rw [affineWallRefl_none, affineSimpleRoot_none, affineSimpleShift_none] at hpos
      have hself : P.root' (P.reflectionPerm b.highestRoot b.highestRoot)
          (P.affineCoreflection b.highestRoot 1 x₀) = P.root' b.highestRoot x₀ - 2 := by
        rw [RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply,
          P.root'_affineCoreflection_self]
        ring
      dsimp only [P, b] at hself
      rw [hself] at hpos
      have hlt1 : P.root' b.highestRoot x₀ < 1 :=
        (RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ _ b.isPos_highestRoot).2
      dsimp only [P, b] at hlt1
      push_cast at hpos
      linarith

/-- The affine Bruhat–Tits Tits system on the Kottwitz kernel `kottwitzKernel D k`. -/
noncomputable def affineTitsSystem (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    TauCeti.TitsSystem (kottwitzKernel D k) := by
  let G₀ := kottwitzKernel D k
  let B : Subgroup G₀ := (iwahoriAmb D k).subgroupOf G₀
  let N : Subgroup G₀ := (affineWeylAmb D k).subgroupOf G₀
  let _ := affineTits_intersection_normal D k htame
  let rs : Option (Fin t.rank) → N := fun s =>
    ⟨⟨(prAffSimpleRep D k s).1, affineWeylAmb_le_kottwitzKernel D k
      (prAffSimpleRep D k s).2⟩, Subgroup.mem_subgroupOf.mpr (prAffSimpleRep D k s).2⟩
  let S : Set (N ⧸ B.subgroupOf N) := Set.range fun s => QuotientGroup.mk (rs s)
  refine
    { subgroupB := B
      subgroupN := N
      closure_subgroupB_union_subgroupN := affineTits_closure_B_union_N D k htame
      intersection_normal := affineTits_intersection_normal D k htame
      simple := S
      closure_simple := affineTits_closure_simple D k htame
      exists_simpleRep_mul_self_mem := ?_
      mul_doubleCoset_subset := ?_
      exists_conj_not_mem := ?_ }
  · rintro _ ⟨s, rfl⟩
    refine ⟨rs s, rfl, ?_⟩
    exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mpr
      (arcTorusPoints_le_iwahoriAmb D k (affineSimpleRep_mul_self_mem_arcTorus D k htame s)))
  · rintro _ ⟨s, rfl⟩
    refine ⟨rs s, rfl, fun n => ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    obtain ⟨b₃, hb₃, b₄, hb₄, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    have hb₁' : b₁.1 ∈ iwahoriAmb D k := Subgroup.mem_subgroupOf.mp hb₁
    have hb₂' : b₂.1 ∈ iwahoriAmb D k := Subgroup.mem_subgroupOf.mp hb₂
    have hb₃' : b₃.1 ∈ iwahoriAmb D k := Subgroup.mem_subgroupOf.mp hb₃
    have hb₄' : b₄.1 ∈ iwahoriAmb D k := Subgroup.mem_subgroupOf.mp hb₄
    obtain ⟨b₀, hb₀, a, ha_ord, hconj_b₀, hfac⟩ :=
      iwahoriAmb_factor_right D k htame s (mul_mem hb₂' hb₃')
    let nAmb : affineWeylAmb D k := ⟨n.1.1, Subgroup.mem_subgroupOf.mp n.2⟩
    have hmid := affineTits_mul_doubleCoset_step D k htame s nAmb a ha_ord
    rcases hmid with hleft | hright
    · left
      obtain ⟨d₁, hd₁, d₂, hd₂, hdeq⟩ := DoubleCoset.mem_doubleCoset.mp hleft
      rw [DoubleCoset.mem_doubleCoset]
      refine ⟨⟨b₁.1 * ((prAffSimpleRep D k s).1 * b₀ * (prAffSimpleRep D k s).1⁻¹) * d₁,
          iwahoriAmb_le_kottwitzKernel D k htame (mul_mem (mul_mem hb₁' hconj_b₀) hd₁)⟩,
        Subgroup.mem_subgroupOf.mpr (mul_mem (mul_mem hb₁' hconj_b₀) hd₁),
        ⟨d₂ * b₄.1, iwahoriAmb_le_kottwitzKernel D k htame (mul_mem hd₂ hb₄')⟩,
        Subgroup.mem_subgroupOf.mpr (mul_mem hd₂ hb₄'), ?_⟩
      apply Subtype.ext
      change b₁.1 * (prAffSimpleRep D k s).1 * b₂.1 * (b₃.1 * n.1.1 * b₄.1) =
        b₁.1 * ((prAffSimpleRep D k s).1 * b₀ * (prAffSimpleRep D k s).1⁻¹) * d₁ *
          ((prAffSimpleRep D k s).1 * n.1.1) * (d₂ * b₄.1)
      calc b₁.1 * (prAffSimpleRep D k s).1 * b₂.1 * (b₃.1 * n.1.1 * b₄.1)
          = b₁.1 * (prAffSimpleRep D k s).1 * (b₂.1 * b₃.1) * n.1.1 * b₄.1 := by group
        _ = b₁.1 * (prAffSimpleRep D k s).1 *
              (b₀ * D.rootSubgroupPoints (affineSimpleRoot t ht s) (LaurentSeries k) (ofAdd a)) *
              n.1.1 * b₄.1 := by rw [hfac]
        _ = b₁.1 * ((prAffSimpleRep D k s).1 * b₀ * (prAffSimpleRep D k s).1⁻¹) *
              ((prAffSimpleRep D k s).1 *
                D.rootSubgroupPoints (affineSimpleRoot t ht s) (LaurentSeries k) (ofAdd a) *
                n.1.1) * b₄.1 := by group
        _ = b₁.1 * ((prAffSimpleRep D k s).1 * b₀ * (prAffSimpleRep D k s).1⁻¹) *
              (d₁ * ((prAffSimpleRep D k s).1 * n.1.1) * d₂) * b₄.1 := by rw [hdeq]
        _ = _ := by group
    · right
      obtain ⟨d₁, hd₁, d₂, hd₂, hdeq⟩ := DoubleCoset.mem_doubleCoset.mp hright
      rw [DoubleCoset.mem_doubleCoset]
      refine ⟨⟨b₁.1 * ((prAffSimpleRep D k s).1 * b₀ * (prAffSimpleRep D k s).1⁻¹) * d₁,
          iwahoriAmb_le_kottwitzKernel D k htame (mul_mem (mul_mem hb₁' hconj_b₀) hd₁)⟩,
        Subgroup.mem_subgroupOf.mpr (mul_mem (mul_mem hb₁' hconj_b₀) hd₁),
        ⟨d₂ * b₄.1, iwahoriAmb_le_kottwitzKernel D k htame (mul_mem hd₂ hb₄')⟩,
        Subgroup.mem_subgroupOf.mpr (mul_mem hd₂ hb₄'), ?_⟩
      apply Subtype.ext
      change b₁.1 * (prAffSimpleRep D k s).1 * b₂.1 * (b₃.1 * n.1.1 * b₄.1) =
        b₁.1 * ((prAffSimpleRep D k s).1 * b₀ * (prAffSimpleRep D k s).1⁻¹) * d₁ *
          n.1.1 * (d₂ * b₄.1)
      calc b₁.1 * (prAffSimpleRep D k s).1 * b₂.1 * (b₃.1 * n.1.1 * b₄.1)
          = b₁.1 * (prAffSimpleRep D k s).1 * (b₂.1 * b₃.1) * n.1.1 * b₄.1 := by group
        _ = b₁.1 * (prAffSimpleRep D k s).1 *
              (b₀ * D.rootSubgroupPoints (affineSimpleRoot t ht s) (LaurentSeries k) (ofAdd a)) *
              n.1.1 * b₄.1 := by rw [hfac]
        _ = b₁.1 * ((prAffSimpleRep D k s).1 * b₀ * (prAffSimpleRep D k s).1⁻¹) *
              ((prAffSimpleRep D k s).1 *
                D.rootSubgroupPoints (affineSimpleRoot t ht s) (LaurentSeries k) (ofAdd a) *
                n.1.1) * b₄.1 := by group
        _ = b₁.1 * ((prAffSimpleRep D k s).1 * b₀ * (prAffSimpleRep D k s).1⁻¹) *
              (d₁ * n.1.1 * d₂) * b₄.1 := by rw [hdeq]
        _ = _ := by group
  · rintro _ ⟨s, rfl⟩
    refine ⟨rs s, rfl,
      ⟨⟨affineSimpleRootElem D k s 1,
        iwahoriAmb_le_kottwitzKernel D k htame (affineSimpleRootElem_mem_iwahoriAmb D k s 1)⟩,
      Subgroup.mem_subgroupOf.mpr (affineSimpleRootElem_mem_iwahoriAmb D k s 1)⟩, ?_⟩
    exact affineTits_exists_conj_not_mem D k htame s

@[simp]
theorem affineTitsSystem_subgroupB (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    (affineTitsSystem D k htame).subgroupB =
      (iwahoriAmb D k).subgroupOf (kottwitzKernel D k) :=
  (rfl)

@[simp]
theorem affineTitsSystem_subgroupN (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    (affineTitsSystem D k htame).subgroupN =
      (affineWeylAmb D k).subgroupOf (kottwitzKernel D k) :=
  (rfl)

/-- The canonical isomorphism `(affineTitsSystem D k htame).WeylGroup ≃* P.affineWeylGroup`. -/
noncomputable def affineWeylGroupMulEquiv (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    (affineTitsSystem D k htame).WeylGroup ≃* (t.rationalRootSystem ht).affineWeylGroup := by
  let T := affineTitsSystem D k htame
  let eN : T.subgroupN ≃* affineWeylAmb D k :=
    { toFun := fun n => ⟨n.1.1, Subgroup.mem_subgroupOf.mp n.2⟩
      invFun := fun n => ⟨⟨n.1, affineWeylAmb_le_kottwitzKernel D k n.2⟩,
        Subgroup.mem_subgroupOf.mpr n.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let φ : T.subgroupN →* (t.rationalRootSystem ht).affineWeylGroup :=
    (affineWeylHom D k htame).comp eN.toMonoidHom
  have hsurj : Function.Surjective φ :=
    (affineWeylHom_surjective D k htame).comp eN.surjective
  have hker : φ.ker = T.intersection := by
    ext n
    simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have h1 : eN n ∈ (affineWeylHom D k htame).ker ↔ (eN n).1 ∈ arcTorusPoints D k := by
      rw [ker_affineWeylHom D k htame]; rfl
    change eN n ∈ (affineWeylHom D k htame).ker ↔ n.1.1 ∈ iwahoriAmb D k
    rw [h1]
    exact ⟨fun h => arcTorusPoints_le_iwahoriAmb D k h,
      fun h => (iwahoriAmb_inf_affineWeylAmb D k htame).le ⟨h, Subgroup.mem_subgroupOf.mp n.2⟩⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

/-- The simple reflections of `affineTitsSystem D k htame` are in bijection with
`Option (Fin t.rank)`. -/
noncomputable def affineTitsSimpleEquiv (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    (affineTitsSystem D k htame).simple ≃ Option (Fin t.rank) := by
  let T := affineTitsSystem D k htame
  let mkS : Option (Fin t.rank) → T.simple := fun s =>
    ⟨QuotientGroup.mk
      (⟨⟨(prAffSimpleRep D k s).1, affineWeylAmb_le_kottwitzKernel D k (prAffSimpleRep D k s).2⟩,
        Subgroup.mem_subgroupOf.mpr (prAffSimpleRep D k s).2⟩ : T.subgroupN),
      ⟨s, rfl⟩⟩
  have hbij : Function.Bijective mkS := by
    constructor
    · intro a b hab
      have hval := congrArg (fun x : T.simple => (affineWeylGroupMulEquiv D k htame x.1).1) hab
      have hmap : ∀ s : Option (Fin t.rank),
          (affineWeylGroupMulEquiv D k htame (mkS s).1).1 = affineWallRefl t ht s := fun s =>
        affineWeylHom_affineSimpleRep D k htame s
      rw [hmap a, hmap b] at hval
      by_contra hne
      have hord := orderOf_affineWallRefl_mul t ht a b
      rw [hval, orderOf_affineWallRefl_mul, (affineCoxeterMatrix t ht).diagonal] at hord
      exact (affineCoxeterMatrix t ht).off_diagonal a b hne hord.symm
    · rintro ⟨_, s, rfl⟩
      exact ⟨s, rfl⟩
  exact (Equiv.ofBijective mkS hbij).symm

theorem affineWeylGroupMulEquiv_simple (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (s : (affineTitsSystem D k htame).simple) :
    (affineWeylGroupMulEquiv D k htame s.1).1 =
      affineWallRefl t ht (affineTitsSimpleEquiv D k htame s) := by
  obtain ⟨a, rfl⟩ := (affineTitsSimpleEquiv D k htame).symm.surjective s
  rw [Equiv.apply_symm_apply]
  exact affineWeylHom_affineSimpleRep D k htame a

theorem affineTitsSystem_coxeterMatrix_apply (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (s₁ s₂ : (affineTitsSystem D k htame).simple) :
    (affineTitsSystem D k htame).coxeterMatrix s₁ s₂ =
      affineCoxeterMatrix t ht (affineTitsSimpleEquiv D k htame s₁)
        (affineTitsSimpleEquiv D k htame s₂) := by
  rw [TauCeti.TitsSystem.coxeterMatrix_apply]
  have h1 : orderOf (s₁.1 * s₂.1) =
      orderOf ((affineWeylGroupMulEquiv D k htame (s₁.1 * s₂.1)).1) := by
    let φ : (affineTitsSystem D k htame).WeylGroup →*
        AffineEquiv ℚ (Fin t.rank → ℚ) (Fin t.rank → ℚ) :=
      (t.rationalRootSystem ht).affineWeylGroup.subtype.comp
        (affineWeylGroupMulEquiv D k htame).toMonoidHom
    exact (orderOf_injective φ
      (Subtype.val_injective.comp (affineWeylGroupMulEquiv D k htame).injective) _).symm
  rw [h1, map_mul, Subgroup.coe_mul, affineWeylGroupMulEquiv_simple,
    affineWeylGroupMulEquiv_simple, orderOf_affineWallRefl_mul]

private noncomputable def coxeterMulEquivOfEquiv {B₁ B₂ W₁ W₂ : Type*}
    {M₁ : CoxeterMatrix B₁} {M₂ : CoxeterMatrix B₂}
    [Group W₁] [Group W₂] (cs₁ : CoxeterSystem M₁ W₁) (cs₂ : CoxeterSystem M₂ W₂)
    (e : B₁ ≃ B₂) (hM : ∀ i j, M₁ i j = M₂ (e i) (e j)) : W₁ ≃* W₂ :=
  let f₁ : W₁ →* W₂ :=
    cs₁.lift ⟨fun s => cs₂.simple (e s), fun s₁ s₂ => by
      rw [hM s₁ s₂]
      exact cs₂.simple_mul_simple_pow (e s₁) (e s₂)⟩
  let f₂ : W₂ →* W₁ :=
    cs₂.lift ⟨fun a => cs₁.simple (e.symm a), fun a b => by
      have h := hM (e.symm a) (e.symm b)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      rw [← h]
      exact cs₁.simple_mul_simple_pow (e.symm a) (e.symm b)⟩
  { toFun := f₁
    invFun := f₂
    left_inv := fun w => by
      have h : f₂.comp f₁ = MonoidHom.id W₁ := by
        apply cs₁.ext_simple
        intro s
        have h1 : f₁ (cs₁.simple s) = cs₂.simple (e s) := cs₁.lift_apply_simple _ s
        have h2 : f₂ (cs₂.simple (e s)) = cs₁.simple (e.symm (e s)) :=
          cs₂.lift_apply_simple _ (e s)
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, h1, h2, Equiv.symm_apply_apply]
      exact DFunLike.congr_fun h w
    right_inv := fun w => by
      have h : f₁.comp f₂ = MonoidHom.id W₂ := by
        apply cs₂.ext_simple
        intro a
        have h1 : f₂ (cs₂.simple a) = cs₁.simple (e.symm a) := cs₂.lift_apply_simple _ a
        have h2 : f₁ (cs₁.simple (e.symm a)) = cs₂.simple (e (e.symm a)) :=
          cs₁.lift_apply_simple _ (e.symm a)
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, h1, h2, Equiv.apply_symm_apply]
      exact DFunLike.congr_fun h w
    map_mul' := f₁.map_mul }

private theorem coxeterMulEquivOfEquiv_simple {B₁ B₂ W₁ W₂ : Type*}
    {M₁ : CoxeterMatrix B₁} {M₂ : CoxeterMatrix B₂}
    [Group W₁] [Group W₂] (cs₁ : CoxeterSystem M₁ W₁) (cs₂ : CoxeterSystem M₂ W₂)
    (e : B₁ ≃ B₂) (hM : ∀ i j, M₁ i j = M₂ (e i) (e j)) (s : B₁) :
    coxeterMulEquivOfEquiv cs₁ cs₂ e hM (cs₁.simple s) = cs₂.simple (e s) :=
  cs₁.lift_apply_simple _ s

/-- The canonical Coxeter-group isomorphism
`(affineTitsSystem D k htame).WeylGroup ≃* (affineCoxeterMatrix t ht).Group`, matching
`affineTitsSimpleEquiv` on simple reflections. -/
noncomputable def affineTitsWeylMulEquiv (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    (affineTitsSystem D k htame).WeylGroup ≃* (affineCoxeterMatrix t ht).Group :=
  coxeterMulEquivOfEquiv (affineTitsSystem D k htame).coxeterSystem
    (affineCoxeterMatrix t ht).toCoxeterSystem
    (affineTitsSimpleEquiv D k htame)
    (affineTitsSystem_coxeterMatrix_apply D k htame)

@[simp]
theorem affineTitsWeylMulEquiv_simple (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (s : (affineTitsSystem D k htame).simple) :
    affineTitsWeylMulEquiv D k htame s.1 =
      (affineCoxeterMatrix t ht).toCoxeterSystem.simple (affineTitsSimpleEquiv D k htame s) := by
  rw [← (affineTitsSystem D k htame).coxeterSystem_simple s]
  exact coxeterMulEquivOfEquiv_simple (affineTitsSystem D k htame).coxeterSystem
    (affineCoxeterMatrix t ht).toCoxeterSystem
    (affineTitsSimpleEquiv D k htame)
    (affineTitsSystem_coxeterMatrix_apply D k htame) s

/-- The affine Coxeter group `(affineCoxeterMatrix t ht).Group` is infinite. -/
theorem infinite_affineCoxeterGroup (D : t.ChevalleyDatum ht) (k : Type v) [Field k]
    (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice)) :
    Infinite (affineCoxeterMatrix t ht).Group := by
  let _ : Infinite (t.rationalRootSystem ht).affineWeylGroup := prInfinite_affWeylGrp t ht
  exact Equiv.infinite_iff
    ((affineTitsWeylMulEquiv D k htame).symm.trans (affineWeylGroupMulEquiv D k htame)).toEquiv
    |>.mpr inferInstance

/-- The canonical lift `prAffSimpleRep D k i` lies in the Bruhat cell of the simple reflection
`i`. -/
theorem affineSimpleRep_mem_affineTitsSystem_bruhatCell (D : t.ChevalleyDatum ht) (k : Type v)
    [Field k] (htame : ¬ ringChar k ∣ Nat.card ((Fin t.rank → ℤ) ⧸ D.weightLattice))
    (i : Option (Fin t.rank)) :
    (⟨(prAffSimpleRep D k i).1,
        affineWeylAmb_le_kottwitzKernel D k (prAffSimpleRep D k i).2⟩ : kottwitzKernel D k) ∈
      (affineTitsSystem D k htame).bruhatCell
        ((affineTitsWeylMulEquiv D k htame).symm
          ((affineCoxeterMatrix t ht).toCoxeterSystem.simple i)) := by
  let T := affineTitsSystem D k htame
  have hsym : (affineTitsWeylMulEquiv D k htame).symm
      ((affineCoxeterMatrix t ht).toCoxeterSystem.simple i) =
      ((affineTitsSimpleEquiv D k htame).symm i).1 := by
    apply (affineTitsWeylMulEquiv D k htame).injective
    rw [MulEquiv.apply_symm_apply, affineTitsWeylMulEquiv_simple, Equiv.apply_symm_apply]
  rw [hsym]
  have hr_eq : ((affineTitsSimpleEquiv D k htame).symm i).1 = QuotientGroup.mk
      (⟨⟨(prAffSimpleRep D k i).1,
          affineWeylAmb_le_kottwitzKernel D k (prAffSimpleRep D k i).2⟩,
        Subgroup.mem_subgroupOf.mpr (prAffSimpleRep D k i).2⟩ : T.subgroupN) := rfl
  rw [hr_eq, T.bruhatCell_mk]
  exact DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, 1, one_mem _, by simp⟩

end AffineTitsConstruction

end AlgebraicGeometry.Parahoric
