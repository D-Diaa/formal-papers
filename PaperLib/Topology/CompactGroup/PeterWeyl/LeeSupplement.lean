module

public import PaperLib.Topology.CompactGroup.Defs

import PaperLib.Topology.CompactGroup.PeterWeyl.ProductAutSplit
import PaperLib.Topology.LocallyCompactGroupLie.Basic
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
import Mathlib.Order.Zorn
import TauCeti.Geometry.Lie.Exponential.Basic
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion

/-!
# Lee's Total Disconnected Supplement Theorem for Compact Hausdorff Groups

This module completes the proof of Lee's total disconnected supplement theorem
(`compact_group_lee_supplement_proof`): every compact Hausdorff topological group `G` admits a
closed totally disconnected subgroup `E ≤ G` such that `Subgroup.connectedComponentOfOne G ⊔ E = ⊤`,
`(G° ⊓ E).Normal`, and `G° ⊓ E` is central in `G°`.

Starting from the central-intersection closed supplement `H ≤ G` constructed in
`PaperLib.Topology.CompactGroup.PeterWeyl.ProductAutSplit`, Zorn's lemma produces a minimal
closed supplement `E ≤ H`. If `E° ≠ ⊥`, profinite open-normal stabilization of the connected Lie
quotient torus and `m`-torsion 2-cocycle averaging on `L / T` construct a strictly smaller closed
supplement `E' < E`, contradicting minimality.

## Main declarations

- `TopologicalGroup.compact_group_lee_supplement_proof`
-/

@[expose] public section

noncomputable section

open Filter Function Set TopologicalSpace Topology
open TauCeti TauCeti.Lie
open scoped BigOperators ContDiff Manifold Pointwise

universe u

namespace TopologicalGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section Auxiliaries

private theorem exists_mul_eq_of_normal_sup_eq_top {G : Type*} [Group G] {N H : Subgroup G}
    [hN : N.Normal] (hNH : N ⊔ H = ⊤) (g : G) :
    ∃ n ∈ N, ∃ h ∈ H, n * h = g := by
  let M : Subgroup G :=
    { carrier := {x : G | ∃ n ∈ N, ∃ h ∈ H, n * h = x}
      one_mem' := ⟨1, N.one_mem, 1, H.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro a b ⟨n₁, hn₁, h₁, hh₁, rfl⟩ ⟨n₂, hn₂, h₂, hh₂, rfl⟩
        exact ⟨n₁ * (h₁ * n₂ * h₁⁻¹), N.mul_mem hn₁ (hN.conj_mem n₂ hn₂ h₁),
          h₁ * h₂, H.mul_mem hh₁ hh₂, by group⟩
      inv_mem' := by
        rintro a ⟨n, hn, h, hh, rfl⟩
        exact ⟨h⁻¹ * n⁻¹ * (h⁻¹)⁻¹, hN.conj_mem n⁻¹ (N.inv_mem hn) h⁻¹,
          h⁻¹, H.inv_mem hh, by group⟩ }
  have htop : (⊤ : Subgroup G) ≤ M :=
    hNH ▸ sup_le (fun n hn ↦ ⟨n, hn, 1, H.one_mem, mul_one n⟩)
      (fun h hh ↦ ⟨1, N.one_mem, h, hh, one_mul h⟩)
  exact htop (Subgroup.mem_top g)

private theorem finite_of_compact_discrete (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [DiscreteTopology X] : Finite X := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ({x} : Set X))
    (fun _ ↦ isOpen_discrete _) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, rfl⟩)
  refine Set.finite_univ_iff.mp (s.finite_toSet.subset fun x _ ↦ ?_)
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  have hxy' : x = y := hxy
  exact hxy' ▸ hy

end Auxiliaries

section TorusExtensionSplitting

private theorem pow_lieExp_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] (X : LeftInvariantDerivation 𝓘(ℝ, E) L) (k : ℕ) :
    (lieExp (I := 𝓘(ℝ, E)) X) ^ k = lieExp (I := 𝓘(ℝ, E)) ((k : ℝ) • X) := by
  have _ : IsTopologicalGroup L := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  rw [← lieExp_nsmul, Nat.cast_smul_eq_nsmul]

private theorem exists_finite_closed_supplement_of_open_normal_torus
    {L : Type u} [Group L] [TopologicalSpace L] [CompactSpace L]
    (hLie : IsFiniteDimRealLieGroup L)
    (T : Subgroup L) [hT_norm : T.Normal] (hT_open : IsOpen (T : Set L))
    (hT_conn : ConnectedSpace T) (hT_comm : IsMulCommutative T) (hT_ne_bot : T ≠ ⊥) :
    let _ : IsTopologicalGroup L := hLie.isTopologicalGroup
    ∃ K_L : Subgroup L,
      IsClosed (K_L : Set L) ∧
      T ⊔ K_L = ⊤ ∧
      K_L ≠ ⊤ := by
  classical
  have ⟨hT2, d_dim, cs, hLG⟩ := hLie
  let E_vec := EuclideanSpace ℝ (Fin d_dim)
  have _ : T2Space L := hT2
  let _ : ChartedSpace E_vec L := cs
  have _ : LieGroup 𝓘(ℝ, E_vec) ∞ L := hLG
  have _ : IsTopologicalGroup L := hLG.isTopologicalGroup
  have hT_cl : IsClosed (T : Set L) := T.isClosed_of_isOpen hT_open
  have hT_torus : IsTorus T :=
    { isCompact := hT_cl.isCompact
      isConnected := isConnected_iff_connectedSpace.mpr hT_conn
      isMulCommutative := hT_comm }
  let F := L ⧸ T
  have h1_open : IsOpen ({(1 : F)} : Set F) := by
    have heq : ({(1 : F)} : Set F) = (QuotientGroup.mk : L → F) '' (T : Set L) := by
      ext q
      constructor
      · rintro rfl
        exact ⟨1, T.one_mem, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact (QuotientGroup.eq_one_iff x).mpr hx
    rw [heq]
    exact QuotientGroup.isOpenMap_coe (N := T) (T : Set L) hT_open
  have _ : DiscreteTopology F := discreteTopology_iff_isOpen_singleton_one.mpr h1_open
  have _ : CompactSpace F := Quotient.compactSpace
  have _ : Finite F := finite_of_compact_discrete F
  let _ : Fintype F := Fintype.ofFinite F
  let m : ℕ := Fintype.card F
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hdiv_T : ∀ t : T, ∃ u : T, u ^ m = t := fun t ↦ by
    have ht_img : t.1 ∈ lieExp (I := 𝓘(ℝ, E_vec)) ''
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E_vec)) T : Set _) := by
      rw [hT_torus.image_lieExp_lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E_vec))]
      exact t.2
    obtain ⟨X, hX, hx_eq⟩ := ht_img
    let u_el : L := lieExp (I := 𝓘(ℝ, E_vec)) ((m : ℝ)⁻¹ • X)
    have hu_mem : u_el ∈ T :=
      lieExp_mem_of_mem_lieSubalgebraOfSubgroup hT_cl
        ((lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E_vec)) T).smul_mem _ hX)
    refine ⟨⟨u_el, hu_mem⟩, Subtype.ext ?_⟩
    change u_el ^ m = t.1
    rw [pow_lieExp_eq_smul, smul_smul, mul_inv_cancel₀ hm_ne, one_smul, hx_eq]
  let Tm : Subgroup L :=
    { carrier := {x : L | x ∈ T ∧ x ^ m = 1}
      one_mem' := ⟨T.one_mem, one_pow m⟩
      mul_mem' := fun {a b} ⟨haT, ha_m⟩ ⟨hbT, hb_m⟩ ↦ by
        refine ⟨T.mul_mem haT hbT, ?_⟩
        have hcomm : Commute a b :=
          congrArg Subtype.val (mul_comm' (⟨a, haT⟩ : T) ⟨b, hbT⟩)
        rw [hcomm.mul_pow, ha_m, hb_m, mul_one]
      inv_mem' := fun {a} ⟨haT, ha_m⟩ ↦ ⟨T.inv_mem haT, by rw [inv_pow, ha_m, inv_one]⟩ }
  have hTm_norm : Tm.Normal :=
    { conj_mem := fun x ⟨hxT, hxm⟩ g ↦ by
        refine ⟨hT_norm.conj_mem x hxT g, ?_⟩
        change (MulAut.conj g x) ^ m = 1
        rw [← map_pow, hxm, map_one] }
  have hTm_cl : IsClosed (Tm : Set L) :=
    hT_cl.inter (isClosed_singleton.preimage (continuous_pow m))
  have _ : DiscreteTopology Tm := by
    refine (discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := 𝓘(ℝ, E_vec)) hTm_cl).mpr ?_
    rw [eq_bot_iff]
    intro X hX
    rw [mem_lieSubalgebraOfSubgroup hTm_cl] at hX
    have hops : oneParameterSubgroup (I := 𝓘(ℝ, E_vec)) (G := L) X = 1 := by
      ext s
      obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective s
      rw [oneParameterSubgroup_apply]
      have hm_r := (hX (r / (m : ℝ))).2
      rw [pow_lieExp_eq_smul, smul_smul, mul_div_cancel₀ r hm_ne] at hm_r
      exact hm_r
    have hops0 : oneParameterSubgroup (I := 𝓘(ℝ, E_vec)) (G := L) 0 = 1 := by
      ext s
      obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective s
      rw [oneParameterSubgroup_apply, smul_zero, lieExp_zero]
      rfl
    have hX0 : X = 0 :=
      oneParameterSubgroup_injective (I := 𝓘(ℝ, E_vec)) (G := L) (hops.trans hops0.symm)
    rw [hX0]
    exact zero_mem ⊥
  have _ : CompactSpace Tm := isCompact_iff_compactSpace.mp hTm_cl.isCompact
  have _ : Finite Tm := finite_of_compact_discrete Tm
  let s_raw : F → L := fun x ↦ if x = 1 then 1 else (QuotientGroup.mk_surjective x).choose
  have hs_mk : ∀ x : F, (QuotientGroup.mk (s_raw x) : F) = x := fun x ↦ by
    by_cases hx : x = 1
    · subst hx
      simp [s_raw]
    · simp only [s_raw, hx, ↓reduceIte]
      exact (QuotientGroup.mk_surjective x).choose_spec
  have hs_one : s_raw 1 = 1 := by simp [s_raw]
  let c_coc : F → F → T := fun x y ↦
    ⟨(s_raw (x * y))⁻¹ * (s_raw x * s_raw y), by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.mk_mul, hs_mk, hs_mk, hs_mk, inv_mul_cancel]⟩
  have hcoc_eq : ∀ x y : F, s_raw x * s_raw y = s_raw (x * y) * (c_coc x y).1 := fun x y ↦ by
    dsimp only [c_coc]
    group
  let conjT : L → T →* T := fun l ↦
    { toFun := fun t ↦ ⟨l * t.1 * l⁻¹, hT_norm.conj_mem t.1 t.2 l⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by
        simp only [Subgroup.coe_mul]
        group) }
  have hcoc_id : ∀ x y z : F,
      c_coc (x * y) z * conjT (s_raw z)⁻¹ (c_coc x y) = c_coc x (y * z) * c_coc y z := by
    intro x y z
    refine Subtype.ext ?_
    have hlhs : (s_raw x * s_raw y) * s_raw z =
        s_raw (x * y * z) * ((c_coc (x * y) z).1 * ((s_raw z)⁻¹ * (c_coc x y).1 * s_raw z)) := by
      calc
        (s_raw x * s_raw y) * s_raw z
            = s_raw (x * y) * (c_coc x y).1 * s_raw z := by rw [hcoc_eq x y]
        _ = (s_raw (x * y) * s_raw z) * ((s_raw z)⁻¹ * (c_coc x y).1 * s_raw z) := by group
        _ = s_raw (x * y * z) * ((c_coc (x * y) z).1 *
              ((s_raw z)⁻¹ * (c_coc x y).1 * s_raw z)) := by
              rw [hcoc_eq (x * y) z]
              group
    have hrhs : s_raw x * (s_raw y * s_raw z) =
        s_raw (x * y * z) * ((c_coc x (y * z)).1 * (c_coc y z).1) := by
      calc
        s_raw x * (s_raw y * s_raw z)
            = s_raw x * (s_raw (y * z) * (c_coc y z).1) := by rw [hcoc_eq y z]
        _ = (s_raw x * s_raw (y * z)) * (c_coc y z).1 := by group
        _ = s_raw (x * y * z) * ((c_coc x (y * z)).1 * (c_coc y z).1) := by
              rw [hcoc_eq x (y * z), ← mul_assoc x y z, mul_assoc]
    have heq := (hlhs.symm.trans (mul_assoc (s_raw x) (s_raw y) (s_raw z))).trans hrhs
    have hcan := mul_left_cancel heq
    simpa [conjT] using hcan
  let _ : CommGroup T :=
    { (inferInstance : Group T) with mul_comm := mul_comm' }
  let B_fn : F → T := fun z ↦ ∏ x : F, c_coc x z
  have hB_one : B_fn 1 = 1 := by
    refine Finset.prod_eq_one fun x _ ↦ Subtype.ext ?_
    change (s_raw (x * 1))⁻¹ * (s_raw x * s_raw 1) = 1
    rw [mul_one, hs_one, mul_one, inv_mul_cancel]
  have hB_rel : ∀ y z : F,
      B_fn z * conjT (s_raw z)⁻¹ (B_fn y) = B_fn (y * z) * (c_coc y z) ^ m := fun y z ↦ by
    have hprod := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      fun x _ ↦ hcoc_id x y z
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← map_prod (conjT (s_raw z)⁻¹)] at hprod
    have hreidx : (∏ x : F, c_coc (x * y) z) = B_fn z :=
      Equiv.prod_comp (Equiv.mulRight y) (fun w ↦ c_coc w z)
    rwa [hreidx] at hprod
  choose u_raw hu_raw using fun z : F ↦ hdiv_T (B_fn z)⁻¹
  let u_fn : F → T := fun z ↦ if z = 1 then 1 else u_raw z
  have hu_one : u_fn 1 = 1 := by simp [u_fn]
  have hu_pow : ∀ z : F, (u_fn z) ^ m = (B_fn z)⁻¹ := fun z ↦ by
    by_cases hz : z = 1
    · subst hz
      rw [hu_one, hB_one, one_pow, inv_one]
    · simp only [u_fn, hz, ↓reduceIte]
      exact hu_raw z
  let s' : F → L := fun z ↦ s_raw z * (u_fn z).1
  have hs'_mk : ∀ z : F, (QuotientGroup.mk (s' z) : F) = z := fun z ↦ by
    dsimp only [s']
    rw [QuotientGroup.mk_mul, hs_mk z, (QuotientGroup.eq_one_iff _).mpr (u_fn z).2, mul_one]
  have hs'_one : s' 1 = 1 := by simp [s', hs_one, hu_one]
  let c' : F → F → T := fun y z ↦
    ⟨(s' (y * z))⁻¹ * (s' y * s' z), by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' T ((s' (y * z))⁻¹ * (s' y * s' z)) = 1
      rw [map_mul, map_inv, map_mul]
      change (QuotientGroup.mk (s' (y * z)) : F)⁻¹ *
        (QuotientGroup.mk (s' y) * QuotientGroup.mk (s' z)) = 1
      rw [hs'_mk, hs'_mk, hs'_mk, inv_mul_cancel]⟩
  have hc'_eq_T : ∀ y z : F,
      c' y z = (u_fn (y * z))⁻¹ * c_coc y z * conjT (s_raw z)⁻¹ (u_fn y) * u_fn z := by
    intro y z
    refine Subtype.ext ?_
    have hlhs : s' y * s' z =
        s_raw (y * z) * ((c_coc y z).1 * ((s_raw z)⁻¹ * (u_fn y).1 * s_raw z) * (u_fn z).1) := by
      dsimp only [s']
      calc
        (s_raw y * (u_fn y).1) * (s_raw z * (u_fn z).1)
            = (s_raw y * s_raw z) * ((s_raw z)⁻¹ * (u_fn y).1 * s_raw z) * (u_fn z).1 := by group
        _ = s_raw (y * z) * ((c_coc y z).1 *
              ((s_raw z)⁻¹ * (u_fn y).1 * s_raw z) * (u_fn z).1) := by
              rw [hcoc_eq y z]
              group
    change (s_raw (y * z) * (u_fn (y * z)).1)⁻¹ * (s' y * s' z) = _
    rw [hlhs]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, conjT, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv]
    group
  have hc'_torsion : ∀ y z : F, (c' y z).1 ∈ Tm := fun y z ↦ by
    refine ⟨(c' y z).2, ?_⟩
    have hpow_T : (c' y z) ^ m = 1 := by
      rw [hc'_eq_T, mul_pow, mul_pow, mul_pow, inv_pow, ← map_pow (conjT (s_raw z)⁻¹),
        hu_pow, hu_pow, hu_pow, inv_inv, map_inv]
      have hrel := hB_rel y z
      calc
        B_fn (y * z) * (c_coc y z) ^ m * (conjT (s_raw z)⁻¹ (B_fn y))⁻¹ * (B_fn z)⁻¹
            = (B_fn z * conjT (s_raw z)⁻¹ (B_fn y)) *
                (conjT (s_raw z)⁻¹ (B_fn y))⁻¹ * (B_fn z)⁻¹ := by rw [hrel]
        _ = 1 := by group
    exact congrArg Subtype.val hpow_T
  let K_L : Subgroup L :=
    { carrier := {l : L | (s' (QuotientGroup.mk l))⁻¹ * l ∈ Tm}
      one_mem' := by
        change (s' (QuotientGroup.mk 1))⁻¹ * 1 ∈ Tm
        rw [QuotientGroup.mk_one, hs'_one, inv_one, one_mul]
        exact Tm.one_mem
      mul_mem' := fun {a b} ha hb ↦ by
        let x : F := QuotientGroup.mk a
        let y : F := QuotientGroup.mk b
        let ta : L := (s' x)⁻¹ * a
        let tb : L := (s' y)⁻¹ * b
        have ha_eq : a = s' x * ta := by simp [ta]
        have hb_eq : b = s' y * tb := by simp [tb]
        have hprod_eq : (s' (QuotientGroup.mk (a * b)))⁻¹ * (a * b) =
            (c' x y).1 * ((s' y)⁻¹ * ta * (s' y)⁻¹⁻¹) * tb := by
          rw [QuotientGroup.mk_mul]
          change (s' (x * y))⁻¹ * (a * b) = _
          conv_lhs => rw [ha_eq, hb_eq]
          dsimp only [c']
          group
        change (s' (QuotientGroup.mk (a * b)))⁻¹ * (a * b) ∈ Tm
        rw [hprod_eq]
        exact Tm.mul_mem (Tm.mul_mem (hc'_torsion x y) (hTm_norm.conj_mem ta ha (s' y)⁻¹)) hb
      inv_mem' := fun {a} ha ↦ by
        let x : F := QuotientGroup.mk a
        let ta : L := (s' x)⁻¹ * a
        have ha_eq : a = s' x * ta := by simp [ta]
        have hinv_eq : (s' (QuotientGroup.mk a⁻¹))⁻¹ * a⁻¹ =
            ((s' x⁻¹)⁻¹ * ta⁻¹ * (s' x⁻¹)⁻¹⁻¹) * (c' x x⁻¹).1⁻¹ := by
          rw [QuotientGroup.mk_inv]
          change (s' x⁻¹)⁻¹ * a⁻¹ = _
          have hc_inv : ((c' x x⁻¹).1)⁻¹ = (s' x * s' x⁻¹)⁻¹ * s' (x * x⁻¹) := by
            dsimp only [c']
            group
          rw [hc_inv, mul_inv_cancel, hs'_one, mul_one]
          conv_lhs => rw [ha_eq]
          group
        change (s' (QuotientGroup.mk a⁻¹))⁻¹ * a⁻¹ ∈ Tm
        rw [hinv_eq]
        exact Tm.mul_mem (hTm_norm.conj_mem ta⁻¹ (Tm.inv_mem ha) (s' x⁻¹)⁻¹)
          (Tm.inv_mem (hc'_torsion x x⁻¹)) }
  have _ : Finite K_L := by
    let φ_bij : K_L → F × Tm := fun k ↦
      (QuotientGroup.mk k.1, ⟨(s' (QuotientGroup.mk k.1))⁻¹ * k.1, k.2⟩)
    refine Finite.of_injective φ_bij fun k₁ k₂ h ↦ Subtype.ext ?_
    have hmk : (QuotientGroup.mk k₁.1 : F) = QuotientGroup.mk k₂.1 := congrArg Prod.fst h
    have hrem : (s' (QuotientGroup.mk k₁.1))⁻¹ * k₁.1 = (s' (QuotientGroup.mk k₂.1))⁻¹ * k₂.1 :=
      congrArg (fun p : F × Tm ↦ p.2.1) h
    rw [hmk] at hrem
    exact mul_left_cancel hrem
  have hKL_fin : (K_L : Set L).Finite := Set.toFinite (K_L : Set L)
  have hKL_cl : IsClosed (K_L : Set L) := hKL_fin.isClosed
  have hT_sup_KL : T ⊔ K_L = ⊤ := by
    rw [eq_top_iff]
    intro l _
    let x : F := QuotientGroup.mk l
    have hsx_mem : s' x ∈ K_L := by
      change (s' (QuotientGroup.mk (s' x)))⁻¹ * s' x ∈ Tm
      rw [hs'_mk x, inv_mul_cancel]
      exact Tm.one_mem
    have ht_mem : l * (s' x)⁻¹ ∈ T := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs'_mk x,
        mul_inv_cancel]
    have hl_eq : l = (l * (s' x)⁻¹) * s' x := by group
    rw [hl_eq]
    exact Subgroup.mul_mem_sup ht_mem hsx_mem
  have hKL_ne_top : K_L ≠ ⊤ := by
    intro htop
    have hT_le_Tm : T ≤ Tm := by
      intro t ht
      have htK : t ∈ K_L := htop ▸ Subgroup.mem_top t
      change (s' (QuotientGroup.mk t))⁻¹ * t ∈ Tm at htK
      rwa [(QuotientGroup.eq_one_iff t).mpr ht, hs'_one, inv_one, one_mul] at htK
    let ι_T : T → Tm := fun t ↦ ⟨t.1, hT_le_Tm t.2⟩
    have _ : Finite T :=
      Finite.of_injective ι_T fun a b h ↦ Subtype.ext (congrArg (Subtype.val : Tm → L) h)
    have _ : DiscreteTopology T := Finite.instDiscreteTopology
    have _ : Subsingleton T := subsingleton_of_preconnected_totallyDisconnected
    obtain ⟨x, hxT, hx_ne⟩ : ∃ x ∈ T, x ≠ 1 := by
      by_contra! hall
      exact hT_ne_bot (eq_bot_iff.mpr fun x hxT ↦ Subgroup.mem_bot.mpr (hall x hxT))
    exact hx_ne (congrArg Subtype.val (Subsingleton.elim (⟨x, hxT⟩ : T) 1))
  exact ⟨K_L, hKL_cl, hT_sup_KL, hKL_ne_top⟩

end TorusExtensionSplitting

section ZornMinimalSupplement

private theorem exists_lieQuotientKernel_connected_eq_image_abelian
    {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    {e₀ : E} (he₀_ne : e₀ ≠ 1) :
    ∃ (N : Subgroup E) (_ : N.Normal),
      N.IsLieQuotientKernel ∧
      e₀ ∉ N ∧
      Subgroup.connectedComponentOfOne (E ⧸ N) =
        (Subgroup.connectedComponentOfOne E).map (QuotientGroup.mk' N) := by
  classical
  let E₀ : Subgroup E := Subgroup.connectedComponentOfOne E
  have hU_e₀ : ({e₀}ᶜ : Set E) ∈ 𝓝 (1 : E) :=
    isClosed_singleton.isOpen_compl.mem_nhds he₀_ne.symm
  obtain ⟨N₀, hN₀_lie, hN₀_sub⟩ := peterWeyl_exists_isLieQuotientKernel_subset_nhds hU_e₀
  have he₀_not_N₀ : e₀ ∉ N₀ := fun h ↦ hN₀_sub h rfl
  have _ : N₀.Normal := hN₀_lie.normal
  let L₀ := E ⧸ N₀
  have hLie₀ : IsFiniteDimRealLieGroup L₀ := hN₀_lie.isFiniteDimRealLieGroup
  obtain ⟨hT2₀, d₀, cs₀, hLG₀⟩ := hLie₀
  have _ : T2Space L₀ := hT2₀
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d₀)) L₀ := cs₀
  have _ : LieGroup (𝓡 d₀) ∞ L₀ := hLG₀
  let OpenNormE := {M : Subgroup E // IsOpen (M : Set E) ∧ M.Normal}
  have htop_openNorm : IsOpen ((⊤ : Subgroup E) : Set E) ∧ (⊤ : Subgroup E).Normal :=
    ⟨by
      rw [Subgroup.coe_top]
      exact isOpen_univ, inferInstance⟩
  let M_top : OpenNormE := ⟨⊤, htop_openNorm⟩
  have _ : Nonempty OpenNormE := ⟨M_top⟩
  have hOpenNorm_lie : ∀ M : OpenNormE, M.1.IsLieQuotientKernel := fun M ↦ by
    have _ : M.1.Normal := M.2.2
    have hcl : IsClosed (M.1 : Set E) := M.1.isClosed_of_isOpen M.2.1
    have hcomp : CompactSpace M.1 := isCompact_iff_compactSpace.mp hcl.isCompact
    have h1_open : IsOpen ({(1 : E ⧸ M.1)} : Set (E ⧸ M.1)) := by
      have heq : ({(1 : E ⧸ M.1)} : Set (E ⧸ M.1)) =
          (QuotientGroup.mk : E → E ⧸ M.1) '' (M.1 : Set E) := by
        ext q
        exact ⟨fun h ↦ h ▸ ⟨1, M.1.one_mem, rfl⟩,
          fun ⟨x, hx, hq⟩ ↦ hq ▸ (QuotientGroup.eq_one_iff x).mpr hx⟩
      rw [heq]
      exact QuotientGroup.isOpenMap_coe (N := M.1) (M.1 : Set E) M.2.1
    have _ : DiscreteTopology (E ⧸ M.1) := discreteTopology_iff_isOpen_singleton_one.mpr h1_open
    exact ⟨hcomp, M.2.2, isFiniteDimRealLieGroup_of_discreteTopology (E ⧸ M.1)⟩
  let openNormInf : OpenNormE → OpenNormE → OpenNormE := fun M₁ M₂ ↦
    ⟨M₁.1 ⊓ M₂.1, M₁.2.1.inter M₂.2.1,
      let _ := M₁.2.2
      let _ := M₂.2.2
      inferInstance⟩
  have hiInter_OpenNorm : (⋂ M : OpenNormE, (M.1 : Set E)) = (E₀ : Set E) := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro hall
      by_contra hxE₀
      let Q_E := E ⧸ E₀
      have _ : T2Space Q_E := t2Space_quotient_connectedComponentOfOne E
      have _ : CompactSpace Q_E := Quotient.compactSpace
      have _ : LocallyCompactSpace Q_E := WeaklyLocallyCompactSpace.locallyCompactSpace
      have _ : TotallyDisconnectedSpace Q_E := by
        let hhomeo := componentQuotientHomeomorph E
        exact ⟨fun s _ hs _ hx₁ _ hx₂ ↦ hhomeo.injective <|
          TotallyDisconnectedSpace.isTotallyDisconnected_univ (hhomeo '' s) (Set.subset_univ _)
            (hs.image hhomeo hhomeo.continuous.continuousOn) ⟨_, hx₁, rfl⟩ ⟨_, hx₂, rfl⟩⟩
      have hmk_ne : (QuotientGroup.mk x : Q_E) ≠ 1 := fun h1 ↦
        hxE₀ ((QuotientGroup.eq_one_iff x).mp h1)
      have hnhds : ({(QuotientGroup.mk x : Q_E)}ᶜ : Set Q_E) ∈ 𝓝 (1 : Q_E) :=
        isClosed_singleton.isOpen_compl.mem_nhds hmk_ne.symm
      obtain ⟨V, _, hV_sub⟩ :=
        exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace hnhds
      let W : Subgroup E := V.toSubgroup.comap (QuotientGroup.mk' E₀)
      have hW_open : IsOpen (W : Set E) := V.isOpen.preimage QuotientGroup.continuous_mk
      have hx_not_W : x ∉ W := fun hxW ↦ hV_sub hxW rfl
      have hcov_W : (Set.univ : Set E) ⊆ ⋃ y : E, (y * ·) '' (W : Set E) := fun z _ ↦
        Set.mem_iUnion.mpr ⟨z, 1, W.one_mem, mul_one z⟩
      obtain ⟨s_fin, hs_fin⟩ :=
        isCompact_univ.elim_finite_subcover (fun y : E ↦ (y * ·) '' (W : Set E))
          (fun y ↦ (Homeomorph.mulLeft y).isOpenMap _ hW_open) hcov_W
      let M_core : Subgroup E := ⨅ y : E, W.map (MulAut.conj y).toMonoidHom
      have hM_norm : M_core.Normal :=
        { conj_mem := fun m hm g ↦ Subgroup.mem_iInf.mpr fun y ↦ by
            obtain ⟨w, hw, hwy⟩ := Subgroup.mem_iInf.mp hm (g⁻¹ * y)
            refine ⟨w, hw, ?_⟩
            change y * w * y⁻¹ = g * m * g⁻¹
            have hwy' : g⁻¹ * y * w * (g⁻¹ * y)⁻¹ = m := hwy
            rw [← hwy']
            group }
      have hM_eq_fin : (M_core : Set E) =
          ⋂ y ∈ s_fin, (W.map (MulAut.conj y).toMonoidHom : Set E) := by
        ext z
        simp only [M_core, Subgroup.coe_iInf, Set.mem_iInter]
        refine ⟨fun h y _ ↦ h y, fun h y ↦ ?_⟩
        obtain ⟨y₀, hy₀_s, w₀, hw₀, rfl⟩ := Set.mem_iUnion₂.mp (hs_fin (Set.mem_univ y))
        have hy_map : W.map (MulAut.conj (y₀ * w₀)).toMonoidHom =
            W.map (MulAut.conj y₀).toMonoidHom := by
          have hw_map : W.map (MulAut.conj w₀).toMonoidHom = W := by
            ext u
            rw [Subgroup.mem_map]
            exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ W.mul_mem (W.mul_mem hw₀ hv) (W.inv_mem hw₀),
              fun hu ↦ ⟨w₀⁻¹ * u * w₀, W.mul_mem (W.mul_mem (W.inv_mem hw₀) hu) hw₀, by
                change w₀ * (w₀⁻¹ * u * w₀) * w₀⁻¹ = u
                group⟩⟩
          have hcomp : (MulAut.conj (y₀ * w₀)).toMonoidHom =
              (MulAut.conj y₀).toMonoidHom.comp (MulAut.conj w₀).toMonoidHom := by
            ext u
            simp [MulAut.conj_apply, mul_assoc]
          rw [hcomp, ← Subgroup.map_map, hw_map]
        rw [hy_map]
        exact h y₀ hy₀_s
      have hM_open : IsOpen (M_core : Set E) := by
        rw [hM_eq_fin]
        refine s_fin.finite_toSet.isOpen_biInter fun y _ ↦ ?_
        have hpre : (W.map (MulAut.conj y).toMonoidHom : Set E) =
            (fun z : E ↦ y⁻¹ * z * y) ⁻¹' (W : Set E) := by
          ext z
          rw [SetLike.mem_coe, Subgroup.mem_map]
          constructor
          · rintro ⟨w, hw, hzw⟩
            change y⁻¹ * z * y ∈ W
            have hzw' : y * w * y⁻¹ = z := hzw
            have heq : y⁻¹ * z * y = w := by
              rw [← hzw']
              group
            exact heq ▸ hw
          · intro hz
            refine ⟨y⁻¹ * z * y, hz, ?_⟩
            change y * (y⁻¹ * z * y) * y⁻¹ = z
            group
        rw [hpre]
        exact hW_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
      have hx_M : x ∈ M_core := hall ⟨M_core, hM_open, hM_norm⟩
      have hx_W : x ∈ W := by
        obtain ⟨w, hw, h1w⟩ := Subgroup.mem_iInf.mp hx_M 1
        have h1w' : 1 * w * 1⁻¹ = x := h1w
        have hwx : w = x := by simpa using h1w'
        exact hwx ▸ hw
      exact hx_not_W hx_W
    · intro hxE₀ M
      have hclopen : IsClopen (M.1 : Set E) := ⟨M.1.isClosed_of_isOpen M.2.1, M.2.1⟩
      exact isPreconnected_connectedComponent.subset_isClopen hclopen
        ⟨1, mem_connectedComponent, M.1.one_mem⟩ hxE₀
  let C_sub : OpenNormE → Subgroup L₀ := fun M ↦
    let _ : M.1.Normal := M.2.2
    (Subgroup.connectedComponentOfOne (E ⧸ (N₀ ⊓ M.1))).map
      (QuotientGroup.map (N₀ ⊓ M.1) N₀ (MonoidHom.id E) inf_le_left)
  have hC_cl_conn : ∀ M : OpenNormE, IsClosed (C_sub M : Set L₀) ∧ ConnectedSpace (C_sub M) :=
    fun M ↦ by
      let _ : M.1.Normal := M.2.2
      let φ_M : E ⧸ (N₀ ⊓ M.1) →* L₀ :=
        QuotientGroup.map (N₀ ⊓ M.1) N₀ (MonoidHom.id E) inf_le_left
      have hφ_cont : Continuous φ_M :=
        (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk
      have hcomp_Q : CompactSpace ↥(Subgroup.connectedComponentOfOne (E ⧸ (N₀ ⊓ M.1))) :=
        let _ : T2Space (E ⧸ (N₀ ⊓ M.1)) :=
          (Subgroup.IsLieQuotientKernel.inf hN₀_lie (hOpenNorm_lie M)).isFiniteDimRealLieGroup
            |>.t2Space
        let _ : CompactSpace (E ⧸ (N₀ ⊓ M.1)) := Quotient.compactSpace
        isCompact_iff_compactSpace.mp Subgroup.isClosed_connectedComponentOfOne.isCompact
      have himg_eq : (C_sub M : Set L₀) =
          φ_M '' (Subgroup.connectedComponentOfOne (E ⧸ (N₀ ⊓ M.1)) : Set _) :=
        Subgroup.coe_map _ _
      have hcl : IsClosed (C_sub M : Set L₀) := by
        rw [himg_eq]
        exact ((isCompact_iff_compactSpace.mpr hcomp_Q).image hφ_cont).isClosed
      have hconn : ConnectedSpace (C_sub M) := by
        refine isConnected_iff_connectedSpace.mp ?_
        rw [himg_eq]
        exact isConnected_connectedComponent.image _ hφ_cont.continuousOn
      exact ⟨hcl, hconn⟩
  have hC_mono : ∀ {M₁ M₂ : OpenNormE}, M₁.1 ≤ M₂.1 → C_sub M₁ ≤ C_sub M₂ :=
    fun {M₁ M₂} hle ↦ by
      have _ : M₁.1.Normal := M₁.2.2
      have _ : M₂.1.Normal := M₂.2.2
      have _ : (N₀ ⊓ M₁.1).Normal := inferInstance
      have _ : (N₀ ⊓ M₂.1).Normal := inferInstance
      let p₁₂ : E ⧸ (N₀ ⊓ M₁.1) →* E ⧸ (N₀ ⊓ M₂.1) :=
        QuotientGroup.map (N₀ ⊓ M₁.1) (N₀ ⊓ M₂.1) (MonoidHom.id E) (inf_le_inf_left N₀ hle)
      have hp_cont : Continuous p₁₂ :=
        (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk
      rintro _ ⟨q₁, hq₁, rfl⟩
      have hq₂ : p₁₂ q₁ ∈ Subgroup.connectedComponentOfOne (E ⧸ (N₀ ⊓ M₂.1)) :=
        (isPreconnected_connectedComponent.image p₁₂ hp_cont.continuousOn).subset_connectedComponent
          ⟨1, mem_connectedComponent, map_one p₁₂⟩ ⟨q₁, hq₁, rfl⟩
      refine ⟨p₁₂ q₁, hq₂, ?_⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
      rfl
  let dimFn : OpenNormE → ℕ := fun M ↦
    Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓡 d₀) (C_sub M))
  have hrange_ne : (Set.range dimFn).Nonempty := ⟨dimFn M_top, M_top, rfl⟩
  let minDim : ℕ := WellFounded.min wellFounded_lt (Set.range dimFn) hrange_ne
  obtain ⟨M₀, hM₀_dim⟩ : ∃ M₀ : OpenNormE, dimFn M₀ = minDim :=
    WellFounded.min_mem wellFounded_lt (Set.range dimFn) hrange_ne
  have hC_M₀_le_all : ∀ M : OpenNormE, C_sub M₀ ≤ M.1.map (QuotientGroup.mk' N₀) := fun M ↦ by
    let M' : OpenNormE := openNormInf M₀ M
    have hle₀ : C_sub M' ≤ C_sub M₀ := hC_mono inf_le_left
    have hlie_le : lieSubalgebraOfSubgroup (I := 𝓡 d₀) (C_sub M') ≤
        lieSubalgebraOfSubgroup (I := 𝓡 d₀) (C_sub M₀) := by
      intro X hX
      rw [mem_lieSubalgebraOfSubgroup (hC_cl_conn M').1] at hX
      rw [mem_lieSubalgebraOfSubgroup (hC_cl_conn M₀).1]
      exact fun t ↦ hle₀ (hX t)
    have hdim_le : minDim ≤ dimFn M' := by
      by_contra! hlt
      exact WellFounded.not_lt_min wellFounded_lt (Set.range dimFn) ⟨M', rfl⟩ hlt
    have hdim_eq : Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓡 d₀) (C_sub M')) =
        Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓡 d₀) (C_sub M₀)) :=
      le_antisymm (Submodule.finrank_mono hlie_le) (hM₀_dim.trans_le hdim_le)
    have hsub_eq : (lieSubalgebraOfSubgroup (I := 𝓡 d₀) (C_sub M')).toSubmodule =
        (lieSubalgebraOfSubgroup (I := 𝓡 d₀) (C_sub M₀)).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hlie_le hdim_eq
    have hlie_ge : lieSubalgebraOfSubgroup (I := 𝓡 d₀) (C_sub M₀) ≤
        lieSubalgebraOfSubgroup (I := 𝓡 d₀) (C_sub M') := fun X hX ↦ by
      change X ∈ (lieSubalgebraOfSubgroup (I := 𝓡 d₀) (C_sub M')).toSubmodule
      rw [hsub_eq]
      exact hX
    have hC_eq : C_sub M₀ ≤ C_sub M' :=
      le_of_lieSubalgebraOfSubgroup_le (hC_cl_conn M₀).1
        (isConnected_iff_connectedSpace.mpr (hC_cl_conn M₀).2).isPreconnected
        (hC_cl_conn M').1 hlie_ge
    refine hC_eq.trans ?_
    have _ : M'.1.Normal := M'.2.2
    have _ : (N₀ ⊓ M'.1).Normal := inferInstance
    let φ₂ : E ⧸ (N₀ ⊓ M'.1) →* E ⧸ M'.1 :=
      QuotientGroup.map (N₀ ⊓ M'.1) M'.1 (MonoidHom.id E) inf_le_right
    have hφ₂_cont : Continuous φ₂ :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk
    have h1_open' : IsOpen ({(1 : E ⧸ M'.1)} : Set (E ⧸ M'.1)) := by
      have heq : ({(1 : E ⧸ M'.1)} : Set (E ⧸ M'.1)) =
          (QuotientGroup.mk : E → E ⧸ M'.1) '' (M'.1 : Set E) := by
        ext q
        exact ⟨fun h ↦ h ▸ ⟨1, M'.1.one_mem, rfl⟩,
          fun ⟨x, hx, hq⟩ ↦ hq ▸ (QuotientGroup.eq_one_iff x).mpr hx⟩
      rw [heq]
      exact QuotientGroup.isOpenMap_coe (N := M'.1) (M'.1 : Set E) M'.2.1
    have _ : DiscreteTopology (E ⧸ M'.1) := discreteTopology_iff_isOpen_singleton_one.mpr h1_open'
    rintro _ ⟨q, hq, rfl⟩
    have hq_triv : φ₂ q = 1 := by
      have himg_conn : IsPreconnected (φ₂ '' connectedComponent (1 : E ⧸ (N₀ ⊓ M'.1))) :=
        isPreconnected_connectedComponent.image φ₂ hφ₂_cont.continuousOn
      have hsub_1 : φ₂ '' connectedComponent (1 : E ⧸ (N₀ ⊓ M'.1)) ⊆ {1} :=
        himg_conn.subset_isClopen ⟨isClosed_discrete _, isOpen_discrete _⟩
          ⟨1, ⟨1, mem_connectedComponent, map_one φ₂⟩, rfl⟩
      exact hsub_1 ⟨q, hq, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hxM' : x ∈ M'.1 := (QuotientGroup.eq_one_iff x).mp hq_triv
    exact ⟨x, hxM'.2, rfl⟩
  have hC_M₀_le_E₀ : C_sub M₀ ≤ E₀.map (QuotientGroup.mk' N₀) := by
    intro y hy
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective y
    let F_set : OpenNormE → Set E := fun M ↦ (M.1 : Set E) ∩ ((x₀ * ·) '' (N₀ : Set E))
    have hN₀_cl : IsClosed (N₀ : Set E) := by
      have heq : (N₀ : Set E) = (QuotientGroup.mk : E → L₀) ⁻¹' {1} := by
        ext u
        simp [QuotientGroup.eq_one_iff]
      exact heq ▸ isClosed_singleton.preimage QuotientGroup.continuous_mk
    have hF_cl : ∀ M : OpenNormE, IsClosed (F_set M) := fun M ↦
      (M.1.isClosed_of_isOpen M.2.1).inter ((Homeomorph.mulLeft x₀).isClosedMap _ hN₀_cl)
    have hF_comp : ∀ M : OpenNormE, IsCompact (F_set M) := fun M ↦ (hF_cl M).isCompact
    have hF_ne : ∀ M : OpenNormE, (F_set M).Nonempty := fun M ↦ by
      obtain ⟨u, huM, hux⟩ := hC_M₀_le_all M hy
      have hrel : x₀⁻¹ * u ∈ N₀ := QuotientGroup.eq.mp hux.symm
      exact ⟨u, huM, x₀⁻¹ * u, hrel, by group⟩
    have hF_dir : Directed (· ⊇ ·) F_set := fun M₁ M₂ ↦
      ⟨openNormInf M₁ M₂,
        Set.inter_subset_inter_left _ inf_le_left,
        Set.inter_subset_inter_left _ inf_le_right⟩
    obtain ⟨e_el, he_el⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F_set hF_dir hF_ne hF_comp hF_cl
    have he_E₀ : e_el ∈ E₀ := by
      have hmem : e_el ∈ ⋂ M : OpenNormE, (M.1 : Set E) :=
        Set.mem_iInter.mpr fun M ↦ (Set.mem_iInter.mp he_el M).1
      rwa [hiInter_OpenNorm] at hmem
    obtain ⟨n₀, hn₀, heq_x⟩ := (Set.mem_iInter.mp he_el M_top).2
    refine ⟨e_el, he_E₀, ?_⟩
    change (QuotientGroup.mk e_el : L₀) = QuotientGroup.mk x₀
    rw [← heq_x, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n₀).mpr hn₀, mul_one]
  let N : Subgroup E := N₀ ⊓ M₀.1
  have hN_lie : N.IsLieQuotientKernel :=
    Subgroup.IsLieQuotientKernel.inf hN₀_lie (hOpenNorm_lie M₀)
  have he₀_not_N : e₀ ∉ N := fun h ↦ he₀_not_N₀ h.1
  let _ : M₀.1.Normal := M₀.2.2
  let _ : N.Normal := hN_lie.normal
  refine ⟨N, hN_lie.normal, hN_lie, he₀_not_N, le_antisymm ?_ ?_⟩
  · intro q hq
    let φ₂ : E ⧸ N →* E ⧸ M₀.1 :=
      QuotientGroup.map N M₀.1 (MonoidHom.id E) inf_le_right
    have hφ₂_cont : Continuous φ₂ :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk
    have h1_open₀ : IsOpen ({(1 : E ⧸ M₀.1)} : Set (E ⧸ M₀.1)) := by
      have heq : ({(1 : E ⧸ M₀.1)} : Set (E ⧸ M₀.1)) =
          (QuotientGroup.mk : E → E ⧸ M₀.1) '' (M₀.1 : Set E) := by
        ext z
        exact ⟨fun h ↦ h ▸ ⟨1, M₀.1.one_mem, rfl⟩,
          fun ⟨x, hx, hq'⟩ ↦ hq' ▸ (QuotientGroup.eq_one_iff x).mpr hx⟩
      rw [heq]
      exact QuotientGroup.isOpenMap_coe (N := M₀.1) (M₀.1 : Set E) M₀.2.1
    have _ : DiscreteTopology (E ⧸ M₀.1) := discreteTopology_iff_isOpen_singleton_one.mpr h1_open₀
    have hq_M₀ : φ₂ q = 1 := by
      have himg_conn : IsPreconnected (φ₂ '' connectedComponent (1 : E ⧸ N)) :=
        isPreconnected_connectedComponent.image φ₂ hφ₂_cont.continuousOn
      have hsub_1 : φ₂ '' connectedComponent (1 : E ⧸ N) ⊆ {1} :=
        himg_conn.subset_isClopen ⟨isClosed_discrete _, isOpen_discrete _⟩
          ⟨1, ⟨1, mem_connectedComponent, map_one φ₂⟩, rfl⟩
      exact hsub_1 ⟨q, hq, rfl⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    have hu_M₀ : u ∈ M₀.1 := (QuotientGroup.eq_one_iff u).mp hq_M₀
    have hu_C : (QuotientGroup.mk u : L₀) ∈ E₀.map (QuotientGroup.mk' N₀) :=
      hC_M₀_le_E₀ ⟨QuotientGroup.mk u, hq, rfl⟩
    obtain ⟨e', he'_E₀, he'_eq⟩ := hu_C
    have hn_N₀ : (e')⁻¹ * u ∈ N₀ := QuotientGroup.eq.mp he'_eq
    have he'_M₀ : e' ∈ M₀.1 :=
      Set.mem_iInter.mp (hiInter_OpenNorm.symm ▸ (he'_E₀ : e' ∈ (E₀ : Set E))) M₀
    have hn_M₀ : (e')⁻¹ * u ∈ M₀.1 := M₀.1.mul_mem (M₀.1.inv_mem he'_M₀) hu_M₀
    exact ⟨e', he'_E₀, QuotientGroup.eq.mpr ⟨hn_N₀, hn_M₀⟩⟩
  · rintro _ ⟨e', he', rfl⟩
    exact (isPreconnected_connectedComponent.image (QuotientGroup.mk' N)
      QuotientGroup.continuous_mk.continuousOn).subset_connectedComponent
      ⟨1, mem_connectedComponent, rfl⟩ ⟨e', he', rfl⟩

/-- **Lee's total disconnected supplement theorem**: every compact Hausdorff topological group `G`
admits a closed totally disconnected subgroup `E ≤ G` such that
`Subgroup.connectedComponentOfOne G ⊔ E = ⊤`, `(G° ⊓ E).Normal`, and `G° ⊓ E` is central in `G°`.
-/
theorem compact_group_lee_supplement_proof (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    ∃ E : Subgroup G,
      IsClosed (E : Set G) ∧
      TotallyDisconnectedSpace E ∧
      Subgroup.connectedComponentOfOne G ⊔ E = ⊤ ∧
      (Subgroup.connectedComponentOfOne G ⊓ E).Normal ∧
      ∀ d ∈ Subgroup.connectedComponentOfOne G ⊓ E,
        ∀ g ∈ Subgroup.connectedComponentOfOne G, d * g = g * d := by
  classical
  let G₀ : Subgroup G := Subgroup.connectedComponentOfOne G
  have hG₀_cl : IsClosed (G₀ : Set G) := Subgroup.isClosed_connectedComponentOfOne
  obtain ⟨H, hH_cl, hGH_sup, hGH_comm⟩ := exists_closed_supplement_central_inf G
  let 𝒮 : Set (Subgroup G) := {K | IsClosed (K : Set G) ∧ K ≤ H ∧ G₀ ⊔ K = ⊤}
  have hH_mem : H ∈ 𝒮 := ⟨hH_cl, le_rfl, hGH_sup⟩
  have hzorn_chain : ∀ c ⊆ 𝒮, IsChain (· ≥ ·) c → ∀ K₀ ∈ c,
      ∃ lb ∈ 𝒮, ∀ K ∈ c, lb ≤ K := by
    intro c hc_sub hc_chain K₀ hK₀
    let lb : Subgroup G := ⨅ K ∈ c, K
    have hlb_cl : IsClosed (lb : Set G) := by
      simp only [lb, Subgroup.coe_iInf]
      exact isClosed_biInter fun K hK ↦ (hc_sub hK).1
    have hlb_le_H : lb ≤ H := (iInf₂_le K₀ hK₀).trans (hc_sub hK₀).2.1
    have hlb_sup : G₀ ⊔ lb = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have _ : Nonempty c := ⟨⟨K₀, hK₀⟩⟩
      let F_c : c → Set G := fun K ↦ (K.1 : Set G) ∩ {x : G | g * x⁻¹ ∈ G₀}
      have hFc_cl : ∀ K : c, IsClosed (F_c K) := fun K ↦
        (hc_sub K.2).1.inter (hG₀_cl.preimage (continuous_const.mul continuous_inv))
      have hFc_comp : ∀ K : c, IsCompact (F_c K) := fun K ↦ (hFc_cl K).isCompact
      have hFc_ne : ∀ K : c, (F_c K).Nonempty := fun K ↦ by
        obtain ⟨c₀, hc₀, k, hk, hck⟩ := exists_mul_eq_of_normal_sup_eq_top (hc_sub K.2).2.2 g
        refine ⟨k, hk, ?_⟩
        change g * k⁻¹ ∈ G₀
        have heq : g * k⁻¹ = c₀ := by
          rw [← hck]
          group
        exact heq ▸ hc₀
      have hFc_dir : Directed (· ⊇ ·) F_c := fun K₁ K₂ ↦ by
        rcases hc_chain.total K₁.2 K₂.2 with hle | hle
        · exact ⟨K₂, Set.inter_subset_inter_left _ hle, Subset.rfl⟩
        · exact ⟨K₁, Subset.rfl, Set.inter_subset_inter_left _ hle⟩
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        F_c hFc_dir hFc_ne hFc_comp hFc_cl
      have hx_lb : x ∈ lb :=
        Subgroup.mem_iInf.mpr fun K ↦ Subgroup.mem_iInf.mpr fun hK ↦
          (Set.mem_iInter.mp hx ⟨K, hK⟩).1
      have hgx_G₀ : g * x⁻¹ ∈ G₀ := (Set.mem_iInter.mp hx ⟨K₀, hK₀⟩).2
      have hg_eq : g = (g * x⁻¹) * x := by group
      rw [hg_eq]
      exact Subgroup.mul_mem_sup hgx_G₀ hx_lb
    exact ⟨lb, ⟨hlb_cl, hlb_le_H, hlb_sup⟩, fun K hK ↦ iInf₂_le K hK⟩
  obtain ⟨E, _, hE_min⟩ := zorn_ge_nonempty₀ 𝒮 hzorn_chain H hH_mem
  obtain ⟨hE_cl, hE_le_H, hGE_sup⟩ := hE_min.prop
  let D : Subgroup G := G₀ ⊓ E
  have hD_comm : ∀ d ∈ D, ∀ g ∈ G₀, d * g = g * d :=
    fun d hd g hg ↦ hGH_comm d ⟨hd.1, hE_le_H hd.2⟩ g hg
  have hD_norm : D.Normal := by
    refine ⟨fun d hd g ↦ ?_⟩
    obtain ⟨c, hc, e, he, rfl⟩ := exists_mul_eq_of_normal_sup_eq_top hGE_sup g
    have hed : e * d * e⁻¹ ∈ D :=
      ⟨Subgroup.Normal.conj_mem d hd.1 e, E.mul_mem (E.mul_mem he hd.2) (E.inv_mem he)⟩
    have hced : (c * e) * d * (c * e)⁻¹ = e * d * e⁻¹ := by
      have hcomm : (e * d * e⁻¹) * c = c * (e * d * e⁻¹) := hD_comm _ hed c hc
      calc
        (c * e) * d * (c * e)⁻¹ = c * (e * d * e⁻¹) * c⁻¹ := by group
        _ = ((e * d * e⁻¹) * c) * c⁻¹ := by rw [← hcomm]
        _ = e * d * e⁻¹ := by group
    exact hced ▸ hed
  have hE_td : TotallyDisconnectedSpace E := by
    by_contra hnot_td
    have _ : CompactSpace E := isCompact_iff_compactSpace.mp hE_cl.isCompact
    let E₀ : Subgroup E := Subgroup.connectedComponentOfOne E
    have hex_e₀ : ∃ e₀ ∈ E₀, e₀ ≠ 1 := by
      by_contra! hall
      apply hnot_td
      rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
      intro x
      have h1 : connectedComponent (1 : E) = {1} :=
        Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy))
          (Set.singleton_subset_iff.mpr mem_connectedComponent)
      have hmul : connectedComponent x = (x * ·) '' connectedComponent (1 : E) := by
        ext y
        constructor
        · intro hy
          refine ⟨x⁻¹ * y, ?_, by group⟩
          exact (isPreconnected_connectedComponent.image (x⁻¹ * ·)
            (continuous_const_mul x⁻¹).continuousOn).subset_connectedComponent
            ⟨x, mem_connectedComponent, inv_mul_cancel x⟩ ⟨y, hy, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact (isPreconnected_connectedComponent.image (x * ·)
            (continuous_const_mul x).continuousOn).subset_connectedComponent
            ⟨1, mem_connectedComponent, mul_one x⟩ ⟨z, hz, rfl⟩
      rw [hmul, h1, Set.image_singleton, mul_one]
    obtain ⟨e₀, he₀_mem, he₀_ne⟩ := hex_e₀
    have hE₀_le_G₀ : ∀ u ∈ E₀, u.1 ∈ G₀ := fun u hu ↦
      (isPreconnected_connectedComponent.image Subtype.val
        continuous_subtype_val.continuousOn).subset_connectedComponent
        ⟨1, mem_connectedComponent, rfl⟩ ⟨u, hu, rfl⟩
    have _ : IsMulCommutative E₀ :=
      ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext
        (hD_comm a.1.1 ⟨hE₀_le_G₀ a.1 a.2, a.1.2⟩ b.1.1 (hE₀_le_G₀ b.1 b.2)))⟩⟩
    obtain ⟨N, iNormN, hN_lie, he₀_not_N, hT_eq⟩ :=
      exists_lieQuotientKernel_connected_eq_image_abelian he₀_ne
    let _ : N.Normal := iNormN
    let L := E ⧸ N
    have _ : CompactSpace L := Quotient.compactSpace
    have hLieL : IsFiniteDimRealLieGroup L := hN_lie.isFiniteDimRealLieGroup
    have _ : T2Space L := hLieL.t2Space
    let T : Subgroup L := Subgroup.connectedComponentOfOne L
    have hT_open : IsOpen (T : Set L) := hLieL.isOpen_connectedComponent 1
    have hT_conn : ConnectedSpace T :=
      isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    have hT_comm : IsMulCommutative T :=
      ⟨⟨fun a b ↦ Subtype.ext (by
        have ha' : a.1 ∈ E₀.map (QuotientGroup.mk' N) := by
          rw [← hT_eq]
          exact a.2
        have hb' : b.1 ∈ E₀.map (QuotientGroup.mk' N) := by
          rw [← hT_eq]
          exact b.2
        obtain ⟨u, hu, hau⟩ := ha'
        obtain ⟨v, hv, hbv⟩ := hb'
        change a.1 * b.1 = b.1 * a.1
        rw [← hau, ← hbv, ← map_mul, ← map_mul]
        exact congrArg (fun z : E₀ ↦ QuotientGroup.mk' N z.1) (mul_comm' ⟨u, hu⟩ ⟨v, hv⟩))⟩⟩
    have hT_ne_bot : T ≠ ⊥ := by
      intro hbot
      have hmk_mem : (QuotientGroup.mk e₀ : L) ∈ T := by
        dsimp only [T, L]
        rw [hT_eq]
        exact ⟨e₀, he₀_mem, rfl⟩
      have hmk1 : (QuotientGroup.mk e₀ : L) = 1 := Subgroup.mem_bot.mp (hbot ▸ hmk_mem)
      exact he₀_not_N ((QuotientGroup.eq_one_iff e₀).mp hmk1)
    obtain ⟨K_L, hKL_cl, hT_sup_KL, hKL_ne_top⟩ :=
      exists_finite_closed_supplement_of_open_normal_torus hLieL T hT_open hT_conn hT_comm hT_ne_bot
    let K_E : Subgroup E := K_L.comap (QuotientGroup.mk' N)
    have hKE_cl : IsClosed (K_E : Set E) := hKL_cl.preimage QuotientGroup.continuous_mk
    let E' : Subgroup G := K_E.map E.subtype
    have hE'_cl : IsClosed (E' : Set G) := by
      have heq : (E' : Set G) = Subtype.val '' (K_E : Set E) := Subgroup.coe_map _ _
      rw [heq]
      exact (hKE_cl.isCompact.image continuous_subtype_val).isClosed
    have hE'_le_E : E' ≤ E := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hE_le_sup : E ≤ G₀ ⊔ E' := by
      intro x hxE
      let q : L := QuotientGroup.mk ⟨x, hxE⟩
      obtain ⟨t, ht, k, hk, htk⟩ := exists_mul_eq_of_normal_sup_eq_top hT_sup_KL q
      dsimp only [T, L] at ht
      rw [hT_eq] at ht
      obtain ⟨u₀, hu₀_E₀, rfl⟩ := ht
      have hk_lift : u₀⁻¹ * ⟨x, hxE⟩ ∈ K_E := by
        change QuotientGroup.mk (u₀⁻¹ * ⟨x, hxE⟩) ∈ K_L
        have hmk_eq : QuotientGroup.mk (u₀⁻¹ * ⟨x, hxE⟩) = k := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          change (QuotientGroup.mk' N u₀)⁻¹ * q = k
          rw [← htk, inv_mul_cancel_left]
        rwa [hmk_eq]
      have hx_eq : x = u₀.1 * (u₀⁻¹ * ⟨x, hxE⟩).1 := by
        simp [Subgroup.coe_mul]
      rw [hx_eq]
      exact Subgroup.mul_mem_sup (hE₀_le_G₀ u₀ hu₀_E₀) ⟨u₀⁻¹ * ⟨x, hxE⟩, hk_lift, rfl⟩
    have hGE'_sup : G₀ ⊔ E' = ⊤ :=
      top_unique (hGE_sup ▸ sup_le le_sup_left hE_le_sup)
    have hE'_mem : E' ∈ 𝒮 := ⟨hE'_cl, hE'_le_E.trans hE_le_H, hGE'_sup⟩
    have hE_le_E' : E ≤ E' := hE_min.2 hE'_mem hE'_le_E
    apply hKL_ne_top
    rw [eq_top_iff]
    intro q _
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨v, hv_KE, hvu⟩ := hE_le_E' u.2
    have hvu' : v = u := Subtype.ext hvu
    exact hvu' ▸ hv_KE
  exact ⟨E, hE_cl, hE_td, hGE_sup, hD_norm, hD_comm⟩

end ZornMinimalSupplement

end TopologicalGroup
