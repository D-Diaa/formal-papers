module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PraegerSocleAction
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import TauCeti.GroupTheory.Solvable

/-!
# Quasiprimitive Product Action Realization

This module proves the (under standard Lean axioms) Krasner–Kaloujnine product-action realization
theorem
(`PraegerSocle.exists_productAction_of_proper_proj`) for finite faithful quasiprimitive
permutation groups $(G, \Omega)$ whose unique minimal normal subgroup $N = \mathrm{Soc}(G) \simeq^*
(\mathrm{Fin}\,\ell \to T)$ ($\ell \ge 2$, $T$ nonabelian simple) is non-regular and has proper
coordinate projections $\pi_i(N_\omega) < T$.

Under these hypotheses, $(G, \Omega)$ admits a faithful wreath embedding
$e_G : G \simeq^* G' \le H \wr \mathrm{Sym}(\ell)$ with $H \le \mathrm{Perm}(\mathrm{Fin}\,d)$
($d \ge 5$) primitive and almost simple with $\mathrm{Soc}(H) \simeq^* T$, together with a
$G$-equivariant surjection $p_V : \Omega \to (\mathrm{Fin}\,\ell \to \mathrm{Fin}\,d)$ identifying
$\mathrm{Soc}(G)$ with the base socle $\mathrm{Soc}(H)^\ell$.
-/

@[expose] public section

namespace PraegerSocle

section ProductActionRealization

private lemma five_le_natCard_of_faithful_isNonabelianSimple {T Δ : Type*} [Group T]
    [Group.IsNonabelianSimple T] [Finite Δ] [MulAction T Δ] [FaithfulSMul T Δ] :
    5 ≤ Nat.card Δ := by
  by_contra hlt
  have hle : Nat.card Δ ≤ 4 := by omega
  have _ : Group.IsSolvable (Equiv.Perm Δ) := Equiv.Perm.isSolvable hle
  have hinj : Function.Injective (MulAction.toPermHom T Δ) := fun a b hab ↦
    eq_of_smul_eq_smul (α := Δ) fun x ↦ Equiv.Perm.ext_iff.mp hab x
  have hsolvT : Group.IsSolvable T :=
    Group.isSolvable_of_isSolvable_injective (f := MulAction.toPermHom T Δ) hinj
  exact Group.IsNonabelianSimple.not_isSolvable (T := T) hsolvT

private lemma exists_isCoatom_of_ne_top {H : Type*} [Group H] [Finite H] {U : Subgroup H}
    (hU : U ≠ ⊤) : ∃ M : Subgroup H, U ≤ M ∧ IsCoatom M := by
  suffices h : ∀ k : ℕ, ∀ K : Subgroup H, K ≠ ⊤ → Nat.card H - Nat.card K ≤ k →
      ∃ M : Subgroup H, K ≤ M ∧ IsCoatom M from
    h (Nat.card H - Nat.card U) U hU le_rfl
  intro k
  induction k with
  | zero =>
    intro K hK hle
    exfalso
    have hcard : Nat.card K = Nat.card H := by
      have h1 : Nat.card K ≤ Nat.card H := by
        let _ := Fintype.ofFinite H
        let _ := Fintype.ofFinite K
        simpa [Nat.card_eq_fintype_card] using Fintype.card_subtype_le (fun x : H ↦ x ∈ K)
      omega
    have hidx : K.index = 1 := by
      have hmul := Subgroup.card_mul_index K
      have hpos : 0 < Nat.card K := Nat.card_pos
      nlinarith
    exact hK (Subgroup.index_eq_one.mp hidx)
  | succ k ih =>
    intro K hK hle
    by_cases hcoat : IsCoatom K
    · exact ⟨K, le_rfl, hcoat⟩
    · have hex : ∃ K' : Subgroup H, K < K' ∧ K' ≠ ⊤ := by
        by_contra hnone
        push Not at hnone
        exact hcoat ⟨hK, hnone⟩
      obtain ⟨K', hKK', hK'top⟩ := hex
      have hlt : Nat.card K < Nat.card K' := by
        have hsub : (K : Set H) ⊂ (K' : Set H) := Set.ssubset_iff_subset_ne.mpr
          ⟨hKK'.le, fun hEq ↦ hKK'.ne (SetLike.coe_injective hEq)⟩
        have h1 : Nat.card K = (K : Set H).ncard := Nat.card_coe_set_eq (K : Set H)
        have h2 : Nat.card K' = (K' : Set H).ncard := Nat.card_coe_set_eq (K' : Set H)
        rw [h1, h2]
        exact Set.ncard_lt_ncard hsub (Set.toFinite _)
      obtain ⟨M, hK'M, hMcoat⟩ := ih K' hK'top (by omega)
      exact ⟨M, hKK'.le.trans hK'M, hMcoat⟩

/-- Every element of $N \simeq^* (\mathrm{Fin}\,\ell \to T)$ equals the ordered product of its
coordinate components `coordHom e i (e n i)` along `List.finRange ℓ`. -/
private lemma eq_listProd_coordHom {G T : Type*} [Group G] [Group T] {N : Subgroup G} {ℓ : ℕ}
    (e : N ≃* (Fin ℓ → T)) (n : N) :
    (n : G) = ((List.finRange ℓ).map fun i ↦ coordHom e i (e n i)).prod := by
  have hN : n = ((List.finRange ℓ).map fun i ↦
      (⟨coordHom e i (e n i), coordSubgroup_le e i ⟨e n i, rfl⟩⟩ : N)).prod := by
    apply e.injective; funext k
    have hlist : ∀ l : List (Fin ℓ), l.Nodup →
        e (l.map fun i ↦ (⟨coordHom e i (e n i), coordSubgroup_le e i ⟨e n i, rfl⟩⟩ : N)).prod k =
          if k ∈ l then e n k else 1 := fun l ↦ by
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, map_mul, Pi.mul_apply, ih hnd.2]
        by_cases hka : k = a
        · subst hka
          rw [eval_coordHom_self]
          simp [hnd.1]
        · rw [eval_coordHom_ne e hka, one_mul]
          simp [hka]
    simpa only [List.mem_finRange, ↓reduceIte] using
      (hlist (List.finRange ℓ) (List.nodup_finRange ℓ)).symm
  have hval := congrArg Subtype.val hN
  have hmap : ∀ l : List N, (l.prod : G) = (l.map Subtype.val).prod := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a tl ih => simp
  rw [hval, hmap, List.map_map]; rfl

private lemma comm_listProd {G : Type*} [Group G] {g : G} (l : List G)
    (hall : ∀ z ∈ l, z * g = g * z) : l.prod * g = g * l.prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.prod_cons, mul_assoc, ih fun z hz ↦ hall z (List.mem_cons_of_mem a hz), ← mul_assoc,
      hall a (List.mem_cons_self ..), mul_assoc]

/-- If $L \le G$ normalizes a nonabelian simple subgroup $T_0 \le L$ with $C = C_G(T_0) \cap L$,
then $L / (C \cap L)$ is almost simple with socle $(T_0 \cdot C) / C \simeq^* T_0$. -/
private lemma quotient_centralizer_almostSimple {G : Type*} [Group G]
    {T₀ L C : Subgroup G} [Group.IsNonabelianSimple T₀] (hT₀L : T₀ ≤ L)
    (hT₀norm : (T₀.subgroupOf L).Normal)
    (hCdef : ∀ x : G, x ∈ C ↔ x ∈ L ∧ ∀ t ∈ T₀, x * t = t * x)
    (hCNnorm : (C.subgroupOf L).Normal) :
    let q := QuotientGroup.mk' (C.subgroupOf L)
    let Tbar : Subgroup (L ⧸ C.subgroupOf L) := (T₀.subgroupOf L).map q
    Tbar.IsAlmostSimpleSocle ∧ Subgroup.socle (L ⧸ C.subgroupOf L) = Tbar ∧
      Nonempty (Tbar ≃* T₀) := by
  intro q Tbar
  let CN := C.subgroupOf L
  have hdisj : T₀.subgroupOf L ⊓ CN = ⊥ := eq_bot_iff.mpr fun x ⟨hxT, hxC⟩ ↦ by
    have hxC' : x.1 ∈ C := hxC
    rw [hCdef] at hxC'
    have hZ : (⟨x.1, hxT⟩ : T₀) ∈ Subgroup.center T₀ :=
      Subgroup.mem_center_iff.mpr fun t ↦ Subtype.ext (hxC'.2 t.1 t.2).symm
    rw [Group.IsNonabelianSimple.center_eq_bot (T := T₀), Subgroup.mem_bot] at hZ
    exact Subgroup.mem_bot.mpr (Subtype.ext (congrArg (Subtype.val : T₀ → G) hZ))
  have hTbar_norm : Tbar.Normal := ⟨fun y hy g ↦ by
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective CN g
    refine ⟨x * a * x⁻¹, hT₀norm.conj_mem a ha x, ?_⟩
    change q (x * a * x⁻¹) = q x * q a * (q x)⁻¹
    rw [map_mul, map_mul, map_inv]⟩
  let eT0 : T₀ ≃* T₀.subgroupOf L :=
    { toFun := fun t ↦ ⟨⟨t.1, hT₀L t.2⟩, t.2⟩
      invFun := fun t ↦ ⟨t.1.1, t.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hq_inj_on : Function.Injective (q.comp (T₀.subgroupOf L).subtype) :=
    (injective_iff_map_eq_one _).mpr fun x hx ↦ by
      have hxC : x.1 ∈ CN := (QuotientGroup.eq_one_iff _).mp hx
      have hm : x.1 ∈ T₀.subgroupOf L ⊓ CN := ⟨x.2, hxC⟩
      rw [hdisj, Subgroup.mem_bot] at hm; exact Subtype.ext hm
  have hTbar_eq : Tbar = (q.comp (T₀.subgroupOf L).subtype).range := by
    ext y; simp [Tbar, Subgroup.mem_map, MonoidHom.mem_range]
  let eT : T₀ ≃* Tbar :=
    (eT0.trans (MulEquiv.ofBijective (q.comp (T₀.subgroupOf L).subtype).rangeRestrict
      ⟨fun a b h ↦ hq_inj_on (congrArg Subtype.val h),
        (q.comp (T₀.subgroupOf L).subtype).rangeRestrict_surjective⟩)).trans
      (MulEquiv.subgroupCongr hTbar_eq.symm)
  have hSimple : Group.IsNonabelianSimple Tbar :=
    let _ : IsSimpleGroup Tbar := eT.symm.isSimpleGroup
    ⟨fun hComm ↦ Group.IsNonabelianSimple.not_isMulCommutative (G := T₀)
      (.of_comm fun a b ↦ eT.injective (by rw [map_mul, map_mul, mul_comm']))⟩
  have hcent : Subgroup.centralizer (Tbar : Set (L ⧸ CN)) = ⊥ := eq_bot_iff.mpr fun y hy ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective CN y
    rw [Subgroup.mem_bot]
    change (x : L ⧸ CN) = 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, hCdef]
    refine ⟨x.2, fun t ht ↦ ?_⟩
    have htbar : q ⟨t, hT₀L ht⟩ ∈ Tbar := ⟨⟨t, hT₀L ht⟩, ht, rfl⟩
    have hcomm : q ⟨t, hT₀L ht⟩ * q x = q x * q ⟨t, hT₀L ht⟩ :=
      Subgroup.mem_centralizer_iff.mp hy (q ⟨t, hT₀L ht⟩) htbar
    have hcomm' : q (x * ⟨t, hT₀L ht⟩ * x⁻¹ * ⟨t, hT₀L ht⟩⁻¹) = 1 := by
      simp only [map_mul, map_inv]; rw [← hcomm]; group
    have hmemC : x * ⟨t, hT₀L ht⟩ * x⁻¹ * ⟨t, hT₀L ht⟩⁻¹ ∈ CN :=
      (QuotientGroup.eq_one_iff _).mp hcomm'
    have hmemT : x * ⟨t, hT₀L ht⟩ * x⁻¹ * ⟨t, hT₀L ht⟩⁻¹ ∈ T₀.subgroupOf L :=
      (T₀.subgroupOf L).mul_mem (hT₀norm.conj_mem ⟨t, hT₀L ht⟩ ht x) ((T₀.subgroupOf L).inv_mem ht)
    have hm : x * ⟨t, hT₀L ht⟩ * x⁻¹ * ⟨t, hT₀L ht⟩⁻¹ ∈ T₀.subgroupOf L ⊓ CN := ⟨hmemT, hmemC⟩
    rw [hdisj, Subgroup.mem_bot] at hm
    have h1 := congrArg Subtype.val hm
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, OneMemClass.coe_one] at h1
    calc x.1 * t = (x.1 * t * x.1⁻¹ * t⁻¹) * t * x.1 := by group
      _ = t * x.1 := by rw [h1, one_mul]
  have hAS : Tbar.IsAlmostSimpleSocle := ⟨hTbar_norm, hSimple, hcent⟩
  exact ⟨hAS, hAS.socle_eq, ⟨eT.symm⟩⟩

/-- Krasner–Kaloujnine wreath embedding and equivariant surjection given the local quotient
component $H \simeq^* L / C \le \mathrm{Perm}(\mathrm{Fin}\,d)$. -/
private lemma wreath_embed_productAction {G Ω : Type*} [Group G] [MulAction G Ω]
    {N : Subgroup G} (hNnorm : N.Normal) (hCent : Subgroup.centralizer (N : Set G) = ⊥)
    {ℓ d : ℕ} {T : Subgroup G} [Group.IsNonabelianSimple T] (e : N ≃* (Fin ℓ → T))
    (act : G →* Equiv.Perm (Fin ℓ))
    (hact : ∀ (g : G) (i : Fin ℓ),
      (coordSubgroup e i).map (MulAut.conj g).toMonoidHom = coordSubgroup e (act g i))
    (hNker : N ≤ act.ker)
    {ω₀ : Ω} {i₀ : Fin ℓ}
    (hGtrans : MulAction.IsPretransitive G Ω)
    (hTransStab : MulAction.IsPretransitive
      (act.comp (MulAction.stabilizer G ω₀).subtype).range (Fin ℓ))
    {L C : Subgroup G}
    (hLdef : ∀ x : G, x ∈ L ↔ act x i₀ = i₀)
    (hCL : C ≤ L)
    (hCdef : ∀ x : G, x ∈ C ↔ x ∈ L ∧ ∀ t ∈ coordSubgroup e i₀, x * t = t * x)
    (hCNnorm : (C.subgroupOf L).Normal)
    {M₀ : Subgroup (L ⧸ C.subgroupOf L)}
    (hU₀M₀ : ((MulAction.stabilizer G ω₀).subgroupOf L).map
      (QuotientGroup.mk' (C.subgroupOf L)) ≤ M₀)
    (hTbar_trans : MulAction.IsPretransitive
      (((coordSubgroup e i₀).subgroupOf L).map (QuotientGroup.mk' (C.subgroupOf L)))
      ((L ⧸ C.subgroupOf L) ⧸ M₀))
    (eΔ : ((L ⧸ C.subgroupOf L) ⧸ M₀) ≃ Fin d)
    {H : Subgroup (Equiv.Perm (Fin d))}
    (eH : (L ⧸ C.subgroupOf L) ≃* H)
    (heH_smul : ∀ (h : L ⧸ C.subgroupOf L) (δ : (L ⧸ C.subgroupOf L) ⧸ M₀),
      eΔ (h • δ) = eH h • eΔ δ)
    (hSocH_eq : Subgroup.socle H =
      (((coordSubgroup e i₀).subgroupOf L).map (QuotientGroup.mk' (C.subgroupOf L))).map
        eH.toMonoidHom) :
    ∃ (G' : Subgroup (TauCeti.WreathProduct H (Fin ℓ))) (eG : G ≃* G')
      (pV : Ω → (Fin ℓ → Fin d)),
      Function.Surjective pV ∧ (∀ (g : G) (v : Ω), pV (g • v) = eG g • pV v) ∧
      ∀ g : G, g ∈ N ↔
        (eG g).1.right = 1 ∧ ∀ i : Fin ℓ, (eG g).1.left i ∈ Subgroup.socle H := by
  let CN : Subgroup L := C.subgroupOf L
  let q : L →* L ⧸ CN := QuotientGroup.mk' CN
  let T₀ : Subgroup G := coordSubgroup e i₀
  let Tbar : Subgroup (L ⧸ CN) := (T₀.subgroupOf L).map q
  have hNL : N ≤ L := fun n hn ↦ (hLdef n).mpr (by rw [MonoidHom.mem_ker.mp (hNker hn)]; rfl)
  have hT₀L : T₀ ≤ L := (coordSubgroup_le e i₀).trans hNL
  let rep : Fin ℓ → MulAction.stabilizer G ω₀ := fun i ↦
    (hTransStab.exists_smul_eq i₀ i).choose.2.choose
  have hrep : ∀ i : Fin ℓ, act (rep i).1 i₀ = i := fun i ↦ by
    have h1 := (hTransStab.exists_smul_eq i₀ i).choose_spec
    have h2 := (hTransStab.exists_smul_eq i₀ i).choose.2.choose_spec
    change (act.comp (MulAction.stabilizer G ω₀).subtype) (rep i) i₀ = i
    rw [h2]; exact h1
  have hcocycle_mem : ∀ (g : G) (i : Fin ℓ),
      (rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1 ∈ L := fun g i ↦ (hLdef _).mpr <| by
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hrep]
    have hgi : (act g) ((act g)⁻¹ i) = i := Equiv.apply_symm_apply (act g) i
    rw [hgi, Equiv.Perm.inv_eq_iff_eq]
    exact (hrep i).symm
  let embed : G →* TauCeti.WreathProduct H (Fin ℓ) :=
    { toFun := fun g ↦ SemidirectProduct.mk
        (fun i ↦ eH (q ⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, hcocycle_mem g i⟩)) (act g)
      map_one' := by
        refine SemidirectProduct.ext (funext fun i ↦ ?_) (map_one act)
        have h1 : (⟨(rep i).1⁻¹ * 1 * (rep ((act 1)⁻¹ i)).1, hcocycle_mem 1 i⟩ : L) = 1 :=
          Subtype.ext (by simp)
        change eH (q ⟨(rep i).1⁻¹ * 1 * (rep ((act 1)⁻¹ i)).1, hcocycle_mem 1 i⟩) = 1
        rw [h1, map_one, map_one]
      map_mul' := fun g₁ g₂ ↦ by
        refine SemidirectProduct.ext (funext fun i ↦ ?_) (map_mul act g₁ g₂)
        change eH (q ⟨(rep i).1⁻¹ * (g₁ * g₂) * (rep ((act (g₁ * g₂))⁻¹ i)).1, _⟩) =
          eH (q ⟨(rep i).1⁻¹ * g₁ * (rep ((act g₁)⁻¹ i)).1, _⟩) *
          eH (q ⟨(rep ((act g₁)⁻¹ i)).1⁻¹ * g₂ * (rep ((act g₂)⁻¹ ((act g₁)⁻¹ i))).1, _⟩)
        rw [← map_mul, ← map_mul]; congr 2; apply Subtype.ext
        simp only [Subgroup.coe_mul, map_mul, mul_inv_rev, Equiv.Perm.mul_apply]; group }
  have hembed_inj : Function.Injective embed := (injective_iff_map_eq_one embed).mpr fun g hg ↦ by
    have hact1 : act g = 1 := congrArg SemidirectProduct.right hg
    have hleft1 : ∀ i : Fin ℓ, (rep i).1⁻¹ * g * (rep i).1 ∈ C := fun i ↦ by
      have hi : (embed g).left i = 1 := congrFun (congrArg SemidirectProduct.left hg) i
      have h2 : q ⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, hcocycle_mem g i⟩ = 1 :=
        eH.injective (hi.trans (map_one eH).symm)
      have h3 : (⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, hcocycle_mem g i⟩ : L) ∈ CN :=
        (QuotientGroup.eq_one_iff _).mp h2
      have h3' : (rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1 ∈ C := h3
      simpa only [hact1, inv_one, Equiv.Perm.coe_one, id_eq] using h3'
    have hcentN : g ∈ Subgroup.centralizer (N : Set G) :=
      Subgroup.mem_centralizer_iff.mpr fun n hn ↦ by
        have hcomm_i : ∀ (i : Fin ℓ) (t : T),
            coordHom e i t * g = g * coordHom e i t := fun i t ↦ by
          have hconj_t : (rep i).1⁻¹ * coordHom e i t * (rep i).1 ∈ T₀ := by
            have hinv : act (rep i).1⁻¹ i = i₀ := by
              rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact (hrep i).symm
            have hm : (rep i).1⁻¹ * coordHom e i t * (rep i).1 ∈
                (coordSubgroup e i).map (MulAut.conj (rep i).1⁻¹).toMonoidHom :=
              ⟨coordHom e i t, ⟨t, rfl⟩, by simp⟩
            rw [hact (rep i).1⁻¹ i, hinv] at hm; exact hm
          have hc := ((hCdef _).mp (hleft1 i)).2 _ hconj_t
          calc coordHom e i t * g
              = (rep i).1 * (((rep i).1⁻¹ * coordHom e i t * (rep i).1) *
                  ((rep i).1⁻¹ * g * (rep i).1)) * (rep i).1⁻¹ := by group
            _ = (rep i).1 * (((rep i).1⁻¹ * g * (rep i).1) *
                  ((rep i).1⁻¹ * coordHom e i t * (rep i).1)) * (rep i).1⁻¹ := by rw [← hc]
            _ = g * coordHom e i t := by group
        have hn_eq : n = ((List.finRange ℓ).map fun i ↦ coordHom e i (e ⟨n, hn⟩ i)).prod :=
          eq_listProd_coordHom e ⟨n, hn⟩
        rw [hn_eq]
        refine comm_listProd _ fun z hz ↦ ?_
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
        exact hcomm_i i _
    rw [hCent, Subgroup.mem_bot] at hcentN; exact hcentN
  let G' : Subgroup (TauCeti.WreathProduct H (Fin ℓ)) := embed.range
  let eG : G ≃* G' := MulEquiv.ofBijective embed.rangeRestrict
    ⟨fun a b h ↦ hembed_inj (congrArg Subtype.val h), embed.rangeRestrict_surjective⟩
  let δ₀ : (L ⧸ CN) ⧸ M₀ := QuotientGroup.mk (1 : L ⧸ CN)
  have hstab_δ₀ : ∀ y : L ⧸ CN, y • δ₀ = δ₀ ↔ y ∈ M₀ := fun y ↦ by
    change QuotientGroup.mk (y * 1) = QuotientGroup.mk (1 : L ⧸ CN) ↔ y ∈ M₀
    rw [mul_one, QuotientGroup.eq]; simp
  let x₀ : Fin ℓ → Fin d := fun _ ↦ eΔ δ₀
  have hstab_x₀ : ∀ g ∈ MulAction.stabilizer G ω₀, eG g • x₀ = x₀ := fun g hg ↦ funext fun i ↦ by
    change eH (q ⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, hcocycle_mem g i⟩) • eΔ δ₀ = eΔ δ₀
    rw [← heH_smul]; congr 1
    have hmem : (rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1 ∈ MulAction.stabilizer G ω₀ :=
      (MulAction.stabilizer G ω₀).mul_mem
        ((MulAction.stabilizer G ω₀).mul_mem ((MulAction.stabilizer G ω₀).inv_mem (rep i).2) hg)
        (rep ((act g)⁻¹ i)).2
    have hqM₀ : q ⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, hcocycle_mem g i⟩ ∈ M₀ :=
      hU₀M₀ ⟨⟨_, hcocycle_mem g i⟩, hmem, rfl⟩
    exact (hstab_δ₀ _).mpr hqM₀
  let pick : Ω → G := fun v ↦ (hGtrans.exists_smul_eq ω₀ v).choose
  have hpick : ∀ v : Ω, pick v • ω₀ = v := fun v ↦ (hGtrans.exists_smul_eq ω₀ v).choose_spec
  let pV : Ω → (Fin ℓ → Fin d) := fun v ↦ eG (pick v) • x₀
  have hpV_eq : ∀ g : G, pV (g • ω₀) = eG g • x₀ := fun g ↦ by
    dsimp only [pV]
    have hstab : g⁻¹ * pick (g • ω₀) ∈ MulAction.stabilizer G ω₀ := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hpick, inv_smul_smul]
    calc eG (pick (g • ω₀)) • x₀ = eG (g * (g⁻¹ * pick (g • ω₀))) • x₀ := by simp
      _ = eG g • (eG (g⁻¹ * pick (g • ω₀)) • x₀) := by rw [map_mul, mul_smul]
      _ = eG g • x₀ := by rw [hstab_x₀ _ hstab]
  have hpV_equiv : ∀ (g : G) (v : Ω), pV (g • v) = eG g • pV v := fun g v ↦ by
    obtain ⟨h, rfl⟩ := hGtrans.exists_smul_eq ω₀ v
    rw [← mul_smul, hpV_eq, hpV_eq, map_mul, mul_smul]
  have hpV_surj : Function.Surjective pV := fun y ↦ by
    have hex_i : ∀ i : Fin ℓ, ∃ t : T,
        eH (q ⟨(rep i).1⁻¹ * coordHom e i t * (rep i).1, by
          have := hcocycle_mem (coordHom e i t) i
          rwa [MonoidHom.mem_ker.mp (hNker (coordSubgroup_le e i ⟨t, rfl⟩)), inv_one,
            Equiv.Perm.coe_one, id_eq] at this⟩) • eΔ δ₀ = y i := fun i ↦ by
      obtain ⟨tbar, htbar⟩ := hTbar_trans.exists_smul_eq δ₀ (eΔ.symm (y i))
      obtain ⟨x, hxT₀, hqx⟩ := tbar.2
      have hconj : (rep i).1 * x.1 * (rep i).1⁻¹ ∈ coordSubgroup e i := by
        have hm : (rep i).1 * x.1 * (rep i).1⁻¹ ∈ T₀.map (MulAut.conj (rep i).1).toMonoidHom :=
          ⟨x.1, hxT₀, rfl⟩
        rw [hact (rep i).1 i₀, hrep i] at hm; exact hm
      obtain ⟨t, ht⟩ := hconj
      refine ⟨t, ?_⟩
      have hsub : (⟨(rep i).1⁻¹ * coordHom e i t * (rep i).1, by
          have := hcocycle_mem (coordHom e i t) i
          rwa [MonoidHom.mem_ker.mp (hNker (coordSubgroup_le e i ⟨t, rfl⟩)), inv_one,
            Equiv.Perm.coe_one, id_eq] at this⟩ : L) = x := by
        apply Subtype.ext
        change (rep i).1⁻¹ * coordHom e i t * (rep i).1 = x.1
        rw [ht]; group
      rw [hsub, hqx, ← heH_smul]
      exact (congrArg eΔ htbar).trans (eΔ.apply_symm_apply (y i))
    choose t ht using hex_i
    let nN : N := e.symm t
    have hnN_eval : ∀ i : Fin ℓ, e nN i = t i := fun i ↦ congrFun (e.apply_symm_apply t) i
    refine ⟨nN.1 • ω₀, ?_⟩
    rw [hpV_eq nN.1]; funext i
    have hact_n : act nN.1 = 1 := MonoidHom.mem_ker.mp (hNker nN.2)
    change eH (q ⟨(rep i).1⁻¹ * nN.1 * (rep ((act nN.1)⁻¹ i)).1, hcocycle_mem nN.1 i⟩) • eΔ δ₀ = y i
    let nᵢ : N := ⟨coordHom e i (t i), coordSubgroup_le e i ⟨t i, rfl⟩⟩
    let rem : N := nᵢ⁻¹ * nN
    have hremi : e rem i = 1 := by
      simp only [rem, nᵢ, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, eval_coordHom_self,
        hnN_eval, inv_mul_cancel]
    have hmap : (coordSubgroup e i).map (MulAut.conj (rep i).1⁻¹).toMonoidHom =
        coordSubgroup e i₀ := by
      have hri : act (rep i).1⁻¹ i = i₀ := by
        rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact (hrep i).symm
      rw [hact (rep i).1⁻¹ i, hri]
    have hremconj_i₀ : e ⟨(rep i).1⁻¹ * rem.1 * (rep i).1,
        by simpa only [inv_inv] using hNnorm.conj_mem rem.1 rem.2 (rep i).1⁻¹⟩ i₀ = 1 := by
      have := eval_conj_eq_one_of_eval_eq_one e hmap hremi
      simpa only [inv_inv] using this
    have hremC : (rep i).1⁻¹ * rem.1 * (rep i).1 ∈ C :=
      (hCdef _).mpr ⟨hNL (by simpa only [inv_inv] using hNnorm.conj_mem rem.1 rem.2 (rep i).1⁻¹),
        comm_coordSubgroup_of_eval_eq_one e hremconj_i₀⟩
    have hq_eq : q ⟨(rep i).1⁻¹ * nN.1 * (rep ((act nN.1)⁻¹ i)).1, hcocycle_mem nN.1 i⟩ =
        q ⟨(rep i).1⁻¹ * coordHom e i (t i) * (rep i).1, by
          have := hcocycle_mem (coordHom e i (t i)) i
          rwa [MonoidHom.mem_ker.mp (hNker (coordSubgroup_le e i ⟨t i, rfl⟩)), inv_one,
            Equiv.Perm.coe_one, id_eq] at this⟩ := by
      have hsplitL : (⟨(rep i).1⁻¹ * nN.1 * (rep ((act nN.1)⁻¹ i)).1, hcocycle_mem nN.1 i⟩ : L) =
          ⟨(rep i).1⁻¹ * coordHom e i (t i) * (rep i).1, by
            have := hcocycle_mem (coordHom e i (t i)) i
            rwa [MonoidHom.mem_ker.mp (hNker (coordSubgroup_le e i ⟨t i, rfl⟩)), inv_one,
              Equiv.Perm.coe_one, id_eq] at this⟩ *
          ⟨(rep i).1⁻¹ * rem.1 * (rep i).1, hCL hremC⟩ := by
        apply Subtype.ext
        have h1 : nN.1 = nᵢ.1 * rem.1 := (congrArg Subtype.val (mul_inv_cancel_left nᵢ nN)).symm
        change (rep i).1⁻¹ * nN.1 * (rep ((act nN.1)⁻¹ i)).1 =
          ((rep i).1⁻¹ * coordHom e i (t i) * (rep i).1) * ((rep i).1⁻¹ * rem.1 * (rep i).1)
        rw [hact_n, inv_one, Equiv.Perm.coe_one, id_eq, h1]; dsimp only [nᵢ]; group
      have hq1 : q ⟨(rep i).1⁻¹ * rem.1 * (rep i).1, hCL hremC⟩ = 1 :=
        (QuotientGroup.eq_one_iff (N := CN) _).mpr hremC
      rw [hsplitL, map_mul, hq1, mul_one]
    rw [hq_eq]; exact ht i
  have hSocChar : ∀ g : G, g ∈ N ↔
      (eG g).1.right = 1 ∧ ∀ i : Fin ℓ, (eG g).1.left i ∈ Subgroup.socle H := fun g ↦ by
    refine ⟨fun hgN ↦ ⟨MonoidHom.mem_ker.mp (hNker hgN), fun i ↦ ?_⟩, fun ⟨hright, hleft⟩ ↦ ?_⟩
    · rw [hSocH_eq]
      change eH (q ⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, hcocycle_mem g i⟩) ∈
        Tbar.map eH.toMonoidHom
      refine ⟨q ⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, hcocycle_mem g i⟩, ?_, rfl⟩
      have hact1 : act g = 1 := MonoidHom.mem_ker.mp (hNker hgN)
      let xN : N := ⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, by
        rw [hact1, inv_one, Equiv.Perm.coe_one, id_eq]
        simpa only [inv_inv] using hNnorm.conj_mem g hgN (rep i).1⁻¹⟩
      let x₀N : N := ⟨coordHom e i₀ (e xN i₀), coordSubgroup_le e i₀ ⟨_, rfl⟩⟩
      let rN : N := x₀N⁻¹ * xN
      have hri₀ : e rN i₀ = 1 := by
        simp only [rN, x₀N, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, eval_coordHom_self,
          inv_mul_cancel]
      have hrC : rN.1 ∈ C := (hCdef _).mpr ⟨hNL rN.2, comm_coordSubgroup_of_eval_eq_one e hri₀⟩
      have hq_eq : q ⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, hcocycle_mem g i⟩ =
          q ⟨x₀N.1, hT₀L ⟨e xN i₀, rfl⟩⟩ := by
        have h1 : (⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, hcocycle_mem g i⟩ : L) =
            ⟨x₀N.1, hT₀L ⟨e xN i₀, rfl⟩⟩ * ⟨rN.1, hCL hrC⟩ := by
          apply Subtype.ext; exact (congrArg Subtype.val (mul_inv_cancel_left x₀N xN)).symm
        have hqr1 : q ⟨rN.1, hCL hrC⟩ = 1 := (QuotientGroup.eq_one_iff (N := CN) _).mpr hrC
        rw [h1, map_mul, hqr1, mul_one]
      rw [hq_eq]; exact ⟨⟨x₀N.1, hT₀L ⟨e xN i₀, rfl⟩⟩, ⟨e xN i₀, rfl⟩, rfl⟩
    · have hact1 : act g = 1 := hright
      have hfact : ∀ i : Fin ℓ, ∃ t : T,
          g⁻¹ * coordHom e i t ∈ Subgroup.centralizer (coordSubgroup e i : Set G) := fun i ↦ by
        have hi := hleft i
        rw [hSocH_eq] at hi
        obtain ⟨y, hyTbar, hyEq⟩ := hi
        have hqEq : q ⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, hcocycle_mem g i⟩ = y :=
          eH.injective hyEq.symm
        obtain ⟨x, hxT₀, rfl⟩ := hyTbar
        have hmemC : (⟨(rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1, hcocycle_mem g i⟩ : L)⁻¹ * x ∈ CN :=
          QuotientGroup.eq.mp hqEq
        have hconj : (rep i).1 * x.1 * (rep i).1⁻¹ ∈ coordSubgroup e i := by
          have hm : (rep i).1 * x.1 * (rep i).1⁻¹ ∈ T₀.map (MulAut.conj (rep i).1).toMonoidHom :=
            ⟨x.1, hxT₀, rfl⟩
          rw [hact (rep i).1 i₀, hrep i] at hm; exact hm
        obtain ⟨t, ht⟩ := hconj
        refine ⟨t, Subgroup.mem_centralizer_iff.mpr fun u hu ↦ ?_⟩
        have hu0 : (rep i).1⁻¹ * u * (rep i).1 ∈ T₀ := by
          have hinv : act (rep i).1⁻¹ i = i₀ := by
            rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact (hrep i).symm
          have hm : (rep i).1⁻¹ * u * (rep i).1 ∈
              (coordSubgroup e i).map (MulAut.conj (rep i).1⁻¹).toMonoidHom :=
            ⟨u, hu, by simp⟩
          rw [hact (rep i).1⁻¹ i, hinv] at hm; exact hm
        have hc := ((hCdef _).mp hmemC).2 _ hu0
        have hc' : (((rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1)⁻¹ * x.1) *
            ((rep i).1⁻¹ * u * (rep i).1) =
            ((rep i).1⁻¹ * u * (rep i).1) *
            (((rep i).1⁻¹ * g * (rep ((act g)⁻¹ i)).1)⁻¹ * x.1) := hc
        rw [hact1, inv_one, Equiv.Perm.coe_one, id_eq] at hc'
        have h1 := congrArg (fun z ↦ (rep i).1 * z * (rep i).1⁻¹) hc'
        have h2 : (g⁻¹ * coordHom e i t) * u = u * (g⁻¹ * coordHom e i t) := by
          have hlhs : (rep i).1 * (((rep i).1⁻¹ * g * (rep i).1)⁻¹ * x.1 *
              ((rep i).1⁻¹ * u * (rep i).1)) * (rep i).1⁻¹ =
              (g⁻¹ * ((rep i).1 * x.1 * (rep i).1⁻¹)) * u := by group
          have hrhs : (rep i).1 * (((rep i).1⁻¹ * u * (rep i).1) *
              (((rep i).1⁻¹ * g * (rep i).1)⁻¹ * x.1)) * (rep i).1⁻¹ =
              u * (g⁻¹ * ((rep i).1 * x.1 * (rep i).1⁻¹)) := by group
          rw [ht, ← hlhs, ← hrhs]; exact h1
        exact h2.symm
      choose t ht using hfact
      let nN : N := e.symm t
      have hnN_eval : ∀ i : Fin ℓ, e nN i = t i := fun i ↦ congrFun (e.apply_symm_apply t) i
      have hcomm : g⁻¹ * nN.1 ∈ Subgroup.centralizer (N : Set G) :=
        Subgroup.mem_centralizer_iff.mpr fun m hm ↦ by
          have hcomm_i : ∀ (i : Fin ℓ) (s : T),
              coordHom e i s * (g⁻¹ * nN.1) = (g⁻¹ * nN.1) * coordHom e i s := fun i s ↦ by
            let nᵢ : N := ⟨coordHom e i (t i), coordSubgroup_le e i ⟨t i, rfl⟩⟩
            let rem : N := nᵢ⁻¹ * nN
            have hremi : e rem i = 1 := by
              simp only [rem, nᵢ, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, eval_coordHom_self,
                hnN_eval, inv_mul_cancel]
            have hrem_comm : coordHom e i s * rem.1 = rem.1 * coordHom e i s :=
              (comm_coordSubgroup_of_eval_eq_one e hremi (coordHom e i s) ⟨s, rfl⟩).symm
            have hti : coordHom e i s * (g⁻¹ * nᵢ.1) = (g⁻¹ * nᵢ.1) * coordHom e i s :=
              Subgroup.mem_centralizer_iff.mp (ht i) (coordHom e i s) ⟨s, rfl⟩
            have hn_split : nN.1 = nᵢ.1 * rem.1 :=
              (congrArg Subtype.val (mul_inv_cancel_left nᵢ nN)).symm
            calc coordHom e i s * (g⁻¹ * nN.1)
                = (coordHom e i s * (g⁻¹ * nᵢ.1)) * rem.1 := by rw [hn_split]; group
              _ = ((g⁻¹ * nᵢ.1) * coordHom e i s) * rem.1 := by rw [hti]
              _ = (g⁻¹ * nᵢ.1) * (coordHom e i s * rem.1) := by rw [mul_assoc]
              _ = (g⁻¹ * nᵢ.1) * (rem.1 * coordHom e i s) := by rw [hrem_comm]
              _ = (g⁻¹ * nN.1) * coordHom e i s := by rw [hn_split]; group
          have hm_eq : m = ((List.finRange ℓ).map fun i ↦ coordHom e i (e ⟨m, hm⟩ i)).prod :=
            eq_listProd_coordHom e ⟨m, hm⟩
          rw [hm_eq]
          refine comm_listProd _ fun z hz ↦ ?_
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
          exact hcomm_i i _
      rw [hCent, Subgroup.mem_bot] at hcomm
      exact (eq_of_inv_mul_eq_one hcomm) ▸ nN.2
  exact ⟨G', eG, pV, hpV_surj, hpV_equiv, hSocChar⟩

/-- **Product-action realization**: in a finite faithful quasiprimitive action $(G, \Omega)$ with
unique minimal normal subgroup $N = \mathrm{Soc}(G) \simeq^* (\mathrm{Fin}\,\ell \to T)$
($\ell \ge 2$, $T$ nonabelian simple), if $N$ is not regular on $\Omega$ and the $i_0$-th coordinate
projection of $N_{\omega_0}$ is a proper subgroup of $T$, then $(G, \Omega)$ admits a full
product-action realization satisfying all conjuncts of `HasQuasiprimitiveArcType .productAction`. -/
theorem exists_productAction_of_proper_proj {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [MulAction.IsQuasiPreprimitive G Ω]
    (hMin : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G))
    (hCent : Subgroup.centralizer (Subgroup.socle G : Set G) = ⊥)
    (hNotReg : ¬ MulAction.IsRegular (Subgroup.socle G) Ω)
    {ℓ : ℕ} {T : Subgroup G} [Group.IsNonabelianSimple T]
    (e : Subgroup.socle G ≃* (Fin ℓ → T))
    (act : G →* Equiv.Perm (Fin ℓ))
    (hact : ∀ (g : G) (i : Fin ℓ),
      (coordSubgroup e i).map (MulAut.conj g).toMonoidHom = coordSubgroup e (act g i))
    (hNker : Subgroup.socle G ≤ act.ker)
    (hTrans : MulAction.IsPretransitive act.range (Fin ℓ))
    {ω₀ : Ω} {i₀ : Fin ℓ}
    (hProper : ((Pi.evalMonoidHom (fun _ : Fin ℓ ↦ T) i₀).comp
      (e.toMonoidHom.comp
        ((MulAction.stabilizer G ω₀).subgroupOf (Subgroup.socle G)).subtype)).range ≠ ⊤) :
    ∃ (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d)))
      (G' : Subgroup (TauCeti.WreathProduct H (Fin ℓ))),
      5 ≤ d ∧ MulAction.IsPreprimitive H (Fin d) ∧ MulAction.IsAlmostSimplePrimitive H (Fin d) ∧
      Nonempty (Subgroup.socle H ≃* T) ∧
      ∃ (eG : G ≃* G') (pV : Ω → (Fin ℓ → Fin d)),
        Function.Surjective pV ∧ (∀ (g : G) (v : Ω), pV (g • v) = eG g • pV v) ∧
        ∀ g : G, g ∈ Subgroup.socle G ↔
          (eG g).1.right = 1 ∧ ∀ i : Fin ℓ, (eG g).1.left i ∈ Subgroup.socle H := by
  let N := Subgroup.socle G
  have hNnorm : N.Normal := hMin.normal
  have hNtrans : MulAction.IsPretransitive N Ω :=
    MulAction.IsQuasiPreprimitive.isPretransitive_of_normal fun hfix ↦
      hMin.ne_bot <| eq_bot_iff.mpr fun n hn ↦ Subgroup.mem_bot.mpr <|
        eq_of_smul_eq_smul (α := Ω) fun ω ↦ by
          have hω : ω ∈ MulAction.fixedPoints N Ω := hfix ▸ Set.mem_univ ω
          exact (hω ⟨n, hn⟩).trans (one_smul G ω).symm
  have hGN : ∀ g : G, ∃ n : N, ∃ h : MulAction.stabilizer G ω₀, g = n.1 * h.1 := fun g ↦ by
    obtain ⟨n, hn⟩ := hNtrans.exists_smul_eq ω₀ (g • ω₀)
    refine ⟨n, ⟨n.1⁻¹ * g, ?_⟩, by group⟩
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; exact hn.symm
  have hTransStab : MulAction.IsPretransitive
      (act.comp (MulAction.stabilizer G ω₀).subtype).range (Fin ℓ) := ⟨fun i j ↦ by
    obtain ⟨⟨_, ⟨g, rfl⟩⟩, hg⟩ := hTrans.exists_smul_eq i j
    obtain ⟨n, h, rfl⟩ := hGN g
    refine ⟨⟨act h.1, ⟨h, rfl⟩⟩, ?_⟩
    have hn1 : act n.1 = 1 := MonoidHom.mem_ker.mp (hNker n.2)
    have hg' : act (n.1 * h.1) i = j := hg
    change act h.1 i = j
    simpa only [map_mul, hn1, one_mul] using hg'⟩
  let T₀ : Subgroup G := coordSubgroup e i₀
  have hT₀Simple : Group.IsNonabelianSimple T₀ :=
    let eT : T ≃* T₀ := MulEquiv.ofBijective (coordHom e i₀).rangeRestrict
      ⟨fun a b h ↦ coordHom_injective e i₀ (congrArg (Subtype.val : T₀ → G) h),
        (coordHom e i₀).rangeRestrict_surjective⟩
    let _ : IsSimpleGroup T₀ := eT.symm.isSimpleGroup
    ⟨fun hComm ↦ Group.IsNonabelianSimple.not_isMulCommutative (G := T)
      (.of_comm fun a b ↦ eT.injective (by rw [map_mul, map_mul, mul_comm']))⟩
  let L : Subgroup G :=
    { carrier := {g : G | act g i₀ = i₀}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change act (a * b) i₀ = i₀; rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
      inv_mem' := fun {a} ha ↦ by
        change act a⁻¹ i₀ = i₀; rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact ha.symm }
  have hLdef : ∀ x : G, x ∈ L ↔ act x i₀ = i₀ := fun _ ↦ Iff.rfl
  have hNL : N ≤ L := fun n hn ↦ by
    change act n i₀ = i₀; rw [MonoidHom.mem_ker.mp (hNker hn)]; rfl
  have hT₀L : T₀ ≤ L := (coordSubgroup_le e i₀).trans hNL
  have hT₀normL : (T₀.subgroupOf L).Normal := ⟨fun t ht x ↦ by
    have hm : x.1 * t.1 * x.1⁻¹ ∈ T₀.map (MulAut.conj x.1).toMonoidHom := ⟨t.1, ht, rfl⟩
    rw [hact x.1 i₀, x.2] at hm; exact hm⟩
  let C : Subgroup G := L ⊓ Subgroup.centralizer (T₀ : Set G)
  have hCL : C ≤ L := inf_le_left
  have hCdef : ∀ x : G, x ∈ C ↔ x ∈ L ∧ ∀ t ∈ T₀, x * t = t * x := fun x ↦ by
    simp only [C, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun t ht ↦ (h2 t ht).symm⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun t ht ↦ (h2 t ht).symm⟩⟩
  let CN : Subgroup L := C.subgroupOf L
  have hCNnorm : CN.Normal := ⟨fun c hc x ↦ by
    rw [Subgroup.mem_subgroupOf, hCdef] at hc ⊢
    refine ⟨(x * c * x⁻¹).2, fun t ht ↦ ?_⟩
    have hxt : x.1⁻¹ * t * x.1 ∈ T₀ := by
      have h1 := hT₀normL.conj_mem ⟨t, hT₀L ht⟩ ht x⁻¹
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using h1
    have hcomm := hc.2 _ hxt
    calc x.1 * c.1 * x.1⁻¹ * t = x.1 * (c.1 * (x.1⁻¹ * t * x.1)) * x.1⁻¹ := by group
      _ = x.1 * ((x.1⁻¹ * t * x.1) * c.1) * x.1⁻¹ := by rw [hcomm]
      _ = t * (x.1 * c.1 * x.1⁻¹) := by group⟩
  let q := QuotientGroup.mk' CN
  let Tbar : Subgroup (L ⧸ CN) := (T₀.subgroupOf L).map q
  have hASdata := quotient_centralizer_almostSimple hT₀L hT₀normL hCdef hCNnorm
  have hTbarAS : Tbar.IsAlmostSimpleSocle := hASdata.1
  have hSocTbar : Subgroup.socle (L ⧸ CN) = Tbar := hASdata.2.1
  obtain ⟨eTbarT₀⟩ := hASdata.2.2
  let proj : N →* T := (Pi.evalMonoidHom (fun _ : Fin ℓ ↦ T) i₀).comp e.toMonoidHom
  let R₀ : Subgroup T := (proj.comp ((MulAction.stabilizer G ω₀).subgroupOf N).subtype).range
  have hR₀_ne_top : R₀ ≠ ⊤ := hProper
  have hR₀_ne_bot : R₀ ≠ ⊥ := fun hbot ↦ hNotReg <| by
    refine ⟨⟨ω₀⟩, hNtrans, ?_⟩
    rw [MulAction.isSemiregular_iff_eq_one_of_smul_eq]
    intro n ω hnω
    obtain ⟨g, rfl⟩ := hNtrans.exists_smul_eq ω₀ ω
    have hstab : (g⁻¹ * n * g : N) ∈ (MulAction.stabilizer G ω₀).subgroupOf N := by
      rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]
      change (g.1⁻¹ * n.1 * g.1) • ω₀ = ω₀
      rw [mul_smul, mul_smul, inv_smul_eq_iff]; exact hnω
    have hall : ∀ i : Fin ℓ, e (g⁻¹ * n * g) i = 1 := fun i ↦ by
      obtain ⟨⟨_, ⟨h, rfl⟩⟩, hi⟩ := hTransStab.exists_smul_eq i i₀
      have hhi : act h.1 i = i₀ := hi
      have hconj_stab : (⟨h.1 * (g⁻¹ * n * g).1 * h.1⁻¹,
          hNnorm.conj_mem _ (g⁻¹ * n * g).2 h.1⟩ : N) ∈
          (MulAction.stabilizer G ω₀).subgroupOf N := by
        rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]
        have hh : h.1 • ω₀ = ω₀ := h.2
        have hhi' : h.1⁻¹ • ω₀ = ω₀ := by rw [inv_smul_eq_iff]; exact hh.symm
        have hstab' : (g⁻¹ * n * g).1 • ω₀ = ω₀ := hstab
        rw [mul_smul, mul_smul, hhi', hstab', hh]
      have hmemR : e ⟨h.1 * (g⁻¹ * n * g).1 * h.1⁻¹,
          hNnorm.conj_mem _ (g⁻¹ * n * g).2 h.1⟩ i₀ ∈ R₀ := ⟨⟨_, hconj_stab⟩, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmemR
      let x := g⁻¹ * n * g
      let xi : N := ⟨coordHom e i (e x i), coordSubgroup_le e i ⟨e x i, rfl⟩⟩
      let r : N := xi⁻¹ * x
      have hri : e r i = 1 := by
        simp only [r, xi, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, eval_coordHom_self,
          inv_mul_cancel]
      have hmap : (coordSubgroup e i).map (MulAut.conj h.1).toMonoidHom = coordSubgroup e i₀ := by
        rw [hact h.1 i, hhi]
      have hrconj : e ⟨h.1 * r.1 * h.1⁻¹, hNnorm.conj_mem r.1 r.2 h.1⟩ i₀ = 1 :=
        eval_conj_eq_one_of_eval_eq_one e hmap hri
      have hprod : (⟨h.1 * x.1 * h.1⁻¹, hNnorm.conj_mem x.1 x.2 h.1⟩ : N) =
          ⟨h.1 * xi.1 * h.1⁻¹, hNnorm.conj_mem xi.1 xi.2 h.1⟩ *
          ⟨h.1 * r.1 * h.1⁻¹, hNnorm.conj_mem r.1 r.2 h.1⟩ := by
        apply Subtype.ext
        have hx1 : x.1 = xi.1 * r.1 := (congrArg Subtype.val (mul_inv_cancel_left xi x)).symm
        change h.1 * x.1 * h.1⁻¹ = (h.1 * xi.1 * h.1⁻¹) * (h.1 * r.1 * h.1⁻¹)
        rw [hx1]; group
      have hxi0 : e ⟨h.1 * xi.1 * h.1⁻¹, hNnorm.conj_mem xi.1 xi.2 h.1⟩ i₀ = 1 := by
        have h1 := congrFun (congrArg e hprod) i₀
        rw [map_mul, Pi.mul_apply, hrconj, mul_one] at h1
        exact h1.symm.trans hmemR
      have hxi_mem : h.1 * xi.1 * h.1⁻¹ ∈ coordSubgroup e i₀ := by
        rw [← hmap]; exact ⟨xi.1, ⟨e x i, rfl⟩, rfl⟩
      have hxi_one : (⟨h.1 * xi.1 * h.1⁻¹, hNnorm.conj_mem xi.1 xi.2 h.1⟩ : N) = 1 :=
        e.injective <| funext fun j ↦ by
          rw [map_one, Pi.one_apply]
          by_cases hj : j = i₀
          · rw [hj]; exact hxi0
          · exact ((mem_coordSubgroup_iff e i₀).mp hxi_mem).2 j hj
      have hxi1 : xi.1 = 1 := by
        have h1 : h.1 * xi.1 * h.1⁻¹ = 1 := congrArg Subtype.val hxi_one
        calc xi.1 = h.1⁻¹ * (h.1 * xi.1 * h.1⁻¹) * h.1 := by group
          _ = 1 := by rw [h1]; group
      exact coordHom_injective e i (hxi1.trans (map_one _).symm)
    have h1 : g⁻¹ * n * g = 1 := e.injective <| funext fun i ↦ (hall i).trans (by simp)
    calc n = g * (g⁻¹ * n * g) * g⁻¹ := by group
      _ = 1 := by rw [h1]; group
  let R₀_G : Subgroup G := R₀.map (coordHom e i₀)
  have hLstab_norm_R₀ : ∀ x ∈ L, x ∈ MulAction.stabilizer G ω₀ →
      ∀ r ∈ R₀_G, x * r * x⁻¹ ∈ R₀_G := fun x hxL hxStab r hr ↦ by
    obtain ⟨t, ⟨⟨m, hm⟩, rfl⟩, rfl⟩ := hr
    let m' : N := ⟨x * m.1 * x⁻¹, hNnorm.conj_mem m.1 m.2 x⟩
    have hm' : m' ∈ (MulAction.stabilizer G ω₀).subgroupOf N := by
      rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]
      have hxi : x⁻¹ • ω₀ = ω₀ := by rw [inv_smul_eq_iff]; exact hxStab.symm
      have hm_s : m.1 • ω₀ = ω₀ := hm
      change (x * m.1 * x⁻¹) • ω₀ = ω₀
      rw [mul_smul, mul_smul, hxi, hm_s, hxStab]
    have hcoord_eq : coordHom e i₀ (e m' i₀) = x * coordHom e i₀ (e m i₀) * x⁻¹ := by
      let m₀ : N := ⟨coordHom e i₀ (e m i₀), coordSubgroup_le e i₀ ⟨e m i₀, rfl⟩⟩
      let rem : N := m₀⁻¹ * m
      have hremi : e rem i₀ = 1 := by
        simp only [rem, m₀, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, eval_coordHom_self,
          inv_mul_cancel]
      have hmap : (coordSubgroup e i₀).map (MulAut.conj x).toMonoidHom = coordSubgroup e i₀ := by
        rw [hact x i₀, hxL]
      have hremconj : e ⟨x * rem.1 * x⁻¹, hNnorm.conj_mem rem.1 rem.2 x⟩ i₀ = 1 :=
        eval_conj_eq_one_of_eval_eq_one e hmap hremi
      have hm_eq : m' = ⟨x * m₀.1 * x⁻¹, hNnorm.conj_mem m₀.1 m₀.2 x⟩ *
          ⟨x * rem.1 * x⁻¹, hNnorm.conj_mem rem.1 rem.2 x⟩ := by
        apply Subtype.ext
        have h1 : m.1 = m₀.1 * rem.1 := (congrArg Subtype.val (mul_inv_cancel_left m₀ m)).symm
        change x * m.1 * x⁻¹ = (x * m₀.1 * x⁻¹) * (x * rem.1 * x⁻¹)
        rw [h1]; group
      have hm'i : e m' i₀ = e ⟨x * m₀.1 * x⁻¹, hNnorm.conj_mem m₀.1 m₀.2 x⟩ i₀ := by
        rw [hm_eq, map_mul, Pi.mul_apply, hremconj, mul_one]
      have hcm₀ : x * m₀.1 * x⁻¹ ∈ coordSubgroup e i₀ := by
        rw [← hmap]; exact ⟨m₀.1, ⟨e m i₀, rfl⟩, rfl⟩
      have hEqN : (⟨coordHom e i₀ (e ⟨x * m₀.1 * x⁻¹, hNnorm.conj_mem m₀.1 m₀.2 x⟩ i₀),
            coordSubgroup_le e i₀ ⟨_, rfl⟩⟩ : N) =
          ⟨x * m₀.1 * x⁻¹, hNnorm.conj_mem m₀.1 m₀.2 x⟩ :=
        e.injective <| funext fun j ↦ by
          by_cases hj : j = i₀
          · rw [hj]; exact eval_coordHom_self e i₀ _
          · rw [eval_coordHom_ne e hj]; exact (((mem_coordSubgroup_iff e i₀).mp hcm₀).2 j hj).symm
      rw [hm'i]; exact congrArg Subtype.val hEqN
    exact ⟨e m' i₀, ⟨⟨m', hm'⟩, rfl⟩, hcoord_eq⟩
  let U₀ : Subgroup (L ⧸ CN) := ((MulAction.stabilizer G ω₀).subgroupOf L).map q
  have hTbar_not_le_U₀ : ¬ Tbar ≤ U₀ := fun hle ↦ by
    let R₀_T : Subgroup T₀ := R₀_G.subgroupOf T₀
    have hnorm : R₀_T.Normal := ⟨fun r hr t ↦ by
      have htbar : q ⟨t.1, hT₀L t.2⟩ ∈ U₀ := hle ⟨⟨t.1, hT₀L t.2⟩, t.2, rfl⟩
      obtain ⟨x, hxStab, hqx⟩ := htbar
      have hxinvt : x⁻¹ * ⟨t.1, hT₀L t.2⟩ ∈ CN := QuotientGroup.eq.mp hqx
      obtain ⟨_, hccomm⟩ := (hCdef _).mp hxinvt
      have hcomm : t.1 * r.1 * t.1⁻¹ = x.1 * r.1 * x.1⁻¹ := by
        have hc : (x.1⁻¹ * t.1) * r.1 = r.1 * (x.1⁻¹ * t.1) := hccomm r.1 r.2
        have h1 := congrArg (fun z ↦ x.1 * z * t.1⁻¹) hc
        have hl : x.1 * (x.1⁻¹ * t.1 * r.1) * t.1⁻¹ = t.1 * r.1 * t.1⁻¹ := by group
        have hr' : x.1 * (r.1 * (x.1⁻¹ * t.1)) * t.1⁻¹ = x.1 * r.1 * x.1⁻¹ := by group
        exact hl.symm.trans (h1.trans hr')
      change t.1 * r.1 * t.1⁻¹ ∈ R₀_G
      rw [hcomm]; exact hLstab_norm_R₀ x.1 x.2 hxStab r.1 hr⟩
    rcases (hT₀Simple.toIsSimpleGroup.eq_bot_or_eq_top_of_normal R₀_T) with hbot | htop
    · exact hR₀_ne_bot <| eq_bot_iff.mpr fun t ht ↦ by
        have hm : (⟨coordHom e i₀ t, ⟨t, rfl⟩⟩ : T₀) ∈ R₀_T := ⟨t, ht, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hm
        exact Subgroup.mem_bot.mpr
          (coordHom_injective e i₀ ((congrArg Subtype.val hm).trans (map_one _).symm))
    · exact hR₀_ne_top <| eq_top_iff.mpr fun t _ ↦ by
        have hm : (⟨coordHom e i₀ t, ⟨t, rfl⟩⟩ : T₀) ∈ R₀_T := by rw [htop]; trivial
        obtain ⟨t', ht', htEq⟩ := hm
        exact coordHom_injective e i₀ htEq ▸ ht'
  have hU₀_ne_top : U₀ ≠ ⊤ := fun htop ↦ hTbar_not_le_U₀ (htop ▸ le_top)
  have hTbar_sup_U₀ : Tbar ⊔ U₀ = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective CN y
    obtain ⟨n, h, hx⟩ := hGN x.1
    let n₀ : N := ⟨coordHom e i₀ (e n i₀), coordSubgroup_le e i₀ ⟨e n i₀, rfl⟩⟩
    let r : N := n₀⁻¹ * n
    have hri₀ : e r i₀ = 1 := by
      simp only [r, n₀, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, eval_coordHom_self,
        inv_mul_cancel]
    have hrC : r.1 ∈ C := (hCdef _).mpr ⟨hNL r.2, comm_coordSubgroup_of_eval_eq_one e hri₀⟩
    have hhL : h.1 ∈ L := by
      change act h.1 i₀ = i₀
      have h1 : act x.1 i₀ = act n.1 (act h.1 i₀) := by rw [hx, map_mul, Equiv.Perm.mul_apply]
      rw [MonoidHom.mem_ker.mp (hNker n.2)] at h1; exact h1.symm.trans x.2
    have hx_eq : x = ⟨n₀.1, hT₀L ⟨e n i₀, rfl⟩⟩ * ⟨r.1, hCL hrC⟩ * ⟨h.1, hhL⟩ := by
      apply Subtype.ext; change x.1 = n₀.1 * r.1 * h.1
      have : n₀.1 * r.1 = n.1 := congrArg Subtype.val (mul_inv_cancel_left n₀ n)
      rw [this]; exact hx
    have hqr : q ⟨r.1, hCL hrC⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hrC
    rw [hx_eq, map_mul, map_mul, hqr, mul_one]
    exact Subgroup.mul_mem _
      (le_sup_left (a := Tbar) (b := U₀) ⟨⟨n₀.1, hT₀L ⟨e n i₀, rfl⟩⟩, ⟨e n i₀, rfl⟩, rfl⟩)
      (le_sup_right (a := Tbar) (b := U₀) ⟨⟨h.1, hhL⟩, h.2, rfl⟩)
  obtain ⟨M₀, hU₀M₀, hM₀coat⟩ := exists_isCoatom_of_ne_top hU₀_ne_top
  have hTbar_not_le_M₀ : ¬ Tbar ≤ M₀ := fun hle ↦
    hM₀coat.1 (eq_top_iff.mpr (hTbar_sup_U₀ ▸ sup_le hle hU₀M₀))
  let H₀ := L ⧸ CN
  let Δ := H₀ ⧸ M₀
  let δ₀ : Δ := QuotientGroup.mk (1 : H₀)
  have hstab_δ₀ : ∀ y : H₀, y • δ₀ = δ₀ ↔ y ∈ M₀ := fun y ↦ by
    change QuotientGroup.mk (y * 1) = QuotientGroup.mk (1 : H₀) ↔ y ∈ M₀
    rw [mul_one, QuotientGroup.eq]; simp
  have _ : Nontrivial Δ := by
    have hex : ∃ y : H₀, y ∉ M₀ := by
      by_contra hall; push Not at hall
      exact hM₀coat.1 (eq_top_iff.mpr fun y _ ↦ hall y)
    obtain ⟨y, hy⟩ := hex
    exact ⟨⟨QuotientGroup.mk y, δ₀, fun hEq ↦ hy ((hstab_δ₀ y).mp <| by
      change QuotientGroup.mk (y * 1) = δ₀; rw [mul_one]; exact hEq)⟩⟩
  let d := Nat.card Δ
  let eΔ : Δ ≃ Fin d := Finite.equivFin Δ
  have _ : Nontrivial (Fin d) := eΔ.symm.nontrivial
  have hprimH₀ : MulAction.IsPreprimitive H₀ Δ := by
    rw [MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer H₀ δ₀]
    refine ⟨inferInstance, ?_⟩
    have hstab1 : MulAction.stabilizer H₀ δ₀ = M₀ := by ext y; exact hstab_δ₀ y
    rwa [hstab1]
  have hfaithH₀ : FaithfulSMul H₀ Δ := by
    have hker : (MulAction.toPermHom H₀ Δ).ker = ⊥ := by
      let K := (MulAction.toPermHom H₀ Δ).ker
      have hKM₀ : K ≤ M₀ := fun y hy ↦ (hstab_δ₀ y).mp <|
        Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hy) δ₀
      by_contra hKne
      obtain ⟨M, hMmin, hMK⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot
        (K := K) hKne
      have hMT : M = Tbar := by
        have hle := Subgroup.le_socle_of_isMinimalNormal hMmin
        rw [hSocTbar] at hle
        have _ : (M.subgroupOf Tbar).Normal := ⟨fun m hm t ↦ hMmin.normal.conj_mem m.1 hm t.1⟩
        have htop := (hTbarAS.isNonabelianSimple.toIsSimpleGroup.eq_bot_or_eq_top_of_normal
          (M.subgroupOf Tbar)).resolve_left fun hbot ↦ hMmin.ne_bot <| eq_bot_iff.mpr fun z hz ↦ by
            have hm : (⟨z, hle hz⟩ : Tbar) ∈ M.subgroupOf Tbar := hz
            rw [hbot, Subgroup.mem_bot] at hm; exact Subgroup.mem_bot.mpr (congrArg Subtype.val hm)
        exact le_antisymm hle fun z hz ↦ by
          have hm : (⟨z, hz⟩ : Tbar) ∈ M.subgroupOf Tbar := by rw [htop]; trivial
          exact hm
      exact hTbar_not_le_M₀ (hMT ▸ hMK.trans hKM₀)
    exact ⟨fun {a b} hab ↦ ((MonoidHom.ker_eq_bot_iff _).mp hker) (Equiv.Perm.ext hab)⟩
  let permCongrHom : Equiv.Perm Δ ≃* Equiv.Perm (Fin d) :=
    MulEquiv.mk (Equiv.permCongr eΔ) (fun _ _ ↦ Equiv.permCongr_mul _ _ _)
  let toPermFin : H₀ →* Equiv.Perm (Fin d) :=
    permCongrHom.toMonoidHom.comp (MulAction.toPermHom H₀ Δ)
  have htoPermFin_inj : Function.Injective toPermFin :=
    permCongrHom.injective.comp fun a b hab ↦
      eq_of_smul_eq_smul (α := Δ) fun x ↦ Equiv.Perm.ext_iff.mp hab x
  let H : Subgroup (Equiv.Perm (Fin d)) := toPermFin.range
  let eH : H₀ ≃* H := MulEquiv.ofBijective toPermFin.rangeRestrict
    ⟨fun a b h ↦ htoPermFin_inj (congrArg Subtype.val h), toPermFin.rangeRestrict_surjective⟩
  have heH_smul : ∀ (h : H₀) (δ : Δ), eΔ (h • δ) = eH h • eΔ δ := fun h δ ↦ by
    change eΔ (h • δ) = (permCongrHom (MulAction.toPermHom H₀ Δ h)) (eΔ δ)
    simp [permCongrHom, Equiv.permCongr_apply]
  have hprimH : MulAction.IsPreprimitive H (Fin d) := by
    have htrH : MulAction.IsPretransitive H (Fin d) := ⟨fun a b ↦ by
      obtain ⟨h, hh⟩ := hprimH₀.toIsPretransitive.exists_smul_eq (eΔ.symm a) (eΔ.symm b)
      exact ⟨eH h, by rw [← eΔ.apply_symm_apply a, ← heH_smul, hh, eΔ.apply_symm_apply]⟩⟩
    rw [MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer H (eΔ δ₀)]
    refine ⟨htrH, ?_⟩
    have hstab : (MulAction.stabilizer H₀ δ₀).map eH.toMonoidHom =
        MulAction.stabilizer H (eΔ δ₀) := by
      ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAction.mem_stabilizer_iff]
      refine ⟨fun ⟨h, hh, hEq⟩ ↦ hEq ▸ by rw [← heH_smul, hh],
        fun hy ↦ ⟨eH.symm y, eΔ.injective (by rw [heH_smul, eH.apply_symm_apply, hy]),
          eH.apply_symm_apply y⟩⟩
    have hcoat0 := MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive H₀ δ₀
    refine ⟨fun htop ↦ hcoat0.1 <| Subgroup.map_injective (f := eH.toMonoidHom) eH.injective <| by
        rw [hstab, htop, Subgroup.map_top_of_surjective eH.toMonoidHom eH.surjective],
      fun K hlt ↦ ?_⟩
    have hlt' : MulAction.stabilizer H₀ δ₀ < K.comap eH.toMonoidHom := by
      refine lt_of_le_of_ne (fun x hx ↦ hlt.le (hstab ▸ ⟨x, hx, rfl⟩)) fun hEq ↦ hlt.ne ?_
      ext y; refine ⟨fun hy ↦ hlt.le hy, fun hy ↦ ?_⟩
      have hm : eH.symm y ∈ K.comap eH.toMonoidHom := by simp [hy]
      rw [← hEq] at hm; exact hstab ▸ ⟨eH.symm y, hm, eH.apply_symm_apply y⟩
    have hKtop := hcoat0.2 _ hlt'
    ext y; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hm : eH.symm y ∈ K.comap eH.toMonoidHom := by rw [hKtop]; trivial
    simpa using hm
  have hSocH_eq : Subgroup.socle H = Tbar.map eH.toMonoidHom := by
    rw [← hSocTbar]; exact eH.map_socle.symm
  have hAS_H : Group.IsAlmostSimple H := ⟨⟨Tbar.map eH.toMonoidHom, hTbarAS.map_mulEquiv eH⟩⟩
  let eSocHT : Subgroup.socle H ≃* T :=
    let eT₀T : T₀ ≃* T := (MulEquiv.ofBijective (coordHom e i₀).rangeRestrict
      ⟨fun a b h ↦ coordHom_injective e i₀ (congrArg (Subtype.val : T₀ → G) h),
        (coordHom e i₀).rangeRestrict_surjective⟩).symm
    ((MulEquiv.subgroupCongr hSocH_eq).trans
      (Tbar.equivMapOfInjective eH.toMonoidHom eH.injective).symm).trans
      (eTbarT₀.trans eT₀T)
  have h5d : 5 ≤ d := by
    have _ : Group.IsNonabelianSimple (Subgroup.socle H) :=
      let _ : IsSimpleGroup (Subgroup.socle H) := eSocHT.isSimpleGroup
      ⟨fun hComm ↦ Group.IsNonabelianSimple.not_isMulCommutative (G := T)
        (.of_comm fun a b ↦ eSocHT.symm.injective (by rw [map_mul, map_mul, mul_comm']))⟩
    have _ : FaithfulSMul (Subgroup.socle H) (Fin d) := ⟨fun {a b} hab ↦
      Subtype.ext (Subtype.ext (Equiv.Perm.ext hab))⟩
    simpa only [Nat.card_fin] using
      five_le_natCard_of_faithful_isNonabelianSimple (T := Subgroup.socle H) (Δ := Fin d)
  have hASP_H : MulAction.IsAlmostSimplePrimitive H (Fin d) := by
    refine ⟨hAS_H, ⟨⟨0, by omega⟩⟩, fun ω ↦
      ⟨MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive H ω, fun hle ↦ ?_⟩⟩
    have hSocNe : Subgroup.socle H ≠ ⊥ := fun hbot ↦ by
      have _ : Nontrivial (Subgroup.socle H) := eSocHT.nontrivial
      obtain ⟨a, ha⟩ := exists_ne (1 : Subgroup.socle H)
      exact ha (Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ a.2)))
    have _ : MulAction.IsQuasiPreprimitive H (Fin d) := hprimH.isQuasiPreprimitive
    have htrS : MulAction.IsPretransitive (Subgroup.socle H) (Fin d) :=
      MulAction.IsQuasiPreprimitive.isPretransitive_of_normal fun hfix ↦
        hSocNe <| eq_bot_iff.mpr fun s hs ↦ Subgroup.mem_bot.mpr <|
          Subtype.ext <| Equiv.Perm.ext fun ω' ↦ by
            have hω' : ω' ∈ MulAction.fixedPoints (Subgroup.socle H) (Fin d) :=
              hfix ▸ Set.mem_univ ω'
            exact hω' ⟨s, hs⟩
    obtain ⟨ω', hω'⟩ := exists_ne ω
    obtain ⟨s, hs⟩ := htrS.exists_smul_eq ω ω'
    exact hω' (hs.symm.trans (hle s.2))
  have hTbar_trans : MulAction.IsPretransitive Tbar Δ := ⟨fun a b ↦ by
    obtain ⟨h, hh⟩ := hprimH₀.toIsPretransitive.exists_smul_eq δ₀ a
    obtain ⟨k, hk⟩ := hprimH₀.toIsPretransitive.exists_smul_eq δ₀ b
    have _ : Tbar.Normal := hTbarAS.normal
    have hTbarM₀ : Tbar ⊔ M₀ = ⊤ :=
      eq_top_iff.mpr (hTbar_sup_U₀ ▸ sup_le le_sup_left (hU₀M₀.trans le_sup_right))
    have hk' : k ∈ (Tbar ⊔ M₀ : Subgroup H₀) := by rw [hTbarM₀]; trivial
    have hh' : h ∈ (Tbar ⊔ M₀ : Subgroup H₀) := by rw [hTbarM₀]; trivial
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hk' hh'
    obtain ⟨t₁, ht₁, m₁, hm₁, rfl⟩ := hk'
    obtain ⟨t₂, ht₂, m₂, hm₂, rfl⟩ := hh'
    have hm1 : m₁ • δ₀ = δ₀ := (hstab_δ₀ m₁).mpr hm₁
    have hm2 : m₂ • δ₀ = δ₀ := (hstab_δ₀ m₂).mpr hm₂
    refine ⟨⟨t₁ * t₂⁻¹, Tbar.mul_mem ht₁ (Tbar.inv_mem ht₂)⟩, ?_⟩
    rw [← hh, ← hk, mul_smul, mul_smul, hm1, hm2]
    change (t₁ * t₂⁻¹) • (t₂ • δ₀) = t₁ • δ₀
    rw [mul_smul, inv_smul_smul]⟩
  obtain ⟨G', eG, pV, hpV_surj, hpV_equiv, hSocChar⟩ :=
    wreath_embed_productAction hNnorm hCent e act hact hNker
      MulAction.IsQuasiPreprimitive.toIsPretransitive hTransStab hLdef hCL hCdef hCNnorm
      hU₀M₀ hTbar_trans eΔ eH heH_smul hSocH_eq
  exact ⟨d, H, G', h5d, hprimH, hASP_H, ⟨eSocHT⟩, eG, pV, hpV_surj, hpV_equiv, hSocChar⟩

end ProductActionRealization

end PraegerSocle
