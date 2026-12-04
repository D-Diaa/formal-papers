module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.GroupTheory.Finite.PCriterion

import Mathlib.GroupTheory.Focal
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.OrderOfElement.PPart
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Frobenius's Normal $p$-Complement Criterion

This module proves **Frobenius's normal $p$-complement criterion** under standard Lean axioms,
together with its equivalent local normalizer characterizations, contrapositive commutator
obstruction theorems, and `[Nontrivial]` verification and sharpness witnesses on $\mathrm{Sym}(3)$
and $A_4$ at $p = 2$.

## Main declarations

- `Group.isPNilpotent_of_forall_isPGroup_coprime_normalizer_centralizes`: **Frobenius's normal
  $p$-complement criterion**: a finite group $G$ is $p$-nilpotent whenever every $p'$-element
  normalizing a nontrivial $p$-subgroup $H \le G$ centralizes $H$.
- `Group.isPNilpotent_iff_forall_isPGroup_normalizer_pNilpotent`: $G$ is $p$-nilpotent if and
  only if $N_G(H)$ is $p$-nilpotent for every nontrivial $p$-subgroup $H \le G$.
- `Group.isPNilpotent_iff_forall_isPGroup_normalizer_isPGroup_quotient_centralizer`: $G$ is
  $p$-nilpotent if and only if $N_G(H) / C_G(H)$ is a $p$-group for every nontrivial $p$-subgroup
  $H \le G$.
- `Group.exists_isPGroup_normalizer_not_centralizer_of_not_isPNilpotent`,
  `Group.exists_isPGroup_normalizer_commutator_ne_one_of_not_isPNilpotent`: contrapositive forms
  producing a nontrivial $p$-subgroup and a $p'$-element in its normalizer failing to centralize
  it.
- `Group.isPNilpotent_two_perm_fin_three`,
  `alternatingGroup.kleinFour_normalizer_not_centralizer_fin_four`: `[Nontrivial]` positive and
  sharpness witnesses on $\mathrm{Sym}(3)$ and $A_4$ at $p = 2$.
-/

public section

universe u

open scoped commutatorElement Pointwise

private def frobeniusCond (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊥ → IsPGroup p H →
    ∀ b ∈ Subgroup.normalizer (H : Set G), (orderOf b).Coprime p →
      b ∈ Subgroup.centralizer (H : Set G)

private lemma nontrivial_of_ne_bot {G : Type*} [Group G] {H : Subgroup G} (hH : H ≠ ⊥) :
    Nontrivial H := by
  obtain ⟨x, hx, hx1⟩ := (Subgroup.bot_or_exists_ne_one H).resolve_left hH
  exact ⟨⟨⟨x, hx⟩, 1, fun h ↦ hx1 (congrArg Subtype.val h)⟩⟩

private lemma mem_conj_smul_iff {G : Type*} [Group G] (g x : G) (H : Subgroup G) :
    x ∈ MulAut.conj g • H ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply]
  simp [inv_inv]

private lemma conj_smul_eq_self_iff_mem_normalizer {G : Type*} [Group G]
    (g : G) (H : Subgroup G) :
    MulAut.conj g • H = H ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  constructor
  · intro h; rw [Subgroup.mem_normalizer_iff]; intro x
    exact ⟨fun hx ↦ h ▸ (mem_conj_smul_iff g (g * x * g⁻¹) H).mpr (by simpa [mul_assoc] using hx),
      fun hx ↦ by simpa [mul_assoc] using (mem_conj_smul_iff g (g * x * g⁻¹) H).mp (h.symm ▸ hx)⟩
  · intro hg; ext x; rw [mem_conj_smul_iff]
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) x).symm

private lemma map_conj_smul {G G' : Type*} [Group G] [Group G']
    (f : G →* G') (g : G) (H : Subgroup G) :
    (MulAut.conj g • H).map f = MulAut.conj (f g) • (H.map f) := by
  ext y; simp only [Subgroup.mem_map, mem_conj_smul_iff]
  refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨g⁻¹ * x * g, hx, by simp [← h, mul_assoc]⟩, fun ⟨a, ha, h⟩ ↦ ?_⟩
  exact ⟨g * a * g⁻¹, by simpa [mul_assoc] using ha, by simp only [map_mul, map_inv, h]; group⟩

private lemma card_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN : N ≠ ⊥) : Nat.card (G ⧸ N) < Nat.card G := by
  have h1 : 1 < Nat.card N := Finite.one_lt_card_iff_nontrivial.mpr (nontrivial_of_ne_bot hN)
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos; nlinarith

private lemma card_subgroup_lt_of_lt_top {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} (hK : K < ⊤) : Nat.card K < Nat.card G := by
  have h1 : 1 < K.index := lt_of_le_of_ne (Nat.pos_of_ne_zero K.index_ne_zero_of_finite)
    (Ne.symm fun h ↦ hK.ne (Subgroup.index_eq_one.mp h))
  have hmul := K.card_mul_index; have hkpos : 0 < Nat.card K := Nat.card_pos; nlinarith

private lemma natCard_lt_of_lt {G : Type*} [Group G] [Finite G]
    {D R : Subgroup G} (hDR : D < R) : Nat.card D < Nat.card R := by
  let D_R : Subgroup R := D.subgroupOf R
  have hlt : D_R < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hDR.ne <|
    le_antisymm hDR.le fun r hr ↦ (htop ▸ Subgroup.mem_top (⟨r, hr⟩ : R) : (⟨r, hr⟩ : R) ∈ D_R)
  have e : D_R ≃* D := (D_R.equivMapOfInjective R.subtype R.subtype_injective).trans
    (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le hDR.le))
  rw [← Nat.card_congr e.toEquiv]
  exact card_subgroup_lt_of_lt_top hlt

private lemma frobeniusCond_subgroup {p : ℕ} {G : Type*} [Group G]
    (hcent : frobeniusCond p G) (K : Subgroup G) : frobeniusCond p K := by
  intro H hHne hHp b hb_norm hb_cop
  let H' : Subgroup G := H.map K.subtype
  have hH'ne : H' ≠ ⊥ := fun hbot ↦ hHne <| eq_bot_iff.mpr fun x hx ↦
    Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp
      (hbot ▸ Subgroup.mem_map_of_mem K.subtype hx)))
  have hb'_norm : (b : G) ∈ Subgroup.normalizer (H' : Set G) := by
    rw [← conj_smul_eq_self_iff_mem_normalizer]
    change MulAut.conj (K.subtype b) • H' = H'
    rw [← map_conj_smul K.subtype b H,
      (conj_smul_eq_self_iff_mem_normalizer b H).mpr hb_norm]
  have hb'_cent := hcent H' hH'ne (hHp.map K.subtype) (b : G) hb'_norm
    (by rwa [Subgroup.orderOf_coe])
  rw [Subgroup.mem_centralizer_iff] at hb'_cent ⊢
  intro h hh
  exact Subtype.ext (hb'_cent (h : G) (Subgroup.mem_map_of_mem K.subtype hh))

private lemma frobeniusCond_quotient {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hcent : frobeniusCond p G) (N : Subgroup G) [N.Normal] : frobeniusCond p (G ⧸ N) := by
  have : Fact p.Prime := ⟨hp⟩
  intro Hbar hHbar_ne hHbar_p bbar hbbar_norm hbbar_cop
  let q := QuotientGroup.mk' N
  let M : Subgroup G := Hbar.comap q
  let φ : M →* Hbar := (q.domRestrict M).codRestrict Hbar (fun m ↦ Subgroup.mem_comap.mp m.2)
  have hφ_surj : Function.Surjective φ := fun ⟨x, hx⟩ ↦
    let ⟨g, hg⟩ := QuotientGroup.mk'_surjective N x
    ⟨⟨g, show q g ∈ Hbar from hg.symm ▸ hx⟩, Subtype.ext hg⟩
  obtain ⟨P_M⟩ : Nonempty (Sylow p M) := inferInstance
  let P : Subgroup G := (P_M : Subgroup M).map M.subtype
  have hP_map : P.map q = Hbar := by
    let Qbar : Sylow p Hbar := P_M.mapSurjective hφ_surj
    have hQbar_top : (Qbar : Subgroup Hbar) = ⊤ := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hHbar_p
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ (Qbar : Subgroup Hbar).index_dvd_card)
      rcases i with _ | i
      · exact Subgroup.index_eq_one.mp (by simpa using hi)
      · exact absurd (hi ▸ dvd_pow_self p i.succ_ne_zero) Qbar.not_dvd_index
    have hφ_eq : (P_M : Subgroup M).map φ = ⊤ :=
      (Sylow.coe_mapSurjective (P := P_M) hφ_surj).symm ▸ hQbar_top
    dsimp only [P]
    rw [Subgroup.map_map, show q.comp M.subtype = Hbar.subtype.comp φ from rfl,
      ← Subgroup.map_map, hφ_eq, Subgroup.map_top, Subgroup.range_subtype]
  have hP_ne : P ≠ ⊥ := fun hbot ↦ hHbar_ne (by rw [← hP_map, hbot, Subgroup.map_bot])
  have hP_p : IsPGroup p P := P_M.isPGroup.map M.subtype
  obtain ⟨b₀, hb₀⟩ := QuotientGroup.mk'_surjective N bbar
  have hconj_le : MulAut.conj b₀ • P ≤ M := fun x hx ↦ by
    rw [mem_conj_smul_iff] at hx; rw [Subgroup.mem_comap]
    have h1 : q (b₀⁻¹ * x * b₀) ∈ Hbar := hP_map ▸ Subgroup.mem_map_of_mem q hx
    have h2 := (Subgroup.mem_normalizer_iff.mp hbbar_norm _).mp h1
    have hqx : q x = bbar * q (b₀⁻¹ * x * b₀) * bbar⁻¹ := by
      change QuotientGroup.mk' N x = _; rw [← hb₀, ← map_inv, ← map_mul, ← map_mul]; congr 1; group
    exact hqx ▸ h2
  let Q_M : Subgroup M := (MulAut.conj b₀ • P).subgroupOf M
  have hQ_M_map : Q_M.map M.subtype = MulAut.conj b₀ • P :=
    Subgroup.map_subgroupOf_eq_of_le hconj_le
  have hQ_M_p : IsPGroup p Q_M :=
    (hP_p.of_equiv (P.equivSMul (MulAut.conj b₀))).of_equiv
      (Q_M.equivMapOfInjective M.subtype M.subtype_injective |>.trans
        (MulEquiv.subgroupCongr hQ_M_map)).symm
  have hQ_M_card : Nat.card Q_M = Nat.card P_M := by
    have e1 := Q_M.equivMapOfInjective M.subtype M.subtype_injective |>.trans
      (MulEquiv.subgroupCongr hQ_M_map)
    have e3 := (P_M : Subgroup M).equivMapOfInjective M.subtype M.subtype_injective
    rw [Nat.card_congr e1.toEquiv, ← Nat.card_congr (P.equivSMul (MulAut.conj b₀)).toEquiv,
      ← Nat.card_congr e3.toEquiv]
  obtain ⟨R_M, hQR⟩ := hQ_M_p.exists_le_sylow
  have hQR_eq : Q_M = (R_M : Subgroup M) := Subgroup.eq_of_le_of_card_ge hQR
    (by rw [hQ_M_card, P_M.card_eq_multiplicity, R_M.card_eq_multiplicity])
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M P_M R_M
  have hm_conj : MulAut.conj (m : G) • P = MulAut.conj b₀ • P := by
    have hm' : MulAut.conj m • (P_M : Subgroup M) = (R_M : Subgroup M) := by
      rw [← Sylow.coe_subgroup_smul, hm]
    rw [← hQ_M_map, hQR_eq, ← hm']
    exact (map_conj_smul M.subtype m (P_M : Subgroup M)).symm
  obtain ⟨p₁, hp₁, hqp₁⟩ := Subgroup.mem_map.mp (hP_map.symm ▸ m.2 : q (m : G) ∈ P.map q)
  let n : G := (m : G) * p₁⁻¹
  let y : G := n⁻¹ * b₀
  have hqn : q n = 1 := by simp [n, hqp₁]
  have hqy : q y = bbar := by
    rw [show y = n⁻¹ * b₀ from rfl, map_mul, map_inv, hqn, inv_one, one_mul]; exact hb₀
  have hn_conj : MulAut.conj n • P = MulAut.conj b₀ • P := by
    have hp₁_conj : MulAut.conj p₁⁻¹ • P = P := Subgroup.conj_smul_eq_self_of_mem (P.inv_mem hp₁)
    rw [show n = (m : G) * p₁⁻¹ from rfl, map_mul, mul_smul, hp₁_conj, hm_conj]
  have hy_norm : y ∈ Subgroup.normalizer (P : Set G) := by
    rw [← conj_smul_eq_self_iff_mem_normalizer]
    calc MulAut.conj y • P = MulAut.conj n⁻¹ • (MulAut.conj b₀ • P) := by
          rw [show y = n⁻¹ * b₀ from rfl, map_mul, mul_smul]
      _ = MulAut.conj n⁻¹ • (MulAut.conj n • P) := by rw [hn_conj]
      _ = P := by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  let c : G := TauCeti.pFreePart p y
  have hy0 : orderOf y ≠ 0 := (orderOf_pos y).ne'
  have hc_norm : c ∈ Subgroup.normalizer (P : Set G) :=
    (Subgroup.zpowers_le.mpr hy_norm) (TauCeti.pFreePart_mem_zpowers p y)
  have hc_cop : (orderOf c).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (TauCeti.not_dvd_orderOf_pFreePart hp hy0)).symm
  have hc_cent := hcent P hP_ne hP_p c hc_norm hc_cop
  have hqp_one : q (TauCeti.pPart p y) = 1 := by
    have hmem_z : q (TauCeti.pPart p y) ∈ Subgroup.zpowers bbar := by
      rw [← hqy, ← MonoidHom.map_zpowers]
      exact Subgroup.mem_map_of_mem q (TauCeti.pPart_mem_zpowers p y)
    have hdvd_b : orderOf (q (TauCeti.pPart p y)) ∣ orderOf bbar := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem_z
      refine orderOf_dvd_iff_pow_eq_one.mpr ?_
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow]
    let z : Subgroup.zpowers (TauCeti.pPart p y) := ⟨TauCeti.pPart p y, Subgroup.mem_zpowers _⟩
    obtain ⟨r, hr⟩ := (IsPGroup.iff_orderOf.mp (TauCeti.isPGroup_zpowers_pPart p y)) z
    have hz_ord : orderOf (TauCeti.pPart p y) = orderOf z := Subgroup.orderOf_coe z
    have hdvd_p : orderOf (q (TauCeti.pPart p y)) ∣ p ^ r := by
      rw [← hr, ← hz_ord]; exact orderOf_map_dvd q (TauCeti.pPart p y)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hbbar_cop.pow_right r) hdvd_b hdvd_p)
  have hqc : q c = bbar := by
    have hmul := congrArg q (TauCeti.pFreePart_mul_pPart p y)
    rwa [map_mul, hqp_one, mul_one, hqy] at hmul
  rw [Subgroup.mem_centralizer_iff] at hc_cent ⊢
  intro hbar hhbar
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp (hP_map.symm ▸ hhbar)
  rw [← hqc, ← map_mul, hc_cent h hh, map_mul]

private lemma exists_centralizer_conj_sylow_normalizer {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] {D : Subgroup G} (hDp : IsPGroup p D)
    (hND_pnil : Group.IsPNilpotent p ↥(Subgroup.normalizer (D : Set G)))
    (R₀ S₀ : Sylow p ↥(Subgroup.normalizer (D : Set G))) :
    ∃ c ∈ Subgroup.centralizer (D : Set G),
      MulAut.conj c • ((S₀ : Subgroup _).map (Subgroup.normalizer (D : Set G)).subtype) =
        (R₀ : Subgroup _).map (Subgroup.normalizer (D : Set G)).subtype := by
  have : Fact p.Prime := ⟨hp⟩
  let N_D := Subgroup.normalizer (D : Set G)
  obtain ⟨M, _, hMpi, hcomp⟩ :=
    (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow hp).mp hND_pnil
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N_D R₀ S₀
  let m : N_D := ((hcomp R₀).equiv g).1.1
  have hm_smul : m • R₀ = S₀ := by
    rw [← hg, ← ((hcomp R₀).equiv_fst_mul_equiv_snd g), mul_smul]
    congr 1
    exact (Sylow.smul_eq_iff_mem_normalizer.mpr
      (Subgroup.le_normalizer ((hcomp R₀).equiv g).2.2)).symm
  have hminv_smul : MulAut.conj m⁻¹ • (S₀ : Subgroup N_D) = (R₀ : Subgroup N_D) := by
    rw [← Sylow.coe_subgroup_smul, ← hm_smul, inv_smul_smul]
  refine ⟨(m⁻¹ : N_D).1, ?_, ?_⟩
  · have : (D.subgroupOf N_D).Normal := Subgroup.normal_in_normalizer
    let eD : D.subgroupOf N_D ≃* D :=
      ((D.subgroupOf N_D).equivMapOfInjective N_D.subtype N_D.subtype_injective).trans
        (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le Subgroup.le_normalizer))
    have hdisj : Disjoint M (D.subgroupOf N_D) := IsPiGroup.disjoint_of_disjoint disjoint_compl_left
      hMpi (isPiGroup_singleton_iff_isPGroup.mpr (hDp.of_equiv eD.symm))
    rw [Subgroup.mem_centralizer_iff]
    intro d hd
    have hcomm := Subgroup.commute_of_normal_of_disjoint M (D.subgroupOf N_D)
      inferInstance inferInstance hdisj m⁻¹ ⟨d, Subgroup.le_normalizer hd⟩
      (M.inv_mem ((hcomp R₀).equiv g).1.2) hd
    exact congrArg Subtype.val hcomm.symm.eq
  · change MulAut.conj (N_D.subtype m⁻¹) • (S₀ : Subgroup N_D).map N_D.subtype = _
    rw [← map_conj_smul N_D.subtype m⁻¹ (S₀ : Subgroup N_D), hminv_smul]

private lemma inf_lt_inf_normalizer_of_isPGroup {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] {R D : Subgroup G}
    (hRp : IsPGroup p R) (hDR : D < R) :
    D < R ⊓ Subgroup.normalizer (D : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent R := hRp.isNilpotent
  let D_R : Subgroup R := D.subgroupOf R
  have hD_R_lt : D_R < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hDR.ne <|
    le_antisymm hDR.le fun r hr ↦ (htop ▸ Subgroup.mem_top (⟨r, hr⟩ : R) : (⟨r, hr⟩ : R) ∈ D_R)
  obtain ⟨z, hz_norm, hz_not⟩ := IsConcreteLE.exists_of_lt
    (Group.normalizerCondition_of_isNilpotent D_R hD_R_lt)
  refine lt_of_le_of_ne (le_inf hDR.le Subgroup.le_normalizer) fun heq ↦ hz_not ?_
  have hz_in : (z : G) ∈ Subgroup.normalizer (D : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro g
    refine ⟨fun hg ↦ (Subgroup.mem_normalizer_iff.mp hz_norm ⟨g, hDR.le hg⟩).mp hg, fun hg ↦ ?_⟩
    have hgR : g ∈ R := by
      have h1 := R.mul_mem (R.mul_mem (R.inv_mem z.2) (hDR.le hg)) z.2
      simpa [mul_assoc] using h1
    exact (Subgroup.mem_normalizer_iff.mp hz_norm ⟨g, hgR⟩).mpr hg
  have hz_mem : (z : G) ∈ D := heq ▸ (⟨z.2, hz_in⟩ : (z : G) ∈ R ⊓ Subgroup.normalizer (D : Set G))
  exact hz_mem

private lemma frobenius_focal_mem_commutator {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G]
    (hND_nil : ∀ D : Subgroup G, D ≠ ⊥ → IsPGroup p D →
      Group.IsPNilpotent p ↥(Subgroup.normalizer (D : Set G)))
    (P : Sylow p G) (k : ℕ) :
    ∀ u : G, ∀ x ∈ (P : Subgroup G), ⁅x, u⁆ ∈ (P : Subgroup G) →
      Nat.card P - Nat.card ↥((P : Subgroup G) ⊓ MulAut.conj u⁻¹ • (P : Subgroup G)) ≤ k →
      ⁅x, u⁆ ∈ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
  have : Fact p.Prime := ⟨hp⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u x hxP hxu hk
    by_cases hx1 : x = 1
    · subst hx1; simp
    let D : Subgroup G := (P : Subgroup G) ⊓ MulAut.conj u⁻¹ • (P : Subgroup G)
    have hxD : x ∈ D := by
      refine ⟨hxP, (mem_conj_smul_iff u⁻¹ x (P : Subgroup G)).mpr ?_⟩
      have h2 : u * x⁻¹ * u⁻¹ ∈ (P : Subgroup G) := by
        simpa [commutatorElement_def, mul_assoc] using P.mul_mem (P.inv_mem hxP) hxu
      simpa [inv_inv, mul_assoc] using (P : Subgroup G).inv_mem h2
    have hD_ne : D ≠ ⊥ := fun hbot ↦ hx1 (Subgroup.mem_bot.mp (hbot ▸ hxD))
    have hD_p : IsPGroup p D := P.isPGroup.to_le inf_le_left
    by_cases hDP : D = (P : Subgroup G)
    · have hu_norm : u ∈ Subgroup.normalizer (P : Set G) := by
        have hle : (P : Subgroup G) ≤ MulAut.conj u⁻¹ • (P : Subgroup G) :=
          fun g hg ↦ (hDP ▸ hg : g ∈ D).2
        have heq : MulAut.conj u⁻¹ • (P : Subgroup G) = (P : Subgroup G) :=
          (Subgroup.eq_of_le_of_card_ge hle
            (Nat.card_congr ((P : Subgroup G).equivSMul (MulAut.conj u⁻¹)).toEquiv).symm.le).symm
        simpa using (Subgroup.normalizer (P : Set G)).inv_mem
          ((conj_smul_eq_self_iff_mem_normalizer u⁻¹ P).mp heq)
      let N_P := Subgroup.normalizer (P : Set G)
      have hP_ne : (P : Subgroup G) ≠ ⊥ := fun hbot ↦ hx1 (Subgroup.mem_bot.mp (hbot ▸ hxP))
      obtain ⟨M, _, hMpi, hcomp⟩ := (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow hp).mp
        (hND_nil P hP_ne P.isPGroup)
      let P_N : Subgroup N_P := (P : Subgroup G).subgroupOf N_P
      have : P_N.Normal := Subgroup.normal_in_normalizer
      have eP : P_N ≃* (P : Subgroup G) :=
        (P_N.equivMapOfInjective N_P.subtype N_P.subtype_injective).trans
          (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le Subgroup.le_normalizer))
      have hP_N_p : IsPGroup p P_N := P.isPGroup.of_equiv eP.symm
      have hP_N_ndvd : ¬ p ∣ P_N.index := by
        obtain ⟨t, ht⟩ := Subgroup.card_subgroup_dvd_card N_P
        have hm1 := P_N.card_mul_index; have hm2 := P.card_mul_index
        rw [Nat.card_congr eP.toEquiv] at hm1
        have hpos : 0 < Nat.card P := Nat.card_pos
        exact fun h ↦ P.not_dvd_index (h.trans ⟨t, by nlinarith⟩)
      let hcompQ := hcomp (hP_N_p.toSylow hP_N_ndvd)
      let m : N_P := (hcompQ.equiv ⟨u, hu_norm⟩).1.1
      let y₀ : N_P := (hcompQ.equiv ⟨u, hu_norm⟩).2.1
      have hy₀_mem : (y₀ : G) ∈ (P : Subgroup G) := (hcompQ.equiv ⟨u, hu_norm⟩).2.2
      have hu_eq : u = (m : G) * (y₀ : G) :=
        congrArg Subtype.val (hcompQ.equiv_fst_mul_equiv_snd ⟨u, hu_norm⟩).symm
      have hdisj : Disjoint M P_N := IsPiGroup.disjoint_of_disjoint disjoint_compl_left
        hMpi (isPiGroup_singleton_iff_isPGroup.mpr hP_N_p)
      have hm_cent : ∀ a ∈ (P : Subgroup G), (m : G) * a = a * (m : G) := fun a ha ↦
        congrArg Subtype.val (Subgroup.commute_of_normal_of_disjoint M P_N inferInstance
          inferInstance hdisj m ⟨a, Subgroup.le_normalizer ha⟩
          (hcompQ.equiv ⟨u, hu_norm⟩).1.2 ha).eq
      let c : G := (m : G); let y : G := (y₀ : G)
      have hxy_mem : ⁅x, y⁆ ∈ (P : Subgroup G) := by
        rw [commutatorElement_def]
        exact P.mul_mem (P.mul_mem (P.mul_mem hxP hy₀_mem) (P.inv_mem hxP)) (P.inv_mem hy₀_mem)
      have heq : ⁅x, u⁆ = ⁅x, y⁆ := by
        calc ⁅x, u⁆ = x * (c * y) * x⁻¹ * (c * y)⁻¹ := by rw [hu_eq, commutatorElement_def]
          _ = (x * c) * y * x⁻¹ * y⁻¹ * c⁻¹ := by simp [mul_inv_rev, mul_assoc]
          _ = c * ⁅x, y⁆ * c⁻¹ := by
              rw [show c = (m : G) from rfl, (hm_cent x hxP).symm, commutatorElement_def]
              simp [mul_assoc]
          _ = ⁅x, y⁆ := by
              rw [show c = (m : G) from rfl, hm_cent ⁅x, y⁆ hxy_mem, mul_inv_cancel_right]
      rw [heq]; exact Subgroup.commutator_mem_commutator hxP hy₀_mem
    · have hDP_lt : D < (P : Subgroup G) := lt_of_le_of_ne inf_le_left hDP
      let Q : Sylow p G := u⁻¹ • P
      have hQ_coe : (Q : Subgroup G) = MulAut.conj u⁻¹ • (P : Subgroup G) := Sylow.coe_subgroup_smul
      have hDQ_lt : D < (Q : Subgroup G) := lt_of_le_of_ne (hQ_coe ▸ inf_le_right) fun hDQ ↦ by
        have hcardP : Nat.card P = Nat.card Q := by
          rw [P.card_eq_multiplicity, Q.card_eq_multiplicity]
        have hlt := natCard_lt_of_lt hDP_lt
        rw [hDQ, hcardP] at hlt; omega
      have hPN_lt := inf_lt_inf_normalizer_of_isPGroup hp P.isPGroup hDP_lt
      have hQN_lt := inf_lt_inf_normalizer_of_isPGroup hp Q.isPGroup hDQ_lt
      let N_D := Subgroup.normalizer (D : Set G)
      have hP_N_p : IsPGroup p (((P : Subgroup G) ⊓ N_D).subgroupOf N_D) := by
        have hle : (((P : Subgroup G) ⊓ N_D).subgroupOf N_D).map N_D.subtype ≤
            (P : Subgroup G) := by rintro _ ⟨_, hy, rfl⟩; exact hy.1
        exact (P.isPGroup.to_le hle).of_equiv
          ((((P : Subgroup G) ⊓ N_D).subgroupOf N_D).equivMapOfInjective
            N_D.subtype N_D.subtype_injective).symm
      have hQ_N_p : IsPGroup p (((Q : Subgroup G) ⊓ N_D).subgroupOf N_D) := by
        have hle : (((Q : Subgroup G) ⊓ N_D).subgroupOf N_D).map N_D.subtype ≤
            (Q : Subgroup G) := by rintro _ ⟨_, hy, rfl⟩; exact hy.1
        exact (Q.isPGroup.to_le hle).of_equiv
          ((((Q : Subgroup G) ⊓ N_D).subgroupOf N_D).equivMapOfInjective
            N_D.subtype N_D.subtype_injective).symm
      obtain ⟨R₀, hR₀⟩ := hP_N_p.exists_le_sylow
      obtain ⟨S₀, hS₀⟩ := hQ_N_p.exists_le_sylow
      obtain ⟨c, hc_cent, hc_conj⟩ :=
        exists_centralizer_conj_sylow_normalizer hp hD_p (hND_nil D hD_ne hD_p) R₀ S₀
      let R₀G := (R₀ : Subgroup N_D).map N_D.subtype
      let S₀G := (S₀ : Subgroup N_D).map N_D.subtype
      obtain ⟨P₁, hP₁⟩ := (R₀.isPGroup.map N_D.subtype).exists_le_sylow
      obtain ⟨w, hw⟩ := MulAction.exists_smul_eq G P P₁
      have hw_coe : (P₁ : Subgroup G) = MulAut.conj w • (P : Subgroup G) := by
        rw [← hw, Sylow.coe_subgroup_smul]
      have hP_inf_le_R₀G : (P : Subgroup G) ⊓ N_D ≤ R₀G := by
        rw [← Subgroup.map_subgroupOf_eq_of_le (inf_le_right : (P : Subgroup G) ⊓ N_D ≤ N_D)]
        exact Subgroup.map_mono hR₀
      have hQ_inf_le_S₀G : (Q : Subgroup G) ⊓ N_D ≤ S₀G := by
        rw [← Subgroup.map_subgroupOf_eq_of_le (inf_le_right : (Q : Subgroup G) ⊓ N_D ≤ N_D)]
        exact Subgroup.map_mono hS₀
      have hP_inf_le_w : (P : Subgroup G) ⊓ N_D ≤
          (P : Subgroup G) ⊓ MulAut.conj (w⁻¹)⁻¹ • (P : Subgroup G) := by
        rw [inv_inv]; exact le_inf inf_le_left (hP_inf_le_R₀G.trans (hw_coe ▸ hP₁))
      have hm₁ : Nat.card P -
          Nat.card ↥((P : Subgroup G) ⊓ MulAut.conj (w⁻¹)⁻¹ • (P : Subgroup G)) < k := by
        have hlt1 := natCard_lt_of_lt hPN_lt
        have hle2 := Subgroup.card_le_of_le hP_inf_le_w
        have hle3 := Subgroup.card_le_of_le (inf_le_left :
          (P : Subgroup G) ⊓ MulAut.conj (w⁻¹)⁻¹ • (P : Subgroup G) ≤ P)
        have hle4 := Subgroup.card_le_of_le hDP_lt.le
        dsimp only [N_D, D] at hlt1 hle2 hle4
        omega
      have hxw_mem : ⁅x, w⁻¹⁆ ∈ (P : Subgroup G) := by
        have hx_inf := hP_inf_le_w ⟨hxP, Subgroup.le_normalizer hxD⟩
        have hwx : w⁻¹ * x * w ∈ (P : Subgroup G) := by
          simpa [inv_inv] using (mem_conj_smul_iff (w⁻¹)⁻¹ x (P : Subgroup G)).mp hx_inf.2
        have hwx_inv : w⁻¹ * x⁻¹ * w ∈ (P : Subgroup G) := by
          simpa [mul_inv_rev, mul_assoc] using P.inv_mem hwx
        simpa [commutatorElement_def, mul_assoc] using P.mul_mem hxP hwx_inv
      have h1_comm := ih _ hm₁ w⁻¹ x hxP hxw_mem le_rfl
      let y : G := w⁻¹ * x * w; let u₂ : G := u * c⁻¹ * w
      have hu₂_inv : u₂⁻¹ = w⁻¹ * c * u⁻¹ := by simp [u₂, mul_assoc]
      have hwc_le : MulAut.conj (w⁻¹ * c) • ((Q : Subgroup G) ⊓ N_D) ≤
          (P : Subgroup G) ⊓ MulAut.conj u₂⁻¹ • (P : Subgroup G) := by
        refine le_inf ?_ ?_
        · have h1 : MulAut.conj c • ((Q : Subgroup G) ⊓ N_D) ≤ MulAut.conj w • (P : Subgroup G) :=
            (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hQ_inf_le_S₀G).trans
              (hc_conj.symm ▸ (hw_coe ▸ hP₁))
          rw [map_mul MulAut.conj w⁻¹ c, mul_smul]
          exact Subgroup.pointwise_smul_subset_iff.mpr (by simpa [map_inv, inv_inv] using h1)
        · rw [hu₂_inv, map_mul MulAut.conj (w⁻¹ * c) u⁻¹, mul_smul, ← hQ_coe]
          exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr inf_le_left
      have hy_inf : y ∈ (P : Subgroup G) ⊓ MulAut.conj u₂⁻¹ • (P : Subgroup G) := by
        apply hwc_le
        refine (mem_conj_smul_iff (w⁻¹ * c) y ((Q : Subgroup G) ⊓ N_D)).mpr ?_
        have hyeq : (w⁻¹ * c)⁻¹ * y * (w⁻¹ * c) = x := by
          have h := Subgroup.mem_centralizer_iff.mp hc_cent x hxD
          calc (w⁻¹ * c)⁻¹ * (w⁻¹ * x * w) * (w⁻¹ * c) = c⁻¹ * x * c := by group
            _ = c⁻¹ * (c * x) := by rw [← h, mul_assoc]
            _ = x := inv_mul_cancel_left c x
        rw [hyeq]; exact ⟨hQ_coe ▸ hxD.2, Subgroup.le_normalizer hxD⟩
      have hyu₂_mem : ⁅y, u₂⁆ ∈ (P : Subgroup G) := by
        have hu₂y : u₂ * y * u₂⁻¹ ∈ (P : Subgroup G) := by
          simpa [inv_inv] using (mem_conj_smul_iff u₂⁻¹ y (P : Subgroup G)).mp hy_inf.2
        have hu₂y_inv : u₂ * y⁻¹ * u₂⁻¹ ∈ (P : Subgroup G) := by
          simpa [mul_inv_rev, mul_assoc] using P.inv_mem hu₂y
        simpa [commutatorElement_def, mul_assoc] using P.mul_mem hy_inf.1 hu₂y_inv
      have hm₂ : Nat.card P -
          Nat.card ↥((P : Subgroup G) ⊓ MulAut.conj u₂⁻¹ • (P : Subgroup G)) < k := by
        have hlt1 := natCard_lt_of_lt hQN_lt
        have hcard_eq : Nat.card ↥(MulAut.conj (w⁻¹ * c) • ((Q : Subgroup G) ⊓ N_D)) =
            Nat.card ↥((Q : Subgroup G) ⊓ N_D) :=
          Nat.card_congr (((Q : Subgroup G) ⊓ N_D).equivSMul (MulAut.conj (w⁻¹ * c))).symm.toEquiv
        have hle2 := hcard_eq ▸ Subgroup.card_le_of_le hwc_le
        have hle3 := Subgroup.card_le_of_le (inf_le_left :
          (P : Subgroup G) ⊓ MulAut.conj u₂⁻¹ • (P : Subgroup G) ≤ P)
        have hle4 := Subgroup.card_le_of_le hDP_lt.le
        dsimp only [N_D, D] at hlt1 hle2 hle4
        omega
      have h2_comm := ih _ hm₂ u₂ y hy_inf.1 hyu₂_mem le_rfl
      have hfactor : ⁅x, u⁆ = ⁅x, w⁻¹⁆ * ⁅y, u₂⁆ := by
        have hcx_inv : c⁻¹ * x⁻¹ * c = x⁻¹ := by
          have h := Subgroup.mem_centralizer_iff.mp hc_cent x hxD
          calc c⁻¹ * x⁻¹ * c = c⁻¹ * x⁻¹ * (c * x) * x⁻¹ := by group
            _ = c⁻¹ * x⁻¹ * (x * c) * x⁻¹ := by rw [← h]
            _ = x⁻¹ := by group
        calc ⁅x, u⁆ = x * u * (c⁻¹ * x⁻¹ * c) * u⁻¹ := by rw [commutatorElement_def, hcx_inv]
          _ = (x * w⁻¹ * x⁻¹ * w) * ((w⁻¹ * x * w) * (u * c⁻¹ * w) *
                (w⁻¹ * x⁻¹ * w) * (w⁻¹ * c * u⁻¹)) := by group
          _ = ⁅x, w⁻¹⁆ * ⁅y, u₂⁆ := by
              simp only [commutatorElement_def, y, u₂, mul_inv_rev, inv_inv, mul_assoc]
      rw [hfactor]; exact Subgroup.mul_mem _ h1_comm h2_comm

private lemma frobenius_pCore_step {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hcent : frobeniusCond p G) (hO_p : Subgroup.pCore p G ≠ ⊥)
    (hQ_pnil : Group.IsPNilpotent p (G ⧸ Subgroup.pCore p G)) :
    Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  let N := Subgroup.pCore p G; let q := QuotientGroup.mk' N
  let Obar := Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ N); let K := Obar.comap q
  have : K.Normal := Subgroup.Normal.comap inferInstance q
  let N' : Subgroup K := N.subgroupOf K
  have : N'.Normal := Subgroup.normal_subgroupOf
  have hNK : N ≤ K := by rw [← QuotientGroup.ker_mk' N]; exact MonoidHom.ker_le_comap q Obar
  let ψ : K →* Obar := (q.domRestrict K).codRestrict Obar (fun k ↦ Subgroup.mem_comap.mp k.2)
  have hψ_surj : Function.Surjective ψ := fun ⟨x, hx⟩ ↦
    let ⟨g, hg⟩ := QuotientGroup.mk'_surjective N x
    ⟨⟨g, show q g ∈ Obar from hg.symm ▸ hx⟩, Subtype.ext hg⟩
  have hψ_ker : ψ.ker = N' := by ext ⟨k, hk⟩; simp [ψ, N', q]
  let eKN : K ⧸ N' ≃* Obar :=
    (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  have hN'_p : IsPGroup p N' := by
    have eN : N' ≃* N := (N'.equivMapOfInjective K.subtype K.subtype_injective).trans
      (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le hNK))
    exact (Subgroup.isPGroup_pCore p G).of_equiv eN.symm
  have hN'_cop : (Nat.card N').Coprime N'.index := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hN'_p
    rw [hk]
    refine Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_)
    rw [N'.index_eq_card, Nat.card_congr eKN.toEquiv] at hdvd
    exact (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore _ _) p hp hdvd) rfl
  obtain ⟨H₀, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hN'_cop
  let H : Subgroup G := H₀.map K.subtype
  have hH_pi : IsPiGroup ({p}ᶜ : Set ℕ) H := by
    have hcardH : Nat.card H = Nat.card Obar := by
      have h1 : Nat.card H = Nat.card H₀ :=
        (Nat.card_congr (H₀.equivMapOfInjective K.subtype K.subtype_injective).toEquiv).symm
      have h2 : Nat.card H₀ = N'.index := by simpa using hcomp.card_right
      rw [h1, h2, N'.index_eq_card, Nat.card_congr eKN.toEquiv]
    refine isPiGroup_iff_prime_dvd_card.mpr fun r hr hdr ↦ ?_
    rw [hcardH] at hdr
    exact isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore _ _) r hr hdr
  have hH_cent : ∀ b ∈ H, b ∈ Subgroup.centralizer (N : Set G) := fun b hb ↦ by
    have hb_cop : (orderOf b).Coprime p := by
      refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
      exact hH_pi.mem_of_prime_dvd_orderOf hp ((Subgroup.orderOf_coe (⟨b, hb⟩ : H)).symm ▸ hdvd) rfl
    exact hcent N hO_p (Subgroup.isPGroup_pCore p G) b (Subgroup.le_normalizer_of_normal hb) hb_cop
  have hH₀_norm : H₀.Normal := ⟨fun x hx k ↦ by
    let n' := (hcomp.equiv k).1.1; let h' := (hcomp.equiv k).2.1
    have hconj : h' * x * h'⁻¹ ∈ H₀ :=
      H₀.mul_mem (H₀.mul_mem (hcomp.equiv k).2.2 hx) (H₀.inv_mem (hcomp.equiv k).2.2)
    have hcomm : n' * (h' * x * h'⁻¹) = (h' * x * h'⁻¹) * n' := Subtype.ext <|
      Subgroup.mem_centralizer_iff.mp (hH_cent ((h' * x * h'⁻¹ : K) : G)
        (Subgroup.mem_map_of_mem K.subtype hconj)) (n' : G) (hcomp.equiv k).1.2
    have heq : k * x * k⁻¹ = h' * x * h'⁻¹ := by
      calc k * x * k⁻¹ = (n' * h') * x * (n' * h')⁻¹ := by
            rw [(hcomp.equiv_fst_mul_equiv_snd k).symm]
        _ = n' * (h' * x * h'⁻¹) * n'⁻¹ := by group
        _ = (h' * x * h'⁻¹) * n' * n'⁻¹ := by rw [hcomm]
        _ = h' * x * h'⁻¹ := mul_inv_cancel_right _ _
    exact heq ▸ hconj⟩
  have hH₀_eq : H₀ = Subgroup.piCore ({p}ᶜ : Set ℕ) K := by
    refine le_antisymm (Subgroup.le_piCore_of_isPiGroup
      (hH_pi.of_equiv (H₀.equivMapOfInjective K.subtype K.subtype_injective).symm)) ?_
    have hQ_p : IsPGroup p (K ⧸ H₀) := hN'_p.of_equiv hcomp.QuotientMulEquiv.symm
    have hbot : (Subgroup.piCore ({p}ᶜ : Set ℕ) K).map (QuotientGroup.mk' H₀) = ⊥ := by
      have hsub : Subsingleton
          ↥((Subgroup.piCore ({p}ᶜ : Set ℕ) K).map (QuotientGroup.mk' H₀)) :=
        IsPiGroup.subsingleton_of_disjoint disjoint_compl_left
          ((Subgroup.isPiGroup_piCore _ _).map _)
          ((isPiGroup_singleton_iff_isPGroup.mpr hQ_p).to_subgroup _)
      exact eq_bot_iff.mpr fun y hy ↦ Subgroup.mem_bot.mpr
        (congrArg Subtype.val (hsub.elim ⟨y, hy⟩ 1))
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
  have : H₀.Characteristic := hH₀_eq ▸ Subgroup.instCharacteristicPiCore _ _
  have : H.Normal := ConjAct.normal_of_characteristic_of_normal
  have hHK : H ≤ K := Subgroup.map_subtype_le H₀
  let qH := QuotientGroup.mk' H
  have hKqH : K.map qH = N.map qH := by
    refine le_antisymm ?_ (Subgroup.map_mono hNK)
    rintro _ ⟨k, hk, rfl⟩
    let n' := (hcomp.equiv ⟨k, hk⟩).1.1; let h' := (hcomp.equiv ⟨k, hk⟩).2.1
    have hqh : qH (h' : G) = 1 := (QuotientGroup.eq_one_iff (h' : G)).mpr
      (Subgroup.mem_map_of_mem K.subtype (hcomp.equiv ⟨k, hk⟩).2.2)
    have hk_eq : k = (n' : G) * (h' : G) :=
      congrArg Subtype.val (hcomp.equiv_fst_mul_equiv_snd ⟨k, hk⟩).symm
    rw [hk_eq, map_mul, hqh, mul_one]
    exact Subgroup.mem_map_of_mem qH (hcomp.equiv ⟨k, hk⟩).1.2
  have hKqH_p : IsPGroup p (K.map qH) := hKqH ▸ (Subgroup.isPGroup_pCore p G).map qH
  have hQK_p : IsPGroup p ((G ⧸ H) ⧸ K.map qH) := by
    let f : G ⧸ H →* (G ⧸ N) ⧸ Obar :=
      QuotientGroup.lift H ((QuotientGroup.mk' Obar).comp q) fun h hh ↦ by
        change QuotientGroup.mk' Obar (q h) = 1
        rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        exact Subgroup.mem_comap.mp (hHK hh)
    have hf_surj : Function.Surjective f := fun z ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Obar z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
      exact ⟨qH g, rfl⟩
    have hf_ker : f.ker = K.map qH := by
      ext z; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H z; rw [MonoidHom.mem_ker]
      change QuotientGroup.mk' Obar (q g) = 1 ↔ qH g ∈ K.map qH
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      refine ⟨fun hg ↦ Subgroup.mem_map_of_mem qH hg, fun ⟨k, hk, hgk⟩ ↦ ?_⟩
      have hinv : g * k⁻¹ ∈ H := by
        rw [← QuotientGroup.ker_mk' H, MonoidHom.mem_ker]
        change qH (g * k⁻¹) = 1; rw [map_mul, map_inv, hgk, mul_inv_cancel]
      have hgK : g ∈ K := by simpa [mul_assoc] using K.mul_mem (hHK hinv) hk
      exact Subgroup.mem_comap.mp hgK
    exact (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hQ_pnil).of_equiv
      ((QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)).symm
  have hGH_p : IsPGroup p (G ⧸ H) := isPiGroup_singleton_iff_isPGroup.mp <|
    IsPiGroup.of_subgroup_of_quotient (isPiGroup_singleton_iff_isPGroup.mpr hKqH_p)
      (isPiGroup_singleton_iff_isPGroup.mpr hQK_p)
  rw [Group.isPNilpotent_iff_isPGroup_quotient_piCore]
  refine hGH_p.of_surjective
    (QuotientGroup.map H _ (MonoidHom.id G) (Subgroup.le_piCore_of_isPiGroup hH_pi)) fun z ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ z
  exact ⟨qH g, rfl⟩

private lemma frobenius_card_induction {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, ∀ {G : Type u} [Group G] [Finite G], Nat.card G = n →
      frobeniusCond p G → Group.IsPNilpotent p G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hcent
    have : Fact p.Prime := ⟨hp⟩
    by_cases hO_pi : Subgroup.piCore ({p}ᶜ : Set ℕ) G ≠ ⊥
    · have hQ_pnil := ih _ (hcard ▸ card_quotient_lt_of_ne_bot hO_pi) rfl
        (frobeniusCond_quotient hp hcent _)
      rw [Group.isPNilpotent_iff_isPGroup_quotient_piCore] at hQ_pnil ⊢
      exact (hQ_pnil.of_equiv (QuotientGroup.quotientMulEquivOfEq
        (Subgroup.piCore_quotient_piCore_eq_bot _ _))).of_equiv QuotientGroup.quotientBot
    · push Not at hO_pi
      by_cases hO_p : Subgroup.pCore p G ≠ ⊥
      · exact frobenius_pCore_step hp hcent hO_p
          (ih _ (hcard ▸ card_quotient_lt_of_ne_bot hO_p) rfl (frobeniusCond_quotient hp hcent _))
      · push Not at hO_p
        obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
        by_cases hP_bot : (P : Subgroup G) = ⊥
        · exact (isPiGroup_iff_prime_dvd_card.mpr fun q _ hdvd hqp ↦
            P.not_dvd_index (by rwa [hP_bot, Subgroup.index_bot,
              ← Set.mem_singleton_iff.mp hqp])).isPNilpotent
        · have hND_nil : ∀ D : Subgroup G, D ≠ ⊥ → IsPGroup p D →
              Group.IsPNilpotent p ↥(Subgroup.normalizer (D : Set G)) := fun D hD_ne hDp ↦ by
            have hND_lt : Subgroup.normalizer (D : Set G) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
              have : D.Normal := ⟨fun x hx g ↦
                (Subgroup.mem_normalizer_iff.mp (htop ▸ Subgroup.mem_top g) x).mp hx⟩
              exact hD_ne (le_bot_iff.mp (hO_p ▸ Subgroup.le_pCore_of_normal_of_isPGroup hDp))
            exact ih _ (hcard ▸ card_subgroup_lt_of_lt_top hND_lt) rfl
              (frobeniusCond_subgroup hcent _)
          have h_foc : P.focalSubgroup ≤ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
            rw [Subgroup.focalSubgroup_def, Subgroup.closure_le]
            rintro g ⟨hgP, x, hxP, u, rfl⟩
            exact frobenius_focal_mem_commutator hp hND_nil P (Nat.card P) u x hxP hgP
              (Nat.sub_le _ _)
          have hcomm_lt : ⁅(P : Subgroup G), (P : Subgroup G)⁆ < (P : Subgroup G) := by
            have : Nontrivial (P : Subgroup G) := nontrivial_of_ne_bot hP_bot
            have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup.isNilpotent
            have hcomm : _root_.commutator (P : Subgroup G) < ⊤ :=
              Group.IsSolvable.commutator_lt_top_of_nontrivial ↥(P : Subgroup G)
            refine lt_of_le_of_ne (Subgroup.map_subtype_commutator (P : Subgroup G) ▸
              Subgroup.map_subtype_le _) fun heq ↦ hcomm.ne ?_
            have hmap : (_root_.commutator (P : Subgroup G)).map (P : Subgroup G).subtype =
                (P : Subgroup G) := by rw [Subgroup.map_subtype_commutator]; exact heq
            have htop : Subgroup.comap (P : Subgroup G).subtype (P : Subgroup G) = ⊤ :=
              eq_top_iff.mpr fun x _ ↦ x.2
            rw [← Subgroup.comap_map_eq_self_of_injective (P : Subgroup G).subtype_injective
              (_root_.commutator (P : Subgroup G)), hmap, htop]
          have hfoc_lt : P.focalSubgroup < (P : Subgroup G) := lt_of_le_of_lt h_foc hcomm_lt
          let K := P.transferFocal.ker
          have hK_lt : K < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
            have hfoc_of_ne : P.focalSubgroupOf ≠ ⊤ := fun hfoc_top ↦ hfoc_lt.ne <| by
              rw [← Subgroup.map_focalSubgroupOf, hfoc_top, Subgroup.map_top,
                Subgroup.range_subtype]
            have hex : ∃ x : (P : Subgroup G), x ∉ P.focalSubgroupOf := by
              by_contra h; push Not at h; exact hfoc_of_ne (eq_top_iff.mpr fun x _ ↦ h x)
            obtain ⟨x, hx⟩ := hex
            have hq_ne : QuotientGroup.mk' P.focalSubgroupOf x ≠ 1 := by
              rwa [ne_eq, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
            obtain ⟨g, hg⟩ := Subgroup.transferFocal_surjective P
              (QuotientGroup.mk' P.focalSubgroupOf x)
            exact hq_ne (hg ▸ (htop ▸ Subgroup.mem_top g : g ∈ K))
          have hK_pnil : Group.IsPNilpotent p K :=
            ih _ (hcard ▸ card_subgroup_lt_of_lt_top hK_lt) rfl (frobeniusCond_subgroup hcent _)
          let O_K := Subgroup.piCore ({p}ᶜ : Set ℕ) K
          have : O_K.Characteristic := Subgroup.instCharacteristicPiCore _ _
          have : (O_K.map K.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
          have hOK_bot : O_K = ⊥ := by
            have hle : O_K.map K.subtype ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G :=
              Subgroup.le_piCore_of_isPiGroup ((Subgroup.isPiGroup_piCore _ _).map K.subtype)
            rw [hO_pi, le_bot_iff] at hle
            exact eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (Subtype.ext
              (Subgroup.mem_bot.mp (hle ▸ Subgroup.mem_map_of_mem K.subtype hx)))
          have hK_p : IsPGroup p K :=
            ((Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hK_pnil).of_equiv
              (QuotientGroup.quotientMulEquivOfEq hOK_bot)).of_equiv QuotientGroup.quotientBot
          have hQK_p : IsPGroup p (G ⧸ K) :=
            (P.isPGroup.to_quotient P.focalSubgroupOf).of_equiv
              (Subgroup.transferFocal.quotientKerMulEquivQuotientFocalSubgroupOf P).symm
          exact (isPiGroup_singleton_iff_isPGroup.mp <| IsPiGroup.of_subgroup_of_quotient
            (isPiGroup_singleton_iff_isPGroup.mpr hK_p)
            (isPiGroup_singleton_iff_isPGroup.mpr hQK_p)).isPNilpotent

namespace Group

/-- **Frobenius's normal $p$-complement criterion**: a finite group $G$ at a prime $p$ is
$p$-nilpotent if every $p'$-element normalizing a nontrivial $p$-subgroup $H \le G$ centralizes
$H$. -/
theorem isPNilpotent_of_forall_isPGroup_coprime_normalizer_centralizes {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G]
    (hcent : ∀ H : Subgroup G, H ≠ ⊥ → IsPGroup p H →
      ∀ b ∈ Subgroup.normalizer (H : Set G), (orderOf b).Coprime p →
        b ∈ Subgroup.centralizer (H : Set G)) :
    IsPNilpotent p G :=
  frobenius_card_induction hp (Nat.card G) rfl hcent

private lemma isPGroup_quotient_centralizer_of_normalizer_isPNilpotent {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hHp : IsPGroup p H)
    (hN : IsPNilpotent p ↥(Subgroup.normalizer (H : Set G))) :
    IsPGroup p (↥(Subgroup.normalizer (H : Set G)) ⧸
      (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G))) := by
  have : Fact p.Prime := ⟨hp⟩
  let N := Subgroup.normalizer (H : Set G)
  let O := Subgroup.piCore ({p}ᶜ : Set ℕ) N
  let C := (Subgroup.centralizer (H : Set G)).subgroupOf N
  have hQN_p : IsPGroup p (N ⧸ O) := isPNilpotent_iff_isPGroup_quotient_piCore.mp hN
  have hOC : O ≤ C := by
    let H' := H.subgroupOf N
    have : H'.Normal := Subgroup.normal_in_normalizer
    have hH'p : IsPGroup p H' :=
      hHp.of_equiv (H'.equivMapOfInjective N.subtype N.subtype_injective |>.trans
        (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le Subgroup.le_normalizer))).symm
    have hdisj : Disjoint O H' := IsPiGroup.disjoint_of_disjoint disjoint_compl_left
      (Subgroup.isPiGroup_piCore _ _) (isPiGroup_singleton_iff_isPGroup.mpr hH'p)
    intro x hx
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
    intro h hh
    exact congrArg Subtype.val (Subgroup.commute_of_normal_of_disjoint O H' inferInstance
      inferInstance hdisj x ⟨h, Subgroup.le_normalizer hh⟩ hx hh).symm.eq
  refine hQN_p.of_surjective (QuotientGroup.map O C (MonoidHom.id N) hOC) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C q
  exact ⟨QuotientGroup.mk' O x, rfl⟩

private lemma mem_centralizer_of_isPGroup_quotient {p : ℕ} (hp : p.Prime) {G : Type*} [Group G]
    {H : Subgroup G}
    (hQ : IsPGroup p (↥(Subgroup.normalizer (H : Set G)) ⧸
      (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G))))
    {b : G} (hb : b ∈ Subgroup.normalizer (H : Set G)) (hc : (orderOf b).Coprime p) :
    b ∈ Subgroup.centralizer (H : Set G) := by
  let N := Subgroup.normalizer (H : Set G)
  let C := (Subgroup.centralizer (H : Set G)).subgroupOf N
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := IsPGroup.iff_orderOf.mp hQ (QuotientGroup.mk' C ⟨b, hb⟩)
  have hdvd_b : orderOf (QuotientGroup.mk' C ⟨b, hb⟩) ∣ orderOf b := by
    simpa [Subgroup.orderOf_coe] using orderOf_map_dvd (QuotientGroup.mk' C) ⟨b, hb⟩
  have h1 : QuotientGroup.mk' C ⟨b, hb⟩ = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hc.pow_right r) hdvd_b (hr ▸ dvd_rfl))
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff (⟨b, hb⟩ : N)).mp h1)

/-- **Frobenius's normalizer $p$-nilpotency criterion**: a finite group $G$ is $p$-nilpotent if
and only if $N_G(H)$ is $p$-nilpotent for every nontrivial $p$-subgroup $H \le G$. -/
theorem isPNilpotent_iff_forall_isPGroup_normalizer_pNilpotent {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] :
    IsPNilpotent p G ↔
      ∀ H : Subgroup G, H ≠ ⊥ → IsPGroup p H →
        IsPNilpotent p ↥(Subgroup.normalizer (H : Set G)) :=
  ⟨fun hG _ _ _ ↦ hG.subgroup _, fun hnorm ↦
    isPNilpotent_of_forall_isPGroup_coprime_normalizer_centralizes hp fun _ hHne hHp _ hb hc ↦
      mem_centralizer_of_isPGroup_quotient hp
        (isPGroup_quotient_centralizer_of_normalizer_isPNilpotent hp hHp (hnorm _ hHne hHp))
        hb hc⟩

/-- **Frobenius's normalizer-quotient criterion**: a finite group $G$ is $p$-nilpotent if and only
if $N_G(H) / C_G(H)$ is a $p$-group for every nontrivial $p$-subgroup $H \le G$. -/
theorem isPNilpotent_iff_forall_isPGroup_normalizer_isPGroup_quotient_centralizer {p : ℕ}
    (hp : p.Prime) {G : Type*} [Group G] [Finite G] :
    IsPNilpotent p G ↔
      ∀ H : Subgroup G, H ≠ ⊥ → IsPGroup p H →
        IsPGroup p (↥(Subgroup.normalizer (H : Set G)) ⧸
          (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G))) :=
  ⟨fun hG _ _ hHp ↦ isPGroup_quotient_centralizer_of_normalizer_isPNilpotent hp hHp (hG.subgroup _),
    fun hQ ↦ isPNilpotent_of_forall_isPGroup_coprime_normalizer_centralizes hp
      fun H hHne hHp _ hb hc ↦ mem_centralizer_of_isPGroup_quotient hp (hQ H hHne hHp) hb hc⟩

/-- **Contrapositive Frobenius obstruction**: if a finite group $G$ is not $p$-nilpotent, then
there exist a nontrivial $p$-subgroup $H \le G$ and a $p'$-element $b \in N_G(H)$ not
centralizing $H$. -/
theorem exists_isPGroup_normalizer_not_centralizer_of_not_isPNilpotent {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] (hnot : ¬ IsPNilpotent p G) :
    ∃ (H : Subgroup G) (b : G), H ≠ ⊥ ∧ IsPGroup p H ∧
      b ∈ Subgroup.normalizer (H : Set G) ∧ (orderOf b).Coprime p ∧
      b ∉ Subgroup.centralizer (H : Set G) := by
  by_contra h
  push Not at h
  exact hnot (isPNilpotent_of_forall_isPGroup_coprime_normalizer_centralizes hp
    fun H h1 h2 b h3 h4 ↦ h H b h1 h2 h3 h4)

/-- **Contrapositive Frobenius commutator witness**: if a finite group $G$ is not $p$-nilpotent,
then there exist a nontrivial $p$-subgroup $H \le G$, a $p'$-element $b \in N_G(H)$, and an
element $t \in H$ with $[b, t] \neq 1$. -/
theorem exists_isPGroup_normalizer_commutator_ne_one_of_not_isPNilpotent {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] (hnot : ¬ IsPNilpotent p G) :
    ∃ (H : Subgroup G) (b : G), H ≠ ⊥ ∧ IsPGroup p H ∧
      b ∈ Subgroup.normalizer (H : Set G) ∧ (orderOf b).Coprime p ∧
      ∃ t ∈ H, ⁅b, t⁆ ≠ 1 := by
  obtain ⟨H, b, hHne, hHp, hb_norm, hb_cop, hb_ncent⟩ :=
    exists_isPGroup_normalizer_not_centralizer_of_not_isPNilpotent hp hnot
  rw [Subgroup.mem_centralizer_iff_commutator_eq_one'] at hb_ncent
  push Not at hb_ncent
  exact ⟨H, b, hHne, hHp, hb_norm, hb_cop, hb_ncent⟩

end Group

section ConcreteWitnesses

/-- **Positive `[Nontrivial]` Frobenius witness on $\mathrm{Sym}(3)$ at $p = 2$**: every
$2'$-element normalizing a nontrivial $2$-subgroup of $\mathrm{Sym}(3)$ centralizes it, so
$\mathrm{Sym}(3)$ is $2$-nilpotent. -/
theorem Group.isPNilpotent_two_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≠ ⊥ → IsPGroup 2 H →
        ∀ b ∈ Subgroup.normalizer (H : Set (Equiv.Perm (Fin 3))), (orderOf b).Coprime 2 →
          b ∈ Subgroup.centralizer (H : Set (Equiv.Perm (Fin 3)))) ∧
      Group.IsPNilpotent 2 (Equiv.Perm (Fin 3)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfrob : ∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≠ ⊥ → IsPGroup 2 H →
      ∀ b ∈ Subgroup.normalizer (H : Set (Equiv.Perm (Fin 3))), (orderOf b).Coprime 2 →
        b ∈ Subgroup.centralizer (H : Set (Equiv.Perm (Fin 3))) := by
    intro H hHne hHp b hb_norm _
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hHp
    have hdvd6 : 2 ^ k ∣ 6 := by
      rw [← hk]
      have h1 : Nat.card H ∣ Nat.card (Equiv.Perm (Fin 3)) := Subgroup.card_subgroup_dvd_card H
      rwa [Nat.card_perm, Nat.card_fin] at h1
    have hk_ne : k ≠ 0 := by
      rintro rfl
      have hsub : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp (by rw [hk]; simp)
      exact hHne (eq_bot_iff.mpr fun x hx ↦
        Subgroup.mem_bot.mpr (congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 1)))
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · exact absurd rfl hk_ne
      · rfl
      · have h4 : 4 ∣ 2 ^ (k + 2) := ⟨2 ^ k, by ring⟩
        exact absurd (h4.trans hdvd6) (by decide)
    have hcard2 : Nat.card H = 2 := by rw [hk, hk1, pow_one]
    have : IsCyclic H := isCyclic_of_prime_card hcard2
    have hsub : Subsingleton (MulAut H) := Finite.card_le_one_iff_subsingleton.mp
      (by rw [IsCyclic.card_mulAut H, hcard2]; decide)
    have hker : (⟨b, hb_norm⟩ : Subgroup.normalizer (H : Set (Equiv.Perm (Fin 3)))) ∈
        H.normalizerMonoidHom.ker := hsub.elim _ 1
    rwa [H.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf] at hker
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩, hfrob,
    Group.isPNilpotent_of_forall_isPGroup_coprime_normalizer_centralizes Nat.prime_two hfrob⟩

/-- **Negative sharpness witness on $A_4$ (`alternatingGroup (Fin 4)`) at $p = 2$**: the normal
Klein four-subgroup `alternatingGroup.kleinFour (Fin 4)` is a nontrivial $2$-subgroup normalized
by a $3$-cycle of order $3$ that fails to centralize it, so $A_4$ is not $2$-nilpotent. -/
theorem alternatingGroup.kleinFour_normalizer_not_centralizer_fin_four :
    Nontrivial (alternatingGroup (Fin 4)) ∧
      alternatingGroup.kleinFour (Fin 4) ≠ ⊥ ∧
      IsPGroup 2 (alternatingGroup.kleinFour (Fin 4)) ∧
      (∃ b : alternatingGroup (Fin 4),
        (b : Equiv.Perm (Fin 4)).IsThreeCycle ∧
        b ∈ Subgroup.normalizer (alternatingGroup.kleinFour (Fin 4) :
          Set (alternatingGroup (Fin 4))) ∧
        (orderOf b).Coprime 2 ∧
        b ∉ Subgroup.centralizer (alternatingGroup.kleinFour (Fin 4) :
          Set (alternatingGroup (Fin 4))) ∧
        ∃ t ∈ alternatingGroup.kleinFour (Fin 4), ⁅b, t⁆ ≠ 1) ∧
      ¬ Group.IsPNilpotent 2 (alternatingGroup (Fin 4)) := by
  let V := alternatingGroup.kleinFour (Fin 4)
  have hcard4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have hV_norm : V.Normal := alternatingGroup.normal_kleinFour hcard4
  have hV_p : IsPGroup 2 V := IsPGroup.of_card (n := 2)
    (alternatingGroup.kleinFour_card_of_card_eq_four hcard4)
  let t : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have ht_mem : t ∈ V := by
    have ht_ord : orderOf (t : Equiv.Perm (Fin 4)) = 2 := orderOf_eq_prime (by decide) (by decide)
    have hct := alternatingGroup.mem_kleinFour_of_order_two_pow hcard4 t.2 (n := 1)
      (by rw [ht_ord, pow_one])
    exact Subgroup.subset_closure <| hct.resolve_left fun h0 ↦ by
      have h1 : (t : Equiv.Perm (Fin 4)) = 1 := Equiv.Perm.cycleType_eq_zero.mp h0
      revert h1; decide
  have hV_ne : V ≠ ⊥ := fun hbot ↦ by
    have h1 : t = 1 := Subgroup.mem_bot.mp (hbot ▸ ht_mem)
    revert h1; decide
  let b : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hb_cycle : (b : Equiv.Perm (Fin 4)).IsThreeCycle := by
    have hb_supp : (b : Equiv.Perm (Fin 4)).support = {0, 1, 2} := by decide
    exact card_support_eq_three_iff.mp (by rw [hb_supp]; decide)
  have hb_norm : b ∈ Subgroup.normalizer (V : Set (alternatingGroup (Fin 4))) :=
    Subgroup.le_normalizer_of_normal (Subgroup.mem_top b)
  have hb_ord : orderOf b = 3 := by
    rw [← Subgroup.orderOf_coe b]
    exact hb_cycle.orderOf
  have hb_cop : (orderOf b).Coprime 2 := by rw [hb_ord]; decide
  have hcomm_ne : ⁅b, t⁆ ≠ 1 := by decide
  have hb_ncent : b ∉ Subgroup.centralizer (V : Set (alternatingGroup (Fin 4))) := by
    rw [Subgroup.mem_centralizer_iff_commutator_eq_one']
    push Not
    exact ⟨t, ht_mem, hcomm_ne⟩
  have hnot_pnil : ¬ Group.IsPNilpotent 2 (alternatingGroup (Fin 4)) := fun h2 ↦ by
    have h_cent :=
      (Group.isPNilpotent_iff_forall_isPGroup_normalizer_isPGroup_quotient_centralizer
        Nat.prime_two).mp h2 V hV_ne hV_p
    exact hb_ncent (Group.mem_centralizer_of_isPGroup_quotient Nat.prime_two h_cent hb_norm hb_cop)
  refine ⟨⟨1, t, by decide⟩, hV_ne, hV_p,
    ⟨b, hb_cycle, hb_norm, hb_cop, hb_ncent, ⟨t, ht_mem, hcomm_ne⟩⟩, hnot_pnil⟩

end ConcreteWitnesses

end
