module

public import PaperLib.GroupTheory.Finite.SchmidtGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Central Structure, Frattini Intersection, and Central Quotients of Schmidt Groups

Building on `PaperLib.GroupTheory.Finite.SchmidtGroup.Basic`, this module establishes the fine
central and Frattini structure of finite Schmidt groups (Schmidt 1924, Iwasawa 1941, Golfand 1948),
the exponent and element-order obstruction for their central quotients `G ⧸ Subgroup.center G`, and
explicit finite witnesses separating Schmidt groups from nilpotent and non-minimal non-nilpotent
groups, under standard Lean axioms:

1. **Frattini intersection and center of `P`**:
   For a finite Schmidt group `G` with nontrivial normal Sylow `p`-subgroup `P` and nontrivial
   Sylow `q`-subgroup `Q` (`p ≠ q`), both `P ⊓ Subgroup.center G` and
   `P ⊓ Subgroup.centralizer (Q : Set G)` coincide with `(frattini P).map P.subtype`, proved via
   the multiplicative coprime trace homomorphism on the elementary abelian Frattini quotient
   `P ⧸ frattini P`. When `P` is non-commutative, `(Subgroup.center P).map P.subtype` also equals
   `(frattini P).map P.subtype`.
2. **Center decomposition and central quotient exponent (`G ⧸ Subgroup.center G`)**:
   `Nat.card ↥(Q ⊓ Subgroup.center G) * q = Nat.card Q`,
   `Subgroup.center G = (frattini P).map P.subtype ⊔ (Q ⊓ Subgroup.center G)`,
   `Monoid.exponent (G ⧸ Subgroup.center G) = p * q`, and for every `x : G ⧸ Subgroup.center G`,
   `¬ p * q ∣ orderOf x` (hence `orderOf x ≠ p * q` and
   `orderOf x ≠ Monoid.exponent (G ⧸ Subgroup.center G)`).
3. **Explicit finite witnesses and non-examples**:
   `Equiv.Perm (Fin 3)` and `alternatingGroup (Fin 4)` are Schmidt groups, whereas
   `DihedralGroup 4` (nilpotent $2$-group) and `Equiv.Perm (Fin 4)` (containing a proper
   non-nilpotent point stabilizer) are not Schmidt groups.

## Main results

- `PaperLib.Group.IsSchmidtGroup.inf_centralizer_eq_map_frattini`,
  `PaperLib.Group.IsSchmidtGroup.inf_center_eq_map_frattini`,
  `PaperLib.Group.IsSchmidtGroup.inf_center_eq_inf_centralizer`: Frattini intersection identities.
- `PaperLib.Group.IsSchmidtGroup.map_center_eq_map_frattini_of_not_isMulCommutative`: center of
  a non-abelian normal Sylow `p`-subgroup equals its Frattini subgroup.
- `PaperLib.Group.IsSchmidtGroup.natCard_inf_center_mul_prime`,
  `PaperLib.Group.IsSchmidtGroup.center_eq_map_frattini_sup_inf_center`: center index and
  decomposition.
- `PaperLib.Group.IsSchmidtGroup.not_mul_dvd_orderOf_quotient_center`,
  `PaperLib.Group.IsSchmidtGroup.orderOf_quotient_center_ne_mul`,
  `PaperLib.Group.IsSchmidtGroup.exponent_quotient_center`,
  `PaperLib.Group.IsSchmidtGroup.orderOf_quotient_center_ne_exponent`: exponent and element-order
  obstruction for `G ⧸ Subgroup.center G`.
- `PaperLib.Group.isSchmidtGroup_perm_fin_three`,
  `PaperLib.Group.isSchmidtGroup_alternatingGroup_fin_four`,
  `PaperLib.Group.not_isSchmidtGroup_dihedralGroup_four`,
  `PaperLib.Group.not_isSchmidtGroup_perm_fin_four`: explicit finite witnesses and non-examples.

## References

- A. Ballester-Bolinches, R. Esteban-Romero, and D. J. S. Robinson, *On finite minimal
  non-nilpotent groups*, Proc. Amer. Math. Soc. 133 (2005), 3455–3462,
  `doi:10.1090/s0002-9939-05-07996-7`.
- D. Gorenstein, *Finite Groups*, 2nd ed., AMS Chelsea Publishing, 2007, ISBN 978-0-8218-4342-0.
- B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften 134,
  Springer-Verlag, Berlin, 1967, `doi:10.1007/978-3-642-64981-3`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics 80,
  Springer-Verlag, New York, 1996, `doi:10.1007/978-1-4419-8594-1`.
-/

public section

open scoped commutatorElement Pointwise IsMulCommutative

namespace PaperLib

/-! ### 1. Frattini Intersection and Center of the Normal Sylow $p$-Subgroup -/

section FrattiniAndCenter

private lemma isNilpotent_congr_equiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsNilpotent G₁ ↔ Group.IsNilpotent G₂ :=
  ⟨fun _ ↦ Group.nilpotent_of_surjective e.toMonoidHom e.surjective,
    fun _ ↦ Group.nilpotent_of_surjective e.symm.toMonoidHom e.symm.surjective⟩

private lemma exists_compl_sylow_of_normal {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) [(P : Subgroup G).Normal] (hP : (P : Subgroup G) ≠ ⊥) :
    ∃ (q : ℕ) (Q : Sylow q G), q.Prime ∧ p ≠ q ∧ (Q : Subgroup G) ≠ ⊥ := by
  obtain ⟨p₀, q₀, P₀, Q₀, hp₀, hq₀, hpq₀, hP₀_norm, -, -, hQ₀_ne, -, hsup₀, hcard₀, -, -, -, -⟩ :=
    hG.exists_sylow_structure
  have : Fact p₀.Prime := ⟨hp₀⟩
  have : Fact q₀.Prime := ⟨hq₀⟩
  obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
  have ha_ne0 : a ≠ 0 := fun h0 ↦ hP (Subgroup.card_eq_one.mp (by rw [ha, h0, pow_zero]))
  have hp_dvd : p ∣ Nat.card G :=
    (dvd_pow_self p ha_ne0).trans (ha ▸ Subgroup.card_subgroup_dvd_card (P : Subgroup G))
  obtain ⟨a₀, ha₀⟩ := P₀.isPGroup.exists_card_eq
  obtain ⟨b₀, hb₀⟩ := Q₀.isPGroup.exists_card_eq
  have hp_eq : p = p₀ := by
    rw [hcard₀, ha₀, hb₀] at hp_dvd
    rcases (Fact.out : p.Prime).dvd_mul.mp hp_dvd with h1 | h2
    · exact (Nat.prime_dvd_prime_iff_eq Fact.out hp₀).mp
        ((Fact.out : p.Prime).dvd_of_dvd_pow h1)
    · exfalso
      have hp_q₀ : p = q₀ := (Nat.prime_dvd_prime_iff_eq Fact.out hq₀).mp
        ((Fact.out : p.Prime).dvd_of_dvd_pow h2)
      subst hp_q₀
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q₀
      rw [Sylow.smul_eq_of_normal] at hg
      have : (P₀ : Subgroup G).Normal := hP₀_norm
      have : (Q₀ : Subgroup G).Normal := hg ▸ ‹(P : Subgroup G).Normal›
      have : Group.IsNilpotent ↥(P₀ : Subgroup G) := P₀.isPGroup.isNilpotent
      have : Group.IsNilpotent ↥(Q₀ : Subgroup G) := Q₀.isPGroup.isNilpotent
      have : Group.IsNilpotent ↥((P₀ : Subgroup G) ⊔ (Q₀ : Subgroup G)) :=
        Subgroup.isNilpotent_sup_of_normal (P₀ : Subgroup G) (Q₀ : Subgroup G)
      rw [hsup₀] at this
      exact hG.not_isNilpotent ((isNilpotent_congr_equiv Subgroup.topEquiv).mp this)
  subst hp_eq
  exact ⟨q₀, Q₀, hq₀, hpq₀, hQ₀_ne⟩

private lemma aut_eq_id_of_coprime_order_of_ker_proper_fix {V : Type*} [CommGroup V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hpow_p : ∀ v : V, v ^ p = 1) (α : V ≃* V) (hα_q : ∀ v : V, (α ^ q) v = v)
    {v₀ : V} (hv₀_ne1 : v₀ ≠ 1) (hv₀_fix : α v₀ = v₀)
    (hact_proper : ∀ K : Subgroup V, K < ⊤ →
      (∀ w ∈ K, α w ∈ K ∧ α.symm w ∈ K) → ∀ w ∈ K, α w = w) :
    ∀ v : V, α v = v := by
  let τ : V →* V :=
    { toFun := fun v ↦ ∏ i ∈ Finset.range q, (α ^ i) v
      map_one' := by simp
      map_mul' := fun v₁ v₂ ↦ by simp [map_mul, Finset.prod_mul_distrib] }
  have hτ_comm_α : ∀ v : V, τ (α v) = α (τ v) := fun v ↦ by
    change (∏ i ∈ Finset.range q, (α ^ i) (α v)) = α (∏ i ∈ Finset.range q, (α ^ i) v)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← MulAut.mul_apply, ← pow_succ, pow_succ', MulAut.mul_apply]
  have hα_τ_eq : ∀ v : V, α (τ v) = τ v := fun v ↦ by
    have h1 : (∏ i ∈ Finset.range q, (α ^ (i + 1)) v) * v =
        (∏ i ∈ Finset.range q, (α ^ i) v) * v := by
      calc
        (∏ i ∈ Finset.range q, (α ^ (i + 1)) v) * v
          = (∏ i ∈ Finset.range q, (α ^ (i + 1)) v) * (α ^ 0) v := by simp
        _ = ∏ i ∈ Finset.range (q + 1), (α ^ i) v :=
            (Finset.prod_range_succ' (fun i ↦ (α ^ i) v) q).symm
        _ = (∏ i ∈ Finset.range q, (α ^ i) v) * (α ^ q) v :=
            Finset.prod_range_succ (fun i ↦ (α ^ i) v) q
        _ = (∏ i ∈ Finset.range q, (α ^ i) v) * v := by rw [hα_q v]
    have h2 : (∏ i ∈ Finset.range q, (α ^ (i + 1)) v) = τ v := mul_right_cancel h1
    rw [← hτ_comm_α, ← h2]
    change (∏ i ∈ Finset.range q, (α ^ i) (α v)) = ∏ i ∈ Finset.range q, (α ^ (i + 1)) v
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pow_succ, MulAut.mul_apply]
  have hcop_pq : p.Coprime q :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd ↦
      hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp hd)
  have heq_one_of_fix_ker : ∀ w : V, α w = w → w ∈ τ.ker → w = 1 := fun w hfix hker ↦ by
    have hpow_i : ∀ i : ℕ, (α ^ i) w = w := fun i ↦ by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', MulAut.mul_apply, ih, hfix]
    have hτw : τ w = w ^ q := by
      change (∏ i ∈ Finset.range q, (α ^ i) w) = w ^ q
      simp [hpow_i]
    have hwq : w ^ q = 1 := hτw ▸ MonoidHom.mem_ker.mp hker
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop_pq
      (orderOf_dvd_of_pow_eq_one (hpow_p w)) (orderOf_dvd_of_pow_eq_one hwq))
  have hv₀_not_ker : v₀ ∉ τ.ker := fun hk ↦ hv₀_ne1 (heq_one_of_fix_ker v₀ hv₀_fix hk)
  have hker_lt : τ.ker < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ hv₀_not_ker (htop ▸ Subgroup.mem_top v₀)
  have hker_inv : ∀ w ∈ τ.ker, α w ∈ τ.ker ∧ α.symm w ∈ τ.ker := fun w hw ↦ by
    refine ⟨?_, ?_⟩
    · rw [MonoidHom.mem_ker, hτ_comm_α, MonoidHom.mem_ker.mp hw, map_one]
    · rw [MonoidHom.mem_ker]
      apply α.injective
      rw [map_one, ← hτ_comm_α, MulEquiv.apply_symm_apply, MonoidHom.mem_ker.mp hw]
  have hker_fix := hact_proper τ.ker hker_lt hker_inv
  have hker_bot : τ.ker = ⊥ := eq_bot_iff.mpr fun w hw ↦
    Subgroup.mem_bot.mpr (heq_one_of_fix_ker w (hker_fix w hw) hw)
  intro v
  have hmem : α v * v⁻¹ ∈ τ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hτ_comm_α, hα_τ_eq, mul_inv_cancel]
  exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hker_bot ▸ hmem))

/-- In a finite Schmidt group `G` with nontrivial normal Sylow `p`-subgroup `P` and nontrivial
Sylow `q`-subgroup `Q` (`p ≠ q`), the centralizer intersection `P ⊓ C_G(Q)` equals the embedded
Frattini subgroup `(frattini P).map P.subtype`. -/
theorem Group.IsSchmidtGroup.inf_centralizer_eq_map_frattini {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (P : Sylow p G) [(P : Subgroup G).Normal] (hP : (P : Subgroup G) ≠ ⊥)
    (Q : Sylow q G) (hQ : (Q : Subgroup G) ≠ ⊥) :
    (P : Subgroup G) ⊓ Subgroup.centralizer (Q : Set G) =
      (frattini (P : Subgroup G)).map (P : Subgroup G).subtype := by
  obtain ⟨hQ_cyc, -, -, -, hyq, -, hPQ_eq, hact, hfrat_cent⟩ :=
    hG.sylow_structure_of_normal hpq P hP Q hQ
  let P₀ : Subgroup G := P
  let ΦP : Subgroup G := (frattini P₀).map P₀.subtype
  have hle_right : ΦP ≤ P₀ ⊓ Subgroup.centralizer (Q : Set G) :=
    le_inf (Subgroup.map_subtype_le _)
      (hfrat_cent.trans (Subgroup.center_le_centralizer (Q : Set G)))
  refine le_antisymm ?_ hle_right
  by_contra hnot_le
  have hex_x₀ : ∃ x₀ : G, x₀ ∈ P₀ ⊓ Subgroup.centralizer (Q : Set G) ∧ x₀ ∉ ΦP := by
    by_contra hall; push Not at hall; exact hnot_le hall
  obtain ⟨x₀, ⟨hx₀P, hx₀C⟩, hx₀_not_Φ⟩ := hex_x₀
  obtain ⟨y₀, hy₀_top⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hQ_cyc
  let y : G := y₀.1
  have hyQ : y ∈ (Q : Subgroup G) := y₀.2
  have hQ_eq_zy : (Q : Subgroup G) = Subgroup.zpowers y := by
    have hmap := (congrArg (Subgroup.map (Q : Subgroup G).subtype) hy₀_top).symm
    rw [MonoidHom.map_zpowers] at hmap
    exact (by ext x; simp : (Q : Subgroup G) = _).trans hmap
  let V := P₀ ⧸ frattini P₀
  let πV : P₀ →* V := QuotientGroup.mk' (frattini P₀)
  have hπV_surj : Function.Surjective πV := QuotientGroup.mk'_surjective (frattini P₀)
  have : IsMulCommutative V := P.isPGroup.isMulCommutative_quotient_frattini
  let cgV : CommGroup V := { (inferInstance : Group V) with mul_comm := mul_comm' }
  let α₀ : P₀ ≃* P₀ := MulAut.conjNormal y
  let α : V ≃* V := QuotientGroup.congr (frattini P₀) (frattini P₀) α₀
    (Subgroup.characteristic_iff_map_eq.mp inferInstance α₀)
  have hα_mk : ∀ u : P₀, α (πV u) = πV (α₀ u) := fun _ ↦ rfl
  have hα_pow_mk : ∀ (i : ℕ) (u : P₀), (α ^ i) (πV u) = πV ((α₀ ^ i) u) := fun i u ↦ by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ih, hα_mk]
  have hα₀_pow_val : ∀ (i : ℕ) (u : P₀), (((α₀ ^ i) u : P₀) : G) = y ^ i * u.1 * (y ^ i)⁻¹ :=
    fun i u ↦ by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', MulAut.mul_apply]
        change y * (((α₀ ^ i) u : P₀) : G) * y⁻¹ = y ^ (i + 1) * u.1 * (y ^ (i + 1))⁻¹
        rw [ih, pow_succ' y i]; group
  have hα_q : ∀ v : V, (α ^ q) v = v := fun v ↦ by
    obtain ⟨u, rfl⟩ := hπV_surj v
    rw [hα_pow_mk]
    congr 1; apply Subtype.ext; rw [hα₀_pow_val]
    have hyq_c := Subgroup.mem_center_iff.mp (hyq y hyQ) u.1
    rw [← hyq_c, mul_inv_cancel_right]
  let u₀ : P₀ := ⟨x₀, hx₀P⟩
  have hv₀_ne1 : πV u₀ ≠ 1 := fun h1 ↦
    hx₀_not_Φ ⟨u₀, (QuotientGroup.eq_one_iff u₀).mp h1, rfl⟩
  have hv₀_fix : α (πV u₀) = πV u₀ := by
    rw [hα_mk]; congr 1; apply Subtype.ext
    change y * x₀ * y⁻¹ = x₀
    rw [Subgroup.mem_centralizer_iff.mp hx₀C y hyQ, mul_inv_cancel_right]
  have hα_id : ∀ v : V, α v = v :=
    @aut_eq_id_of_coprime_order_of_ker_proper_fix V cgV p q _ _ hpq
      P.isPGroup.quotient_frattini_pow_eq_one α hα_q (πV u₀) hv₀_ne1 hv₀_fix fun K hK_lt hK_inv ↦ by
        let K₀ : Subgroup P₀ := K.comap πV
        let N : Subgroup G := K₀.map P₀.subtype
        have hN_lt_P : N < P₀ := lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ hK_lt.ne <| by
          rw [eq_top_iff]
          intro w _
          obtain ⟨u, rfl⟩ := hπV_surj w
          have hu_mem : (u : G) ∈ N := by rw [heq]; exact u.2
          obtain ⟨u', hu', hu'u⟩ := Subgroup.mem_map.mp hu_mem
          have heq_u : u' = u := P₀.subtype_injective hu'u
          exact heq_u ▸ hu'
        have hy_mem_norm : y ∈ Subgroup.normalizer (N : Set G) := by
          rw [Subgroup.mem_normalizer_iff]
          intro z
          refine ⟨?_, ?_⟩
          · rintro ⟨w, hw, rfl⟩
            exact ⟨α₀ w, show πV (α₀ w) ∈ K by rw [← hα_mk]; exact (hK_inv (πV w) hw).1, rfl⟩
          · rintro ⟨w, hw, hwz⟩
            have hsymm : α.symm (πV w) = πV (α₀.symm w) :=
              α.injective (by rw [MulEquiv.apply_symm_apply, hα_mk, MulEquiv.apply_symm_apply])
            refine ⟨α₀.symm w,
              show πV (α₀.symm w) ∈ K by rw [← hsymm]; exact (hK_inv (πV w) hw).2, ?_⟩
            apply (MulAut.conj y).injective
            change y * ((α₀.symm w : P₀) : G) * y⁻¹ = y * z * y⁻¹
            have hlhs : y * ((α₀.symm w : P₀) : G) * y⁻¹ = (w : G) := by
              change ((α₀ (α₀.symm w) : P₀) : G) = (w : G)
              rw [MulEquiv.apply_symm_apply]
            exact hlhs.trans hwz
        have hQ_norm_N : (Q : Subgroup G) ≤ Subgroup.normalizer (N : Set G) := by
          rw [hQ_eq_zy, Subgroup.zpowers_le]; exact hy_mem_norm
        have hQ_cent_N := hact N hN_lt_P hQ_norm_N
        intro w hw
        obtain ⟨u, rfl⟩ := hπV_surj w
        have hcomm_uy := (hQ_cent_N u.1 ⟨u, hw, rfl⟩ y hyQ).symm.eq
        rw [hα_mk]; congr 1; apply Subtype.ext
        change y * u.1 * y⁻¹ = u.1
        rw [hcomm_uy, mul_inv_cancel_right]
  have : ΦP.Normal := ConjAct.normal_of_characteristic_of_normal
  have hPQ_le_ΦP : ⁅P₀, (Q : Subgroup G)⁆ ≤ ΦP := by
    let πΦ := QuotientGroup.mk' ΦP
    rw [← QuotientGroup.ker_mk' ΦP, ← MonoidHom.comap_bot, ← Subgroup.map_le_iff_le_comap,
      Subgroup.map_commutator, Subgroup.commutator_le]
    rintro _ ⟨x, hxP, rfl⟩ _ ⟨z, hzQ, rfl⟩
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
    have hy_comm : Commute (πΦ x) (πΦ y) := by
      change πΦ x * πΦ y = πΦ y * πΦ x
      rw [← map_mul, ← map_mul]
      refine QuotientGroup.eq.mpr ?_
      have h1 : (πV (α₀ ⟨x, hxP⟩) : V) = πV ⟨x, hxP⟩ := (hα_mk ⟨x, hxP⟩).symm.trans (hα_id _)
      have h1' : (α₀ ⟨x, hxP⟩)⁻¹ * ⟨x, hxP⟩ ∈ frattini P₀ := QuotientGroup.eq.mp h1
      have h2 : (((α₀ ⟨x, hxP⟩)⁻¹ * ⟨x, hxP⟩ : P₀) : G) ∈ ΦP := ⟨_, h1', rfl⟩
      have heq_g : (x * y)⁻¹ * (y * x) = y⁻¹ * (((α₀ ⟨x, hxP⟩)⁻¹ * ⟨x, hxP⟩ : P₀) : G)⁻¹ * y := by
        change (x * y)⁻¹ * (y * x) = y⁻¹ * ((y * x * y⁻¹)⁻¹ * x)⁻¹ * y; group
      rw [heq_g]
      simpa using ‹ΦP.Normal›.conj_mem _ (ΦP.inv_mem h2) (y⁻¹)
    rw [hQ_eq_zy] at hzQ
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hzQ
    rw [map_zpow]
    exact hy_comm.zpow_right m
  exact hx₀_not_Φ ((hPQ_eq ▸ hPQ_le_ΦP) hx₀P)

/-- In a finite Schmidt group `G` with nontrivial normal Sylow `p`-subgroup `P`, the intersection
`P ⊓ Subgroup.center G` equals `(frattini P).map P.subtype`. -/
theorem Group.IsSchmidtGroup.inf_center_eq_map_frattini {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) [(P : Subgroup G).Normal] (hP : (P : Subgroup G) ≠ ⊥) :
    (P : Subgroup G) ⊓ Subgroup.center G =
      (frattini (P : Subgroup G)).map (P : Subgroup G).subtype := by
  obtain ⟨q, Q, hq, hpq, hQ⟩ := exists_compl_sylow_of_normal hG P hP
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨-, -, -, -, -, -, -, -, hfrat_cent⟩ := hG.sylow_structure_of_normal hpq P hP Q hQ
  refine le_antisymm ?_ (le_inf (Subgroup.map_subtype_le _) hfrat_cent)
  exact (inf_le_inf_left (P : Subgroup G) (Subgroup.center_le_centralizer (Q : Set G))).trans
    (hG.inf_centralizer_eq_map_frattini hpq P hP Q hQ).le

/-- In a finite Schmidt group `G` with nontrivial normal Sylow `p`-subgroup `P` and nontrivial
Sylow `q`-subgroup `Q` (`p ≠ q`), `P ⊓ Subgroup.center G = P ⊓ Subgroup.centralizer (Q : Set G)`. -/
theorem Group.IsSchmidtGroup.inf_center_eq_inf_centralizer {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (P : Sylow p G) [(P : Subgroup G).Normal] (hP : (P : Subgroup G) ≠ ⊥)
    (Q : Sylow q G) (hQ : (Q : Subgroup G) ≠ ⊥) :
    (P : Subgroup G) ⊓ Subgroup.center G =
      (P : Subgroup G) ⊓ Subgroup.centralizer (Q : Set G) :=
  (hG.inf_center_eq_map_frattini P hP).trans
    (hG.inf_centralizer_eq_map_frattini hpq P hP Q hQ).symm

/-- If the normal Sylow `p`-subgroup `P` of a finite Schmidt group `G` is non-commutative, then
`Z(P) = Φ(P)` (embedded in `G`). -/
theorem Group.IsSchmidtGroup.map_center_eq_map_frattini_of_not_isMulCommutative {G : Type*}
    [Group G] [Finite G] (hG : Group.IsSchmidtGroup G) {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) [(P : Subgroup G).Normal] (hP : ¬ IsMulCommutative (P : Subgroup G)) :
    (Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype =
      (frattini (P : Subgroup G)).map (P : Subgroup G).subtype := by
  have hP_ne : (P : Subgroup G) ≠ ⊥ := fun hb ↦ hP (hb ▸ inferInstance)
  let P₀ : Subgroup G := P
  let ZP : Subgroup G := (Subgroup.center P₀).map P₀.subtype
  let ΦP : Subgroup G := (frattini P₀).map P₀.subtype
  have hΦ_le_ZP : ΦP ≤ ZP := by
    change (frattini (P : Subgroup G)).map (P : Subgroup G).subtype ≤ ZP
    rw [← hG.inf_center_eq_map_frattini P hP_ne]
    rintro x ⟨hxP, hxZ⟩
    exact ⟨⟨x, hxP⟩, Subgroup.mem_center_iff.mpr fun u ↦
      Subtype.ext (Subgroup.mem_center_iff.mp hxZ u.1), rfl⟩
  refine le_antisymm ?_ hΦ_le_ZP
  obtain ⟨q, Q, hq, hpq, hQ⟩ := exists_compl_sylow_of_normal hG P hP_ne
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨-, -, -, -, -, -, -, hact, -⟩ := hG.sylow_structure_of_normal hpq P hP_ne Q hQ
  have hZP_lt : ZP < P₀ := lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ hP <| by
    have hcent_top : Subgroup.center P₀ = ⊤ := eq_top_iff.mpr fun u _ ↦ by
      have hu_mem : (u : G) ∈ ZP := by rw [heq]; exact u.2
      obtain ⟨w, hw, hwu⟩ := Subgroup.mem_map.mp hu_mem
      have hwu' : w = u := P₀.subtype_injective hwu
      exact hwu' ▸ hw
    exact ⟨⟨fun u v ↦ Subgroup.mem_center_iff.mp (hcent_top ▸ Subgroup.mem_top v) u⟩⟩
  have : ZP.Normal := ConjAct.normal_of_characteristic_of_normal
  have hZP_cent_Q := hact ZP hZP_lt Subgroup.le_normalizer_of_normal
  have hZP_le : ZP ≤ P₀ ⊓ Subgroup.centralizer (Q : Set G) :=
    le_inf (Subgroup.map_subtype_le _) fun x hx ↦
      Subgroup.mem_centralizer_iff.mpr fun y hy ↦ (hZP_cent_Q x hx y hy).symm.eq
  exact hZP_le.trans (hG.inf_centralizer_eq_map_frattini hpq P hP_ne Q hQ).le

end FrattiniAndCenter

/-! ### 2. Center Decomposition and Central Quotient Exponent -/

section CenterAndExponent

/-- In a finite Schmidt group `G` with normal nontrivial Sylow `p`-subgroup `P` and nontrivial
Sylow `q`-subgroup `Q` (`p ≠ q`), the center decomposes as
`Subgroup.center G = (frattini P).map P.subtype ⊔ (Q ⊓ Subgroup.center G)` with
`Nat.card ↥(Q ⊓ Subgroup.center G) * q = Nat.card Q`. -/
theorem Group.IsSchmidtGroup.center_eq_map_frattini_sup_inf_center {G : Type*} [Group G]
    [Finite G] (hG : Group.IsSchmidtGroup G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (P : Sylow p G) [(P : Subgroup G).Normal] (hP : (P : Subgroup G) ≠ ⊥)
    (Q : Sylow q G) (hQ : (Q : Subgroup G) ≠ ⊥) :
    Subgroup.center G =
        (frattini (P : Subgroup G)).map (P : Subgroup G).subtype ⊔
          ((Q : Subgroup G) ⊓ Subgroup.center G) ∧
      Nat.card ↥((Q : Subgroup G) ⊓ Subgroup.center G) * q = Nat.card Q := by
  obtain ⟨hQ_cyc, hinf, hsup, -, hyq, -, -, -, hfrat_cent⟩ :=
    hG.sylow_structure_of_normal hpq P hP Q hQ
  let P₀ : Subgroup G := P
  let Q₀ : Subgroup G := Q
  let ΦP : Subgroup G := (frattini P₀).map P₀.subtype
  have hcent_eq : Subgroup.center G = ΦP ⊔ (Q₀ ⊓ Subgroup.center G) := by
    refine le_antisymm ?_ (sup_le hfrat_cent inf_le_right)
    intro z hz
    have hcomp : P₀.IsComplement' Q₀ :=
      Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hinf)
        (by rw [← Subgroup.normal_mul, hsup, Subgroup.coe_top])
    have hz_mul : z ∈ (P₀ : Set G) * (Q₀ : Set G) := by rw [hcomp.mul_eq]; trivial
    obtain ⟨x, hxP, u, huQ, rfl⟩ := Set.mem_mul.mp hz_mul
    have hx_centQ : x ∈ Subgroup.centralizer (Q₀ : Set G) :=
      Subgroup.mem_centralizer_iff.mpr fun w hwQ ↦ by
        have hzw : w * (x * u) = (x * u) * w := Subgroup.mem_center_iff.mp hz w
        have huw : w * u = u * w := congrArg Subtype.val (mul_comm' (⟨w, hwQ⟩ : Q₀) ⟨u, huQ⟩)
        calc
          w * x = (w * (x * u)) * u⁻¹ := by group
          _ = (x * (u * w)) * u⁻¹ := by rw [hzw, mul_assoc x u w]
          _ = (x * (w * u)) * u⁻¹ := by rw [← huw]
          _ = x * w := by group
    have hxΦ : x ∈ ΦP := by
      change x ∈ (frattini (P : Subgroup G)).map (P : Subgroup G).subtype
      rw [← hG.inf_centralizer_eq_map_frattini hpq P hP Q hQ]
      exact ⟨hxP, hx_centQ⟩
    have huZ : u ∈ Subgroup.center G := by
      simpa using (Subgroup.center G).mul_mem ((Subgroup.center G).inv_mem (hfrat_cent hxΦ)) hz
    exact Subgroup.mul_mem_sup hxΦ ⟨huQ, huZ⟩
  refine ⟨hcent_eq, ?_⟩
  let ZQ : Subgroup Q₀ := (Subgroup.center G).subgroupOf Q₀
  have hZQ_card : Nat.card ZQ = Nat.card ↥(Q₀ ⊓ Subgroup.center G) := by
    have hmap : ZQ.map Q₀.subtype = Q₀ ⊓ Subgroup.center G := by ext w; simp [ZQ, and_comm]
    rw [← hmap]; exact (Subgroup.card_map_of_injective Q₀.subtype_injective).symm
  obtain ⟨y₀, hy₀_top⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hQ_cyc
  have hQ_gt1 : 1 < Nat.card Q₀ := (Subgroup.one_lt_card_iff_ne_bot Q₀).mpr hQ
  have hy₀_ne1 : y₀ ≠ 1 := fun h1 ↦ by
    have htop_bot : (⊤ : Subgroup Q₀) = ⊥ := by rw [← hy₀_top, h1, Subgroup.zpowers_one_eq_bot]
    have hc1 : Nat.card Q₀ = 1 := by rw [← Subgroup.card_top (G := Q₀), htop_bot, Subgroup.card_bot]
    omega
  obtain ⟨r, hord_y₀⟩ := Q.isPGroup.exists_orderOf_eq_pow y₀
  have hr_ne0 : r ≠ 0 := fun h0 ↦ hy₀_ne1 (orderOf_eq_one_iff.mp (by rw [hord_y₀, h0, pow_zero]))
  have hcard_Q₀ : Nat.card Q₀ = q ^ r := by
    rw [← Subgroup.card_top (G := Q₀), ← hy₀_top, Nat.card_zpowers, hord_y₀]
  let K : Subgroup Q₀ := Subgroup.zpowers (y₀ ^ q)
  have hcard_K : Nat.card K = q ^ (r - 1) := by
    rw [Nat.card_zpowers, orderOf_pow' y₀ (Fact.out : q.Prime).ne_zero, hord_y₀,
      Nat.gcd_eq_right (dvd_pow_self q hr_ne0)]
    cases r with
    | zero => exact (hr_ne0 rfl).elim
    | succ b => simp [pow_succ, Nat.mul_div_cancel _ (Fact.out : q.Prime).pos]
  have hK_idx : K.index = q := by
    have hm := K.card_mul_index
    rw [hcard_K, hcard_Q₀] at hm
    have hpow : q ^ r = q ^ (r - 1) * q := by
      cases r with
      | zero => omega
      | succ b => simp [pow_succ]
    rw [hpow] at hm
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (pow_ne_zero _ (Fact.out : q.Prime).ne_zero)) hm
  have hK_coatom : IsCoatom K :=
    Subgroup.isCoatom_of_index_prime (hK_idx ▸ (Fact.out : q.Prime))
  have hK_le_ZQ : K ≤ ZQ := by
    rw [Subgroup.zpowers_le, Subgroup.mem_subgroupOf]
    exact hyq y₀.1 y₀.2
  have hZQ_ne_top : ZQ ≠ ⊤ := fun htop ↦ by
    have hQ_le_Z : Q₀ ≤ Subgroup.center G := fun w hw ↦
      Subgroup.mem_subgroupOf.mp (htop ▸ Subgroup.mem_top (⟨w, hw⟩ : Q₀))
    have : Q₀.Normal := ⟨fun w hw g ↦ by
      have hc := Subgroup.mem_center_iff.mp (hQ_le_Z hw) g
      rwa [hc, mul_inv_cancel_right]⟩
    have : Group.IsNilpotent P₀ := P.isPGroup.isNilpotent
    have : Group.IsNilpotent Q₀ := Q.isPGroup.isNilpotent
    have : Group.IsNilpotent ↥(P₀ ⊔ Q₀) := Subgroup.isNilpotent_sup_of_normal P₀ Q₀
    rw [hsup] at this
    exact hG.not_isNilpotent ((isNilpotent_congr_equiv Subgroup.topEquiv).mp this)
  have hK_eq_ZQ : K = ZQ :=
    (eq_or_lt_of_le hK_le_ZQ).elim id fun hlt ↦ (hZQ_ne_top (hK_coatom.2 _ hlt)).elim
  calc
    Nat.card ↥(Q₀ ⊓ Subgroup.center G) * q = Nat.card K * K.index := by
      rw [← hZQ_card, ← hK_eq_ZQ, hK_idx]
    _ = Nat.card Q := K.card_mul_index

/-- In a finite Schmidt group `G`, any non-normal Sylow `q`-subgroup `Q` satisfies
`Nat.card ↥(Q ⊓ Subgroup.center G) * q = Nat.card Q`. -/
theorem Group.IsSchmidtGroup.natCard_inf_center_mul_prime {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) {q : ℕ} [Fact q.Prime]
    (Q : Sylow q G) (hQ : ¬ (Q : Subgroup G).Normal) :
    Nat.card ↥((Q : Subgroup G) ⊓ Subgroup.center G) * q = Nat.card Q := by
  have hQ_ne : (Q : Subgroup G) ≠ ⊥ := fun hb ↦ hQ (hb ▸ Subgroup.normal_bot)
  obtain ⟨p₀, _, P₀, _, hp₀, -, -, hP₀_norm, hP₀_ne, -, -, -, -, -, -, -, -, -⟩ :=
    hG.exists_sylow_structure
  have : Fact p₀.Prime := ⟨hp₀⟩
  have hp₀_ne_q : p₀ ≠ q := fun heq ↦ by
    subst heq
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₀ Q
    rw [Sylow.smul_eq_of_normal] at hg
    exact hQ (hg ▸ hP₀_norm)
  exact (hG.center_eq_map_frattini_sup_inf_center hp₀_ne_q P₀ hP₀_ne Q hQ_ne).2

private lemma quotient_center_sylow_data {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) :
    ∃ (p q : ℕ)
      (Pbar : Sylow p (G ⧸ Subgroup.center G)) (Qbar : Sylow q (G ⧸ Subgroup.center G)),
      p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p ∣ Nat.card G ∧ q ∣ Nat.card G ∧
      (∀ r : ℕ, r.Prime → r ∣ Nat.card G → r = p ∨ r = q) ∧
      (Pbar : Subgroup (G ⧸ Subgroup.center G)).Normal ∧
      (Pbar : Subgroup (G ⧸ Subgroup.center G)) ≠ ⊥ ∧
      IsMulCommutative ↥(Pbar : Subgroup (G ⧸ Subgroup.center G)) ∧
      (∀ u ∈ (Pbar : Subgroup (G ⧸ Subgroup.center G)), u ^ p = 1) ∧
      Nat.card Qbar = q ∧
      Nat.card (G ⧸ Subgroup.center G) = Nat.card Pbar * q := by
  obtain ⟨p, q, P, Q, hp_p, hq_p, hpq, hP_norm, hP_ne, -, hQ_ne,
    -, hsup, hcardG, -, -, -, -⟩ := hG.exists_sylow_structure
  let hp : Fact p.Prime := ⟨hp_p⟩
  let hq : Fact q.Prime := ⟨hq_p⟩
  obtain ⟨-, hQ_idx⟩ := hG.center_eq_map_frattini_sup_inf_center hpq P hP_ne Q hQ_ne
  obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
  obtain ⟨b, hb⟩ := Q.isPGroup.exists_card_eq
  have ha_ne0 : a ≠ 0 := fun h0 ↦ hP_ne (Subgroup.card_eq_one.mp (by rw [ha, h0, pow_zero]))
  have hb_ne0 : b ≠ 0 := fun h0 ↦ hQ_ne (Subgroup.card_eq_one.mp (by rw [hb, h0, pow_zero]))
  have hp_dvd : p ∣ Nat.card G :=
    (dvd_pow_self p ha_ne0).trans (ha ▸ Subgroup.card_subgroup_dvd_card (P : Subgroup G))
  have hq_dvd : q ∣ Nat.card G :=
    (dvd_pow_self q hb_ne0).trans (hb ▸ Subgroup.card_subgroup_dvd_card (Q : Subgroup G))
  have hprime_or : ∀ r : ℕ, r.Prime → r ∣ Nat.card G → r = p ∨ r = q := fun r hr hd ↦ by
    rw [hcardG, ha, hb] at hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp_p).mp (hr.dvd_of_dvd_pow h1))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq_p).mp (hr.dvd_of_dvd_pow h2))
  let Z := Subgroup.center G
  let π := QuotientGroup.mk' Z
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective Z
  let P₁ : Subgroup (G ⧸ Z) := (P : Subgroup G).map π
  let Q₁ : Subgroup (G ⧸ Z) := (Q : Subgroup G).map π
  have hP₁_norm : P₁.Normal := Subgroup.Normal.map hP_norm π hπ_surj
  have hsup₁ : P₁ ⊔ Q₁ = ⊤ := by
    rw [← Subgroup.map_sup, hsup, Subgroup.map_top_of_surjective π hπ_surj]
  let φP : ↥(P : Subgroup G) →* ↥P₁ :=
    (π.comp (P : Subgroup G).subtype).codRestrict P₁ fun u ↦ ⟨u.1, u.2, rfl⟩
  have hφP_surj : Function.Surjective φP := fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  have hφP_ker : φP.ker = frattini ↥(P : Subgroup G) := by
    ext u
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (u.1 : G ⧸ Z) = 1 ↔ u ∈ frattini ↥(P : Subgroup G)
    rw [QuotientGroup.eq_one_iff]
    have hPZ := hG.inf_center_eq_map_frattini P hP_ne
    refine ⟨fun huZ ↦ ?_, fun huF ↦ ?_⟩
    · have hu_inf : u.1 ∈ (P : Subgroup G) ⊓ Z := ⟨u.2, huZ⟩
      obtain ⟨w, hw, hwu⟩ := Subgroup.mem_map.mp (hPZ ▸ hu_inf)
      have hwu' : w = u := (P : Subgroup G).subtype_injective hwu
      exact hwu' ▸ hw
    · have hmem : u.1 ∈ (frattini ↥(P : Subgroup G)).map (P : Subgroup G).subtype := ⟨u, huF, rfl⟩
      exact (hPZ ▸ hmem).2
  let eP₁ : (↥(P : Subgroup G) ⧸ frattini ↥(P : Subgroup G)) ≃* ↥P₁ :=
    (QuotientGroup.quotientMulEquivOfEq hφP_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φP hφP_surj)
  have : IsMulCommutative (↥(P : Subgroup G) ⧸ frattini ↥(P : Subgroup G)) :=
    P.isPGroup.isMulCommutative_quotient_frattini
  have hP₁_comm : IsMulCommutative ↥P₁ := ⟨⟨fun u v ↦ by
    obtain ⟨u₀, rfl⟩ := eP₁.surjective u
    obtain ⟨v₀, rfl⟩ := eP₁.surjective v
    rw [← map_mul, mul_comm' u₀ v₀, map_mul]⟩⟩
  have hP₁_pow : ∀ u ∈ P₁, u ^ p = 1 := fun u hu ↦ by
    obtain ⟨v, hv⟩ := eP₁.surjective ⟨u, hu⟩
    have hup : (⟨u, hu⟩ : ↥P₁) ^ p = 1 := by
      rw [← hv, ← map_pow, P.isPGroup.quotient_frattini_pow_eq_one v, map_one]
    exact congrArg Subtype.val hup
  have hP₁_p : IsPGroup p ↥P₁ := P.isPGroup.of_surjective φP hφP_surj
  have hP₁_ne_bot : P₁ ≠ ⊥ := fun hbot ↦ by
    have : Nontrivial ↥(P : Subgroup G) := (Subgroup.nontrivial_iff_ne_bot _).mpr hP_ne
    have htop_ne : (⊤ : Subgroup ↥(P : Subgroup G)) ≠ ⊥ := fun h ↦ by
      obtain ⟨x, hx1⟩ := exists_ne (1 : ↥(P : Subgroup G))
      exact hx1 (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top x))
    obtain ⟨M₀, hM₀, -⟩ :=
      (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup ↥(P : Subgroup G))).resolve_left
        htop_ne.symm
    refine (lt_of_le_of_lt (frattini_le_coatom hM₀) hM₀.lt_top).ne ?_
    rw [eq_top_iff, ← hφP_ker]
    exact fun u _ ↦
      MonoidHom.mem_ker.mpr (Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ ⟨u.1, u.2, rfl⟩)))
  let φQ : ↥(Q : Subgroup G) →* ↥Q₁ :=
    (π.comp (Q : Subgroup G).subtype).codRestrict Q₁ fun u ↦ ⟨u.1, u.2, rfl⟩
  have hφQ_surj : Function.Surjective φQ := fun ⟨_, ⟨y, hy, rfl⟩⟩ ↦ ⟨⟨y, hy⟩, rfl⟩
  have hcard_kerQ : Nat.card φQ.ker = Nat.card ↥((Q : Subgroup G) ⊓ Z) := by
    have hmap : φQ.ker.map (Q : Subgroup G).subtype = (Q : Subgroup G) ⊓ Z := by
      ext w
      refine ⟨?_, fun ⟨hwQ, hwZ⟩ ↦
        ⟨⟨w, hwQ⟩, MonoidHom.mem_ker.mpr (Subtype.ext ((QuotientGroup.eq_one_iff w).mpr hwZ)), rfl⟩⟩
      rintro ⟨u, hu, rfl⟩
      exact ⟨u.2, (QuotientGroup.eq_one_iff u.1).mp
        (congrArg Subtype.val (MonoidHom.mem_ker.mp hu))⟩
    rw [← hmap]; exact (Subgroup.card_map_of_injective (Q : Subgroup G).subtype_injective).symm
  have hcard_Q₁ : Nat.card Q₁ = q := by
    have hmul_ker := Subgroup.card_eq_card_quotient_mul_card_subgroup φQ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φQ hφQ_surj).toEquiv,
      hcard_kerQ, ← hQ_idx, mul_comm _ q] at hmul_ker
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul_ker).symm
  have hQ₁_q : IsPGroup q ↥Q₁ := IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, hcard_Q₁]⟩
  obtain ⟨d, hd⟩ := hP₁_p.exists_card_eq
  have hcop_P₁Q₁ : (Nat.card P₁).Coprime (Nat.card Q₁) := by
    rw [hd, hcard_Q₁]
    exact (hp.out.coprime_iff_not_dvd.mpr fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)).pow_left d
  have hinf₁ : P₁ ⊓ Q₁ = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxP, hxQ⟩
    have hd1 : orderOf x ∣ Nat.card P₁ :=
      Subgroup.orderOf_mk x hxP ▸ orderOf_dvd_natCard (⟨x, hxP⟩ : ↥P₁)
    have hd2 : orderOf x ∣ Nat.card Q₁ :=
      Subgroup.orderOf_mk x hxQ ▸ orderOf_dvd_natCard (⟨x, hxQ⟩ : ↥Q₁)
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes hcop_P₁Q₁ hd1 hd2))
  have hcomp₁ : P₁.IsComplement' Q₁ :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hinf₁)
      (by rw [← Subgroup.normal_mul, hsup₁, Subgroup.coe_top])
  have hcard_GZ : Nat.card (G ⧸ Z) = Nat.card P₁ * q := by
    rw [← hcard_Q₁, ← hcomp₁.index_eq_card, mul_comm, Q₁.card_mul_index]
  have hp_not_P₁idx : ¬ p ∣ P₁.index := by
    rw [hcomp₁.symm.index_eq_card, hcard_Q₁]
    exact fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have hq_not_Q₁idx : ¬ q ∣ Q₁.index := by
    rw [hcomp₁.index_eq_card, hd]
    exact fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp
      (hq.out.dvd_of_dvd_pow h)).symm
  exact ⟨p, q, hP₁_p.toSylow hp_not_P₁idx, hQ₁_q.toSylow hq_not_Q₁idx,
    hp_p, hq_p, hpq, hp_dvd, hq_dvd, hprime_or, hP₁_norm, hP₁_ne_bot, hP₁_comm, hP₁_pow,
    hcard_Q₁, hcard_GZ⟩

/-- In the central quotient `G ⧸ Subgroup.center G` of a finite Schmidt group `G` with distinct
prime divisors `p ≠ q` of `Nat.card G`, no element has order divisible by `p * q`. -/
theorem Group.IsSchmidtGroup.not_mul_dvd_orderOf_quotient_center {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : p ∣ Nat.card G) (hq : q ∣ Nat.card G) (x : G ⧸ Subgroup.center G) :
    ¬ p * q ∣ orderOf x := by
  obtain ⟨p₀, q₀, Pbar, _, hp₀_p, hq₀_p, hpq₀, -, -, hprime_or,
    hPbar_norm, hPbar_ne, hPbar_comm, hPbar_pow, _, hcard_GZ⟩ :=
    quotient_center_sylow_data hG
  let hp₀ : Fact p₀.Prime := ⟨hp₀_p⟩
  let hq₀ : Fact q₀.Prime := ⟨hq₀_p⟩
  obtain ⟨d, hd⟩ := Pbar.isPGroup.exists_card_eq
  have hmul_eq : p * q = p₀ * q₀ := by
    rcases hprime_or p Fact.out hp with hp1 | hp2 <;>
      rcases hprime_or q Fact.out hq with hq1 | hq2
    · exact (hpq (hp1.trans hq1.symm)).elim
    · rw [hp1, hq2]
    · rw [hp2, hq1, mul_comm]
    · exact (hpq (hp2.trans hq2.symm)).elim
  rw [hmul_eq]
  intro hdvd
  let GZ := G ⧸ Subgroup.center G
  have hGZ : Group.IsSchmidtGroup GZ := hG.quotient_center
  let m := orderOf x
  have hm_pos : 0 < m := orderOf_pos x
  have hp₀_m : p₀ ∣ m := (dvd_mul_right p₀ q₀).trans hdvd
  have hq₀_m : q₀ ∣ m := (dvd_mul_left q₀ p₀).trans hdvd
  let a : GZ := x ^ (m / p₀)
  let b : GZ := x ^ (m / q₀)
  have hord_a : orderOf a = p₀ := by
    rw [orderOf_pow' x (Nat.div_ne_zero_iff.mpr ⟨hp₀.out.ne_zero, Nat.le_of_dvd hm_pos hp₀_m⟩),
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp₀_m), Nat.div_div_self hp₀_m hm_pos.ne']
  have hord_b : orderOf b = q₀ := by
    rw [orderOf_pow' x (Nat.div_ne_zero_iff.mpr ⟨hq₀.out.ne_zero, Nat.le_of_dvd hm_pos hq₀_m⟩),
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq₀_m), Nat.div_div_self hq₀_m hm_pos.ne']
  have hcomm_ab : Commute a b := (Commute.refl x).pow_pow _ _
  have ha_mem_Pbar : a ∈ (Pbar : Subgroup GZ) := by
    let πP := QuotientGroup.mk' (Pbar : Subgroup GZ)
    have hcard_quot : Nat.card (GZ ⧸ (Pbar : Subgroup GZ)) = q₀ := by
      have hm_idx := (Pbar : Subgroup GZ).card_mul_index
      rw [hcard_GZ] at hm_idx
      rw [← (Pbar : Subgroup GZ).index_eq_card]
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hm_idx
    have hcop₀ : p₀.Coprime q₀ :=
      hp₀.out.coprime_iff_not_dvd.mpr fun h ↦
        hpq₀ ((Nat.prime_dvd_prime_iff_eq hp₀.out hq₀.out).mp h)
    have hd1 : orderOf (πP a) ∣ p₀ := (orderOf_map_dvd πP a).trans hord_a.dvd
    have hd2 : orderOf (πP a) ∣ q₀ := (orderOf_dvd_natCard (πP a)).trans hcard_quot.dvd
    have h1 : πP a = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop₀ hd1 hd2)
    exact (QuotientGroup.eq_one_iff a).mp h1
  have ha_ne1 : a ≠ 1 := fun h1 ↦ hp₀.out.ne_one ((h1 ▸ hord_a).symm.trans orderOf_one)
  let B₀ : Subgroup GZ := Subgroup.zpowers b
  have hcard_B₀ : Nat.card B₀ = q₀ := (Nat.card_zpowers b).trans hord_b
  have hB₀_q : IsPGroup q₀ B₀ := IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, hcard_B₀]⟩
  have hq₀_not_B₀idx : ¬ q₀ ∣ B₀.index := by
    have hm_B := B₀.card_mul_index
    rw [hcard_B₀, hcard_GZ, hd, mul_comm (p₀ ^ d) q₀] at hm_B
    rw [Nat.eq_of_mul_eq_mul_left hq₀.out.pos hm_B]
    exact fun h ↦ hpq₀ ((Nat.prime_dvd_prime_iff_eq hq₀.out hp₀.out).mp
      (hq₀.out.dvd_of_dvd_pow h)).symm
  let B : Sylow q₀ GZ := hB₀_q.toSylow hq₀_not_B₀idx
  have hB_ne : (B : Subgroup GZ) ≠ ⊥ := fun hb_bot ↦
    hq₀.out.ne_one (hcard_B₀.symm.trans (Subgroup.card_eq_one.mpr hb_bot))
  have hfrat_Pbar : frattini ↥(Pbar : Subgroup GZ) = ⊥ :=
    Pbar.isPGroup.frattini_eq_bot_iff.mpr ⟨hPbar_comm, fun u ↦ Subtype.ext (hPbar_pow u.1 u.2)⟩
  have hinf_B := hGZ.inf_centralizer_eq_map_frattini hpq₀ Pbar hPbar_ne B hB_ne
  rw [hfrat_Pbar, Subgroup.map_bot] at hinf_B
  have ha_cent_B : a ∈ Subgroup.centralizer (B : Set GZ) :=
    Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      exact (hcomm_ab.zpow_right k).symm.eq
  have ha_inf : a ∈ (Pbar : Subgroup GZ) ⊓ Subgroup.centralizer (B : Set GZ) :=
    ⟨ha_mem_Pbar, ha_cent_B⟩
  exact ha_ne1 (Subgroup.mem_bot.mp (hinf_B ▸ ha_inf))

/-- In the central quotient `G ⧸ Subgroup.center G` of a finite Schmidt group `G` with distinct
prime divisors `p ≠ q` of `Nat.card G`, no element has order `p * q`. -/
theorem Group.IsSchmidtGroup.orderOf_quotient_center_ne_mul {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : p ∣ Nat.card G) (hq : q ∣ Nat.card G) (x : G ⧸ Subgroup.center G) :
    orderOf x ≠ p * q :=
  fun heq ↦ hG.not_mul_dvd_orderOf_quotient_center hpq hp hq x (heq ▸ dvd_rfl)

/-- **Golfand's Central-Quotient Exponent Theorem (1948)**: if `G` is a finite Schmidt group and
`p ≠ q` are distinct prime divisors of `Nat.card G`, then
`Monoid.exponent (G ⧸ Subgroup.center G) = p * q`. -/
theorem Group.IsSchmidtGroup.exponent_quotient_center {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : p ∣ Nat.card G) (hq : q ∣ Nat.card G) :
    Monoid.exponent (G ⧸ Subgroup.center G) = p * q := by
  obtain ⟨p₀, q₀, Pbar, Qbar, hp₀_p, hq₀_p, hpq₀, hp₀_dvd, hq₀_dvd, hprime_or,
    hPbar_norm, hPbar_ne, -, hPbar_pow, hcard_Qbar, hcard_GZ⟩ :=
    quotient_center_sylow_data hG
  let hp₀ : Fact p₀.Prime := ⟨hp₀_p⟩
  let hq₀ : Fact q₀.Prime := ⟨hq₀_p⟩
  have hmul_eq : p * q = p₀ * q₀ := by
    rcases hprime_or p Fact.out hp with hp1 | hp2 <;>
      rcases hprime_or q Fact.out hq with hq1 | hq2
    · exact (hpq (hp1.trans hq1.symm)).elim
    · rw [hp1, hq2]
    · rw [hp2, hq1, mul_comm]
    · exact (hpq (hp2.trans hq2.symm)).elim
  rw [hmul_eq]
  let GZ := G ⧸ Subgroup.center G
  obtain ⟨d, hd⟩ := Pbar.isPGroup.exists_card_eq
  have hcop₀ : p₀.Coprime q₀ :=
    hp₀.out.coprime_iff_not_dvd.mpr fun h ↦
      hpq₀ ((Nat.prime_dvd_prime_iff_eq hp₀.out hq₀.out).mp h)
  apply Nat.dvd_antisymm
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ ?_
    have hd_card : orderOf x ∣ p₀ ^ d * q₀ := by rw [← hd, ← hcard_GZ]; exact orderOf_dvd_natCard x
    by_cases hq₀_ord : q₀ ∣ orderOf x
    · have hnot_p₀ : ¬ p₀ ∣ orderOf x := fun hp₀_ord ↦
        hG.not_mul_dvd_orderOf_quotient_center hpq₀ hp₀_dvd hq₀_dvd x
          (hcop₀.mul_dvd_of_dvd_of_dvd hp₀_ord hq₀_ord)
      have hd_q₀ : orderOf x ∣ q₀ :=
        (((hp₀.out.coprime_iff_not_dvd.mpr hnot_p₀).pow_left d).symm).dvd_of_dvd_mul_left hd_card
      have hxq : x ^ q₀ = 1 := pow_eq_one_iff_modEq.mpr (Nat.modEq_zero_iff_dvd.mpr hd_q₀)
      rw [mul_comm p₀ q₀, pow_mul, hxq, one_pow]
    · have hd_pd : orderOf x ∣ p₀ ^ d :=
        ((hq₀.out.coprime_iff_not_dvd.mpr hq₀_ord).symm).dvd_of_dvd_mul_right hd_card
      let πP := QuotientGroup.mk' (Pbar : Subgroup GZ)
      have hcard_quot : Nat.card (GZ ⧸ (Pbar : Subgroup GZ)) = q₀ := by
        have hm_idx := (Pbar : Subgroup GZ).card_mul_index
        rw [hcard_GZ] at hm_idx
        rw [← (Pbar : Subgroup GZ).index_eq_card]
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hm_idx
      have hd2 : orderOf (πP x) ∣ q₀ := (orderOf_dvd_natCard (πP x)).trans hcard_quot.dvd
      have h1 : πP x = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcop₀.pow_left d)
        ((orderOf_map_dvd πP x).trans hd_pd) hd2)
      rw [pow_mul, hPbar_pow x ((QuotientGroup.eq_one_iff x).mp h1), one_pow]
  · have hd_ne0 : d ≠ 0 := fun h0 ↦
      hPbar_ne (Subgroup.card_eq_one.mp (by rw [hd, h0, pow_zero]))
    obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card' (G := ↥(Pbar : Subgroup GZ)) p₀
      (hd ▸ dvd_pow_self p₀ hd_ne0)
    obtain ⟨v, hv_ord⟩ := exists_prime_orderOf_dvd_card' (G := ↥(Qbar : Subgroup GZ)) q₀
      hcard_Qbar.symm.dvd
    have hp₀_exp : p₀ ∣ Monoid.exponent GZ := by
      have ho : orderOf (u : GZ) = p₀ :=
        (orderOf_injective (Pbar : Subgroup GZ).subtype
          (Pbar : Subgroup GZ).subtype_injective u).trans hu_ord
      exact ho ▸ Monoid.order_dvd_exponent (u : GZ)
    have hq₀_exp : q₀ ∣ Monoid.exponent GZ := by
      have ho : orderOf (v : GZ) = q₀ :=
        (orderOf_injective (Qbar : Subgroup GZ).subtype
          (Qbar : Subgroup GZ).subtype_injective v).trans hv_ord
      exact ho ▸ Monoid.order_dvd_exponent (v : GZ)
    exact hcop₀.mul_dvd_of_dvd_of_dvd hp₀_exp hq₀_exp

/-- No element of the central quotient `G ⧸ Subgroup.center G` of a finite Schmidt group `G` has
order equal to `Monoid.exponent (G ⧸ Subgroup.center G)`. -/
theorem Group.IsSchmidtGroup.orderOf_quotient_center_ne_exponent {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) (x : G ⧸ Subgroup.center G) :
    orderOf x ≠ Monoid.exponent (G ⧸ Subgroup.center G) := by
  obtain ⟨p, q, _, _, hp_p, hq_p, hpq, hp_dvd, hq_dvd, -, -, -, -, -, -, -⟩ :=
    quotient_center_sylow_data hG
  have : Fact p.Prime := ⟨hp_p⟩; have : Fact q.Prime := ⟨hq_p⟩
  rw [hG.exponent_quotient_center hpq hp_dvd hq_dvd]
  exact hG.orderOf_quotient_center_ne_mul hpq hp_dvd hq_dvd x

end CenterAndExponent

/-! ### 3. Explicit Finite Witnesses and Non-Examples -/

section Witnesses

/-- The symmetric group `Equiv.Perm (Fin 3)` ($S_3$, of order `6`) is a finite Schmidt group. -/
theorem Group.isSchmidtGroup_perm_fin_three :
    Group.IsSchmidtGroup (Equiv.Perm (Fin 3)) := by
  refine ⟨fun hnil ↦ ?_, fun H hH ↦ ?_⟩
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hord_σ : orderOf σ = 2 :=
      orderOf_eq_prime (by decide : σ ^ 2 = 1) (by decide : σ ≠ 1)
    have hord_τ : orderOf τ = 3 :=
      orderOf_eq_prime (by decide : τ ^ 3 = 1) (by decide : τ ≠ 1)
    have hcop : (orderOf σ).Coprime (orderOf τ) := by rw [hord_σ, hord_τ]; decide
    exact absurd (Group.IsNilpotent.commute_of_orderOf_coprime hcop).eq (by decide)
  · have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_perm]; simp [Nat.factorial]
    have hmul : Nat.card H * H.index = 6 := H.card_mul_index.trans hcardS3
    have hidx_gt1 : 1 < H.index := by
      have hp := H.index_pos
      have hne1 : H.index ≠ 1 := mt Subgroup.index_eq_one.mp hH.ne
      omega
    have hle3 : Nat.card H ≤ 3 := by nlinarith
    have hpos : 0 < Nat.card H := Nat.card_pos
    interval_cases hcardH : Nat.card H
    · have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp hcardH.le
      infer_instance
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (IsPGroup.iff_card (p := 2) |>.mpr ⟨1, by rw [pow_one, hcardH]⟩).isNilpotent
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact (IsPGroup.iff_card (p := 3) |>.mpr ⟨1, by rw [pow_one, hcardH]⟩).isNilpotent

/-- The alternating group `alternatingGroup (Fin 4)` ($A_4$, of order `12`) is a finite Schmidt
group. -/
theorem Group.isSchmidtGroup_alternatingGroup_fin_four :
    Group.IsSchmidtGroup (alternatingGroup (Fin 4)) := by
  refine ⟨fun hnil ↦ ?_, fun H hH ↦ ?_⟩
  · let s : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let c : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hord_s : orderOf s = 2 :=
      orderOf_eq_prime (by decide : s ^ 2 = 1) (by decide : s ≠ 1)
    have hord_c : orderOf c = 3 :=
      orderOf_eq_prime (by decide : c ^ 3 = 1) (by decide : c ≠ 1)
    have hcop : (orderOf s).Coprime (orderOf c) := by rw [hord_s, hord_c]; decide
    exact absurd (Group.IsNilpotent.commute_of_orderOf_coprime hcop).eq (by decide)
  · have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
      alternatingGroup.card_of_card_eq_four (by simp)
    have hmul : Nat.card H * H.index = 12 := H.card_mul_index.trans hcardA4
    have hidx_gt1 : 1 < H.index := by
      have hp := H.index_pos
      have hne1 : H.index ≠ 1 := mt Subgroup.index_eq_one.mp hH.ne
      omega
    have hle6 : Nat.card H ≤ 6 := by nlinarith
    have hpos : 0 < Nat.card H := Nat.card_pos
    interval_cases hcardH : Nat.card H
    · have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp hcardH.le
      infer_instance
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (IsPGroup.iff_card (p := 2) |>.mpr ⟨1, by rw [pow_one, hcardH]⟩).isNilpotent
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact (IsPGroup.iff_card (p := 3) |>.mpr ⟨1, by rw [pow_one, hcardH]⟩).isNilpotent
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (IsPGroup.iff_card (p := 2) |>.mpr ⟨2, hcardH⟩).isNilpotent
    · omega
    · exfalso
      have hidx2 : H.index = 2 := by omega
      have : H.Normal := Subgroup.normal_of_index_eq_two hidx2
      have hcardQ : Nat.card (alternatingGroup (Fin 4) ⧸ H) = 2 :=
        H.index_eq_card.symm.trans hidx2
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : IsCyclic (alternatingGroup (Fin 4) ⧸ H) := isCyclic_of_prime_card hcardQ
      have hcomm_le : _root_.commutator (alternatingGroup (Fin 4)) ≤ H :=
        Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
      rw [← alternatingGroup.kleinFour_eq_commutator (by simp)] at hcomm_le
      have hV4 : Nat.card ↥(alternatingGroup.kleinFour (Fin 4)) = 4 :=
        alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
      have h4_dvd : 4 ∣ 6 := by
        have hd := Subgroup.card_dvd_of_le hcomm_le
        rwa [hV4, hcardH] at hd
      exact absurd h4_dvd (by decide)

/-- The dihedral group `DihedralGroup 4` (of order `8 = 2 ^ 3`) is nilpotent and therefore not a
Schmidt group. -/
theorem Group.not_isSchmidtGroup_dihedralGroup_four :
    ¬ Group.IsSchmidtGroup (DihedralGroup 4) := by
  intro hG
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]; decide
  exact hG.not_isPGroup (IsPGroup.iff_card.mpr ⟨3, hcard⟩)

/-- The symmetric group `Equiv.Perm (Fin 4)` ($S_4$) is not a Schmidt group because its point
stabilizer at `3 : Fin 4` is a proper non-nilpotent subgroup. -/
theorem Group.not_isSchmidtGroup_perm_fin_four :
    ¬ Group.IsSchmidtGroup (Equiv.Perm (Fin 4)) := by
  intro hG
  let S : Subgroup (Equiv.Perm (Fin 4)) := MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)
  have hlt : S < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hmem : Equiv.swap (0 : Fin 4) 3 ∈ S := htop ▸ Subgroup.mem_top _
    change (Equiv.swap (0 : Fin 4) 3) 3 = 3 at hmem
    exact absurd hmem (by decide)
  have : Group.IsNilpotent S := hG.isNilpotent_of_lt_top hlt
  let s : S := ⟨Equiv.swap 0 1, by decide⟩
  let c : S := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord_s : orderOf s = 2 :=
    orderOf_eq_prime (by decide : s ^ 2 = 1) (by decide : s ≠ 1)
  have hord_c : orderOf c = 3 :=
    orderOf_eq_prime (by decide : c ^ 3 = 1) (by decide : c ≠ 1)
  have hcop : (orderOf s).Coprime (orderOf c) := by rw [hord_s, hord_c]; decide
  exact absurd (Group.IsNilpotent.commute_of_orderOf_coprime hcop).eq (by decide)

end Witnesses

end PaperLib

end
