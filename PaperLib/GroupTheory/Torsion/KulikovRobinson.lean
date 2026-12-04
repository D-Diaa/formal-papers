module

public import PaperLib.GroupTheory.Torsion.DivisibleStructure

import PaperLib.GroupTheory.Torsion.Homocyclic

/-!
# Kulikov–Robinson Direct Summand Theorem for Abelian Groups

Under standard Lean axioms, this module proves the Kulikov–Robinson direct summand theorem: every
additive or multiplicative commutative group that is not torsion-free admits a nontrivial finite
cyclic (`ZMod (p ^ m)` with `m ≥ 1`) or Prüfer quasicyclic (`Rat.PruferGroup p`) direct factor
for some prime `p`, together with a concrete non-vacuity check on `ZMod 4 × ℤ`.

## Main definitions

None (this module establishes direct-summand theorems on existing group and Prüfer-group
carriers).

## Main results

- `PaperLib.AddCommGroup.exists_addEquiv_zmod_or_pruferGroup_prod_of_not_isAddTorsionFree`:
  additive Kulikov–Robinson direct summand theorem.
- `PaperLib.CommGroup.exists_mulEquiv_zmod_or_pruferGroup_prod_of_not_isMulTorsionFree`:
  multiplicative Kulikov–Robinson direct summand theorem.

## References

- L. Fuchs, *Abelian Groups* (2015), Springer International Publishing,
  doi:10.1007/978-3-319-19422-6.
- D. J. S. Robinson, *A Course in the Theory of Groups* (1996), Springer New York,
  doi:10.1007/978-1-4419-8594-1.

## Tags

abelian group, torsion, direct summand, cyclic group, Prüfer group, Kulikov–Robinson theorem
-/

public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

open scoped DirectSum

namespace PaperLib

namespace AddCommGroup

section KulikovRobinson

attribute [local instance] _root_.AddCommGroup.instModuleZModPSocle

private lemma exists_prime_socle_of_not_isAddTorsionFree {A : Type*} [AddCommGroup A]
    (hnot : ¬ IsAddTorsionFree A) :
    ∃ p : ℕ, p.Prime ∧ ∃ b₀ : A, b₀ ≠ 0 ∧ p • b₀ = 0 := by
  have hex : ∃ a : A, a ≠ 0 ∧ IsOfFinAddOrder a := by
    by_contra hall
    push Not at hall
    have htf : IsAddTorsionFree A :=
      { eq_of_nsmul_eq_nsmul_of_addCommute := fun {n} hn {x y} _ hxy ↦ by
          have hsub : n • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
          have hfin : IsOfFinAddOrder (x - y) :=
            isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hsub⟩
          by_contra hne
          exact hall (x - y) (sub_ne_zero.mpr hne) hfin }
    exact hnot htf
  obtain ⟨a, ha0, hfin⟩ := hex
  have hord_gt1 : 1 < addOrderOf a :=
    Nat.lt_of_le_of_ne hfin.addOrderOf_pos
      (fun h1 ↦ ha0 (by simpa [← h1] using addOrderOf_nsmul_eq_zero a))
  let p := (addOrderOf a).minFac
  have hp : p.Prime := Nat.minFac_prime hord_gt1.ne'
  have hp_dvd : p ∣ addOrderOf a := Nat.minFac_dvd (addOrderOf a)
  let b₀ := (addOrderOf a / p) • a
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    have hlt : addOrderOf a / p < addOrderOf a := Nat.div_lt_self hfin.addOrderOf_pos hp.one_lt
    have hpos : 0 < addOrderOf a / p :=
      Nat.div_pos (Nat.le_of_dvd hfin.addOrderOf_pos hp_dvd) hp.pos
    exact Nat.not_le_of_lt hlt (Nat.le_of_dvd hpos hdvd)
  have hb₀_p : p • b₀ = 0 := by
    dsimp [b₀]
    rw [← mul_nsmul, Nat.div_mul_cancel hp_dvd, addOrderOf_nsmul_eq_zero]
  exact ⟨p, hp, b₀, hb₀_ne, hb₀_p⟩

private lemma exists_pruferGroup_prod_of_pDivisible_primaryComponent.{u}
    {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime) {b₀ : A} (hb₀_ne : b₀ ≠ 0)
    (hb₀_p : p • b₀ = 0)
    (hdiv_Tp : ∀ x : _root_.AddCommGroup.primaryComponent A p,
      ∃ y : _root_.AddCommGroup.primaryComponent A p, p • y = x) :
    ∃ (B : Type u) (_ : AddCommGroup B), Nonempty (A ≃+ _root_.Rat.PruferGroup p × B) := by
  classical
  let Tp := _root_.AddCommGroup.primaryComponent A p
  have hb₀_Tp : b₀ ∈ Tp := ⟨1, by simpa using hb₀_p⟩
  obtain ⟨u_Tp, hu_Tp, hu1_Tp⟩ := _root_.AddCommGroup.exists_isPDivisibleTower hdiv_Tp
    (b₀ := (⟨b₀, hb₀_Tp⟩ : Tp)) (Subtype.ext hb₀_p)
  let u : ℕ → A := fun k ↦ (u_Tp k).1
  have hu : _root_.AddCommGroup.IsPDivisibleTower p u :=
    ⟨congrArg Subtype.val hu_Tp.1, fun k ↦ congrArg Subtype.val (hu_Tp.2 k)⟩
  have hu1 : u 1 = b₀ := congrArg Subtype.val hu1_Tp
  let φ : _root_.Rat.PruferGroup p →+ A := _root_.Rat.pruferTowerHom hp hu
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hz0
    obtain ⟨r, hr⟩ := _root_.Rat.PruferGroup.exists_pow_smul_eq_zero hp z
    have hex_soc : ∃ s : ℕ, (p ^ s) • z ≠ 0 ∧ p • ((p ^ s) • z) = 0 := by
      suffices ∀ t : ℕ, (p ^ t) • z = 0 → ∃ s : ℕ, (p ^ s) • z ≠ 0 ∧ p • ((p ^ s) • z) = 0 from
        this r hr
      intro t; induction t with
      | zero => intro h0; simp [hz0] at h0
      | succ t ih =>
        intro hsucc
        by_cases hpt : (p ^ t) • z = 0
        · exact ih hpt
        · exact ⟨t, hpt, by rwa [← mul_nsmul, ← pow_succ]⟩
    obtain ⟨s, hzs_ne, hzs_p⟩ := hex_soc
    let w := (p ^ s) • z
    have hw_ker : φ w = 0 := by dsimp [w]; rw [map_nsmul, hz, smul_zero]
    obtain ⟨⟨q, hq⟩, hw_mk⟩ := _root_.Rat.pruferQuotientMk_surjective p w
    change p • w = 0 at hzs_p
    rw [← hw_mk, ← map_nsmul, _root_.Rat.pruferQuotientMk_eq_zero_iff,
      _root_.Rat.mem_intSubgroupInInvPrimes, _root_.AddSubgroup.mem_zmultiples_iff] at hzs_p
    obtain ⟨n, hn⟩ := hzs_p
    rw [zsmul_one, AddSubmonoidClass.coe_nsmul, Subtype.coe_mk, nsmul_eq_mul] at hn
    have hpq0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hqn : q = (n : ℚ) / (p : ℚ) ^ 1 := by
      rw [pow_one, eq_div_iff hpq0, mul_comm]
      exact hn.symm
    have hφw : φ w = n • b₀ := by
      rw [← hw_mk, _root_.Rat.pruferTowerHom_def hp hu _ hqn, hu1]
    rw [hw_ker] at hφw
    have hp_dvd_n : (p : ℤ) ∣ n := by
      have hord_b₀ : addOrderOf b₀ = p :=
        (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero hb₀_p)).resolve_left
          (fun h1 ↦ hb₀_ne (by simpa [h1] using addOrderOf_nsmul_eq_zero b₀))
      rw [← hord_b₀]
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hφw.symm
    obtain ⟨k, rfl⟩ := hp_dvd_n
    apply hzs_ne
    change w = 0
    rw [← hw_mk, _root_.Rat.pruferQuotientMk_eq_zero_iff,
      _root_.Rat.mem_intSubgroupInInvPrimes, _root_.AddSubgroup.mem_zmultiples_iff]
    refine ⟨k, ?_⟩
    rw [zsmul_one, Subtype.coe_mk, hqn, pow_one, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ hpq0]
  let H : _root_.AddSubgroup A := φ.range
  let eH : _root_.Rat.PruferGroup p ≃+ H :=
    AddEquiv.ofBijective φ.rangeRestrict ⟨fun x y h ↦ hφ_inj (congrArg Subtype.val h),
      φ.rangeRestrict_surjective⟩
  have hdiv_P : _root_.PaperLib.AddCommGroup.IsDivisible (_root_.Rat.PruferGroup p) := by
    let _ : Fact p.Prime := ⟨hp⟩
    infer_instance
  let _ : _root_.PaperLib.AddCommGroup.IsDivisible H :=
    { exists_nsmul_eq := fun x n hn ↦ by
        obtain ⟨y, hy⟩ := @_root_.PaperLib.AddCommGroup.IsDivisible.exists_nsmul_eq _ _ hdiv_P
          (eH.symm x) n hn
        exact ⟨eH y, by rw [← map_nsmul, hy, eH.apply_symm_apply]⟩ }
  let eSplit : A ≃+ H × (A ⧸ H) := _root_.AddSubgroup.divisibleProdQuotientEquiv H
  let eFinal : A ≃+ _root_.Rat.PruferGroup p × (A ⧸ H) :=
    eSplit.trans (AddEquiv.prodCongr eH.symm (AddEquiv.refl (A ⧸ H)))
  exact ⟨A ⧸ H, inferInstance, ⟨eFinal⟩⟩

private lemma exists_bounded_height_socle {A : Type*} [AddCommGroup A] {p : ℕ}
    (hnot_div : ¬ ∀ x : _root_.AddCommGroup.primaryComponent A p,
      ∃ y : _root_.AddCommGroup.primaryComponent A p, p • y = x) :
    ∃ (k : ℕ) (x c : A), p • x = 0 ∧ (p ^ k) • c = x ∧ ∀ a : A, (p ^ (k + 1)) • a ≠ x := by
  classical
  let Tp := _root_.AddCommGroup.primaryComponent A p
  push Not at hnot_div
  have hex_r : ∃ r : ℕ, ∃ z : Tp, (∀ y : Tp, p • y ≠ z) ∧ (p ^ r) • z = 0 := by
    obtain ⟨z, hz⟩ := hnot_div
    obtain ⟨r, hr⟩ := z.2
    exact ⟨r, z, hz, Subtype.ext hr⟩
  let r := Nat.find hex_r
  obtain ⟨z, hz_ndiv, hzr⟩ := Nat.find_spec hex_r
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    change (p ^ r) • z = 0 at hzr
    rw [hr_eq, pow_zero, one_smul] at hzr
    exact hz_ndiv 0 (by simp [hzr])
  let x : Tp := (p ^ (r - 1)) • z
  have hx_p : p • (x : A) = 0 := by
    have : p • x = 0 := by
      dsimp [x]
      rw [← mul_nsmul, ← pow_succ, show r - 1 + 1 = r by omega, hzr]
    exact congrArg Subtype.val this
  have hx_not_pr : ∀ a : A, (p ^ r) • a ≠ (x : A) := by
    intro a ha
    have ha_Tp : a ∈ Tp := ⟨r + 1, by rw [pow_succ', mul_nsmul', ha, hx_p]⟩
    let w : Tp := ⟨a, ha_Tp⟩
    let z' : Tp := z - p • w
    have hz'_ndiv : ∀ y : Tp, p • y ≠ z' := by
      intro y hy
      apply hz_ndiv (y + w)
      rw [smul_add, hy, sub_add_cancel]
    have hz'_pow : (p ^ (r - 1)) • z' = 0 := by
      dsimp [z']
      rw [smul_sub, ← mul_nsmul, ← pow_succ', show r - 1 + 1 = r by omega]
      ext
      change (x : A) - (p ^ r) • a = 0
      rw [ha, sub_self]
    exact Nat.find_min hex_r (by omega : r - 1 < r) ⟨z', hz'_ndiv, hz'_pow⟩
  let K : Set ℕ := {k : ℕ | k < r ∧ ∃ c : A, (p ^ k) • c = (x : A)}
  have hK_ne : K.Nonempty := ⟨0, hr_pos, x.1, by simp⟩
  have hK_bdd : BddAbove K := ⟨r, fun k hk ↦ le_of_lt hk.1⟩
  let k := sSup K
  obtain ⟨hk_lt, c, hc_eq⟩ := Nat.sSup_mem hK_ne hK_bdd
  refine ⟨k, x.1, c, hx_p, hc_eq, fun a ha ↦ ?_⟩
  by_cases hmr : k + 1 = r
  · exact hx_not_pr a (hmr ▸ ha)
  · have hm_lt : k + 1 < r := by omega
    have hm_le : k + 1 ≤ k := le_csSup hK_bdd ⟨hm_lt, a, ha⟩
    omega

private lemma exists_zmod_pow_prod_of_bounded_height_socle.{u} {A : Type u} [AddCommGroup A]
    {p k : ℕ} (hp : p.Prime) {x c : A} (hx_p : p • x = 0) (hc_eq : (p ^ k) • c = x)
    (hx_not_pm : ∀ a : A, (p ^ (k + 1)) • a ≠ x) :
    ∃ (m : ℕ) (B : Type u) (_ : AddCommGroup B), 1 ≤ m ∧ Nonempty (A ≃+ ZMod (p ^ m) × B) := by
  classical
  let m := k + 1
  have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
  let N : _root_.AddSubgroup A :=
    { carrier := {y : A | ∃ a : A, (p ^ m) • a = y}
      zero_mem' := ⟨0, smul_zero _⟩
      add_mem' := fun ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦ ⟨a₁ + a₂, by rw [smul_add, ha₁, ha₂]⟩
      neg_mem' := fun ⟨a₁, ha₁⟩ ↦ ⟨-a₁, by rw [smul_neg, ha₁]⟩ }
  let Q := A ⧸ N
  have hQ_bound : ∀ q : Q, (p ^ m) • q = 0 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨a, rfl⟩
  let xbar : Q := QuotientAddGroup.mk x
  have hxbar_ne : xbar ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff x).mp h0
    exact hx_not_pm a ha
  have hxbar_p : p • xbar = 0 := by
    dsimp [xbar]
    rw [← QuotientAddGroup.mk_nsmul, hx_p, QuotientAddGroup.mk_zero]
  let cbar : Q := QuotientAddGroup.mk c
  have hcbar_lift : (p ^ (m - 1)) • cbar = xbar := by
    dsimp only [cbar, xbar, m]
    rw [Nat.add_sub_cancel, ← QuotientAddGroup.mk_nsmul, hc_eq]
  have : NeZero p := ⟨hp.ne_zero⟩
  let bQ : Unit → _root_.AddCommGroup.pSocle Q p := fun _ ↦ ⟨xbar, hxbar_p⟩
  have hbQ_li : LinearIndependent (ZMod p) bQ := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    cases i
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hf
    have hval : (f ()).val • xbar = 0 := by
      simpa [_root_.AddCommGroup.coe_zmod_smul_pSocle, bQ] using congrArg Subtype.val hf
    have hord : addOrderOf xbar = p :=
      (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero hxbar_p)).resolve_left
        fun h1 ↦ hxbar_ne (by simpa [h1] using addOrderOf_nsmul_eq_zero xbar)
    have hdvd : p ∣ (f ()).val := by
      have hd := addOrderOf_dvd_of_nsmul_eq_zero hval; rwa [hord] at hd
    have h0 : (f ()).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (f ()))
    exact ZMod.val_injective p (by simpa using h0)
  obtain ⟨πQ, hπQ⟩ := _root_.AddCommGroup.exists_retraction_modularEvalHom_of_linearIndependent
    hp hQ_bound hbQ_li (g := fun _ ↦ cbar) (fun _ ↦ hcbar_lift)
  have hcm : (p ^ m) • c = 0 := by
    dsimp [m]; rw [pow_succ', mul_nsmul', hc_eq, hx_p]
  let Φ : ZMod (p ^ m) →+ A :=
    ZMod.lift (p ^ m) ⟨zmultiplesHom A c, (zmultiplesHom_apply A c (p ^ m : ℤ)).trans
      ((natCast_zsmul c (p ^ m)).trans hcm)⟩
  let evalUnit : (⨁ _ : Unit, ZMod (p ^ m)) →+ ZMod (p ^ m) :=
    { toFun := fun f ↦ f ()
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let π : A →+ ZMod (p ^ m) :=
    evalUnit.comp (πQ.comp (QuotientAddGroup.mk' N))
  have hΦ1 : Φ 1 = c := by
    have h1 : (1 : ZMod (p ^ m)) = ((1 : ℤ) : ZMod (p ^ m)) := by simp
    dsimp [Φ]; rw [h1, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]
  have hπc : π c = 1 := by
    have heval : cbar = _root_.AddCommGroup.modularEvalHom hQ_bound (fun _ : Unit ↦ cbar)
        (DirectSum.of (fun _ : Unit ↦ ZMod (p ^ m)) () 1) := by
      rw [_root_.AddCommGroup.modularEvalHom_eq_toAddMonoid, DirectSum.toAddMonoid_of,
        _root_.AddCommGroup.zmodEvalHom_one]
    change (πQ cbar) () = 1
    rw [heval, hπQ]; simp
  have hπΦ : ∀ t : ZMod (p ^ m), π (Φ t) = t := by
    intro t
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective t
    have hn1 : (n : ZMod (p ^ m)) = n • (1 : ZMod (p ^ m)) := by simp
    rw [hn1, map_zsmul, map_zsmul, hΦ1, hπc]
  let eSplit : A ≃+ ZMod (p ^ m) × π.ker :=
    { toFun := fun a ↦ (π a, ⟨a - Φ (π a), by rw [AddMonoidHom.mem_ker, map_sub, hπΦ, sub_self]⟩)
      invFun := fun q ↦ Φ q.1 + q.2.1
      left_inv := fun a ↦ add_sub_cancel (Φ (π a)) a
      right_inv := fun q ↦ Prod.ext
        (by dsimp only; rw [map_add, hπΦ, q.2.2, add_zero])
        (Subtype.ext (by dsimp only; rw [map_add, hπΦ, q.2.2, add_zero, add_sub_cancel_left]))
      map_add' := fun a b ↦ Prod.ext (map_add π a b) (Subtype.ext (by simp [map_add]; abel)) }
  exact ⟨m, π.ker, inferInstance, hm_pos, ⟨eSplit⟩⟩

/-- **Kulikov–Robinson Direct Summand Theorem**: every additive commutative group `A` that is not
torsion-free splits as `A ≃+ ZMod (p ^ m) × B` (`m ≥ 1`) or `A ≃+ Rat.PruferGroup p × B` for some
prime `p` and additive commutative group `B`. -/
theorem exists_addEquiv_zmod_or_pruferGroup_prod_of_not_isAddTorsionFree.{u}
    {A : Type u} [AddCommGroup A] (hnot : ¬ IsAddTorsionFree A) :
    ∃ p : ℕ, p.Prime ∧
      ((∃ (m : ℕ) (B : Type u) (_ : AddCommGroup B), 1 ≤ m ∧ Nonempty (A ≃+ ZMod (p ^ m) × B)) ∨
       (∃ (B : Type u) (_ : AddCommGroup B), Nonempty (A ≃+ _root_.Rat.PruferGroup p × B))) := by
  classical
  obtain ⟨p, hp, b₀, hb₀_ne, hb₀_p⟩ := exists_prime_socle_of_not_isAddTorsionFree hnot
  refine ⟨p, hp, ?_⟩
  by_cases hdiv_Tp : ∀ x : _root_.AddCommGroup.primaryComponent A p,
      ∃ y : _root_.AddCommGroup.primaryComponent A p, p • y = x
  · exact Or.inr (exists_pruferGroup_prod_of_pDivisible_primaryComponent hp hb₀_ne hb₀_p hdiv_Tp)
  · obtain ⟨k, x, c, hx_p, hc_eq, hx_not_pm⟩ := exists_bounded_height_socle hdiv_Tp
    exact Or.inl (exists_zmod_pow_prod_of_bounded_height_socle hp hx_p hc_eq hx_not_pm)

end KulikovRobinson

end AddCommGroup

namespace CommGroup

/-- Multiplicative **Kulikov–Robinson Direct Summand Theorem**: every commutative group `G` that is
not torsion-free (`¬ IsMulTorsionFree G`) splits as `G ≃* Multiplicative (ZMod (p ^ m)) × H`
(`m ≥ 1`) or `G ≃* Multiplicative (Rat.PruferGroup p) × H` for some prime `p` and commutative
group `H`. -/
theorem exists_mulEquiv_zmod_or_pruferGroup_prod_of_not_isMulTorsionFree.{u}
    {G : Type u} [CommGroup G] (hnot : ¬ IsMulTorsionFree G) :
    ∃ p : ℕ, p.Prime ∧
      ((∃ (m : ℕ) (H : Type u) (_ : CommGroup H),
          1 ≤ m ∧ Nonempty (G ≃* Multiplicative (ZMod (p ^ m)) × H)) ∨
       (∃ (H : Type u) (_ : CommGroup H),
          Nonempty (G ≃* Multiplicative (_root_.Rat.PruferGroup p) × H))) := by
  have hnot_add : ¬ IsAddTorsionFree (Additive G) := by
    intro htf
    refine hnot { eq_of_pow_eq_pow_of_commute := fun {n} hn {a b} _ hab ↦ ?_ }
    have hadd : n • Additive.ofMul a = n • Additive.ofMul b := by
      change Additive.ofMul (a ^ n) = Additive.ofMul (b ^ n)
      rw [hab]
    exact Additive.ofMul.injective
      (@eq_of_nsmul_eq_nsmul_of_addCommute (Additive G) _ htf n hn _ _ (AddCommute.all _ _) hadd)
  obtain ⟨p, hp, hcase⟩ :=
    PaperLib.AddCommGroup.exists_addEquiv_zmod_or_pruferGroup_prod_of_not_isAddTorsionFree hnot_add
  refine ⟨p, hp, ?_⟩
  rcases hcase with ⟨m, B, _, hm, ⟨e⟩⟩ | ⟨B, _, ⟨e⟩⟩
  · refine Or.inl ⟨m, Multiplicative B, inferInstance, hm, ⟨?_⟩⟩
    exact
      { toFun := fun g ↦
          let q := e (Additive.ofMul g)
          (Multiplicative.ofAdd q.1, Multiplicative.ofAdd q.2)
        invFun := fun q ↦
          Additive.toMul (e.symm (Multiplicative.toAdd q.1, Multiplicative.toAdd q.2))
        left_inv := fun g ↦ by simp
        right_inv := fun q ↦ by simp
        map_mul' := fun a b ↦ by
          change (Multiplicative.ofAdd (e (Additive.ofMul a + Additive.ofMul b)).1,
            Multiplicative.ofAdd (e (Additive.ofMul a + Additive.ofMul b)).2) = _
          rw [map_add]
          rfl }
  · refine Or.inr ⟨Multiplicative B, inferInstance, ⟨?_⟩⟩
    exact
      { toFun := fun g ↦
          let q := e (Additive.ofMul g)
          (Multiplicative.ofAdd q.1, Multiplicative.ofAdd q.2)
        invFun := fun q ↦
          Additive.toMul (e.symm (Multiplicative.toAdd q.1, Multiplicative.toAdd q.2))
        left_inv := fun g ↦ by simp
        right_inv := fun q ↦ by simp
        map_mul' := fun a b ↦ by
          change (Multiplicative.ofAdd (e (Additive.ofMul a + Additive.ofMul b)).1,
            Multiplicative.ofAdd (e (Additive.ofMul a + Additive.ofMul b)).2) = _
          rw [map_add]
          rfl }

end CommGroup

/- Concrete non-vacuity check for the Kulikov–Robinson direct summand theorem on the mixed
abelian group `ZMod 4 × ℤ` (`Nontrivial (ZMod 4 × ℤ)`). -/
example :
    ∃ p : ℕ, p.Prime ∧
      ((∃ (m : ℕ) (B : Type) (_ : AddCommGroup B),
          1 ≤ m ∧ Nonempty ((ZMod 4 × ℤ) ≃+ ZMod (p ^ m) × B)) ∨
       (∃ (B : Type) (_ : AddCommGroup B),
          Nonempty ((ZMod 4 × ℤ) ≃+ _root_.Rat.PruferGroup p × B))) := by
  refine AddCommGroup.exists_addEquiv_zmod_or_pruferGroup_prod_of_not_isAddTorsionFree
    fun htf ↦ ?_
  have h0 : (4 : ℕ) • ((1 : ZMod 4), (0 : ℤ)) = (4 : ℕ) • ((0 : ZMod 4), (0 : ℤ)) := by decide
  have heq := @eq_of_nsmul_eq_nsmul_of_addCommute (ZMod 4 × ℤ) _ htf 4 (by norm_num) _ _
    (AddCommute.all _ _) h0
  exact absurd (congrArg Prod.fst heq) (by decide)

end PaperLib
