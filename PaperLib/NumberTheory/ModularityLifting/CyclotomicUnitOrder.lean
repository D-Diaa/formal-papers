module

public import PaperLib.NumberTheory.ModularityLifting.KolyvaginValuations
public import PaperLib.NumberTheory.ModularityLifting.KummerUnit
import TauCeti.NumberTheory.NumberField.Units.Dirichlet

/-!
# Exact `p`-Divisibility of the Base Kolyvagin Class

This module establishes the exact order of the base Teichmüller-projected Kolyvagin class
`κ_i(∅) = kolyKappaEig hp3 (kummerPrimitiveRoot p) hm i ∅` in `(K⁺)ˣ ⧸ ((K⁺)ˣ)^(p ^ m)`:

* `powSubgroup G M` and `modPowQuot G M`: the subgroup of `M`-th powers and quotient `G ⧸ G^M`.
* `modPowQuotMap_units_injective`: `(𝓞 K)ˣ ⧸ ((𝓞 K)ˣ)^M →* Kˣ ⧸ (Kˣ)^M` is injective.
* `card_modPowQuot_realUnits`: for odd `M > 0`, `|(𝓞 K⁺)ˣ ⧸ ((𝓞 K⁺)ˣ)^M| = M ^ ((p - 1) / 2 - 1)`.
* `orderOf_kolyKappaEig_empty`: if `p ^ m` annihilates the `ω_p^{2i}`-eigenspace `B_i` of
  `(𝓞 K⁺)ˣ ⧸ C⁺` (`1 ≤ i < (p - 1) / 2`), then `|B_i| ∣ p ^ m` and
  `orderOf ([κ_i(∅)] : modPowQuot (realCyclotomicField p)ˣ (p ^ m)) = p ^ m / |B_i|`.
-/

open NumberField NumberField.Units IsCyclotomicExtension.Rat
open scoped NumberField

public section

namespace Iwasawa

/-! ### 1. `M`-th Power Quotients -/

/-- The subgroup of `M`-th powers in a commutative group `G`. -/
def powSubgroup (G : Type*) [CommGroup G] (M : ℕ) : Subgroup G :=
  (powMonoidHom M : G →* G).range

@[simp]
lemma mem_powSubgroup_iff {G : Type*} [CommGroup G] {M : ℕ} {x : G} :
    x ∈ powSubgroup G M ↔ ∃ y : G, y ^ M = x :=
  Iff.rfl

/-- The quotient `G ⧸ G^M` of a commutative group `G` by its subgroup of `M`-th powers. -/
abbrev modPowQuot (G : Type*) [CommGroup G] (M : ℕ) : Type _ :=
  G ⧸ powSubgroup G M

lemma modPowQuot_pow_eq_one {G : Type*} [CommGroup G] (M : ℕ) (x : modPowQuot G M) :
    x ^ M = 1 := by
  refine QuotientGroup.induction_on x fun g ↦ ?_
  change QuotientGroup.mk (g ^ M) = (1 : modPowQuot G M)
  rw [QuotientGroup.eq_one_iff]
  exact ⟨g, rfl⟩

/-- Functoriality of `modPowQuot · M` along a group homomorphism `f : G →* H`. -/
noncomputable def modPowQuotMap {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (M : ℕ) : modPowQuot G M →* modPowQuot H M :=
  QuotientGroup.map (powSubgroup G M) (powSubgroup H M) f (by
    rintro _ ⟨y, rfl⟩
    exact ⟨f y, (map_pow f y M).symm⟩)

@[simp]
lemma modPowQuotMap_mk {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (M : ℕ) (g : G) :
    modPowQuotMap f M (QuotientGroup.mk g) = QuotientGroup.mk (f g) := by
  rfl

/-- For any number field `K` and `M ≥ 1`, `(𝓞 K)ˣ ⧸ ((𝓞 K)ˣ)^M →* Kˣ ⧸ (Kˣ)^M` is injective. -/
lemma modPowQuotMap_units_injective {K : Type*} [Field K] {M : ℕ} (hM : 1 ≤ M) :
    Function.Injective (modPowQuotMap
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom) M) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  refine QuotientGroup.induction_on q (fun u hu ↦ ?_) hq
  rw [modPowQuotMap_mk, QuotientGroup.eq_one_iff, mem_powSubgroup_iff] at hu
  obtain ⟨x, hx⟩ := hu
  rw [QuotientGroup.eq_one_iff, mem_powSubgroup_iff]
  have hx_pow : (x : K) ^ M = algebraMap (𝓞 K) K (u : 𝓞 K) := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hx
  have hx_inv_pow : ((x⁻¹ : Kˣ) : K) ^ M = algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
    have hinv : (x⁻¹) ^ M = Units.map (algebraMap (𝓞 K) K).toMonoidHom u⁻¹ := by
      rw [inv_pow, hx, map_inv]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hinv
  have hx_int : IsIntegral ℤ (x : K) :=
    IsIntegral.of_pow (by omega : 0 < M) (hx_pow ▸ NumberField.RingOfIntegers.isIntegral_coe _)
  have hx_inv_int : IsIntegral ℤ ((x⁻¹ : Kˣ) : K) :=
    IsIntegral.of_pow (by omega : 0 < M)
      (hx_inv_pow ▸ NumberField.RingOfIntegers.isIntegral_coe _)
  let v : (𝓞 K)ˣ :=
    { val := ⟨(x : K), hx_int⟩
      inv := ⟨((x⁻¹ : Kˣ) : K), hx_inv_int⟩
      val_inv := Subtype.ext (Units.mul_inv x)
      inv_val := Subtype.ext (Units.inv_mul x) }
  refine ⟨v, Units.ext (Subtype.ext ?_)⟩
  change (v : K) ^ M = (u : K)
  exact hx_pow

/-! ### 2. Cardinality of `(𝓞 K⁺)ˣ ⧸ ((𝓞 K⁺)ˣ)^M` and `C⁺ ⧸ (C⁺)^M` -/

private lemma torsion_pow_odd_eq_self {p : ℕ} [Fact p.Prime] {M : ℕ} (hModd : Odd M)
    (t : NumberField.Units.torsion (realCyclotomicField p)) :
    t ^ M = t := by
  have hcard : Nat.card (NumberField.Units.torsion (realCyclotomicField p)) = 2 :=
    torsionOrder_realCyclotomicField
  have hsq : t ^ 2 = 1 := by
    have hord := orderOf_dvd_natCard t
    rw [hcard] at hord
    exact orderOf_dvd_iff_pow_eq_one.mp hord
  rcases hModd with ⟨k, rfl⟩
  rw [pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]

/-- For odd `M > 0`, `(𝓞 K⁺)ˣ ⧸ ((𝓞 K⁺)ˣ)^M ≃* Multiplicative (Fin (rank K⁺) → ZMod M)`. -/
private noncomputable def modPowQuotRealUnitsEquiv {p : ℕ} [Fact p.Prime] {M : ℕ}
    (hModd : Odd M) :
    modPowQuot (𝓞 (realCyclotomicField p))ˣ M ≃*
      Multiplicative (Fin (NumberField.Units.rank (realCyclotomicField p)) → ZMod M) := by
  let Kp := realCyclotomicField p
  let r := NumberField.Units.rank Kp
  let eDir := NumberField.unitsMulEquivTorsionProdMultiplicative Kp
  let toZMod : Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ZMod M) :=
    AddMonoidHom.toMultiplicative
      { toFun := fun f j ↦ (f j : ZMod M)
        map_zero' := by ext j; simp
        map_add' := fun f g ↦ by ext j; simp }
  let ψ : (𝓞 Kp)ˣ →* Multiplicative (Fin r → ZMod M) :=
    toZMod.comp ((MonoidHom.snd _ _).comp eDir.toMonoidHom)
  have hψ_surj : Function.Surjective ψ := by
    intro y
    let v : Fin r → ℤ := fun j ↦ ((Multiplicative.toAdd y j).val : ℤ)
    refine ⟨eDir.symm (1, Multiplicative.ofAdd v), ?_⟩
    have h1 : ψ (eDir.symm (1, Multiplicative.ofAdd v)) = toZMod (Multiplicative.ofAdd v) := by
      simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      rfl
    rw [h1]
    apply Multiplicative.toAdd.injective
    ext j
    have hMpos : 0 < M := hModd.pos
    have : NeZero M := ⟨hMpos.ne'⟩
    change ((v j : ℤ) : ZMod M) = Multiplicative.toAdd y j
    simp only [v, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hψ_ker : ψ.ker = powSubgroup (𝓞 Kp)ˣ M := by
    ext u
    rw [MonoidHom.mem_ker, mem_powSubgroup_iff]
    constructor
    · intro hu
      let pair := eDir u
      have hv_zero : ∀ j : Fin r, (Multiplicative.toAdd pair.2 j : ZMod M) = 0 := fun j ↦ by
        have := congrFun (congrArg Multiplicative.toAdd hu) j
        exact this
      have hdvd : ∀ j : Fin r, (M : ℤ) ∣ Multiplicative.toAdd pair.2 j := fun j ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (hv_zero j)
      let w : Fin r → ℤ := fun j ↦ (hdvd j).choose
      refine ⟨eDir.symm (pair.1, Multiplicative.ofAdd w), ?_⟩
      apply eDir.injective
      rw [map_pow, MulEquiv.apply_symm_apply, Prod.pow_mk, torsion_pow_odd_eq_self hModd pair.1]
      refine Prod.ext rfl (Multiplicative.toAdd.injective (funext fun j ↦ ?_))
      simp only [toAdd_pow, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul, w]
      exact (hdvd j).choose_spec.symm
    · rintro ⟨v, rfl⟩
      rw [map_pow]
      apply Multiplicative.toAdd.injective
      ext j
      simp only [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul]
  exact (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)

/-- For odd `M`, `|(𝓞 K⁺)ˣ ⧸ ((𝓞 K⁺)ˣ)^M| = M ^ ((p - 1) / 2 - 1)`. -/
lemma card_modPowQuot_realUnits {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {M : ℕ} (hModd : Odd M) :
    Nat.card (modPowQuot (𝓞 (realCyclotomicField p))ˣ M) = M ^ ((p - 1) / 2 - 1) := by
  have : NeZero M := ⟨hModd.pos.ne'⟩
  rw [Nat.card_congr (modPowQuotRealUnitsEquiv (p := p) hModd).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_of_bijective Multiplicative.toAdd.bijective, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, rank_units_realCyclotomicField hp3]
  congr 1; omega

private lemma finite_modPowQuot_realUnits {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {M : ℕ}
    (hModd : Odd M) : Finite (modPowQuot (𝓞 (realCyclotomicField p))ˣ M) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_modPowQuot_realUnits hp3 hModd]
    exact pow_ne_zero _ hModd.pos.ne')

private lemma gal_realUnits_aut_apply {p : ℕ} [Fact p.Prime] (σ : Gal(realCyclotomicField p/ℚ))
    (u : (𝓞 (realCyclotomicField p))ˣ) :
    ((Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
      (𝓞 (realCyclotomicField p)) σ).toRingHom u : (𝓞 (realCyclotomicField p))ˣ) :
        𝓞 (realCyclotomicField p)) =
      σ • (u : 𝓞 (realCyclotomicField p)) := by
  rfl

/-- The `Gal(K⁺/ℚ)`-action on `C⁺ = cyclotomicUnitSubgroup p hp3`. -/
private noncomputable def realCycloSubgroupAction (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    Gal(realCyclotomicField p/ℚ) →* MulAut (cyclotomicUnitSubgroup p hp3) :=
  let C := cyclotomicUnitSubgroup p hp3
  let actU (σ : Gal(realCyclotomicField p/ℚ)) :
      (𝓞 (realCyclotomicField p))ˣ →* (𝓞 (realCyclotomicField p))ˣ :=
    Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
      (𝓞 (realCyclotomicField p)) σ).toRingHom
  let htoFun (σ : Gal(realCyclotomicField p/ℚ)) : MulAut C :=
    { toFun := fun c ↦ ⟨actU σ c.1, cyclotomicUnitSubgroup_gal_invariant hp3 σ c.2⟩
      invFun := fun c ↦ ⟨actU σ⁻¹ c.1, cyclotomicUnitSubgroup_gal_invariant hp3 σ⁻¹ c.2⟩
      left_inv := fun c ↦ Subtype.ext (Units.ext (by
        change σ⁻¹ • (σ • (c.1 : 𝓞 (realCyclotomicField p))) = _
        exact inv_smul_smul σ _))
      right_inv := fun c ↦ Subtype.ext (Units.ext (by
        change σ • (σ⁻¹ • (c.1 : 𝓞 (realCyclotomicField p))) = _
        exact smul_inv_smul σ _))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (actU σ) a.1 b.1) }
  { toFun := htoFun
    map_one' := by
      apply MulEquiv.ext; intro c; apply Subtype.ext; apply Units.ext
      change (1 : Gal(realCyclotomicField p/ℚ)) • (c.1 : 𝓞 (realCyclotomicField p)) = _
      exact one_smul _ _
    map_mul' := fun σ τ ↦ by
      apply MulEquiv.ext; intro c; apply Subtype.ext; apply Units.ext
      change (σ * τ) • (c.1 : 𝓞 (realCyclotomicField p)) =
        σ • (τ • (c.1 : 𝓞 (realCyclotomicField p)))
      exact mul_smul σ τ _ }

private lemma realCycloSubgroupAction_coe {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (σ : Gal(realCyclotomicField p/ℚ)) (c : cyclotomicUnitSubgroup p hp3) :
    (realCycloSubgroupAction p hp3 σ c).1 =
      Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
        (𝓞 (realCyclotomicField p)) σ).toRingHom c.1 := rfl

/-- The `Gal(K⁺/ℚ)`-action on `C⁺ ⧸ (C⁺)^M`. -/
private noncomputable def actModPowCyclo (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (M : ℕ) :
    Gal(realCyclotomicField p/ℚ) →* MulAut (modPowQuot (cyclotomicUnitSubgroup p hp3) M) :=
  let aC := realCycloSubgroupAction p hp3
  let htoFun (σ : Gal(realCyclotomicField p/ℚ)) :
      MulAut (modPowQuot (cyclotomicUnitSubgroup p hp3) M) :=
    { toFun := modPowQuotMap (aC σ).toMonoidHom M
      invFun := modPowQuotMap (aC σ⁻¹).toMonoidHom M
      left_inv := fun q ↦ QuotientGroup.induction_on q fun c ↦ by
        change QuotientGroup.mk (aC σ⁻¹ (aC σ c)) = QuotientGroup.mk c
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun q ↦ QuotientGroup.induction_on q fun c ↦ by
        change QuotientGroup.mk (aC σ (aC σ⁻¹ c)) = QuotientGroup.mk c
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      map_mul' := (modPowQuotMap (aC σ).toMonoidHom M).map_mul }
  { toFun := htoFun
    map_one' := by
      ext q
      refine QuotientGroup.induction_on q fun c ↦ ?_
      change QuotientGroup.mk (aC 1 c) = QuotientGroup.mk c
      rw [map_one]; rfl
    map_mul' := fun σ τ ↦ by
      ext q
      refine QuotientGroup.induction_on q fun c ↦ ?_
      change QuotientGroup.mk (aC (σ * τ) c) = QuotientGroup.mk (aC σ (aC τ c))
      rw [map_mul]; rfl }

private lemma actModPowCyclo_mk {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (M : ℕ)
    (σ : Gal(realCyclotomicField p/ℚ)) (c : cyclotomicUnitSubgroup p hp3) :
    actModPowCyclo p hp3 M σ (QuotientGroup.mk c) =
      QuotientGroup.mk (realCycloSubgroupAction p hp3 σ c) := rfl

/-- The Galois norm of any element of `C⁺ ⧸ (C⁺)^M` is `1` when `M` is odd. -/
private lemma prod_actModPowCyclo_eq_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {M : ℕ}
    (hModd : Odd M) (x : modPowQuot (cyclotomicUnitSubgroup p hp3) M) :
    ∏ σ : Gal(realCyclotomicField p/ℚ), actModPowCyclo p hp3 M σ x = 1 := by
  let Kp := realCyclotomicField p
  let G := Gal(Kp/ℚ)
  let C := cyclotomicUnitSubgroup p hp3
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
  change ∏ σ : G, QuotientGroup.mk' (powSubgroup C M) (realCycloSubgroupAction p hp3 σ c) = 1
  rw [← map_prod (QuotientGroup.mk' (powSubgroup C M))]
  change QuotientGroup.mk (∏ σ : G, realCycloSubgroupAction p hp3 σ c) =
    (1 : modPowQuot C M)
  rw [QuotientGroup.eq_one_iff, mem_powSubgroup_iff]
  let prodC : C := ∏ σ : G, realCycloSubgroupAction p hp3 σ c
  -- The underlying unit `prodC.1` is the Galois norm `±1`, hence lies in `torsion Kp`.
  have htors : prodC.1 ∈ NumberField.Units.torsion Kp := by
    let N_int : ℤ := Algebra.intNorm ℤ (𝓞 Kp) (c.1 : 𝓞 Kp)
    have hprod_coe : (prodC.1 : 𝓞 Kp) = algebraMap ℤ (𝓞 Kp) N_int := by
      apply NumberField.RingOfIntegers.coe_injective
      change algebraMap (𝓞 Kp) Kp (Units.coeHom (𝓞 Kp) prodC.1) =
        algebraMap (𝓞 Kp) Kp (algebraMap ℤ (𝓞 Kp) N_int)
      have hval : prodC.1 =
          ∏ σ : G, Units.map (MulSemiringAction.toRingEquiv G (𝓞 Kp) σ).toRingHom c.1 := by
        calc prodC.1 = C.subtype prodC := rfl
          _ = ∏ σ : G, C.subtype (realCycloSubgroupAction p hp3 σ c) := map_prod _ _ _
          _ = _ := Finset.prod_congr rfl fun σ _ ↦ rfl
      rw [hval, map_prod (Units.coeHom (𝓞 Kp)), map_prod,
        ← IsScalarTower.algebraMap_apply ℤ (𝓞 Kp) Kp,
        IsScalarTower.algebraMap_apply ℤ ℚ Kp, Algebra.algebraMap_intNorm (L := Kp),
        Algebra.norm_eq_prod_automorphisms]
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      change algebraMap (𝓞 Kp) Kp (σ • (c.1 : 𝓞 Kp)) = σ (algebraMap (𝓞 Kp) Kp (c.1 : 𝓞 Kp))
      exact integralClosure.coe_smul σ (c.1 : 𝓞 Kp)
    have hunit_N : IsUnit N_int := by
      let u_inv : ℤ := Algebra.intNorm ℤ (𝓞 Kp) ((c.1⁻¹ : (𝓞 Kp)ˣ) : 𝓞 Kp)
      refine isUnit_iff_exists_inv.mpr ⟨u_inv, ?_⟩
      rw [← map_mul, show (c.1 : 𝓞 Kp) * ((c.1⁻¹ : (𝓞 Kp)ˣ) : 𝓞 Kp) = 1 from c.1.val_inv,
        map_one]
    have hsq_N : N_int ^ 2 = 1 := by
      rcases Int.isUnit_iff.mp hunit_N with h | h <;> rw [h] <;> norm_num
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    refine ⟨2, by decide, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, hprod_coe, ← map_pow, hsq_N, map_one, Units.val_one]
  refine ⟨prodC, Subtype.ext ?_⟩
  exact congrArg (Subtype.val : NumberField.Units.torsion Kp → (𝓞 Kp)ˣ)
    (torsion_pow_odd_eq_self hModd ⟨prodC.1, htors⟩)

private lemma pow_eq_one_of_mem_ker {G : Type*} [CommGroup G] {M : ℕ} {x : G}
    (hx : x ∈ (powMonoidHom M).ker) : x ^ M = 1 :=
  hx

private lemma pow_mem_cyclo_of_ker {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {M : ℕ}
    {e : (𝓞 (realCyclotomicField p))ˣ}
    (he : (QuotientGroup.mk e : (𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) ∈
      (powMonoidHom M).ker) :
    e ^ M ∈ cyclotomicUnitSubgroup p hp3 := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact pow_eq_one_of_mem_ker he

private lemma kerModPowCyclo_wellDef {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {M : ℕ}
    {e₁ e₂ : (𝓞 (realCyclotomicField p))ˣ}
    (h1 : (QuotientGroup.mk e₁ : (𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) ∈
      (powMonoidHom M).ker)
    (h2 : (QuotientGroup.mk e₂ : (𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) ∈
      (powMonoidHom M).ker)
    (heq : (QuotientGroup.mk e₁ : (𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) =
      QuotientGroup.mk e₂) :
    (QuotientGroup.mk ⟨e₁ ^ M, pow_mem_cyclo_of_ker hp3 h1⟩ :
        modPowQuot (cyclotomicUnitSubgroup p hp3) M) =
      QuotientGroup.mk ⟨e₂ ^ M, pow_mem_cyclo_of_ker hp3 h2⟩ := by
  have hc : e₁⁻¹ * e₂ ∈ cyclotomicUnitSubgroup p hp3 := QuotientGroup.eq.mp heq
  rw [QuotientGroup.eq, mem_powSubgroup_iff]
  refine ⟨⟨e₁⁻¹ * e₂, hc⟩, Subtype.ext ?_⟩
  change (e₁⁻¹ * e₂) ^ M = (e₁ ^ M)⁻¹ * e₂ ^ M
  rw [mul_pow, inv_pow]

/-- Underlying map `(E ⧸ C)[M] → ker (C ⧸ C^M →* E ⧸ E^M)`. -/
private noncomputable def kerModPowCycloFun {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (M : ℕ)
    (q : (powMonoidHom M : ((𝓞 (realCyclotomicField p))ˣ ⧸
      cyclotomicUnitSubgroup p hp3) →* _).ker) :
    (modPowQuotMap (cyclotomicUnitSubgroup p hp3).subtype M).ker :=
  let e := (QuotientGroup.mk_surjective q.1).choose
  have heq : (QuotientGroup.mk e : (𝓞 (realCyclotomicField p))ˣ ⧸
      cyclotomicUnitSubgroup p hp3) = q.1 := (QuotientGroup.mk_surjective q.1).choose_spec
  have he : (QuotientGroup.mk e : (𝓞 (realCyclotomicField p))ˣ ⧸
      cyclotomicUnitSubgroup p hp3) ∈ (powMonoidHom M).ker := heq.symm ▸ q.2
  ⟨QuotientGroup.mk ⟨e ^ M, pow_mem_cyclo_of_ker hp3 he⟩, by
    rw [MonoidHom.mem_ker, modPowQuotMap_mk, QuotientGroup.eq_one_iff, mem_powSubgroup_iff]
    exact ⟨e, rfl⟩⟩

private lemma kerModPowCycloFun_mk {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (M : ℕ)
    (e : (𝓞 (realCyclotomicField p))ˣ)
    (he : (QuotientGroup.mk e : (𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) ∈
      (powMonoidHom M).ker) :
    (kerModPowCycloFun hp3 M ⟨QuotientGroup.mk e, he⟩).1 =
      QuotientGroup.mk ⟨e ^ M, pow_mem_cyclo_of_ker hp3 he⟩ := by
  dsimp only [kerModPowCycloFun]
  have hspec := (QuotientGroup.mk_surjective
    (QuotientGroup.mk e : (𝓞 (realCyclotomicField p))ˣ ⧸
      cyclotomicUnitSubgroup p hp3)).choose_spec
  exact kerModPowCyclo_wellDef hp3 (hspec.symm ▸ he) he hspec

/-- Canonical `G`-equivariant homomorphism `(E ⧸ C)[M] →* ker (C ⧸ C^M →* E ⧸ E^M)`. -/
private noncomputable def kerModPowCycloHom {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (M : ℕ) :
    (powMonoidHom M : ((𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) →* _).ker →*
      (modPowQuotMap (cyclotomicUnitSubgroup p hp3).subtype M).ker :=
  { toFun := kerModPowCycloFun hp3 M
    map_one' := by
      apply Subtype.ext
      have h1 : (1 : (powMonoidHom M : ((𝓞 (realCyclotomicField p))ˣ ⧸
          cyclotomicUnitSubgroup p hp3) →* _).ker) = ⟨QuotientGroup.mk 1, by simp⟩ :=
        Subtype.ext rfl
      rw [h1, kerModPowCycloFun_mk hp3 M 1 _]
      change QuotientGroup.mk ⟨(1 : (𝓞 (realCyclotomicField p))ˣ) ^ M, _⟩ =
        (1 : modPowQuot (cyclotomicUnitSubgroup p hp3) M)
      rw [QuotientGroup.eq_one_iff]
      exact ⟨1, Subtype.ext (by simp)⟩
    map_mul' := fun q₁ q₂ ↦ by
      apply Subtype.ext
      rcases q₁ with ⟨q₁, hq₁⟩; rcases q₂ with ⟨q₂, hq₂⟩
      obtain ⟨e₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨e₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      have h12 : (QuotientGroup.mk (e₁ * e₂) : (𝓞 (realCyclotomicField p))ˣ ⧸
          cyclotomicUnitSubgroup p hp3) ∈ (powMonoidHom M).ker := by
        change (QuotientGroup.mk (e₁ * e₂) : (𝓞 (realCyclotomicField p))ˣ ⧸
          cyclotomicUnitSubgroup p hp3) ^ M = 1
        rw [QuotientGroup.mk_mul, mul_pow, pow_eq_one_of_mem_ker hq₁,
          pow_eq_one_of_mem_ker hq₂, mul_one]
      have hmul : (⟨QuotientGroup.mk e₁, hq₁⟩ * ⟨QuotientGroup.mk e₂, hq₂⟩ :
          (powMonoidHom M : ((𝓞 (realCyclotomicField p))ˣ ⧸
            cyclotomicUnitSubgroup p hp3) →* _).ker) =
          ⟨QuotientGroup.mk (e₁ * e₂), h12⟩ := Subtype.ext rfl
      rw [hmul, kerModPowCycloFun_mk hp3 M (e₁ * e₂) h12, Subgroup.coe_mul,
        kerModPowCycloFun_mk hp3 M e₁ hq₁, kerModPowCycloFun_mk hp3 M e₂ hq₂,
        ← QuotientGroup.mk_mul]
      congr 1; apply Subtype.ext; exact mul_pow e₁ e₂ M }

private lemma kerModPowCycloHom_apply {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (M : ℕ)
    (e : (𝓞 (realCyclotomicField p))ˣ)
    (he : (QuotientGroup.mk e : (𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) ∈
      (powMonoidHom M).ker) :
    (kerModPowCycloHom hp3 M ⟨QuotientGroup.mk e, he⟩).1 =
      QuotientGroup.mk ⟨e ^ M, pow_mem_cyclo_of_ker hp3 he⟩ :=
  kerModPowCycloFun_mk hp3 M e he

private lemma kerModPowCycloHom_bijective {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {M : ℕ}
    (hM : 1 ≤ M) : Function.Bijective (kerModPowCycloHom hp3 M) := by
  let Kp := realCyclotomicField p
  let E := (𝓞 Kp)ˣ
  let C := cyclotomicUnitSubgroup p hp3
  let Q := E ⧸ C
  constructor
  · intro q₁ q₂ h
    rcases q₁ with ⟨q₁, hq₁⟩; rcases q₂ with ⟨q₂, hq₂⟩
    obtain ⟨e₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨e₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have h1 : (kerModPowCycloHom hp3 M ⟨QuotientGroup.mk e₁, hq₁⟩).1 =
        (kerModPowCycloHom hp3 M ⟨QuotientGroup.mk e₂, hq₂⟩).1 := congrArg Subtype.val h
    rw [kerModPowCycloHom_apply, kerModPowCycloHom_apply, QuotientGroup.eq,
      mem_powSubgroup_iff] at h1
    rcases h1 with ⟨⟨c, hc⟩, hceq⟩
    have hval : c ^ M = (e₁ ^ M)⁻¹ * e₂ ^ M := congrArg Subtype.val hceq
    have htors : e₁⁻¹ * e₂ * c⁻¹ ∈ NumberField.Units.torsion Kp := by
      rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
      refine ⟨M, by omega, ?_⟩
      rw [mul_pow, mul_pow, inv_pow, inv_pow, ← hval, mul_inv_cancel]
    have hmem : e₁⁻¹ * e₂ * c⁻¹ ∈ C := ((cyclotomicUnitSubgroup_le_iff hp3).mp le_rfl).2 htors
    have hmem' : e₁⁻¹ * e₂ ∈ C := by simpa using C.mul_mem hmem hc
    exact Subtype.ext (QuotientGroup.eq.mpr hmem')
  · rintro ⟨x, hx⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := QuotientGroup.mk_surjective x
    rw [MonoidHom.mem_ker, modPowQuotMap_mk, QuotientGroup.eq_one_iff,
      mem_powSubgroup_iff] at hx
    rcases hx with ⟨e, he⟩
    have hq : (QuotientGroup.mk e : Q) ∈ (powMonoidHom M : Q →* Q).ker := by
      change (QuotientGroup.mk e : Q) ^ M = 1
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      change e ^ M ∈ C; rw [he]; exact hc
    refine ⟨⟨QuotientGroup.mk e, hq⟩, Subtype.ext ?_⟩
    rw [kerModPowCycloHom_apply]
    congr 1; exact Subtype.ext he

/-- `kerModPowCycloHom` is `Gal(K⁺/ℚ)`-equivariant. -/
private lemma kerModPowCycloHom_gal {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {M : ℕ}
    (σ : Gal(realCyclotomicField p/ℚ))
    (q : (powMonoidHom M : ((𝓞 (realCyclotomicField p))ˣ ⧸
      cyclotomicUnitSubgroup p hp3) →* _).ker)
    (hqσ : realUnitQuotAction p hp3 σ q.1 ∈ (powMonoidHom M).ker) :
    actModPowCyclo p hp3 M σ (kerModPowCycloHom hp3 M q).1 =
      (kerModPowCycloHom hp3 M ⟨realUnitQuotAction p hp3 σ q.1, hqσ⟩).1 := by
  rcases q with ⟨q, hq⟩
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
  rw [kerModPowCycloHom_apply hp3 M e hq, actModPowCyclo_mk]
  let σe := Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
    (𝓞 (realCyclotomicField p)) σ).toRingHom.toMonoidHom e
  have hσq : realUnitQuotAction p hp3 σ (QuotientGroup.mk e) = QuotientGroup.mk σe :=
    realUnitQuotAction_mk hp3 σ e
  have hσhq : (QuotientGroup.mk σe : _ ⧸ cyclotomicUnitSubgroup p hp3) ∈
      (powMonoidHom M).ker := hσq ▸ hqσ
  have hsub : (⟨realUnitQuotAction p hp3 σ (QuotientGroup.mk e), hqσ⟩ :
        (powMonoidHom M : ((𝓞 (realCyclotomicField p))ˣ ⧸
          cyclotomicUnitSubgroup p hp3) →* _).ker) = ⟨QuotientGroup.mk σe, hσhq⟩ :=
    Subtype.ext hσq
  rw [hsub, kerModPowCycloHom_apply hp3 M σe hσhq]
  congr 1
  apply Subtype.ext
  rw [realCycloSubgroupAction_coe]
  exact map_pow (Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
    (𝓞 (realCyclotomicField p)) σ).toRingHom.toMonoidHom) e M

/-- Cokernel isomorphism `(E ⧸ E^M) ⧸ im(C ⧸ C^M) ≃* (E ⧸ C) ⧸ (E ⧸ C)^M`. -/
private noncomputable def cokerModPowCycloEquiv {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (M : ℕ) :
    (modPowQuot (𝓞 (realCyclotomicField p))ˣ M ⧸
      (modPowQuotMap (cyclotomicUnitSubgroup p hp3).subtype M).range) ≃*
      modPowQuot ((𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) M := by
  let E := (𝓞 (realCyclotomicField p))ˣ
  let C := cyclotomicUnitSubgroup p hp3
  let ψ : modPowQuot E M →* modPowQuot (E ⧸ C) M := modPowQuotMap (QuotientGroup.mk' C) M
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk e, rfl⟩
  have hψ_ker : ψ.ker = (modPowQuotMap C.subtype M).range := by
    ext x
    refine QuotientGroup.induction_on x fun e ↦ ?_
    rw [MonoidHom.mem_ker, modPowQuotMap_mk, QuotientGroup.eq_one_iff, mem_powSubgroup_iff,
      MonoidHom.mem_range]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨e', rfl⟩ := QuotientGroup.mk_surjective q
      change (QuotientGroup.mk e' : E ⧸ C) ^ M = QuotientGroup.mk e at hq
      rw [← QuotientGroup.mk_pow] at hq
      have hmem : (e' ^ M)⁻¹ * e ∈ C := QuotientGroup.eq.mp hq
      refine ⟨QuotientGroup.mk ⟨(e' ^ M)⁻¹ * e, hmem⟩, ?_⟩
      rw [modPowQuotMap_mk, QuotientGroup.eq]
      change ((e' ^ M)⁻¹ * e)⁻¹ * e ∈ powSubgroup E M
      refine ⟨e', ?_⟩
      change e' ^ M = ((e' ^ M)⁻¹ * e)⁻¹ * e
      rw [mul_inv_rev, inv_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
    · rintro ⟨q, hq⟩
      obtain ⟨⟨c, hc⟩, rfl⟩ := QuotientGroup.mk_surjective q
      rw [modPowQuotMap_mk, QuotientGroup.eq, mem_powSubgroup_iff] at hq
      obtain ⟨e', he'⟩ := hq
      refine ⟨QuotientGroup.mk e', ?_⟩
      change (QuotientGroup.mk e' : E ⧸ C) ^ M = QuotientGroup.mk e
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq]
      have h1 : (e' ^ M)⁻¹ * e = c := by
        change e' ^ M = c⁻¹ * e at he'
        rw [he', mul_inv_rev, inv_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [h1]; exact hc
  exact (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)

/-- For odd `M`, `|C⁺ ⧸ (C⁺)^M| = |(𝓞 K⁺)ˣ ⧸ ((𝓞 K⁺)ˣ)^M| = M ^ ((p - 1) / 2 - 1)`. -/
private lemma card_modPowQuot_cycloUnits {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {M : ℕ}
    (hModd : Odd M) :
    Nat.card (modPowQuot (cyclotomicUnitSubgroup p hp3) M) = M ^ ((p - 1) / 2 - 1) := by
  let E := (𝓞 (realCyclotomicField p))ˣ
  let C := cyclotomicUnitSubgroup p hp3
  let Q := E ⧸ C
  have : Finite Q := finite_realUnitQuot p hp3
  have : Finite (modPowQuot E M) := finite_modPowQuot_realUnits hp3 hModd
  let φ := modPowQuotMap C.subtype M
  have hker_card : Nat.card φ.ker = Nat.card (modPowQuot E M ⧸ φ.range) := by
    rw [← Nat.card_congr (Equiv.ofBijective _ (kerModPowCycloHom_bijective hp3 hModd.pos)),
      Nat.card_congr (cokerModPowCycloEquiv hp3 M).toEquiv]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (powMonoidHom M : Q →* Q).ker
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (powSubgroup Q M)
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (powMonoidHom M : Q →* Q)).toEquiv]
      at h1
    have hpos : 0 < Nat.card (powSubgroup Q M) := Nat.card_pos
    have hmul : Nat.card (powSubgroup Q M) * Nat.card (powMonoidHom M : Q →* Q).ker =
        Nat.card (powSubgroup Q M) * Nat.card (modPowQuot Q M) := by
      calc Nat.card (powSubgroup Q M) * Nat.card (powMonoidHom M : Q →* Q).ker
          = Nat.card Q := h1.symm
        _ = Nat.card (modPowQuot Q M) * Nat.card (powSubgroup Q M) := h2
        _ = Nat.card (powSubgroup Q M) * Nat.card (modPowQuot Q M) := mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  have hφ_ker_fin : Finite φ.ker :=
    Finite.of_equiv _ (Equiv.ofBijective _ (kerModPowCycloHom_bijective hp3 hModd.pos))
  have hφ_range_fin : Finite φ.range := inferInstance
  have hCM_fin : Finite (modPowQuot C M) := by
    have hq_fin : Finite (modPowQuot C M ⧸ φ.ker) :=
      Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange φ).symm.toEquiv
    exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := φ.ker)).symm
  have hCM : Nat.card (modPowQuot C M) = Nat.card φ.range * Nat.card φ.ker := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have hEM : Nat.card (modPowQuot E M) = Nat.card (modPowQuot E M ⧸ φ.range) * Nat.card φ.range :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup φ.range
  rw [hCM, hker_card, mul_comm, ← hEM, card_modPowQuot_realUnits hp3 hModd]

/-! ### 3. Cyclic Generation of Eigenspaces of `C⁺ ⧸ (C⁺)^(p ^ m)` -/

/-- `C⁺ ⧸ (C⁺)^M` (for odd `M`) is generated as a `Gal(K⁺/ℚ)`-module by the class of
`cyclotomicUnit p hp3 (kummerPrimitiveRoot p)`. -/
private lemma closure_gal_kummerPrimRoot_eq_top {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {M : ℕ} (hModd : Odd M) :
    let g := kummerPrimitiveRoot p
    let x0 : modPowQuot (cyclotomicUnitSubgroup p hp3) M :=
      QuotientGroup.mk ⟨cyclotomicUnit p hp3 g, cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 g⟩
    Subgroup.closure (Set.range fun σ : Gal(realCyclotomicField p/ℚ) ↦
      actModPowCyclo p hp3 M σ x0) = ⊤ := by
  intro g x0
  let C := cyclotomicUnitSubgroup p hp3
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  let Sgen : Subgroup (modPowQuot C M) :=
    Subgroup.closure (Set.range fun σ : Gal(realCyclotomicField p/ℚ) ↦
      actModPowCyclo p hp3 M σ x0)
  have hgen_pow : ∀ r : ℕ,
      (QuotientGroup.mk ⟨cyclotomicUnit p hp3 (g ^ r),
        cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 (g ^ r)⟩ : modPowQuot C M) ∈ Sgen := by
    intro r
    induction r with
    | zero =>
      have h1 : (⟨cyclotomicUnit p hp3 (g ^ 0),
          cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 (g ^ 0)⟩ : C) = 1 := by
        apply Subtype.ext
        change cyclotomicUnit p hp3 (g ^ 0) = 1
        rw [pow_zero, cyclotomicUnit_one hp3]
      rw [h1]
      exact Sgen.one_mem
    | succ r ih =>
      let σK : Gal(K/ℚ) := (galEquivZMod p K).symm (g ^ r)
      let σ : Gal(realCyclotomicField p/ℚ) := AlgEquiv.restrictNormalHom (realCyclotomicField p) σK
      have hσ_gal : galEquivZMod p K σK = g ^ r := MulEquiv.apply_symm_apply _ _
      have hact := gal_cyclotomicUnit hp3 σK g
      rw [hσ_gal] at hact
      have hmul : cyclotomicUnit p hp3 (g ^ (r + 1)) =
          Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
            (𝓞 (realCyclotomicField p)) σ).toRingHom (cyclotomicUnit p hp3 g) *
          cyclotomicUnit p hp3 (g ^ r) := by
        rw [hact, inv_mul_cancel_right, mul_comm, pow_succ]
      have hmk : (QuotientGroup.mk ⟨cyclotomicUnit p hp3 (g ^ (r + 1)),
          cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 _⟩ : modPowQuot C M) =
          actModPowCyclo p hp3 M σ x0 *
            QuotientGroup.mk ⟨cyclotomicUnit p hp3 (g ^ r),
              cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 _⟩ := by
        change QuotientGroup.mk _ = QuotientGroup.mk (realCycloSubgroupAction p hp3 σ _ * _)
        congr 1; exact Subtype.ext hmul
      rw [hmk]
      exact Sgen.mul_mem (Subgroup.subset_closure ⟨σ, rfl⟩) ih
  have hC_le : C ≤ (Sgen.comap (QuotientGroup.mk' (powSubgroup C M))).map C.subtype := by
    rw [cyclotomicUnitSubgroup_le_iff]
    constructor
    · intro a
      obtain ⟨k, hk⟩ := kummerPrimitiveRoot_mem_zpowers a
      have hord_pos : 0 < orderOf g := orderOf_pos g
      let r : ℕ := (k % (orderOf g : ℤ)).toNat
      have hgr : g ^ r = a := by
        rw [← hk]
        have hr_nonneg : 0 ≤ k % (orderOf g : ℤ) :=
          Int.emod_nonneg k (Int.natCast_ne_zero.mpr hord_pos.ne')
        have hr_cast : (r : ℤ) = k % (orderOf g : ℤ) := Int.toNat_of_nonneg hr_nonneg
        rw [← zpow_natCast, hr_cast, zpow_mod_orderOf]
      refine ⟨⟨cyclotomicUnit p hp3 a, cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 a⟩, ?_, rfl⟩
      rw [← hgr]
      exact hgen_pow r
    · intro t ht
      have htC : t ∈ C := ((cyclotomicUnitSubgroup_le_iff hp3).mp le_rfl).2 ht
      refine ⟨⟨t, htC⟩, ?_, rfl⟩
      have h1 : (QuotientGroup.mk ⟨t, htC⟩ : modPowQuot C M) = 1 := by
        rw [QuotientGroup.eq_one_iff, mem_powSubgroup_iff]
        have hpow : t ^ M = t :=
          congrArg (Subtype.val : NumberField.Units.torsion (realCyclotomicField p) →
            (𝓞 (realCyclotomicField p))ˣ) (torsion_pow_odd_eq_self hModd ⟨t, ht⟩)
        exact ⟨⟨t, htC⟩, Subtype.ext hpow⟩
      change (QuotientGroup.mk ⟨t, htC⟩ : modPowQuot C M) ∈ Sgen
      rw [h1]; exact Sgen.one_mem
  rw [Subgroup.eq_top_iff']
  intro q
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨c', hc', heq⟩ := hC_le c.2
  have : c' = c := Subtype.ext heq
  rw [← this]
  exact hc'

/-- The `i`-th Teichmüller idempotent projector on `C⁺ ⧸ (C⁺)^(p ^ m)`. -/
private noncomputable def projModPowCyclo (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (m i : ℕ) :
    modPowQuot (cyclotomicUnitSubgroup p hp3) (p ^ m) →*
      modPowQuot (cyclotomicUnitSubgroup p hp3) (p ^ m) :=
  { toFun := fun x ↦ ∏ σ : Gal(realCyclotomicField p/ℚ),
      (actModPowCyclo p hp3 (p ^ m) σ x) ^ (kolyIdempCoeff p hp3 m i σ).val
    map_one' := by simp
    map_mul' := fun x y ↦ by simp [mul_pow, Finset.prod_mul_distrib] }

private lemma projModPowCyclo_act {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (m i : ℕ)
    (τ : Gal(realCyclotomicField p/ℚ))
    (x : modPowQuot (cyclotomicUnitSubgroup p hp3) (p ^ m)) :
    projModPowCyclo p hp3 m i (actModPowCyclo p hp3 (p ^ m) τ x) =
      (projModPowCyclo p hp3 m i x) ^
        (((galRealTeichmullerSq p m hp3 τ) ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)).val := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  let ωτ : (ZMod (p ^ m))ˣ := (galRealTeichmullerSq p m hp3 τ) ^ i
  dsimp only [projModPowCyclo, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← Finset.prod_pow]
  let g : Gal(realCyclotomicField p/ℚ) → modPowQuot (cyclotomicUnitSubgroup p hp3) (p ^ m) :=
    fun σ ↦ (actModPowCyclo p hp3 (p ^ m) σ x) ^ (kolyIdempCoeff p hp3 m i (σ * τ⁻¹)).val
  refine (Fintype.prod_equiv (Equiv.mulRight τ) _ g fun σ ↦ ?_).trans ?_
  · dsimp only [g, Equiv.coe_mulRight]
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_right]
  · refine Finset.prod_congr rfl fun σ _ ↦ ?_
    dsimp only [g]
    rw [← pow_mul]
    have hmod : (kolyIdempCoeff p hp3 m i (σ * τ⁻¹) : ZMod (p ^ m)) =
        kolyIdempCoeff p hp3 m i σ * (ωτ : ZMod (p ^ m)) := by
      rw [IsMulCommutative.is_comm.comm σ τ⁻¹, kolyIdempCoeff_mul, map_inv, inv_pow, inv_inv]
      ring
    refine pow_eq_pow_of_modEq ?_ (modPowQuot_pow_eq_one (p ^ m) _)
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hmod

private lemma projModPowCyclo_eq_self_of_mem_eigenspace {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) {x : modPowQuot (cyclotomicUnitSubgroup p hp3) (p ^ m)}
    (hx : x ∈ realGalEigenspace p hp3 (actModPowCyclo p hp3 (p ^ m)) i) :
    projModPowCyclo p hp3 m i x = x := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hact := (mem_realGalEigenspace_iff_of_pow_eq_one hp3 hm
    (modPowQuot_pow_eq_one (p ^ m) x)).mp hx
  dsimp only [projModPowCyclo, MonoidHom.coe_mk, OneHom.coe_mk]
  have hterms : ∀ σ : Gal(realCyclotomicField p/ℚ),
      (actModPowCyclo p hp3 (p ^ m) σ x) ^ (kolyIdempCoeff p hp3 m i σ).val =
        x ^ ((((galRealTeichmullerSq p m hp3 σ) ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)).val *
          (kolyIdempCoeff p hp3 m i σ).val) := fun σ ↦ by
    rw [hact σ, ← pow_mul]
  simp_rw [hterms]
  rw [Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [← pow_one x]
  refine pow_eq_pow_of_modEq ?_ (modPowQuot_pow_eq_one (p ^ m) x)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_one]
  simp_rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  exact sum_galRealTeichmullerSq_mul_kolyIdempCoeff hp3 m i

private lemma card_eigenspace_modPowCyclo {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi_pos : 1 ≤ i) (hi_lt : i < (p - 1) / 2) :
    let x0 : modPowQuot (cyclotomicUnitSubgroup p hp3) (p ^ m) :=
      QuotientGroup.mk ⟨cyclotomicUnit p hp3 (kummerPrimitiveRoot p),
        cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 _⟩
    realGalEigenspace p hp3 (actModPowCyclo p hp3 (p ^ m)) i =
      Subgroup.zpowers (projModPowCyclo p hp3 m i x0) ∧
      Nat.card (realGalEigenspace p hp3 (actModPowCyclo p hp3 (p ^ m)) i) = p ^ m := by
  intro x0
  let C := cyclotomicUnitSubgroup p hp3
  let M := p ^ m
  have hModd : Odd M := (hp.out.odd_of_ne_two (by omega)).pow
  have hCM_card : Nat.card (modPowQuot C M) = M ^ ((p - 1) / 2 - 1) :=
    card_modPowQuot_cycloUnits hp3 hModd
  have hCM_fin : Finite (modPowQuot C M) :=
    Nat.finite_of_card_ne_zero (by rw [hCM_card]; exact pow_ne_zero _ hModd.pos.ne')
  have hle_zpow : ∀ j : ℕ,
      realGalEigenspace p hp3 (actModPowCyclo p hp3 M) j ≤
        Subgroup.zpowers (projModPowCyclo p hp3 m j x0) := by
    intro j y hy
    have hmap_le : (⊤ : Subgroup (modPowQuot C M)).map (projModPowCyclo p hp3 m j) ≤
        Subgroup.zpowers (projModPowCyclo p hp3 m j x0) := by
      rw [← closure_gal_kummerPrimRoot_eq_top hp3 hModd, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      rw [projModPowCyclo_act hp3 m j σ x0]
      exact Subgroup.npow_mem_zpowers _ _
    have hy_mem : projModPowCyclo p hp3 m j y ∈
        (⊤ : Subgroup (modPowQuot C M)).map (projModPowCyclo p hp3 m j) :=
      ⟨y, Subgroup.mem_top y, rfl⟩
    rw [projModPowCyclo_eq_self_of_mem_eigenspace hp3 hm j hy] at hy_mem
    exact hmap_le hy_mem
  have hcard_le : ∀ j : ℕ,
      Nat.card (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) j) ≤ M := by
    intro j
    calc Nat.card (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) j)
        ≤ Nat.card (Subgroup.zpowers (projModPowCyclo p hp3 m j x0)) :=
          Subgroup.card_le_of_le (hle_zpow j)
      _ = orderOf (projModPowCyclo p hp3 m j x0) := Nat.card_zpowers _
      _ ≤ M := Nat.le_of_dvd hModd.pos (orderOf_dvd_of_pow_eq_one (modPowQuot_pow_eq_one M _))
  -- Compare the product of all eigenspace orders over `1 ≤ j < (p - 1) / 2` with `M ^ (d - 1)`.
  let d := (p - 1) / 2
  have hd_pos : 1 ≤ d := by omega
  have hprim_top : pPrimarySubgroup p (modPowQuot C M) = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    rw [mem_pPrimarySubgroup_iff]
    exact ⟨m, modPowQuot_pow_eq_one M x⟩
  have hcard_prim : Nat.card (pPrimarySubgroup p (modPowQuot C M)) = M ^ (d - 1) := by
    rw [hprim_top, Nat.card_congr Subgroup.topEquiv.toEquiv, hCM_card]
  have hzero_sub : Subsingleton (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) 0) :=
    subsingleton_realGalEigenspace_zero_of_prod_eq_one hp3 _ (prod_actModPowCyclo_eq_one hp3 hModd)
  have hzero_card : Nat.card (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) 0) = 1 := by
    have : Unique (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) 0) :=
      uniqueOfSubsingleton ⟨1, one_mem _⟩
    exact Nat.card_unique
  have hprod_eq : ∏ j ∈ Finset.Ico 1 d,
      Nat.card (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) j) =
      ∏ _j ∈ Finset.Ico 1 d, M := by
    rw [Finset.prod_const, Nat.card_Ico, ← hcard_prim,
      card_pPrimarySubgroup_eq_prod_card_realGalEigenspace hp3 (actModPowCyclo p hp3 M)]
    have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.prod_insert (by simp), hzero_card, one_mul]
  have hcard_eq : Nat.card (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) i) = M := by
    refine le_antisymm (hcard_le i) ?_
    by_contra hlt
    push Not at hlt
    have hi_mem : i ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨hi_pos, hi_lt⟩
    have hrest_le : ∏ j ∈ (Finset.Ico 1 d).erase i,
        Nat.card (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) j) ≤
        ∏ _j ∈ (Finset.Ico 1 d).erase i, M :=
      Finset.prod_le_prod fun j _ ↦ hcard_le j
    have hrest_pos : 0 < ∏ _j ∈ (Finset.Ico 1 d).erase i, M :=
      Finset.prod_pos fun _ _ ↦ hModd.pos
    have hlt_prod : ∏ j ∈ Finset.Ico 1 d,
        Nat.card (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) j) <
        ∏ _j ∈ Finset.Ico 1 d, M := by
      rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hi_mem]
      calc Nat.card (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) i) *
            ∏ j ∈ (Finset.Ico 1 d).erase i,
              Nat.card (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) j)
          ≤ Nat.card (realGalEigenspace p hp3 (actModPowCyclo p hp3 M) i) *
            ∏ _j ∈ (Finset.Ico 1 d).erase i, M := Nat.mul_le_mul_left _ hrest_le
        _ < M * ∏ _j ∈ (Finset.Ico 1 d).erase i, M := Nat.mul_lt_mul_of_pos_right hlt hrest_pos
    exact hlt_prod.ne hprod_eq
  refine ⟨?_, hcard_eq⟩
  have hzpow_card : Nat.card (Subgroup.zpowers (projModPowCyclo p hp3 m i x0)) = M := by
    refine le_antisymm ?_ ?_
    · rw [Nat.card_zpowers]
      exact Nat.le_of_dvd hModd.pos (orderOf_dvd_of_pow_eq_one (modPowQuot_pow_eq_one M _))
    · rw [← hcard_eq]
      exact Subgroup.card_le_of_le (hle_zpow i)
  exact Subgroup.eq_of_le_of_card_ge (hle_zpow i) (by rw [hcard_eq, hzpow_card])

/-! ### 4. Main Theorem: Exact Order of `kolyKappaEig` at `S = ∅` -/

private lemma modPowQuot_mk_prod {G : Type*} [CommGroup G] (M : ℕ) {ι : Type*}
    (s : Finset ι) (f : ι → G) :
    (QuotientGroup.mk (∏ i ∈ s, f i) : modPowQuot G M) =
      ∏ i ∈ s, (QuotientGroup.mk (f i) : modPowQuot G M) :=
  map_prod (QuotientGroup.mk' (powSubgroup G M)) f s

private lemma card_ker_modPowCyclo_eigenspace {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) {i : ℕ}
    (hB_pow : ∀ x ∈ realGalEigenspace p hp3 (realUnitQuotAction p hp3) i, x ^ (p ^ m) = 1) :
    Nat.card ((modPowQuotMap (cyclotomicUnitSubgroup p hp3).subtype (p ^ m)).comp
      (realGalEigenspace p hp3 (actModPowCyclo p hp3 (p ^ m)) i).subtype).ker =
      Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) i) := by
  let Kp := realCyclotomicField p
  let E := (𝓞 Kp)ˣ
  let C := cyclotomicUnitSubgroup p hp3
  let M := p ^ m
  have hMpos : 1 ≤ M := Nat.one_le_pow m p hp.out.pos
  let CMi := realGalEigenspace p hp3 (actModPowCyclo p hp3 M) i
  let Bi := realGalEigenspace p hp3 (realUnitQuotAction p hp3) i
  let φ : modPowQuot C M →* modPowQuot E M := modPowQuotMap C.subtype M
  let φi : CMi →* modPowQuot E M := φ.comp CMi.subtype
  let toKer : Bi → φi.ker := fun b ↦
    let kb : (powMonoidHom M : (E ⧸ C) →* _).ker := ⟨b.1, hB_pow b.1 b.2⟩
    let y := kerModPowCycloHom hp3 M kb
    have hy_mem : y.1 ∈ CMi := by
      rw [mem_realGalEigenspace_iff_of_pow_eq_one hp3 hm (modPowQuot_pow_eq_one M y.1)]
      intro σ
      have hkbσ : realUnitQuotAction p hp3 σ kb.1 ∈ (powMonoidHom M).ker := by
        change (realUnitQuotAction p hp3 σ kb.1) ^ M = 1
        rw [← map_pow, pow_eq_one_of_mem_ker kb.2, map_one]
      rw [kerModPowCycloHom_gal hp3 σ kb hkbσ]
      have hactb := (mem_realGalEigenspace_iff_of_pow_eq_one hp3 hm (hB_pow b.1 b.2)).mp b.2 σ
      have hsub : (⟨realUnitQuotAction p hp3 σ kb.1, hkbσ⟩ :
            (powMonoidHom M : (E ⧸ C) →* _).ker) =
          kb ^ (((galRealTeichmullerSq p m hp3 σ) ^ i : (ZMod M)ˣ) : ZMod M).val := by
        apply Subtype.ext
        rw [Subgroup.coe_pow]
        exact hactb
      rw [hsub, map_pow, Subgroup.coe_pow]
    ⟨⟨y.1, hy_mem⟩, y.2⟩
  have hbij := kerModPowCycloHom_bijective hp3 hMpos
  have htoKer_bij : Function.Bijective toKer := by
    constructor
    · intro b₁ b₂ h
      have h1 : (kerModPowCycloHom hp3 M ⟨b₁.1, hB_pow b₁.1 b₁.2⟩).1 =
          (kerModPowCycloHom hp3 M ⟨b₂.1, hB_pow b₂.1 b₂.2⟩).1 :=
        congrArg (fun z : φi.ker ↦ z.1.1) h
      have h2 := hbij.1 (Subtype.ext h1)
      exact Subtype.ext (congrArg (fun z : (powMonoidHom M : (E ⧸ C) →* _).ker ↦ z.1) h2)
    · rintro ⟨⟨y, hyCMi⟩, hyker⟩
      obtain ⟨kb, hkb_eq⟩ := hbij.2 ⟨y, hyker⟩
      have hkb_val : (kerModPowCycloHom hp3 M kb).1 = y := congrArg Subtype.val hkb_eq
      have hkb_Bi : kb.1 ∈ Bi := by
        rw [mem_realGalEigenspace_iff_of_pow_eq_one hp3 hm kb.2]
        intro σ
        have hkbσ : realUnitQuotAction p hp3 σ kb.1 ∈ (powMonoidHom M).ker := by
          change (realUnitQuotAction p hp3 σ kb.1) ^ M = 1
          rw [← map_pow, pow_eq_one_of_mem_ker kb.2, map_one]
        have h1 := kerModPowCycloHom_gal hp3 σ kb hkbσ
        rw [hkb_val] at h1
        have hacty := (mem_realGalEigenspace_iff_of_pow_eq_one hp3 hm
          (modPowQuot_pow_eq_one M y)).mp hyCMi σ
        have h2 : kerModPowCycloHom hp3 M ⟨realUnitQuotAction p hp3 σ kb.1, hkbσ⟩ =
            kerModPowCycloHom hp3 M
              (kb ^ (((galRealTeichmullerSq p m hp3 σ) ^ i : (ZMod M)ˣ) : ZMod M).val) := by
          apply Subtype.ext
          rw [← h1, hacty, map_pow, Subgroup.coe_pow, hkb_val]
        have h3 := congrArg (fun z : (powMonoidHom M : (E ⧸ C) →* _).ker ↦ z.1) (hbij.1 h2)
        simpa [Subgroup.coe_pow] using h3
      refine ⟨⟨kb.1, hkb_Bi⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact hkb_val
  exact (Nat.card_congr (Equiv.ofBijective toKer htoKer_bij)).symm

private lemma kolyKappaEig_empty_modPow_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    let Kp := realCyclotomicField p
    let C := cyclotomicUnitSubgroup p hp3
    let x0 : modPowQuot C (p ^ m) :=
      QuotientGroup.mk ⟨cyclotomicUnit p hp3 (kummerPrimitiveRoot p),
        cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 _⟩
    let φ : modPowQuot C (p ^ m) →* modPowQuot (𝓞 Kp)ˣ (p ^ m) :=
      modPowQuotMap C.subtype (p ^ m)
    let ιE : modPowQuot (𝓞 Kp)ˣ (p ^ m) →* modPowQuot Kpˣ (p ^ m) :=
      modPowQuotMap (Units.map (algebraMap (𝓞 Kp) Kp).toMonoidHom) (p ^ m)
    (QuotientGroup.mk
      (kolyKappaEig hp3 (kummerPrimitiveRoot p) hm i (IsDistinctPrimeSet.empty p) (by simp)) :
        modPowQuot Kpˣ (p ^ m)) = ιE ((φ (projModPowCyclo p hp3 m i x0)) ^ 2) := by
  intro Kp C x0 φ ιE
  let M := p ^ m
  obtain ⟨u, hu⟩ := kolyKappaEig_empty_mod_pow hp3 (kummerPrimitiveRoot p) hm i
  have h1 : (QuotientGroup.mk
      (kolyKappaEig hp3 (kummerPrimitiveRoot p) hm i (IsDistinctPrimeSet.empty p) (by simp)) :
        modPowQuot Kpˣ M) =
      QuotientGroup.mk (kolyProject p hp3 m i
        (Units.map (algebraMap (𝓞 Kp) Kp).toMonoidHom
          ((cyclotomicUnit p hp3 (kummerPrimitiveRoot p)) ^ 2))) := by
    rw [← hu, QuotientGroup.mk_mul]
    have hu1 : (QuotientGroup.mk (u ^ M) : modPowQuot Kpˣ M) = 1 := by
      rw [QuotientGroup.eq_one_iff]; exact ⟨u, rfl⟩
    rw [hu1, mul_one]
  rw [h1, map_pow, kolyProject_pow, QuotientGroup.mk_pow, map_pow]
  congr 1
  rw [kolyProject_eq, modPowQuot_mk_prod]
  dsimp only [projModPowCyclo, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [QuotientGroup.mk_pow, map_pow, map_pow]
  congr 1

/-- **Exact order of the base Kolyvagin class `κ_i(∅)`**: if `p ^ m` annihilates the
`ω_p^{2i}`-eigenspace `B_i` of `(𝓞 K⁺)ˣ ⧸ C⁺` (`1 ≤ i < (p - 1) / 2`), then
`|B_i| ∣ p ^ m` and the order of `[κ_i(∅)]` in `(K⁺)ˣ ⧸ ((K⁺)ˣ)^(p ^ m)` equals
`p ^ m / |B_i|`. -/
theorem orderOf_kolyKappaEig_empty {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi_pos : 1 ≤ i) (hi_lt : i < (p - 1) / 2)
    (hB_pow : ∀ x ∈ realGalEigenspace p hp3 (realUnitQuotAction p hp3) i, x ^ (p ^ m) = 1) :
    Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) i) ∣ p ^ m ∧
    orderOf (QuotientGroup.mk
      (kolyKappaEig hp3 (kummerPrimitiveRoot p) hm i (IsDistinctPrimeSet.empty p) (by simp)) :
        modPowQuot (realCyclotomicField p)ˣ (p ^ m)) =
      p ^ m / Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) i) := by
  let Kp := realCyclotomicField p
  let E := (𝓞 Kp)ˣ
  let C := cyclotomicUnitSubgroup p hp3
  let M := p ^ m
  have hModd : Odd M := (hp.out.odd_of_ne_two (by omega)).pow
  have hMpos : 1 ≤ M := hModd.pos
  have : Finite (E ⧸ C) := finite_realUnitQuot p hp3
  let x0 : modPowQuot C M :=
    QuotientGroup.mk ⟨cyclotomicUnit p hp3 (kummerPrimitiveRoot p),
      cyclotomicUnit_mem_cyclotomicUnitSubgroup hp3 _⟩
  let z0 : modPowQuot C M := projModPowCyclo p hp3 m i x0
  obtain ⟨hCMi_eq, hCMi_card⟩ := card_eigenspace_modPowCyclo hp3 hm hi_pos hi_lt
  let CMi := realGalEigenspace p hp3 (actModPowCyclo p hp3 M) i
  let Bi := realGalEigenspace p hp3 (realUnitQuotAction p hp3) i
  let φ : modPowQuot C M →* modPowQuot E M := modPowQuotMap C.subtype M
  let φi : CMi →* modPowQuot E M := φ.comp CMi.subtype
  have hker_card : Nat.card φi.ker = Nat.card Bi :=
    card_ker_modPowCyclo_eigenspace hp3 hm hB_pow
  have hrange_eq : φi.range = Subgroup.zpowers (φ z0) := by
    have hz0_mem : z0 ∈ CMi := by
      dsimp only [CMi]; rw [hCMi_eq]; exact Subgroup.mem_zpowers z0
    ext w
    simp only [MonoidHom.mem_range, Subgroup.mem_zpowers_iff, φi, MonoidHom.comp_apply,
      Subgroup.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      dsimp only [CMi] at hy
      rw [hCMi_eq, Subgroup.mem_zpowers_iff] at hy
      obtain ⟨k, rfl⟩ := hy
      exact ⟨k, (map_zpow φ z0 k).symm⟩
    · rintro ⟨k, rfl⟩
      refine ⟨⟨z0 ^ k, ?_⟩, map_zpow φ z0 k⟩
      dsimp only [CMi]; rw [hCMi_eq]
      exact Subgroup.zpow_mem_zpowers z0 k
  have hmul_card : orderOf (φ z0) * Nat.card Bi = M := by
    have hCMi_fin : Finite CMi :=
      Nat.finite_of_card_ne_zero (by rw [hCMi_card]; exact hModd.pos.ne')
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φi.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φi).toEquiv, hrange_eq,
      Nat.card_zpowers, hker_card, hCMi_card] at h1
    exact h1.symm
  have hdvd_Bi : Nat.card Bi ∣ M := ⟨orderOf (φ z0), by rw [mul_comm]; exact hmul_card.symm⟩
  have hord_φz0 : orderOf (φ z0) = M / Nat.card Bi := by
    have hBi_pos : 0 < Nat.card Bi := Nat.card_pos
    exact (Nat.div_eq_of_eq_mul_left hBi_pos hmul_card.symm).symm
  refine ⟨hdvd_Bi, ?_⟩
  let ιE : modPowQuot E M →* modPowQuot Kpˣ M :=
    modPowQuotMap (Units.map (algebraMap (𝓞 Kp) Kp).toMonoidHom) M
  have hιE_inj : Function.Injective ιE := modPowQuotMap_units_injective hMpos
  have hκ_eq := kolyKappaEig_empty_modPow_eq hp3 hm i
  have hord_dvd_M : orderOf (φ z0) ∣ M := orderOf_dvd_of_pow_eq_one (modPowQuot_pow_eq_one M _)
  have hcop2 : (orderOf (φ z0)).Coprime 2 :=
    Nat.Coprime.coprime_dvd_left hord_dvd_M (Nat.Coprime.symm
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
        obtain ⟨k, hk⟩ := hModd
        omega))
  rw [hκ_eq, orderOf_injective ιE hιE_inj, orderOf_pow' _ (by decide : 2 ≠ 0),
    hcop2.gcd_eq_one, Nat.div_one, hord_φz0]

end Iwasawa
