module

public import PaperLib.NumberTheory.ModularityLifting.CyclotomicEulerSystem
public import PaperLib.NumberTheory.ModularityLifting.TeichmullerEigenspace
public import TauCeti.RingTheory.ClassGroup.Basic

import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Additive Valuations, Residue Units, and Local Discrete-Log Maps

This module builds the valuation and residue-field infrastructure for Kolyvagin derivatives over
`realCyclotomicField p`:

* `addVal`: additive `v`-adic valuation on a number field `K`, with functoriality across towers
  (`addVal_liesOver`), field equivalences (`addVal_mapSpec`), and class-group factorization
  (`exists_pow_eq_prod_classGroupMk_of_dvd_addVal`).
* `kolyPrimRoot` and `kolyDlog`: canonical primitive root and discrete logarithm on `(ZMod q)ˣ`.
* `resUnit` and `resEquivZMod`: residue-field units for elements of valuation `0`, respecting
  field automorphisms, Frobenius, inertia, and extensions.
* `eulerPhi`: the total Galois-equivariant homomorphism `(realCyclotomicField p)ˣ → ZMod M`
  at primes `v ∣ q` (`p ∣ q - 1`, `M ∣ q - 1`), factoring through reduction modulo `v` after
  normalizing by the Galois-invariant uniformizer `q`.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField nonZeroDivisors

public section

namespace Iwasawa

/-! ### 1. Additive Valuations and Galois Action on Height-One Primes -/

/-- The additive `v`-adic valuation on a number field `K`, sending `x ≠ 0` to
`-WithZero.log (v.valuation K x) : ℤ` and `0` to `0`. -/
noncomputable def addVal {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  -WithZero.log (v.valuation K x)

@[simp]
lemma addVal_one {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    addVal v 1 = 0 := by
  simp [addVal]

@[simp]
lemma addVal_inv {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    addVal v x⁻¹ = -addVal v x := by
  simp [addVal, map_inv₀, WithZero.log_inv]

lemma addVal_mul {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    addVal v (x * y) = addVal v x + addVal v y := by
  simp only [addVal, map_mul]
  rw [WithZero.log_mul (mt (Valuation.zero_iff _).mp hx) (mt (Valuation.zero_iff _).mp hy), neg_add]

lemma addVal_div {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    addVal v (x / y) = addVal v x - addVal v y := by
  rw [div_eq_mul_inv, addVal_mul v hx (inv_ne_zero hy), addVal_inv, sub_eq_add_neg]

lemma addVal_pow {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : K) (n : ℕ) :
    addVal v (x ^ n) = (n : ℤ) * addVal v x := by
  simp only [addVal, map_pow, WithZero.log_pow, nsmul_eq_mul, mul_neg]

lemma addVal_zpow {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : K) (n : ℤ) :
    addVal v (x ^ n) = n * addVal v x := by
  simp only [addVal, map_zpow₀, WithZero.log_zpow, zsmul_eq_mul, Int.cast_id, mul_neg]

lemma addVal_prod {K ι : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    addVal v (∏ i ∈ s, f i) = ∑ i ∈ s, addVal v (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      addVal_mul v hf_a (Finset.prod_ne_zero_iff.mpr hf_s), ih hf_s]

lemma addVal_of_int {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {a : 𝓞 K} (ha : a ≠ 0) :
    addVal v (algebraMap (𝓞 K) K a) = (multiplicity v.asIdeal (Ideal.span {a}) : ℤ) := by
  rw [addVal, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ha,
    WithZero.log_exp, neg_neg]

lemma addVal_eq_zero_of_isUnit {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
    addVal v (algebraMap (𝓞 K) K (u : 𝓞 K)) = 0 := by
  rw [addVal, v.valuation_of_algebraMap, v.intValuation_eq_one_iff.mpr
    (fun hmem ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem u.isUnit)),
    WithZero.log_one, neg_zero]

lemma addVal_nonneg_of_int {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (a : 𝓞 K) : 0 ≤ addVal v (algebraMap (𝓞 K) K a) := by
  by_cases ha : a = 0
  · subst ha; simp [addVal]
  · rw [addVal_of_int v ha]; exact Int.natCast_nonneg _

lemma valuation_eq_exp_neg_addVal {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-addVal v x) := by
  rw [addVal, neg_neg, WithZero.exp_log (mt (Valuation.zero_iff _).mp hx)]

lemma addVal_eq_zero_iff_valuation_eq_one {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    addVal v x = 0 ↔ v.valuation K x = 1 := by
  rw [valuation_eq_exp_neg_addVal v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

lemma addVal_nonneg_iff_valuation_le_one {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    0 ≤ addVal v x ↔ v.valuation K x ≤ 1 := by
  rw [valuation_eq_exp_neg_addVal v hx, ← WithZero.exp_zero, WithZero.exp_le_exp,
    Left.neg_nonpos_iff]

lemma addVal_liesOver {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra (𝓞 K) (𝓞 L)] [IsScalarTower (𝓞 K) K L] [IsScalarTower (𝓞 K) (𝓞 L) L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (x : K) :
    addVal w (algebraMap K L x) = (w.asIdeal.ramificationIdx (𝓞 K) : ℤ) * addVal v x := by
  have : Module.IsTorsionFree (𝓞 K) (𝓞 L) :=
    Module.IsTorsionFree.of_smul_eq_zero fun {r} {m} hrm ↦ by
      have hL : algebraMap (𝓞 K) L r * algebraMap (𝓞 L) L m = 0 := by
        have h1 := congrArg (algebraMap (𝓞 L) L) hrm
        rw [Algebra.smul_def, map_mul, map_zero, ← IsScalarTower.algebraMap_apply] at h1
        exact h1
      rcases mul_eq_zero.mp hL with hr | hm
      · left
        rw [IsScalarTower.algebraMap_apply (𝓞 K) K L] at hr
        exact FaithfulSMul.algebraMap_injective (𝓞 K) K
          ((algebraMap K L).injective (hr.trans (map_zero _).symm))
      · right
        exact FaithfulSMul.algebraMap_injective (𝓞 L) L (hm.trans (map_zero _).symm)
  rw [addVal, ← v.valuation_liesOver L w x, WithZero.log_pow, nsmul_eq_mul, addVal, mul_neg]

lemma addVal_natCast_prime {K : Type*} [Field K] [NumberField K] {q : ℕ} (hq : q.Prime)
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    addVal v (q : K) = (v.asIdeal.ramificationIdx ℤ : ℤ) := by
  have hqO : (q : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hcast : (q : K) = algebraMap (𝓞 K) K (q : 𝓞 K) := by simp
  rw [hcast, addVal_of_int v hqO]
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(q : ℤ)}) =
      Ideal.span {(q : 𝓞 K)} := by simp [Ideal.map_span]
  rw [← hmap, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(q : ℤ)})
    v.asIdeal (by rw [hmap]; simpa [Ideal.span_singleton_eq_bot] using hqO)]

/-- Transport a height-one prime ideal along a ring equivalence `e : K ≃+* L` of number fields. -/
noncomputable def mapSpec {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 L) :=
  let eO : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  { asIdeal := v.asIdeal.map eO.toRingHom
    isPrime := Ideal.map_isPrime_of_equiv eO
    ne_bot := fun hbot ↦ v.ne_bot (by
      rw [eq_bot_iff]
      intro a ha
      have h0 : eO a = 0 := by
        have hmem : eO a ∈ (⊥ : Ideal (𝓞 L)) := hbot ▸ Ideal.mem_map_of_mem eO.toRingHom ha
        exact Ideal.mem_bot.mp hmem
      exact Ideal.mem_bot.mpr (eO.injective (h0.trans (map_zero eO).symm))) }

@[simp]
lemma mapSpec_asIdeal {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) :
    (mapSpec e v).asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv e).toRingHom := by
  rfl

lemma mapSpec_id {K : Type*} [Field K] (v : HeightOneSpectrum (𝓞 K)) :
    mapSpec (RingEquiv.refl K) v = v := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [mapSpec_asIdeal]
  let eO := RingOfIntegers.mapRingEquiv (RingEquiv.refl K)
  refine Ideal.ext fun a ↦ ?_
  rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
  constructor
  · rintro ⟨x, hx, hxa⟩
    have : x = a := RingOfIntegers.coe_injective (congrArg Subtype.val hxa)
    exact this ▸ hx
  · intro ha
    exact ⟨a, ha, RingOfIntegers.coe_injective rfl⟩

lemma mapSpec_trans {K L M : Type*} [Field K] [Field L] [Field M]
    (e₁ : K ≃+* L) (e₂ : L ≃+* M) (v : HeightOneSpectrum (𝓞 K)) :
    mapSpec (e₁.trans e₂) v = mapSpec e₂ (mapSpec e₁ v) := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  have hcomp : (RingOfIntegers.mapRingEquiv (e₁.trans e₂)).toRingHom =
      (RingOfIntegers.mapRingEquiv e₂).toRingHom.comp
        (RingOfIntegers.mapRingEquiv e₁).toRingHom := by
    ext x; rfl
  simp only [mapSpec_asIdeal, hcomp, Ideal.map_map]

lemma mapSpec_symm {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) :
    mapSpec e.symm (mapSpec e v) = v := by
  rw [← mapSpec_trans, RingEquiv.self_trans_symm, mapSpec_id]

lemma mapSpec_liesOver_int {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (q : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    (mapSpec e v).asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := by
  let eO := RingOfIntegers.mapRingEquiv e
  constructor
  rw [Ideal.under_def]
  have h1 : v.asIdeal.under ℤ = Ideal.span {(q : ℤ)} :=
    (v.asIdeal.over_def (Ideal.span {(q : ℤ)})).symm
  refine Ideal.ext fun z ↦ ?_
  rw [← h1, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, mapSpec_asIdeal,
    Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
  constructor
  · intro hz
    exact ⟨algebraMap ℤ (𝓞 K) z, hz, map_intCast eO z⟩
  · rintro ⟨x, hx, hxz⟩
    have : x = algebraMap ℤ (𝓞 K) z := eO.injective (hxz.trans (map_intCast eO z).symm)
    exact this ▸ hx

lemma mapSpec_natCast_not_mem {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ}
    (h : (ℓ : 𝓞 K) ∉ v.asIdeal) :
    (ℓ : 𝓞 L) ∉ (mapSpec e v).asIdeal := by
  let eO := RingOfIntegers.mapRingEquiv e
  intro hmem
  rw [mapSpec_asIdeal, Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective] at hmem
  obtain ⟨x, hx, hxe⟩ := hmem
  have : x = ℓ := eO.injective (hxe.trans (map_natCast eO ℓ).symm)
  exact h (this ▸ hx)

lemma intValuation_mapSpec {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    (mapSpec e v).intValuation (RingOfIntegers.mapRingEquiv e a) = v.intValuation a := by
  let eO := RingOfIntegers.mapRingEquiv e
  by_cases ha : a = 0
  · subst ha; simp
  have hea : eO a ≠ 0 := fun h ↦ ha (eO.injective (h.trans (map_zero eO).symm))
  have hle_iff : ∀ k : ℕ,
      (mapSpec e v).intValuation (eO a) ≤ WithZero.exp (-(k : ℤ)) ↔
        v.intValuation a ≤ WithZero.exp (-(k : ℤ)) := by
    intro k
    rw [intValuation_le_pow_iff_mem, intValuation_le_pow_iff_mem, mapSpec_asIdeal,
      ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
    exact ⟨fun ⟨x, hx, hxa⟩ ↦ eO.injective hxa ▸ hx, fun ha' ↦ ⟨a, ha', rfl⟩⟩
  rw [v.intValuation_eq_exp_neg_multiplicity ha,
    (mapSpec e v).intValuation_eq_exp_neg_multiplicity hea] at hle_iff ⊢
  set k₁ := multiplicity (mapSpec e v).asIdeal (Ideal.span {eO a})
  set k₂ := multiplicity v.asIdeal (Ideal.span {a})
  have h1 : k₂ ≤ k₁ := by
    have := (hle_iff k₂).mpr (by rw [WithZero.exp_le_exp])
    rw [WithZero.exp_le_exp, neg_le_neg_iff] at this
    exact_mod_cast this
  have h2 : k₁ ≤ k₂ := by
    have := (hle_iff k₁).mp (by rw [WithZero.exp_le_exp])
    rw [WithZero.exp_le_exp, neg_le_neg_iff] at this
    exact_mod_cast this
  rw [le_antisymm h2 h1]

lemma addVal_mapSpec {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    addVal (mapSpec e v) (e x) = addVal v x := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  by_cases hn : n = 0
  · subst hn; simp [addVal]
  have hnK : algebraMap (𝓞 K) K n ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne_iff.mpr hn
  have hdK : algebraMap (𝓞 K) K d ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  let eO := RingOfIntegers.mapRingEquiv e
  have he_map : ∀ a : 𝓞 K, e (algebraMap (𝓞 K) K a) = algebraMap (𝓞 L) L (eO a) := fun _ ↦ rfl
  have hen : algebraMap (𝓞 L) L (eO n) ≠ 0 := by rw [← he_map]; exact (map_ne_zero e).mpr hnK
  have hed : algebraMap (𝓞 L) L (eO d) ≠ 0 := by rw [← he_map]; exact (map_ne_zero e).mpr hdK
  rw [map_div₀, he_map, he_map, addVal_div _ hen hed, addVal_div _ hnK hdK]
  dsimp only [addVal, eO]
  rw [valuation_of_algebraMap, valuation_of_algebraMap, valuation_of_algebraMap,
    valuation_of_algebraMap, intValuation_mapSpec, intValuation_mapSpec]

lemma addVal_eq_count {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : Kˣ) :
    addVal v (x : K) =
      FractionalIdeal.count K v (toPrincipalIdeal (𝓞 K) K x : FractionalIdeal (𝓞 K)⁰ K) :=
  (FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K v x).symm

/-- If `M ∣ addVal v x` for every height-one prime `v ∉ T`, then `∏ v ∈ T, [v]^{addVal v x}` is
an `M`-th power in `ClassGroup (𝓞 K)`. -/
theorem exists_pow_eq_prod_classGroupMk_of_dvd_addVal {K : Type*} [Field K] [NumberField K]
    (T : Finset (HeightOneSpectrum (𝓞 K))) (M : ℕ) (x : Kˣ)
    (hdiv : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ T → (M : ℤ) ∣ addVal v (x : K)) :
    ∃ c : ClassGroup (𝓞 K),
      ∏ v ∈ T, v.classGroupMk ^ addVal v (x : K) = c ^ (M : ℤ) := by
  classical
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := toPrincipalIdeal (𝓞 K) K x
  have hfin := FractionalIdeal.hasFiniteMulSupport_zpow_count (I : FractionalIdeal (𝓞 K)⁰ K)
    (·.unitOfPrime K)
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hfin.toFinset ∪ T
  have hI_prod : I = ∏ v ∈ S, v.unitOfPrime K ^ addVal v (x : K) := by
    rw [FractionalIdeal.finprod_unitOfPrime_zpow_count I,
      finprod_eq_prod_of_mulSupport_toFinset_subset _ hfin Finset.subset_union_left]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    congr 1
    exact (addVal_eq_count v x).symm
  have hsplit : I = (∏ v ∈ T, v.unitOfPrime K ^ addVal v (x : K)) *
      (∏ v ∈ S \ T, v.unitOfPrime K ^ (addVal v (x : K) / (M : ℤ))) ^ (M : ℤ) := by
    rw [hI_prod, ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hfin.toFinset) (s₂ := T)),
      mul_comm, show (hfin.toFinset ∪ T) \ T = S \ T from rfl, ← Finset.prod_zpow]
    congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [← zpow_mul, Int.ediv_mul_cancel (hdiv v (Finset.mem_sdiff.mp hv).2)]
  have h1 := congrArg (ClassGroup.mk K) hsplit
  rw [ClassGroup.mk_toPrincipalIdeal, map_mul, map_prod, map_zpow] at h1
  have hmk : ∀ v : HeightOneSpectrum (𝓞 K),
      ClassGroup.mk K (v.unitOfPrime K ^ addVal v (x : K)) =
        v.classGroupMk ^ addVal v (x : K) := by
    intro v
    rw [map_zpow, v.classGroupMk_eq_mk K]
    congr 1; exact congrArg (ClassGroup.mk K) (Units.ext (v.coe_unitOfPrime K))
  simp_rw [hmk] at h1
  let c₀ : ClassGroup (𝓞 K) :=
    ClassGroup.mk K (∏ v ∈ S \ T, v.unitOfPrime K ^ (addVal v (x : K) / (M : ℤ)))
  refine ⟨c₀⁻¹, ?_⟩
  rw [inv_zpow, eq_inv_of_mul_eq_one_left h1.symm]

/-! ### 2. Canonical Primitive Root and Discrete Logarithm on `(ZMod q)ˣ` -/

/-- A chosen generator (primitive root) of the cyclic group `(ZMod q)ˣ` for prime `q`. -/
noncomputable def kolyPrimRoot (q : ℕ) (hq : q.Prime) : (ZMod q)ˣ :=
  let : Fact q.Prime := ⟨hq⟩
  (IsCyclic.exists_generator (α := (ZMod q)ˣ)).choose

lemma kolyPrimRoot_mem_zpowers (q : ℕ) (hq : q.Prime) (c : (ZMod q)ˣ) :
    c ∈ Subgroup.zpowers (kolyPrimRoot q hq) := by
  have : Fact q.Prime := ⟨hq⟩
  exact (IsCyclic.exists_generator (α := (ZMod q)ˣ)).choose_spec c

lemma orderOf_kolyPrimRoot (q : ℕ) (hq : q.Prime) :
    orderOf (kolyPrimRoot q hq) = q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers (kolyPrimRoot_mem_zpowers q hq),
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]

/-- Discrete logarithm `(ZMod q)ˣ ≃ Fin (q - 1)` with respect to `kolyPrimRoot q hq`. -/
noncomputable def kolyDlog (q : ℕ) (hq : q.Prime) : (ZMod q)ˣ ≃ Fin (q - 1) :=
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let g := kolyPrimRoot q hq
  let f : Fin (q - 1) → (ZMod q)ˣ := fun i ↦ g ^ i.val
  have hinj : Function.Injective f := fun i j hij ↦ by
    have hmod := (pow_eq_pow_iff_modEq (x := g)).mp hij
    rw [orderOf_kolyPrimRoot q hq] at hmod
    exact Fin.ext (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
      exact hmod)
  have hcard : Fintype.card (Fin (q - 1)) = Fintype.card (ZMod q)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime hq]
  (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)).symm

@[simp]
lemma kolyPrimRoot_pow_dlog (q : ℕ) (hq : q.Prime) (c : (ZMod q)ˣ) :
    (kolyPrimRoot q hq) ^ (kolyDlog q hq c).val = c :=
  (kolyDlog q hq).symm.apply_symm_apply c

@[simp]
lemma kolyDlog_one (q : ℕ) (hq : q.Prime) :
    (kolyDlog q hq 1).val = 0 := by
  have h1 : (kolyPrimRoot q hq) ^ (kolyDlog q hq 1).val = (kolyPrimRoot q hq) ^ 0 := by
    rw [kolyPrimRoot_pow_dlog, pow_zero]
  have hmod := (pow_eq_pow_iff_modEq (x := kolyPrimRoot q hq)).mp h1
  rw [orderOf_kolyPrimRoot q hq, Nat.ModEq, Nat.mod_eq_of_lt (kolyDlog q hq 1).isLt,
    Nat.zero_mod] at hmod
  exact hmod

lemma kolyDlog_mul_modEq (q : ℕ) (hq : q.Prime) (c₁ c₂ : (ZMod q)ˣ) :
    (kolyDlog q hq (c₁ * c₂)).val ≡
      (kolyDlog q hq c₁).val + (kolyDlog q hq c₂).val [MOD q - 1] := by
  have hpow : (kolyPrimRoot q hq) ^ (kolyDlog q hq (c₁ * c₂)).val =
      (kolyPrimRoot q hq) ^ ((kolyDlog q hq c₁).val + (kolyDlog q hq c₂).val) := by
    rw [pow_add, kolyPrimRoot_pow_dlog, kolyPrimRoot_pow_dlog, kolyPrimRoot_pow_dlog]
  have hmod := (pow_eq_pow_iff_modEq (x := kolyPrimRoot q hq)).mp hpow
  rwa [orderOf_kolyPrimRoot q hq] at hmod

lemma kolyDlog_cast_mul {M q : ℕ} (hq : q.Prime) (hMq : M ∣ q - 1) (c₁ c₂ : (ZMod q)ˣ) :
    ((kolyDlog q hq (c₁ * c₂)).val : ZMod M) =
      ((kolyDlog q hq c₁).val : ZMod M) + ((kolyDlog q hq c₂).val : ZMod M) := by
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  exact (kolyDlog_mul_modEq q hq c₁ c₂).of_dvd hMq

lemma kolyDlog_cast_pow {M q : ℕ} (hq : q.Prime) (hMq : M ∣ q - 1) (c : (ZMod q)ˣ) (n : ℕ) :
    ((kolyDlog q hq (c ^ n)).val : ZMod M) = (n : ZMod M) * ((kolyDlog q hq c).val : ZMod M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, kolyDlog_cast_mul hq hMq, ih, Nat.cast_succ]; ring

lemma kolyDlog_cast_eq_zero_iff_exists_pow {M q : ℕ} (hq : q.Prime) (hMq : M ∣ q - 1)
    (c : (ZMod q)ˣ) :
    ((kolyDlog q hq c).val : ZMod M) = 0 ↔ ∃ y : (ZMod q)ˣ, y ^ M = c := by
  constructor
  · intro h0
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ M).mp h0
    refine ⟨(kolyPrimRoot q hq) ^ k, ?_⟩
    rw [← pow_mul, mul_comm k M, ← hk, kolyPrimRoot_pow_dlog]
  · rintro ⟨y, rfl⟩
    rw [kolyDlog_cast_pow hq hMq, ZMod.natCast_self, zero_mul]

/-! ### 3. Residue Units and Residue-Field Equivalence to `ZMod q` -/

/-- The unit in `𝓞 K ⧸ v.asIdeal` represented by `x : Kˣ` with `addVal v x = 0`. -/
noncomputable def resUnit {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) (hv : addVal v (x : K) = 0) :
    (𝓞 K ⧸ v.asIdeal)ˣ :=
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hle : v.valuation K (x : K) ≤ 1 :=
    (addVal_nonneg_iff_valuation_le_one v x.ne_zero).mp (le_of_eq hv.symm)
  let ex := v.exists_primeCompl_mul_eq_of_integer (x : K) hle
  let n : 𝓞 K := ex.choose
  let d : v.asIdeal.primeCompl := ex.choose_spec.choose
  have hnd : (x : K) * algebraMap (𝓞 K) K d.1 = algebraMap (𝓞 K) K n := ex.choose_spec.choose_spec
  have hd_not : d.1 ∉ v.asIdeal := d.2
  have hn_not : n ∉ v.asIdeal := by
    rw [← v.intValuation_eq_one_iff, ← v.valuation_of_algebraMap (K := K)]
    change v.valuation K (algebraMap (𝓞 K) K n) = 1
    rw [← hnd, map_mul, (addVal_eq_zero_iff_valuation_eq_one v x.ne_zero).mp hv, one_mul,
      v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
    exact hd_not
  have hq_ne : Ideal.Quotient.mk v.asIdeal n / Ideal.Quotient.mk v.asIdeal d.1 ≠ 0 :=
    div_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hn_not)
      (mt Ideal.Quotient.eq_zero_iff_mem.mp hd_not)
  Units.mk0 (Ideal.Quotient.mk v.asIdeal n / Ideal.Quotient.mk v.asIdeal d.1) hq_ne

lemma resUnit_congr {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {x y : Kˣ} (hxy : x = y) (hx : addVal v (x : K) = 0) (hy : addVal v (y : K) = 0) :
    resUnit v x hx = resUnit v y hy := by
  subst hxy; rfl

lemma resUnit_eq_div_of_mul_eq {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) (hv : addVal v (x : K) = 0)
    {n d : 𝓞 K} (hd : d ∉ v.asIdeal)
    (hnd : (x : K) * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K n) :
    let : v.asIdeal.IsMaximal := v.isMaximal
    let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    (resUnit v x hv : 𝓞 K ⧸ v.asIdeal) =
      Ideal.Quotient.mk v.asIdeal n / Ideal.Quotient.mk v.asIdeal d := by
  intro _ _
  have hle : v.valuation K (x : K) ≤ 1 :=
    (addVal_nonneg_iff_valuation_le_one v x.ne_zero).mp (le_of_eq hv.symm)
  set ex := v.exists_primeCompl_mul_eq_of_integer (x : K) hle
  set n₀ : 𝓞 K := ex.choose
  set d₀ : v.asIdeal.primeCompl := ex.choose_spec.choose
  have hnd₀ : (x : K) * algebraMap (𝓞 K) K d₀.1 = algebraMap (𝓞 K) K n₀ :=
    ex.choose_spec.choose_spec
  change Ideal.Quotient.mk v.asIdeal n₀ / Ideal.Quotient.mk v.asIdeal d₀.1 = _
  have hd₀_ne : Ideal.Quotient.mk v.asIdeal d₀.1 ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp d₀.2
  have hd_ne : Ideal.Quotient.mk v.asIdeal d ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hd
  rw [div_eq_div_iff hd₀_ne hd_ne, ← map_mul, ← map_mul]
  congr 1
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [map_mul, map_mul, ← hnd₀, ← hnd]
  ring

lemma resUnit_of_int {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K}
    (x : Kˣ) (hx : (x : K) = algebraMap (𝓞 K) K a) (hv : addVal v (x : K) = 0) :
    (resUnit v x hv : 𝓞 K ⧸ v.asIdeal) = Ideal.Quotient.mk v.asIdeal a := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have h1 := resUnit_eq_div_of_mul_eq v x hv (n := a) (d := 1)
    (fun h ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal h isUnit_one))
    (by rw [hx, map_one, mul_one])
  rw [h1, map_one, div_one]

lemma resUnit_one {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (hv : addVal v ((1 : Kˣ) : K) = 0) :
    resUnit v 1 hv = 1 := by
  apply Units.ext
  exact resUnit_of_int v 1 (by simp) hv

lemma resUnit_mul {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {x y : Kˣ} (hx : addVal v (x : K) = 0) (hy : addVal v (y : K) = 0)
    (hxy : addVal v ((x * y : Kˣ) : K) = 0) :
    resUnit v (x * y) hxy = resUnit v x hx * resUnit v y hy := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  obtain ⟨n₁, d₁, h₁⟩ := v.exists_primeCompl_mul_eq_of_integer (x : K)
    ((addVal_nonneg_iff_valuation_le_one v x.ne_zero).mp (le_of_eq hx.symm))
  obtain ⟨n₂, d₂, h₂⟩ := v.exists_primeCompl_mul_eq_of_integer (y : K)
    ((addVal_nonneg_iff_valuation_le_one v y.ne_zero).mp (le_of_eq hy.symm))
  have hd₁₂ : d₁.1 * d₂.1 ∉ v.asIdeal :=
    fun h ↦ (v.isPrime.mem_or_mem h).elim d₁.2 d₂.2
  have hmul : ((x * y : Kˣ) : K) * algebraMap (𝓞 K) K (d₁.1 * d₂.1) =
      algebraMap (𝓞 K) K (n₁ * n₂) := by
    rw [Units.val_mul, map_mul, map_mul, ← h₁, ← h₂]; ring
  apply Units.ext
  rw [Units.val_mul, resUnit_eq_div_of_mul_eq v (x * y) hxy hd₁₂ hmul,
    resUnit_eq_div_of_mul_eq v x hx d₁.2 h₁, resUnit_eq_div_of_mul_eq v y hy d₂.2 h₂,
    map_mul, map_mul, mul_div_mul_comm]

lemma resUnit_pow {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : Kˣ) (hx : addVal v (x : K) = 0) (n : ℕ)
    (hxn : addVal v ((x ^ n : Kˣ) : K) = 0) :
    resUnit v (x ^ n) hxn = (resUnit v x hx) ^ n := by
  induction n with
  | zero =>
    rw [resUnit_congr v (pow_zero x) hxn (by simp), resUnit_one, pow_zero]
  | succ n ih =>
    have hn : addVal v ((x ^ n : Kˣ) : K) = 0 := by
      rw [Units.val_pow_eq_pow_val, addVal_pow, hx, mul_zero]
    have hmul : addVal v ((x ^ n * x : Kˣ) : K) = 0 := by
      rw [Units.val_mul, addVal_mul v (x ^ n).ne_zero x.ne_zero, hn, hx, add_zero]
    rw [resUnit_congr v (pow_succ x n) hxn hmul, resUnit_mul v hn hx hmul, ih hn, pow_succ]

lemma resUnit_inv {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : Kˣ) (hx : addVal v (x : K) = 0) (hxi : addVal v ((x⁻¹ : Kˣ) : K) = 0) :
    resUnit v x⁻¹ hxi = (resUnit v x hx)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h1 : addVal v ((x⁻¹ * x : Kˣ) : K) = 0 := by
    rw [inv_mul_cancel, Units.val_one, addVal_one]
  rw [← resUnit_mul v hxi hx h1, resUnit_congr v (inv_mul_cancel x) h1 (by simp), resUnit_one]

lemma resUnit_zpow {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : Kˣ) (hx : addVal v (x : K) = 0) (n : ℤ)
    (hxn : addVal v ((x ^ n : Kˣ) : K) = 0) :
    resUnit v (x ^ n) hxn = (resUnit v x hx) ^ n := by
  cases n with
  | ofNat m =>
    exact resUnit_pow v x hx m hxn
  | negSucc m =>
    have hm : addVal v ((x ^ (m + 1) : Kˣ) : K) = 0 := by
      rw [Units.val_pow_eq_pow_val, addVal_pow, hx, mul_zero]
    have hinv : addVal v (((x ^ (m + 1))⁻¹ : Kˣ) : K) = 0 := by
      rw [Units.val_inv_eq_inv_val, addVal_inv, hm, neg_zero]
    rw [resUnit_congr v (zpow_negSucc x m) hxn hinv,
      resUnit_inv v (x ^ (m + 1)) hm hinv, resUnit_pow v x hx (m + 1) hm, zpow_negSucc]

lemma resUnit_mapSpec {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) (hv : addVal v (x : K) = 0)
    (hw : addVal (mapSpec e v) ((Units.map e.toMonoidHom x : Lˣ) : L) = 0) :
    Units.map (Ideal.quotientEquiv v.asIdeal (mapSpec e v).asIdeal
      (RingOfIntegers.mapRingEquiv e) (mapSpec_asIdeal e v)).toMonoidHom (resUnit v x hv) =
      resUnit (mapSpec e v) (Units.map e.toMonoidHom x) hw := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : (mapSpec e v).asIdeal.IsMaximal := (mapSpec e v).isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let : Field (𝓞 L ⧸ (mapSpec e v).asIdeal) := Ideal.Quotient.field (mapSpec e v).asIdeal
  let eO := RingOfIntegers.mapRingEquiv e
  let eQ := Ideal.quotientEquiv v.asIdeal (mapSpec e v).asIdeal eO (mapSpec_asIdeal e v)
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (x : K)
    ((addVal_nonneg_iff_valuation_le_one v x.ne_zero).mp (le_of_eq hv.symm))
  have hed : eO d.1 ∉ (mapSpec e v).asIdeal := by
    intro hmem
    rw [mapSpec_asIdeal, Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective] at hmem
    obtain ⟨y, hy, hye⟩ := hmem
    exact d.2 (eO.injective hye ▸ hy)
  have hend : ((Units.map e.toMonoidHom x : Lˣ) : L) * algebraMap (𝓞 L) L (eO d.1) =
      algebraMap (𝓞 L) L (eO n) := by
    change e (x : K) * e (algebraMap (𝓞 K) K d.1) = e (algebraMap (𝓞 K) K n)
    rw [← map_mul, hnd]
  apply Units.ext
  change eQ (resUnit v x hv : 𝓞 K ⧸ v.asIdeal) = _
  rw [resUnit_eq_div_of_mul_eq v x hv d.2 hnd,
    resUnit_eq_div_of_mul_eq (mapSpec e v) _ hw hed hend, map_div₀]
  rfl

lemma resUnit_frob {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {q : ℕ} (σ : Gal(K/ℚ)) (hσ : ∀ a : 𝓞 K, σ • a - a ^ q ∈ v.asIdeal)
    (x : Kˣ) (hv : addVal v (x : K) = 0) (hσv : addVal v ((σ • x : Kˣ) : K) = 0) :
    resUnit v (σ • x) hσv = (resUnit v x hv) ^ q := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (x : K)
    ((addVal_nonneg_iff_valuation_le_one v x.ne_zero).mp (le_of_eq hv.symm))
  have hmk_frob : ∀ a : 𝓞 K, Ideal.Quotient.mk v.asIdeal (σ • a) =
      (Ideal.Quotient.mk v.asIdeal a) ^ q := fun a ↦ by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hσ a
  have hσd : σ • d.1 ∉ v.asIdeal := by
    intro hmem
    have h0 : (Ideal.Quotient.mk v.asIdeal d.1) ^ q = 0 := by
      rw [← hmk_frob, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
    exact d.2 (Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero h0))
  have hσnd : ((σ • x : Kˣ) : K) * algebraMap (𝓞 K) K (σ • d.1) =
      algebraMap (𝓞 K) K (σ • n) := by
    change σ (x : K) * σ (algebraMap (𝓞 K) K d.1) = σ (algebraMap (𝓞 K) K n)
    rw [← map_mul, hnd]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, resUnit_eq_div_of_mul_eq v (σ • x) hσv hσd hσnd,
    resUnit_eq_div_of_mul_eq v x hv d.2 hnd, hmk_frob, hmk_frob, div_pow]

lemma resUnit_inertia {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (σ : Gal(K/ℚ)) (hσ : ∀ a : 𝓞 K, σ • a - a ∈ v.asIdeal)
    (x : Kˣ) (hv : addVal v (x : K) = 0) (hσv : addVal v ((σ • x : Kˣ) : K) = 0) :
    resUnit v (σ • x) hσv = resUnit v x hv := by
  have h1 := resUnit_frob (q := 1) v σ (by simpa [pow_one] using hσ) x hv hσv
  simpa [pow_one] using h1

lemma resUnit_tower {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra (𝓞 K) (𝓞 L)] [IsScalarTower (𝓞 K) K L] [IsScalarTower (𝓞 K) (𝓞 L) L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (x : Kˣ) (hv : addVal v (x : K) = 0)
    (hw : addVal w ((Units.map (algebraMap K L).toMonoidHom x : Lˣ) : L) = 0) :
    let quotMap : 𝓞 K ⧸ v.asIdeal →+* 𝓞 L ⧸ w.asIdeal :=
      Ideal.Quotient.lift v.asIdeal ((Ideal.Quotient.mk w.asIdeal).comp (algebraMap (𝓞 K) (𝓞 L)))
        (fun a ha ↦ by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact (Ideal.mem_of_liesOver w.asIdeal v.asIdeal a).mp ha)
    Units.map quotMap.toMonoidHom (resUnit v x hv) =
      resUnit w (Units.map (algebraMap K L).toMonoidHom x) hw := by
  intro quotMap
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : w.asIdeal.IsMaximal := w.isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let : Field (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (x : K)
    ((addVal_nonneg_iff_valuation_le_one v x.ne_zero).mp (le_of_eq hv.symm))
  have hwd : algebraMap (𝓞 K) (𝓞 L) d.1 ∉ w.asIdeal :=
    fun hmem ↦ d.2 ((Ideal.mem_of_liesOver w.asIdeal v.asIdeal d.1).mpr hmem)
  have hwnd : ((Units.map (algebraMap K L).toMonoidHom x : Lˣ) : L) *
      algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) d.1) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) n) := by
    rw [Units.coe_map]
    change algebraMap K L (x : K) * algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) d.1) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) n)
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L, IsScalarTower.algebraMap_apply (𝓞 K) K L,
      ← map_mul, hnd]
  apply Units.ext
  change quotMap (resUnit v x hv : 𝓞 K ⧸ v.asIdeal) = _
  rw [resUnit_eq_div_of_mul_eq v x hv d.2 hnd,
    resUnit_eq_div_of_mul_eq w _ hw hwd hwnd, map_div₀]
  rfl

lemma ramificationIdx_and_card_quotient_realCyclotomic {p q : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hq : q.Prime) (hpq : p ∣ q - 1)
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    v.asIdeal.ramificationIdx ℤ = 1 ∧
      Nat.card (𝓞 (realCyclotomicField p) ⧸ v.asIdeal) = q := by
  have hqp : q ≠ p := by
    intro h
    rw [h] at hpq
    have h1 : p ∣ 1 := by
      have hsub : p - (p - 1) = 1 := by have := hp.out.two_le; omega
      rw [← hsub]; exact Nat.dvd_sub (dvd_refl p) hpq
    exact hp.out.not_dvd_one h1
  have : NumberField (eulerRealField p ∅) := numberField_eulerRealField (IsDistinctPrimeSet.empty p)
  let e := eulerRealEquivEmpty p hp3
  let eO := RingOfIntegers.mapRingEquiv e.toRingEquiv
  let w := mapSpec e.toRingEquiv v
  have : w.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := mapSpec_liesOver_int e.toRingEquiv v q
  have hcard : Nat.card (𝓞 (realCyclotomicField p) ⧸ v.asIdeal) = q := by
    have heq := Ideal.quotientEquiv v.asIdeal w.asIdeal eO (mapSpec_asIdeal e.toRingEquiv v)
    rw [Nat.card_congr heq.toEquiv]
    exact card_quotient_eulerRealField_empty_of_dvd hq hpq w.asIdeal
  have hram : v.asIdeal.ramificationIdx ℤ = 1 := by
    have h1 := ramificationIdx_eulerRealField_empty_of_ne hq hqp w.asIdeal
    have h2 : addVal w (q : eulerRealField p ∅) = addVal v (q : realCyclotomicField p) := by
      simpa using addVal_mapSpec e.toRingEquiv v (q : realCyclotomicField p)
    rw [addVal_natCast_prime hq w, addVal_natCast_prime hq v, h1] at h2
    exact_mod_cast h2.symm
  exact ⟨hram, hcard⟩

/-- Canonical ring isomorphism `𝓞 (realCyclotomicField p) ⧸ v.asIdeal ≃+* ZMod q` for a prime
`v ∣ q` with `p ∣ q - 1`. -/
noncomputable def resEquivZMod {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime)
    (hpq : p ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    (𝓞 (realCyclotomicField p) ⧸ v.asIdeal) ≃+* ZMod q :=
  have : Finite (𝓞 (realCyclotomicField p) ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let : Fintype (𝓞 (realCyclotomicField p) ⧸ v.asIdeal) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 (realCyclotomicField p) ⧸ v.asIdeal) = q := by
    rw [← Nat.card_eq_fintype_card]
    exact (ramificationIdx_and_card_quotient_realCyclotomic hp3 hq hpq v).2
  (ZMod.ringEquivOfPrime (𝓞 (realCyclotomicField p) ⧸ v.asIdeal) hq hcard).symm

lemma resEquivZMod_mapSpec {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime) (hpq : p ∣ q - 1)
    (σ : Gal(realCyclotomicField p/ℚ)) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    [(mapSpec σ.toRingEquiv v).asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (y : 𝓞 (realCyclotomicField p) ⧸ v.asIdeal) :
    resEquivZMod hp3 hq hpq (mapSpec σ.toRingEquiv v)
      (Ideal.quotientEquiv v.asIdeal (mapSpec σ.toRingEquiv v).asIdeal
        (RingOfIntegers.mapRingEquiv σ.toRingEquiv) (mapSpec_asIdeal σ.toRingEquiv v) y) =
      resEquivZMod hp3 hq hpq v y := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let e1 := resEquivZMod hp3 hq hpq v
  let e2 := resEquivZMod hp3 hq hpq (mapSpec σ.toRingEquiv v)
  let eqQ := Ideal.quotientEquiv v.asIdeal (mapSpec σ.toRingEquiv v).asIdeal
    (RingOfIntegers.mapRingEquiv σ.toRingEquiv) (mapSpec_asIdeal σ.toRingEquiv v)
  let f : ZMod q →+* ZMod q := e2.toRingHom.comp (eqQ.toRingHom.comp e1.symm.toRingHom)
  have hf : f = RingHom.id (ZMod q) := by
    ext z
    have hz : z = (z.val : ZMod q) := (ZMod.natCast_zmod_val z).symm
    rw [hz, map_natCast, RingHom.id_apply]
  have h := congrArg (fun g : ZMod q →+* ZMod q ↦ g (e1 y)) hf
  simpa [f, e1, e2, eqQ] using h

/-! ### 4. The Total Galois-Equivariant Local Homomorphism `eulerPhi` -/

private noncomputable def qUnitReal (p q : ℕ) [Fact p.Prime] (hq : q.Prime) :
    (realCyclotomicField p)ˣ :=
  Units.mk0 (q : realCyclotomicField p) (Nat.cast_ne_zero.mpr hq.ne_zero)

private lemma addVal_qUnitReal {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime)
    (hpq : p ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    addVal v (qUnitReal p q hq : realCyclotomicField p) = 1 := by
  change addVal v (q : realCyclotomicField p) = 1
  rw [addVal_natCast_prime hq v,
    (ramificationIdx_and_card_quotient_realCyclotomic hp3 hq hpq v).1]
  rfl

private lemma addVal_normalize_qUnitReal {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime)
    (hpq : p ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] (x : (realCyclotomicField p)ˣ) :
    addVal v ((x * qUnitReal p q hq ^ (-addVal v (x : realCyclotomicField p)) :
      (realCyclotomicField p)ˣ) : realCyclotomicField p) = 0 := by
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val,
    addVal_mul v x.ne_zero (zpow_ne_zero _ (qUnitReal p q hq).ne_zero), addVal_zpow,
    addVal_qUnitReal hp3 hq hpq v, mul_one, add_neg_cancel]

/-- The total local discrete-log map `(realCyclotomicField p)ˣ → ZMod M` at a prime `v ∣ q`
(`p ∣ q - 1`), defined by normalizing `x` with the Galois-invariant uniformizer `q` to valuation
`0`, reducing modulo `v`, and taking the discrete logarithm modulo `M`. -/
noncomputable def eulerPhi (M q : ℕ) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime)
    (hpq : p ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (x : (realCyclotomicField p)ˣ) : ZMod M :=
  ((kolyDlog q hq (Units.map (resEquivZMod hp3 hq hpq v).toMonoidHom
    (resUnit v (x * qUnitReal p q hq ^ (-addVal v (x : realCyclotomicField p)))
      (addVal_normalize_qUnitReal hp3 hq hpq v x)))).val : ZMod M)

lemma eulerPhi_of_addVal_zero {M q p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime)
    (hpq : p ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (x : (realCyclotomicField p)ˣ) (hx : addVal v (x : realCyclotomicField p) = 0) :
    eulerPhi M q hp3 hq hpq v x =
      ((kolyDlog q hq (Units.map (resEquivZMod hp3 hq hpq v).toMonoidHom
        (resUnit v x hx))).val : ZMod M) := by
  dsimp only [eulerPhi]
  congr 4
  exact resUnit_congr v (by rw [hx, neg_zero, zpow_zero, mul_one]) _ hx

@[simp]
lemma eulerPhi_one {M q p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime) (hpq : p ∣ q - 1)
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    eulerPhi M q hp3 hq hpq v 1 = 0 := by
  rw [eulerPhi_of_addVal_zero hp3 hq hpq v 1 (addVal_one v), resUnit_one, map_one, kolyDlog_one,
    Nat.cast_zero]

lemma eulerPhi_mul {M q p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime) (hpq : p ∣ q - 1)
    (hMq : M ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (x y : (realCyclotomicField p)ˣ) :
    eulerPhi M q hp3 hq hpq v (x * y) =
      eulerPhi M q hp3 hq hpq v x + eulerPhi M q hp3 hq hpq v y := by
  let qU := qUnitReal p q hq
  let ux := x * qU ^ (-addVal v (x : realCyclotomicField p))
  let uy := y * qU ^ (-addVal v (y : realCyclotomicField p))
  have hux := addVal_normalize_qUnitReal hp3 hq hpq v x
  have huy := addVal_normalize_qUnitReal hp3 hq hpq v y
  have huxy : (x * y) * qU ^ (-addVal v ((x * y : (realCyclotomicField p)ˣ) :
      realCyclotomicField p)) = ux * uy := by
    rw [Units.val_mul, addVal_mul v x.ne_zero y.ne_zero, neg_add, zpow_add]
    exact mul_mul_mul_comm x y _ _
  have huxy_val : addVal v ((ux * uy : (realCyclotomicField p)ˣ) : realCyclotomicField p) = 0 := by
    rw [Units.val_mul, addVal_mul v ux.ne_zero uy.ne_zero, hux, huy, add_zero]
  dsimp only [eulerPhi]
  rw [← kolyDlog_cast_mul hq hMq, ← map_mul, ← resUnit_mul v hux huy huxy_val]
  congr 4
  exact resUnit_congr v huxy _ huxy_val

lemma eulerPhi_pow {M q p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime) (hpq : p ∣ q - 1)
    (hMq : M ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (x : (realCyclotomicField p)ˣ) (n : ℕ) :
    eulerPhi M q hp3 hq hpq v (x ^ n) = (n : ZMod M) * eulerPhi M q hp3 hq hpq v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, eulerPhi_mul hp3 hq hpq hMq, ih, Nat.cast_succ]; ring

lemma eulerPhi_inv {M q p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime) (hpq : p ∣ q - 1)
    (hMq : M ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (x : (realCyclotomicField p)ˣ) :
    eulerPhi M q hp3 hq hpq v x⁻¹ = -eulerPhi M q hp3 hq hpq v x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← eulerPhi_mul hp3 hq hpq hMq, inv_mul_cancel, eulerPhi_one]

lemma eulerPhi_zpow {M q p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime) (hpq : p ∣ q - 1)
    (hMq : M ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (x : (realCyclotomicField p)ˣ) (n : ℤ) :
    eulerPhi M q hp3 hq hpq v (x ^ n) = (n : ZMod M) * eulerPhi M q hp3 hq hpq v x := by
  cases n with
  | ofNat m => simpa using eulerPhi_pow hp3 hq hpq hMq v x m
  | negSucc m =>
    rw [zpow_negSucc, eulerPhi_inv hp3 hq hpq hMq, eulerPhi_pow hp3 hq hpq hMq, Int.cast_negSucc]
    ring

lemma eulerPhi_prod {M q p : ℕ} {ι : Type*} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime)
    (hpq : p ∣ q - 1) (hMq : M ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (s : Finset ι) (f : ι → (realCyclotomicField p)ˣ) :
    eulerPhi M q hp3 hq hpq v (∏ i ∈ s, f i) = ∑ i ∈ s, eulerPhi M q hp3 hq hpq v (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, eulerPhi_mul hp3 hq hpq hMq, ih]

lemma eulerPhi_pow_modulus {M q p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime)
    (hpq : p ∣ q - 1) (hMq : M ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (x : (realCyclotomicField p)ˣ) :
    eulerPhi M q hp3 hq hpq v (x ^ M) = 0 := by
  rw [eulerPhi_pow hp3 hq hpq hMq, ZMod.natCast_self, zero_mul]

lemma eulerPhi_natCast_q {M q p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime)
    (hpq : p ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    eulerPhi M q hp3 hq hpq v
      (Units.mk0 (q : realCyclotomicField p) (Nat.cast_ne_zero.mpr hq.ne_zero)) = 0 := by
  dsimp only [eulerPhi]
  have h1 : qUnitReal p q hq *
      qUnitReal p q hq ^ (-addVal v (qUnitReal p q hq : realCyclotomicField p)) = 1 := by
    rw [addVal_qUnitReal hp3 hq hpq v, zpow_neg_one, mul_inv_cancel]
  have hres : resUnit v
      (qUnitReal p q hq *
        qUnitReal p q hq ^ (-addVal v (qUnitReal p q hq : realCyclotomicField p)))
      (addVal_normalize_qUnitReal hp3 hq hpq v (qUnitReal p q hq)) = 1 := by
    rw [resUnit_congr v h1 _ (addVal_one v), resUnit_one]
  change ((kolyDlog q hq (Units.map (resEquivZMod hp3 hq hpq v).toMonoidHom
    (resUnit v (qUnitReal p q hq *
      qUnitReal p q hq ^ (-addVal v (qUnitReal p q hq : realCyclotomicField p)))
      (addVal_normalize_qUnitReal hp3 hq hpq v (qUnitReal p q hq))))).val : ZMod M) = 0
  rw [hres, map_one, kolyDlog_one, Nat.cast_zero]

lemma eulerPhi_mapSpec {M q p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime) (hpq : p ∣ q - 1)
    (σ : Gal(realCyclotomicField p/ℚ))
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    [(mapSpec σ.toRingEquiv v).asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (x : (realCyclotomicField p)ˣ) :
    eulerPhi M q hp3 hq hpq (mapSpec σ.toRingEquiv v) (σ • x) = eulerPhi M q hp3 hq hpq v x := by
  let qU := qUnitReal p q hq
  let u : (realCyclotomicField p)ˣ := x * qU ^ (-addVal v (x : realCyclotomicField p))
  have hu_val := addVal_normalize_qUnitReal hp3 hq hpq v x
  have hσu_eq : (σ • x) * qU ^ (-addVal (mapSpec σ.toRingEquiv v)
      ((σ • x : (realCyclotomicField p)ˣ) : realCyclotomicField p)) =
      Units.map σ.toRingEquiv.toMonoidHom u := by
    have hval : addVal (mapSpec σ.toRingEquiv v)
        ((σ • x : (realCyclotomicField p)ˣ) : realCyclotomicField p) =
        addVal v (x : realCyclotomicField p) := addVal_mapSpec σ.toRingEquiv v (x : _)
    rw [hval]
    apply Units.ext
    change σ (x : realCyclotomicField p) * ((qU ^ (-addVal v (x : realCyclotomicField p)) :
      (realCyclotomicField p)ˣ) : realCyclotomicField p) =
      σ ((x : realCyclotomicField p) * ((qU ^ (-addVal v (x : realCyclotomicField p)) :
      (realCyclotomicField p)ˣ) : realCyclotomicField p))
    rw [map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀,
      show σ (qU : realCyclotomicField p) = (qU : realCyclotomicField p) from map_natCast σ q]
  have hσu_val : addVal (mapSpec σ.toRingEquiv v)
      ((Units.map σ.toRingEquiv.toMonoidHom u : (realCyclotomicField p)ˣ) :
        realCyclotomicField p) = 0 := by
    change addVal (mapSpec σ.toRingEquiv v) (σ.toRingEquiv (u : realCyclotomicField p)) = 0
    rw [addVal_mapSpec σ.toRingEquiv v (u : realCyclotomicField p), hu_val]
  dsimp only [eulerPhi]
  congr 3
  have hres := resUnit_mapSpec σ.toRingEquiv v u hu_val hσu_val
  have hres' : resUnit (mapSpec σ.toRingEquiv v)
      ((σ • x) * qU ^ (-addVal (mapSpec σ.toRingEquiv v)
        ((σ • x : (realCyclotomicField p)ˣ) : realCyclotomicField p)))
      (addVal_normalize_qUnitReal hp3 hq hpq (mapSpec σ.toRingEquiv v) (σ • x)) =
      Units.map (Ideal.quotientEquiv v.asIdeal (mapSpec σ.toRingEquiv v).asIdeal
        (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
        (mapSpec_asIdeal σ.toRingEquiv v)).toMonoidHom (resUnit v u hu_val) := by
    rw [resUnit_congr (mapSpec σ.toRingEquiv v) hσu_eq _ hσu_val, ← hres]
  rw [hres']
  apply Units.ext
  exact resEquivZMod_mapSpec hp3 hq hpq σ v
    (resUnit v u hu_val : 𝓞 (realCyclotomicField p) ⧸ v.asIdeal)

lemma eulerPhi_nsmul_eq_zero_iff {M q p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hq : q.Prime)
    (hpq : p ∣ q - 1) (hMq : M ∣ q - 1) (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (x : (realCyclotomicField p)ˣ) (hx : addVal v (x : realCyclotomicField p) = 0) (k : ℕ) :
    (k : ZMod M) * eulerPhi M q hp3 hq hpq v x = 0 ↔
      ∃ y : (𝓞 (realCyclotomicField p) ⧸ v.asIdeal)ˣ, y ^ M = (resUnit v x hx) ^ k := by
  let e := resEquivZMod hp3 hq hpq v
  have h1 : (k : ZMod M) * eulerPhi M q hp3 hq hpq v x =
      ((kolyDlog q hq ((Units.map e.toMonoidHom (resUnit v x hx)) ^ k)).val : ZMod M) := by
    rw [eulerPhi_of_addVal_zero hp3 hq hpq v x hx, kolyDlog_cast_pow hq hMq]
  rw [h1, kolyDlog_cast_eq_zero_iff_exists_pow hq hMq]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨Units.map e.symm.toMonoidHom z, ?_⟩
    rw [← map_pow, hz, map_pow]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    change (e.symm (e (resUnit v x hx : _))) ^ k = _
    rw [e.symm_apply_apply]
  · rintro ⟨y, hy⟩
    exact ⟨Units.map e.toMonoidHom y, by rw [← map_pow, hy, map_pow]⟩

end Iwasawa
