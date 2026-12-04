module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import TauCeti.Data.ZMod.Pow

/-!
# Characterization of Abelian Radical Extensions

This module proves Schinzel's characterization of abelian radical extensions `K(ζₙ, ⁿ√a) / K`
away from characteristic dividing `n`: for `0 < n` coprime to `ringExpChar K`, a primitive `n`-th
root of unity `ζ : Kbar`, and an `n`-th root `α : Kbar` of `a : Kˣ`, the extension `K(ζ, α) / K`
is abelian Galois if and only if there exists `m ∣ n` such that `Kˣ` contains a primitive `m`-th
root of unity and `a ^ m = b ^ n` for some `b : Kˣ`.

## Main declarations

* `PaperLib.IntermediateField.isAbelianGalois_adjoin_zeta_root_iff`: necessary and sufficient
  condition for `K(ζₙ, ⁿ√a) / K` to be an abelian Galois extension.

## Source correspondence

* A. Schinzel, *Abelian binomials, power residues and exponential congruences*, Acta Arith. 32
  (1977), 245–274: Theorem 1 characterization of abelian radical extensions `K(ζₙ, ⁿ√a) / K`.
-/

public section

open IntermediateField Polynomial

namespace PaperLib

namespace IntermediateField

section AbelianRadical

private lemma natCast_ne_zero_of_coprime {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) (hchar : (ringExpChar K).Coprime n) : (n : K) ≠ 0 := by
  intro hn0
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0c
  · have hre : ringExpChar K = ringChar K := by rw [ringExpChar, max_eq_left hp.one_lt.le]
    rw [hre] at hchar
    exact hp.not_dvd_one (hchar.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (ringChar.dvd hn0))
  · have hdvd : ringChar K ∣ n := ringChar.dvd hn0
    rw [h0c, zero_dvd_iff] at hdvd
    omega

private lemma splits_X_pow_sub_C_of_isPrimitiveRoot {E : Type*} [Field E] {n : ℕ} (hn : 0 < n)
    {ζ α c : E} (hζ : IsPrimitiveRoot ζ n) (hα : α ^ n = c) (hα_ne : α ≠ 0) :
    (Polynomial.X ^ n - Polynomial.C c).Splits := by
  classical
  let Q : Polynomial E := Polynomial.X ^ n - Polynomial.C c
  have hQ_ne : Q ≠ 0 := (Polynomial.monic_X_pow_sub_C c hn.ne').ne_zero
  have hQ_deg : Q.natDegree = n := Polynomial.natDegree_X_pow_sub_C c
  let S : Finset E := (Finset.range n).image (fun k ↦ ζ ^ k * α)
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ heq
    have hpow : ζ ^ k₁ = ζ ^ k₂ := mul_right_cancel₀ hα_ne heq
    exact hζ.pow_inj (Finset.mem_range.mp hk₁) (Finset.mem_range.mp hk₂) hpow
  have hS_sub : S ⊆ Q.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp [Q, mul_pow, pow_right_comm ζ k n, hζ.pow_eq_one, hα]
  have hcard_le : n ≤ Q.roots.card := by
    calc
      n = S.card := hS_card.symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
  have hcard_eq : Q.roots.card = Q.natDegree :=
    le_antisymm (Polynomial.card_roots' Q) (hQ_deg ▸ hcard_le)
  exact Polynomial.splits_iff_card_roots.mpr hcard_eq

private lemma adjoin_pair_eq_top {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {n : ℕ} (hn : 0 < n) {ζ : Kbar} (hζ : IsPrimitiveRoot ζ n)
    {a : Kˣ} {α : Kbar} (hα : α ^ n = algebraMap K Kbar (a : K)) :
    Algebra.adjoin K
      ({(⟨ζ, IntermediateField.subset_adjoin K _ (by simp)⟩ :
          IntermediateField.adjoin K ({ζ, α} : Set Kbar)),
        ⟨α, IntermediateField.subset_adjoin K _ (by simp)⟩} :
        Set (IntermediateField.adjoin K ({ζ, α} : Set Kbar))) = ⊤ := by
  let E := IntermediateField.adjoin K ({ζ, α} : Set Kbar)
  let ζE : E := ⟨ζ, IntermediateField.subset_adjoin K _ (by simp)⟩
  let αE : E := ⟨α, IntermediateField.subset_adjoin K _ (by simp)⟩
  have hE_alg : E.toSubalgebra = Algebra.adjoin K ({ζ, α} : Set Kbar) := by
    refine IntermediateField.adjoin_toSubalgebra_of_isAlgebraic ?_
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨Polynomial.X ^ n - 1, (Polynomial.monic_X_pow_sub_C (1 : K) hn.ne').ne_zero,
        by simp [hζ.pow_eq_one]⟩
    · exact ⟨Polynomial.X ^ n - Polynomial.C (a : K),
        (Polynomial.monic_X_pow_sub_C (a : K) hn.ne').ne_zero, by simp [hα]⟩
  have hlift : ∀ z ∈ Algebra.adjoin K ({ζ, α} : Set Kbar),
      ∀ hzE : z ∈ E, (⟨z, hzE⟩ : E) ∈ Algebra.adjoin K ({ζE, αE} : Set E) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem w hw =>
      intro hwE
      rcases hw with rfl | rfl
      · exact Algebra.subset_adjoin (by simp [ζE])
      · exact Algebra.subset_adjoin (by simp [αE])
    | algebraMap c =>
      intro _
      exact Subalgebra.algebraMap_mem _ c
    | add u v hu hv ihu ihv =>
      intro _
      have huE : u ∈ E := by rw [← IntermediateField.mem_toSubalgebra, hE_alg]; exact hu
      have hvE : v ∈ E := by rw [← IntermediateField.mem_toSubalgebra, hE_alg]; exact hv
      exact add_mem (ihu huE) (ihv hvE)
    | mul u v hu hv ihu ihv =>
      intro _
      have huE : u ∈ E := by rw [← IntermediateField.mem_toSubalgebra, hE_alg]; exact hu
      have hvE : v ∈ E := by rw [← IntermediateField.mem_toSubalgebra, hE_alg]; exact hv
      exact mul_mem (ihu huE) (ihv hvE)
  rw [eq_top_iff]
  intro x _
  exact hlift x.1 (hE_alg ▸ x.2) x.2

private lemma isSplittingField_adjoin_zeta_root
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {n : ℕ} (hn : 0 < n) {ζ : Kbar} (hζ : IsPrimitiveRoot ζ n)
    {a : Kˣ} {α : Kbar} (hα : α ^ n = algebraMap K Kbar (a : K)) :
    IsSplittingField K (IntermediateField.adjoin K ({ζ, α} : Set Kbar))
      (Polynomial.X ^ n - Polynomial.C (a : K)) := by
  let E := IntermediateField.adjoin K ({ζ, α} : Set Kbar)
  let ζE : E := ⟨ζ, IntermediateField.subset_adjoin K _ (by simp)⟩
  let αE : E := ⟨α, IntermediateField.subset_adjoin K _ (by simp)⟩
  have hζE : IsPrimitiveRoot ζE n :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) hζ Subtype.val_injective
  have hαE : αE ^ n = algebraMap K E (a : K) := Subtype.ext hα
  have hαE_ne : αE ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hαE
    exact (map_ne_zero (algebraMap K E)).mpr a.ne_zero hαE.symm
  let P : Polynomial K := Polynomial.X ^ n - Polynomial.C (a : K)
  have hsplits : Polynomial.Splits (P.map (algebraMap K E)) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    exact splits_X_pow_sub_C_of_isPrimitiveRoot hn hζE hαE hαE_ne
  have hP_ne : P ≠ 0 := (Polynomial.monic_X_pow_sub_C (a : K) hn.ne').ne_zero
  have hadjoin : Algebra.adjoin K (P.rootSet E) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hα_root : αE ∈ P.rootSet E :=
      (Polynomial.mem_rootSet_of_ne hP_ne).mpr (by simp [P, hαE])
    have hζα_root : ζE * αE ∈ P.rootSet E :=
      (Polynomial.mem_rootSet_of_ne hP_ne).mpr
        (by simp [P, mul_pow, hζE.pow_eq_one, hαE])
    have hα_int : IsIntegral K αE :=
      ⟨P, Polynomial.monic_X_pow_sub_C (a : K) hn.ne', by simp [P, hαE]⟩
    have hα_mem : αE ∈ Algebra.adjoin K (P.rootSet E) := Algebra.subset_adjoin hα_root
    have hα_inv_mem : αE⁻¹ ∈ Algebra.adjoin K (P.rootSet E) := by
      have h1 : αE⁻¹ ∈ K⟮αE⟯ := inv_mem (IntermediateField.mem_adjoin_simple_self K αE)
      have h1' : αE⁻¹ ∈ K⟮αE⟯.toSubalgebra := h1
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic] at h1'
      exact (Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hα_mem)) h1'
    have hζ_mem : ζE ∈ Algebra.adjoin K (P.rootSet E) := by
      have hmul : (ζE * αE) * αE⁻¹ = ζE := by
        rw [mul_assoc, mul_inv_cancel₀ hαE_ne, mul_one]
      rw [← hmul]
      exact mul_mem (Algebra.subset_adjoin hζα_root) hα_inv_mem
    have hxE : x ∈ Algebra.adjoin K ({ζE, αE} : Set E) := by
      rw [adjoin_pair_eq_top hn hζ hα]
      trivial
    refine (Algebra.adjoin_le_iff.mpr ?_) hxE
    rintro z (rfl | rfl)
    · exact hζ_mem
    · exact hα_mem
  exact ⟨hsplits, hadjoin⟩

private lemma zmod_pow_inj {E : Type*} [Field E] {n : ℕ} [NeZero n] {uζ : Eˣ}
    (hζ : IsPrimitiveRoot (uζ : E) n) {k₁ k₂ : ZMod n}
    (hk : uζ ^ k₁.val = uζ ^ k₂.val) : k₁ = k₂ := by
  have h1 : (uζ : E) ^ k₁.val = (uζ : E) ^ k₂.val := by
    simpa only [← Units.val_pow_eq_pow_val] using congrArg Units.val hk
  exact ZMod.val_injective n (hζ.pow_inj k₁.val_lt k₂.val_lt h1)

/-- **Schinzel's characterization of abelian radical extensions.**
Let `Kbar / K` be a field extension, let `n > 0` be coprime to `ringExpChar K`, let `ζ : Kbar` be a
primitive `n`-th root of unity, and let `α : Kbar` satisfy `α ^ n = algebraMap K Kbar (a : K)`
for some `a : Kˣ`. Then `K(ζ, α) / K` is an abelian Galois extension if and only if there exists
`m ∣ n` such that `Kˣ` contains a primitive `m`-th root of unity and `a ^ m = b ^ n` for some
`b : Kˣ`. -/
theorem isAbelianGalois_adjoin_zeta_root_iff
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {n : ℕ} (hn : 0 < n) (hchar : (ringExpChar K).Coprime n)
    {ζ : Kbar} (hζ : IsPrimitiveRoot ζ n)
    {a : Kˣ} {α : Kbar} (hα : α ^ n = algebraMap K Kbar (a : K)) :
    IsAbelianGalois K (IntermediateField.adjoin K ({ζ, α} : Set Kbar)) ↔
      ∃ m : ℕ, m ∣ n ∧ (∃ η : Kˣ, IsPrimitiveRoot (η : K) m) ∧ ∃ b : Kˣ, a ^ m = b ^ n := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let E := IntermediateField.adjoin K ({ζ, α} : Set Kbar)
  let P : Polynomial K := Polynomial.X ^ n - Polynomial.C (a : K)
  have : IsSplittingField K E P := isSplittingField_adjoin_zeta_root hn hζ hα
  have : FiniteDimensional K E := IsSplittingField.finiteDimensional E P
  have hsep : P.Separable :=
    Polynomial.separable_X_pow_sub_C (a : K) (natCast_ne_zero_of_coprime hn hchar) a.ne_zero
  have : IsGalois K E := IsGalois.of_separable_splitting_field hsep
  let ζE : E := ⟨ζ, IntermediateField.subset_adjoin K _ (by simp)⟩
  let αE : E := ⟨α, IntermediateField.subset_adjoin K _ (by simp)⟩
  have hζE : IsPrimitiveRoot ζE n :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) hζ Subtype.val_injective
  have hαE : αE ^ n = algebraMap K E (a : K) := Subtype.ext hα
  have hαE_ne : αE ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hαE
    exact (map_ne_zero (algebraMap K E)).mpr a.ne_zero hαE.symm
  let uζ : Eˣ := Units.mk0 ζE (hζE.ne_zero hn.ne')
  let uα : Eˣ := Units.mk0 αE hαE_ne
  have huζ_pow : uζ ^ n = 1 := Units.ext (by simpa [uζ] using hζE.pow_eq_one)
  have huα_pow : uα ^ n = Units.map (algebraMap K E : K →* E) a :=
    Units.ext (by simpa [uα] using hαE)
  let u : (E ≃ₐ[K] E) →* (ZMod n)ˣ := hζE.autToPow K
  have hu_spec : ∀ σ : E ≃ₐ[K] E,
      Units.map σ.toMonoidHom uζ = uζ ^ (u σ : ZMod n).val := by
    intro σ
    apply Units.ext
    simp [uζ, u]
  have huζ_pow_mul : ∀ (σ : E ≃ₐ[K] E) (k : ZMod n),
      Units.map σ.toMonoidHom (uζ ^ k.val) = uζ ^ ((u σ : ZMod n) * k).val := by
    intro σ k
    rw [map_pow, hu_spec σ, ← TauCeti.pow_val_mul huζ_pow (u σ : ZMod n) k]
  have hv_exists : ∀ σ : E ≃ₐ[K] E,
      ∃ k : ZMod n, Units.map σ.toMonoidHom uα = uζ ^ k.val * uα := by
    intro σ
    have hpow : (Units.map σ.toMonoidHom uα * uα⁻¹) ^ n = 1 := by
      rw [mul_pow, ← map_pow, huα_pow, inv_pow, huα_pow]
      have hfix : Units.map σ.toMonoidHom (Units.map (algebraMap K E : K →* E) a) =
          Units.map (algebraMap K E : K →* E) a := Units.ext (AlgEquiv.commutes σ (a : K))
      rw [hfix, mul_inv_cancel]
    have hpow_E : ((Units.map σ.toMonoidHom uα * uα⁻¹ : Eˣ) : E) ^ n = 1 := by
      simpa using congrArg Units.val hpow
    obtain ⟨m, _, hm⟩ := hζE.eq_pow_of_pow_eq_one hpow_E
    refine ⟨(m : ZMod n), ?_⟩
    have hmU : uζ ^ (m : ZMod n).val = Units.map σ.toMonoidHom uα * uα⁻¹ := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      change ζE ^ (m : ZMod n).val = _
      rw [TauCeti.pow_val_natCast hζE.pow_eq_one m]
      exact hm
    rw [hmU, mul_assoc, inv_mul_cancel, mul_one]
  let v : (E ≃ₐ[K] E) → ZMod n := fun σ ↦ Classical.choose (hv_exists σ)
  have hv_spec : ∀ σ : E ≃ₐ[K] E,
      Units.map σ.toMonoidHom uα = uζ ^ (v σ).val * uα :=
    fun σ ↦ Classical.choose_spec (hv_exists σ)
  have hcomm_iff : IsAbelianGalois K E ↔
      ∀ σ τ : E ≃ₐ[K] E, ((u σ : ZMod n) - 1) * v τ = ((u τ : ZMod n) - 1) * v σ := by
    have hgen_eq : ∀ σ τ : E ≃ₐ[K] E, σ * τ = τ * σ ↔ (σ * τ) αE = (τ * σ) αE := by
      intro σ τ
      refine ⟨fun h ↦ by rw [h], fun hα_eq ↦ ?_⟩
      have hζ_eq : (σ * τ) ζE = (τ * σ) ζE := by
        have hu_comm : u (σ * τ) = u (τ * σ) := by rw [map_mul, map_mul, mul_comm]
        have h1 := congrArg Units.val (hu_spec (σ * τ))
        have h2 := congrArg Units.val (hu_spec (τ * σ))
        rw [hu_comm] at h1
        exact h1.trans h2.symm
      apply AlgEquiv.coe_toAlgHom_injective
      apply AlgHom.ext_of_adjoin_eq_top (adjoin_pair_eq_top hn hζ hα)
      rintro z (rfl | rfl)
      · exact hζ_eq
      · exact hα_eq
    have hcomp_α : ∀ σ τ : E ≃ₐ[K] E,
        Units.map (σ * τ).toMonoidHom uα = uζ ^ ((u σ : ZMod n) * v τ + v σ).val * uα := by
      intro σ τ
      have hmul_map : Units.map (σ * τ).toMonoidHom uα =
          Units.map σ.toMonoidHom (Units.map τ.toMonoidHom uα) := Units.ext rfl
      rw [hmul_map, hv_spec τ, map_mul, huζ_pow_mul σ (v τ), hv_spec σ, ← mul_assoc,
        ← TauCeti.pow_val_add huζ_pow]
    refine ⟨fun hAb σ τ ↦ ?_, fun hcond ↦ ?_⟩
    · have h1 := (hgen_eq σ τ).mp (hAb.is_comm.comm σ τ)
      have h1U : Units.map (σ * τ).toMonoidHom uα = Units.map (τ * σ).toMonoidHom uα :=
        Units.ext h1
      rw [hcomp_α σ τ, hcomp_α τ σ, mul_left_inj] at h1U
      have heq := zmod_pow_inj hζE h1U
      linear_combination heq
    · refine { toIsGalois := inferInstance, is_comm := ⟨fun σ τ ↦ ?_⟩ }
      rw [hgen_eq σ τ]
      have hU : Units.map (σ * τ).toMonoidHom uα = Units.map (τ * σ).toMonoidHom uα := by
        rw [hcomp_α σ τ, hcomp_α τ σ, mul_left_inj]
        congr 2
        linear_combination hcond σ τ
      exact congrArg Units.val hU
  rw [hcomm_iff]
  let ιU : Kˣ →* Eˣ := Units.map (algebraMap K E : K →* E)
  let μK : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).ker
  let μE : Subgroup Eˣ := (powMonoidHom n : Eˣ →* Eˣ).ker
  have hμE_eq : μE = Subgroup.zpowers uζ := by
    ext x
    rw [MonoidHom.mem_ker, powMonoidHom_apply, Subgroup.mem_zpowers_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hxE : (x : E) ^ n = 1 := by
        have h := congrArg Units.val hx
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h
      obtain ⟨m, _, hm⟩ := hζE.eq_pow_of_pow_eq_one hxE
      exact ⟨m, Units.ext (by simpa [uζ] using hm)⟩
    · rintro ⟨k, rfl⟩
      rw [← zpow_natCast, ← zpow_mul, mul_comm k n, zpow_mul, zpow_natCast, huζ_pow, one_zpow]
  have : Finite μE := by
    let Q0 : Polynomial E := Polynomial.X ^ n - 1
    have hQ0_ne : Q0 ≠ 0 := (Polynomial.monic_X_pow_sub_C (1 : E) hn.ne').ne_zero
    let f : μE → Q0.roots.toFinset := fun x ↦
      ⟨(x.1 : E), by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0_ne, Polynomial.IsRoot.def]
        have hx : x.1 ^ n = 1 := x.2
        have hxE : (x.1 : E) ^ n = 1 := by
          simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hx
        simp [Q0, hxE]⟩
    have hf : Function.Injective f := fun x y hxy ↦
      Subtype.ext (Units.ext (congrArg Subtype.val hxy))
    exact Finite.of_injective f hf
  let ιμ : μK →* μE :=
    { toFun := fun x ↦ ⟨ιU x.1, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow]
        have hx : x.1 ^ n = 1 := x.2
        rw [hx, map_one]⟩
      map_one' := Subtype.ext (map_one ιU)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ιU x.1 y.1) }
  have hιμ_inj : Function.Injective ιμ := by
    intro x y hxy
    exact Subtype.ext (Units.map_injective (algebraMap K E).injective (congrArg Subtype.val hxy))
  have : Finite μK := Finite.of_injective ιμ hιμ_inj
  have : IsCyclic μE := by
    refine ⟨⟨⟨uζ, hμE_eq ▸ Subgroup.mem_zpowers uζ⟩, fun x ↦ ?_⟩⟩
    have hx : x.1 ∈ Subgroup.zpowers uζ := hμE_eq ▸ x.2
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, hk⟩
    exact ⟨k, Subtype.ext hk⟩
  have : IsCyclic μK := by
    let e : μK ≃* ιμ.range := MulEquiv.ofBijective (ιμ.rangeRestrict)
      ⟨fun x y h ↦ hιμ_inj (congrArg Subtype.val h), ιμ.rangeRestrict_surjective⟩
    exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  let M := Nat.card μK
  have hM_pos : 0 < M := Nat.card_pos
  have hM_dvd : M ∣ n := by
    have hdvd1 : M ∣ Nat.card μE := Subgroup.card_dvd_of_injective ιμ hιμ_inj
    have hcardE : Nat.card μE = n := by
      rw [hμE_eq, Nat.card_zpowers, orderOf_eq_iff hn]
      refine ⟨huζ_pow, fun m hm hm0 ↦ ?_⟩
      intro hpow
      exact hζE.pow_ne_one_of_pos_of_lt hm0.ne' hm (by simpa [uζ] using congrArg Units.val hpow)
    exact hcardE ▸ hdvd1
  obtain ⟨ηK, hηK⟩ := IsCyclic.exists_generator (α := μK)
  have hηK_prim : IsPrimitiveRoot (ηK.1 : K) M := by
    have hord : orderOf ηK = M := orderOf_eq_card_of_forall_mem_zpowers hηK
    have hord' : orderOf (ηK.1 : K) = M := by
      rw [orderOf_units, Subgroup.orderOf_coe, hord]
    exact hord' ▸ IsPrimitiveRoot.orderOf (ηK.1 : K)
  have hηE_prim : IsPrimitiveRoot (algebraMap K E (ηK.1 : K)) M :=
    hηK_prim.map_of_injective (algebraMap K E).injective
  have hmem_range_iff : ∀ k : ZMod n,
      (uζ ^ k.val ∈ ιU.range) ↔ (M : ZMod n) * k = 0 := by
    intro k
    have hk_pow : (uζ ^ k.val) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, huζ_pow, one_pow]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      have hy_mem : y ∈ μK := by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]
        apply Units.map_injective (algebraMap K E).injective
        change ιU (y ^ n) = ιU 1
        rw [map_pow, hy, hk_pow, map_one]
      have hyM : (⟨y, hy_mem⟩ : μK) ^ M = 1 := by
        let _ : Fintype μK := Fintype.ofFinite μK
        dsimp only [M]
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      have hyM' : y ^ M = 1 := congrArg Subtype.val hyM
      have huζ_M : uζ ^ (k.val * M) = 1 := by
        rw [pow_mul, ← hy, ← map_pow, hyM', map_one]
      have h0 : uζ ^ ((M : ZMod n) * k).val = uζ ^ (0 : ZMod n).val := by
        rw [ZMod.val_zero, pow_zero, TauCeti.pow_val_mul huζ_pow (M : ZMod n) k,
          TauCeti.pow_val_natCast huζ_pow M, ← pow_mul, mul_comm M k.val, huζ_M]
      exact zmod_pow_inj hζE h0
    · intro hMk
      have huζ_M : (uζ ^ k.val : E) ^ M = 1 := by
        have h1 : (uζ ^ k.val) ^ M = 1 := by
          rw [← pow_mul, mul_comm k.val M, pow_mul, ← TauCeti.pow_val_natCast huζ_pow M,
            ← TauCeti.pow_val_mul huζ_pow (M : ZMod n) k, hMk, ZMod.val_zero, pow_zero]
        simpa [uζ] using congrArg Units.val h1
      obtain ⟨j, _, hj⟩ := hηE_prim.eq_pow_of_pow_eq_one huζ_M
      refine ⟨ηK.1 ^ j, Units.ext ?_⟩
      simpa [ιU, uζ] using hj
  have hfix_iff : ∀ k : ZMod n,
      (∀ σ : E ≃ₐ[K] E, ((u σ : ZMod n) - 1) * k = 0) ↔ uζ ^ k.val ∈ ιU.range := by
    intro k
    have h1 : (∀ σ : E ≃ₐ[K] E, ((u σ : ZMod n) - 1) * k = 0) ↔
        ∀ σ : E ≃ₐ[K] E, σ ((uζ ^ k.val : Eˣ) : E) = ((uζ ^ k.val : Eˣ) : E) := by
      refine forall_congr' fun σ ↦ ?_
      have hact : Units.map σ.toMonoidHom (uζ ^ k.val) = uζ ^ ((u σ : ZMod n) * k).val :=
        huζ_pow_mul σ k
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have heq : (u σ : ZMod n) * k = k := by
          rw [sub_mul, one_mul] at h
          exact sub_eq_zero.mp h
        rw [heq] at hact
        exact congrArg Units.val hact
      · have heq : (u σ : ZMod n) * k = k := zmod_pow_inj hζE (hact.symm.trans (Units.ext h))
        rw [sub_mul, one_mul]
        exact sub_eq_zero.mpr heq
    rw [h1, ← IsGalois.mem_range_algebraMap_iff_fixed]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [map_zero] at hc
        exact (uζ ^ k.val).ne_zero hc.symm
      exact ⟨Units.mk0 c hc0, Units.ext hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, congrArg Units.val hc⟩
  have hM_iff : ∀ k : ZMod n,
      (M : ZMod n) * k = 0 ↔ ∀ σ : E ≃ₐ[K] E, ((u σ : ZMod n) - 1) * k = 0 :=
    fun k ↦ (hmem_range_iff k).symm.trans (hfix_iff k).symm
  refine ⟨fun hcomm ↦ ?_, ?_⟩
  · let G : AddSubgroup (ZMod n) := AddSubgroup.closure (Set.range fun σ ↦ (u σ : ZMod n) - 1)
    let I : AddSubgroup ℤ := G.comap (Int.castAddHom (ZMod n))
    have : IsAddCyclic I := AddSubgroup.isAddCyclic I
    obtain ⟨d, hd⟩ := IsAddCyclic.exists_generator (α := I)
    have hn_I : (n : ℤ) ∈ I := by
      change ((n : ℤ) : ZMod n) ∈ G
      simp [G]
    obtain ⟨cn, hcn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hd ⟨(n : ℤ), hn_I⟩)
    have hcn_eq : cn * (d : ℤ) = n := congrArg Subtype.val hcn
    have hd_dvd_n : (d : ℤ).natAbs ∣ n :=
      Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr ⟨cn, hcn_eq.symm.trans (mul_comm _ _)⟩)
    have hd_pos : 0 < (d : ℤ).natAbs := Nat.pos_of_dvd_of_pos hd_dvd_n hn
    have hM_G : (M : ZMod n) ∈ G := by
      have hk_zero : ((d : ℤ) : ZMod n) * ((n / (d : ℤ).natAbs : ℕ) : ZMod n) = 0 := by
        rw [← Int.cast_natCast (n / (d : ℤ).natAbs), ← Int.cast_mul]
        have hdvd_int : (n : ℤ) ∣ (d : ℤ) * ((n / (d : ℤ).natAbs : ℕ) : ℤ) := by
          obtain ⟨q, hq⟩ := hd_dvd_n
          have hq_div : n / (d : ℤ).natAbs = q := by rw [hq, Nat.mul_div_cancel_left q hd_pos]
          rw [hq_div]
          rcases Int.natAbs_eq (d : ℤ) with hd_eq | hd_eq
          · refine ⟨1, ?_⟩
            rw [hd_eq, hq, Nat.cast_mul, mul_one]
          · refine ⟨-1, ?_⟩
            rw [hd_eq, hq, Nat.cast_mul]
            ring
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hdvd_int
      have hσ_zero : ∀ σ : E ≃ₐ[K] E,
          ((u σ : ZMod n) - 1) * ((n / (d : ℤ).natAbs : ℕ) : ZMod n) = 0 := by
        intro σ
        obtain ⟨y, hy⟩ := ZMod.intCast_surjective ((u σ : ZMod n) - 1)
        have hyI : y ∈ I := by
          change (y : ZMod n) ∈ G
          rw [hy]
          exact AddSubgroup.subset_closure ⟨σ, rfl⟩
        obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp (hd ⟨y, hyI⟩)
        have hcy : c * (d : ℤ) = y := congrArg Subtype.val hc
        rw [← hy, ← hcy, Int.cast_mul, mul_assoc, hk_zero, mul_zero]
      have hM_zero := (hM_iff ((n / (d : ℤ).natAbs : ℕ) : ZMod n)).mpr hσ_zero
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hM_zero
      rcases hM_zero with ⟨q, hq⟩
      have hnm_pos : 0 < n / (d : ℤ).natAbs :=
        Nat.div_pos (Nat.le_of_dvd hn hd_dvd_n) hd_pos
      have hn_eq : n = (d : ℤ).natAbs * (n / (d : ℤ).natAbs) :=
        (Nat.mul_div_cancel' hd_dvd_n).symm
      have hq' : (n / (d : ℤ).natAbs) * M = (n / (d : ℤ).natAbs) * ((d : ℤ).natAbs * q) := by
        calc
          (n / (d : ℤ).natAbs) * M = M * (n / (d : ℤ).natAbs) := mul_comm _ _
          _ = n * q := hq
          _ = (d : ℤ).natAbs * (n / (d : ℤ).natAbs) * q := by rw [← hn_eq]
          _ = (n / (d : ℤ).natAbs) * ((d : ℤ).natAbs * q) := by ring
      obtain ⟨qM, hqM⟩ : (d : ℤ).natAbs ∣ M := ⟨q, mul_left_cancel₀ hnm_pos.ne' hq'⟩
      have hM_I : (M : ℤ) ∈ I := by
        rcases Int.natAbs_eq (d : ℤ) with hd_eq | hd_eq
        · have hmem : ((qM : ℤ) • d : I).1 ∈ I := ((qM : ℤ) • d).2
          have hval : (((qM : ℤ) • d : I) : ℤ) = (M : ℤ) := by
            change (qM : ℤ) * (d : ℤ) = (M : ℤ)
            rw [hqM, Nat.cast_mul, ← hd_eq, mul_comm]
          rw [hval] at hmem
          exact hmem
        · have hmem : (-(qM : ℤ) • d : I).1 ∈ I := (-(qM : ℤ) • d).2
          have hval : ((-(qM : ℤ) • d : I) : ℤ) = (M : ℤ) := by
            change -(qM : ℤ) * (d : ℤ) = (M : ℤ)
            rw [hqM, Nat.cast_mul]
            linear_combination -(qM : ℤ) * hd_eq
          rw [hval] at hmem
          exact hmem
      have hM_G' : ((M : ℤ) : ZMod n) ∈ G := hM_I
      simpa using hM_G'
    have hk₀_exists : ∃ k₀ : ZMod n,
        ∀ τ : E ≃ₐ[K] E, (M : ZMod n) * v τ = ((u τ : ZMod n) - 1) * k₀ := by
      have hG_prop : ∀ g ∈ G, ∃ k₀ : ZMod n,
          ∀ τ : E ≃ₐ[K] E, g * v τ = ((u τ : ZMod n) - 1) * k₀ := by
        intro g hg
        induction hg using AddSubgroup.closure_induction with
        | mem x hx =>
          rcases hx with ⟨σ, rfl⟩
          exact ⟨v σ, fun τ ↦ hcomm σ τ⟩
        | zero => exact ⟨0, fun τ ↦ by simp⟩
        | add x y _ _ hx hy =>
          rcases hx with ⟨kx, hkx⟩
          rcases hy with ⟨ky, hky⟩
          exact ⟨kx + ky, fun τ ↦ by rw [add_mul, hkx τ, hky τ, mul_add]⟩
        | neg x _ hx =>
          rcases hx with ⟨kx, hkx⟩
          exact ⟨-kx, fun τ ↦ by rw [neg_mul, hkx τ, mul_neg]⟩
      exact hG_prop (M : ZMod n) hM_G
    obtain ⟨k₀, hk₀⟩ := hk₀_exists
    have hfix_b : ∀ τ : E ≃ₐ[K] E,
        τ (((uα ^ M * (uζ ^ k₀.val)⁻¹ : Eˣ) : E)) = ((uα ^ M * (uζ ^ k₀.val)⁻¹ : Eˣ) : E) := by
      intro τ
      change ((Units.map τ.toMonoidHom (uα ^ M * (uζ ^ k₀.val)⁻¹) : Eˣ) : E) =
        ((uα ^ M * (uζ ^ k₀.val)⁻¹ : Eˣ) : E)
      apply congrArg Units.val
      have hact1 :
          Units.map τ.toMonoidHom (uα ^ M) = uζ ^ ((M : ZMod n) * v τ).val * uα ^ M := by
        rw [map_pow, hv_spec τ, mul_pow, pow_right_comm, ← TauCeti.pow_val_natCast huζ_pow M,
          TauCeti.pow_val_mul huζ_pow]
      have hact2 : Units.map τ.toMonoidHom (uζ ^ k₀.val)⁻¹ =
          (uζ ^ ((u τ : ZMod n) * k₀).val)⁻¹ := by
        rw [map_inv, huζ_pow_mul τ k₀]
      have hadd : uζ ^ ((M : ZMod n) * v τ).val * (uζ ^ ((u τ : ZMod n) * k₀).val)⁻¹ =
          (uζ ^ k₀.val)⁻¹ := by
        have hsum : (M : ZMod n) * v τ + k₀ = (u τ : ZMod n) * k₀ := by
          linear_combination hk₀ τ
        rw [← hsum, TauCeti.pow_val_add huζ_pow, mul_inv_rev, mul_comm (uζ ^ k₀.val)⁻¹,
          ← mul_assoc, mul_inv_cancel, one_mul]
      rw [map_mul, hact1, hact2]
      calc
        uζ ^ ((M : ZMod n) * v τ).val * uα ^ M * (uζ ^ ((u τ : ZMod n) * k₀).val)⁻¹
          = (uζ ^ ((M : ZMod n) * v τ).val * (uζ ^ ((u τ : ZMod n) * k₀).val)⁻¹) * uα ^ M := by
              ac_rfl
        _ = (uζ ^ k₀.val)⁻¹ * uα ^ M := by rw [hadd]
        _ = uα ^ M * (uζ ^ k₀.val)⁻¹ := mul_comm _ _
    have hmem_range : (((uα ^ M * (uζ ^ k₀.val)⁻¹ : Eˣ) : E)) ∈ Set.range (algebraMap K E) := by
      rw [IsGalois.mem_range_algebraMap_iff_fixed]
      exact hfix_b
    obtain ⟨bK, hbK⟩ := hmem_range
    have hbK_ne : bK ≠ 0 := by
      rintro rfl
      rw [map_zero] at hbK
      exact (uα ^ M * (uζ ^ k₀.val)⁻¹).ne_zero hbK.symm
    let b : Kˣ := Units.mk0 bK hbK_ne
    have hb_eq : uα ^ M = ιU b * uζ ^ k₀.val := by
      have hbU : ιU b = uα ^ M * (uζ ^ k₀.val)⁻¹ := Units.ext hbK
      rw [hbU, mul_assoc, inv_mul_cancel, mul_one]
    refine ⟨M, hM_dvd, ⟨ηK.1, hηK_prim⟩, b, Units.map_injective (algebraMap K E).injective ?_⟩
    change ιU (a ^ M) = ιU (b ^ n)
    rw [map_pow, map_pow, ← huα_pow, ← pow_mul, mul_comm n M, pow_mul, hb_eq, mul_pow,
      ← pow_mul, mul_comm k₀.val n, pow_mul, huζ_pow, one_pow, mul_one]
  · rintro ⟨m, hm_dvd, ⟨η₀, hη₀⟩, ⟨b, hb⟩⟩ σ τ
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hn
    have hne_m : NeZero m := ⟨hm_pos.ne'⟩
    have hη₀E : IsPrimitiveRoot (algebraMap K E (η₀ : K)) m :=
      hη₀.map_of_injective (algebraMap K E).injective
    have hm_dvd_u : ∀ ρ : E ≃ₐ[K] E, ∃ q : ZMod n, (u ρ : ZMod n) - 1 = (m : ZMod n) * q := by
      intro ρ
      have hpow_m : (ζE ^ (n / m)) ^ m = 1 := by
        rw [← pow_mul, Nat.div_mul_cancel hm_dvd, hζE.pow_eq_one]
      obtain ⟨j, _, hj⟩ := hη₀E.eq_pow_of_pow_eq_one hpow_m
      have hfix_m : ρ (ζE ^ (n / m)) = ζE ^ (n / m) := by
        rw [← hj, map_pow]
        exact congrArg (· ^ j) (AlgEquiv.commutes ρ (η₀ : K))
      have hpow_eq : uζ ^ ((u ρ : ZMod n) * ((n / m : ℕ) : ZMod n)).val =
          uζ ^ (((n / m : ℕ) : ZMod n)).val := by
        apply Units.ext
        change ζE ^ ((u ρ : ZMod n) * ((n / m : ℕ) : ZMod n)).val =
          ζE ^ (((n / m : ℕ) : ZMod n)).val
        rw [TauCeti.pow_val_mul hζE.pow_eq_one (u ρ : ZMod n) ((n / m : ℕ) : ZMod n),
          TauCeti.pow_val_natCast hζE.pow_eq_one (n / m)]
        have hspec : ρ ζE = ζE ^ (u ρ : ZMod n).val := (hζE.autToPow_spec K ρ).symm
        have h1 : ρ (ζE ^ (n / m)) = (ρ ζE) ^ (n / m) := map_pow ρ ζE (n / m)
        rw [hspec, ← pow_mul, mul_comm (u ρ : ZMod n).val (n / m), pow_mul] at h1
        rw [← TauCeti.pow_val_natCast hζE.pow_eq_one (n / m), pow_right_comm,
          TauCeti.pow_val_natCast hζE.pow_eq_one (n / m)]
        exact h1.symm.trans hfix_m
      have hzero : ((u ρ : ZMod n) - 1) * ((n / m : ℕ) : ZMod n) = 0 := by
        linear_combination zmod_pow_inj hζE hpow_eq
      rw [← ZMod.natCast_zmod_val ((u ρ : ZMod n) - 1), ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff] at hzero
      rcases hzero with ⟨q_nat, hq_nat⟩
      have hnm_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hm_dvd) hm_pos
      have hn_eq : n = m * (n / m) := (Nat.mul_div_cancel' hm_dvd).symm
      have hq_nat' : (n / m) * ((u ρ : ZMod n) - 1).val = (n / m) * (m * q_nat) := by
        calc
          (n / m) * ((u ρ : ZMod n) - 1).val = ((u ρ : ZMod n) - 1).val * (n / m) := mul_comm _ _
          _ = n * q_nat := hq_nat
          _ = m * (n / m) * q_nat := by rw [← hn_eq]
          _ = (n / m) * (m * q_nat) := by ring
      have hdvd_m : m ∣ ((u ρ : ZMod n) - 1).val :=
        ⟨q_nat, mul_left_cancel₀ hnm_pos.ne' hq_nat'⟩
      obtain ⟨q, hq⟩ := hdvd_m
      refine ⟨(q : ZMod n), ?_⟩
      rw [← ZMod.natCast_zmod_val ((u ρ : ZMod n) - 1), hq, Nat.cast_mul]
    have hk₀_exists : ∃ k₀ : ZMod n, uα ^ m = uζ ^ k₀.val * ιU b := by
      have hpow : (uα ^ m * (ιU b)⁻¹) ^ n = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm m n, pow_mul, huα_pow, inv_pow, ← map_pow, ← map_pow, hb,
          mul_inv_cancel]
      obtain ⟨j, _, hj⟩ := hζE.eq_pow_of_pow_eq_one (by simpa using congrArg Units.val hpow)
      refine ⟨(j : ZMod n), ?_⟩
      have hjU : uζ ^ (j : ZMod n).val = uα ^ m * (ιU b)⁻¹ := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_inv_eq_inv_val]
        change ζE ^ (j : ZMod n).val = (uα : E) ^ m * ((ιU b : Eˣ) : E)⁻¹
        rw [TauCeti.pow_val_natCast hζE.pow_eq_one j]
        exact hj
      rw [hjU, mul_assoc, inv_mul_cancel, mul_one]
    obtain ⟨k₀, hk₀⟩ := hk₀_exists
    have hmv_eq : ∀ ρ : E ≃ₐ[K] E, (m : ZMod n) * v ρ = ((u ρ : ZMod n) - 1) * k₀ := by
      intro ρ
      have hact1 :
          Units.map ρ.toMonoidHom (uα ^ m) = uζ ^ ((m : ZMod n) * v ρ).val * uα ^ m := by
        rw [map_pow, hv_spec ρ, mul_pow, pow_right_comm, ← TauCeti.pow_val_natCast huζ_pow m,
          TauCeti.pow_val_mul huζ_pow]
      have hact2 : Units.map ρ.toMonoidHom (uα ^ m) =
          uζ ^ (((u ρ : ZMod n) - 1) * k₀).val * uα ^ m := by
        have hadd : uζ ^ ((u ρ : ZMod n) * k₀).val =
            uζ ^ (((u ρ : ZMod n) - 1) * k₀).val * uζ ^ k₀.val := by
          rw [← TauCeti.pow_val_add huζ_pow]
          congr 2
          ring
        rw [hk₀, map_mul, huζ_pow_mul ρ k₀, show Units.map ρ.toMonoidHom (ιU b) = ιU b from
          Units.ext (AlgEquiv.commutes ρ (b : K)), hadd, mul_assoc, ← hk₀]
      exact zmod_pow_inj hζE (mul_right_cancel (hact1.symm.trans hact2))
    obtain ⟨qσ, hqσ⟩ := hm_dvd_u σ
    obtain ⟨qτ, hqτ⟩ := hm_dvd_u τ
    have hσ_diff : (m : ZMod n) * (v σ - qσ * k₀) = 0 := by
      rw [mul_sub, hmv_eq σ, hqσ]
      ring
    have hτ_diff : (m : ZMod n) * (v τ - qτ * k₀) = 0 := by
      rw [mul_sub, hmv_eq τ, hqτ]
      ring
    have hfix_diff : ∀ w : ZMod n, (m : ZMod n) * w = 0 → ((u σ : ZMod n) - 1) * w = 0 :=
      fun w hw ↦ by rw [hqσ]; linear_combination qσ * hw
    have h1 := hfix_diff (v τ - qτ * k₀) hτ_diff
    have h2 : ((u τ : ZMod n) - 1) * (v σ - qσ * k₀) = 0 := by
      rw [hqτ]
      linear_combination qτ * hσ_diff
    have h3 : ((u σ : ZMod n) - 1) * (qτ * k₀) = ((u τ : ZMod n) - 1) * (qσ * k₀) := by
      rw [hqσ, hqτ]
      ring
    linear_combination h1 - h2 + h3

end AbelianRadical

end IntermediateField

end PaperLib
