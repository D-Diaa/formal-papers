module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.PHenselianCriteria
public import PaperLib.RingTheory.Valuation.TameField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.ZMod.UnitsCyclic

import PaperLib.FieldTheory.KummerExtension.Capelli
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# `p`-Henselian Valuations: Kummer Eigenspace Descent

This module develops Kummer eigenspace descent for prime-degree Galois extensions over a
coprime-degree cyclotomic base extension under standard Lean axioms.

## Main declarations

- **Kummer eigenspace descent (`ValuationSubring`)**:
  `unique_comap_of_eigenspace_descend`, `exists_kummer_eigenspace_of_prime_galois`.
(See `CanonicalPHenselian` for incompatibility, full composition, comparability, and existence.)
-/

public section

universe u

open Polynomial IsLocalRing WithZero
open scoped IntermediateField

open ValuationSubring

namespace PaperLib.ValuationSubring

section PHenselianComposition

private theorem comap_pow_eq_self {F E : Type u} [Field F] [Field E] [Algebra F E]
    {W : ValuationSubring E} {e : E ≃ₐ[F] E} (he : W.comap e.toRingHom = W) (n : ℕ) :
    W.comap (e ^ n).toRingHom = W := by
  induction n with
  | zero => ext x; rfl
  | succ n ih =>
    ext x; rw [pow_succ', mem_comap]
    exact (SetLike.ext_iff.mp he ((e ^ n) x)).trans (SetLike.ext_iff.mp ih x)

/-- If `y ∈ K'` is a non-`p`-th-power in the `χ`-eigenspace over a cyclic extension `K' / K`
of degree coprime to `p`, then any `p`-Henselian valuation subring `A` of `K` with extension
`A'` to `K'` extends uniquely from `A'` to `AdjoinRoot (X ^ p - C y)`. -/
theorem unique_comap_of_eigenspace_descend {K : Type u} [Field K] {p : ℕ} (hp : p.Prime)
    {K' : Type u} [Field K'] [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K']
    {ζ : K'} (hζ : IsPrimitiveRoot ζ p) {χ : (K' ≃ₐ[K] K') →* (ZMod p)ˣ}
    (hχ_spec : ∀ σ : K' ≃ₐ[K] K', σ ζ = ζ ^ (χ σ).val.val)
    (hcop : Nat.Coprime (Nat.card (K' ≃ₐ[K] K')) p) (hcyc : IsCyclic (K' ≃ₐ[K] K'))
    {y : K'} (hy0 : y ≠ 0) (hno : ∀ z : K', z ^ p ≠ y)
    (heig : ∀ τ : K' ≃ₐ[K] K', ∃ c : K', τ y = y ^ (χ τ).val.val * c ^ p) :
    let _ : Fact (Irreducible (X ^ p - C y)) := ⟨irreducible_X_pow_sub_C_of_prime hp hno⟩
    ∀ (A : ValuationSubring K), A.IsPHenselian p →
      ∀ (A' : ValuationSubring K'), A'.comap (algebraMap K K') = A →
        ∀ M₁ M₂ : ValuationSubring (AdjoinRoot (X ^ p - C y)),
          M₁.comap (algebraMap K' _) = A' → M₂.comap (algebraMap K' _) = A' → M₁ = M₂ := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fact (Irreducible (X ^ p - C y)) := ⟨irreducible_X_pow_sub_C_of_prime hp hno⟩
  let M : Type u := AdjoinRoot (X ^ p - C y)
  have ⟨_, hdimM', _⟩ := isGalois_adjoinRoot_X_pow_sub_C hp hζ hno
  have _ : FiniteDimensional K M := Module.Finite.trans K' M
  set m : ℕ := Nat.card (K' ≃ₐ[K] K')
  have hdimM : Module.finrank K M = m * p := by
    rw [← Module.finrank_mul_finrank K K' M, (IsGalois.card_aut_eq_finrank K K').symm, hdimM']
  let α : M := AdjoinRoot.root (X ^ p - C y)
  have hαp : α ^ p = algebraMap K' M y := by
    have h0 := AdjoinRoot.eval₂_root (X ^ p - C y)
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0; exact h0
  have hα0 : α ≠ 0 := fun h0 ↦ hy0 ((algebraMap K' M).injective (by
    rw [← hαp, h0, zero_pow hp.ne_zero, map_zero]))
  have mkAut : ∀ (τ : K' ≃ₐ[K] K') (b : M), b ^ p = algebraMap K' M (τ y) →
      ∃ e : M ≃ₐ[K] M, (∀ x : K', e (algebraMap K' M x) = algebraMap K' M (τ x)) ∧ e α = b := by
    intro τ b hb
    let φ : M →+* M := AdjoinRoot.lift ((AdjoinRoot.of (X ^ p - C y)).comp τ.toRingHom) b (by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, sub_eq_zero]; exact hb)
    let φA : M →ₐ[K] M :=
      { toRingHom := φ
        commutes' := fun k ↦ by
          change φ (AdjoinRoot.of _ (algebraMap K K' k)) = AdjoinRoot.of _ (algebraMap K K' k)
          dsimp only [φ]; rw [AdjoinRoot.lift_of]; simp [τ.commutes] }
    refine ⟨AlgEquiv.ofBijective φA ⟨φA.toRingHom.injective, LinearMap.surjective_of_injective
        (f := φA.toLinearMap) φA.toRingHom.injective⟩,
      fun x ↦ by change φ (AdjoinRoot.of _ x) = _; dsimp only [φ]; rw [AdjoinRoot.lift_of]; rfl,
      by change φ α = b; dsimp only [φ, α]; rw [AdjoinRoot.lift_root]⟩
  obtain ⟨gK, hgK_fix, hgK_α⟩ := mkAut 1 (algebraMap K' M ζ * α) (by
    rw [mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul, hαp, AlgEquiv.one_apply])
  have hgK_pow : ∀ n : ℕ, (gK ^ n) α = algebraMap K' M (ζ ^ n) * α := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, hgK_fix, AlgEquiv.one_apply,
        hgK_α, ← mul_assoc, ← map_mul, ← pow_succ]
  have hgK_pow_fix : ∀ (n : ℕ) (x : K'), (gK ^ n) (algebraMap K' M x) = algebraMap K' M x :=
    fun n x ↦ by induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hgK_fix, AlgEquiv.one_apply]
  have hlift_ex : ∀ τ : K' ≃ₐ[K] K', ∃ e : M ≃ₐ[K] M,
      (∀ x : K', e (algebraMap K' M x) = algebraMap K' M (τ x)) ∧ e * gK = gK * e := fun τ ↦ by
    obtain ⟨c, hc⟩ := heig τ
    obtain ⟨e, he_fix, he_α⟩ := mkAut τ (algebraMap K' M c * α ^ (χ τ).val.val) (by
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (χ τ).val.val p, pow_mul, hαp, ← map_pow,
        ← map_mul, mul_comm, ← hc])
    refine ⟨e, he_fix, AlgEquiv.ext fun z ↦ RingHom.congr_fun
      (AdjoinRoot.ringHom_ext (f := (e * gK).toRingHom) (g := (gK * e).toRingHom)
        (RingHom.ext fun x ↦ by
          change e (gK (algebraMap K' M x)) = gK (e (algebraMap K' M x))
          rw [hgK_fix, AlgEquiv.one_apply, he_fix, hgK_fix, AlgEquiv.one_apply]) (by
          change e (gK α) = gK (e α)
          rw [hgK_α, map_mul, he_fix, hχ_spec τ, he_α, map_mul, hgK_fix, AlgEquiv.one_apply,
            map_pow gK, hgK_α, mul_pow, map_pow]; ring)) z⟩
  let liftτ : (K' ≃ₐ[K] K') → (M ≃ₐ[K] M) := fun τ ↦ (hlift_ex τ).choose
  have hlift_fix : ∀ τ x, liftτ τ (algebraMap K' M x) = algebraMap K' M (τ x) :=
    fun τ ↦ (hlift_ex τ).choose_spec.1
  have hlift_comm : ∀ τ, liftτ τ * gK = gK * liftτ τ := fun τ ↦ (hlift_ex τ).choose_spec.2
  let Φ : Fin p × (K' ≃ₐ[K] K') → (M ≃ₐ[K] M) := fun ⟨i, τ⟩ ↦ gK ^ (i : ℕ) * liftτ τ
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨i₁, τ₁⟩ ⟨i₂, τ₂⟩ h
    have hτ : τ₁ = τ₂ := AlgEquiv.ext fun x ↦ (algebraMap K' M).injective (by
      simpa only [Φ, AlgEquiv.mul_apply, hlift_fix, hgK_pow_fix] using
        AlgEquiv.ext_iff.mp h (algebraMap K' M x))
    subst hτ
    have hζ_eq : ζ ^ (i₁ : ℕ) = ζ ^ (i₂ : ℕ) :=
      (algebraMap K' M).injective (mul_right_cancel₀ hα0 (by
        have := AlgEquiv.ext_iff.mp (mul_right_cancel h) α; rwa [hgK_pow, hgK_pow] at this))
    exact Prod.ext (Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr i₁.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr i₂.isLt)) hζ_eq)) rfl
  have haut_le : Nat.card (M ≃ₐ[K] M) ≤ m * p := by
    rw [← hdimM]; let H : Subgroup (M ≃ₐ[K] M) := ⊤
    have hmul := Module.finrank_mul_finrank K (IntermediateField.fixedField H) M
    have hpos : 0 < Module.finrank K (IntermediateField.fixedField H) := Module.finrank_pos
    rw [IntermediateField.finrank_fixedField_eq_card H,
      Nat.card_congr Subgroup.topEquiv.toEquiv] at hmul
    nlinarith
  have hcard_prod : Nat.card (Fin p × (K' ≃ₐ[K] K')) = m * p := by
    rw [Nat.card_prod, Nat.card_fin, mul_comm]
  have hcardM : Nat.card (M ≃ₐ[K] M) = m * p :=
    le_antisymm haut_le (hcard_prod ▸ Nat.card_le_card_of_injective Φ hΦ_inj)
  have _ : IsGalois K M :=
    IsGalois.of_card_aut_eq_finrank (F := K) (E := M) (hcardM.trans hdimM.symm)
  have hΦ_surj : Function.Surjective Φ :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact hcard_prod.trans hcardM.symm))).mp hΦ_inj
  have hfix_eq_gpow : ∀ σ : M ≃ₐ[K] M, (∀ x : K', σ (algebraMap K' M x) = algebraMap K' M x) →
      ∃ k : ℕ, σ = gK ^ k := fun σ hσ ↦ by
    obtain ⟨k, _, hk⟩ := (hζ.map_of_injective (algebraMap K' M).injective).eq_pow_of_pow_eq_one
      (show (σ α * α⁻¹) ^ p = 1 by rw [mul_pow, inv_pow, ← map_pow, hαp, hσ,
        mul_inv_cancel₀ (by simpa [← hαp] using pow_ne_zero p hα0)])
    exact ⟨k, AlgEquiv.ext fun z ↦ RingHom.congr_fun (AdjoinRoot.ringHom_ext (f := σ.toRingHom)
      (g := (gK ^ k).toRingHom) (RingHom.ext fun x ↦ by
        change σ (algebraMap K' M x) = (gK ^ k) (algebraMap K' M x); rw [hσ, hgK_pow_fix]) (by
        change σ α = (gK ^ k) α; rw [hgK_pow, map_pow, hk, mul_assoc, inv_mul_cancel₀ hα0,
          mul_one])) z⟩
  have hcomm : ∀ σ₁ σ₂ : M ≃ₐ[K] M, σ₁ * σ₂ = σ₂ * σ₁ := by
    have hg_center : ∀ σ : M ≃ₐ[K] M, Commute σ gK := fun σ ↦ by
      obtain ⟨⟨_, τ⟩, rfl⟩ := hΦ_surj σ
      exact Commute.mul_left (Commute.pow_left rfl _) (hlift_comm τ)
    obtain ⟨τ₀, hτ₀⟩ := hcyc.exists_generator
    have hpow_fix : ∀ (k : ℤ) (z : K'),
        ((liftτ τ₀) ^ k) (algebraMap K' M z) = algebraMap K' M ((τ₀ ^ k) z) := fun k ↦ by
      induction k using Int.induction_on with
      | zero => intro z; simp
      | succ k ih => intro z; rw [zpow_add_one, AlgEquiv.mul_apply, hlift_fix, ih, zpow_add_one,
          AlgEquiv.mul_apply]
      | pred k ih =>
        intro z
        have hinv : (liftτ τ₀)⁻¹ (algebraMap K' M z) = algebraMap K' M (τ₀⁻¹ z) :=
          (liftτ τ₀).injective (by
            rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hlift_fix,
              ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
        rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih, zpow_sub_one, AlgEquiv.mul_apply]
    have hex_gen : ∀ σ : M ≃ₐ[K] M, ∃ (k : ℕ) (n : ℤ), σ = gK ^ k * (liftτ τ₀) ^ n := fun σ ↦ by
      obtain ⟨⟨i, τ⟩, rfl⟩ := hΦ_surj σ; obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hτ₀ τ)
      obtain ⟨j, hj⟩ := hfix_eq_gpow (liftτ τ * ((liftτ τ₀) ^ n)⁻¹) fun x ↦ by
        rw [AlgEquiv.mul_apply, ← zpow_neg, hpow_fix, hlift_fix, ← AlgEquiv.mul_apply, ← hn,
          ← zpow_add, add_neg_cancel, zpow_zero, AlgEquiv.one_apply]
      exact ⟨(i : ℕ) + j, n, by
        dsimp [Φ]; rw [pow_add, mul_assoc, ← hj, mul_assoc, inv_mul_cancel, mul_one]⟩
    intro σ₁ σ₂; obtain ⟨k₁, n₁, rfl⟩ := hex_gen σ₁; obtain ⟨k₂, n₂, rfl⟩ := hex_gen σ₂
    exact ((Commute.pow_right (Commute.pow_left rfl k₁) k₂).mul_right
      ((hg_center _).symm.pow_left k₁)).mul_left
      (((hg_center _).pow_right k₂).mul_right (Commute.zpow_zpow_self _ n₁ n₂))
  let Q : Subgroup (M ≃ₐ[K] M) :=
    { carrier := {σ | σ ^ m = 1}, one_mem' := one_pow m
      mul_mem' := fun ha hb ↦ by
        change (_ * _) ^ m = 1; rw [Commute.mul_pow (hcomm _ _) m, ha, hb, one_mul]
      inv_mem' := fun ha ↦ by change (_⁻¹) ^ m = 1; rw [inv_pow, ha, inv_one] }
  have _ : Q.Normal := ⟨fun n hn g ↦ by
    change (g * n * g⁻¹) ^ m = 1; rw [hcomm g n, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
  have hgKp : gK ^ p = 1 := AlgEquiv.ext fun z ↦ RingHom.congr_fun (AdjoinRoot.ringHom_ext
    (f := (gK ^ p).toRingHom) (g := (1 : M ≃ₐ[K] M).toRingHom) (RingHom.ext fun x ↦ hgK_pow_fix p x)
    (by change (gK ^ p) α = α; rw [hgK_pow, hζ.pow_eq_one, map_one, one_mul])) z
  have hQ_card : Nat.card Q = m := by
    let res : Q → (K' ≃ₐ[K] K') := fun σ ↦ (hΦ_surj σ.1).choose.2
    have hres_spec : ∀ (σ : Q) (x : K'), σ.1 (algebraMap K' M x) = algebraMap K' M (res σ x) :=
      fun σ x ↦ by
        rw [← (hΦ_surj σ.1).choose_spec]; dsimp only [Φ, res]
        rw [AlgEquiv.mul_apply, hlift_fix, hgK_pow_fix]
    have hres_inj : Function.Injective res := fun σ₁ σ₂ h ↦ Subtype.ext (by
      obtain ⟨k, hk⟩ := hfix_eq_gpow (σ₁.1 * σ₂.1⁻¹) fun x ↦ by
        have h2 : σ₂.1⁻¹ (algebraMap K' M x) = algebraMap K' M ((res σ₂)⁻¹ x) := σ₂.1.injective (by
          rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hres_spec,
            ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
        rw [AlgEquiv.mul_apply, h2, hres_spec, h, ← AlgEquiv.mul_apply, mul_inv_cancel,
          AlgEquiv.one_apply]
      have hd : orderOf (σ₁.1 * σ₂.1⁻¹) ∣ Nat.gcd m p := Nat.dvd_gcd
        (orderOf_dvd_of_pow_eq_one (Q.mul_mem σ₁.2 (Q.inv_mem σ₂.2)))
        (orderOf_dvd_of_pow_eq_one (by rw [hk, ← pow_mul, mul_comm, pow_mul, hgKp, one_pow]))
      rw [hcop.gcd_eq_one, Nat.dvd_one] at hd; exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hd))
    have hres_surj : Function.Surjective res := fun τ ↦ by
      have hp_surj : Function.Surjective (fun σ : K' ≃ₐ[K] K' ↦ σ ^ p) :=
        (Finite.injective_iff_surjective (f := fun σ : K' ≃ₐ[K] K' ↦ σ ^ p)).mp fun σ₁ σ₂ h ↦ by
          dsimp only at h
          have hcomm' : σ₁ * σ₂ = σ₂ * σ₁ := by
            obtain ⟨g, hg⟩ := hcyc.exists_generator
            obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg σ₁)
            obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg σ₂)
            rw [← zpow_add, add_comm, zpow_add]
          have hd : orderOf (σ₁ * σ₂⁻¹) ∣ Nat.gcd m p := Nat.dvd_gcd
            (orderOf_dvd_of_pow_eq_one (by
              rw [show m = Fintype.card (K' ≃ₐ[K] K') from Nat.card_eq_fintype_card]
              exact pow_card_eq_one))
            (orderOf_dvd_of_pow_eq_one (by
              rw [Commute.mul_pow (Commute.inv_right hcomm'), inv_pow, h, mul_inv_cancel]))
          rw [hcop.gcd_eq_one, Nat.dvd_one] at hd
          exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hd)
      obtain ⟨τ', hτ'⟩ := hp_surj τ
      have hmemQ : (liftτ τ') ^ p ∈ Q := by
        change ((liftτ τ') ^ p) ^ m = 1
        rw [← pow_mul, mul_comm, ← hcardM, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      refine ⟨⟨(liftτ τ') ^ p, hmemQ⟩, AlgEquiv.ext fun x ↦ (algebraMap K' M).injective ?_⟩
      rw [← hres_spec ⟨(liftτ τ') ^ p, hmemQ⟩ x, ← hτ']
      have hlp : ∀ n : ℕ, ((liftτ τ') ^ n) (algebraMap K' M x) = algebraMap K' M ((τ' ^ n) x) :=
        fun n ↦ by induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, hlift_fix, pow_succ', AlgEquiv.mul_apply]
      exact hlp p
    exact Nat.card_congr (Equiv.ofBijective res ⟨hres_inj, hres_surj⟩)
  let L := IntermediateField.fixedField Q
  have hdimL : Module.finrank K L = p := by
    have hmul := Module.finrank_mul_finrank K L M
    rw [IntermediateField.finrank_fixedField_eq_card Q, hQ_card, hdimM] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K' ≃ₐ[K] K')) (by linarith)
  have _ : IsGalois K L := IsGalois.of_card_aut_eq_finrank (F := K) (E := L) (by
    have heq := Nat.card_congr (IsGalois.normalAutEquivQuotient Q).toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Q
    have hm0 : 0 < m := Nat.card_pos
    rw [hcardM, hQ_card] at hlag; exact heq.symm.trans ((by nlinarith : _ = p).trans hdimL.symm))
  dsimp only; intro A hA A' hA' M₁ M₂ hM₁ hM₂
  obtain ⟨σ, hσ⟩ := exists_comap_algEquiv_eq_of_isGalois (K := K') (L := M) hM₁ hM₂
  have hLeq : M₁.comap (algebraMap L M) = M₂.comap (algebraMap L M) := hA L hdimL _ _
    (by rw [comap_comap, show (algebraMap L M).comp (algebraMap K L) =
      (algebraMap K' M).comp (algebraMap K K') from rfl, ← comap_comap, hM₁, hA'])
    (by rw [comap_comap, show (algebraMap L M).comp (algebraMap K L) =
      (algebraMap K' M).comp (algebraMap K K') from rfl, ← comap_comap, hM₂, hA'])
  obtain ⟨h, hh⟩ := exists_comap_algEquiv_eq_of_isGalois (K := L) (L := M) rfl hLeq.symm
  let σK : M ≃ₐ[K] M := σ.restrictScalars K; let hK : M ≃ₐ[K] M := h.restrictScalars K
  have hhQ : hK ^ m = 1 :=
    (show hK ∈ Q from ((IsGalois.fixedField_eq_iff_fixingSubgroup_eq (K := L) (H := Q)).mp rfl) ▸
      (fun ⟨x, hx⟩ ↦ h.commutes ⟨x, hx⟩))
  have hσp : σK ^ p = 1 := by
    obtain ⟨k, hk⟩ := hfix_eq_gpow σK fun x ↦ σ.commutes x
    rw [hk, ← pow_mul, mul_comm, pow_mul, hgKp, one_pow]
  have hτ_fix : M₁.comap (σK * hK⁻¹).toRingHom = M₁ := by
    ext x; have h1 := SetLike.ext_iff.mp hσ (hK⁻¹ x); have h2 := SetLike.ext_iff.mp hh (hK⁻¹ x)
    change σK (hK⁻¹ x) ∈ M₁ ↔ x ∈ M₁; change σK (hK⁻¹ x) ∈ M₁ ↔ hK⁻¹ x ∈ M₂ at h1
    change hK (hK⁻¹ x) ∈ M₁ ↔ hK⁻¹ x ∈ M₂ at h2
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2; exact h1.trans h2.symm
  have hσm_fix : M₁.comap (σK ^ m).toRingHom = M₁ :=
    (by rw [Commute.mul_pow (hcomm _ _) m, inv_pow, hhQ, inv_one, mul_one] :
      (σK * hK⁻¹) ^ m = σK ^ m) ▸ comap_pow_eq_self hτ_fix m
  have hm_ne : (m : ZMod p) ≠ 0 := fun h0 ↦ hp.not_dvd_one (hcop.symm.dvd_of_dvd_mul_left (by
    rw [mul_one]; exact (ZMod.natCast_eq_zero_iff m p).mp h0))
  let r : ℕ := ((m : ZMod p)⁻¹).val
  have hmr : (m * r) % p = 1 % p := (ZMod.natCast_eq_natCast_iff _ _ p).mp (by
    simp [r, Nat.cast_mul, mul_inv_cancel₀ hm_ne])
  have hσ_eq : (σK ^ m) ^ r = σK := by
    rw [← pow_mul, ← Nat.div_add_mod (m * r) p, pow_add, pow_mul, hσp, one_pow, one_mul, hmr,
      Nat.mod_eq_of_lt hp.one_lt, pow_one]
  exact (hσ_eq ▸ comap_pow_eq_self hσm_fix r).symm.trans hσ

/-- Given a degree-`p` Galois extension `L / K` and a coprime-degree extension `K' / K`
containing a primitive `p`-th root of unity `ζ`, `L` embeds into a Kummer extension
`AdjoinRoot (X ^ p - C a)` over `K'` with `a` lying in the cyclotomic eigenspace. -/
theorem exists_kummer_eigenspace_of_prime_galois {K L K' : Type u} [Field K] [Field L]
    [Field K'] [Algebra K L] [Algebra K K'] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K K'] {p : ℕ} (hp : p.Prime) (hchar : (p : K) ≠ 0)
    (hdim : Module.finrank K L = p) (hcop : Nat.Coprime (Module.finrank K K') p)
    {ζ : K'} (hζ : IsPrimitiveRoot ζ p) :
    ∃ (a : K') (ha_no : ∀ z : K', z ^ p ≠ a),
      a ≠ 0 ∧
      (let _ : Fact (Irreducible (X ^ p - C a)) := ⟨irreducible_X_pow_sub_C_of_prime hp ha_no⟩
       Nonempty (L →ₐ[K] AdjoinRoot (X ^ p - C a))) ∧
      (∀ (τ : K' ≃ₐ[K] K') (u : (ZMod p)ˣ), τ ζ = ζ ^ u.val.val →
        ∃ c : K', τ a = a ^ u.val.val * c ^ p) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K L
  have hθ_int : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  let f : K[X] := minpoly K θ; have hf_mon : f.Monic := minpoly.monic hθ_int
  have hf_deg : f.natDegree = p := by
    have h1 := IntermediateField.adjoin.finrank hθ_int; rw [hθ] at h1
    have htop := LinearEquiv.finrank_eq
      (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv
    dsimp only [f]; omega
  have hf_sep : f.Separable := (IsGalois.to_isSeparable (F := K) (E := L)).isSeparable K θ
  have hf'_irr : Irreducible (f.map (algebraMap K K')) := by
    by_contra hred
    have hne0 : f.map (algebraMap K K') ≠ 0 := (hf_mon.map (algebraMap K K')).ne_zero
    have hnu : ¬ IsUnit (f.map (algebraMap K K')) := fun hu ↦ by
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hf_mon.natDegree_map, hf_deg] at h0; exact hp.ne_zero h0
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne0
    have hq_pos : 0 < q.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hq_irr)
    have hq_lt : q.natDegree < p := by
      refine lt_of_le_of_ne ((Polynomial.natDegree_le_of_dvd hq_dvd hne0).trans_eq
        (by rw [hf_mon.natDegree_map, hf_deg])) fun heq ↦ hred ?_
      obtain ⟨r, hr⟩ := hq_dvd; have hr0 : r ≠ 0 := fun h0 ↦ hne0 (by simp [hr, h0])
      have hrdeg : r.natDegree = 0 := by
        have := congrArg natDegree hr
        rw [hf_mon.natDegree_map, hf_deg, natDegree_mul hq_irr.ne_zero hr0, heq] at this; omega
      have hru : IsUnit r := by
        rw [eq_C_of_natDegree_eq_zero hrdeg]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ hr0
          (by rw [eq_C_of_natDegree_eq_zero hrdeg, h0, map_zero]))
      exact Associated.irreducible ⟨hru.unit, by rw [hr, IsUnit.unit_spec]⟩ hq_irr
    have _ : Fact (Irreducible q) := ⟨hq_irr⟩; let E : Type u := AdjoinRoot q
    have _ : FiniteDimensional K' E := (AdjoinRoot.powerBasis hq_irr.ne_zero).finite
    have hdimE : Module.finrank K E = Module.finrank K K' * q.natDegree := by
      rw [← Module.finrank_mul_finrank K K' E, (AdjoinRoot.powerBasis hq_irr.ne_zero).finrank,
        AdjoinRoot.powerBasis_dim]
    have hroot_f : Polynomial.eval₂ (algebraMap K E) (AdjoinRoot.root q) f = 0 := by
      obtain ⟨r, hr⟩ := hq_dvd
      rw [IsScalarTower.algebraMap_eq K K' E, ← Polynomial.eval₂_map, hr, eval₂_mul]
      change eval₂ (AdjoinRoot.of q) (AdjoinRoot.root q) q * _ = 0
      rw [AdjoinRoot.eval₂_root, zero_mul]
    let liftf : AdjoinRoot f →ₐ[K] E :=
      { AdjoinRoot.lift (algebraMap K E) (AdjoinRoot.root q) hroot_f with
        commutes' := fun _ ↦ AdjoinRoot.lift_of _ }
    let φL : L →ₐ[K] E :=
      liftf.comp ((IntermediateField.adjoinRootEquivAdjoin K hθ_int).symm.toAlgHom.comp
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hθ.symm)).toAlgHom)
    let _ : Algebra L E := φL.toRingHom.toAlgebra
    have _ : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun k ↦ (φL.commutes k).symm
    have hdvd : Module.finrank K L ∣ Module.finrank K E :=
      ⟨Module.finrank L E, (Module.finrank_mul_finrank K L E).symm⟩
    rw [hdim, hdimE] at hdvd
    exact Nat.not_dvd_of_pos_of_lt hq_pos hq_lt (hcop.symm.dvd_of_dvd_mul_left hdvd)
  have _ : Fact (Irreducible (f.map (algebraMap K K'))) := ⟨hf'_irr⟩
  let M : Type u := AdjoinRoot (f.map (algebraMap K K'))
  have _ : FiniteDimensional K' M := (AdjoinRoot.powerBasis hf'_irr.ne_zero).finite
  have hdimM' : Module.finrank K' M = p := by
    rw [(AdjoinRoot.powerBasis hf'_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      hf_mon.natDegree_map, hf_deg]
  have hroot_fM : Polynomial.eval₂ (algebraMap K M)
      (AdjoinRoot.root (f.map (algebraMap K K'))) f = 0 := by
    rw [IsScalarTower.algebraMap_eq K K' M, ← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root _
  let liftfM : AdjoinRoot f →ₐ[K] M :=
    { AdjoinRoot.lift (algebraMap K M) (AdjoinRoot.root (f.map (algebraMap K K'))) hroot_fM with
      commutes' := fun _ ↦ AdjoinRoot.lift_of _ }
  let ιL : L →ₐ[K] M :=
    liftfM.comp ((IntermediateField.adjoinRootEquivAdjoin K hθ_int).symm.toAlgHom.comp
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hθ.symm)).toAlgHom)
  have hιL_θ : ιL θ = AdjoinRoot.root (f.map (algebraMap K K')) := by
    change liftfM ((IntermediateField.adjoinRootEquivAdjoin K hθ_int).symm
      ⟨θ, hθ ▸ IntermediateField.mem_top⟩) = _
    have hsymm : (IntermediateField.adjoinRootEquivAdjoin K hθ_int).symm
        ⟨θ, hθ ▸ IntermediateField.mem_top⟩ = AdjoinRoot.root f :=
      (IntermediateField.adjoinRootEquivAdjoin K hθ_int).symm_apply_eq.mpr (Subtype.ext (by
        have hrt_gen : Polynomial.eval₂ (Algebra.ofId K K⟮θ⟯)
            (IntermediateField.AdjoinSimple.gen K θ) (minpoly K θ) = 0 := by
          change Polynomial.aeval (IntermediateField.AdjoinSimple.gen K θ) (minpoly K θ) = 0
          exact Subtype.ext (by simp)
        change θ = ((AdjoinRoot.liftAlgHom (minpoly K θ) (Algebra.ofId K K⟮θ⟯)
          (IntermediateField.AdjoinSimple.gen K θ) hrt_gen) (AdjoinRoot.root (minpoly K θ))).1
        rw [AdjoinRoot.liftAlgHom_root]; rfl))
    rw [hsymm]; exact AdjoinRoot.lift_root hroot_fM
  have hfM_splits : ((f.map (algebraMap K K')).map (algebraMap K' M)).Splits := by
    rw [show (f.map (algebraMap K K')).map (algebraMap K' M) =
        (f.map (algebraMap K L)).map ιL.toRingHom by
      rw [Polynomial.map_map, Polynomial.map_map]; congr 1; ext k; exact (ιL.commutes k).symm]
    exact (IsGalois.to_normal (F := K) (E := L)).splits θ |>.map ιL.toRingHom
  have _ : (f.map (algebraMap K K')).IsSplittingField K' M := ⟨hfM_splits, top_unique fun x _ ↦ by
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      rw [← AdjoinRoot.aeval_eq q, Polynomial.aeval_eq_sum_range]
      refine Subalgebra.sum_mem _ fun i _ ↦ ?_; rw [Algebra.smul_def]
      have hrt : AdjoinRoot.root (f.map (algebraMap K K')) ∈
          (f.map (algebraMap K K')).rootSet M := by
        rw [Polynomial.mem_rootSet_of_ne hf'_irr.ne_zero, Polynomial.aeval_def]
        exact AdjoinRoot.eval₂_root (f.map (algebraMap K K'))
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin hrt) i)⟩
  have _ : IsGalois K' M :=
    IsGalois.of_separable_splitting_field (p := f.map (algebraMap K K')) hf_sep.map
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (p : K') := ⟨fun h0 ↦ hchar ((algebraMap K K').injective (by simpa using h0))⟩
  have hcycM' : IsCyclic (M ≃ₐ[K'] M) :=
    isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank K' M).trans hdimM')
  obtain ⟨a, β, hβp, hβ_top⟩ :=
    (PaperLib.IsGalois.isGalois_and_isCyclic_and_finrank_dvd_iff_exists_pow_eq
      (K := K') (L := M) (n := p)
      ⟨ζ, (mem_primitiveRoots hp.pos).mpr hζ⟩).mp ⟨inferInstance, inferInstance, hcycM', hdimM'.dvd⟩
  have ha_no : ∀ z : K', z ^ p ≠ a := fun z hz ↦ by
    have hnotbot : ¬ K'⟮β⟯ ≤ ⊥ := fun hle ↦ by
      rw [hβ_top] at hle
      have h1 := congrArg (fun E : IntermediateField K' M ↦ Module.finrank K' E)
        (le_antisymm hle bot_le)
      rw [(LinearEquiv.finrank_eq
        (IntermediateField.topEquiv (F := K') (E := M)).toLinearEquiv).trans hdimM',
        IntermediateField.finrank_bot] at h1
      exact hp.ne_one h1
    have hβ0 : β ≠ 0 := fun h0 ↦ hnotbot (IntermediateField.adjoin_simple_le_iff.mpr
      (h0 ▸ (⊥ : IntermediateField K' M).zero_mem))
    have hz0 : z ≠ 0 := fun h0 ↦
      pow_ne_zero p hβ0 (by rw [hβp, ← hz, h0, zero_pow hp.ne_zero, map_zero])
    obtain ⟨k, _, hk⟩ := (hζ.map_of_injective (algebraMap K' M).injective).eq_pow_of_pow_eq_one
      (show (β * (algebraMap K' M z)⁻¹) ^ p = 1 by
        rw [mul_pow, inv_pow, ← map_pow, hz, hβp,
          mul_inv_cancel₀ (by simpa [← hβp] using pow_ne_zero p hβ0)])
    exact hnotbot (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_bot.mpr
      ⟨ζ ^ k * z, by rw [map_mul, map_pow, hk, mul_assoc, inv_mul_cancel₀ (by simpa using hz0),
        mul_one]⟩))
  have ha0 : a ≠ 0 := fun h0 ↦ ha_no 0 (by rw [zero_pow hp.ne_zero, h0])
  have hβ0 : β ≠ 0 := fun h0 ↦ ha0 ((algebraMap K' M).injective (by
    rw [← hβp, h0, zero_pow hp.ne_zero, map_zero]))
  have _ : Fact (Irreducible (X ^ p - C a)) := ⟨irreducible_X_pow_sub_C_of_prime hp ha_no⟩
  have ⟨_, hdimKa, _⟩ := isGalois_adjoinRoot_X_pow_sub_C hp hζ ha_no
  let toM : AdjoinRoot (X ^ p - C a) →ₐ[K'] M :=
    { AdjoinRoot.lift (algebraMap K' M) β
        (by simp only [eval₂_sub, eval₂_X_pow, eval₂_C, hβp, sub_self]) with
      commutes' := fun _ ↦ AdjoinRoot.lift_of _ }
  let eM : AdjoinRoot (X ^ p - C a) ≃ₐ[K'] M := AlgEquiv.ofBijective toM
    ⟨toM.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := toM.toLinearMap)
      (hdimKa.trans hdimM'.symm)).mp toM.injective⟩
  refine ⟨a, ha_no, ha0, ⟨(eM.symm.restrictScalars K).toAlgHom.comp ιL⟩, fun τ u hτζ ↦ ?_⟩
  have hmap_f : (f.map (algebraMap K K')).map τ.toRingHom = f.map (algebraMap K K') := by
    rw [Polynomial.map_map]; congr 1; ext k; exact τ.commutes k
  let hφ : M →+* M := AdjoinRoot.lift ((AdjoinRoot.of _).comp τ.toRingHom)
    (AdjoinRoot.root (f.map (algebraMap K K'))) (by
      rw [← Polynomial.eval₂_map, hmap_f]; exact AdjoinRoot.eval₂_root _)
  have hφ_fix : ∀ x : K', hφ (algebraMap K' M x) = algebraMap K' M (τ x) := fun x ↦ by
    change hφ (AdjoinRoot.of _ x) = _; dsimp only [hφ]; rw [AdjoinRoot.lift_of]; rfl
  have hφ_L : ∀ x : L, hφ (ιL x) = ιL x := fun x ↦ by
    have hx : x ∈ K⟮θ⟯ := hθ ▸ IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.mp hy, hιL_θ]; dsimp only [hφ]; rw [AdjoinRoot.lift_root]
    | algebraMap k =>
      rw [ιL.commutes, IsScalarTower.algebraMap_apply K K' M, hφ_fix, τ.commutes]
    | add _ _ _ _ ihy ihz => rw [map_add, map_add, ihy, ihz]
    | mul _ _ _ _ ihy ihz => rw [map_mul, map_mul, ihy, ihz]
    | inv _ _ ihy => rw [map_inv₀, map_inv₀, ihy]
  have hcardM' : Nat.card (M ≃ₐ[K'] M) = p := (IsGalois.card_aut_eq_finrank K' M).trans hdimM'
  have _ : Nontrivial (M ≃ₐ[K'] M) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcardM'.symm ▸ hp.one_lt)
  obtain ⟨g, hg_ne1⟩ := exists_ne (1 : M ≃ₐ[K'] M)
  have hg_comm : ∀ z : M, hφ (g z) = g (hφ z) := fun z ↦ RingHom.congr_fun
    (AdjoinRoot.ringHom_ext (f := hφ.comp g.toRingHom) (g := g.toRingHom.comp hφ)
      (RingHom.ext fun x ↦ by
        change hφ (g (algebraMap K' M x)) = g (hφ (algebraMap K' M x))
        rw [g.commutes, hφ_fix, g.commutes]) (by
        change hφ (g (AdjoinRoot.root _)) = g (hφ (AdjoinRoot.root _))
        rw [show hφ (AdjoinRoot.root (f.map (algebraMap K K'))) =
          AdjoinRoot.root (f.map (algebraMap K K')) by dsimp only [hφ]; rw [AdjoinRoot.lift_root]]
        have hrt : ((f.map (algebraMap K L)).map ιL.toRingHom).IsRoot
            (g (AdjoinRoot.root (f.map (algebraMap K K')))) := by
          rw [IsRoot, Polynomial.eval_map, Polynomial.eval₂_map,
            show ιL.toRingHom.comp (algebraMap K L) = algebraMap K M from
              RingHom.ext fun k ↦ ιL.commutes k,
            show algebraMap K M = g.toRingHom.comp (algebraMap K M) from RingHom.ext fun k ↦ by
              rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K K' M]
              exact (g.commutes (algebraMap K K' k)).symm]
          change Polynomial.eval₂ (g.toRingHom.comp (algebraMap K M))
            (g.toRingHom (AdjoinRoot.root _)) f = 0
          rw [← Polynomial.hom_eval₂, hroot_fM, map_zero]
        have hlc1 : (f.map (algebraMap K L)).leadingCoeff = 1 := (hf_mon.map _).leadingCoeff
        rw [Polynomial.Splits.eq_prod_roots ((IsGalois.to_normal (F := K) (E := L)).splits θ), hlc1,
          map_one, one_mul, Polynomial.map_multiset_prod] at hrt
        simp only [IsRoot, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
          Multiset.mem_map] at hrt
        obtain ⟨_, ⟨q, hq, rfl⟩, hr0⟩ := hrt; obtain ⟨r, _, rfl⟩ := hq
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X,
          eval_C, sub_eq_zero] at hr0
        rw [hr0]; exact hφ_L r)) z
  have hgβ_pow : (g β * β⁻¹) ^ p = 1 := by
    rw [mul_pow, inv_pow, ← map_pow, hβp, g.commutes,
      mul_inv_cancel₀ (by rw [← hβp]; exact pow_ne_zero p hβ0)]
  obtain ⟨k, _, hk⟩ :=
    (hζ.map_of_injective (algebraMap K' M).injective).eq_pow_of_pow_eq_one hgβ_pow
  have hgβ : g β = algebraMap K' M (ζ ^ k) * β := by
    rw [map_pow, hk, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
  have hfix_ratio : g (hφ β * (β ^ u.val.val)⁻¹) = hφ β * (β ^ u.val.val)⁻¹ := by
    rw [map_mul, map_inv₀, map_pow, ← hg_comm β, hgβ, map_mul, hφ_fix, map_pow, hτζ,
      mul_pow, ← map_pow, ← pow_mul, mul_comm u.val.val k, pow_mul, map_pow]
    have hζk : algebraMap K' M (ζ ^ k) ^ u.val.val ≠ 0 :=
      pow_ne_zero _ ((map_ne_zero_iff (algebraMap K' M) (algebraMap K' M).injective).mpr
        (pow_ne_zero k (hζ.ne_zero hp.ne_zero)))
    rw [mul_inv, mul_comm (algebraMap K' M (ζ ^ k) ^ u.val.val) (hφ β), mul_assoc,
      ← mul_assoc (algebraMap K' M (ζ ^ k) ^ u.val.val), mul_inv_cancel₀ hζk, one_mul]
  obtain ⟨_, _, hsurj_g⟩ := orderOf_and_bijective_pow_of_prime_galois hp hdimM' hg_ne1
  have hfix_all : ∀ σ : M ≃ₐ[K'] M, σ (hφ β * (β ^ u.val.val)⁻¹) = hφ β * (β ^ u.val.val)⁻¹ := by
    have hstep : ∀ n : ℕ, (g ^ n) (hφ β * (β ^ u.val.val)⁻¹) = hφ β * (β ^ u.val.val)⁻¹ := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix_ratio]
    intro σ; obtain ⟨⟨i, _⟩, rfl⟩ := hsurj_g σ; exact hstep i
  have hmem_fix : hφ β * (β ^ u.val.val)⁻¹ ∈
      IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[K'] M)) := fun ⟨σ, _⟩ ↦ hfix_all σ
  rw [IsGalois.fixedField_top] at hmem_fix
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem_fix
  refine ⟨c, (algebraMap K' M).injective ?_⟩
  rw [map_mul, map_pow, map_pow, hc, ← hβp, ← hφ_fix, ← hβp, map_pow, mul_pow, inv_pow,
    ← pow_mul, mul_comm p, pow_mul, mul_comm (hφ β ^ p), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero p (pow_ne_zero _ hβ0)), one_mul]

end PHenselianComposition

end PaperLib.ValuationSubring
