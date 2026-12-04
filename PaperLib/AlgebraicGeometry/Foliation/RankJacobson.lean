module

public import PaperLib.AlgebraicGeometry.Foliation.JacobsonDegree
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import TauCeti.RingTheory.Derivation.Localization

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Finite-Rank `p`-Closed Foliations and General Jacobson Correspondence

This module extends the rank-one Jacobson theory
(`PaperLib.AlgebraicGeometry.Foliation.JacobsonDegree`) to arbitrary finite-rank Lie-involutive
`p`-closed derivation submodules over fields of prime characteristic `p`:

1. **Involutivity, `p`-closedness, and height-`≤ 1` pure inseparability of annihilators**:
   - Every annihilator submodule `Derivation.annihilatorSubmodule k S` of a subset `S ⊆ K` is
     automatically Lie-involutive (`Derivation.isInvolutive_annihilatorSubmodule`) and `p`-closed
     in exponential characteristic `p` (`Derivation.isPClosed_annihilatorSubmodule`).
   - For any subset `S ⊆ Derivation k K K` in prime exponential characteristic `p`, every `p`-th
     power lies in `invariantSubfield k S` (`Derivation.pow_expChar_mem_invariantSubfield`), so
     `K / invariantSubfield k S` has height `≤ 1` and is purely inseparable
     (`Derivation.isPurelyInseparable_invariantSubfield`).
2. **General finite-rank Jacobson degree and recovery theorem**:
   - For any finite-dimensional Lie-involutive `p`-closed `K`-subspace `F ≤ Derivation k K K` in
     prime characteristic `p` with invariant subfield `L = invariantSubfield k F`:
     `FiniteDimensional L K` (`Derivation.jacobson_finiteDimensional_of_isInvolutive`),
     exact degree `Module.finrank L K = p ^ Module.finrank K F`
     (`Derivation.jacobson_finrank_eq_of_isInvolutive`), and full annihilator recovery
     `F = annihilatorSubmodule k (L : Set K)`
     (`Derivation.jacobson_eq_annihilator_of_isInvolutive`).
   - Conversely, for any finite-dimensional intermediate field `L : IntermediateField k K` of height
     `≤ 1` (`∀ x : K, x ^ p ∈ L`), `annihilatorSubmodule k (L : Set K)` is finite-dimensional over
     `K` (`Derivation.finiteDimensional_annihilatorSubmodule`), satisfies
     `invariantSubfield k (annihilatorSubmodule k (L : Set K) : Set _) = L.toSubfield`
     (`Derivation.invariantSubfield_annihilatorSubmodule_eq`), and has
     `Module.finrank L K = p ^ Module.finrank K (annihilatorSubmodule k (L : Set K))`
     (`Derivation.finrank_eq_prime_pow_annihilatorSubmodule`).
3. **`[Nontrivial]` rank-two witness**:
   - Over fraction fields of `MvPolynomial (Fin 2) (ZMod p)` and `MvPolynomial (Fin 3) (ZMod p)`
     (`p` prime), the partial-derivative foliations are rank-two Lie-involutive `p`-closed
     foliations whose invariant extensions have exact degree `p ^ 2` (with the `Fin 3` witness
     additionally proper: `F ≠ ⊥` and `F ≠ ⊤`).

## Main declarations

* `Derivation.isInvolutive_annihilatorSubmodule`: Lie involutivity of `annihilatorSubmodule k S`.
* `Derivation.isPClosed_annihilatorSubmodule`: `p`-closedness of `annihilatorSubmodule k S`.
* `Derivation.pow_expChar_mem_invariantSubfield`: `p`-th powers lie in `invariantSubfield k S` in
  exponential characteristic `p > 1`.
* `Derivation.isPurelyInseparable_invariantSubfield`:
  `IsPurelyInseparable (invariantSubfield k S) K` in prime exponential characteristic `p`.
* `Derivation.jacobson_finiteDimensional_of_isInvolutive`: finite-dimensionality of `K / K^F` for
  finite-rank involutive `p`-closed foliations.
* `Derivation.jacobson_finrank_eq_of_isInvolutive`: `Module.finrank K^F K = p ^ Module.finrank K F`.
* `Derivation.jacobson_eq_annihilator_of_isInvolutive`:
  `F = annihilatorSubmodule k (K^F : Set K)`.
* `Derivation.finiteDimensional_annihilatorSubmodule`: finite-dimensionality of
  `annihilatorSubmodule k (L : Set K)` for finite extensions `L / k` inside `K`.
* `Derivation.invariantSubfield_annihilatorSubmodule_eq`: recovery of a finite height-`≤ 1`
  intermediate field `L` as `invariantSubfield k (annihilatorSubmodule k (L : Set K))`.
* `Derivation.finrank_eq_prime_pow_annihilatorSubmodule`: converse degree formula
  `Module.finrank L K = p ^ Module.finrank K (annihilatorSubmodule k (L : Set K))`.
* `Derivation.pderivFraction`, `Derivation.finrank_invariantSubfield_pderivSpan_finTwo`,
  `Derivation.pderivSpan_finThree_witness`: `[Nontrivial]` rank-two partial-derivative witnesses on
  fraction fields of `MvPolynomial (Fin 2) (ZMod p)` and `MvPolynomial (Fin 3) (ZMod p)`.
-/

public section

namespace Derivation

/-! ### 1. Involutivity, `p`-closedness, height `≤ 1`, and pure inseparability of annihilators -/

section AnnihilatorAndInseparable

/-- For any subset `S ⊆ K`, the annihilator submodule `annihilatorSubmodule k S` of `k`-derivations
vanishing on `S` is Lie-involutive. -/
theorem isInvolutive_annihilatorSubmodule (k : Type*) {K : Type*} [CommRing k] [Field K]
    [Algebra k K] (S : Set K) :
    IsInvolutive (annihilatorSubmodule k S) := by
  rw [isInvolutive_iff]
  intro u hu v hv
  rw [mem_annihilatorSubmodule_iff] at hu hv ⊢
  intro y hy
  simp only [commutator_apply, hu y hy, hv y hy, map_zero, sub_self]

/-- For any subset `S ⊆ K` over a field `K` of exponential characteristic `p`, the annihilator
submodule `annihilatorSubmodule k S` is `p`-closed. -/
theorem isPClosed_annihilatorSubmodule (p : ℕ) (k : Type*) {K : Type*} [CommRing k] [Field K]
    [Algebra k K] [ExpChar K p] (S : Set K) :
    IsPClosed p (annihilatorSubmodule k S) := by
  rw [isPClosed_iff]
  intro v hv
  rw [mem_annihilatorSubmodule_iff] at hv ⊢
  intro y hy
  rw [powExpChar_apply]
  have hp : 1 ≤ p := expChar_pos K p
  rw [← Nat.sub_add_cancel hp, Function.iterate_succ_apply, hv y hy]
  exact Function.iterate_fixed v.map_zero (p - 1)

/-- In exponential characteristic `p > 1`, every `p`-th power `x ^ p` in `K` belongs to
`invariantSubfield k S` for any subset `S ⊆ Derivation k K K`. -/
theorem pow_expChar_mem_invariantSubfield (k : Type*) {K : Type*} [CommSemiring k] [Field K]
    [Algebra k K] (S : Set (Derivation k K K)) (p : ℕ) [ExpChar K p] (hp : 1 < p) (x : K) :
    x ^ p ∈ invariantSubfield k S := by
  rw [mem_invariantSubfield_iff]
  intro v _
  exact v.map_pow_expChar_eq_zero p hp x

/-- In prime exponential characteristic `p`, the field extension `K / invariantSubfield k S` is
purely inseparable for every subset `S ⊆ Derivation k K K`. -/
theorem isPurelyInseparable_invariantSubfield (k : Type*) {K : Type*} [CommSemiring k] [Field K]
    [Algebra k K] (S : Set (Derivation k K K)) (p : ℕ) [ExpChar K p] [hp : Fact p.Prime] :
    IsPurelyInseparable (invariantSubfield k S) K := by
  let L := invariantSubfield k S
  have : ExpChar L p := Subfield.expChar L p
  rw [isPurelyInseparable_iff_pow_mem L p]
  intro x
  refine ⟨1, ⟨x ^ p, pow_expChar_mem_invariantSubfield k S p hp.out.one_lt x⟩, ?_⟩
  simp only [pow_one]
  rfl

end AnnihilatorAndInseparable

/-! ### 2. General finite-rank Jacobson degree and recovery theorem -/

section GeneralJacobson

private theorem minpoly_eq_X_pow_sub_C {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] {E : Type*} [Field E] [Algebra E K] {y : K} (hy : y ∉ (algebraMap E K).range)
    (a : E) (ha : algebraMap E K a = y ^ p) :
    IsIntegral E y ∧ minpoly E y = Polynomial.X ^ p - Polynomial.C a := by
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C a) := by
    refine irreducible_X_pow_sub_C_of_prime hp.out fun b hb ↦ hy ?_
    refine ⟨b, ?_⟩
    have hpow : (algebraMap E K b - y) ^ p = 0 := by
      rw [sub_pow_char, ← map_pow, hb, ha, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
  have hmonic : (Polynomial.X ^ p - Polynomial.C a).Monic :=
    Polynomial.monic_X_pow_sub_C a hp.out.ne_zero
  have haeval : Polynomial.aeval y (Polynomial.X ^ p - Polynomial.C a) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ha, sub_self]
  exact ⟨⟨_, hmonic, haeval⟩, (minpoly.eq_of_irreducible_of_monic hirr haeval hmonic).symm⟩

private theorem invariantSubfield_bot_submodule (k : Type*) {K : Type*} [CommRing k] [Field K]
    [Algebra k K] :
    invariantSubfield k ((⊥ : Submodule K (Derivation k K K)) : Set (Derivation k K K)) = ⊤ := by
  ext x
  simp only [mem_invariantSubfield_iff, SetLike.mem_coe, Submodule.mem_bot, Subfield.mem_top,
    iff_true]
  rintro v rfl
  rfl

private theorem annihilatorSubmodule_top_subfield (k : Type*) {K : Type*} [CommRing k] [Field K]
    [Algebra k K] :
    annihilatorSubmodule k ((⊤ : Subfield K) : Set K) = ⊥ := by
  ext w
  simp only [mem_annihilatorSubmodule_iff, SetLike.mem_coe, Subfield.mem_top, forall_const,
    Submodule.mem_bot]
  exact ⟨fun h ↦ Derivation.ext h, fun h x ↦ by simp [h]⟩

private lemma finiteDimensional_and_finrank_top_subfield {K : Type*} [Field K] (L : Subfield K)
    (hL : L = ⊤) :
    FiniteDimensional L K ∧ Module.finrank L K = 1 := by
  subst hL
  let e : (⊤ : Subfield K) ≃+* K := Subfield.topEquiv
  have hfin : Module.finrank (⊤ : Subfield K) K = 1 := by
    have hc : (algebraMap K K).comp e.toRingHom =
        (RingEquiv.refl K).toRingHom.comp (algebraMap (⊤ : Subfield K) K) := by
      ext x
      rfl
    rw [Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl K) hc, Module.finrank_self]
  exact ⟨Module.finite_of_finrank_pos (by omega), hfin⟩

private def restrictDerivationToSubfield {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {L M : Subfield K} (hLM : L ≤ M) (v : Derivation k K K)
    (hvL : ∀ y ∈ L, v y = 0) (hvM : ∀ y ∈ M, v y ∈ M) :
    Derivation L (M.toIntermediateField fun a : L ↦ hLM a.2)
      (M.toIntermediateField fun a : L ↦ hLM a.2) where
  toFun y := ⟨v y.1, hvM y.1 y.2⟩
  map_add' a b := Subtype.ext (v.map_add a.1 b.1)
  map_smul' c a := by
    apply Subtype.ext
    change v (c.1 * a.1) = c.1 * v a.1
    rw [v.leibniz, hvL c.1 c.2, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := Subtype.ext v.map_one_eq_zero
  leibniz' a b := by
    apply Subtype.ext
    change v (a.1 * b.1) = a.1 * v b.1 + b.1 * v a.1
    rw [v.leibniz, smul_eq_mul, smul_eq_mul]

private theorem iterate_restrictDerivation_coe {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {L M : Subfield K} (hLM : L ≤ M) (v : Derivation k K K) (hvL : ∀ y ∈ L, v y = 0)
    (hvM : ∀ y ∈ M, v y ∈ M) (m : ℕ) (y : M.toIntermediateField fun a : L ↦ hLM a.2) :
    (((restrictDerivationToSubfield hLM v hvL hvM : _) : _ → _)^[m] y : K) =
      (v : K → K)^[m] (y : K) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private theorem ad_iterate_mem_of_mem {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    (v : Derivation k K K) {Fx : Submodule K (Derivation k K K)}
    (had : ∀ u ∈ Fx, ⁅u, v⁆ ∈ Fx) {w : Derivation k K K} (hw : w ∈ Fx) (m : ℕ) :
    ((LieAlgebra.ad k (Derivation k K K) v :
      Derivation k K K → Derivation k K K)^[m]) w ∈ Fx := by
  induction m with
  | zero => exact hw
  | succ m ih =>
    rw [Function.iterate_succ_apply', LieAlgebra.ad_apply, ← lie_skew]
    exact Fx.neg_mem (had _ ih)

private lemma finrank_inf_annihilator_singleton {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {F : Submodule K (Derivation k K K)} [FiniteDimensional K F] {v₀ : Derivation k K K}
    (hv₀F : v₀ ∈ F) {x : K} (hv₀x : v₀ x = 1) {n : ℕ} (hr : Module.finrank K F = n + 1) :
    Module.finrank K (F ⊓ annihilatorSubmodule k ({x} : Set K) :
      Submodule K (Derivation k K K)) = n := by
  set Fx : Submodule K (Derivation k K K) := F ⊓ annihilatorSubmodule k ({x} : Set K)
  let ev : F →ₗ[K] K :=
    { toFun := fun w ↦ w.1 x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrange : LinearMap.range ev = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro a
    exact ⟨a • ⟨v₀, hv₀F⟩, by simp [ev, hv₀x]⟩
  let eker : LinearMap.ker ev ≃ₗ[K] Fx :=
    { toFun := fun w ↦ ⟨w.1.1, w.1.2, mem_annihilatorSubmodule_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        exact w.2⟩
      invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, (mem_annihilatorSubmodule_iff.mp w.2.2) x rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hnull := LinearMap.finrank_range_add_finrank_ker ev
  rw [hrange, finrank_top, Module.finrank_self, eker.finrank_eq, hr] at hnull
  omega

private lemma subfield_le_invariantSubfield_singleton {k K : Type*} [CommRing k] [Field K]
    [Algebra k K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {L M : Subfield K} (hLM : L ≤ M)
    {x : K} (hxL : x ∉ L) (hxM : x ∈ M) (hxp : x ^ p ∈ L)
    (hDegLM : Module.finrank L (M.toIntermediateField fun a : L ↦ hLM a.2) = p)
    {w₀ : Derivation k K K} (hw₀_L : ∀ y ∈ L, w₀ y = 0) (hw₀_x : w₀ x = 0) :
    M ≤ invariantSubfield k ({w₀} : Set (Derivation k K K)) := by
  let Mif : IntermediateField L K := M.toIntermediateField fun a : L ↦ hLM a.2
  have : FiniteDimensional L Mif :=
    Module.finite_of_finrank_pos (by rw [hDegLM]; exact hp.out.pos)
  let Ex : IntermediateField L K := IntermediateField.adjoin L ({x} : Set K)
  have hEx_le : Ex ≤ Mif :=
    IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
      exact hxM
  have hx_range : x ∉ (algebraMap L K).range := fun ⟨z, hz⟩ ↦ hxL (hz ▸ z.2)
  obtain ⟨hintx, hminx⟩ := minpoly_eq_X_pow_sub_C p hx_range ⟨x ^ p, hxp⟩ rfl
  have hEx_deg : Module.finrank L Ex = p := by
    rw [IntermediateField.adjoin.finrank hintx, hminx, Polynomial.natDegree_X_pow_sub_C]
  have hEx_eq : Ex = Mif :=
    IntermediateField.eq_of_le_of_finrank_eq hEx_le (hEx_deg.trans hDegLM.symm)
  have hEx_sub : Ex.toSubfield ≤ invariantSubfield k ({w₀} : Set (Derivation k K K)) := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro y ⟨a, rfl⟩
      exact mem_invariantSubfield_iff.mpr fun d hd ↦ by
        rw [Set.mem_singleton_iff.mp hd]
        exact hw₀_L a.1 a.2
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact mem_invariantSubfield_iff.mpr fun d hd ↦ by
        rw [Set.mem_singleton_iff.mp hd]
        exact hw₀_x
  intro y hy
  have hyEx : y ∈ Ex := hEx_eq ▸ hy
  exact hEx_sub hyEx

private theorem jacobson_rank_induction {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ∀ (r : ℕ) (F : Submodule K (Derivation k K K)),
      FiniteDimensional K F → IsInvolutive F → IsPClosed p F → Module.finrank K F = r →
        FiniteDimensional (invariantSubfield k (F : Set (Derivation k K K))) K ∧
          Module.finrank (invariantSubfield k (F : Set (Derivation k K K))) K = p ^ r ∧
          F = annihilatorSubmodule k (invariantSubfield k (F : Set (Derivation k K K)) : Set K)
  | 0, F, _, _, _, hr => by
    have hF0 : F = ⊥ := Submodule.finrank_eq_zero.mp hr
    subst hF0
    rw [invariantSubfield_bot_submodule]
    obtain ⟨hfin, hdeg⟩ := finiteDimensional_and_finrank_top_subfield (⊤ : Subfield K) rfl
    refine ⟨hfin, by simpa using hdeg, ?_⟩
    exact (annihilatorSubmodule_top_subfield k).symm
  | n + 1, F, hFinF, hInv, hP, hr => by
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨jacobson_finiteDimensional p hP hr,
        by simpa using jacobson_finrank_eq p hP hr,
        jacobson_annihilatorSubmodule_eq p hP hr⟩
    · let L := invariantSubfield k (F : Set (Derivation k K K))
      have hpos : 0 < Module.finrank K F := by omega
      have hnebot : F ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨u, huF, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnebot
      have hex : ∃ x : K, u x ≠ 0 := by
        by_contra! hall
        exact hu0 (Derivation.ext hall)
      obtain ⟨x, hux⟩ := hex
      set v₀ : Derivation k K K := (u x)⁻¹ • u
      have hv₀F : v₀ ∈ F := F.smul_mem (u x)⁻¹ huF
      have hv₀x : v₀ x = 1 := by simp [v₀, inv_mul_cancel₀ hux]
      have hxL : x ∉ L := fun hx ↦ one_ne_zero (hv₀x ▸ (mem_invariantSubfield_iff.mp hx) v₀ hv₀F)
      set Fx : Submodule K (Derivation k K K) := F ⊓ annihilatorSubmodule k ({x} : Set K)
      have hFx_le : Fx ≤ F := inf_le_left
      have hFinFx : FiniteDimensional K Fx :=
        FiniteDimensional.of_injective (Submodule.inclusion hFx_le)
          (Submodule.inclusion_injective hFx_le)
      have hInvFx : IsInvolutive Fx := hInv.inf (isInvolutive_annihilatorSubmodule k {x})
      have hPFx : IsPClosed p Fx := hP.inf (isPClosed_annihilatorSubmodule p k {x})
      have hrankFx : Module.finrank K Fx = n :=
        finrank_inf_annihilator_singleton hv₀F hv₀x hr
      obtain ⟨hFinMK, hDegMK, hAnnFx⟩ :=
        jacobson_rank_induction p n Fx hFinFx hInvFx hPFx hrankFx
      let M := invariantSubfield k (Fx : Set (Derivation k K K))
      have hLM : L ≤ M := fun y hy ↦ mem_invariantSubfield_iff.mpr fun w hw ↦
        (mem_invariantSubfield_iff.mp hy) w (hFx_le hw)
      let Mif : IntermediateField L K := M.toIntermediateField fun a : L ↦ hLM a.2
      have : CharP Mif p := IntermediateField.charP' Mif p
      have hadFx : ∀ w ∈ Fx, ⁅w, v₀⁆ ∈ Fx := fun w hw ↦
        ⟨isInvolutive_iff.mp hInv hw.1 hv₀F, mem_annihilatorSubmodule_iff.mpr fun y hy ↦ by
          rw [Set.mem_singleton_iff.mp hy, commutator_apply, hv₀x, w.map_one_eq_zero,
            (mem_annihilatorSubmodule_iff.mp hw.2) x rfl, map_zero, sub_self]⟩
      have hv₀L : ∀ y ∈ L, v₀ y = 0 := fun y hy ↦ (mem_invariantSubfield_iff.mp hy) v₀ hv₀F
      have hv₀M : ∀ y ∈ M, v₀ y ∈ M := fun y hy ↦ mem_invariantSubfield_iff.mpr fun w hw ↦ by
        have hlie : ⁅w, v₀⁆ y = 0 := (mem_invariantSubfield_iff.mp hy) ⁅w, v₀⁆ (hadFx w hw)
        have hwy : w y = 0 := (mem_invariantSubfield_iff.mp hy) w hw
        simp only [commutator_apply, hwy, map_zero, sub_zero] at hlie
        exact hlie
      let D₀ : Derivation L Mif Mif := restrictDerivationToSubfield hLM v₀ hv₀L hv₀M
      have hxM : x ∈ M := mem_invariantSubfield_iff.mpr fun w hw ↦
        (mem_annihilatorSubmodule_iff.mp hw.2) x rfl
      have hD₀_ne : D₀ ≠ 0 := by
        intro h0
        have h1 : (D₀ ⟨x, hxM⟩ : K) = 0 := congrArg Subtype.val (Derivation.congr_fun h0 ⟨x, hxM⟩)
        have h2 : (D₀ ⟨x, hxM⟩ : K) = v₀ x := rfl
        rw [h2, hv₀x] at h1
        exact one_ne_zero h1
      have hcM : v₀.powExpChar p x ∈ M := by
        rw [mem_invariantSubfield_iff]
        intro w hw
        have hw_x : w x = 0 := (mem_annihilatorSubmodule_iff.mp hw.2) x rfl
        have hlie : ⁅v₀.powExpChar p, w⁆ ∈ Fx := by
          rw [lie_powExpChar]
          exact ad_iterate_mem_of_mem v₀ hadFx hw p
        have hliex : ⁅v₀.powExpChar p, w⁆ x = 0 :=
          (mem_annihilatorSubmodule_iff.mp hlie.2) x rfl
        simp only [commutator_apply, hw_x, map_zero, zero_sub, neg_eq_zero] at hliex
        exact hliex
      let c : Mif := ⟨v₀.powExpChar p x, hcM⟩
      have hD₀_pow : D₀.powExpChar p = c • D₀ := by
        have hv₀_pow_mem : v₀.powExpChar p - v₀.powExpChar p x • v₀ ∈ Fx := by
          refine ⟨F.sub_mem ((isPClosed_iff p).mp hP hv₀F) (F.smul_mem _ hv₀F),
            mem_annihilatorSubmodule_iff.mpr ?_⟩
          intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          simp [sub_apply, _root_.smul_apply, hv₀x]
        ext y
        rw [powExpChar_apply, iterate_restrictDerivation_coe hLM v₀ hv₀L hv₀M p y]
        have hy_kill : (v₀.powExpChar p - v₀.powExpChar p x • v₀) y.1 = 0 :=
          (mem_invariantSubfield_iff.mp y.2) _ hv₀_pow_mem
        simp only [sub_apply, _root_.smul_apply, smul_eq_mul, sub_eq_zero] at hy_kill
        simpa [powExpChar_apply, c, D₀, restrictDerivationToSubfield] using hy_kill
      let G : Submodule Mif (Derivation L Mif Mif) := Submodule.span Mif {D₀}
      have hPG : IsPClosed p G := (isPClosed_span_singleton_iff p D₀).mpr ⟨c, hD₀_pow⟩
      have hrankG : Module.finrank Mif G = 1 := finrank_span_singleton hD₀_ne
      let LM := invariantSubfield L (G : Set (Derivation L Mif Mif))
      have hDegLM : Module.finrank LM Mif = p := jacobson_finrank_eq p hPG hrankG
      have hLM_eq : ∀ y : Mif, y ∈ LM ↔ (y : K) ∈ L := fun y ↦ by
        simp only [LM, mem_invariantSubfield_iff]
        constructor
        · intro hy
          have hD₀y : D₀ y = 0 :=
            hy D₀ (SetLike.mem_coe.mpr (Submodule.mem_span_singleton.mpr ⟨1, one_smul Mif D₀⟩))
          have hv₀y : v₀ y.1 = 0 := congrArg Subtype.val hD₀y
          rw [mem_invariantSubfield_iff]
          intro w hw
          have hrem : w - w x • v₀ ∈ Fx :=
            ⟨F.sub_mem hw (F.smul_mem (w x) hv₀F), mem_annihilatorSubmodule_iff.mpr fun z hz ↦ by
              rw [Set.mem_singleton_iff.mp hz]
              simp [sub_apply, _root_.smul_apply, hv₀x]⟩
          have hrem_y : (w - w x • v₀) y.1 = 0 := (mem_invariantSubfield_iff.mp y.2) _ hrem
          simp only [sub_apply, _root_.smul_apply, smul_eq_mul, hv₀y, mul_zero, sub_zero] at hrem_y
          exact hrem_y
        · intro hyL v hv
          rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hv
          obtain ⟨a, rfl⟩ := hv
          apply Subtype.ext
          have h0 : v₀ y.1 = 0 := hv₀L y.1 hyL
          simp [D₀, restrictDerivationToSubfield, _root_.smul_apply, h0]
      let eL : L ≃+* LM :=
        { toFun := fun a ↦ ⟨algebraMap L Mif a, (hLM_eq _).mpr a.2⟩
          invFun := fun b ↦ ⟨(b : Mif).1, (hLM_eq _).mp b.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          map_mul' := fun _ _ ↦ Subtype.ext rfl
          map_add' := fun _ _ ↦ Subtype.ext rfl }
      have hDegLM' : Module.finrank L Mif = p := by
        have hc : (algebraMap LM Mif).comp eL.toRingHom =
            (RingEquiv.refl Mif).toRingHom.comp (algebraMap L Mif) := by
          ext a
          rfl
        rw [Algebra.finrank_eq_of_equiv_equiv eL (RingEquiv.refl Mif) hc, hDegLM]
      have : FiniteDimensional L Mif :=
        Module.finite_of_finrank_pos (by rw [hDegLM']; exact hp.out.pos)
      have : FiniteDimensional Mif K :=
        inferInstanceAs (FiniteDimensional M K)
      have hFinLK : FiniteDimensional L K := Module.Finite.trans Mif K
      have hDegLK : Module.finrank L K = p ^ (n + 1) := by
        have hmul := Module.finrank_mul_finrank L Mif K
        rw [hDegLM', show Module.finrank Mif K = p ^ n from hDegMK] at hmul
        rw [← hmul, pow_succ']
      refine ⟨hFinLK, hDegLK, le_antisymm ?_ ?_⟩
      · intro w hw
        rw [mem_annihilatorSubmodule_iff]
        exact fun y hy ↦ (mem_invariantSubfield_iff.mp hy) w hw
      · intro w hw
        rw [mem_annihilatorSubmodule_iff] at hw
        let w₀ : Derivation k K K := w - w x • v₀
        have hw₀_L : ∀ y ∈ L, w₀ y = 0 := fun y hy ↦ by
          simp [w₀, hw y hy, hv₀L y hy]
        have hw₀_x : w₀ x = 0 := by simp [w₀, hv₀x]
        have hM_le : M ≤ invariantSubfield k ({w₀} : Set (Derivation k K K)) :=
          subfield_le_invariantSubfield_singleton p hLM hxL hxM
            (pow_char_mem_invariantSubfield k (F : Set (Derivation k K K)) p x) hDegLM' hw₀_L hw₀_x
        have hw₀_Fx : w₀ ∈ Fx := by
          rw [hAnnFx, mem_annihilatorSubmodule_iff]
          intro y hy
          exact (mem_invariantSubfield_iff.mp (hM_le hy)) w₀ rfl
        have hw₀_F : w₀ ∈ F := hFx_le hw₀_Fx
        simpa [w₀] using F.add_mem hw₀_F (F.smul_mem (w x) hv₀F)

/-- **General Jacobson finiteness theorem**: if `F ≤ Derivation k K K` is a finite-dimensional
Lie-involutive `p`-closed `K`-subspace over a field `K` of prime characteristic `p`, then `K` is
finite-dimensional over its invariant subfield `L = invariantSubfield k F`. -/
theorem jacobson_finiteDimensional_of_isInvolutive {k K : Type*} [CommRing k] [Field K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p] (F : Submodule K (Derivation k K K))
    [FiniteDimensional K F] (hInv : IsInvolutive F) (hP : IsPClosed p F) :
    FiniteDimensional (invariantSubfield k (F : Set (Derivation k K K))) K :=
  (jacobson_rank_induction p (Module.finrank K F) F inferInstance hInv hP rfl).1

/-- **General Jacobson degree formula**: if `F ≤ Derivation k K K` is a finite-dimensional
Lie-involutive `p`-closed `K`-subspace over a field `K` of prime characteristic `p`, then
`Module.finrank (invariantSubfield k F) K = p ^ Module.finrank K F`. -/
theorem jacobson_finrank_eq_of_isInvolutive {k K : Type*} [CommRing k] [Field K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p] (F : Submodule K (Derivation k K K))
    [FiniteDimensional K F] (hInv : IsInvolutive F) (hP : IsPClosed p F) :
    Module.finrank (invariantSubfield k (F : Set (Derivation k K K))) K =
      p ^ Module.finrank K F :=
  (jacobson_rank_induction p (Module.finrank K F) F inferInstance hInv hP rfl).2.1

/-- **General Jacobson derivation-recovery theorem**: if `F ≤ Derivation k K K` is a
finite-dimensional Lie-involutive `p`-closed `K`-subspace over a field `K` of prime characteristic
`p`, then `F` equals the full annihilator
`annihilatorSubmodule k (invariantSubfield k F : Set K)`. -/
theorem jacobson_eq_annihilator_of_isInvolutive {k K : Type*} [CommRing k] [Field K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p] (F : Submodule K (Derivation k K K))
    [FiniteDimensional K F] (hInv : IsInvolutive F) (hP : IsPClosed p F) :
    F = annihilatorSubmodule k (invariantSubfield k (F : Set (Derivation k K K)) : Set K) :=
  (jacobson_rank_induction p (Module.finrank K F) F inferInstance hInv hP rfl).2.2

end GeneralJacobson

/-! ### 3. Converse theorem for finite height-`≤ 1` intermediate fields -/

section ConverseHeightOne

/-- If `L : IntermediateField k K` satisfies `FiniteDimensional L K`, then the annihilator
`annihilatorSubmodule k (L : Set K)` is finite-dimensional over `K`. -/
theorem finiteDimensional_annihilatorSubmodule {k K : Type*} [Field k] [Field K] [Algebra k K]
    (L : IntermediateField k K) [FiniteDimensional L K] :
    FiniteDimensional K (annihilatorSubmodule k (L : Set K)) := by
  let b := Module.finBasis L K
  let Φ : annihilatorSubmodule k (L : Set K) →ₗ[K] (Fin (Module.finrank L K) → K) :=
    { toFun := fun w i ↦ w.1 (b i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.of_injective Φ fun w₁ w₂ h ↦ Subtype.ext <| Derivation.ext fun y ↦ ?_
  have hy : y = ∑ i, (b.repr y i : K) * b i := by
    simpa [Algebra.smul_def] using (b.sum_repr y).symm
  have hw_mul : ∀ (w : annihilatorSubmodule k (L : Set K)) (c : L) (z : K),
      w.1 ((c : K) * z) = (c : K) * w.1 z := fun w c z ↦ by
    have hc : w.1 (c : K) = 0 := (mem_annihilatorSubmodule_iff.mp w.2) c.1 c.2
    rw [w.1.leibniz, hc, smul_zero, add_zero, smul_eq_mul]
  rw [hy, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : w₁.1 (b i) = w₂.1 (b i) := congrFun h i
  rw [hw_mul w₁, hw_mul w₂, hi]

private lemma adjoinRootDroot_hd {E : Type*} [Field E]
    (P : Polynomial E) (D : Derivation ℤ (Polynomial E) (Polynomial E)) (hDP : D P = 0) :
    ∀ f : Polynomial E, (AdjoinRoot.mk P).toIntAlgHom f = 0 →
      (AdjoinRoot.mk P).toIntAlgHom (D f) = 0 := by
  intro f hf
  simp only [RingHom.toIntAlgHom_apply, AdjoinRoot.mk_eq_zero] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  rw [D.leibniz, hDP, smul_zero, add_zero]
  exact dvd_mul_of_dvd_left dvd_rfl _

private noncomputable def adjoinRootDroot {E : Type*} [Field E]
    (P : Polynomial E) (D : Derivation ℤ (Polynomial E) (Polynomial E)) (hDP : D P = 0) :
    Derivation ℤ (AdjoinRoot P) (AdjoinRoot P) :=
  Derivation.liftOfSurjective (f := (AdjoinRoot.mk P).toIntAlgHom)
    (show Function.Surjective (AdjoinRoot.mk P).toIntAlgHom from AdjoinRoot.mk_surjective)
    (d := D) (hd := adjoinRootDroot_hd P D hDP)

private theorem adjoinRootDroot_mk {E : Type*} [Field E]
    (P : Polynomial E) (D : Derivation ℤ (Polynomial E) (Polynomial E)) (hDP : D P = 0)
    (f : Polynomial E) :
    adjoinRootDroot P D hDP (AdjoinRoot.mk P f) = AdjoinRoot.mk P (D f) :=
  Derivation.liftOfSurjective_apply
    (f := (AdjoinRoot.mk P).toIntAlgHom)
    (show Function.Surjective (AdjoinRoot.mk P).toIntAlgHom from AdjoinRoot.mk_surjective)
    (adjoinRootDroot_hd P D hDP) f

private noncomputable def liftAdjoinRootDerivation {L E : Type*} [Field L] [Field E] [Algebra L E]
    (P : Polynomial E) (D : Derivation ℤ (Polynomial E) (Polynomial E)) (hDP : D P = 0)
    (hDL : ∀ r : L, D (Polynomial.C (algebraMap L E r)) = 0)
    {S : Type*} [Field S] [Algebra E S] [Algebra L S] [IsScalarTower L E S]
    (e : AdjoinRoot P ≃ₐ[E] S) :
    Derivation L S S :=
  let Droot := adjoinRootDroot P D hDP
  { toFun := fun s ↦ e (Droot (e.symm s))
    map_add' := fun a b ↦ by simp only [map_add]
    map_smul' := fun r s ↦ by
      have hzero : Droot (e.symm (algebraMap L S r)) = 0 := by
        have h1 : e.symm (algebraMap L S r) =
            AdjoinRoot.mk P (Polynomial.C (algebraMap L E r)) := by
          rw [IsScalarTower.algebraMap_apply L E S, e.symm.commutes, AdjoinRoot.algebraMap_eq,
            ← AdjoinRoot.mk_C]
        rw [h1]
        change adjoinRootDroot P D hDP (AdjoinRoot.mk P (Polynomial.C (algebraMap L E r))) = 0
        rw [adjoinRootDroot_mk]
        simp [hDL r]
      simp only [RingHom.id_apply, Algebra.smul_def, map_mul, Droot.leibniz, hzero, mul_zero,
        add_zero, Algebra.algebraMap_self, e.apply_symm_apply]
    map_one_eq_zero' := by simp
    leibniz' := fun a b ↦ by
      change e (Droot (e.symm (a * b))) =
        a * e (Droot (e.symm b)) + b * e (Droot (e.symm a))
      rw [map_mul, Droot.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        e.apply_symm_apply, e.apply_symm_apply] }

private theorem liftAdjoinRootDerivation_of {L E : Type*} [Field L] [Field E] [Algebra L E]
    (P : Polynomial E) (D : Derivation ℤ (Polynomial E) (Polynomial E)) (hDP : D P = 0)
    (hDL : ∀ r : L, D (Polynomial.C (algebraMap L E r)) = 0)
    {S : Type*} [Field S] [Algebra E S] [Algebra L S] [IsScalarTower L E S]
    (e : AdjoinRoot P ≃ₐ[E] S) (f : Polynomial E) :
    liftAdjoinRootDerivation P D hDP hDL e (e (AdjoinRoot.mk P f)) =
      e (AdjoinRoot.mk P (D f)) := by
  dsimp [liftAdjoinRootDerivation]
  rw [e.symm_apply_apply, adjoinRootDroot_mk]

private lemma exists_derivation_ne_zero_extend {k K : Type*} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (L : IntermediateField k K) [FiniteDimensional L K]
    (hpow : ∀ z : K, z ^ p ∈ L) :
    ∀ (m : ℕ) (E : IntermediateField L K) (_ : Module.finrank E K = m) (δ : Derivation L E E),
      ∃ w : Derivation L K K, ∀ z : E, w (z : K) = (δ z : K) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro E hm δ
    by_cases htop : E = ⊤
    · subst htop
      let e : (⊤ : IntermediateField L K) ≃ₐ[L] K := IntermediateField.topEquiv
      refine ⟨{
        toFun := fun x ↦ e (δ (e.symm x))
        map_add' := fun a b ↦ by simp
        map_smul' := fun r a ↦ by simp
        map_one_eq_zero' := by simp
        leibniz' := fun a b ↦ by
          change e (δ (e.symm (a * b))) =
            a * e (δ (e.symm b)) + b * e (δ (e.symm a))
          rw [map_mul, δ.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
            e.apply_symm_apply, e.apply_symm_apply] }, fun z ↦ ?_⟩
      change (e (δ (e.symm (e z))) : K) = (δ z : K)
      rw [e.symm_apply_apply]
      rfl
    · have hex : ∃ y : K, y ∉ E := by
        by_contra! hall
        apply htop
        ext z
        simp only [IntermediateField.mem_top, iff_true]
        exact hall z
      obtain ⟨y, hyE⟩ := hex
      have hy_range : y ∉ (algebraMap E K).range := fun ⟨z, hz⟩ ↦ hyE (hz ▸ z.2)
      let a : E := algebraMap L E ⟨y ^ p, hpow y⟩
      have ha : algebraMap E K a = y ^ p := rfl
      obtain ⟨hint, hmin⟩ := minpoly_eq_X_pow_sub_C p hy_range a ha
      let P : Polynomial E := Polynomial.X ^ p - Polynomial.C a
      let Ey : IntermediateField E K := IntermediateField.adjoin E ({y} : Set K)
      let e : AdjoinRoot P ≃ₐ[E] Ey :=
        (AdjoinRoot.algEquivOfEq E P (minpoly E y) hmin.symm).trans
          (IntermediateField.adjoinRootEquivAdjoin E hint)
      let Dpoly : Derivation ℤ (Polynomial E) (Polynomial E) :=
        (PolynomialModule.equivPolynomialSelf.compDer δ.mapCoeffs).restrictScalars ℤ
      have hDpoly_C : ∀ z : E, Dpoly (Polynomial.C z) = Polynomial.C (δ z) := fun z ↦ by
        change PolynomialModule.equivPolynomialSelf (δ.mapCoeffs (Polynomial.C z)) =
          Polynomial.C (δ z)
        rw [PolynomialModule.equivPolynomialSelf_apply_eq, Derivation.mapCoeffs_C,
          PolynomialModule.equivPolynomial_single, Polynomial.monomial_zero_left]
      have hDpoly_X : Dpoly Polynomial.X = 0 := by
        change PolynomialModule.equivPolynomialSelf (δ.mapCoeffs Polynomial.X) = 0
        rw [Derivation.mapCoeffs_X, map_zero]
      have hDP : Dpoly P = 0 := by
        have hXp : Dpoly (Polynomial.X ^ p) = 0 := by
          rw [Dpoly.leibniz_pow, hDpoly_X, smul_zero, smul_zero]
        have hCa : Dpoly (Polynomial.C a) = 0 := by
          rw [hDpoly_C]
          have : δ a = 0 := δ.map_algebraMap ⟨y ^ p, hpow y⟩
          rw [this, Polynomial.C_0]
        rw [map_sub, hXp, hCa, sub_zero]
      have hDL : ∀ r : L, Dpoly (Polynomial.C (algebraMap L E r)) = 0 := fun r ↦ by
        rw [hDpoly_C, δ.map_algebraMap, Polynomial.C_0]
      let δEy : Derivation L Ey Ey := liftAdjoinRootDerivation P Dpoly hDP hDL e
      let E' : IntermediateField L K := Ey.restrictScalars L
      let δ' : Derivation L E' E' :=
        { toFun := fun z ↦ δEy z
          map_add' := fun a b ↦ δEy.map_add a b
          map_smul' := fun r z ↦ δEy.map_smul r z
          map_one_eq_zero' := δEy.map_one_eq_zero
          leibniz' := fun a b ↦ δEy.leibniz a b }
      have hδ'_ext : ∀ z : E, (δ' (algebraMap E Ey z) : K) = (δ z : K) := fun z ↦ by
        have hz : algebraMap E Ey z = e (AdjoinRoot.mk P (Polynomial.C z)) := by
          rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]
        change (δEy (algebraMap E Ey z) : K) = (δ z : K)
        rw [hz, liftAdjoinRootDerivation_of, hDpoly_C, AdjoinRoot.mk_C,
          ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]
        rfl
      have hFinEK : FiniteDimensional E K := Module.Finite.right L E K
      have hDegEE' : Module.finrank E Ey = p := by
        rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]
      have hmul := Module.finrank_mul_finrank E Ey K
      have hE'_eq : Module.finrank E' K = Module.finrank Ey K := rfl
      have hm_lt : Module.finrank E' K < m := by
        have hposE' : 0 < Module.finrank Ey K := by
          have : FiniteDimensional Ey K := Module.Finite.right E Ey K
          exact Module.finrank_pos
        rw [hE'_eq, ← hm, ← hmul, hDegEE']
        have hp1 : 1 < p := hp.out.one_lt
        nlinarith
      obtain ⟨w, hw⟩ := ih (Module.finrank E' K) hm_lt E' rfl δ'
      refine ⟨w, fun z ↦ ?_⟩
      have hz' := hw (algebraMap E Ey z)
      have hcoe : ((algebraMap E Ey z : E') : K) = (z : K) := rfl
      rw [hcoe, hδ'_ext] at hz'
      exact hz'

private lemma exists_derivation_ne_zero_of_not_mem {k K : Type*} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (L : IntermediateField k K) [FiniteDimensional L K]
    (hpow : ∀ z : K, z ^ p ∈ L) {x : K} (hx : x ∉ L) :
    ∃ w : Derivation k K K, (∀ y ∈ L, w y = 0) ∧ w x ≠ 0 := by
  have hx_range : x ∉ (algebraMap L K).range := fun ⟨z, hz⟩ ↦ hx (hz ▸ z.2)
  let a : L := ⟨x ^ p, hpow x⟩
  have ha : algebraMap L K a = x ^ p := rfl
  obtain ⟨hint, hmin⟩ := minpoly_eq_X_pow_sub_C p hx_range a ha
  let P : Polynomial L := Polynomial.X ^ p - Polynomial.C a
  let Lx : IntermediateField L K := IntermediateField.adjoin L ({x} : Set K)
  let e : AdjoinRoot P ≃ₐ[L] Lx :=
    (AdjoinRoot.algEquivOfEq L P (minpoly L x) hmin.symm).trans
      (IntermediateField.adjoinRootEquivAdjoin L hint)
  let Dderiv : Derivation ℤ (Polynomial L) (Polynomial L) :=
    (Polynomial.derivative' : Derivation L (Polynomial L) (Polynomial L)).restrictScalars ℤ
  have : CharP L p := IntermediateField.charP' L p
  have hDP : Dderiv P = 0 := by
    change Polynomial.derivative (Polynomial.X ^ p - Polynomial.C a) = 0
    simp [Polynomial.derivative_X_pow, CharP.cast_eq_zero]
  have hDL : ∀ r : L, Dderiv (Polynomial.C (algebraMap L L r)) = 0 := fun r ↦ by
    change Polynomial.derivative (Polynomial.C r) = 0
    simp
  let δ₀ : Derivation L Lx Lx := liftAdjoinRootDerivation P Dderiv hDP hDL e
  have hδ₀_x : δ₀ (IntermediateField.AdjoinSimple.gen L x) = 1 := by
    have hroot : IntermediateField.AdjoinSimple.gen L x = e (AdjoinRoot.mk P Polynomial.X) := by
      rw [AdjoinRoot.mk_X, ← IntermediateField.adjoinRootEquivAdjoin_apply_root L hint]
      simp [e, AdjoinRoot.algEquivOfEq_root]
    rw [hroot, liftAdjoinRootDerivation_of]
    have hDX : Dderiv Polynomial.X = 1 := by
      change Polynomial.derivative Polynomial.X = 1
      simp
    simp [hDX]
  obtain ⟨wL, hwL⟩ :=
    exists_derivation_ne_zero_extend p L hpow (Module.finrank Lx K) Lx rfl δ₀
  refine ⟨wL.restrictScalars k, fun y hy ↦ wL.map_algebraMap ⟨y, hy⟩, ?_⟩
  have hwx := hwL (IntermediateField.AdjoinSimple.gen L x)
  rw [hδ₀_x] at hwx
  change wL x = 1 at hwx
  simp [hwx]

/-- **Converse Jacobson recovery for height-`≤ 1` intermediate fields**: if
`L : IntermediateField k K` satisfies `FiniteDimensional L K` and `∀ x : K, x ^ p ∈ L` in prime
characteristic `p`, then `L` equals `invariantSubfield k (annihilatorSubmodule k L)`. -/
theorem invariantSubfield_annihilatorSubmodule_eq {k K : Type*} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (L : IntermediateField k K) [FiniteDimensional L K]
    (hpow : ∀ x : K, x ^ p ∈ L) :
    invariantSubfield k (annihilatorSubmodule k (L : Set K) : Set (Derivation k K K)) =
      L.toSubfield := by
  ext x
  rw [mem_invariantSubfield_iff, IntermediateField.mem_toSubfield]
  constructor
  · intro hx
    by_contra hxL
    obtain ⟨w, hwL, hwx⟩ := exists_derivation_ne_zero_of_not_mem p L hpow hxL
    exact hwx (hx w (mem_annihilatorSubmodule_iff.mpr hwL))
  · intro hxL w hw
    exact (mem_annihilatorSubmodule_iff.mp hw) x hxL

/-- **Converse Jacobson degree formula for height-`≤ 1` intermediate fields**: if
`L : IntermediateField k K` satisfies `FiniteDimensional L K` and `∀ x : K, x ^ p ∈ L` in prime
characteristic `p`, then
`Module.finrank L K = p ^ Module.finrank K (annihilatorSubmodule k L)`. -/
theorem finrank_eq_prime_pow_annihilatorSubmodule {k K : Type*} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (L : IntermediateField k K) [FiniteDimensional L K]
    (hpow : ∀ x : K, x ^ p ∈ L) :
    Module.finrank L K = p ^ Module.finrank K (annihilatorSubmodule k (L : Set K)) := by
  have : FiniteDimensional K (annihilatorSubmodule k (L : Set K)) :=
    finiteDimensional_annihilatorSubmodule L
  have hdeg := jacobson_finrank_eq_of_isInvolutive p (annihilatorSubmodule k (L : Set K))
    (isInvolutive_annihilatorSubmodule k (L : Set K))
    (isPClosed_annihilatorSubmodule p k (L : Set K))
  rw [invariantSubfield_annihilatorSubmodule_eq p L hpow] at hdeg
  exact hdeg

end ConverseHeightOne

/-! ### 4. `[Nontrivial]` rank-two partial-derivative witnesses -/

section RankTwoWitnesses

/-- The `i`-th partial derivative `MvPolynomial.pderiv i` extended to a fraction field `K` of
`MvPolynomial (Fin d) (ZMod p)`. -/
noncomputable def pderivFraction (p d : ℕ) {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin d) (ZMod p)) K] [IsFractionRing (MvPolynomial (Fin d) (ZMod p)) K]
    [Algebra (ZMod p) K] [IsScalarTower (ZMod p) (MvPolynomial (Fin d) (ZMod p)) K]
    (i : Fin d) :
    Derivation (ZMod p) K K :=
  let A := MvPolynomial (Fin d) (ZMod p)
  ((Algebra.linearMap A K).compDer (MvPolynomial.pderiv i)).extendOfIsLocalization
    (nonZeroDivisors A)

/-- Explicit definition of `Derivation.pderivFraction`. -/
theorem pderivFraction_def (p d : ℕ) {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin d) (ZMod p)) K] [IsFractionRing (MvPolynomial (Fin d) (ZMod p)) K]
    [Algebra (ZMod p) K] [IsScalarTower (ZMod p) (MvPolynomial (Fin d) (ZMod p)) K]
    (i : Fin d) :
    pderivFraction p d (K := K) i =
      ((Algebra.linearMap (MvPolynomial (Fin d) (ZMod p)) K).compDer
        (MvPolynomial.pderiv i)).extendOfIsLocalization
        (nonZeroDivisors (MvPolynomial (Fin d) (ZMod p))) := by
  rfl

/-- Pointwise evaluation of `Derivation.pderivFraction` on polynomial images `algebraMap A K f`. -/
@[simp, grind =]
theorem pderivFraction_algebraMap (p d : ℕ) {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin d) (ZMod p)) K] [IsFractionRing (MvPolynomial (Fin d) (ZMod p)) K]
    [Algebra (ZMod p) K] [IsScalarTower (ZMod p) (MvPolynomial (Fin d) (ZMod p)) K]
    (i : Fin d) (f : MvPolynomial (Fin d) (ZMod p)) :
    pderivFraction p d i (algebraMap (MvPolynomial (Fin d) (ZMod p)) K f) =
      algebraMap (MvPolynomial (Fin d) (ZMod p)) K (MvPolynomial.pderiv i f) := by
  simp [pderivFraction]

private theorem pderivFraction_X_self (p d : ℕ) {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin d) (ZMod p)) K] [IsFractionRing (MvPolynomial (Fin d) (ZMod p)) K]
    [Algebra (ZMod p) K] [IsScalarTower (ZMod p) (MvPolynomial (Fin d) (ZMod p)) K]
    (i : Fin d) :
    pderivFraction p d i (algebraMap (MvPolynomial (Fin d) (ZMod p)) K (MvPolynomial.X i)) = 1 := by
  simp

private theorem pderivFraction_X_of_ne (p d : ℕ) {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin d) (ZMod p)) K] [IsFractionRing (MvPolynomial (Fin d) (ZMod p)) K]
    [Algebra (ZMod p) K] [IsScalarTower (ZMod p) (MvPolynomial (Fin d) (ZMod p)) K]
    {i j : Fin d} (hij : j ≠ i) :
    pderivFraction p d i (algebraMap (MvPolynomial (Fin d) (ZMod p)) K (MvPolynomial.X j)) = 0 := by
  simp [MvPolynomial.pderiv_X_of_ne hij]

private theorem derivation_finset_sum_apply {R A M ι : Type*} [CommSemiring R] [CommSemiring A]
    [AddCommMonoid M] [Algebra R A] [Module A M] [Module R M]
    (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp [Finset.sum_cons, ih]

private theorem linearIndependent_pderivFraction (p d : ℕ) {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin d) (ZMod p)) K] [IsFractionRing (MvPolynomial (Fin d) (ZMod p)) K]
    [Algebra (ZMod p) K] [IsScalarTower (ZMod p) (MvPolynomial (Fin d) (ZMod p)) K] :
    LinearIndependent K (pderivFraction p d (K := K)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hj := Derivation.congr_fun hc
    (algebraMap (MvPolynomial (Fin d) (ZMod p)) K (MvPolynomial.X j))
  rw [derivation_finset_sum_apply, _root_.zero_apply] at hj
  rw [Finset.sum_eq_single j] at hj
  · simpa [_root_.smul_apply, smul_eq_mul] using hj
  · intro i _ hij
    simp [_root_.smul_apply, pderivFraction_X_of_ne p d hij.symm]
  · intro hj'
    exact absurd (Finset.mem_univ j) hj'

private theorem derivation_eq_sum_pderivFraction (p d : ℕ) {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin d) (ZMod p)) K] [IsFractionRing (MvPolynomial (Fin d) (ZMod p)) K]
    [Algebra (ZMod p) K] [IsScalarTower (ZMod p) (MvPolynomial (Fin d) (ZMod p)) K]
    (w : Derivation (ZMod p) K K) :
    w = ∑ i : Fin d,
      w (algebraMap (MvPolynomial (Fin d) (ZMod p)) K (MvPolynomial.X i)) •
        pderivFraction p d (K := K) i := by
  let A := MvPolynomial (Fin d) (ZMod p)
  let rhs : Derivation (ZMod p) K K :=
    ∑ i : Fin d, w (algebraMap A K (MvPolynomial.X i)) • pderivFraction p d (K := K) i
  have hleib1 : ∀ x y : K, w (x * y) = x • w y + y • w x := fun x y ↦ by
    rw [w.leibniz, add_comm]
  have hleib2 : ∀ x y : K, rhs (x * y) = x • rhs y + y • rhs x := fun x y ↦ by
    rw [rhs.leibniz, add_comm]
  have hA : ∀ a : A, w (algebraMap A K a) = rhs (algebraMap A K a) := by
    let wA : Derivation (ZMod p) A K :=
      { toFun := fun a ↦ w (algebraMap A K a)
        map_add' := fun a b ↦ by simp
        map_smul' := fun r a ↦ by
          rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply (ZMod p) A K,
            ← Algebra.smul_def, w.map_smul]
          rfl
        map_one_eq_zero' := by simp
        leibniz' := fun a b ↦ by simp [w.leibniz, Algebra.smul_def] }
    let rhsA : Derivation (ZMod p) A K :=
      { toFun := fun a ↦ rhs (algebraMap A K a)
        map_add' := fun a b ↦ by simp
        map_smul' := fun r a ↦ by
          rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply (ZMod p) A K,
            ← Algebra.smul_def, rhs.map_smul]
          rfl
        map_one_eq_zero' := by simp
        leibniz' := fun a b ↦ by simp [rhs.leibniz, Algebra.smul_def] }
    have hder : wA = rhsA := by
      apply MvPolynomial.derivation_ext
      intro j
      change w (algebraMap A K (MvPolynomial.X j)) = rhs (algebraMap A K (MvPolynomial.X j))
      dsimp only [rhs]
      rw [derivation_finset_sum_apply, Finset.sum_eq_single j]
      · dsimp only [A]
        simp [_root_.smul_apply]
      · intro i _ hij
        dsimp only [A]
        simp [_root_.smul_apply, pderivFraction_X_of_ne p d hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    intro a
    exact Derivation.congr_fun hder a
  exact Derivation.ext
    (congrFun (IsLocalization.eq_of_leibniz (nonZeroDivisors A) hleib1 hleib2 hA))

/-- `[Nontrivial]` rank-two witness over any fraction field `K` of
`MvPolynomial (Fin 2) (ZMod p)` (`p` prime): the `K`-subspace spanned by
`pderivFraction p 2 0` and `pderivFraction p 2 1` has `K`-dimension `2`, is Lie-involutive and
`p`-closed, and has invariant extension degree `[K : K^F] = p ^ 2`. -/
theorem finrank_invariantSubfield_pderivSpan_finTwo (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin 2) (ZMod p)) K] [IsFractionRing (MvPolynomial (Fin 2) (ZMod p)) K]
    [Algebra (ZMod p) K] [IsScalarTower (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) K] :
    let F : Submodule K (Derivation (ZMod p) K K) :=
      Submodule.span K
        ({pderivFraction p 2 (K := K) 0, pderivFraction p 2 (K := K) 1} :
          Set (Derivation (ZMod p) K K))
    Module.finrank K F = 2 ∧
      Module.finrank (invariantSubfield (ZMod p) (F : Set (Derivation (ZMod p) K K))) K =
        p ^ 2 := by
  intro F
  have : CharP K p :=
    charP_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin 2) (ZMod p)) K) p
  have hFtop : F = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    rw [derivation_eq_sum_pderivFraction p 2 w, Fin.sum_univ_two]
    exact F.add_mem
      (F.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
      (F.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hrank : Module.finrank K F = 2 := by
    have hsp : F = Submodule.span K (Set.range (pderivFraction p 2 (K := K))) := by
      dsimp only [F]
      congr 1
      ext v
      simp [Fin.exists_fin_two, eq_comm]
    rw [hsp, finrank_span_eq_card (linearIndependent_pderivFraction p 2), Fintype.card_fin]
  have : FiniteDimensional K F := Module.finite_of_finrank_pos (by rw [hrank]; omega)
  have hinv : IsInvolutive F := by rw [hFtop]; exact isInvolutive_top
  have hP : IsPClosed p F := by rw [hFtop]; exact isPClosed_top p
  have hdeg := jacobson_finrank_eq_of_isInvolutive p F hinv hP
  rw [hrank] at hdeg
  exact ⟨hrank, hdeg⟩

/-- Proper `[Nontrivial]` rank-two witness over any fraction field `K` of
`MvPolynomial (Fin 3) (ZMod p)` (`p` prime): the `K`-subspace
`F = span {pderivFraction p 3 0, pderivFraction p 3 1}` satisfies `F ≠ ⊥`, `F ≠ ⊤`,
`Module.finrank K F = 2`, `IsInvolutive F`, `IsPClosed p F`, and
`Module.finrank (invariantSubfield (ZMod p) F) K = p ^ 2`. -/
theorem pderivSpan_finThree_witness (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    [Algebra (MvPolynomial (Fin 3) (ZMod p)) K] [IsFractionRing (MvPolynomial (Fin 3) (ZMod p)) K]
    [Algebra (ZMod p) K] [IsScalarTower (ZMod p) (MvPolynomial (Fin 3) (ZMod p)) K] :
    let F : Submodule K (Derivation (ZMod p) K K) :=
      Submodule.span K
        ({pderivFraction p 3 (K := K) 0, pderivFraction p 3 (K := K) 1} :
          Set (Derivation (ZMod p) K K))
    F ≠ ⊥ ∧ F ≠ ⊤ ∧ Module.finrank K F = 2 ∧ IsInvolutive F ∧ IsPClosed p F ∧
      Module.finrank (invariantSubfield (ZMod p) (F : Set (Derivation (ZMod p) K K))) K =
        p ^ 2 := by
  intro F
  let x2 : K := algebraMap (MvPolynomial (Fin 3) (ZMod p)) K (MvPolynomial.X 2)
  have hFann : F = annihilatorSubmodule (ZMod p) ({x2} : Set K) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact mem_annihilatorSubmodule_iff.mpr fun y hy ↦ by
          rw [Set.mem_singleton_iff.mp hy]
          exact pderivFraction_X_of_ne p 3 (by decide)
      · exact mem_annihilatorSubmodule_iff.mpr fun y hy ↦ by
          rw [Set.mem_singleton_iff.mp hy]
          exact pderivFraction_X_of_ne p 3 (by decide)
    · intro w hw
      have hwx2 : w x2 = 0 := (mem_annihilatorSubmodule_iff.mp hw) x2 rfl
      rw [derivation_eq_sum_pderivFraction p 3 w, Fin.sum_univ_three]
      change _ + _ + w x2 • pderivFraction p 3 (K := K) 2 ∈ F
      rw [hwx2, zero_smul, add_zero]
      exact F.add_mem
        (F.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (F.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hrank : Module.finrank K F = 2 := by
    let b : Fin 2 → Derivation (ZMod p) K K :=
      ![pderivFraction p 3 (K := K) 0, pderivFraction p 3 (K := K) 1]
    have hli : LinearIndependent K b := by
      have hcomp := (linearIndependent_pderivFraction p 3 (K := K)).comp
        (Fin.castLE (by decide : 2 ≤ 3)) (Fin.castLE_injective (by decide))
      convert hcomp using 1
      ext i a
      fin_cases i <;> rfl
    have hsp : F = Submodule.span K (Set.range b) := by
      dsimp only [F]
      congr 1
      ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, b,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      tauto
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have : FiniteDimensional K F := Module.finite_of_finrank_pos (by rw [hrank]; omega)
  have hInv : IsInvolutive F := by rw [hFann]; exact isInvolutive_annihilatorSubmodule (ZMod p) {x2}
  have hP : IsPClosed p F := by rw [hFann]; exact isPClosed_annihilatorSubmodule p (ZMod p) {x2}
  have hnebot : F ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hrank
    exact absurd hrank (by decide)
  have hnetop : F ≠ ⊤ := by
    intro htop
    have hmem : pderivFraction p 3 (K := K) 2 ∈ F := by rw [htop]; trivial
    rw [hFann, mem_annihilatorSubmodule_iff] at hmem
    have h1 := hmem x2 rfl
    rw [pderivFraction_X_self] at h1
    exact one_ne_zero h1
  have hdeg := jacobson_finrank_eq_of_isInvolutive p F hInv hP
  rw [hrank] at hdeg
  exact ⟨hnebot, hnetop, hrank, hInv, hP, hdeg⟩

end RankTwoWitnesses

end Derivation
