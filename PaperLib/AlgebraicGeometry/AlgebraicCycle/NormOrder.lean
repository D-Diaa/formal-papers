module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import TauCeti.RingTheory.Localization.AtPrime

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.AtPrime.Extension
import Mathlib.RingTheory.Localization.NormTrace
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Matrix.Diagonal.Length
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.Localization.FiniteDimensional
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Determinant–Length Identity and Norm–Order Formula Over One-Dimensional Domains

This module establishes the commutative-algebraic foundation for pushing rational equivalence
forward along finite morphisms of algebraic varieties:

1. **Determinant–length identity**
   (`Matrix.length_quotient_range_mulVecLin_eq_ord_det_of_krullDimLE_one`): over any commutative
   Noetherian integral domain `A` with `Ring.KrullDimLE 1 A`, the `A`-length of `(ι → A) ⧸ M(ι → A)`
   for `M.det ≠ 0` equals `Ring.ord A M.det` (and is finite), proved by diagonal-transvection
   reduction over `FractionRing A`.
2. **Length scaling over local algebras**
   (`IsLocalRing.length_eq_finrank_residueField_mul_length`): along a local homomorphism `A → C`
   of commutative local rings with finite residue field extension,
   `Module.length A M = [κ(C) : κ(A)] * Module.length C M` for every `C`-module `M`.
3. **Norm–order formula** (`Ring.ordFracAdd`, `Algebra.ordFrac_norm_eq_length_quotient`,
   `Algebra.ordFracAdd_norm_eq_length_quotient`,
   `Algebra.ordFracAdd_norm_eq_finsum_of_ringKrullDim_eq_one`): for a finite domain extension
   `A ↪ B` inside a finite field extension `L / K` over `A`, the order of vanishing of `N_{L/K}(b)`
   equals `Module.length A (B ⧸ (b))`; when `A` is a one-dimensional local domain, `MaxSpec(B)` is
   finite and nonempty and `Ring.ordFracAdd A (Algebra.norm K r)` decomposes for every `r ∈ Lˣ` as
   the residue-degree-weighted sum of local orders over `MaxSpec(B)`.

## Main declarations

* `Matrix.length_quotient_range_mulVecLin_eq_ord_det_of_krullDimLE_one`
* `Matrix.length_quotient_range_mulVecLin_lt_top_of_krullDimLE_one`
* `IsLocalRing.length_eq_finrank_residueField_mul_length`
* `Ring.ordFracAdd`
* `Ring.ringKrullDim_eq_one_iff_not_isField`
* `Algebra.isFiniteLength_quotient_span_singleton`
* `Algebra.ordFrac_norm_eq_length_quotient`
* `Algebra.ordFracAdd_norm_eq_length_quotient`
* `Algebra.comap_eq_maximalIdeal_of_isMaximal`
* `Algebra.instIsLocalHomLocalizationAtPrimeOfIsMaximal`
* `Algebra.moduleFinite_residueField_of_isMaximal`
* `Algebra.ringKrullDim_localizationAtPrime_eq_one`
* `Algebra.finite_isMaximal_of_ringKrullDim_eq_one`
* `Algebra.finite_and_nonempty_isMaximal_of_ringKrullDim_eq_one`
* `Algebra.ordFracAdd_norm_eq_finsum_of_ringKrullDim_eq_one`
-/

public section

open scoped WithZero

/-! ### 1. Determinant–Length Identity Over One-Dimensional Noetherian Domains -/

namespace Matrix

section Domain

variable {A ι : Type*} [CommRing A] [IsDomain A] [Fintype ι] [DecidableEq ι]

private lemma mulVecLin_injective_of_det_ne_zero {M : Matrix ι ι A} (hM : M.det ≠ 0) :
    Function.Injective M.mulVecLin := by
  intro x y hxy
  have hadj : (M.adjugate * M).mulVecLin (x - y) = 0 := by
    rw [mulVecLin_mul, LinearMap.comp_apply, map_sub, hxy, sub_self, map_zero]
  rw [adjugate_mul, mulVecLin_apply, smul_mulVec, one_mulVec] at hadj
  exact sub_eq_zero.mp (smul_right_injective (ι → A) hM (hadj.trans (smul_zero _).symm))

private lemma length_quotient_range_transvection {i j : ι} (hij : i ≠ j) {s₀ : A} (hs₀ : s₀ ≠ 0)
    (a : A) :
    Module.length A
        ((ι → A) ⧸ LinearMap.range (s₀ • (1 : Matrix ι ι A) + single i j a).mulVecLin) =
      Fintype.card ι * Ring.ord A s₀ := by
  set B₀ : Matrix ι ι A := s₀ • (1 : Matrix ι ι A) + single i j a
  set P₀ : Submodule A (ι → A) := LinearMap.range B₀.mulVecLin
  set N : Submodule A (ι → A) := LinearMap.range (LinearMap.single A (fun _ : ι ↦ A) i)
  have hB₀_eq (x : ι → A) : B₀.mulVecLin x i = s₀ * x i + a * x j := by simp [B₀, single_mulVec]
  have hB₀_ne (x : ι → A) {r : ι} (hr : r ≠ i) : B₀.mulVecLin x r = s₀ * x r := by
    simp [B₀, single_mulVec, hr]
  have h1 := (TauCeti.length_quotient_eq_length_map_add_length_quotient_sup N P₀).trans
    (congrArg (· + _) (TauCeti.length_map_mkQ N P₀))
  let eN : A ≃ₗ[A] N := LinearEquiv.ofInjective (LinearMap.single A (fun _ : ι ↦ A) i)
    (Pi.single_injective (M := fun _ : ι ↦ A) i)
  have hcomap :
      Submodule.comap eN.toLinearMap (Submodule.comap N.subtype P₀) = Ideal.span {s₀} := by
    ext c
    simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
      P₀, LinearMap.mem_range, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨x, hx⟩
      have hxr : ∀ r ≠ i, x r = 0 := fun r hr ↦ by
        have hcr : B₀.mulVecLin x r = (Pi.single i c : ι → A) r := congrFun hx r
        rw [hB₀_ne x hr, Pi.single_eq_of_ne hr] at hcr
        exact (mul_eq_zero.mp hcr).resolve_left hs₀
      have hci : B₀.mulVecLin x i = (Pi.single i c : ι → A) i := congrFun hx i
      rw [hB₀_eq x, hxr j hij.symm, mul_zero, add_zero, Pi.single_eq_same] at hci
      exact ⟨x i, by rw [mul_comm, hci]⟩
    · rintro ⟨d, rfl⟩
      refine ⟨Pi.single i d, funext fun r ↦ ?_⟩
      by_cases hri : r = i
      · subst hri
        change B₀.mulVecLin (Pi.single r d) r = (Pi.single r (d * s₀) : ι → A) r
        rw [hB₀_eq, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, mul_zero, add_zero,
          Pi.single_eq_same, mul_comm]
      · change B₀.mulVecLin (Pi.single i d) r = (Pi.single i (d * s₀) : ι → A) r
        rw [hB₀_ne _ hri, Pi.single_eq_of_ne hri, mul_zero, Pi.single_eq_of_ne hri]
  have hlenN : Module.length A (↥N ⧸ Submodule.comap N.subtype P₀) = Ring.ord A s₀ := by
    rw [Ring.ord]
    refine (Submodule.Quotient.equiv (Ideal.span {s₀})
      (Submodule.comap N.subtype P₀) eN ?_).length_eq.symm
    rw [← hcomap, Submodule.map_comap_eq, LinearEquiv.range, top_inf_eq]
  let proj : (ι → A) →ₗ[A] ({r : ι // r ≠ i} → A) :=
    { toFun v r := v r.1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hproj_surj : Function.Surjective proj := fun w ↦
    ⟨fun r ↦ if h : r = i then 0 else w ⟨r, h⟩, by ext ⟨r, hr⟩; simp [proj, hr]⟩
  set Q' : Submodule A ({r : ι // r ≠ i} → A) :=
    LinearMap.range (LinearMap.lsmul A ({r : ι // r ≠ i} → A) s₀)
  have hker : LinearMap.ker (Q'.mkQ ∘ₗ proj) = P₀ ⊔ N := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Q', LinearMap.mem_range, LinearMap.lsmul_apply]
    constructor
    · rintro ⟨u, hu⟩
      let u' : ι → A := fun r ↦ if h : r = i then 0 else u ⟨r, h⟩
      have hv_ne : ∀ r (hr : r ≠ i), B₀.mulVecLin u' r = v r := fun r hr ↦ by
        have hur := congrFun hu ⟨r, hr⟩
        simp only [Pi.smul_apply, smul_eq_mul, proj, LinearMap.coe_mk, AddHom.coe_mk] at hur
        rw [hB₀_ne u' hr]; simpa [u', hr] using hur
      have hdiff : v - B₀.mulVecLin u' ∈ N := ⟨v i - B₀.mulVecLin u' i, funext fun r ↦ by
        by_cases hri : r = i
        · subst hri; simp
        · simp only [LinearMap.single_apply, Pi.single_eq_of_ne hri, Pi.sub_apply,
            hv_ne r hri, sub_self]⟩
      rw [← add_sub_cancel (B₀.mulVecLin u') v]
      exact Submodule.add_mem_sup ⟨u', rfl⟩ hdiff
    · intro hv
      obtain ⟨_, ⟨x, rfl⟩, _, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
      exact ⟨fun r ↦ x r.1, funext fun ⟨r, hr⟩ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, proj, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, hB₀_ne x hr, LinearMap.single_apply, Pi.single_eq_of_ne hr, add_zero]⟩
  have hlenSup : Module.length A ((ι → A) ⧸ (P₀ ⊔ N)) =
      Fintype.card {r : ι // r ≠ i} * Ring.ord A s₀ := by
    rw [← hker, (LinearMap.quotKerEquivOfSurjective (Q'.mkQ ∘ₗ proj)
      ((Submodule.mkQ_surjective Q').comp hproj_surj)).length_eq, TauCeti.length_quotient_lsmul_pi]
  have hcard : 1 + Fintype.card {r : ι // r ≠ i} = Fintype.card ι := by
    have := Fintype.card_congr (α := Option {r : ι // r ≠ i}) (β := ι)
      { toFun := fun o ↦ match o with | none => i | some r => r.1
        invFun := fun r ↦ if hr : r = i then none else some ⟨r, hr⟩
        left_inv := fun o ↦ by cases o with | none => simp | some r => simp [r.2]
        right_inv := fun r ↦ by by_cases hr : r = i <;> simp [hr] }
    rw [Fintype.card_option] at this; omega
  rw [h1, hlenN, hlenSup, ← hcard, Nat.cast_add, Nat.cast_one, right_distrib, one_mul]

end Domain

section KrullDimLEOne

variable {A ι : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
  [Fintype ι] [DecidableEq ι]

private lemma isFiniteLength_quotient_range_mulVecLin_of_det_ne_zero {M : Matrix ι ι A}
    (hM : M.det ≠ 0) :
    IsFiniteLength A ((ι → A) ⧸ LinearMap.range M.mulVecLin) := by
  refine TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator (x := M.det) ?_
    (mem_nonZeroDivisors_of_ne_zero hM)
  rw [Module.mem_annihilator]
  intro q
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨M.adjugate.mulVecLin v, by
    simpa [mulVec_mulVec, smul_mulVec] using congrFun (congrArg mulVec (mul_adjugate M)) v⟩

private def DetLengthProp (G : Matrix ι ι (FractionRing A)) : Prop :=
  ∀ ⦃s d₁ d₂ : A⦄, s ≠ 0 → d₁ ≠ 0 → d₂ ≠ 0 → ∀ B : Matrix ι ι A,
    (algebraMap A (FractionRing A)).mapMatrix B = algebraMap A (FractionRing A) s • G →
    G.det * algebraMap A (FractionRing A) d₂ = algebraMap A (FractionRing A) d₁ →
    Module.length A ((ι → A) ⧸ LinearMap.range B.mulVecLin) + Ring.ord A d₂ =
      Fintype.card ι * Ring.ord A s + Ring.ord A d₁

private lemma detLengthProp_of_witness {G : Matrix ι ι (FractionRing A)}
    {s₀ d₁₀ d₂₀ : A} (hs₀ : s₀ ≠ 0) (hd₁₀ : d₁₀ ≠ 0) (hd₂₀ : d₂₀ ≠ 0) (B₀ : Matrix ι ι A)
    (hB₀ : (algebraMap A (FractionRing A)).mapMatrix B₀ = algebraMap A (FractionRing A) s₀ • G)
    (hdet₀ : G.det * algebraMap A (FractionRing A) d₂₀ = algebraMap A (FractionRing A) d₁₀)
    (hw : Module.length A ((ι → A) ⧸ LinearMap.range B₀.mulVecLin) + Ring.ord A d₂₀ =
      Fintype.card ι * Ring.ord A s₀ + Ring.ord A d₁₀) :
    DetLengthProp G := by
  intro s d₁ d₂ hs hd₁ hd₂ B hB hdet
  have hinj := IsFractionRing.injective A (FractionRing A)
  have hs₀B_eq : s₀ • B = s • B₀ := by
    ext i j
    apply hinj
    have h1 : algebraMap A (FractionRing A) (B i j) =
        algebraMap A (FractionRing A) s * G i j := congrFun (congrFun hB i) j
    have h2 : algebraMap A (FractionRing A) (B₀ i j) =
        algebraMap A (FractionRing A) s₀ * G i j := congrFun (congrFun hB₀ i) j
    change algebraMap A (FractionRing A) (s₀ * B i j) =
      algebraMap A (FractionRing A) (s * B₀ i j)
    rw [map_mul, map_mul, h1, h2]; ring
  have hd_eq : d₁ * d₂₀ = d₁₀ * d₂ := hinj (by simp only [map_mul, ← hdet, ← hdet₀]; ring)
  have hGdet : G.det ≠ 0 := fun hG ↦ by
    rw [hG, zero_mul] at hdet₀
    exact hd₁₀ (hinj (hdet₀.symm.trans (map_zero _).symm))
  have hdet_ne_of_map {c : A} (hc : c ≠ 0) {M : Matrix ι ι A}
      (hM : (algebraMap A (FractionRing A)).mapMatrix M = algebraMap A (FractionRing A) c • G) :
      M.det ≠ 0 := fun h0 ↦ by
    have h1 : ((algebraMap A (FractionRing A)).mapMatrix M).det = 0 := by
      rw [← RingHom.map_det, h0, map_zero]
    rw [hM, det_smul] at h1
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr hc)) hGdet h1
  have hcomp (c : A) (hc : c ≠ 0) (M : Matrix ι ι A) :
      Module.length A ((ι → A) ⧸ LinearMap.range (c • M).mulVecLin) =
        Fintype.card ι * Ring.ord A c +
          Module.length A ((ι → A) ⧸ LinearMap.range M.mulVecLin) := by
    have heq : (c • M).mulVecLin = LinearMap.lsmul A (ι → A) c ∘ₗ M.mulVecLin := by ext; simp
    rw [heq, TauCeti.length_quotient_range_comp (smul_right_injective (ι → A) hc),
      TauCeti.length_quotient_lsmul_pi]
  have hB_eq : Fintype.card ι * Ring.ord A s₀ +
      Module.length A ((ι → A) ⧸ LinearMap.range B.mulVecLin) =
      Fintype.card ι * Ring.ord A s +
      Module.length A ((ι → A) ⧸ LinearMap.range B₀.mulVecLin) :=
    (hcomp s₀ hs₀ B).symm.trans ((congrArg (fun M : Matrix ι ι A ↦
      Module.length A ((ι → A) ⧸ LinearMap.range M.mulVecLin)) hs₀B_eq).trans (hcomp s hs B₀))
  have hord_eq : Ring.ord A d₁ + Ring.ord A d₂₀ = Ring.ord A d₁₀ + Ring.ord A d₂ := by
    rw [← Ring.ord_mul A (mem_nonZeroDivisors_of_ne_zero hd₂₀), hd_eq,
      Ring.ord_mul A (mem_nonZeroDivisors_of_ne_zero hd₂)]
  have hfin_B₀ : Module.length A ((ι → A) ⧸ LinearMap.range B₀.mulVecLin) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_quotient_range_mulVecLin_of_det_ne_zero (hdet_ne_of_map hs₀ hB₀))
  have hfin_B : Module.length A ((ι → A) ⧸ LinearMap.range B.mulVecLin) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_quotient_range_mulVecLin_of_det_ne_zero (hdet_ne_of_map hs hB))
  have hnt {x : A} (hx : x ≠ 0) : Ring.ord A x ≠ ⊤ :=
    Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hx)
  lift Ring.ord A s₀ to ℕ using hnt hs₀ with os₀; lift Ring.ord A s to ℕ using hnt hs with os
  lift Ring.ord A d₁₀ to ℕ using hnt hd₁₀ with od₁₀
  lift Ring.ord A d₂₀ to ℕ using hnt hd₂₀ with od₂₀
  lift Ring.ord A d₁ to ℕ using hnt hd₁ with od₁; lift Ring.ord A d₂ to ℕ using hnt hd₂ with od₂
  lift Module.length A ((ι → A) ⧸ LinearMap.range B₀.mulVecLin) to ℕ using hfin_B₀ with lB₀
  lift Module.length A ((ι → A) ⧸ LinearMap.range B.mulVecLin) to ℕ using hfin_B with lB
  norm_cast at hw hB_eq hord_eq ⊢; omega

private lemma detLengthProp_diagonal {D : ι → FractionRing A}
    (hD : (diagonal D).det ≠ 0) : DetLengthProp (diagonal D) := by
  have hinj := IsFractionRing.injective A (FractionRing A)
  have hD_ne : ∀ r, D r ≠ 0 := fun r hr ↦
    hD (by rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ r) hr)
  obtain ⟨⟨s₀, hs₀_mem⟩, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) D
  have hs₀ : s₀ ≠ 0 := nonZeroDivisors.ne_zero hs₀_mem
  choose b hb_eq using hb
  have hb_eq' (r : ι) : algebraMap A (FractionRing A) (b r) =
      algebraMap A (FractionRing A) s₀ * D r := by simpa [Algebra.smul_def] using hb_eq r
  have hb_ne : ∀ r, b r ≠ 0 := fun r hr ↦
    mul_ne_zero ((map_ne_zero_iff _ hinj).mpr hs₀) (hD_ne r)
      ((hr ▸ hb_eq' r).symm.trans (map_zero _))
  have hprod_ne : ∏ r, b r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ hb_ne r
  have hs₀_pow_ne : s₀ ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hs₀
  refine detLengthProp_of_witness hs₀ hprod_ne hs₀_pow_ne (diagonal b) ?_ ?_ ?_
  · ext r c
    by_cases hrc : r = c
    · subst hrc; simpa [diagonal_apply_eq] using hb_eq' r
    · simp [hrc]
  · rw [det_diagonal, map_pow, map_prod]
    calc (∏ r, D r) * algebraMap A (FractionRing A) s₀ ^ Fintype.card ι
        = (∏ r, D r) * ∏ _r : ι, algebraMap A (FractionRing A) s₀ := by
            rw [Finset.prod_const, Finset.card_univ]
      _ = ∏ r, (D r * algebraMap A (FractionRing A) s₀) := Finset.prod_mul_distrib.symm
      _ = ∏ r, algebraMap A (FractionRing A) (b r) :=
            Finset.prod_congr rfl fun r _ ↦ by rw [hb_eq' r, mul_comm]
  · rw [length_quotient_range_diagonal_mulVecLin,
      Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hs₀), nsmul_eq_mul, add_comm]
    congr 1
    have hord_prod :
        ∀ s : Finset ι, Ring.ord A (∏ r ∈ s, b r) = ∑ r ∈ s, Ring.ord A (b r) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert r s hrs ih =>
        rw [Finset.prod_insert hrs, Finset.sum_insert hrs,
          Ring.ord_mul' A (mem_nonZeroDivisors_of_ne_zero (hb_ne r)), ih]
    exact (hord_prod Finset.univ).symm

private lemma detLengthProp_transvection (t : TransvectionStruct ι (FractionRing A)) :
    DetLengthProp t.toMatrix := by
  have hinj := IsFractionRing.injective A (FractionRing A)
  obtain ⟨a, s₀, hs₀_mem, htc⟩ := IsFractionRing.div_surjective (A := A) t.c
  have hs₀ : s₀ ≠ 0 := nonZeroDivisors.ne_zero hs₀_mem
  have hs₀K : algebraMap A (FractionRing A) s₀ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hs₀
  refine detLengthProp_of_witness hs₀ one_ne_zero one_ne_zero
    (s₀ • (1 : Matrix ι ι A) + single t.i t.j a) ?_ ?_ ?_
  · ext r c
    change algebraMap A (FractionRing A)
        (s₀ * (1 : Matrix ι ι A) r c + single t.i t.j a r c) =
      algebraMap A (FractionRing A) s₀ *
        ((1 : Matrix ι ι (FractionRing A)) r c + single t.i t.j t.c r c)
    rw [map_add, map_mul, ← htc]
    by_cases hrc : r = c
    · subst hrc
      simp [show ¬ (t.i = r ∧ t.j = r) from fun ⟨hi, hj⟩ ↦ t.hij (hi.trans hj.symm)]
    · by_cases hti : t.i = r ∧ t.j = c
      · rcases hti with ⟨rfl, rfl⟩
        simp only [one_apply_ne hrc, map_zero, mul_zero, zero_add, single_apply_same]
        field_simp [hs₀K]
      · simp [one_apply_ne hrc, hti]
  · rw [TransvectionStruct.det, map_one, mul_one]
  · simp [length_quotient_range_transvection t.hij hs₀ a]

private lemma detLengthProp_mul {G₁ G₂ : Matrix ι ι (FractionRing A)}
    (hG₁ : G₁.det ≠ 0) (hG₂ : G₂.det ≠ 0) (hP₁ : DetLengthProp G₁) (hP₂ : DetLengthProp G₂) :
    DetLengthProp (G₁ * G₂) := by
  have hinj := IsFractionRing.injective A (FractionRing A)
  obtain ⟨⟨s₁, hs₁_mem⟩, hB₁_ex⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors A) (fun p : ι × ι ↦ G₁ p.1 p.2)
  obtain ⟨⟨s₂, hs₂_mem⟩, hB₂_ex⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors A) (fun p : ι × ι ↦ G₂ p.1 p.2)
  choose b₁ hb₁_eq using hB₁_ex; choose b₂ hb₂_eq using hB₂_ex
  let B₁ : Matrix ι ι A := of fun i j ↦ b₁ (i, j)
  let B₂ : Matrix ι ι A := of fun i j ↦ b₂ (i, j)
  obtain ⟨d₁₁, d₂₁, hd₂₁_mem, hdet₁⟩ := IsFractionRing.div_surjective (A := A) G₁.det
  obtain ⟨d₁₂, d₂₂, hd₂₂_mem, hdet₂⟩ := IsFractionRing.div_surjective (A := A) G₂.det
  have hs₁ := nonZeroDivisors.ne_zero hs₁_mem; have hs₂ := nonZeroDivisors.ne_zero hs₂_mem
  have hd₂₁ := nonZeroDivisors.ne_zero hd₂₁_mem; have hd₂₂ := nonZeroDivisors.ne_zero hd₂₂_mem
  have hd₁₁ : d₁₁ ≠ 0 := fun h0 ↦ hG₁ (by rw [← hdet₁, h0, map_zero, zero_div])
  have hd₁₂ : d₁₂ ≠ 0 := fun h0 ↦ hG₂ (by rw [← hdet₂, h0, map_zero, zero_div])
  have hB₁_map : (algebraMap A (FractionRing A)).mapMatrix B₁ =
      algebraMap A (FractionRing A) s₁ • G₁ := by
    ext i j; exact (hb₁_eq (i, j)).trans (by simp [Algebra.smul_def])
  have hB₂_map : (algebraMap A (FractionRing A)).mapMatrix B₂ =
      algebraMap A (FractionRing A) s₂ • G₂ := by
    ext i j; exact (hb₂_eq (i, j)).trans (by simp [Algebra.smul_def])
  have hdet₁_eq : G₁.det * algebraMap A (FractionRing A) d₂₁ =
      algebraMap A (FractionRing A) d₁₁ := by
    rw [← hdet₁, div_mul_cancel₀ _ ((map_ne_zero_iff _ hinj).mpr hd₂₁)]
  have hdet₂_eq : G₂.det * algebraMap A (FractionRing A) d₂₂ =
      algebraMap A (FractionRing A) d₁₂ := by
    rw [← hdet₂, div_mul_cancel₀ _ ((map_ne_zero_iff _ hinj).mpr hd₂₂)]
  have hw₁ := hP₁ hs₁ hd₁₁ hd₂₁ B₁ hB₁_map hdet₁_eq
  have hw₂ := hP₂ hs₂ hd₁₂ hd₂₂ B₂ hB₂_map hdet₂_eq
  have hB₁_det : B₁.det ≠ 0 := fun h0 ↦ by
    have h1 : ((algebraMap A (FractionRing A)).mapMatrix B₁).det = 0 := by
      rw [← RingHom.map_det, h0, map_zero]
    rw [hB₁_map, det_smul] at h1
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr hs₁)) hG₁ h1
  refine detLengthProp_of_witness (mul_ne_zero hs₁ hs₂) (mul_ne_zero hd₁₁ hd₁₂)
    (mul_ne_zero hd₂₁ hd₂₂) (B₁ * B₂) ?_ ?_ ?_
  · rw [map_mul, hB₁_map, hB₂_map, smul_mul_smul_comm, map_mul]
  · rw [det_mul, map_mul, map_mul]
    calc (G₁.det * G₂.det) * (algebraMap A (FractionRing A) d₂₁ *
          algebraMap A (FractionRing A) d₂₂)
        = (G₁.det * algebraMap A (FractionRing A) d₂₁) *
            (G₂.det * algebraMap A (FractionRing A) d₂₂) := by ring
      _ = algebraMap A (FractionRing A) d₁₁ * algebraMap A (FractionRing A) d₁₂ := by
            rw [hdet₁_eq, hdet₂_eq]
  · rw [mulVecLin_mul,
      TauCeti.length_quotient_range_comp (mulVecLin_injective_of_det_ne_zero hB₁_det),
      Ring.ord_mul A (mem_nonZeroDivisors_of_ne_zero hd₂₂),
      Ring.ord_mul A (mem_nonZeroDivisors_of_ne_zero hs₂),
      Ring.ord_mul A (mem_nonZeroDivisors_of_ne_zero hd₁₂)]
    calc _ = (Module.length A ((ι → A) ⧸ LinearMap.range B₁.mulVecLin) + Ring.ord A d₂₁) +
               (Module.length A ((ι → A) ⧸ LinearMap.range B₂.mulVecLin) + Ring.ord A d₂₂) := by
               ac_rfl
      _ = _ := by rw [hw₁, hw₂, left_distrib]; ac_rfl

/-- Over a commutative Noetherian integral domain `A` of Krull dimension at most `1`, the `A`-length
of the cokernel `(ι → A) ⧸ M(ι → A)` of a square matrix `M` with nonzero determinant equals the
order of vanishing `Ring.ord A M.det`. -/
theorem length_quotient_range_mulVecLin_eq_ord_det_of_krullDimLE_one
    (M : Matrix ι ι A) (hM : M.det ≠ 0) :
    Module.length A ((ι → A) ⧸ LinearMap.range M.mulVecLin) = Ring.ord A M.det := by
  have hinj := IsFractionRing.injective A (FractionRing A)
  have hMK_det : ((algebraMap A (FractionRing A)).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]; exact (map_ne_zero_iff _ hinj).mpr hM
  have hprop : DetLengthProp ((algebraMap A (FractionRing A)).mapMatrix M) :=
    diagonal_transvection_induction_of_det_ne_zero DetLengthProp
      ((algebraMap A (FractionRing A)).mapMatrix M) hMK_det
      (fun _ hD ↦ detLengthProp_diagonal hD) detLengthProp_transvection
      (fun _ _ hG₁ hG₂ hP₁ hP₂ ↦ detLengthProp_mul hG₁ hG₂ hP₁ hP₂)
  simpa [Ring.ord_one] using hprop one_ne_zero hM one_ne_zero M (by simp)
    (by rw [map_one, mul_one, RingHom.map_det])

/-- Over a Noetherian domain `A` with `Ring.KrullDimLE 1 A`, the `A`-length of
`(ι → A) ⧸ M(ι → A)` is strictly less than `⊤` whenever `M.det ≠ 0`. -/
theorem length_quotient_range_mulVecLin_lt_top_of_krullDimLE_one
    (M : Matrix ι ι A) (hM : M.det ≠ 0) :
    Module.length A ((ι → A) ⧸ LinearMap.range M.mulVecLin) < ⊤ := by
  rw [length_quotient_range_mulVecLin_eq_ord_det_of_krullDimLE_one M hM]
  exact Ring.ord_lt_top (mem_nonZeroDivisors_of_ne_zero hM)

end KrullDimLEOne

end Matrix

/-! ### 2. Length Scaling Over Local Algebras -/

namespace IsLocalRing

/-- Along a local homomorphism `A → C` of commutative local rings whose residue field
`IsLocalRing.ResidueField C` is module-finite over `IsLocalRing.ResidueField A`, the `A`-length of
any `C`-module `M` equals `(Module.finrank (ResidueField A) (ResidueField C) : ℕ∞) *
Module.length C M`. -/
theorem length_eq_finrank_residueField_mul_length
    {A C M : Type*} [CommRing A] [CommRing C] [IsLocalRing A] [IsLocalRing C]
    [Algebra A C] [IsLocalHom (algebraMap A C)]
    [Module.Finite (ResidueField A) (ResidueField C)]
    [AddCommGroup M] [Module A M] [Module C M] [IsScalarTower A C M] :
    Module.length A M =
      (Module.finrank (ResidueField A) (ResidueField C) : ℕ∞) * Module.length C M := by
  rw [IsLocalRing.length_restrictScalars A C M, Module.length_eq_finrank, mul_comm]

end IsLocalRing

/-! ### 3. Additive Fractional Order of Vanishing and the Norm–Order Formula -/

namespace Ring

section OrdFracAdd

variable (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

/-- Additive `ℤ`-valued fractional order of vanishing on `K = Frac(A)` for `[Ring.KrullDimLE 1 A]`
(with value `0` at `0`, matching `AlgebraicGeometry.Scheme.ord`). -/
@[expose] noncomputable def ordFracAdd (x : K) : ℤ :=
  Multiplicative.toAdd ((Ring.ordFrac A x).unzeroD 1)

/-- `Ring.ordFracAdd A x` unwraps `Ring.ordFrac A x` via `WithZero.unzeroD 1`. -/
theorem ordFracAdd_def (x : K) :
    ordFracAdd A x = Multiplicative.toAdd ((Ring.ordFrac A x).unzeroD 1) := rfl

/-- At `0`, `Ring.ordFracAdd A` takes the totalized default value `0`. -/
@[simp] theorem ordFracAdd_zero : ordFracAdd A (0 : K) = 0 := by simp [ordFracAdd, WithZero.unzeroD]

/-- At `1`, `Ring.ordFracAdd A` vanishes. -/
@[simp] theorem ordFracAdd_one : ordFracAdd A (1 : K) = 0 := by simp [ordFracAdd]

/-- For a nonzero `x ∈ K`, `Ring.ordFracAdd A x = n` if and only if
`Ring.ordFrac A x = WithZero.coe (Multiplicative.ofAdd n)`. -/
theorem ordFracAdd_eq_iff {x : K} (hx : x ≠ 0) {n : ℤ} :
    ordFracAdd A x = n ↔ Ring.ordFrac A x = WithZero.coe (Multiplicative.ofAdd n) := by
  have hne : Ring.ordFrac A x ≠ 0 := (map_ne_zero (Ring.ordFrac A : K →*₀ ℤᵐ⁰)).mpr hx
  rw [ordFracAdd, WithZero.unzeroD_eq_unzero hne]
  exact WithZero.toAdd_unzero_eq_iff _ _

/-- Additivity of `Ring.ordFracAdd` on nonzero elements of the fraction field. -/
theorem ordFracAdd_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordFracAdd A (x * y) = ordFracAdd A x + ordFracAdd A y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rw [ordFracAdd_eq_iff A hxy, map_mul,
    (ordFracAdd_eq_iff A hx).mp rfl, (ordFracAdd_eq_iff A hy).mp rfl,
    ← WithZero.coe_mul, ← ofAdd_add]

/-- Inversion negates `Ring.ordFracAdd A`. -/
@[simp] theorem ordFracAdd_inv (x : K) : ordFracAdd A x⁻¹ = -ordFracAdd A x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  have h := ordFracAdd_mul A hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ordFracAdd_one] at h; omega

/-- Subtraction rule for `Ring.ordFracAdd` on nonzero elements of the fraction field. -/
theorem ordFracAdd_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordFracAdd A (x / y) = ordFracAdd A x - ordFracAdd A y := by
  rw [div_eq_mul_inv, ordFracAdd_mul A hx (inv_ne_zero hy), ordFracAdd_inv, sub_eq_add_neg]

/-- On a nonzero element `a ∈ A`, `Ring.ordFracAdd A (algebraMap A K a)` equals
`(Ring.ord A a).toNat`. -/
theorem ordFracAdd_algebraMap {a : A} (ha : a ≠ 0) :
    ordFracAdd A (algebraMap A K a) = (Ring.ord A a).toNat := by
  have haK : algebraMap A K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha
  have hnz : a ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero ha
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hnz)
  rw [ordFracAdd_eq_iff A haK, Ring.ordFrac_eq_ord A,
    Ring.ordMonoidWithZeroHom_eq_coe A hnz hn.symm, ← hn, ENat.toNat_natCast]

end OrdFracAdd

/-- For a commutative integral domain `R` of Krull dimension at most `1`, `ringKrullDim R = 1`
holds if and only if `R` is not a field. -/
theorem ringKrullDim_eq_one_iff_not_isField {R : Type*} [CommRing R] [IsDomain R]
    [Ring.KrullDimLE 1 R] :
    ringKrullDim R = 1 ↔ ¬ IsField R := by
  constructor
  · intro h hf; rw [ringKrullDim_eq_zero_of_isField hf] at h; norm_num at h
  · intro hnf
    have hle : ringKrullDim R ≤ 1 := Ring.krullDimLE_iff.mp inferInstance
    have hpos : 0 < ringKrullDim R := by
      by_contra! h0
      have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr h0
      exact hnf Ring.KrullDimLE.isField_of_isDomain
    refine le_antisymm hle ?_
    generalize ringKrullDim R = x at hpos hle ⊢
    cases x with
    | bot => exact absurd hpos (not_lt_of_ge bot_le)
    | coe n => cases n with
      | top => exact le_top
      | coe k => exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < k)

end Ring

namespace Algebra

section NormOrderPart1

variable (K L : Type*) {A B : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [Ring.KrullDimLE 1 A] [Field K] [Field L] [CommRing B] [IsDomain B]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [FiniteDimensional K L]
  [Algebra A B] [Module.Finite A B] [Algebra B L] [IsFractionRing B L]
  [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]

private lemma isFiniteLength_and_ordFrac_norm_eq
    (hinj : Function.Injective (algebraMap A B)) {b : B} (hb : b ≠ 0) :
    IsFiniteLength A (B ⧸ Ideal.span {b}) ∧
      Ring.ordFrac A (Algebra.norm K (algebraMap B L b)) =
        WithZero.coe (Multiplicative.ofAdd ((Module.length A (B ⧸ Ideal.span {b})).toNat : ℤ)) := by
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : Module.IsTorsionFree A B := inferInstance
  obtain ⟨d, v, c, hv, hc, hcB, hrank⟩ :=
    TauCeti.exists_linearIndependent_smul_mem_span (A := A) (M := B)
  have hd_eq : Module.finrank K L = d := (IsFractionRing.finrank_eq A K B L).trans hrank
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (hd_eq ▸ Module.finrank_pos)
  set F : Submodule A B := Submodule.span A (Set.range v)
  have hfin_BF : IsFiniteLength A (B ⧸ F) :=
    TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator (x := c)
      (Module.mem_annihilator.mpr fun q ↦ by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
        rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hcB m)
      (mem_nonZeroDivisors_of_ne_zero hc)
  set cb : B := c • b
  let φ_b : B →ₗ[A] B := Algebra.lmul A B b
  let φ_cb : B →ₗ[A] B := Algebra.lmul A B cb
  have hcb_comp : φ_cb = LinearMap.lsmul A B c ∘ₗ φ_b := by ext x; exact smul_mul_assoc c b x
  have hcb_inj : Function.Injective φ_cb := mul_right_injective₀ (smul_ne_zero hc hb)
  have hcb_F : ∀ x ∈ F, φ_cb x ∈ F := fun x _ ↦ by
    change (c • b) * x ∈ F; rw [smul_mul_assoc]; exact hcB (b * x)
  let bF : Module.Basis (Fin d) A F := Module.Basis.span hv
  have hvL : LinearIndependent K (fun i ↦ algebraMap B L (v i)) :=
    (hv.map_injOn (IsScalarTower.toAlgHom A B L).toLinearMap
      (IsFractionRing.injective B L).injOn).localization K (nonZeroDivisors A)
  let bL : Module.Basis (Fin d) K L :=
    basisOfLinearIndependentOfCardEqFinrank hvL ((Fintype.card_fin d).trans hd_eq.symm)
  have hbL_apply (i : Fin d) : bL i = algebraMap B L (v i) := by simp [bL]
  set M_cb : Matrix (Fin d) (Fin d) A := LinearMap.toMatrix bF bF (φ_cb.restrict hcb_F)
  have hM_map : (algebraMap A K).mapMatrix M_cb =
      Algebra.leftMulMatrix bL (algebraMap B L cb) := by
    ext i j
    have hsum_F : ∑ k, M_cb k j • bF k = (φ_cb.restrict hcb_F) (bF j) := by
      simp [M_cb, LinearMap.toMatrix_apply]
    have hsum_B : ∑ k, M_cb k j • v k = cb * v j := by
      have hval := congrArg (F.subtype : F →ₗ[A] B) hsum_F
      rw [map_sum, Submodule.coe_subtype] at hval
      have hv_coe (k : Fin d) : (bF k : B) = v k :=
        congrArg Subtype.val (Module.Basis.span_apply hv k)
      simpa [hv_coe, φ_cb] using hval
    have hsum_L : algebraMap B L cb * bL j = ∑ k, algebraMap A K (M_cb k j) • bL k := by
      rw [hbL_apply, ← map_mul, ← hsum_B, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hbL_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A K L]
    have hrepr := congrArg (fun x ↦ bL.equivFun x i) hsum_L
    rw [map_sum, Finset.sum_apply] at hrepr
    simp only [map_smul, Pi.smul_apply, bL.equivFun_self, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
    simpa [Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.equivFun_apply] using hrepr.symm
  have hdet_L : algebraMap A K M_cb.det =
      algebraMap A K c ^ d * Algebra.norm K (algebraMap B L b) := by
    rw [RingHom.map_det, hM_map, ← Algebra.norm_eq_matrix_det bL]
    have hcb_L : algebraMap B L cb = algebraMap K L (algebraMap A K c) * algebraMap B L b := by
      change algebraMap B L (c • b) = _
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B L,
        IsScalarTower.algebraMap_apply A K L]
    rw [hcb_L, map_mul, Algebra.norm_algebraMap, hd_eq]
  have hnorm_ne : Algebra.norm K (algebraMap B L b) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hb)
  have hdet_ne : M_cb.det ≠ 0 := fun h0 ↦ mul_ne_zero
    (pow_ne_zero d ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hc)) hnorm_ne
    ((h0 ▸ hdet_L).symm.trans (map_zero _))
  have hlen_cb : Module.length A (B ⧸ LinearMap.range φ_cb) = Ring.ord A M_cb.det := by
    rw [← TauCeti.length_quotient_range_restrict hcb_inj hcb_F hfin_BF,
      ← Matrix.length_quotient_range_mulVecLin_eq_ord_det_of_krullDimLE_one M_cb hdet_ne]
    refine (Submodule.Quotient.equiv _ _ bF.equivFun ?_).length_eq
    ext w; simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨bF.equivFun x, LinearMap.toMatrix_mulVec_repr bF bF (φ_cb.restrict hcb_F) x⟩
    · rintro ⟨u, rfl⟩
      refine ⟨(φ_cb.restrict hcb_F) (bF.equivFun.symm u), ⟨bF.equivFun.symm u, rfl⟩, ?_⟩
      have h := LinearMap.toMatrix_mulVec_repr bF bF (φ_cb.restrict hcb_F) (bF.equivFun.symm u)
      change M_cb.mulVec (bF.equivFun (bF.equivFun.symm u)) = _ at h
      rwa [LinearEquiv.apply_symm_apply, eq_comm] at h
  have hlen_split : Module.length A (B ⧸ LinearMap.range φ_cb) =
      d * Ring.ord A c + Module.length A (B ⧸ LinearMap.range φ_b) := by
    rw [hcb_comp, TauCeti.length_quotient_range_comp (smul_right_injective B hc),
      TauCeti.length_quotient_lsmul_eq_finrank_mul_ord hc, hrank]
  have hlen_quot : Module.length A (B ⧸ Ideal.span {b}) =
      Module.length A (B ⧸ LinearMap.range φ_b) := by
    have hrange_b : LinearMap.range φ_b = (Ideal.span {b}).restrictScalars A := by
      ext x; simp [φ_b, Ideal.mem_span_singleton', mul_comm]
    rw [hrange_b]
    exact (Submodule.Quotient.restrictScalarsEquiv A (Ideal.span {b})).length_eq.symm
  obtain ⟨odet, hodet⟩ :=
    ENat.ne_top_iff_exists.mp (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hdet_ne))
  obtain ⟨oc, hoc⟩ :=
    ENat.ne_top_iff_exists.mp (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hc))
  have hfin_b_lt : Module.length A (B ⧸ Ideal.span {b}) ≠ ⊤ := fun htop ↦ by
    have h := hlen_split; rw [hlen_cb, ← hodet, ← hoc, ← hlen_quot, htop] at h; simp at h
  refine ⟨Module.length_ne_top_iff.mp hfin_b_lt, ?_⟩
  obtain ⟨lb, hlb⟩ := ENat.ne_top_iff_exists.mp hfin_b_lt
  have heq_nat : odet = d * oc + lb := by
    have h := hlen_split; rw [hlen_cb, ← hodet, ← hoc, ← hlen_quot, ← hlb] at h; exact_mod_cast h
  have hordFrac {x : A} (hx : x ≠ 0) {n : ℕ} (hn : ↑n = Ring.ord A x) :
      Ring.ordFrac A (algebraMap A K x) = WithZero.coe (Multiplicative.ofAdd (n : ℤ)) := by
    rw [Ring.ordFrac_eq_ord A,
      Ring.ordMonoidWithZeroHom_eq_coe A (mem_nonZeroDivisors_of_ne_zero hx) hn.symm]
  have hdet_ord := hordFrac hdet_ne hodet
  rw [hdet_L, map_mul, map_pow, hordFrac hc hoc, ← WithZero.coe_pow, ← ofAdd_nsmul,
    nsmul_eq_mul, ← Nat.cast_mul, heq_nat, Nat.cast_add, ofAdd_add, WithZero.coe_mul] at hdet_ord
  rw [← hlb, ENat.toNat_natCast]
  exact mul_left_cancel₀ WithZero.coe_ne_zero hdet_ord

/-- **Norm–order formula (`ℤᵐ⁰` form).** Over a Noetherian domain `A` with `Ring.KrullDimLE 1 A`
and finite `A`-domain `B` with `A → B` injective inside a finite extension `L / K`,
`Ring.ordFrac A (N_{L/K}(b))` equals the `A`-length of `B ⧸ Ideal.span {b}` for nonzero `b ∈ B`. -/
theorem ordFrac_norm_eq_length_quotient
    (hinj : Function.Injective (algebraMap A B)) {b : B} (hb : b ≠ 0) :
    Ring.ordFrac A (Algebra.norm K (algebraMap B L b)) =
      WithZero.coe (Multiplicative.ofAdd ((Module.length A (B ⧸ Ideal.span {b})).toNat : ℤ)) :=
  (isFiniteLength_and_ordFrac_norm_eq K L hinj hb).2

/-- **Norm–order formula (`ℤ` form).** Over a Noetherian domain `A` with `Ring.KrullDimLE 1 A`
and finite `A`-domain `B` with `A → B` injective inside a finite extension `L / K`,
`Ring.ordFracAdd A (N_{L/K}(b))` equals `(Module.length A (B ⧸ Ideal.span {b})).toNat` for nonzero
`b ∈ B`. -/
theorem ordFracAdd_norm_eq_length_quotient
    (hinj : Function.Injective (algebraMap A B)) {b : B} (hb : b ≠ 0) :
    Ring.ordFracAdd A (Algebra.norm K (algebraMap B L b)) =
      ((Module.length A (B ⧸ Ideal.span {b})).toNat : ℤ) := by
  have hbL : algebraMap B L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hb
  have hnorm : Algebra.norm K (algebraMap B L b) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hbL
  exact (Ring.ordFracAdd_eq_iff A hnorm).mpr (ordFrac_norm_eq_length_quotient K L hinj hb)

end NormOrderPart1

/-- Over a commutative Noetherian integral domain `A` of Krull dimension at most `1`, for any
finite `A`-domain `B` with `A → B` injective and any nonzero `b ∈ B`, the quotient
`B ⧸ Ideal.span {b}` has finite `A`-length. -/
theorem isFiniteLength_quotient_span_singleton {A B : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] (hinj : Function.Injective (algebraMap A B)) {b : B} (hb : b ≠ 0) :
    IsFiniteLength A (B ⧸ Ideal.span {b}) := by
  let φ : FractionRing A →+* FractionRing B := IsLocalization.lift (M := nonZeroDivisors A)
    (g := (algebraMap B (FractionRing B)).comp (algebraMap A B)) fun s ↦ by
      rw [RingHom.comp_apply]
      exact IsLocalization.map_units (FractionRing B)
        ⟨algebraMap A B s.1, mem_nonZeroDivisors_of_ne_zero
          ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero s.2))⟩
  let _ : Algebra (FractionRing A) (FractionRing B) := φ.toAlgebra
  have : IsScalarTower A (FractionRing A) (FractionRing B) := IsScalarTower.of_algebraMap_eq
    fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A B (FractionRing B)]
      exact (IsLocalization.lift_eq (M := nonZeroDivisors A)
        (g := (algebraMap B (FractionRing B)).comp (algebraMap A B)) _ a).symm
  have : FiniteDimensional (FractionRing A) (FractionRing B) :=
    TauCeti.IsFractionRing.finiteDimensional_of_finite A B (FractionRing A) (FractionRing B)
  exact (isFiniteLength_and_ordFrac_norm_eq (FractionRing A) (FractionRing B) hinj hb).1

section NormOrderPart2

/-- Over a local ring `A` and module-finite `A`-algebra `B`, every maximal ideal of `B`
contracts to `IsLocalRing.maximalIdeal A`. -/
theorem comap_eq_maximalIdeal_of_isMaximal {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] (m : Ideal B) [m.IsMaximal] :
    m.comap (algebraMap A B) = IsLocalRing.maximalIdeal A :=
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under A m)

/-- Over a commutative local ring `A` and a module-finite `A`-algebra `B`, for every maximal ideal
`m` of `B`, the canonical map `A → Localization.AtPrime m` is a local ring homomorphism. -/
instance instIsLocalHomLocalizationAtPrimeOfIsMaximal {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] (m : Ideal B) [m.IsMaximal] :
    IsLocalHom (algebraMap A (Localization.AtPrime m)) := by
  have hcomap := comap_eq_maximalIdeal_of_isMaximal (A := A) m
  refine ⟨fun a ha ↦ ?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal, ← hcomap, Ideal.mem_comap]
  intro hba
  exact (IsLocalRing.notMem_maximalIdeal.mpr ha) <| by
    rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime m)]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ m _).mpr hba

/-- Over a local ring `A` and module-finite `A`-algebra `B`, `m.ResidueField` is module-finite
over `IsLocalRing.ResidueField A` for every maximal ideal `m` of `B`. -/
theorem moduleFinite_residueField_of_isMaximal {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] (m : Ideal B) [m.IsMaximal] :
    Module.Finite (IsLocalRing.ResidueField A) m.ResidueField := by
  have : Module.Finite B m.ResidueField := inferInstance
  have : Module.Finite A m.ResidueField := Module.Finite.trans B m.ResidueField
  exact Module.Finite.of_restrictScalars_finite A (IsLocalRing.ResidueField A) m.ResidueField

/-- Over a one-dimensional commutative Noetherian local domain `A` and a finite `A`-domain `B`
with `A → B` injective, the localization `Localization.AtPrime m` at any maximal ideal `m` of `B`
is a one-dimensional Noetherian local domain. -/
theorem ringKrullDim_localizationAtPrime_eq_one {A B : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] (hdim : ringKrullDim A = 1) (hinj : Function.Injective (algebraMap A B))
    (m : Ideal B) [hm : m.IsMaximal] :
    IsNoetherianRing (Localization.AtPrime m) ∧ Ring.KrullDimLE 1 (Localization.AtPrime m) ∧
      ringKrullDim (Localization.AtPrime m) = 1 := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have hnoeth : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl (Localization.AtPrime m) inferInstance
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hdim.le
  have hdimB : ringKrullDim B = 1 :=
    (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A) (S := B)).trans hdim
  have hle : Ring.KrullDimLE 1 (Localization.AtPrime m) := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height m _]
    exact le_trans (by exact_mod_cast Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top) hdimB.le
  refine ⟨hnoeth, hle, Ring.ringKrullDim_eq_one_iff_not_isField.mpr fun hf ↦
    Ring.ringKrullDim_eq_one_iff_not_isField.mp hdim <|
      IsLocalRing.isField_iff_maximalIdeal_eq.mpr ?_⟩
  have hunder := Localization.AtPrime.under_maximalIdeal (I := m)
  rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hf, Ideal.under_def,
    Ideal.comap_bot_of_injective _
      (IsLocalization.injective _ m.primeCompl_le_nonZeroDivisors)] at hunder
  rw [← comap_eq_maximalIdeal_of_isMaximal (A := A) m, ← hunder,
    Ideal.comap_bot_of_injective _ hinj]

/-- Over a one-dimensional commutative Noetherian local domain `A` and a finite `A`-domain `B` with
`A → B` injective, the set of maximal ideals of `B` is finite. -/
theorem finite_isMaximal_of_ringKrullDim_eq_one {A B : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] (hdim : ringKrullDim A = 1) (hinj : Function.Injective (algebraMap A B)) :
    {m : Ideal B | m.IsMaximal}.Finite := by
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hdim.le
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := IsLocalRing.maximalIdeal A)
    fun hbot ↦ Ring.ringKrullDim_eq_one_iff_not_isField.mp hdim
      (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot)
  have hfin_a₀ : IsFiniteLength A (B ⧸ Ideal.span {algebraMap A B a₀}) :=
    isFiniteLength_quotient_span_singleton hinj ((map_ne_zero_iff _ hinj).mpr ha₀_ne)
  have : IsArtinianRing (B ⧸ Ideal.span {algebraMap A B a₀}) :=
    isArtinian_of_tower A (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin_a₀).2
  have hker (m : Ideal B) [m.IsMaximal] :
      RingHom.ker (Ideal.Quotient.mk (Ideal.span {algebraMap A B a₀})) ≤ m := by
    rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem, ← Ideal.mem_comap,
      comap_eq_maximalIdeal_of_isMaximal (A := A) m]; exact ha₀_mem
  let f : {m : Ideal B | m.IsMaximal} → PrimeSpectrum (B ⧸ Ideal.span {algebraMap A B a₀}) :=
    fun m ↦ have : m.1.IsMaximal := m.2; have : m.1.IsPrime := m.2.isPrime
      ⟨m.1.map _, Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker m.1)⟩
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ Subtype.ext <| by
    have : m₁.1.IsMaximal := m₁.2; have : m₂.1.IsMaximal := m₂.2
    have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap A B a₀})))
      (congrArg PrimeSpectrum.asIdeal h)
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker,
      sup_eq_left.mpr (hker m₁.1), Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker, sup_eq_left.mpr (hker m₂.1)] at h1
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)

/-- Over a one-dimensional commutative Noetherian local domain `A` and a finite `A`-domain `B` with
`A → B` injective, the set of maximal ideals of `B` is both finite and nonempty. -/
theorem finite_and_nonempty_isMaximal_of_ringKrullDim_eq_one {A B : Type*} [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] (hdim : ringKrullDim A = 1) (hinj : Function.Injective (algebraMap A B)) :
    {m : Ideal B | m.IsMaximal}.Finite ∧ {m : Ideal B | m.IsMaximal}.Nonempty :=
  ⟨finite_isMaximal_of_ringKrullDim_eq_one hdim hinj,
    let ⟨m, hm⟩ := Ideal.exists_maximal B; ⟨m, hm⟩⟩

private lemma length_quotient_span_eq_finsum_of_ringKrullDim_eq_one
    {A B : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    (hdim : ringKrullDim A = 1) (hinj : Function.Injective (algebraMap A B))
    {b : B} (hb : b ≠ 0) :
    Module.length A (B ⧸ Ideal.span {b}) =
      ∑ᶠ m : {m : Ideal B | m.IsMaximal},
        (have : m.1.IsMaximal := m.2
        have : m.1.IsPrime := m.2.isPrime
        (Module.finrank (IsLocalRing.ResidueField A) m.1.ResidueField : ℕ∞) *
          Ring.ord (Localization.AtPrime m.1) (algebraMap B (Localization.AtPrime m.1) b)) := by
  classical
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hdim.le
  have hfin : IsFiniteLength A (B ⧸ Ideal.span {b}) :=
    isFiniteLength_quotient_span_singleton hinj hb
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr
    ((TauCeti.ringKrullDim_le_of_isIntegral (R := A) (S := B)).trans hdim.le)
  set R' := B ⧸ Ideal.span {b}
  have : IsArtinianRing R' :=
    isArtinian_of_tower A (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
  let _ : Fintype (PrimeSpectrum R') := Fintype.ofFinite (PrimeSpectrum R')
  let _ : Fintype {m : Ideal B | m.IsMaximal} :=
    (finite_isMaximal_of_ringKrullDim_eq_one hdim hinj).fintype
  have hlen_prod : Module.length A R' =
      ∑ q : PrimeSpectrum R', Module.length A (Localization.AtPrime q.asIdeal) := by
    rw [((PrimeSpectrum.toPiLocalizationEquiv R').toLinearEquiv.restrictScalars A).length_eq,
      Module.length_pi_of_fintype]
  have hmax_comap (q : PrimeSpectrum R') :
      (q.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {b}))).IsMaximal := by
    have : (q.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {b}))).IsPrime :=
      q.asIdeal.comap_isPrime _
    refine Ideal.isMaximal_of_isPrime_of_ne_bot _ fun hbot ↦ hb ?_
    rw [← Ideal.mem_bot, ← hbot, Ideal.mem_comap,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self b)]
    exact q.asIdeal.zero_mem
  let ι : PrimeSpectrum R' → {m : Ideal B | m.IsMaximal} :=
    fun q ↦ ⟨q.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {b})), hmax_comap q⟩
  have hι_inj : Function.Injective ι := fun q₁ q₂ h ↦ PrimeSpectrum.ext <| by
    have h1 := congrArg (Ideal.map (Ideal.Quotient.mk (Ideal.span {b}))) (congrArg Subtype.val h)
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h1
  let term (m : {m : Ideal B | m.IsMaximal}) : ℕ∞ :=
    have : m.1.IsMaximal := m.2; have : m.1.IsPrime := m.2.isPrime
    (Module.finrank (IsLocalRing.ResidueField A) m.1.ResidueField : ℕ∞) *
      Ring.ord (Localization.AtPrime m.1) (algebraMap B (Localization.AtPrime m.1) b)
  have hterm (q : PrimeSpectrum R') :
      Module.length A (Localization.AtPrime q.asIdeal) = term (ι q) := by
    set m : Ideal B := (ι q).1
    have : m.IsMaximal := (ι q).2; have : m.IsPrime := (ι q).2.isPrime
    have := moduleFinite_residueField_of_isMaximal (A := A) m
    set Bm := Localization.AtPrime m
    set Ib : Ideal Bm := Ideal.span {algebraMap B Bm b}
    set Cm := Bm ⧸ Ib
    let φ : R' →+* Cm := Ideal.Quotient.lift (Ideal.span {b})
      ((Ideal.Quotient.mk Ib).comp (algebraMap B Bm)) fun x hx ↦ by
        obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ Ib (Ideal.mem_span_singleton_self _)
    let _ : Algebra R' Cm := φ.toAlgebra
    have hsub : q.asIdeal.primeCompl =
        Submonoid.map (Ideal.Quotient.mk (Ideal.span {b})) m.primeCompl := by
      ext x; simp only [Ideal.mem_primeCompl_iff, Submonoid.mem_map]
      constructor
      · intro hx; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; exact ⟨y, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩ hmem; exact hy hmem
    have hloc_Cm : IsLocalization q.asIdeal.primeCompl Cm := by
      rw [hsub]
      refine IsLocalization.of_surjective (M := m.primeCompl) (S := Bm)
        (f := Ideal.Quotient.mk (Ideal.span {b})) Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk Ib) Ideal.Quotient.mk_surjective rfl ?_
      rw [Ideal.mk_ker, Ideal.mk_ker, Ideal.map_span, Set.image_singleton]
    let e_Cm : Localization.AtPrime q.asIdeal ≃+* Cm :=
      (IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal) Cm).toRingEquiv
    let e_lin : Localization.AtPrime q.asIdeal ≃ₗ[A] Cm :=
      { toFun := e_Cm, invFun := e_Cm.symm, left_inv := e_Cm.left_inv, right_inv := e_Cm.right_inv,
        map_add' := e_Cm.map_add,
        map_smul' a x := by
          change e_Cm (a • x) = a • e_Cm x
          rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply A R' _]
          have hcomm : e_Cm (algebraMap R' (Localization.AtPrime q.asIdeal) (algebraMap A R' a)) =
              Ideal.Quotient.mk Ib (algebraMap A Bm a) := by
            change (IsLocalization.algEquiv q.asIdeal.primeCompl _ Cm) _ = _
            rw [AlgEquiv.commutes]
            change φ (algebraMap A R' a) = _
            rw [IsScalarTower.algebraMap_apply A B R', Ideal.Quotient.algebraMap_eq,
              Ideal.Quotient.lift_mk, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply A B Bm]
          obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e_Cm x)
          rw [hcomm, ← hy, ← map_mul, ← Algebra.smul_def]; rfl }
    rw [e_lin.length_eq, IsLocalRing.length_eq_finrank_residueField_mul_length (A := A) (C := Bm)]
    rfl
  have hzero (m : {m : Ideal B | m.IsMaximal}) (hm_not : m ∉ Set.range ι) : term m = 0 := by
    have : m.1.IsMaximal := m.2; have : m.1.IsPrime := m.2.isPrime
    have hbm : b ∉ m.1 := fun hbm ↦ hm_not <| by
      have hle : RingHom.ker (Ideal.Quotient.mk (Ideal.span {b})) ≤ m.1 := by
        rwa [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]
      refine ⟨⟨m.1.map (Ideal.Quotient.mk (Ideal.span {b})),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hle⟩, Subtype.ext ?_⟩
      change (m.1.map (Ideal.Quotient.mk (Ideal.span {b}))).comap _ = m.1
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker,
        sup_eq_left.mpr hle]
    dsimp [term]
    rw [Ring.ord_of_isUnit (IsLocalization.map_units (Localization.AtPrime m.1)
      ⟨b, Ideal.mem_primeCompl_iff.mpr hbm⟩), mul_zero]
  rw [hlen_prod, finsum_eq_sum_of_fintype,
    Finset.sum_congr rfl fun q _ ↦ hterm q,
    ← Finset.sum_image (f := term) (fun _ _ _ _ h ↦ hι_inj h)]
  exact Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦
    hzero m fun ⟨q, hq⟩ ↦ hm (hq ▸ Finset.mem_image_of_mem ι (Finset.mem_univ q))

variable (K L : Type*) {A B : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [Ring.KrullDimLE 1 A] [IsLocalRing A] [Field K] [Field L] [CommRing B] [IsDomain B]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [FiniteDimensional K L]
  [Algebra A B] [Module.Finite A B] [Algebra B L] [IsFractionRing B L]
  [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]

/-- **Norm–order formula over one-dimensional local domains.** For a one-dimensional Noetherian
local domain `A`, finite extension `L / K`, and finite `A`-domain `B ⊆ L`, `Ring.ordFracAdd A` of
`Algebra.norm K r` equals the residue-degree-weighted sum over `MaxSpec(B)` for all `r ∈ Lˣ`. -/
theorem ordFracAdd_norm_eq_finsum_of_ringKrullDim_eq_one
    (hdim : ringKrullDim A = 1) (hinj : Function.Injective (algebraMap A B)) (r : Lˣ) :
    Ring.ordFracAdd A (Algebra.norm K (r : L)) =
      ∑ᶠ m : {m : Ideal B | m.IsMaximal},
        (have : m.1.IsMaximal := m.2
        have : m.1.IsPrime := m.2.isPrime
        have : IsNoetherianRing (Localization.AtPrime m.1) :=
          (ringKrullDim_localizationAtPrime_eq_one hdim hinj m.1).1
        have : Ring.KrullDimLE 1 (Localization.AtPrime m.1) :=
          (ringKrullDim_localizationAtPrime_eq_one hdim hinj m.1).2.1
        (Module.finrank (IsLocalRing.ResidueField A) m.1.ResidueField : ℤ) *
          Ring.ordFracAdd (Localization.AtPrime m.1) (r : L)) := by
  classical
  let _ : Fintype {m : Ideal B | m.IsMaximal} :=
    (finite_isMaximal_of_ringKrullDim_eq_one hdim hinj).fintype
  let locOrd (m : {m : Ideal B | m.IsMaximal}) (x : L) : ℤ :=
    have : m.1.IsMaximal := m.2; have : m.1.IsPrime := m.2.isPrime
    have := (ringKrullDim_localizationAtPrime_eq_one hdim hinj m.1).1
    have := (ringKrullDim_localizationAtPrime_eq_one hdim hinj m.1).2.1
    (Module.finrank (IsLocalRing.ResidueField A) m.1.ResidueField : ℤ) *
      Ring.ordFracAdd (Localization.AtPrime m.1) x
  have hb_formula : ∀ {b : B}, b ≠ 0 →
      Ring.ordFracAdd A (Algebra.norm K (algebraMap B L b)) =
        ∑ m : {m : Ideal B | m.IsMaximal}, locOrd m (algebraMap B L b) := by
    intro b hb
    rw [ordFracAdd_norm_eq_length_quotient K L hinj hb]
    have hlen := length_quotient_span_eq_finsum_of_ringKrullDim_eq_one hdim hinj hb
    rw [finsum_eq_sum_of_fintype] at hlen
    have hterm_lt (m : {m : Ideal B | m.IsMaximal}) :
        (have : m.1.IsMaximal := m.2; have : m.1.IsPrime := m.2.isPrime
        (Module.finrank (IsLocalRing.ResidueField A) m.1.ResidueField : ℕ∞) *
          Ring.ord (Localization.AtPrime m.1) (algebraMap B (Localization.AtPrime m.1) b)) ≠ ⊤ := by
      have : m.1.IsMaximal := m.2; have : m.1.IsPrime := m.2.isPrime
      have := (ringKrullDim_localizationAtPrime_eq_one hdim hinj m.1).1
      have := (ringKrullDim_localizationAtPrime_eq_one hdim hinj m.1).2.1
      have hb_m : algebraMap B (Localization.AtPrime m.1) b ≠ 0 :=
        (map_ne_zero_iff _ (IsLocalization.injective _ m.1.primeCompl_le_nonZeroDivisors)).mpr hb
      exact WithTop.mul_ne_top (ENat.natCast_ne_top _)
        (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hb_m))
    choose f_nat hf_nat using fun m ↦ ENat.ne_top_iff_exists.mp (hterm_lt m)
    have hlen_nat : Module.length A (B ⧸ Ideal.span {b}) = ↑(∑ m, f_nat m) := by
      rw [hlen, Nat.cast_sum]; exact Finset.sum_congr rfl fun m _ ↦ (hf_nat m).symm
    rw [hlen_nat, ENat.toNat_natCast, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have : m.1.IsMaximal := m.2; have : m.1.IsPrime := m.2.isPrime
    have := (ringKrullDim_localizationAtPrime_eq_one hdim hinj m.1).1
    have := (ringKrullDim_localizationAtPrime_eq_one hdim hinj m.1).2.1
    have hb_m : algebraMap B (Localization.AtPrime m.1) b ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective _ m.1.primeCompl_le_nonZeroDivisors)).mpr hb
    obtain ⟨om, hom⟩ :=
      ENat.ne_top_iff_exists.mp (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hb_m))
    have hfn : f_nat m = Module.finrank (IsLocalRing.ResidueField A) m.1.ResidueField * om := by
      have h := hf_nat m; dsimp at h; rw [← hom, ← ENat.natCast_mul] at h; exact_mod_cast h
    dsimp [locOrd]
    rw [hfn, Nat.cast_mul, IsScalarTower.algebraMap_apply B (Localization.AtPrime m.1) L,
      Ring.ordFracAdd_algebraMap (Localization.AtPrime m.1) hb_m, ← hom, ENat.toNat_natCast]
  obtain ⟨b₁, b₂, hb₂_mem, hr_div⟩ := IsFractionRing.div_surjective (A := B) (r : L)
  have hb₁ : b₁ ≠ 0 := fun h0 ↦ r.ne_zero (by rw [← hr_div, h0, map_zero, zero_div])
  have hb₁L := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hb₁
  have hb₂L := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr
    (nonZeroDivisors.ne_zero hb₂_mem)
  have hnorm_mul : Algebra.norm K (algebraMap B L b₁) =
      Algebra.norm K (r : L) * Algebra.norm K (algebraMap B L b₂) := by
    rw [(div_eq_iff hb₂L).mp hr_div, map_mul]
  have hord_add := Ring.ordFracAdd_mul A
    ((Algebra.norm_ne_zero_iff (R := K)).mpr r.ne_zero)
    ((Algebra.norm_ne_zero_iff (R := K)).mpr hb₂L)
  rw [← hnorm_mul, hb_formula hb₁, hb_formula (nonZeroDivisors.ne_zero hb₂_mem)] at hord_add
  rw [finsum_eq_sum_of_fintype, eq_sub_of_add_eq hord_add.symm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have : m.1.IsMaximal := m.2; have : m.1.IsPrime := m.2.isPrime
  have := (ringKrullDim_localizationAtPrime_eq_one hdim hinj m.1).1
  have := (ringKrullDim_localizationAtPrime_eq_one hdim hinj m.1).2.1
  dsimp [locOrd]
  rw [← hr_div, Ring.ordFracAdd_div (Localization.AtPrime m.1) hb₁L hb₂L, mul_sub]

end NormOrderPart2

end Algebra
