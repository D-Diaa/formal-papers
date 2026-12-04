module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import TauCeti.RingTheory.Etale.IndEtale
public import TauCeti.RingTheory.Henselization.Local

import TauCeti.RingTheory.DiscreteValuationRing.Etale
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Henselization

/-!
# Prime-Stalk Normality, Local Normality, and Discrete Valuation Rings for Henselizations

For any commutative ring `R`, this module establishes the permanence and descent of prime-stalk
normality along ind-étale algebras and pair henselizations, together with local normality, discrete
valuation ring ascent and descent, and uniformizer invariance along local henselizations:

1. **Ind-étale and pair-henselization stalk normality**: Without Noetherian hypotheses, if `S` is
   an ind-étale `R`-algebra and `q` is a prime ideal of `S` whose contraction `q.under R` has an
   integrally closed domain localization `Localization.AtPrime (q.under R)`, then
   `Localization.AtPrime q` is an integrally closed domain
   (`TauCeti.Algebra.IndEtale.isDomain_localization_atPrime_of_localization_under`,
   `TauCeti.Algebra.IndEtale.isIntegrallyClosed_localization_atPrime_of_localization_under`).
   Consequently, global stalkwise normality ascends to `TauCeti.Henselization.algebra I` for every
   ideal `I`, and descends when `I` lies in the Jacobson radical of `R`
   (`TauCeti.Henselization.forall_isDomain_and_isIntegrallyClosed_localization_iff_of_le_jacobson`).
2. **Local normality and discrete valuation rings**: For any local ring `R`, the henselization
   `algebra (IsLocalRing.maximalIdeal R)` is an integrally closed domain if and only if `R` is an
   integrally closed domain
   (`TauCeti.Henselization.isDomain_and_isIntegrallyClosed_maximalIdeal_iff`), and is an integral
   domain and discrete valuation ring if and only if `R` is
   (`TauCeti.Henselization.isDomain_and_isDiscreteValuationRing_maximalIdeal_iff`), preserving and
   reflecting uniformizers (`TauCeti.Henselization.irreducible_algebraMap_maximalIdeal_iff`).

## Main declarations

- `TauCeti.Algebra.IndEtale.isDomain_localization_atPrime_of_localization_under`,
  `TauCeti.Algebra.IndEtale.isIntegrallyClosed_localization_atPrime_of_localization_under`,
  `TauCeti.Algebra.IndEtale.isDomain_localization_atPrime_of_isIntegrallyClosed`,
  `TauCeti.Algebra.IndEtale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed`,
  `TauCeti.Algebra.IndEtale.isIntegrallyClosed`: stalkwise and domain normality for ind-étale
  algebras.
- `TauCeti.Henselization.isDomain_localization_atPrime_of_localization_under`,
  `TauCeti.Henselization.isIntegrallyClosed_localization_atPrime_of_localization_under`,
  `TauCeti.Henselization.isDomain_and_isIntegrallyClosed_localization_atPrime`,
  `TauCeti.Henselization.isDomain_localization_atPrime`,
  `TauCeti.Henselization.isIntegrallyClosed_localization_atPrime`,
  `TauCeti.Henselization.forall_isDomain_and_isIntegrallyClosed_localization_iff_of_le_jacobson`:
  prime-stalk normality ascent and Jacobson descent for pair henselizations.
- `TauCeti.Henselization.isDomain_and_isIntegrallyClosed_maximalIdeal_iff`,
  `TauCeti.Henselization.isDomain_maximalIdeal`,
  `TauCeti.Henselization.isIntegrallyClosed_maximalIdeal`,
  `TauCeti.Henselization.isDiscreteValuationRing_maximalIdeal`,
  `TauCeti.Henselization.isDomain_and_isDiscreteValuationRing_maximalIdeal_iff`,
  `TauCeti.Henselization.irreducible_algebraMap_maximalIdeal_iff`: local normality, discrete
  valuation ring ascent and descent, and uniformizer invariance for local henselizations.
-/

public section

open CategoryTheory Limits Polynomial
open scoped TensorProduct nonZeroDivisors

universe u

private theorem aeval_div_mul_pow_eq {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (a b : A) (hb : algebraMap A K b ≠ 0) (n : ℕ) (c : Fin n → A) :
    aeval (algebraMap A K a / algebraMap A K b)
        (X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)) * (algebraMap A K b) ^ n =
      algebraMap A K (a ^ n + ∑ i : Fin n, c i * a ^ (i : ℕ) * b ^ (n - (i : ℕ))) := by
  rw [map_add, aeval_X_pow, map_sum, add_mul, Finset.sum_mul, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero n hb), map_add, map_pow, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbpow : (algebraMap A K b) ^ n =
      (algebraMap A K b) ^ (i : ℕ) * (algebraMap A K b) ^ (n - (i : ℕ)) := by
    rw [← pow_add, Nat.add_sub_cancel' i.isLt.le]
  rw [aeval_mul, aeval_C, aeval_X_pow, div_pow, hbpow]
  have hcancel :
      (algebraMap A K a ^ (i : ℕ) / algebraMap A K b ^ (i : ℕ)) * algebraMap A K b ^ (i : ℕ) =
        algebraMap A K a ^ (i : ℕ) :=
    div_mul_cancel₀ _ (pow_ne_zero (i : ℕ) hb)
  calc
    algebraMap A K (c i) * (algebraMap A K a ^ (i : ℕ) / algebraMap A K b ^ (i : ℕ)) *
        (algebraMap A K b ^ (i : ℕ) * algebraMap A K b ^ (n - (i : ℕ)))
      = algebraMap A K (c i) *
          ((algebraMap A K a ^ (i : ℕ) / algebraMap A K b ^ (i : ℕ)) *
            algebraMap A K b ^ (i : ℕ)) *
          algebraMap A K b ^ (n - (i : ℕ)) := by ring
    _ = algebraMap A K (c i) * algebraMap A K a ^ (i : ℕ) *
          algebraMap A K b ^ (n - (i : ℕ)) := by rw [hcancel]
    _ = algebraMap A K (c i * a ^ (i : ℕ) * b ^ (n - (i : ℕ))) := by
          simp [map_mul, map_pow]

namespace TauCeti.Algebra.IndEtale

section ColimitLocalization

private theorem exists_colimit_rep_family {R : Type u} [CommRing R] {J : Type u}
    [SmallCategory J] [IsFiltered J] (D : J ⥤ CommAlgCat.{u} R) {c : Cocone D}
    (hc : IsColimit c) {ι : Type*} [Finite ι] (x : ι → c.pt) :
    ∃ (j : J) (b : ι → D.obj j), ∀ i, (c.ι.app j).hom (b i) = x i := by
  classical
  cases nonempty_fintype ι
  choose objs vals hvals using fun i ↦ Concrete.isColimit_exists_rep D hc (x i)
  let S : Finset J := Finset.univ.image objs
  have hmem (i : ι) : objs i ∈ S := Finset.mem_image_of_mem objs (Finset.mem_univ i)
  refine ⟨IsFiltered.sup S ∅,
    fun i ↦ (D.map (IsFiltered.toSup S ∅ (hmem i))).hom (vals i), fun i ↦ ?_⟩
  have hw := ConcreteCategory.congr_hom (c.w (IsFiltered.toSup S ∅ (hmem i))) (vals i)
  exact hw.trans (hvals i)

private theorem comap_stage_hom {R : Type u} [CommRing R] {J : Type u} [SmallCategory J]
    (D : J ⥤ CommAlgCat.{u} R) (c : Cocone D) (q : Ideal c.pt) {j k : J} (u : j ⟶ k) :
    q.comap (c.ι.app j).hom.toRingHom =
      (q.comap (c.ι.app k).hom.toRingHom).comap (D.map u).hom.toRingHom := by
  ext x
  have hw := ConcreteCategory.congr_hom (c.w u) x
  change (c.ι.app k).hom ((D.map u).hom x) = (c.ι.app j).hom x at hw
  simp [Ideal.mem_comap, hw]

private theorem localRingHom_stage_comp {R : Type u} [CommRing R] {J : Type u} [SmallCategory J]
    (D : J ⥤ CommAlgCat.{u} R) (c : Cocone D) (q : Ideal c.pt) [q.IsPrime] {j k : J} (u : j ⟶ k) :
    (Localization.localRingHom (q.comap (c.ι.app k).hom.toRingHom) q
        (c.ι.app k).hom.toRingHom rfl).comp
      (Localization.localRingHom (q.comap (c.ι.app j).hom.toRingHom)
        (q.comap (c.ι.app k).hom.toRingHom) (D.map u).hom.toRingHom
        (comap_stage_hom D c q u)) =
      Localization.localRingHom (q.comap (c.ι.app j).hom.toRingHom) q
        (c.ι.app j).hom.toRingHom rfl := by
  rw [← Localization.localRingHom_comp]
  congr 1
  ext x
  exact ConcreteCategory.congr_hom (c.w u) x

private theorem exists_stage_localization_family {R : Type u} [CommRing R] {J : Type u}
    [SmallCategory J] [IsFiltered J] (D : J ⥤ CommAlgCat.{u} R) {c : Cocone D}
    (hc : IsColimit c) (q : Ideal c.pt) [q.IsPrime] {ι : Type*} [Finite ι]
    (ξ : ι → Localization.AtPrime q) :
    ∃ (j : J) (a : ι → Localization.AtPrime (q.comap (c.ι.app j).hom.toRingHom)),
      ∀ i, Localization.localRingHom (q.comap (c.ι.app j).hom.toRingHom) q
        (c.ι.app j).hom.toRingHom rfl (a i) = ξ i := by
  choose p hp using fun i ↦ IsLocalization.surj q.primeCompl (ξ i)
  obtain ⟨j, b, hb⟩ := exists_colimit_rep_family D hc
    (Sum.elim (fun i ↦ (p i).1) (fun i ↦ ((p i).2 : c.pt)))
  let qj : Ideal (D.obj j) := q.comap (c.ι.app j).hom.toRingHom
  have hnotMem (i : ι) : b (.inr i) ∈ qj.primeCompl := by
    change b (.inr i) ∉ qj
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hb (.inr i)]
    exact (p i).2.2
  refine ⟨j, fun i ↦ IsLocalization.mk' (Localization.AtPrime qj)
    (b (.inl i)) ⟨b (.inr i), hnotMem i⟩, fun i ↦ ?_⟩
  rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_iff_eq_mul]
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hb (.inl i), hb (.inr i),
    Sum.elim_inl, Sum.elim_inr] using (hp i).symm

private theorem exists_map_localization_eq_zero {R : Type u} [CommRing R] {J : Type u}
    [SmallCategory J] [IsFiltered J] (D : J ⥤ CommAlgCat.{u} R) {c : Cocone D}
    (hc : IsColimit c) (q : Ideal c.pt) [q.IsPrime] {j₀ : J}
    (a₀ : Localization.AtPrime (q.comap (c.ι.app j₀).hom.toRingHom))
    (ha₀ : Localization.localRingHom (q.comap (c.ι.app j₀).hom.toRingHom) q
      (c.ι.app j₀).hom.toRingHom rfl a₀ = 0) :
    ∃ (j₁ : J) (u : j₀ ⟶ j₁),
      Localization.localRingHom (q.comap (c.ι.app j₀).hom.toRingHom)
        (q.comap (c.ι.app j₁).hom.toRingHom) (D.map u).hom.toRingHom
        (comap_stage_hom D c q u) a₀ = 0 := by
  obtain ⟨⟨x₀, y₀⟩, rfl⟩ := IsLocalization.mk'_surjective
    (q.comap (c.ι.app j₀).hom.toRingHom).primeCompl a₀
  rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at ha₀
  obtain ⟨⟨w, hw⟩, hwx⟩ := ha₀
  obtain ⟨jw, w₀, rfl⟩ := Concrete.isColimit_exists_rep D hc w
  let jm := IsFiltered.max j₀ jw
  let x_m : D.obj jm := (D.map (IsFiltered.leftToMax j₀ jw)).hom x₀
  let w_m : D.obj jm := (D.map (IsFiltered.rightToMax j₀ jw)).hom w₀
  have hrep : (c.ι.app jm) (w_m * x_m) = (c.ι.app jm) 0 := by
    change (c.ι.app jm).hom (w_m * x_m) = (c.ι.app jm).hom 0
    rw [map_mul, map_zero]
    have hw_eq := ConcreteCategory.congr_hom (c.w (IsFiltered.rightToMax j₀ jw)) w₀
    have hx_eq := ConcreteCategory.congr_hom (c.w (IsFiltered.leftToMax j₀ jw)) x₀
    change (c.ι.app jm).hom w_m = c.ι.app jw w₀ at hw_eq
    change (c.ι.app jm).hom x_m = (c.ι.app j₀).hom x₀ at hx_eq
    rw [hw_eq, hx_eq]
    exact hwx
  obtain ⟨k, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq D hc (w_m * x_m) 0 hrep
  let u : j₀ ⟶ k := IsFiltered.leftToMax j₀ jw ≫ f
  let v : jw ⟶ k := IsFiltered.rightToMax j₀ jw ≫ f
  have hwk_notMem : (D.map v).hom w₀ ∉ q.comap (c.ι.app k).hom.toRingHom := by
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hv := ConcreteCategory.congr_hom (c.w v) w₀
    change (c.ι.app k).hom ((D.map v).hom w₀) = c.ι.app jw w₀ at hv
    rwa [hv]
  have hmul_k : (D.map v).hom w₀ * (D.map u).hom x₀ = 0 := by
    have h1 : (D.map f).hom (w_m * x_m) = (D.map g).hom 0 := hfg
    rw [map_mul, map_zero] at h1
    have hu : (D.map f).hom x_m = (D.map u).hom x₀ := by simp [x_m, u]
    have hv : (D.map f).hom w_m = (D.map v).hom w₀ := by simp [w_m, v]
    rwa [hv, hu] at h1
  refine ⟨k, u, ?_⟩
  rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨(D.map v).hom w₀, hwk_notMem⟩, hmul_k⟩

private theorem isDomain_and_isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed
    {R S : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [IndEtale R S] (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  obtain ⟨J, instCatJ, instFiltJ, pres, hD⟩ := IndEtale.ind_etale (R := R) (S := S)
  let qStage (j : J) : Ideal (pres.diag.obj j) := q.comap (pres.cocone.ι.app j).hom.toRingHom
  have hEt (j : J) : Algebra.Etale R (pres.diag.obj j) := hD j
  have hDomStage (j : J) : IsDomain (Localization.AtPrime (qStage j)) :=
    Etale.isDomain_localization_atPrime_of_isIntegrallyClosed R (qStage j)
  have hICStage (j : J) : IsIntegrallyClosed (Localization.AtPrime (qStage j)) :=
    Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed R (qStage j)
  let ψ (j : J) : Localization.AtPrime (qStage j) →+* Localization.AtPrime q :=
    Localization.localRingHom (qStage j) q (pres.cocone.ι.app j).hom.toRingHom rfl
  let τ {j k : J} (u : j ⟶ k) :
      Localization.AtPrime (qStage j) →+* Localization.AtPrime (qStage k) :=
    Localization.localRingHom (qStage j) (qStage k) (pres.diag.map u).hom.toRingHom
      (comap_stage_hom pres.diag pres.cocone q u)
  have hψτ {j k : J} (u : j ⟶ k) (a : Localization.AtPrime (qStage j)) :
      ψ k (τ u a) = ψ j a :=
    DFunLike.congr_fun (localRingHom_stage_comp pres.diag pres.cocone q u) a
  have hDom : IsDomain (Localization.AtPrime q) := by
    have : Nontrivial (Localization.AtPrime q) :=
      IsLocalization.AtPrime.nontrivial (Localization.AtPrime q) q
    have : NoZeroDivisors (Localization.AtPrime q) := ⟨fun {ξ η} hξη ↦ by
      obtain ⟨j₀, a₀, ha₀⟩ := exists_stage_localization_family pres.diag pres.isColimit q
        (fun b : Bool ↦ if b then ξ else η)
      have ha₀_t : ψ j₀ (a₀ true) = ξ := ha₀ true
      have ha₀_f : ψ j₀ (a₀ false) = η := ha₀ false
      have hprod : ψ j₀ (a₀ true * a₀ false) = 0 := by
        rw [map_mul, ha₀_t, ha₀_f]
        exact hξη
      obtain ⟨j₁, u, hu⟩ := exists_map_localization_eq_zero pres.diag pres.isColimit q
        (a₀ true * a₀ false) hprod
      change τ u (a₀ true * a₀ false) = 0 at hu
      rw [map_mul] at hu
      rcases mul_eq_zero.mp hu with h₁ | h₂
      · left
        rw [← ha₀_t, ← hψτ u (a₀ true), h₁, map_zero]
      · right
        rw [← ha₀_f, ← hψτ u (a₀ false), h₂, map_zero]⟩
    exact NoZeroDivisors.to_isDomain _
  refine ⟨hDom, ?_⟩
  let Aq := Localization.AtPrime q
  let Kq := FractionRing Aq
  rw [isIntegrallyClosed_iff Kq]
  intro x hx
  obtain ⟨ξ, η, hη, rfl⟩ := IsFractionRing.div_surjective Aq x
  have hη0 : η ≠ 0 := nonZeroDivisors.ne_zero hη
  have hηK : algebraMap Aq Kq η ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Aq Kq)).mpr hη0
  obtain ⟨P, hPmonic, hPx⟩ := hx
  let n := P.natDegree
  have hPeq : P = X ^ n + ∑ i : Fin n, C (P.coeff i) * X ^ (i : ℕ) := by
    conv_lhs => rw [hPmonic.as_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ C (P.coeff i) * X ^ i)]
  have hcleared_K :
      algebraMap Aq Kq (ξ ^ n + ∑ i : Fin n, P.coeff i * ξ ^ (i : ℕ) * η ^ (n - (i : ℕ))) = 0 := by
    rw [← aeval_div_mul_pow_eq ξ η hηK n (fun i ↦ P.coeff i), ← hPeq,
      show aeval (algebraMap Aq Kq ξ / algebraMap Aq Kq η) P = 0 from hPx, zero_mul]
  have hcleared : ξ ^ n + ∑ i : Fin n, P.coeff i * ξ ^ (i : ℕ) * η ^ (n - (i : ℕ)) = 0 :=
    IsFractionRing.injective Aq Kq (by rwa [map_zero])
  obtain ⟨j₀, d₀, hd₀⟩ := exists_stage_localization_family pres.diag pres.isColimit q
    (Sum.elim (fun b : Bool ↦ if b then ξ else η) (fun i : Fin n ↦ P.coeff i))
  let a₀ := d₀ (.inl true)
  let b₀ := d₀ (.inl false)
  let c₀ (i : Fin n) := d₀ (.inr i)
  have hd₀_a : ψ j₀ a₀ = ξ := hd₀ (.inl true)
  have hd₀_b : ψ j₀ b₀ = η := hd₀ (.inl false)
  have hd₀_c (i : Fin n) : ψ j₀ (c₀ i) = P.coeff i := hd₀ (.inr i)
  have hψ_rel :
      ψ j₀ (a₀ ^ n + ∑ i : Fin n, c₀ i * a₀ ^ (i : ℕ) * b₀ ^ (n - (i : ℕ))) = 0 := by
    rw [map_add, map_pow, map_sum, hd₀_a]
    have hsum :
        (∑ i : Fin n, ψ j₀ (c₀ i * a₀ ^ (i : ℕ) * b₀ ^ (n - (i : ℕ)))) =
          ∑ i : Fin n, P.coeff i * ξ ^ (i : ℕ) * η ^ (n - (i : ℕ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_pow, hd₀_c i, hd₀_a, hd₀_b]
    rw [hsum]
    exact hcleared
  obtain ⟨j₁, u, hu⟩ := exists_map_localization_eq_zero pres.diag pres.isColimit q _ hψ_rel
  change τ u (a₀ ^ n + ∑ i : Fin n, c₀ i * a₀ ^ (i : ℕ) * b₀ ^ (n - (i : ℕ))) = 0 at hu
  let a₁ := τ u a₀
  let b₁ := τ u b₀
  let c₁ (i : Fin n) := τ u (c₀ i)
  have hrel₁ : a₁ ^ n + ∑ i : Fin n, c₁ i * a₁ ^ (i : ℕ) * b₁ ^ (n - (i : ℕ)) = 0 := by
    rw [map_add, map_pow, map_sum] at hu
    refine Eq.trans ?_ hu
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [a₁, b₁, c₁, map_mul, map_pow]
  have hb₁_ψ : ψ j₁ b₁ = η := (hψτ u b₀).trans hd₀_b
  have ha₁_ψ : ψ j₁ a₁ = ξ := (hψτ u a₀).trans hd₀_a
  have hb₁0 : b₁ ≠ 0 := fun h0 ↦ hη0 (by rw [← hb₁_ψ, h0, map_zero])
  let D₁ := Localization.AtPrime (qStage j₁)
  let K₁ := FractionRing D₁
  have hb₁K : algebraMap D₁ K₁ b₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D₁ K₁)).mpr hb₁0
  let Q₁ : D₁[X] := X ^ n + ∑ i : Fin n, C (c₁ i) * X ^ (i : ℕ)
  have hQ₁_monic : Q₁.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hQ₁_aeval : aeval (algebraMap D₁ K₁ a₁ / algebraMap D₁ K₁ b₁) Q₁ = 0 := by
    have hmul0 :
        aeval (algebraMap D₁ K₁ a₁ / algebraMap D₁ K₁ b₁) Q₁ * (algebraMap D₁ K₁ b₁) ^ n = 0 := by
      rw [aeval_div_mul_pow_eq a₁ b₁ hb₁K n c₁, hrel₁, map_zero]
    exact (mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero n hb₁K)
  have hint₁ : IsIntegral D₁ (algebraMap D₁ K₁ a₁ / algebraMap D₁ K₁ b₁) :=
    ⟨Q₁, hQ₁_monic, hQ₁_aeval⟩
  obtain ⟨z₁, hz₁⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint₁
  have ha₁_eq : a₁ = z₁ * b₁ := IsFractionRing.injective D₁ K₁ <| by
    rw [map_mul, hz₁, div_mul_cancel₀ _ hb₁K]
  have hξ_eq : ξ = ψ j₁ z₁ * η := by
    rw [← ha₁_ψ, ← hb₁_ψ, ha₁_eq, map_mul]
  refine ⟨ψ j₁ z₁, ?_⟩
  rw [hξ_eq, map_mul, mul_div_cancel_right₀ _ hηK]

end ColimitLocalization

/-- Every prime localization of an ind-étale algebra over an integrally closed domain is an
integral domain, without Noetherian assumptions. -/
theorem isDomain_localization_atPrime_of_isIntegrallyClosed {R S : Type u}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S]
    [IndEtale R S] (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed (R := R) q).1

/-- Every prime localization of an ind-étale algebra over an integrally closed domain is
integrally closed, without Noetherian assumptions. -/
theorem isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed {R S : Type u}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S]
    [IndEtale R S] (q : Ideal S) [q.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed (R := R) q).2

private theorem isDomain_and_isIntegrallyClosed_localization_atPrime_of_under {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [IndEtale R S] (q : Ideal S) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under R))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under R))] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let p := q.under R
  let Rp := Localization.AtPrime p
  let C := Rp ⊗[R] S
  let _ : Algebra S C := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  have : IsLocalization M C := IsLocalization.tensorRight (S := S) Rp p.primeCompl
  have hd : Disjoint (M : Set S) (q : Set S) :=
    ((Ideal.disjoint_map_primeCompl_iff_comap_le (f := algebraMap R S) (p := p) (I := q)).mpr
      le_rfl).symm
  obtain ⟨P, _, -, ⟨f⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime M C q hd
  have := isDomain_localization_atPrime_of_isIntegrallyClosed (R := Rp) P
  have := isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed (R := Rp) P
  exact ⟨f.toMulEquiv.isDomain _,
    IsIntegrallyClosed.of_equiv (R := Localization.AtPrime P) f.symm⟩

/-- For an ind-étale `R`-algebra `S` and a prime ideal `q` of `S` whose contraction `q.under R`
localizes to an integrally closed domain, `Localization.AtPrime q` is an integral domain, without
Noetherian assumptions. -/
theorem isDomain_localization_atPrime_of_localization_under {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [IndEtale R S] (q : Ideal S) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under R))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under R))] :
    IsDomain (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime_of_under (R := R) q).1

/-- For an ind-étale `R`-algebra `S` and a prime ideal `q` of `S` whose contraction `q.under R`
localizes to an integrally closed domain, `Localization.AtPrime q` is integrally closed, without
Noetherian assumptions. -/
theorem isIntegrallyClosed_localization_atPrime_of_localization_under {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [IndEtale R S] (q : Ideal S) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under R))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under R))] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime_of_under (R := R) q).2

/-- An ind-étale integral domain over an integrally closed domain is integrally closed, without
Noetherian assumptions. -/
theorem isIntegrallyClosed {R S : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [IndEtale R S] [IsDomain S] :
    IsIntegrallyClosed S := by
  refine IsIntegrallyClosed.of_localization_maximal fun q _ hq ↦ ?_
  have := hq.isPrime
  exact isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed (R := R) q

end TauCeti.Algebra.IndEtale

namespace TauCeti.Henselization

section StalkNormality

variable {R : Type u} [CommRing R]

/-- At any prime ideal `q` of `algebra I` whose contraction `q.under R` localizes to an integrally
closed domain, `Localization.AtPrime q` is an integral domain, without Noetherian assumptions. -/
theorem isDomain_localization_atPrime_of_localization_under (I : Ideal R)
    (q : Ideal (algebra I)) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under R))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under R))] :
    IsDomain (Localization.AtPrime q) :=
  Algebra.IndEtale.isDomain_localization_atPrime_of_localization_under (R := R) q

/-- At any prime ideal `q` of `algebra I` whose contraction `q.under R` localizes to an integrally
closed domain, `Localization.AtPrime q` is integrally closed, without Noetherian assumptions. -/
theorem isIntegrallyClosed_localization_atPrime_of_localization_under (I : Ideal R)
    (q : Ideal (algebra I)) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under R))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under R))] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  Algebra.IndEtale.isIntegrallyClosed_localization_atPrime_of_localization_under (R := R) q

/-- If every prime localization of `R` is an integrally closed domain, then every prime
localization of the pair henselization `algebra I` is an integrally closed domain (Stacks Tag
07QM). -/
theorem isDomain_and_isIntegrallyClosed_localization_atPrime
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (I : Ideal R) (q : Ideal (algebra I)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  obtain ⟨hDom, hIC⟩ := hR (q.under R)
  exact ⟨isDomain_localization_atPrime_of_localization_under I q,
    isIntegrallyClosed_localization_atPrime_of_localization_under I q⟩

/-- Domain projection of `isDomain_and_isIntegrallyClosed_localization_atPrime`. -/
theorem isDomain_localization_atPrime
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (I : Ideal R) (q : Ideal (algebra I)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime hR I q).1

/-- Integral-closedness projection of `isDomain_and_isIntegrallyClosed_localization_atPrime`. -/
theorem isIntegrallyClosed_localization_atPrime
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (I : Ideal R) (q : Ideal (algebra I)) [q.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime hR I q).2

/-- When `I` lies in the Jacobson radical of `R`, every prime localization of `algebra I` is an
integrally closed domain if and only if every prime localization of `R` is an integrally closed
domain. -/
theorem forall_isDomain_and_isIntegrallyClosed_localization_iff_of_le_jacobson
    {I : Ideal R} (hI : I ≤ (⊥ : Ideal R).jacobson) :
    (∀ (q : Ideal (algebra I)) [q.IsPrime],
        IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)) ↔
      (∀ (p : Ideal R) [p.IsPrime],
        IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) := by
  refine ⟨fun hAlg p _ ↦ ?_,
    fun hR q _ ↦ isDomain_and_isIntegrallyClosed_localization_atPrime hR I q⟩
  have : Module.FaithfullyFlat R (algebra I) := faithfullyFlat_of_le_jacobson I hI
  obtain ⟨q, hqPrime, hqOver⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := algebra I) p
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  obtain ⟨hDomQ, hICQ⟩ := hAlg q
  have : Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨IsDomain.of_faithfulSMul (Localization.AtPrime p) (Localization.AtPrime q),
    TauCeti.IsIntegrallyClosed.of_faithfullyFlat (Localization.AtPrime p) (Localization.AtPrime q)⟩

end StalkNormality

section LocalNormalityAndDVR

/-- A local ring `R` has an integrally closed domain as its local henselization
`algebra (IsLocalRing.maximalIdeal R)` if and only if `R` itself is an integrally closed domain,
without Noetherian assumptions (Stacks Tag 06LQ). -/
theorem isDomain_and_isIntegrallyClosed_maximalIdeal_iff (R : Type u) [CommRing R]
    [IsLocalRing R] :
    (IsDomain (algebra (IsLocalRing.maximalIdeal R)) ∧
        IsIntegrallyClosed (algebra (IsLocalRing.maximalIdeal R))) ↔
      (IsDomain R ∧ IsIntegrallyClosed R) := by
  let m := IsLocalRing.maximalIdeal R
  let H := algebra m
  constructor
  · rintro ⟨hDomH, hICH⟩
    have : Module.FaithfullyFlat R H := Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact ⟨IsDomain.of_faithfulSMul R H, TauCeti.IsIntegrallyClosed.of_faithfullyFlat R H⟩
  · rintro ⟨hDomR, hICR⟩
    let mH := IsLocalRing.maximalIdeal H
    let eH : H ≃ₐ[H] Localization.AtPrime mH :=
      IsLocalization.atUnits H mH.primeCompl fun x hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx
    have hDomHm : IsDomain (Localization.AtPrime mH) :=
      Algebra.IndEtale.isDomain_localization_atPrime_of_isIntegrallyClosed (R := R) mH
    have hICHm : IsIntegrallyClosed (Localization.AtPrime mH) :=
      Algebra.IndEtale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed (R := R) mH
    exact ⟨eH.toRingEquiv.toMulEquiv.isDomain _,
      IsIntegrallyClosed.of_equiv eH.symm.toRingEquiv⟩

/-- The local henselization of an integrally closed local domain is an integral domain. -/
instance isDomain_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsIntegrallyClosed R] : IsDomain (algebra (IsLocalRing.maximalIdeal R)) :=
  ((isDomain_and_isIntegrallyClosed_maximalIdeal_iff R).mpr ⟨‹_›, ‹_›⟩).1

/-- The local henselization of an integrally closed local domain is integrally closed. -/
instance isIntegrallyClosed_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsIntegrallyClosed R] : IsIntegrallyClosed (algebra (IsLocalRing.maximalIdeal R)) :=
  ((isDomain_and_isIntegrallyClosed_maximalIdeal_iff R).mpr ⟨‹_›, ‹_›⟩).2

/-- The local henselization of a discrete valuation ring is a discrete valuation ring (Stacks Tag
0AP3, ordinary henselization). -/
instance isDiscreteValuationRing_maximalIdeal (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    IsDiscreteValuationRing (algebra (IsLocalRing.maximalIdeal R)) :=
  TauCeti.IsDiscreteValuationRing.of_flat_of_map_maximalIdeal_eq
    (maximalIdeal_eq_extended (IsLocalRing.maximalIdeal R)).symm

/-- A local ring `R` is an integral domain and discrete valuation ring if and only if its local
henselization `algebra (IsLocalRing.maximalIdeal R)` is an integral domain and discrete valuation
ring (Stacks Tag 0AP3). -/
theorem isDomain_and_isDiscreteValuationRing_maximalIdeal_iff (R : Type u) [CommRing R]
    [IsLocalRing R] :
    (∃ hD : IsDomain (algebra (IsLocalRing.maximalIdeal R)),
        @IsDiscreteValuationRing (algebra (IsLocalRing.maximalIdeal R)) _ hD) ↔
      (∃ hD : IsDomain R, @IsDiscreteValuationRing R _ hD) := by
  let m := IsLocalRing.maximalIdeal R
  let H := algebra m
  constructor
  · rintro ⟨hDomH, hDVRH⟩
    have : IsDomain H := hDomH
    have : IsDiscreteValuationRing H := hDVRH
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible H
    have hRegH : IsRegularLocalRing H :=
      TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
        (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero) hϖ.maximalIdeal_eq
    have hRegR : IsRegularLocalRing R := (isRegularLocalRing_iff R).mp hRegH
    have hdimH : ringKrullDim H = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one H
    have hdimEq : ringKrullDim H = ringKrullDim R :=
      TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq
        (maximalIdeal_eq_extended m).symm
    exact ⟨inferInstance,
      TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
        (hdimEq.symm.trans hdimH)⟩
  · rintro ⟨hDomR, hDVRR⟩
    exact ⟨inferInstance, inferInstance⟩

/-- Over a discrete valuation ring `R`, an element `π : R` is irreducible (a uniformizer) if and
only if its canonical image in the local henselization `algebra (IsLocalRing.maximalIdeal R)` is
irreducible. -/
@[simp]
theorem irreducible_algebraMap_maximalIdeal_iff {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (π : R) :
    Irreducible (algebraMap R (algebra (IsLocalRing.maximalIdeal R)) π) ↔ Irreducible π := by
  let m := IsLocalRing.maximalIdeal R
  let H := algebra m
  have hmap : m.map (algebraMap R H) = IsLocalRing.maximalIdeal H :=
    (maximalIdeal_eq_extended m).symm
  refine ⟨fun hπH ↦ ?_,
    TauCeti.IsDiscreteValuationRing.irreducible_algebraMap_of_map_maximalIdeal_eq hmap⟩
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer] at hπH ⊢
  have : Module.FaithfullyFlat R H := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hmapEq : m.map (algebraMap R H) = (Ideal.span {π}).map (algebraMap R H) := by
    rw [hmap, hπH, Ideal.map_span, Set.image_singleton]
  calc
    m = (m.map (algebraMap R H)).comap (algebraMap R H) :=
        (Ideal.comap_map_eq_self_of_faithfullyFlat m).symm
    _ = ((Ideal.span {π}).map (algebraMap R H)).comap (algebraMap R H) := by rw [hmapEq]
    _ = Ideal.span {π} := Ideal.comap_map_eq_self_of_faithfullyFlat (Ideal.span {π})

end LocalNormalityAndDVR

end TauCeti.Henselization
