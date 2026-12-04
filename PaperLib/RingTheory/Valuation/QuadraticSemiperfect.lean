module

public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.Defectless
public import PaperLib.RingTheory.Valuation.TameField

import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Sylow
import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.OstrowskiTame
import PaperLib.RingTheory.Valuation.Ramification.Basic
import PaperLib.RingTheory.Valuation.Ramification.Ostrowski
import PaperLib.RingTheory.Valuation.SemiperfectExtension

/-!
# Quadratic Semi-Perfect Extensions and Defectlessness Tower Lemmas

This module establishes foundational valuation-theoretic and group-theoretic results under
standard Lean axioms:

1. **Finite `p`-group and defectlessness tower lemmas**: Existence of a normal subgroup of index
   `p` in any finite `p`-group of order `p^(k+1)`, trivial ramification index of `p^k`-extensions
   over a `p`-divisible value group, and preservation/descent of defectlessness across finite
   extensions (including invariance under `K`-algebra isomorphisms).
2. **Semi-perfectness for adjoining `i = √(-1)` in mixed characteristic `(0, 2)`**:
   Over a rank-one non-discrete Henselian valued field `(K, A)` of mixed characteristic `(0, 2)`
   with `A / (2)` semi-perfect and `i ∉ K`, the quadratic extension `K(i)` admits a nonzero
   `ϖ₁ ∈ 𝔪_{A₁}` dividing `2` with `A₁ / (ϖ₁)` semi-perfect (proved via a two-step
   square-approximation iteration).

## Main results

* `PaperLib.ValuationSubring.exists_normal_subgroup_card_prime_pow`: every finite `p`-group of
  order `p^(k+1)` has a normal subgroup of order `p^k`.
* `PaperLib.ValuationSubring.extRamificationIndex_eq_one_of_prime_pow_of_isPDivisible`: any
  `p^k`-degree extension over a Henselian `p`-divisible valued field has ramification index `1`.
* `PaperLib.ValuationSubring.isDefectless_of_finite_extension`: finite extensions of defectless
  Henselian valued fields are defectless.
* `PaperLib.ValuationSubring.henselianDefect_eq_of_algEquiv`: Henselian defect is invariant under
  `K`-algebra isomorphisms.
* `PaperLib.ValuationSubring.not_isDefectless_of_henselianDefect_eq_one`: a defectless finite
  extension of a non-defectless Henselian valued field remains non-defectless.
* `PaperLib.ValuationSubring.exists_semiperfect_adjoin_sqrt_neg_one`: semi-perfectness lifting
  when adjoining `√(-1)` in mixed characteristic `(0, 2)`.

## References

* F.-V. Kuhlmann and A. Rzepka, *The valuation theory of deeply ramified fields and its connection
  with defect extensions*, Trans. Amer. Math. Soc. **376** (2023), no. 4, 2693–2738,
  DOI `10.1090/tran/8763`.
* M. Ketelsen, S. Ramello, and P. Szewczyk, *Definable Henselian valuations in positive residue
  characteristic*, J. Symbolic Logic (2024), Lemma 4.12, DOI `10.1017/jsl.2024.51`.
-/

public section

universe u

open ValuationSubring

namespace PaperLib.ValuationSubring

open Polynomial IsLocalRing
open scoped IntermediateField

section QuadraticSemiperfect

/-- Every finite `p`-group of cardinality `p^(k+1)` admits a normal subgroup of cardinality `p^k`.
-/
theorem exists_normal_subgroup_card_prime_pow {p : ℕ} [Fact p.Prime] :
    ∀ k : ℕ, ∀ {G : Type u} [Group G] [Finite G], Nat.card G = p ^ (k + 1) →
      ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p ^ k := by
  have hp : p.Prime := Fact.out
  intro k
  induction k with
  | zero =>
    intro G _ _ _
    exact ⟨⊥, inferInstance, by simp⟩
  | succ k ih =>
    intro G _ _ hcard
    have hP : IsPGroup p G := IsPGroup.of_card hcard
    have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp <| by
      rw [hcard]; exact one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)
    have hZnt : Nontrivial (Subgroup.center G) := hP.center_nontrivial
    obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center G)
    obtain ⟨r, hr⟩ := hP (z : G)
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hr)
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [pow_zero, orderOf_eq_one_iff] at hm
        exact absurd (Subtype.ext hm) hz1
      · exact hpos
    let g : G := (z : G) ^ (p ^ (m - 1))
    have hg_ord : orderOf g = p := by
      dsimp only [g]
      rw [orderOf_pow' _ (pow_ne_zero _ hp.ne_zero), hm,
        Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le m 1)),
        Nat.pow_div (Nat.sub_le m 1) hp.pos, Nat.sub_sub_self hm_pos, pow_one]
    have hg_mem_Z : g ∈ Subgroup.center G := Subgroup.pow_mem _ z.2 _
    let Z : Subgroup G := Subgroup.zpowers g
    have hZ_le : Z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hg_mem_Z
    have hZ_norm : Z.Normal := Subgroup.normal_of_le_center hZ_le
    have hZ_card : Nat.card Z = p := by rw [Nat.card_zpowers, hg_ord]
    have hQ_card : Nat.card (G ⧸ Z) = p ^ (k + 1) := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hcard, hZ_card, pow_succ] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp.pos hmul.symm
    obtain ⟨H', hH'_norm, hH'_card⟩ := ih hQ_card
    let H : Subgroup G := H'.comap (QuotientGroup.mk' Z)
    have hH_norm : H.Normal := Subgroup.Normal.comap hH'_norm (QuotientGroup.mk' Z)
    have hH_card : Nat.card H = p ^ (k + 1) := by
      have hidx : H.index = H'.index :=
        Subgroup.index_comap_of_surjective H' (QuotientGroup.mk'_surjective Z)
      have hmulH := Subgroup.card_mul_index H
      have hmulH' := Subgroup.card_mul_index H'
      rw [hQ_card, hH'_card, pow_succ] at hmulH'
      have hH'_idx : H'.index = p :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) (by simpa [mul_comm] using hmulH')
      rw [hcard, hidx, hH'_idx, pow_succ] at hmulH
      exact Nat.eq_of_mul_eq_mul_right hp.pos hmulH
    exact ⟨H, hH_norm, hH_card⟩

/-- Any finite extension of degree `p ^ k` over a Henselian valued field with `p`-divisible value
group has ramification index `1`. -/
theorem extRamificationIndex_eq_one_of_prime_pow_of_isPDivisible {p : ℕ} [Fact p.Prime]
    {K L : Type u} [_root_.Field K] [_root_.Field L] [Algebra K L] [FiniteDimensional K L]
    (A : ValuationSubring K) [HenselianLocalRing A] (hpdiv : A.IsPDivisibleValueGroup p)
    {k : ℕ} (hdim : Module.finrank K L = p ^ k) :
    extRamificationIndex (A.comap_algebraicExtension (L := L)) = 1 := by
  have hp : p.Prime := Fact.out
  let B := A.algebraicExtension L
  let hAB := A.comap_algebraicExtension (L := L)
  have he_dvd : extRamificationIndex hAB ∣ p ^ k := by
    have hmul := finrank_eq_henselianDefect_mul hAB
    rw [hdim] at hmul
    exact ⟨henselianDefect hAB * inertiaDegree hAB, by linarith⟩
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp he_dvd
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simpa using hm
  · exfalso
    let H := (mapValueGroupUnits hAB).range
    let Q := B.ValueGroupˣ ⧸ H
    have _ : Finite Q := finite_valueGroup_quotient hAB
    let _ : Fintype Q := Fintype.ofFinite Q
    have hcardQ : Fintype.card Q = p ^ m := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ← extRamificationIndex_def hAB, hm]
    have hp_dvd_Q : p ∣ Fintype.card Q := by rw [hcardQ]; exact dvd_pow_self p hm_pos.ne'
    obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_Q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hgp_mem : g ^ p ∈ H := by
      have h1 : (QuotientGroup.mk (s := H) g) ^ p = 1 := by rw [← hq_ord, pow_orderOf_eq_one]
      rw [← QuotientGroup.mk_pow] at h1
      exact (QuotientGroup.eq_one_iff (g ^ p)).mp h1
    obtain ⟨a, ha⟩ := hgp_mem
    obtain ⟨u, hu⟩ := hpdiv a
    have heq_pow : (mapValueGroupUnits hAB u) ^ p = g ^ p := by rw [← map_pow, hu, ha]
    have heq : mapValueGroupUnits hAB u = g := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_left' hp.ne_zero hlt).ne heq_pow
      · exact (pow_lt_pow_left' hp.ne_zero hgt).ne' heq_pow
    have hq1 : QuotientGroup.mk (s := H) g = 1 :=
      (QuotientGroup.eq_one_iff g).mpr ⟨u, heq⟩
    rw [hq1, orderOf_one] at hq_ord
    exact hp.ne_one hq_ord.symm

/-- Every finite extension of a defectless Henselian valued field is defectless. -/
theorem isDefectless_of_finite_extension {K L : Type u} [_root_.Field K] [_root_.Field L]
    [Algebra K L] [FiniteDimensional K L] (A : ValuationSubring K) [HenselianLocalRing A]
    (hDef : A.IsDefectless) : (A.algebraicExtension L).IsDefectless := by
  let B := A.algebraicExtension L
  have hAB : B.comap (algebraMap K L) = A := A.comap_algebraicExtension (L := L)
  rw [isDefectless_iff_henselianDefect_eq_one]
  intro M _ _ _
  let _ : Algebra K M := Algebra.compHom M (algebraMap K L)
  have _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional K M := Module.Finite.trans L M
  have hC_eq : B.algebraicExtension M = A.algebraicExtension M :=
    algebraicExtension_algebraicExtension A
  have h1 : henselianDefect (A.comap_algebraicExtension (L := M)) = 1 :=
    (isDefectless_iff_henselianDefect_eq_one A).mp hDef M
  have hAC : (B.algebraicExtension M).comap (algebraMap K M) = A := by
    rw [hC_eq]; exact A.comap_algebraicExtension (L := M)
  have htow := henselianDefect_tower hAB (B.comap_algebraicExtension (L := M)) hAC
  have hAC1 : henselianDefect hAC = 1 := by
    have haux : ∀ {C₁ C₂ : ValuationSubring M} (h : C₁ = C₂)
        (h₁ : C₁.comap (algebraMap K M) = A) (h₂ : C₂.comap (algebraMap K M) = A),
        henselianDefect h₁ = henselianDefect h₂ := fun {C₁ C₂} h h₁ h₂ ↦ by subst h; rfl
    exact (haux hC_eq hAC (A.comap_algebraicExtension (L := M))).trans h1
  rw [hAC1] at htow
  exact (mul_eq_one.mp htow.symm).2

/-- The Henselian defect of a finite extension is invariant under `K`-algebra isomorphisms. -/
theorem henselianDefect_eq_of_algEquiv {K L M : Type u} [_root_.Field K] [_root_.Field L]
    [_root_.Field M] [Algebra K L] [Algebra K M] [FiniteDimensional K L] [FiniteDimensional K M]
    (A : ValuationSubring K) [HenselianLocalRing A] (e : L ≃ₐ[K] M) :
    henselianDefect (A.comap_algebraicExtension (L := L)) =
      henselianDefect (A.comap_algebraicExtension (L := M)) := by
  let B := A.algebraicExtension L
  let C := A.algebraicExtension M
  have hBC : C.comap e.toRingHom = B := by
    apply (A.eq_algebraicExtension_iff).mpr
    ext k; rw [mem_comap, mem_comap]
    change e (algebraMap K L k) ∈ C ↔ k ∈ A
    rw [e.commutes, ← mem_comap (f := algebraMap K M), A.comap_algebraicExtension (L := M)]
  have hmulL := finrank_eq_henselianDefect_mul (A.comap_algebraicExtension (L := L))
  have hmulM := finrank_eq_henselianDefect_mul (A.comap_algebraicExtension (L := M))
  have hfin : Module.finrank K L = Module.finrank K M := e.toLinearEquiv.finrank_eq
  have he_eq : extRamificationIndex (A.comap_algebraicExtension (L := L)) =
      extRamificationIndex (A.comap_algebraicExtension (L := M)) :=
    extRamificationIndex_eq_of_algEquiv (A.comap_algebraicExtension (L := L))
      (A.comap_algebraicExtension (L := M)) e hBC
  have hf_eq : inertiaDegree (A.comap_algebraicExtension (L := L)) =
      inertiaDegree (A.comap_algebraicExtension (L := M)) :=
    inertiaDegree_eq_of_algEquiv (A.comap_algebraicExtension (L := L))
      (A.comap_algebraicExtension (L := M)) e hBC
  rw [hfin, he_eq, hf_eq] at hmulL
  have hpos : 0 < extRamificationIndex (A.comap_algebraicExtension (L := M)) *
      inertiaDegree (A.comap_algebraicExtension (L := M)) :=
    Nat.mul_pos (extRamificationIndex_pos _) (inertiaDegree_pos _)
  rw [mul_assoc] at hmulL hmulM
  exact Nat.eq_of_mul_eq_mul_right hpos (hmulL.symm.trans hmulM)

/-- If `(K, A)` is Henselian and not defectless, then any finite extension `L / K` with trivial
Henselian defect remains not defectless. -/
theorem not_isDefectless_of_henselianDefect_eq_one {K L : Type u} [_root_.Field K]
    [_root_.Field L] [Algebra K L] [FiniteDimensional K L] (A : ValuationSubring K)
    [HenselianLocalRing A] (hNotDef : ¬ A.IsDefectless)
    (hd1 : henselianDefect (A.comap_algebraicExtension (L := L)) = 1) :
    ¬ (A.algebraicExtension L).IsDefectless := by
  intro hLDef
  apply hNotDef
  rw [isDefectless_iff_henselianDefect_eq_one]
  intro M _ _ _
  let Ω := AlgebraicClosure M
  have _ : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.of_finite K M
  have _ : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K M Ω
  let φ : L →ₐ[K] Ω := IsAlgClosed.lift
  let L' : IntermediateField K Ω := φ.fieldRange
  let M' : IntermediateField K Ω := (IsScalarTower.toAlgHom K M Ω).fieldRange
  let N : IntermediateField K Ω := L' ⊔ M'
  have _ : FiniteDimensional K L' := Module.Finite.of_surjective φ.rangeRestrict.toLinearMap
    φ.rangeRestrict_surjective
  have _ : FiniteDimensional K M' := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom K M Ω).rangeRestrict.toLinearMap
    (IsScalarTower.toAlgHom K M Ω).rangeRestrict_surjective
  have _ : FiniteDimensional K N := IntermediateField.finiteDimensional_sup L' M'
  let _ : Algebra L' N := (IntermediateField.inclusion (le_sup_left : L' ≤ N)).toAlgebra
  have _ : IsScalarTower K L' N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional L' N := Module.Finite.right K L' N
  let _ : Algebra M' N := (IntermediateField.inclusion (le_sup_right : M' ≤ N)).toAlgebra
  have _ : IsScalarTower K M' N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional M' N := Module.Finite.right K M' N
  let eL : L ≃ₐ[K] L' := AlgEquiv.ofBijective φ.rangeRestrict
    ⟨fun x y h ↦ φ.injective (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let eM : M ≃ₐ[K] M' := AlgEquiv.ofBijective (IsScalarTower.toAlgHom K M Ω).rangeRestrict
    ⟨fun x y h ↦ (IsScalarTower.toAlgHom K M Ω).injective (congrArg Subtype.val h),
      (IsScalarTower.toAlgHom K M Ω).rangeRestrict_surjective⟩
  have haux : ∀ {T : Type u} [_root_.Field T] [Algebra K T] [FiniteDimensional K T]
      {C₁ C₂ : ValuationSubring T} (h : C₁ = C₂)
      (h₁ : C₁.comap (algebraMap K T) = A) (h₂ : C₂.comap (algebraMap K T) = A),
      henselianDefect h₁ = henselianDefect h₂ :=
    fun {_} _ _ _ {C₁ C₂} h h₁ h₂ ↦ by subst h; rfl
  have hL'_def : (A.algebraicExtension L').IsDefectless := by
    rw [isDefectless_iff_henselianDefect_eq_one]
    intro E _ _ _
    let _ : Algebra K E := Algebra.compHom E (algebraMap K L')
    have _ : IsScalarTower K L' E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : FiniteDimensional K E := Module.Finite.trans L' E
    let _ : Algebra L E := Algebra.compHom E eL.toRingHom
    have _ : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun k ↦ by
      change (algebraMap L' E (algebraMap K L' k)) = algebraMap L' E (eL (algebraMap K L k))
      rw [eL.commutes]
    have _ : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite K L E
    have h1 := (isDefectless_iff_henselianDefect_eq_one (A.algebraicExtension L)).mp hLDef E
    have hL_eq : (A.algebraicExtension L).algebraicExtension E = A.algebraicExtension E :=
      algebraicExtension_algebraicExtension A
    have hL'_eq : (A.algebraicExtension L').algebraicExtension E = A.algebraicExtension E :=
      algebraicExtension_algebraicExtension A
    have hL'd : henselianDefect (A.comap_algebraicExtension (L := L')) = 1 :=
      (henselianDefect_eq_of_algEquiv A eL).symm.trans hd1
    have hAC1 : ((A.algebraicExtension L).algebraicExtension E).comap (algebraMap K E) = A := by
      rw [hL_eq]; exact A.comap_algebraicExtension
    have hAC2 : ((A.algebraicExtension L').algebraicExtension E).comap (algebraMap K E) = A := by
      rw [hL'_eq]; exact A.comap_algebraicExtension
    have hAE := henselianDefect_tower (A.comap_algebraicExtension (L := L))
      ((A.algebraicExtension L).comap_algebraicExtension (L := E)) hAC1
    have hAE' := henselianDefect_tower (A.comap_algebraicExtension (L := L'))
      ((A.algebraicExtension L').comap_algebraicExtension (L := E)) hAC2
    have heq := haux (hL_eq.trans hL'_eq.symm) hAC1 hAC2
    rw [hd1, h1, mul_one] at hAE
    rw [hL'd, one_mul] at hAE'
    exact hAE'.symm.trans (heq.symm.trans hAE)
  have hN_d : henselianDefect (A.comap_algebraicExtension (L := N)) = 1 := by
    have hL'd : henselianDefect (A.comap_algebraicExtension (L := L')) = 1 :=
      (henselianDefect_eq_of_algEquiv A eL).symm.trans hd1
    have hNL' : henselianDefect ((A.algebraicExtension L').comap_algebraicExtension (L := N)) = 1 :=
      (isDefectless_iff_henselianDefect_eq_one _).mp hL'_def N
    have hL'_eq : (A.algebraicExtension L').algebraicExtension N = A.algebraicExtension N :=
      algebraicExtension_algebraicExtension A
    have hAC : ((A.algebraicExtension L').algebraicExtension N).comap (algebraMap K N) = A := by
      rw [hL'_eq]; exact A.comap_algebraicExtension
    have htow := henselianDefect_tower (A.comap_algebraicExtension (L := L'))
      ((A.algebraicExtension L').comap_algebraicExtension (L := N)) hAC
    rw [hL'd, hNL', mul_one] at htow
    exact (haux hL'_eq.symm (A.comap_algebraicExtension (L := N)) hAC).trans htow
  have hM'_d : henselianDefect (A.comap_algebraicExtension (L := M')) = 1 := by
    have hM'_eq : (A.algebraicExtension M').algebraicExtension N = A.algebraicExtension N :=
      algebraicExtension_algebraicExtension A
    have hAC : ((A.algebraicExtension M').algebraicExtension N).comap (algebraMap K N) = A := by
      rw [hM'_eq]; exact A.comap_algebraicExtension
    have htow := henselianDefect_tower (A.comap_algebraicExtension (L := M'))
      ((A.algebraicExtension M').comap_algebraicExtension (L := N)) hAC
    have h1 := (haux hM'_eq hAC (A.comap_algebraicExtension (L := N))).trans hN_d
    rw [h1] at htow
    exact (mul_eq_one.mp htow.symm).1
  exact (henselianDefect_eq_of_algEquiv A eM).trans hM'_d

/-- Over a rank-one non-discrete Henselian valued field `(K, A)` of mixed characteristic `(0, 2)`
with `A / (2)` semi-perfect and `i ∉ K`, the quadratic extension `K₁ = K(i)` admits a nonzero
`ϖ₁ ∈ 𝔪_{A₁}` dividing `2` such that `A₁ / (ϖ₁)` is semi-perfect. -/
theorem exists_semiperfect_adjoin_sqrt_neg_one {K K₁ : Type u} [_root_.Field K]
    [_root_.Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    (A : ValuationSubring K) [HenselianLocalRing A] [CharZero K] [CharP (ResidueField A) 2]
    (hRank : A.HasRankOne) (hnd : A.IsNonDiscrete)
    (hSemi : ∀ a : A, ∃ b : A, (2 : A) ∣ a - b ^ 2)
    (hNoI : ∀ x : K, x ^ 2 ≠ -1) (i : K₁) (hi2 : i ^ 2 = -1)
    (hdim : Module.finrank K K₁ = 2) :
    let A₁ := A.algebraicExtension K₁
    ∃ ϖ₁ : A₁, (ϖ₁ : K₁) ≠ 0 ∧ ϖ₁ ∈ maximalIdeal A₁ ∧ ϖ₁ ∣ (2 : A₁) ∧
      ∀ z : A₁, ∃ r : A₁, ϖ₁ ∣ z - r ^ 2 := by
  intro A₁
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have _ : Fact (Nat.Prime 2) := ⟨hp2⟩
  have h20 : ((2 : A) : K) ≠ 0 := by norm_num
  have h2m : (2 : A) ∈ maximalIdeal A :=
    (residue_eq_zero_iff (2 : A)).mp (by rw [map_ofNat]; exact CharP.cast_eq_zero _ 2)
  have hpdiv : A.IsPDivisibleValueGroup 2 :=
    isPDivisibleValueGroup_of_semiperfect A hRank hnd (2 : A) h20 h2m hSemi
  let g2 : A.ValueGroupˣ := Units.mk0 (A.valuation (2 : K)) (A.valuation.ne_zero_iff.mpr h20)
  obtain ⟨gs, hgs_pow⟩ := hpdiv g2
  obtain ⟨t, ht⟩ := A.valuation_surjective (gs : A.ValueGroup)
  have ht0 : t ≠ 0 := by intro h0; rw [h0, map_zero] at ht; exact gs.ne_zero ht.symm
  have ht2_val : A.valuation (t ^ 2) = A.valuation (2 : K) := by
    rw [map_pow, ht, ← Units.val_pow_eq_pow_val, hgs_pow]; rfl
  have h2_div_t2_val : A.valuation ((2 : K) / t ^ 2) = 1 := by
    rw [map_div₀, ht2_val, div_self (A.valuation.ne_zero_iff.mpr (by norm_num : (2 : K) ≠ 0))]
  let u0 : A := ⟨(2 : K) / t ^ 2, (A.valuation_le_one_iff _).mp h2_div_t2_val.le⟩
  obtain ⟨u, w0, hw0⟩ := hSemi u0
  have hu_val : A.valuation (u : K) = 1 := by
    have hdiff : (2 : K) / t ^ 2 - (u : K) ^ 2 = 2 * (w0 : K) := congrArg Subtype.val hw0
    have hlt : A.valuation ((2 : K) / t ^ 2 - (u : K) ^ 2) < A.valuation ((2 : K) / t ^ 2) := by
      rw [hdiff, map_mul, h2_div_t2_val]
      have h2lt : A.valuation (2 : K) < 1 := (A.valuation_lt_one_iff (2 : A)).mp h2m
      have hw_le : A.valuation (w0 : K) ≤ 1 := (A.valuation_le_one_iff _).mpr w0.2
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hw_le) (by simpa using h2lt)
    have hu2 : A.valuation ((u : K) ^ 2) = 1 := by
      have heq : (u : K) ^ 2 = (2 : K) / t ^ 2 - ((2 : K) / t ^ 2 - (u : K) ^ 2) := by ring
      rw [heq, A.valuation.map_sub_eq_of_lt_left hlt, h2_div_t2_val]
    rw [map_pow] at hu2
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (by simpa using hu2)
  let s : K := t * (u : K)
  have hs0 : s ≠ 0 :=
    mul_ne_zero ht0 (fun h0 ↦ by rw [h0, map_zero] at hu_val; exact zero_ne_one hu_val)
  have hs_val : A.valuation s = (gs : A.ValueGroup) := by
    dsimp only [s]; rw [map_mul, ht, hu_val, mul_one]
  have hs2_val : A.valuation (s ^ 2) = A.valuation (2 : K) := by
    rw [map_pow, hs_val, ← Units.val_pow_eq_pow_val, hgs_pow]; rfl
  have hs_lt1 : A.valuation s < 1 := by
    by_contra hge; push Not at hge
    have h2lt : A.valuation (2 : K) < 1 := (A.valuation_lt_one_iff (2 : A)).mp h2m
    exact not_lt_of_ge (by simpa [← hs2_val, map_pow] using pow_le_pow_left₀ zero_le hge 2) h2lt
  have hsA : s ∈ A := (A.valuation_le_one_iff _).mp hs_lt1.le
  have h2le_sA : A.valuation (2 : K) ≤ A.valuation s := by
    rw [← hs2_val, map_pow, pow_two]
    simpa using mul_le_mul' (le_refl (A.valuation s)) hs_lt1.le
  have hs2_sub_2 : A.valuation (2 - s ^ 2) ≤ A.valuation (2 : K) ^ 2 := by
    have hdiff : (2 : K) / t ^ 2 - (u : K) ^ 2 = 2 * (w0 : K) := congrArg Subtype.val hw0
    have heq : (2 : K) - s ^ 2 = 2 * t ^ 2 * (w0 : K) := by
      dsimp only [s]; rw [mul_pow]; field_simp [ht0] at hdiff; linear_combination hdiff
    rw [heq, map_mul, map_mul, ht2_val, ← pow_two]
    have hw_le : A.valuation (w0 : K) ≤ 1 := (A.valuation_le_one_iff _).mpr w0.2
    simpa using mul_le_mul' (le_refl (A.valuation (2 : K) ^ 2)) hw_le
  have hSemi_2s : ∀ a : K, a ∈ A → ∃ r : K, r ∈ A ∧
      A.valuation (a - r ^ 2) ≤ A.valuation (2 : K) * A.valuation s := fun a ha ↦ by
    obtain ⟨b₀, c, hc⟩ := hSemi ⟨a, ha⟩
    obtain ⟨b₁, d, hd⟩ := hSemi c
    have hcK : a - (b₀ : K) ^ 2 = 2 * (c : K) := congrArg Subtype.val hc
    have hdK : (c : K) - (b₁ : K) ^ 2 = 2 * (d : K) := congrArg Subtype.val hd
    let r : K := (b₀ : K) + s * (b₁ : K)
    refine ⟨r, A.toSubring.add_mem b₀.2 (A.toSubring.mul_mem hsA b₁.2), ?_⟩
    have hdiff : a - r ^ 2 =
        (2 - s ^ 2) * (b₁ : K) ^ 2 - 2 * s * (b₀ : K) * (b₁ : K) + 4 * (d : K) := by
      dsimp only [r]; linear_combination hcK + 2 * hdK
    rw [hdiff]
    refine le_trans (A.valuation.map_add _ _) (max_le
      (le_trans (A.valuation.map_sub _ _) (max_le ?_ ?_)) ?_)
    · rw [map_mul, map_pow]
      have hb₁_le : A.valuation (b₁ : K) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ zero_le ((A.valuation_le_one_iff _).mpr b₁.2) 2
      calc A.valuation (2 - s ^ 2) * A.valuation (b₁ : K) ^ 2
          ≤ A.valuation (2 : K) ^ 2 * 1 := mul_le_mul' hs2_sub_2 hb₁_le
        _ = A.valuation (2 : K) * A.valuation (2 : K) := by rw [mul_one, pow_two]
        _ ≤ A.valuation (2 : K) * A.valuation s := mul_le_mul' le_rfl h2le_sA
    · rw [map_mul, map_mul, map_mul]
      have hb₀_le : A.valuation (b₀ : K) ≤ 1 := (A.valuation_le_one_iff _).mpr b₀.2
      have hb₁_le : A.valuation (b₁ : K) ≤ 1 := (A.valuation_le_one_iff _).mpr b₁.2
      calc A.valuation (2 : K) * A.valuation s * A.valuation (b₀ : K) * A.valuation (b₁ : K)
          ≤ A.valuation (2 : K) * A.valuation s * 1 * 1 :=
            mul_le_mul' (mul_le_mul' le_rfl hb₀_le) hb₁_le
        _ = A.valuation (2 : K) * A.valuation s := by rw [mul_one, mul_one]
    · have h4 : (4 : K) = 2 * 2 := by norm_num
      rw [h4, map_mul, map_mul]
      have hd_le : A.valuation (d : K) ≤ 1 := (A.valuation_le_one_iff _).mpr d.2
      calc A.valuation (2 : K) * A.valuation (2 : K) * A.valuation (d : K)
          ≤ A.valuation (2 : K) * A.valuation s * 1 :=
            mul_le_mul' (mul_le_mul' le_rfl h2le_sA) hd_le
        _ = A.valuation (2 : K) * A.valuation s := mul_one _
  have h1i2 : (1 + i) ^ 2 = 2 * i := by linear_combination hi2
  have hi_notK : ∀ k : K, i ≠ algebraMap K K₁ k := fun k hk ↦
    hNoI k ((algebraMap K K₁).injective (by rw [map_pow, map_neg, map_one, ← hk, hi2]))
  have hli1i : LinearIndependent K (![(1 : K₁), i]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : algebraMap K K₁ (g 0) + algebraMap K K₁ (g 1) * i = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1' : algebraMap K K₁ (g 1) ≠ 0 := (_root_.map_ne_zero (algebraMap K K₁)).mpr h1
      apply hi_notK (-g 0 / g 1)
      rw [map_div₀, map_neg]
      apply mul_left_cancel₀ h1'
      rw [mul_div_cancel₀ _ h1']
      linear_combination hsum
    have hg0 : g 0 = 0 := by
      rw [hg1, map_zero, zero_mul, add_zero] at hsum
      exact (algebraMap K K₁).injective (hsum.trans (map_zero _).symm)
    intro j; fin_cases j <;> assumption
  let b1i : Module.Basis (Fin 2) K K₁ :=
    basisOfLinearIndependentOfCardEqFinrank hli1i (by simp [hdim])
  have hK₁_decomp : ∀ x : K₁, ∃ a b : K, x = algebraMap K K₁ a + algebraMap K K₁ b * i := fun x ↦ by
    refine ⟨b1i.repr x 0, b1i.repr x 1, ?_⟩
    conv_lhs => rw [← b1i.sum_repr x]
    simp [Fin.sum_univ_two, b1i, Algebra.smul_def]
  have hK₁_uniq : ∀ a₁ b₁ a₂ b₂ : K,
      algebraMap K K₁ a₁ + algebraMap K K₁ b₁ * i =
        algebraMap K K₁ a₂ + algebraMap K K₁ b₂ * i → a₁ = a₂ ∧ b₁ = b₂ := fun a₁ b₁ a₂ b₂ h ↦ by
    have h0 : (a₁ - a₂) • (1 : K₁) + (b₁ - b₂) • i = 0 := by
      simp only [Algebra.smul_def, map_sub, mul_one]; linear_combination h
    have hli := Fintype.linearIndependent_iff.mp hli1i ![a₁ - a₂, b₁ - b₂]
      (by simpa [Fin.sum_univ_two] using h0)
    exact ⟨sub_eq_zero.mp (hli 0), sub_eq_zero.mp (hli 1)⟩
  let sA : A := ⟨s, hsA⟩
  let ϖ₁ : A₁ := algebraMap A A₁ sA
  have hϖ₁_val : (ϖ₁ : K₁) = algebraMap K K₁ s := coe_algebraMap_of_hasExtension sA
  have hϖ₁0 : (ϖ₁ : K₁) ≠ 0 := by
    rw [hϖ₁_val]; exact (_root_.map_ne_zero (algebraMap K K₁)).mpr hs0
  have hϖ₁m : ϖ₁ ∈ maximalIdeal A₁ := by
    apply (A₁.valuation_lt_one_iff ϖ₁).mpr
    rw [hϖ₁_val, ← ValueGroup.map_valuation A A₁, ← map_one (ValueGroup.map A A₁)]
    exact ValueGroup.map_strictMono A A₁ hs_lt1
  have hϖ₁_dvd2 : ϖ₁ ∣ (2 : A₁) := by
    have hs_dvd2 : sA ∣ (2 : A) := by
      have hdiv_le : A.valuation ((2 : K) / s) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hs0))).mpr h2le_sA
      refine ⟨⟨(2 : K) / s, (A.valuation_le_one_iff _).mp hdiv_le⟩, Subtype.ext ?_⟩
      change (2 : K) = s * ((2 : K) / s); rw [mul_div_cancel₀ _ hs0]
    obtain ⟨q, hq⟩ := hs_dvd2
    refine ⟨algebraMap A A₁ q, ?_⟩
    have := congrArg (algebraMap A A₁) hq
    simpa [ϖ₁, map_ofNat, map_mul] using this
  have hval_i : A₁.valuation i = 1 := by
    have h1 : A₁.valuation (i ^ 2) = 1 := by rw [hi2, A₁.valuation.map_neg, map_one]
    rw [map_pow] at h1
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (by simpa using h1)
  have hval_sK₁ : A₁.valuation (algebraMap K K₁ s) ^ 2 = A₁.valuation (2 : K₁) := by
    rw [← map_pow, ← map_pow, ← ValueGroup.map_valuation A A₁, hs2_val,
      ValueGroup.map_valuation A A₁, map_ofNat]
  have hval_1i : A₁.valuation (1 + i) = A₁.valuation (algebraMap K K₁ s) := by
    have h1 : A₁.valuation ((1 + i) ^ 2) = A₁.valuation (algebraMap K K₁ s) ^ 2 := by
      rw [h1i2, map_mul, hval_i, mul_one, hval_sK₁]
    rw [map_pow] at h1
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp h1
  have hval_s_lt1 : A₁.valuation (algebraMap K K₁ s) < 1 := by
    rw [← hϖ₁_val]; exact (A₁.valuation_lt_one_iff ϖ₁).mp hϖ₁m
  have hval_s_pos : 0 < A₁.valuation (algebraMap K K₁ s) :=
    zero_lt_iff.mpr (A₁.valuation.ne_zero_iff.mpr ((_root_.map_ne_zero (algebraMap K K₁)).mpr hs0))
  have hAB : A₁.comap (algebraMap K K₁) = A := A.comap_algebraicExtension (L := K₁)
  have hrepr : ∀ u v : K, b1i.repr (algebraMap K K₁ u + algebraMap K K₁ v * i) 0 = u ∧
      b1i.repr (algebraMap K K₁ u + algebraMap K K₁ v * i) 1 = v := fun u v ↦
    hK₁_uniq _ _ u v (by
      simpa [Fin.sum_univ_two, b1i, Algebra.smul_def] using
        b1i.sum_repr (algebraMap K K₁ u + algebraMap K K₁ v * i))
  have hrepr_sub : ∀ u v : K, b1i.repr (algebraMap K K₁ u - algebraMap K K₁ v * i) 0 = u ∧
      b1i.repr (algebraMap K K₁ u - algebraMap K K₁ v * i) 1 = -v := fun u v ↦ by
    have h := hrepr u (-v)
    rwa [map_neg, neg_mul, ← sub_eq_add_neg] at h
  let σe : K₁ ≃ₐ[K] K₁ :=
    { toFun := fun x ↦ algebraMap K K₁ (b1i.repr x 0) - algebraMap K K₁ (b1i.repr x 1) * i
      invFun := fun x ↦ algebraMap K K₁ (b1i.repr x 0) - algebraMap K K₁ (b1i.repr x 1) * i
      left_inv := fun x ↦ by
        obtain ⟨a, b, rfl⟩ := hK₁_decomp x
        dsimp only
        rw [(hrepr a b).1, (hrepr a b).2, (hrepr_sub a b).1, (hrepr_sub a b).2, map_neg]; ring
      right_inv := fun x ↦ by
        obtain ⟨a, b, rfl⟩ := hK₁_decomp x
        dsimp only
        rw [(hrepr a b).1, (hrepr a b).2, (hrepr_sub a b).1, (hrepr_sub a b).2, map_neg]; ring
      map_mul' := fun x y ↦ by
        obtain ⟨a₁, b₁, rfl⟩ := hK₁_decomp x
        obtain ⟨a₂, b₂, rfl⟩ := hK₁_decomp y
        have hprod : (algebraMap K K₁ a₁ + algebraMap K K₁ b₁ * i) *
            (algebraMap K K₁ a₂ + algebraMap K K₁ b₂ * i) =
            algebraMap K K₁ (a₁ * a₂ - b₁ * b₂) + algebraMap K K₁ (a₁ * b₂ + b₁ * a₂) * i := by
          simp only [map_sub, map_add, map_mul]
          linear_combination algebraMap K K₁ b₁ * algebraMap K K₁ b₂ * hi2
        rw [hprod, (hrepr _ _).1, (hrepr _ _).2, (hrepr a₁ b₁).1, (hrepr a₁ b₁).2,
          (hrepr a₂ b₂).1, (hrepr a₂ b₂).2]
        simp only [map_sub, map_add, map_mul]
        linear_combination -algebraMap K K₁ b₁ * algebraMap K K₁ b₂ * hi2
      map_add' := fun x y ↦ by simp only [map_add, Finsupp.add_apply]; ring
      commutes' := fun k ↦ by
        have h := hrepr k 0
        rw [map_zero (algebraMap K K₁), zero_mul, add_zero] at h
        rw [h.1, h.2, map_zero, zero_mul, sub_zero] }
  have hσe_apply : ∀ a b : K,
      σe (algebraMap K K₁ a + algebraMap K K₁ b * i) =
        algebraMap K K₁ a - algebraMap K K₁ b * i := fun a b ↦ by
    change algebraMap K K₁ (b1i.repr _ 0) - algebraMap K K₁ (b1i.repr _ 1) * i = _
    rw [(hrepr a b).1, (hrepr a b).2]
  have hconj_bound : ∀ x : K₁, x ∈ A₁ → ∀ a b : K, x = algebraMap K K₁ a + algebraMap K K₁ b * i →
      A.valuation b ≤ (A.valuation (2 : K))⁻¹ := fun x hx a b hab ↦ by
    have hA₁σ : A₁.comap σe.toRingHom = A₁ :=
      A.eq_of_comap_eq (by
        ext k; rw [mem_comap, mem_comap]
        change σe (algebraMap K K₁ k) ∈ A₁ ↔ k ∈ A
        rw [σe.commutes, ← mem_comap (f := algebraMap K K₁), hAB]) hAB
    have hσx_mem : σe x ∈ A₁ := (SetLike.ext_iff.mp hA₁σ x).mpr hx
    have hdiff : x - σe x = algebraMap K K₁ (2 * b) * i := by
      rw [hab, hσe_apply, map_mul, map_ofNat]; ring
    have h2b_le : A₁.valuation (algebraMap K K₁ (2 * b)) ≤ 1 := by
      have hmem := A₁.toSubring.sub_mem hx hσx_mem
      have hle := (A₁.valuation_le_one_iff _).mpr hmem
      rwa [hdiff, map_mul, hval_i, mul_one] at hle
    have h2bA : A.valuation (2 * b) ≤ 1 :=
      (ValueGroup.map_strictMono A A₁).le_iff_le.mp
        (by rw [ValueGroup.map_valuation, map_one]; exact h2b_le)
    rw [map_mul] at h2bA
    have h2posA : 0 < A.valuation (2 : K) := zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr h20)
    rw [inv_eq_one_div, le_div_iff₀ h2posA, mul_comm]; exact h2bA
  have happrox_step : ∀ (z : K₁) (a b : K), z ∈ A₁ →
      z = algebraMap K K₁ a + algebraMap K K₁ b * i →
      A.valuation b ≤ (A.valuation (2 : K))⁻¹ →
      ∃ (r : K₁) (a₁ b₁ : K), r ∈ A₁ ∧ z - r ^ 2 ∈ A₁ ∧
        z - r ^ 2 = algebraMap K K₁ a₁ + algebraMap K K₁ b₁ * i ∧
        A.valuation b₁ ≤ (A.valuation s)⁻¹ ∧
        (A.valuation b ≤ (A.valuation s)⁻¹ →
          A₁.valuation (z - r ^ 2) ≤ A₁.valuation (algebraMap K K₁ s)) := by
    intro z a b hz hab hb_le
    have h2posA : 0 < A.valuation (2 : K) := zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr h20)
    have hsposA : 0 < A.valuation s := zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hs0)
    have hs_inv_ge1 : (1 : A.ValueGroup) ≤ (A.valuation s)⁻¹ :=
      (one_le_inv₀ hsposA).mpr hs_lt1.le
    have h2_inv_ge_s : (A.valuation s)⁻¹ ≤ (A.valuation (2 : K))⁻¹ :=
      (inv_le_inv₀ hsposA h2posA).mpr h2le_sA
    have ha_le_max : A.valuation a ≤ max 1 (A.valuation b) := by
      have ha_eq : algebraMap K K₁ a = z - algebraMap K K₁ b * i := by linear_combination -hab
      have hBle : A₁.valuation (algebraMap K K₁ a) ≤
          max 1 (A₁.valuation (algebraMap K K₁ b)) := by
        rw [ha_eq]
        refine le_trans (A₁.valuation.map_sub _ _)
          (max_le_max ((A₁.valuation_le_one_iff _).mpr hz) ?_)
        rw [map_mul, hval_i, mul_one]
      exact (ValueGroup.map_strictMono A A₁).le_iff_le.mp <| by
        rw [ValueGroup.map_valuation]
        rcases le_total (1 : A.ValueGroup) (A.valuation b) with h1b | hb1
        · rw [max_eq_right h1b, ValueGroup.map_valuation]
          have h1b' : (1 : A₁.ValueGroup) ≤ A₁.valuation (algebraMap K K₁ b) := by
            rw [← ValueGroup.map_valuation A A₁, ← map_one (ValueGroup.map A A₁)]
            exact (ValueGroup.map_strictMono A A₁).monotone h1b
          rwa [max_eq_right h1b'] at hBle
        · rw [max_eq_left hb1, map_one]
          have hb1' : A₁.valuation (algebraMap K K₁ b) ≤ 1 := by
            rw [← ValueGroup.map_valuation A A₁, ← map_one (ValueGroup.map A A₁)]
            exact (ValueGroup.map_strictMono A A₁).monotone hb1
          rwa [max_eq_left hb1'] at hBle
    have ha_le : A.valuation a ≤ (A.valuation (2 : K))⁻¹ :=
      le_trans ha_le_max (max_le (le_trans hs_inv_ge1 h2_inv_ge_s) hb_le)
    have hs2a_mem : s ^ 2 * a ∈ A := by
      rw [← A.valuation_le_one_iff, map_mul, hs2_val]
      exact (mul_inv_cancel₀ h2posA.ne') ▸ mul_le_mul' (le_refl (A.valuation (2 : K))) ha_le
    have hs4b_mem : s ^ 4 * (b / 2) ∈ A := by
      rw [← A.valuation_le_one_iff, map_mul, map_div₀,
        show s ^ 4 = (s ^ 2) ^ 2 by ring, map_pow, hs2_val, pow_two, div_eq_mul_inv]
      have hsimp : A.valuation (2 : K) * A.valuation (2 : K) *
          (A.valuation b * (A.valuation (2 : K))⁻¹) = A.valuation (2 : K) * A.valuation b := by
        calc A.valuation (2 : K) * A.valuation (2 : K) * (A.valuation b * (A.valuation (2 : K))⁻¹)
            = A.valuation (2 : K) * A.valuation b * (A.valuation (2 : K) * (A.valuation (2 : K))⁻¹)
              := by
                ac_rfl
          _ = A.valuation (2 : K) * A.valuation b := by rw [mul_inv_cancel₀ h2posA.ne', mul_one]
      rw [hsimp]
      exact (mul_inv_cancel₀ h2posA.ne') ▸ mul_le_mul' (le_refl (A.valuation (2 : K))) hb_le
    obtain ⟨r₀, -, hr₀⟩ := hSemi_2s (s ^ 2 * a) hs2a_mem
    obtain ⟨r₁, -, hr₁⟩ := hSemi_2s (s ^ 4 * (b / 2)) hs4b_mem
    let x₀ : K := r₀ / s
    let x₁ : K := r₁ / s ^ 2
    have hx₀_diff : A.valuation (a - x₀ ^ 2) ≤ A.valuation s := by
      have heq : a - x₀ ^ 2 = (s ^ 2 * a - r₀ ^ 2) / s ^ 2 := by
        dsimp only [x₀]; rw [div_pow]; field_simp [hs0]
      rw [heq, map_div₀, hs2_val]
      exact (div_le_iff₀ h2posA).mpr (by rw [mul_comm (A.valuation s)]; exact hr₀)
    have hx₁_diff : A.valuation (b / 2 - x₁ ^ 2) ≤ (A.valuation s)⁻¹ := by
      have heq : b / 2 - x₁ ^ 2 = (s ^ 4 * (b / 2) - r₁ ^ 2) / s ^ 4 := by
        dsimp only [x₁]; rw [div_pow]; field_simp [hs0]
      rw [heq, map_div₀]
      have hs4_val : A.valuation (s ^ 4) = A.valuation (2 : K) ^ 2 := by
        rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, map_pow, hs2_val]
      rw [hs4_val]
      refine (div_le_iff₀ (pow_pos h2posA 2)).mpr ?_
      calc A.valuation (s ^ 4 * (b / 2) - r₁ ^ 2)
          ≤ A.valuation (2 : K) * A.valuation s := hr₁
        _ = (A.valuation s)⁻¹ * A.valuation (2 : K) ^ 2 := by
            rw [← hs2_val, map_pow, pow_two, pow_two]
            calc A.valuation s * A.valuation s * A.valuation s
                = (A.valuation s)⁻¹ * A.valuation s *
                    (A.valuation s * A.valuation s * A.valuation s) := by
                  rw [inv_mul_cancel₀ hsposA.ne', one_mul]
              _ = (A.valuation s)⁻¹ * (A.valuation s * A.valuation s *
                    (A.valuation s * A.valuation s)) := by ac_rfl
    have hx₀2_le : A.valuation (x₀ ^ 2) ≤ max (A.valuation a) (A.valuation s) := by
      have heq : x₀ ^ 2 = a - (a - x₀ ^ 2) := by ring
      rw [heq]
      exact le_trans (A.valuation.map_sub _ _) (max_le_max le_rfl hx₀_diff)
    have hx₁2_le : A.valuation (x₁ ^ 2) ≤ max (A.valuation (b / 2)) (A.valuation s)⁻¹ := by
      have heq : x₁ ^ 2 = b / 2 - (b / 2 - x₁ ^ 2) := by ring
      rw [heq]
      exact le_trans (A.valuation.map_sub _ _) (max_le_max le_rfl hx₁_diff)
    let r : K₁ := algebraMap K K₁ x₀ + algebraMap K K₁ x₁ * (1 + i)
    have hzr2 : z - r ^ 2 =
        algebraMap K K₁ (a - x₀ ^ 2 - 2 * x₀ * x₁) +
          algebraMap K K₁ (2 * (b / 2 - x₁ ^ 2) - 2 * x₀ * x₁) * i := by
      rw [hab]
      dsimp only [r]
      have h2x : algebraMap K K₁ (2 * (b / 2 - x₁ ^ 2)) =
          algebraMap K K₁ b - 2 * algebraMap K K₁ x₁ ^ 2 := by
        have h2K : (2 : K) * (b / 2 - x₁ ^ 2) = b - 2 * x₁ ^ 2 := by
          have h2neK : (2 : K) ≠ 0 := by norm_num
          field_simp [h2neK]
        rw [h2K, map_sub, map_mul, map_ofNat, map_pow]
      rw [map_sub, map_sub, map_sub, map_pow, map_mul, map_mul, map_ofNat, h2x]
      linear_combination -algebraMap K K₁ x₁ ^ 2 * h1i2
    have hx₀_bound : A.valuation x₀ ≤ (A.valuation s)⁻¹ := by
      have h1 : A.valuation x₀ ^ 2 ≤ ((A.valuation s)⁻¹) ^ 2 := by
        rw [← map_pow, inv_pow, ← map_pow, hs2_val]
        exact le_trans hx₀2_le (max_le ha_le (le_trans hs_lt1.le (le_trans hs_inv_ge1 h2_inv_ge_s)))
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h1
    have hx₁_bound : A.valuation x₁ ≤ (A.valuation (2 : K))⁻¹ := by
      have h1 : A.valuation x₁ ^ 2 ≤ ((A.valuation (2 : K))⁻¹) ^ 2 := by
        rw [← map_pow, pow_two ((A.valuation (2 : K))⁻¹)]
        refine le_trans hx₁2_le (max_le ?_ ?_)
        · rw [map_div₀, div_eq_mul_inv]
          exact mul_le_mul' hb_le le_rfl
        · calc (A.valuation s)⁻¹ ≤ (A.valuation (2 : K))⁻¹ := h2_inv_ge_s
            _ ≤ (A.valuation (2 : K))⁻¹ * (A.valuation (2 : K))⁻¹ := by
              simpa using mul_le_mul' (le_refl (A.valuation (2 : K))⁻¹)
                (le_trans hs_inv_ge1 h2_inv_ge_s)
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h1
    have h2x₀x₁_le : A.valuation (2 * x₀ * x₁) ≤ (A.valuation s)⁻¹ := by
      rw [map_mul, map_mul]
      calc A.valuation (2 : K) * A.valuation x₀ * A.valuation x₁
          ≤ A.valuation (2 : K) * (A.valuation s)⁻¹ * (A.valuation (2 : K))⁻¹ :=
            mul_le_mul' (mul_le_mul' le_rfl hx₀_bound) hx₁_bound
        _ = (A.valuation s)⁻¹ := by rw [mul_right_comm, mul_inv_cancel₀ h2posA.ne', one_mul]
    have hb₁_le : A.valuation (2 * (b / 2 - x₁ ^ 2) - 2 * x₀ * x₁) ≤ (A.valuation s)⁻¹ := by
      refine le_trans (A.valuation.map_sub _ _) (max_le ?_ h2x₀x₁_le)
      rw [map_mul]
      calc A.valuation (2 : K) * A.valuation (b / 2 - x₁ ^ 2)
          ≤ A.valuation (2 : K) * (A.valuation s)⁻¹ := mul_le_mul' le_rfl hx₁_diff
        _ = A.valuation s := by
            rw [← hs2_val, map_pow, pow_two, mul_assoc, mul_inv_cancel₀ hsposA.ne', mul_one]
        _ ≤ (A.valuation s)⁻¹ := le_trans hs_lt1.le hs_inv_ge1
    have hterm1_val : A₁.valuation (algebraMap K K₁ (a - x₀ ^ 2)) ≤
        A₁.valuation (algebraMap K K₁ s) := by
      rw [← ValueGroup.map_valuation A A₁, ← ValueGroup.map_valuation A A₁]
      exact (ValueGroup.map_strictMono A A₁).monotone hx₀_diff
    have hterm2_val : A₁.valuation (algebraMap K K₁ (b / 2 - x₁ ^ 2) * (1 + i) ^ 2) ≤
        A₁.valuation (algebraMap K K₁ s) := by
      rw [map_mul, map_pow, hval_1i, hval_sK₁]
      have h1 : A₁.valuation (algebraMap K K₁ (b / 2 - x₁ ^ 2)) ≤
          (A₁.valuation (algebraMap K K₁ s))⁻¹ := by
        rw [← ValueGroup.map_valuation A A₁, ← ValueGroup.map_valuation A A₁, ← map_inv₀]
        exact (ValueGroup.map_strictMono A A₁).monotone hx₁_diff
      calc A₁.valuation (algebraMap K K₁ (b / 2 - x₁ ^ 2)) * A₁.valuation (2 : K₁)
          ≤ (A₁.valuation (algebraMap K K₁ s))⁻¹ * A₁.valuation (algebraMap K K₁ s) ^ 2 :=
            mul_le_mul' h1 (le_of_eq hval_sK₁.symm)
        _ = A₁.valuation (algebraMap K K₁ s) := by
            rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hval_s_pos.ne', one_mul]
    have hzr2_alt : z - r ^ 2 =
        algebraMap K K₁ (a - x₀ ^ 2) + algebraMap K K₁ (b / 2 - x₁ ^ 2) * (1 + i) ^ 2 -
          algebraMap K K₁ (2 * x₀ * x₁) * (1 + i) := by
      rw [hzr2, h1i2]; simp only [map_sub, map_mul, map_ofNat]; ring
    have hterm3_le1 : A₁.valuation (algebraMap K K₁ (2 * x₀ * x₁) * (1 + i)) ≤ 1 := by
      rw [map_mul, hval_1i]
      have h1 : A₁.valuation (algebraMap K K₁ (2 * x₀ * x₁)) ≤
          (A₁.valuation (algebraMap K K₁ s))⁻¹ := by
        rw [← ValueGroup.map_valuation A A₁, ← ValueGroup.map_valuation A A₁, ← map_inv₀]
        exact (ValueGroup.map_strictMono A A₁).monotone h2x₀x₁_le
      calc A₁.valuation (algebraMap K K₁ (2 * x₀ * x₁)) * A₁.valuation (algebraMap K K₁ s)
          ≤ (A₁.valuation (algebraMap K K₁ s))⁻¹ * A₁.valuation (algebraMap K K₁ s) :=
            mul_le_mul' h1 le_rfl
        _ = 1 := inv_mul_cancel₀ hval_s_pos.ne'
    have hzr2_mem : z - r ^ 2 ∈ A₁ := by
      rw [← A₁.valuation_le_one_iff, hzr2_alt]
      exact le_trans (A₁.valuation.map_sub _ _)
        (max_le (le_trans (A₁.valuation.map_add _ _)
          (max_le (hterm1_val.trans hval_s_lt1.le) (hterm2_val.trans hval_s_lt1.le))) hterm3_le1)
    have hr_mem : r ∈ A₁ := by
      rw [← A₁.valuation_le_one_iff]
      by_contra hgt; push Not at hgt
      have hpow_gt : 1 < A₁.valuation (r ^ 2) := by rw [map_pow]; exact one_lt_pow₀ hgt two_ne_zero
      have hpow_le : A₁.valuation (r ^ 2) ≤ 1 := by
        have hr2_eq : r ^ 2 = z - (z - r ^ 2) := by ring
        rw [hr2_eq]
        exact le_trans (A₁.valuation.map_sub _ _)
          (max_le ((A₁.valuation_le_one_iff _).mpr hz) ((A₁.valuation_le_one_iff _).mpr hzr2_mem))
      exact not_lt_of_ge hpow_le hpow_gt
    refine ⟨r, a - x₀ ^ 2 - 2 * x₀ * x₁, 2 * (b / 2 - x₁ ^ 2) - 2 * x₀ * x₁,
      hr_mem, hzr2_mem, hzr2, hb₁_le, fun hb_small ↦ ?_⟩
    rw [hzr2_alt]
    refine le_trans (A₁.valuation.map_sub _ _)
      (max_le (le_trans (A₁.valuation.map_add _ _) (max_le hterm1_val hterm2_val)) ?_)
    have ha_small : A.valuation a ≤ (A.valuation s)⁻¹ :=
      le_trans ha_le_max (max_le hs_inv_ge1 hb_small)
    have hx₀2_small : A.valuation (x₀ ^ 2) ≤ (A.valuation s)⁻¹ :=
      le_trans hx₀2_le (max_le ha_small (le_trans hs_lt1.le hs_inv_ge1))
    have hx₁2_small : A.valuation (x₁ ^ 2) ≤ (A.valuation (2 : K))⁻¹ * (A.valuation s)⁻¹ := by
      refine le_trans hx₁2_le (max_le ?_ ?_)
      · rw [map_div₀, div_eq_mul_inv, mul_comm]
        exact mul_le_mul' le_rfl hb_small
      · simpa using mul_le_mul' (le_trans hs_inv_ge1 h2_inv_ge_s) (le_refl (A.valuation s)⁻¹)
    have hprod_sq : A.valuation (2 * x₀ * x₁) ^ 2 ≤ 1 := by
      rw [← map_pow, show (2 * x₀ * x₁) ^ 2 = 2 ^ 2 * x₀ ^ 2 * x₁ ^ 2 by ring,
        map_mul, map_mul, map_pow]
      calc A.valuation (2 : K) ^ 2 * A.valuation (x₀ ^ 2) * A.valuation (x₁ ^ 2)
          ≤ A.valuation (2 : K) ^ 2 * (A.valuation s)⁻¹ *
              ((A.valuation (2 : K))⁻¹ * (A.valuation s)⁻¹) :=
            mul_le_mul' (mul_le_mul' le_rfl hx₀2_small) hx₁2_small
        _ = (A.valuation (2 : K) * (A.valuation (2 : K))⁻¹) *
              (A.valuation (2 : K) * ((A.valuation s)⁻¹) ^ 2) := by
            rw [pow_two, pow_two]; ac_rfl
        _ = 1 := by
            rw [mul_inv_cancel₀ h2posA.ne', one_mul, inv_pow, ← map_pow, hs2_val,
              mul_inv_cancel₀ h2posA.ne']
    have hprod_le1 : A.valuation (2 * x₀ * x₁) ≤ 1 :=
      le_of_pow_le_pow_left₀ two_ne_zero zero_le (by simpa using hprod_sq)
    rw [map_mul, hval_1i]
    have hprod_le1' : A₁.valuation (algebraMap K K₁ (2 * x₀ * x₁)) ≤ 1 := by
      rw [← ValueGroup.map_valuation A A₁, ← map_one (ValueGroup.map A A₁)]
      exact (ValueGroup.map_strictMono A A₁).monotone hprod_le1
    simpa using mul_le_mul' hprod_le1' (le_refl (A₁.valuation (algebraMap K K₁ s)))
  refine ⟨ϖ₁, hϖ₁0, hϖ₁m, hϖ₁_dvd2, fun z ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hK₁_decomp (z : K₁)
  have hb_le := hconj_bound (z : K₁) z.2 a b hab
  obtain ⟨r₁, a₁, b₁, hr₁_mem, hz₁_mem, hz₁_eq, hb₁_le, -⟩ :=
    happrox_step (z : K₁) a b z.2 hab hb_le
  have h2posA : 0 < A.valuation (2 : K) := zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr h20)
  have hsposA : 0 < A.valuation s := zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hs0)
  obtain ⟨r₂, -, -, hr₂_mem, -, -, -, hz₂_val⟩ :=
    happrox_step ((z : K₁) - r₁ ^ 2) a₁ b₁ hz₁_mem hz₁_eq
      (le_trans hb₁_le ((inv_le_inv₀ hsposA h2posA).mpr h2le_sA))
  have hz₂_le : A₁.valuation ((z : K₁) - r₁ ^ 2 - r₂ ^ 2) ≤ A₁.valuation (ϖ₁ : K₁) := by
    rw [hϖ₁_val]; exact hz₂_val hb₁_le
  let R : A₁ := ⟨r₁ + r₂, A₁.toSubring.add_mem hr₁_mem hr₂_mem⟩
  refine ⟨R, ?_⟩
  have hval_diff : A₁.valuation ((z - R ^ 2 : A₁) : K₁) ≤ A₁.valuation (ϖ₁ : K₁) := by
    have heq : ((z - R ^ 2 : A₁) : K₁) = ((z : K₁) - r₁ ^ 2 - r₂ ^ 2) - 2 * r₁ * r₂ := by
      change (z : K₁) - (r₁ + r₂) ^ 2 = _; ring
    rw [heq]
    refine le_trans (A₁.valuation.map_sub _ _) (max_le hz₂_le ?_)
    rw [map_mul, map_mul]
    have h2le_s : A₁.valuation (2 : K₁) ≤ A₁.valuation (ϖ₁ : K₁) := by
      rw [hϖ₁_val, ← hval_sK₁, pow_two]
      simpa using mul_le_mul' (le_refl (A₁.valuation (algebraMap K K₁ s))) hval_s_lt1.le
    calc A₁.valuation (2 : K₁) * A₁.valuation r₁ * A₁.valuation r₂
        ≤ A₁.valuation (ϖ₁ : K₁) * 1 * 1 :=
          mul_le_mul' (mul_le_mul' h2le_s ((A₁.valuation_le_one_iff _).mpr hr₁_mem))
            ((A₁.valuation_le_one_iff _).mpr hr₂_mem)
      _ = A₁.valuation (ϖ₁ : K₁) := by rw [mul_one, mul_one]
  have hdiv_le : A₁.valuation (((z - R ^ 2 : A₁) : K₁) / (ϖ₁ : K₁)) ≤ 1 := by
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.mpr (A₁.valuation.ne_zero_iff.mpr hϖ₁0))).mpr hval_diff
  refine ⟨⟨((z - R ^ 2 : A₁) : K₁) / (ϖ₁ : K₁), (A₁.valuation_le_one_iff _).mp hdiv_le⟩,
    Subtype.ext ?_⟩
  change ((z - R ^ 2 : A₁) : K₁) = (ϖ₁ : K₁) * (((z - R ^ 2 : A₁) : K₁) / (ϖ₁ : K₁))
  rw [mul_div_cancel₀ _ hϖ₁0]


end QuadraticSemiperfect

end PaperLib.ValuationSubring
