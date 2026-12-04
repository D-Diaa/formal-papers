module

public import PaperLib.RingTheory.Noncommutative.CentrallyEssential.Basic

import PaperLib.RingTheory.LocalRing.Finite
import PaperLib.RingTheory.LocalRing.Noncommutative
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Finite Centrally Essential Rings and Annihilator Bounds

This module develops the structure theory of finite abelian and finite centrally essential
associative unital rings, together with canonical central-Jacobson subgroup bounds:

1. **Finite local product decomposition**: every finite abelian ring decomposes into a finite
   direct product of finite local corner rings, and every finite centrally essential ring
   decomposes into a finite direct product of finite local centrally essential corner rings.
   Consequently, any minimal noncommutative finite centrally essential ring is local.
2. **Central Jacobson subgroup and annihilator bounds**: defining `PaperLib.Ring.centralJacobson R`
   (the intersection of `Subring.center R` and `Ring.jacobson R`) and
   `PaperLib.Ring.centralJacobsonAnnihilator R` (the intersection of
   `Ring.leftAnnihilator (Ring.jacobson R)` and `PaperLib.Ring.centralJacobson R`), any finite
   noncommutative local centrally essential ring satisfies
   `⊥ < centralJacobsonAnnihilator R < centralJacobson R < (Subring.center R).toAddSubgroup`,
   yielding prime-power index and cardinality bounds.
3. **Right-multiplication map when `|Z₀| = 4`**: in a finite noncommutative local centrally
   essential ring with `Nat.card (PaperLib.Ring.centralJacobson R) = 4`, the annihilator subgroup
   automatically has cardinality `2`, yielding `Nat.card (Ring.jacobson R) ≤ 16` and
   `Nat.card (Ring.jacobson R) ≠ 16`.

## Main definitions

* `PaperLib.Ring.centralJacobson`, `PaperLib.Ring.centralJacobsonAnnihilator`.

## Main results

* `PaperLib.Ring.IsIdempotentCentral.exists_ringEquiv_pi_isLocalRing_of_finite`,
  `PaperLib.Ring.IsCentrallyEssential.exists_ringEquiv_pi_isLocalRing_of_finite`,
  `PaperLib.Ring.IsCentrallyEssential.exists_local_corner_of_exists_mul_ne_mul`,
  `PaperLib.Ring.IsCentrallyEssential.isLocalRing_of_forall_lt_card_comm`,
  `PaperLib.Ring.IsCentrallyEssential.isLocalRing_of_minimal_card`.
* `PaperLib.Ring.IsCentrallyEssential.prime_mul_natCard_centralJacobson_le_center`,
  `PaperLib.Ring.IsCentrallyEssential.prime_cube_mul_natCard_centralJacobson_le`,
  `PaperLib.Ring.IsCentrallyEssential.prime_sq_le_natCard_centralJacobson`,
  `PaperLib.Ring.IsCentrallyEssential.three_le_natCard_centralJacobson`,
  `PaperLib.Ring.IsCentrallyEssential.four_le_natCard_centralJacobson_of_card_two_pow`.
* `PaperLib.Ring.IsCentrallyEssential.natCard_centralJacobsonAnnihilator_eq_two_of_card_eq_four`,
  `PaperLib.Ring.IsCentrallyEssential.rightMulCentralJacobson_mem_and_ne_zero`,
  `PaperLib.Ring.IsCentrallyEssential.natCard_jacobson_le_sixteen_of_card_centralJacobson_eq_four`,
  `PaperLib.Ring.IsCentrallyEssential.natCard_jacobson_ne_sixteen_of_card_centralJacobson_eq_four`.

## References

* V. T. Markov and A. A. Tuganbaev, *Centrally essential rings*, Discrete Math. Appl. **29**
  (2019), 189–194.
* O. V. Lyubimtsev and A. A. Tuganbaev, *Centrally essential finite rings*, Beitr. Algebra Geom.
  (2020).
-/

public section

namespace PaperLib

namespace Ring

universe u

/-! ### Finite abelian and centrally essential local product decomposition -/

section LocalDecomposition

/-- Every finite abelian (`Ring.IsIdempotentCentral`) ring decomposes as a finite direct product
of finite local corner rings cut out by a complete orthogonal family of block idempotents. -/
theorem IsIdempotentCentral.exists_ringEquiv_pi_isLocalRing_of_finite {R : Type u} [Ring R]
    [Finite R] [Ring.IsIdempotentCentral R] :
    ∃ (n : ℕ) (b : Fin n → R) (hb : CompleteOrthogonalIdempotents b),
      (∀ i, IsLocalRing (hb.idem i).Corner ∧ Finite (hb.idem i).Corner) ∧
      Nonempty (R ≃+* ∀ i, (hb.idem i).Corner) := by
  have : IsArtinianRing R := isArtinian_of_finite
  have : IsNoetherianRing R := inferInstance
  obtain ⟨n, b, hb, _, hpair, heq⟩ := Ring.exists_ringEquiv_pi_corner_of_isNoetherianRing R
  refine ⟨n, b, hb, fun i ↦ ?_, heq⟩
  have hfin : Finite (hb.idem i).Corner := Subtype.finite
  have : IsArtinianRing (hb.idem i).Corner := isArtinian_of_finite
  have : TauCeti.IsSemiperfectRing (hb.idem i).Corner :=
    TauCeti.IsSemiperfectRing.of_isSemiprimaryRing _
  have hidem : ∀ e : (hb.idem i).Corner, IsIdempotentElem e → e = 0 ∨ e = 1 := by
    intro e he
    have hec : e ∈ TauCeti.centralIdempotents (hb.idem i).Corner :=
      Ring.IsIdempotentCentral.mem_centralIdempotents he
    rw [(hpair i).2, Set.mem_insert_iff, Set.mem_singleton_iff] at hec
    exact hec
  refine ⟨?_, hfin⟩
  exact IsLocalRing.isLocalRing_iff_isSemiperfectRing_and_idempotent.mpr
    ⟨(hpair i).1, inferInstance, hidem⟩

/-- Every finite centrally essential ring decomposes as a finite direct product of finite local
centrally essential corner rings. -/
theorem IsCentrallyEssential.exists_ringEquiv_pi_isLocalRing_of_finite {R : Type u} [Ring R]
    [Finite R] [Ring.IsCentrallyEssential R] :
    ∃ (n : ℕ) (b : Fin n → R) (hb : CompleteOrthogonalIdempotents b),
      (∀ i, IsLocalRing (hb.idem i).Corner ∧ Finite (hb.idem i).Corner ∧
        Ring.IsCentrallyEssential (hb.idem i).Corner) ∧
      Nonempty (R ≃+* ∀ i, (hb.idem i).Corner) := by
  obtain ⟨n, b, hb, hloc, ⟨e⟩⟩ :=
    IsIdempotentCentral.exists_ringEquiv_pi_isLocalRing_of_finite (R := R)
  have hpi : Ring.IsCentrallyEssential (∀ i, (hb.idem i).Corner) :=
    (RingEquiv.isCentrallyEssential_iff e).mp ‹_›
  refine ⟨n, b, hb, fun i ↦ ?_, ⟨e⟩⟩
  have hnt : Nontrivial (hb.idem i).Corner := (hloc i).1.toNontrivial
  exact ⟨(hloc i).1, (hloc i).2, @IsCentrallyEssential.eval _ _ _ hpi i hnt⟩

/-- Every noncommutative finite centrally essential ring admits a noncommutative finite local
centrally essential corner ring `bᵢ R bᵢ` which either shows `R` itself is local or satisfies
`2 * Nat.card (bᵢ R bᵢ) ≤ Nat.card R`. -/
theorem IsCentrallyEssential.exists_local_corner_of_exists_mul_ne_mul {R : Type u} [Ring R]
    [Finite R] [Ring.IsCentrallyEssential R] (hnc : ∃ a b : R, a * b ≠ b * a) :
    ∃ (n : ℕ) (b : Fin n → R) (hb : CompleteOrthogonalIdempotents b) (i : Fin n),
      IsLocalRing (hb.idem i).Corner ∧ Finite (hb.idem i).Corner ∧
        Ring.IsCentrallyEssential (hb.idem i).Corner ∧
        (∃ x y : (hb.idem i).Corner, x * y ≠ y * x) ∧
        (IsLocalRing R ∨ 2 * Nat.card (hb.idem i).Corner ≤ Nat.card R) := by
  obtain ⟨n, b, hb, hfac, ⟨e⟩⟩ :=
    IsCentrallyEssential.exists_ringEquiv_pi_isLocalRing_of_finite (R := R)
  obtain ⟨x₀, y₀, hxy₀⟩ := hnc
  have hmul : e x₀ * e y₀ ≠ e y₀ * e x₀ := fun h ↦
    hxy₀ (e.injective (by simpa [map_mul] using h))
  obtain ⟨i, hi⟩ : ∃ i : Fin n, (e x₀) i * (e y₀) i ≠ (e y₀) i * (e x₀) i := by
    by_contra! hcomm
    exact hmul (funext hcomm)
  refine ⟨n, b, hb, i, (hfac i).1, (hfac i).2.1, (hfac i).2.2, ⟨(e x₀) i, (e y₀) i, hi⟩, ?_⟩
  by_cases hn1 : n = 1
  · left
    subst hn1
    have hloc0 : IsLocalRing (hb.idem 0).Corner := (hfac 0).1
    have e0 : R ≃+* (hb.idem 0).Corner :=
      e.trans (RingEquiv.piUnique fun k : Fin 1 ↦ (hb.idem k).Corner)
    exact e0.symm.isLocalRing
  · right
    have hn2 : 2 ≤ n := by have := i.isLt; omega
    obtain ⟨j, hjne⟩ : ∃ j : Fin n, j ≠ i := by
      rcases eq_or_ne i ⟨0, by omega⟩ with h0 | h0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [h0] at h⟩
      · exact ⟨⟨0, by omega⟩, h0.symm⟩
    have hfin : ∀ k, Finite (hb.idem k).Corner := fun k ↦ (hfac k).2.1
    have hcardR : Nat.card R = ∏ k : Fin n, Nat.card (hb.idem k).Corner := by
      rw [Nat.card_congr e.toEquiv, Nat.card_pi]
    have hj_mem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
    have hi_mem : i ∈ (Finset.univ : Finset (Fin n)).erase j :=
      Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ i⟩
    have hdvd : Nat.card (hb.idem j).Corner * Nat.card (hb.idem i).Corner ∣ Nat.card R := by
      rw [hcardR, ← Finset.mul_prod_erase Finset.univ _ hj_mem,
        ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem, ← mul_assoc]
      exact dvd_mul_right _ _
    have hlocj : IsLocalRing (hb.idem j).Corner := (hfac j).1
    have hfinj : Finite (hb.idem j).Corner := (hfac j).2.1
    have hj_ge2 : 2 ≤ Nat.card (hb.idem j).Corner := Finite.one_lt_card
    calc
      2 * Nat.card (hb.idem i).Corner ≤
          Nat.card (hb.idem j).Corner * Nat.card (hb.idem i).Corner :=
        Nat.mul_le_mul_right _ hj_ge2
      _ ≤ Nat.card R := Nat.le_of_dvd Nat.card_pos hdvd

/-- Any noncommutative finite centrally essential ring `R` all of whose strictly smaller finite
centrally essential rings in the same universe are commutative must itself be a local ring. -/
theorem IsCentrallyEssential.isLocalRing_of_forall_lt_card_comm {R : Type u} [Ring R] [Finite R]
    [Ring.IsCentrallyEssential R] (hnc : ∃ a b : R, a * b ≠ b * a)
    (hlt : ∀ (S : Type u) [Ring S] [Finite S], Ring.IsCentrallyEssential S →
      Nat.card S < Nat.card R → ∀ x y : S, x * y = y * x) :
    IsLocalRing R := by
  obtain ⟨_, b, hb, i, _, hfin, hce, ⟨x, y, hxy⟩, hdisj⟩ :=
    IsCentrallyEssential.exists_local_corner_of_exists_mul_ne_mul hnc
  rcases hdisj with hR | hcard
  · exact hR
  · have hpos : 0 < Nat.card (hb.idem i).Corner := @Nat.card_pos _ ⟨0⟩ hfin
    have hlt_card : Nat.card (hb.idem i).Corner < Nat.card R := by omega
    exact absurd (@hlt _ _ hfin hce hlt_card x y) hxy

/-- A finite noncommutative centrally essential ring of minimal cardinality in its universe is a
local ring. -/
theorem IsCentrallyEssential.isLocalRing_of_minimal_card {R : Type u} [Ring R] [Finite R]
    [Ring.IsCentrallyEssential R] (hnc : ∃ a b : R, a * b ≠ b * a)
    (hmin : ∀ (S : Type u) [Ring S] [Finite S], Ring.IsCentrallyEssential S →
      (∃ x y : S, x * y ≠ y * x) → Nat.card R ≤ Nat.card S) :
    IsLocalRing R :=
  IsCentrallyEssential.isLocalRing_of_forall_lt_card_comm hnc fun S _ _ hce hlt x y ↦ by
    by_contra hne
    have hle := hmin S hce ⟨x, y, hne⟩
    omega

end LocalDecomposition

/-! ### Central Jacobson subgroup and annihilator bounds -/

section CentralJacobson

variable (R : Type*) [Ring R]

/-- The central Jacobson subgroup `Z₀(R) = Z(R) ∩ J(R)` of an associative ring `R`, bundled as
an `AddSubgroup R`. -/
@[expose] def centralJacobson : AddSubgroup R :=
  (Subring.center R).toAddSubgroup ⊓ (Ring.jacobson R).toAddSubgroup

/-- Definitional expansion of `Ring.centralJacobson`. -/
theorem centralJacobson_def :
    centralJacobson R = (Subring.center R).toAddSubgroup ⊓ (Ring.jacobson R).toAddSubgroup :=
  rfl

variable {R} in
/-- Membership characterization for `Ring.centralJacobson`. -/
@[simp, grind =]
theorem mem_centralJacobson_iff {x : R} :
    x ∈ centralJacobson R ↔ x ∈ Subring.center R ∧ x ∈ Ring.jacobson R :=
  Iff.rfl

/-- The central Jacobson annihilator subgroup `W₀(R) = lAnn(J(R)) ∩ Z₀(R)` of an associative
ring `R`, bundled as an `AddSubgroup R`. -/
@[expose] def centralJacobsonAnnihilator : AddSubgroup R :=
  (Ring.leftAnnihilator (Ring.jacobson R : Set R)).toAddSubgroup ⊓ centralJacobson R

/-- Definitional expansion of `Ring.centralJacobsonAnnihilator`. -/
theorem centralJacobsonAnnihilator_def :
    centralJacobsonAnnihilator R =
      (Ring.leftAnnihilator (Ring.jacobson R : Set R)).toAddSubgroup ⊓ centralJacobson R :=
  rfl

variable {R} in
/-- Membership characterization for `Ring.centralJacobsonAnnihilator`. -/
@[simp, grind =]
theorem mem_centralJacobsonAnnihilator_iff {x : R} :
    x ∈ centralJacobsonAnnihilator R ↔
      x ∈ Ring.leftAnnihilator (Ring.jacobson R : Set R) ∧ x ∈ centralJacobson R :=
  Iff.rfl

/-- `Ring.centralJacobsonAnnihilator R` is contained in `Ring.centralJacobson R`. -/
theorem centralJacobsonAnnihilator_le_centralJacobson :
    centralJacobsonAnnihilator R ≤ centralJacobson R :=
  inf_le_right

/-- `Ring.centralJacobson R` is contained in the additive center
`(Subring.center R).toAddSubgroup`. -/
theorem centralJacobson_le_center :
    centralJacobson R ≤ (Subring.center R).toAddSubgroup :=
  inf_le_left

/-- `Ring.centralJacobson R` is contained in the additive Jacobson radical
`(Ring.jacobson R).toAddSubgroup`. -/
theorem centralJacobson_le_jacobson :
    centralJacobson R ≤ (Ring.jacobson R).toAddSubgroup :=
  inf_le_right

/-- In any nontrivial ring `R`, `Ring.centralJacobson R` is strictly contained in
`(Subring.center R).toAddSubgroup` since `1 ∈ Subring.center R` and `1 ∉ Ring.jacobson R`. -/
theorem centralJacobson_lt_center [Nontrivial R] :
    centralJacobson R < (Subring.center R).toAddSubgroup := by
  refine lt_of_le_of_ne (centralJacobson_le_center R) fun heq ↦ ?_
  have h1 : (1 : R) ∈ centralJacobson R := heq ▸ Subring.one_mem (Subring.center R)
  have h1J : (1 : R) ∈ Ring.jacobson R := (mem_centralJacobson_iff.mp h1).2
  exact (Ring.jacobson_lt_top R).ne ((Ideal.eq_top_iff_one _).mpr h1J)

variable {R} in
/-- `Ring.centralJacobson R` is closed under multiplication. -/
theorem mul_mem_centralJacobson {x y : R} (hx : x ∈ centralJacobson R)
    (hy : y ∈ centralJacobson R) :
    x * y ∈ centralJacobson R :=
  ⟨Subring.mul_mem _ hx.1 hy.1, (Ring.jacobson R).mul_mem_left x hy.2⟩

end CentralJacobson

section AnnihilatorBounds

/-- In a noncommutative finite local ring `R`, the Jacobson radical `Ring.jacobson R` cannot be
contained in `Ring.centralJacobson R`. -/
theorem IsCentrallyEssential.exists_mem_jacobson_notMem_centralJacobson {R : Type*} [Ring R]
    [IsLocalRing R] [Finite R] (hnc : ∃ a b : R, a * b ≠ b * a) :
    ∃ r ∈ Ring.jacobson R, r ∉ centralJacobson R := by
  by_contra! hsub
  have hJ : (Ring.jacobson R : Set R) ⊆ Subring.center R := fun r hr ↦ (hsub r hr).1
  obtain ⟨a, b, hab⟩ := hnc
  exact hab (IsLocalRing.mul_comm_of_jacobson_subset_center_of_finite hJ a b)

/-- Every noncommutative finite centrally essential ring contains a nonzero element in
`Ring.centralJacobsonAnnihilator R`. -/
theorem IsCentrallyEssential.exists_ne_zero_mem_centralJacobsonAnnihilator {R : Type*} [Ring R]
    [Finite R] [Ring.IsCentrallyEssential R] (hnc : ∃ a b : R, a * b ≠ b * a) :
    ∃ z : R, z ≠ 0 ∧ z ∈ centralJacobsonAnnihilator R := by
  have : IsArtinianRing R := isArtinian_of_finite
  have hJ : Ring.jacobson R ≠ ⊥ := IsCentrallyEssential.jacobson_ne_bot_of_exists_mul_ne_mul hnc
  obtain ⟨z, hz0, hzZ, hzJ, hzann⟩ :=
    IsCentrallyEssential.exists_ne_zero_mem_center_jacobson_leftAnnihilator hJ
  exact ⟨z, hz0, hzann, hzZ, hzJ⟩

/-- In a noncommutative finite centrally essential ring `R`,
`⊥ < Ring.centralJacobsonAnnihilator R`. -/
theorem IsCentrallyEssential.bot_lt_centralJacobsonAnnihilator {R : Type*} [Ring R] [Finite R]
    [Ring.IsCentrallyEssential R] (hnc : ∃ a b : R, a * b ≠ b * a) :
    ⊥ < centralJacobsonAnnihilator R := by
  obtain ⟨z, hz0, hzW⟩ :=
    IsCentrallyEssential.exists_ne_zero_mem_centralJacobsonAnnihilator hnc
  exact bot_lt_iff_ne_bot.mpr fun hbot ↦ hz0 (by simpa [hbot] using hzW)

/-- In a noncommutative finite centrally essential ring `R`,
`2 ≤ Nat.card (Ring.centralJacobsonAnnihilator R)`. -/
theorem IsCentrallyEssential.two_le_natCard_centralJacobsonAnnihilator {R : Type*} [Ring R]
    [Finite R] [Ring.IsCentrallyEssential R] (hnc : ∃ a b : R, a * b ≠ b * a) :
    2 ≤ Nat.card (centralJacobsonAnnihilator R) := by
  obtain ⟨z, hz0, hzW⟩ :=
    IsCentrallyEssential.exists_ne_zero_mem_centralJacobsonAnnihilator hnc
  have hnt : Nontrivial (centralJacobsonAnnihilator R) :=
    ⟨⟨0, ⟨z, hzW⟩, fun h ↦ hz0 (congrArg Subtype.val h).symm⟩⟩
  exact Finite.one_lt_card

/-- In a local centrally essential ring `R`, any `r ∈ Ring.jacobson R \ Ring.centralJacobson R`
admits `x ∈ Ring.centralJacobson R \ Ring.centralJacobsonAnnihilator R` with
`r * x ∈ Ring.centralJacobson R` and `r * x ≠ 0`. -/
theorem IsCentrallyEssential.exists_mem_centralJacobson_notMem_annihilator {R : Type*} [Ring R]
    [IsLocalRing R] [Ring.IsCentrallyEssential R] {r : R} (hrJ : r ∈ Ring.jacobson R)
    (hrZ : r ∉ centralJacobson R) :
    ∃ x ∈ centralJacobson R,
      x ∉ centralJacobsonAnnihilator R ∧ r * x ∈ centralJacobson R ∧ r * x ≠ 0 := by
  have hrC : r ∉ Subring.center R := fun h ↦ hrZ ⟨h, hrJ⟩
  have hr0 : r ≠ 0 := fun h ↦ hrC (h ▸ Subring.zero_mem _)
  obtain ⟨x, hxZ, _, hrxZ, hrx0⟩ := IsCentrallyEssential.exists_mul_mem_center hr0
  have hxJ : x ∈ Ring.jacobson R := by
    by_contra hxJ
    rw [TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit, not_not] at hxJ
    obtain ⟨u, rfl⟩ := hxJ
    have huinv : (↑u⁻¹ : R) ∈ Subring.center R := Set.units_inv_mem_center hxZ
    have hr_eq : (r * (u : R)) * (↑u⁻¹ : R) = r := by rw [mul_assoc, u.mul_inv, mul_one]
    exact hrC (hr_eq ▸ Subring.mul_mem _ hrxZ huinv)
  have hxZ0 : x ∈ centralJacobson R := ⟨hxZ, hxJ⟩
  have hrxZ0 : r * x ∈ centralJacobson R := ⟨hrxZ, (Ring.jacobson R).mul_mem_left r hxJ⟩
  have hxW0 : x ∉ centralJacobsonAnnihilator R := by
    intro hxW
    have hxr : x * r = 0 := Ring.mem_leftAnnihilator.mp hxW.1 r hrJ
    have hrx : r * x = 0 := (Subring.mem_center_iff.mp hxZ r).trans hxr
    exact hrx0 hrx
  exact ⟨x, hxZ0, hxW0, hrxZ0, hrx0⟩

/-- In a noncommutative finite local centrally essential ring `R`,
`Ring.centralJacobsonAnnihilator R < Ring.centralJacobson R`. -/
theorem IsCentrallyEssential.centralJacobsonAnnihilator_lt_centralJacobson {R : Type*} [Ring R]
    [IsLocalRing R] [Finite R] [Ring.IsCentrallyEssential R] (hnc : ∃ a b : R, a * b ≠ b * a) :
    centralJacobsonAnnihilator R < centralJacobson R := by
  refine lt_of_le_of_ne (centralJacobsonAnnihilator_le_centralJacobson R) fun heq ↦ ?_
  obtain ⟨r, hrJ, hrZ⟩ :=
    IsCentrallyEssential.exists_mem_jacobson_notMem_centralJacobson hnc
  obtain ⟨x, hxZ, hxW, _, _⟩ :=
    IsCentrallyEssential.exists_mem_centralJacobson_notMem_annihilator hrJ hrZ
  exact hxW (heq ▸ hxZ)

/-- In a nontrivial finite ring `R` of prime-power order `p ^ n`,
`p * Nat.card (Ring.centralJacobson R) ≤ Nat.card (Subring.center R)`. -/
theorem IsCentrallyEssential.prime_mul_natCard_centralJacobson_le_center {R : Type*} [Ring R]
    [Nontrivial R] {p n : ℕ} (hp : p.Prime) (hcard : Nat.card R = p ^ n) :
    p * Nat.card (centralJacobson R) ≤ Nat.card (Subring.center R) :=
  IsLocalRing.prime_mul_natCard_le_of_addSubgroup_lt (centralJacobson_lt_center R) hp ⟨n, hcard⟩

/-- In a noncommutative finite ring `R` of prime-power order `p ^ n`,
`p ^ 3 * Nat.card (Ring.centralJacobson R) ≤ Nat.card R`. -/
theorem IsCentrallyEssential.prime_cube_mul_natCard_centralJacobson_le {R : Type*} [Ring R]
    [Finite R] {p n : ℕ} (hp : p.Prime) (hcard : Nat.card R = p ^ n)
    (hnc : ∃ a b : R, a * b ≠ b * a) :
    p ^ 3 * Nat.card (centralJacobson R) ≤ Nat.card R := by
  obtain ⟨a, b, hab⟩ := hnc
  have hnt : Nontrivial R := ⟨⟨a, b, fun h ↦ hab (by simp [h])⟩⟩
  have h1 :=
    @IsCentrallyEssential.prime_mul_natCard_centralJacobson_le_center R _ hnt p n hp hcard
  have h2 := Ring.prime_sq_mul_natCard_center_le_of_exists_mul_ne_mul hp hcard ⟨a, b, hab⟩
  calc
    p ^ 3 * Nat.card (centralJacobson R) = p ^ 2 * (p * Nat.card (centralJacobson R)) := by ring
    _ ≤ p ^ 2 * Nat.card (Subring.center R) := Nat.mul_le_mul_left _ h1
    _ ≤ Nat.card R := h2

/-- In a noncommutative finite local centrally essential ring `R` of order `p ^ n`,
`p ^ 2 ≤ Nat.card (Ring.centralJacobson R)`. -/
theorem IsCentrallyEssential.prime_sq_le_natCard_centralJacobson {R : Type*} [Ring R]
    [IsLocalRing R] [Finite R] [Ring.IsCentrallyEssential R] {p n : ℕ} (hp : p.Prime)
    (hcard : Nat.card R = p ^ n) (hnc : ∃ a b : R, a * b ≠ b * a) :
    p ^ 2 ≤ Nat.card (centralJacobson R) := by
  have h1 : p ≤ Nat.card (centralJacobsonAnnihilator R) := by
    have hbot := IsLocalRing.prime_mul_natCard_le_of_addSubgroup_lt
      (IsCentrallyEssential.bot_lt_centralJacobsonAnnihilator hnc) hp ⟨n, hcard⟩
    simpa using hbot
  have h2 : p * Nat.card (centralJacobsonAnnihilator R) ≤ Nat.card (centralJacobson R) :=
    IsLocalRing.prime_mul_natCard_le_of_addSubgroup_lt
      (IsCentrallyEssential.centralJacobsonAnnihilator_lt_centralJacobson hnc) hp ⟨n, hcard⟩
  calc
    p ^ 2 = p * p := sq p
    _ ≤ p * Nat.card (centralJacobsonAnnihilator R) := Nat.mul_le_mul_left _ h1
    _ ≤ Nat.card (centralJacobson R) := h2

/-- In any noncommutative finite local centrally essential ring `R`,
`3 ≤ Nat.card (Ring.centralJacobson R)`. -/
theorem IsCentrallyEssential.three_le_natCard_centralJacobson {R : Type*} [Ring R] [IsLocalRing R]
    [Finite R] [Ring.IsCentrallyEssential R] (hnc : ∃ a b : R, a * b ≠ b * a) :
    3 ≤ Nat.card (centralJacobson R) := by
  obtain ⟨p, _, n, hp, _, _, _, _, hcard, _, _⟩ :=
    IsLocalRing.exists_card_eq_pow_and_dvd_of_finite R
  have hsq : p ^ 2 ≤ Nat.card (centralJacobson R) :=
    IsCentrallyEssential.prime_sq_le_natCard_centralJacobson hp hcard hnc
  have hp2 : 2 ≤ p := hp.two_le
  have h4 : 4 ≤ p ^ 2 := by nlinarith
  omega

/-- In any noncommutative finite local centrally essential ring `R` of `2`-power order
`Nat.card R = 2 ^ n`, `4 ≤ Nat.card (Ring.centralJacobson R)`. -/
theorem IsCentrallyEssential.four_le_natCard_centralJacobson_of_card_two_pow {R : Type*} [Ring R]
    [IsLocalRing R] [Finite R] [Ring.IsCentrallyEssential R] {n : ℕ}
    (hcard : Nat.card R = 2 ^ n) (hnc : ∃ a b : R, a * b ≠ b * a) :
    4 ≤ Nat.card (centralJacobson R) := by
  simpa using IsCentrallyEssential.prime_sq_le_natCard_centralJacobson Nat.prime_two hcard hnc

end AnnihilatorBounds

/-! ### Right-multiplication map when `|Z₀| = 4` -/

section RightMulFour

private lemma sub_mem_of_card_eq_four_of_card_eq_two {R : Type*} [AddCommGroup R]
    {H K : AddSubgroup R} (hHK : H ≤ K) (hK4 : Nat.card K = 4) (hH2 : Nat.card H = 2)
    {c y : R} (hcK : c ∈ K) (hcH : c ∉ H) (hyK : y ∈ K) (hyH : y ∉ H) :
    y - c ∈ H := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  let H' : AddSubgroup K := H.addSubgroupOf K
  have hH' : Nat.card H' = 2 := by
    rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hHK).toEquiv, hH2]
  have hmul : Nat.card (K ⧸ H') * Nat.card H' = Nat.card K := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H']
  have hq2 : Nat.card (K ⧸ H') = 2 := by rw [hH', hK4] at hmul; omega
  obtain ⟨z, -, hz⟩ := (Nat.card_eq_two_iff' (0 : K ⧸ H')).mp hq2
  have hc0 : (QuotientAddGroup.mk ⟨c, hcK⟩ : K ⧸ H') ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]; exact hcH
  have hy0 : (QuotientAddGroup.mk ⟨y, hyK⟩ : K ⧸ H') ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]; exact hyH
  have hqeq : (QuotientAddGroup.mk ⟨y, hyK⟩ : K ⧸ H') = QuotientAddGroup.mk ⟨c, hcK⟩ :=
    (hz _ hy0).trans (hz _ hc0).symm
  have hsub0 : (QuotientAddGroup.mk ⟨y - c, K.sub_mem hyK hcK⟩ : K ⧸ H') = 0 := by
    have hsub : (⟨y - c, K.sub_mem hyK hcK⟩ : K) = ⟨y, hyK⟩ - ⟨c, hcK⟩ := rfl
    rw [hsub, QuotientAddGroup.mk_sub, sub_eq_zero]
    exact hqeq
  rw [QuotientAddGroup.eq_zero_iff] at hsub0
  exact hsub0

/-- In a noncommutative finite local centrally essential ring `R` with
`Nat.card (Ring.centralJacobson R) = 4`, the subgroup `Ring.centralJacobsonAnnihilator R`
automatically has cardinality `2`. -/
theorem IsCentrallyEssential.natCard_centralJacobsonAnnihilator_eq_two_of_card_eq_four
    {R : Type*} [Ring R] [IsLocalRing R] [Finite R] [Ring.IsCentrallyEssential R]
    (hnc : ∃ a b : R, a * b ≠ b * a) (hZ4 : Nat.card (centralJacobson R) = 4) :
    Nat.card (centralJacobsonAnnihilator R) = 2 := by
  let W := centralJacobsonAnnihilator R
  let Z := centralJacobson R
  let W' : AddSubgroup Z := W.addSubgroupOf Z
  have hW_ge2 : 2 ≤ Nat.card W :=
    IsCentrallyEssential.two_le_natCard_centralJacobsonAnnihilator hnc
  have hWZ : W < Z :=
    IsCentrallyEssential.centralJacobsonAnnihilator_lt_centralJacobson hnc
  have hW' : Nat.card W' = Nat.card W :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hWZ.le).toEquiv
  have hmul : Nat.card (Z ⧸ W') * Nat.card W' = Nat.card Z := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W']
  have hdvd : Nat.card W ∣ 4 := by
    rw [← hZ4, ← hmul, ← hW']
    exact dvd_mul_left _ _
  have hlt : Nat.card W < 4 := by
    have hq_ge2 : 2 ≤ Nat.card (Z ⧸ W') := by
      obtain ⟨x, hxZ, hxW⟩ := IsConcreteLE.exists_of_lt hWZ
      have hne0 : (QuotientAddGroup.mk ⟨x, hxZ⟩ : Z ⧸ W') ≠ 0 := by
        rw [Ne, QuotientAddGroup.eq_zero_iff]; exact hxW
      have hnt : Nontrivial (Z ⧸ W') := ⟨⟨_, 0, hne0⟩⟩
      exact Finite.one_lt_card
    rw [hW', hZ4] at hmul
    nlinarith
  have hle : Nat.card W ≤ 4 := hlt.le
  interval_cases h : Nat.card W <;> simp_all

/-- In a local centrally essential ring `R` with `Nat.card (Ring.centralJacobson R) = 4` and
`Nat.card (Ring.centralJacobsonAnnihilator R) = 2`, right multiplication by any
`c ∈ Ring.centralJacobson R \ Ring.centralJacobsonAnnihilator R` maps `Ring.jacobson R` into
`Ring.centralJacobson R` and sends every `r ∈ Ring.jacobson R \ Ring.centralJacobson R` to a
nonzero element. -/
theorem IsCentrallyEssential.rightMulCentralJacobson_mem_and_ne_zero {R : Type*} [Ring R]
    [IsLocalRing R] [Ring.IsCentrallyEssential R] {c : R} (hcZ : c ∈ centralJacobson R)
    (hcW : c ∉ centralJacobsonAnnihilator R) (hZ4 : Nat.card (centralJacobson R) = 4)
    (hW2 : Nat.card (centralJacobsonAnnihilator R) = 2) :
    ∀ r ∈ Ring.jacobson R, r * c ∈ centralJacobson R ∧ (r ∉ centralJacobson R → r * c ≠ 0) := by
  have hccW : c * c ∈ centralJacobsonAnnihilator R := by
    by_contra hcc
    have hccZ : c * c ∈ centralJacobson R := mul_mem_centralJacobson hcZ hcZ
    have hsubW := sub_mem_of_card_eq_four_of_card_eq_two
      (centralJacobsonAnnihilator_le_centralJacobson R) hZ4 hW2 hcZ hcW hccZ hcc
    have hunit : IsUnit (c - 1) := by
      have h1 : IsUnit (1 - c) := by
        rw [sub_eq_add_neg]
        simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hcZ.2 (-1)
      simpa [neg_sub] using h1.neg
    obtain ⟨u, hu⟩ := hunit
    refine hcW ⟨Ring.mem_leftAnnihilator.mpr fun j hj ↦ ?_, hcZ⟩
    have huc : (u : R) * (c * j) = 0 := by
      have hassoc : (c - 1) * (c * j) = (c * c - c) * j := by noncomm_ring
      rw [hu, hassoc]
      exact Ring.mem_leftAnnihilator.mp hsubW.1 j hj
    calc
      c * j = (↑u⁻¹ : R) * ((u : R) * (c * j)) := by rw [← mul_assoc, u.inv_mul, one_mul]
      _ = 0 := by rw [huc, mul_zero]
  intro r hrJ
  have hrcZ : r * c ∈ centralJacobson R := by
    by_contra hrc
    have hrcJ : r * c ∈ Ring.jacobson R := (Ring.jacobson R).mul_mem_right c hrJ
    have hrcC : r * c ∉ Subring.center R := fun h ↦ hrc ⟨h, hrcJ⟩
    have hrc0 : r * c ≠ 0 := fun h ↦ hrcC (h ▸ Subring.zero_mem _)
    obtain ⟨y, hyC, _, hrcyC, hrcy0⟩ := IsCentrallyEssential.exists_mul_mem_center hrc0
    have hyJ : y ∈ Ring.jacobson R := by
      by_contra hyJ
      rw [TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit, not_not] at hyJ
      obtain ⟨u, rfl⟩ := hyJ
      have huinv : (↑u⁻¹ : R) ∈ Subring.center R := Set.units_inv_mem_center hyC
      have heq : (r * c * (u : R)) * (↑u⁻¹ : R) = r * c := by
        rw [mul_assoc, u.mul_inv, mul_one]
      exact hrcC (heq ▸ Subring.mul_mem _ hrcyC huinv)
    have hyZ : y ∈ centralJacobson R := ⟨hyC, hyJ⟩
    have hyW : y ∉ centralJacobsonAnnihilator R := by
      intro hyW
      have hyrc : y * (r * c) = 0 := Ring.mem_leftAnnihilator.mp hyW.1 (r * c) hrcJ
      have hrcy : r * c * y = 0 := (Subring.mem_center_iff.mp hyC (r * c)).trans hyrc
      exact hrcy0 hrcy
    have hsubW := sub_mem_of_card_eq_four_of_card_eq_two
      (centralJacobsonAnnihilator_le_centralJacobson R) hZ4 hW2 hcZ hcW hyZ hyW
    have hcc_r : r * (c * c) = 0 :=
      (Subring.mem_center_iff.mp hccW.2.1 r).trans
        (Ring.mem_leftAnnihilator.mp hccW.1 r hrJ)
    have hw_rc : (r * c) * (y - c) = 0 :=
      (Subring.mem_center_iff.mp hsubW.2.1 (r * c)).trans
        (Ring.mem_leftAnnihilator.mp hsubW.1 (r * c) hrcJ)
    have hrcy_zero : (r * c) * y = 0 := calc
      (r * c) * y = r * (c * c) + (r * c) * (y - c) := by noncomm_ring
      _ = 0 := by rw [hcc_r, hw_rc, add_zero]
    exact hrcy0 hrcy_zero
  refine ⟨hrcZ, fun hrZ hrc0 ↦ ?_⟩
  obtain ⟨x, hxZ, hxW, _, hrx0⟩ :=
    IsCentrallyEssential.exists_mem_centralJacobson_notMem_annihilator hrJ hrZ
  have hsubW := sub_mem_of_card_eq_four_of_card_eq_two
    (centralJacobsonAnnihilator_le_centralJacobson R) hZ4 hW2 hcZ hcW hxZ hxW
  have hrxw : r * (x - c) = 0 :=
    (Subring.mem_center_iff.mp hsubW.2.1 r).trans
      (Ring.mem_leftAnnihilator.mp hsubW.1 r hrJ)
  have hrx_zero : r * x = 0 := calc
    r * x = r * c + r * (x - c) := by noncomm_ring
    _ = 0 := by rw [hrc0, hrxw, add_zero]
  exact hrx0 hrx_zero

private noncomputable def rightMulHom {R : Type*} [Ring R] {c : R}
    (hL : ∀ r ∈ Ring.jacobson R, r * c ∈ centralJacobson R) :
    Ring.jacobson R →+ centralJacobson R where
  toFun r := ⟨r.1 * c, hL r.1 r.2⟩
  map_zero' := Subtype.ext (zero_mul c)
  map_add' r₁ r₂ := Subtype.ext (add_mul r₁.1 r₂.1 c)

private lemma rightMulHom_card_bounds {R : Type*} [Ring R] {c : R}
    (hZ4 : Nat.card (centralJacobson R) = 4)
    (hL : ∀ r ∈ Ring.jacobson R, r * c ∈ centralJacobson R ∧ (r ∉ centralJacobson R → r * c ≠ 0)) :
    Nat.card (Ring.jacobson R) =
      Nat.card (rightMulHom (fun r hr ↦ (hL r hr).1)).range *
        Nat.card (rightMulHom (fun r hr ↦ (hL r hr).1)).ker ∧
      Nat.card (rightMulHom (fun r hr ↦ (hL r hr).1)).range ≤ 4 ∧
      Nat.card (rightMulHom (fun r hr ↦ (hL r hr).1)).ker ≤ 4 := by
  have : Finite (centralJacobson R) := Nat.finite_of_card_ne_zero (by omega)
  let φ := rightMulHom (fun r hr ↦ (hL r hr).1)
  have hq : Nat.card (Ring.jacobson R ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have hmul : Nat.card (Ring.jacobson R) = Nat.card φ.range * Nat.card φ.ker := by
    rw [← hq]
    exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have hinj : Function.Injective (fun r : φ.ker ↦
      (⟨r.1.1, by
        by_contra hrZ
        have hmem : r.1.1 * c = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp r.2)
        exact (hL r.1.1 r.1.2).2 hrZ hmem⟩ : centralJacobson R)) :=
    fun a b hab ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : centralJacobson R ↦ (z : R)) hab))
  have hker_le : Nat.card φ.ker ≤ 4 :=
    (Nat.card_le_card_of_injective _ hinj).trans hZ4.le
  have hrange_le : Nat.card φ.range ≤ 4 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hZ4.le
  exact ⟨hmul, hrange_le, hker_le⟩

private lemma natCard_jacobson_eq_four_of_comm {R : Type*} [Ring R]
    (hZ4 : Nat.card (centralJacobson R) = 4) (hcomm : ∀ a b : R, a * b = b * a) :
    Nat.card (Ring.jacobson R) = 4 := by
  have hZeqJ : centralJacobson R = (Ring.jacobson R).toAddSubgroup := by
    ext x
    simp [Subring.mem_center_iff.mpr fun g ↦ hcomm g x]
  change Nat.card (Ring.jacobson R).toAddSubgroup = 4
  rw [← hZeqJ, hZ4]

/-- In any finite local centrally essential ring `R` with `Nat.card (Ring.centralJacobson R) = 4`,
the Jacobson radical satisfies `Nat.card (Ring.jacobson R) ≤ 16`. -/
theorem IsCentrallyEssential.natCard_jacobson_le_sixteen_of_card_centralJacobson_eq_four
    {R : Type*} [Ring R] [IsLocalRing R] [Finite R] [Ring.IsCentrallyEssential R]
    (hZ4 : Nat.card (centralJacobson R) = 4) :
    Nat.card (Ring.jacobson R) ≤ 16 := by
  by_cases hnc : ∃ a b : R, a * b ≠ b * a
  · have hW2 :=
      IsCentrallyEssential.natCard_centralJacobsonAnnihilator_eq_two_of_card_eq_four hnc hZ4
    obtain ⟨c, hcZ, hcW⟩ :=
      IsConcreteLE.exists_of_lt
        (IsCentrallyEssential.centralJacobsonAnnihilator_lt_centralJacobson hnc)
    have hL :=
      IsCentrallyEssential.rightMulCentralJacobson_mem_and_ne_zero hcZ hcW hZ4 hW2
    obtain ⟨hmul, hrange_le, hker_le⟩ := rightMulHom_card_bounds hZ4 hL
    rw [hmul]
    nlinarith
  · push Not at hnc
    rw [natCard_jacobson_eq_four_of_comm hZ4 hnc]
    decide

/-- In any finite local centrally essential ring `R` with `Nat.card (Ring.centralJacobson R) = 4`,
the Jacobson radical cannot have cardinality `16`. -/
theorem IsCentrallyEssential.natCard_jacobson_ne_sixteen_of_card_centralJacobson_eq_four
    {R : Type*} [Ring R] [IsLocalRing R] [Finite R] [Ring.IsCentrallyEssential R]
    (hZ4 : Nat.card (centralJacobson R) = 4) :
    Nat.card (Ring.jacobson R) ≠ 16 := by
  intro hJ16
  by_cases hnc : ∃ a b : R, a * b ≠ b * a
  · have hW2 :=
      IsCentrallyEssential.natCard_centralJacobsonAnnihilator_eq_two_of_card_eq_four hnc hZ4
    obtain ⟨c, hcZ, hcW⟩ :=
      IsConcreteLE.exists_of_lt
        (IsCentrallyEssential.centralJacobsonAnnihilator_lt_centralJacobson hnc)
    have hL :=
      IsCentrallyEssential.rightMulCentralJacobson_mem_and_ne_zero hcZ hcW hZ4 hW2
    let φ := rightMulHom (fun r hr ↦ (hL r hr).1)
    obtain ⟨hmul, hrange_le, hker_le⟩ := rightMulHom_card_bounds hZ4 hL
    change Nat.card (Ring.jacobson R) = Nat.card φ.range * Nat.card φ.ker at hmul
    rw [hJ16] at hmul
    have hrange4 : Nat.card φ.range = 4 := by nlinarith
    have : Fintype φ.range := Fintype.ofFinite φ.range
    have : Fintype (centralJacobson R) := Fintype.ofFinite (centralJacobson R)
    have hcard_eq : Fintype.card φ.range = Fintype.card (centralJacobson R) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hrange4, hZ4]
    have hbij : Function.Bijective (Subtype.val : φ.range → centralJacobson R) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard_eq⟩
    obtain ⟨⟨_, u, hu⟩, huc⟩ := hbij.2 ⟨c, hcZ⟩
    have huc_val : u.1 * c = c := congrArg (fun z : centralJacobson R ↦ (z : R)) (hu.trans huc)
    have h1uc : (1 - u.1) * c = 0 := by rw [sub_mul, one_mul, huc_val, sub_self]
    have hunit : IsUnit (1 - u.1) := by
      rw [sub_eq_add_neg]
      simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp u.2 (-1)
    obtain ⟨v, hv⟩ := hunit
    have hc0 : c = 0 := calc
      c = (↑v⁻¹ : R) * ((v : R) * c) := by rw [← mul_assoc, v.inv_mul, one_mul]
      _ = (↑v⁻¹ : R) * ((1 - u.1) * c) := by rw [hv]
      _ = 0 := by rw [h1uc, mul_zero]
    exact hcW (hc0 ▸ (centralJacobsonAnnihilator R).zero_mem)
  · push Not at hnc
    rw [natCard_jacobson_eq_four_of_comm hZ4 hnc] at hJ16
    omega

end RightMulFour

/-! ### Concrete domain and separation witnesses -/

section Witnesses

/-- `ZMod 4` is a finite local commutative centrally essential ring with
`Nat.card (PaperLib.Ring.centralJacobson (ZMod 4)) = 2 < 3`, demonstrating that `3 ≤ Nat.card Z₀`
fails for commutative rings. -/
private theorem isCentrallyEssential_zmod_four_witness :
    Finite (ZMod 4) ∧
      IsLocalRing (ZMod 4) ∧
      Ring.IsCentrallyEssential (ZMod 4) ∧
      Nat.card (centralJacobson (ZMod 4)) = 2 ∧
      Nat.card (centralJacobson (ZMod 4)) < 3 ∧
      (∀ x y : ZMod 4, x * y = y * x) := by
  obtain ⟨hloc, _, _, hjac, hcomm⟩ := IsLocalRing.zmod_four_finite_local_witness
  have hZeqJ : centralJacobson (ZMod 4) = (Ring.jacobson (ZMod 4)).toAddSubgroup := by
    ext x
    simp
  have hcard2 : Nat.card (centralJacobson (ZMod 4)) = 2 := by
    rw [hZeqJ]
    exact hjac
  exact ⟨inferInstance, hloc, inferInstance, hcard2, by omega, hcomm⟩

/-- `ZMod 2 × ZMod 2` is a finite centrally essential non-local ring decomposing into two finite
local centrally essential factors. -/
theorem isCentrallyEssential_prod_zmod_two_decomp :
    Finite (ZMod 2 × ZMod 2) ∧
      Ring.IsCentrallyEssential (ZMod 2 × ZMod 2) ∧
      ¬ IsLocalRing (ZMod 2 × ZMod 2) ∧
      ∃ (b : Fin 2 → ZMod 2 × ZMod 2) (hb : CompleteOrthogonalIdempotents b),
        (∀ i, IsLocalRing (hb.idem i).Corner ∧ Finite (hb.idem i).Corner ∧
          Ring.IsCentrallyEssential (hb.idem i).Corner) ∧
        Nonempty ((ZMod 2 × ZMod 2) ≃+* ∀ i, (hb.idem i).Corner) := by
  have hnotloc : ¬ IsLocalRing (ZMod 2 × ZMod 2) := by
    intro hloc
    have he : IsIdempotentElem ((1, 0) : ZMod 2 × ZMod 2) :=
      Prod.ext (mul_one 1) (mul_zero 0)
    rcases he.eq_zero_or_eq_one_of_isLocalRing with h0 | h1
    · exact one_ne_zero (congrArg Prod.fst h0)
    · exact zero_ne_one (congrArg Prod.snd h1)
  let b : Fin 2 → ZMod 2 × ZMod 2 := fun i ↦ if i = 0 then (1, 0) else (0, 1)
  have hb : CompleteOrthogonalIdempotents b := by
    rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [b]
    · simp [Fin.sum_univ_two, b]
  have hloc : ∀ i, IsLocalRing (hb.idem i).Corner := fun i ↦ by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    fin_cases i
    · let e : (hb.idem 0).Corner ≃+* ZMod 2 :=
        { toFun := fun x ↦ x.1.1
          invFun := fun a ↦ ⟨(a, 0), (a, 0), by simp [b]⟩
          left_inv := fun x ↦ Subtype.ext <| Prod.ext rfl <| by
            have hx := (hb.idem 0).corner_val_mul x
            simpa [b] using congrArg Prod.snd hx
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      exact e.symm.isLocalRing
    · let e : (hb.idem 1).Corner ≃+* ZMod 2 :=
        { toFun := fun x ↦ x.1.2
          invFun := fun a ↦ ⟨(0, a), (0, a), by simp [b]⟩
          left_inv := fun x ↦ Subtype.ext <| Prod.ext (by
            have hx := (hb.idem 1).corner_val_mul x
            simpa [b] using congrArg Prod.fst hx) rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      exact e.symm.isLocalRing
  have hce : ∀ i, Ring.IsCentrallyEssential (hb.idem i).Corner := fun i ↦ by
    fin_cases i
    · refine IsIdempotentElem.isCentrallyEssential_corner (hb.idem 0) (Subring.mem_center_iff.mpr
        fun g ↦ mul_comm g (b 0)) ?_
      intro h0
      exact one_ne_zero (α := ZMod 2) (congrArg Prod.fst h0)
    · refine IsIdempotentElem.isCentrallyEssential_corner (hb.idem 1) (Subring.mem_center_iff.mpr
        fun g ↦ mul_comm g (b 1)) ?_
      intro h0
      exact one_ne_zero (α := ZMod 2) (congrArg Prod.snd h0)
  exact ⟨inferInstance, inferInstance, hnotloc, b, hb,
    fun i ↦ ⟨hloc i, Subtype.finite, hce i⟩, ⟨hb.ringEquivOfComm⟩⟩

end Witnesses

end Ring

end PaperLib
