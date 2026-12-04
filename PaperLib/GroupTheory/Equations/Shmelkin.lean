module

public import PaperLib.GroupTheory.Equations.Nonsingular
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Shmel'kin's Theorem for Systems of Equations over Nilpotent Groups

Develops prime-to-`p` divisibility (`Group.IsPrimeToPDivisible` / `AddGroup.IsPrimeToPDivisible`),
normalizer-condition center and quotient permanence for nilpotent groups, finite integer matrix
inversion via the cokernel `Q := (J → ℤ) ⧸ LinearMap.range M.mulVecLin`, the central perturbation
formula on `GX G I`, and all three cases of Shmel'kin's theorem (`[Sh67]`):

1. Every finite non-singular system over a divisible torsion-free nilpotent group is solvable in
   `G`, and square non-singular systems over a torsion-free nilpotent group have at most one
   solution (hence a unique solution when `G` is divisible).
2. Every finite unimodular system over a nilpotent group is solvable in `G`, and square unimodular
   systems have a unique solution in `G`.
3. For a prime `p`, every finite `p`-nonsingular system over a `p'`-torsion-free, `p'`-divisible
   nilpotent group is solvable in `G`, and square `p`-nonsingular systems over a `p'`-torsion-free
   nilpotent group have at most one solution (hence a unique solution under `p'`-divisibility).

We also instantiate all three cases on nonabelian nilpotent groups (`TauCeti.HeisenbergGroup ℚ`,
`TauCeti.HeisenbergGroup ℤ`, `TauCeti.HeisenbergGroup (ZMod 2)`) and give an explicit non-square
counterexample (`card J < card I`) where uniqueness fails.

## Main declarations

* `Group.IsPrimeToPDivisible`, `AddGroup.IsPrimeToPDivisible`, `IsPGroup.isPrimeToPDivisible`,
  `Group.IsPrimeToPDivisible.exists_pow_eq_of_not_dvd`,
  `Group.IsPrimeToPTorsionFree.eq_one_of_pow_eq_one_of_not_dvd`.
* `Group.IsNilpotent.mem_center_of_pow_mem_center`,
  `Group.IsNilpotent.isMulTorsionFree_quotient_center`,
  `Group.IsNilpotent.isPrimeToPTorsionFree_quotient_center`, `CommGroup.IsDivisible.quotient`,
  `CommGroup.IsDivisible.center_of_isMulTorsionFree`, `Group.IsPrimeToPDivisible.quotient`,
  `Group.IsPrimeToPDivisible.center_of_isPrimeToPTorsionFree`.
* `Matrix.finite_quotient_range_mulVecLin`, `Matrix.exists_mul_eq_natCard_smul_one`,
  `Matrix.not_dvd_natCard_quotient_range_mulVecLin`,
  `Matrix.exists_mul_eq_smul_one_of_linearIndependent_rat`,
  `Matrix.exists_mul_eq_smul_one_of_linearIndependent_zmod`,
  `Matrix.exists_mul_eq_one_of_forall_linearIndependent_zmod`,
  `Matrix.mul_eq_smul_one_comm_of_card_eq`.
* `TauCeti.GroupAlgGeom.eval_mul_center`.
* `TauCeti.GroupAlgGeom.IsNonsingular` / `IsNonsingularSystem`
  (`.isSolvableIn_of_isNilpotent_isDivisible_isMulTorsionFree`,
  `.eq_of_mem_V_of_isNilpotent_isMulTorsionFree`,
  `.existsUnique_of_isNilpotent_isDivisible_isMulTorsionFree`),
  `TauCeti.GroupAlgGeom.IsUnimodular` / `IsUnimodularSystem`
  (`.isSolvableIn_of_isNilpotent`, `.eq_of_mem_V_of_isNilpotent`, `.existsUnique_of_isNilpotent`),
  `TauCeti.GroupAlgGeom.IsPNonsingular` / `IsPNonsingularSystem`
  (`.isSolvableIn_of_isNilpotent_isPrimeToP`, `.eq_of_mem_V_of_isNilpotent_isPrimeToP`,
  `.existsUnique_of_isNilpotent_isPrimeToP`).
* `TauCeti.GroupAlgGeom.shmelkin_heisenbergRat_mikheenkoWords`,
  `TauCeti.GroupAlgGeom.shmelkin_heisenbergInt_unimodular`,
  `TauCeti.GroupAlgGeom.shmelkin_heisenbergZModTwo_mikheenkoWords`,
  `TauCeti.GroupAlgGeom.not_unique_nonSquare_multiplicativeRat`.
-/

@[expose] public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

open Monoid.Coprod Subgroup
open scoped commutatorElement IsMulCommutative

/-! ### 1. Prime-to-`p` Divisibility and Torsion-Freeness Utilities -/

section PrimeToPDivisible

/-- A group `G` is **$p'$-divisible** (`p : ℕ`) if every element has a `q`-th root for every
prime `q ≠ p`. -/
@[to_additive
  /-- An additive group `G` is **$p'$-divisible** (`p : ℕ`) if every element is `q`-divisible for
  every prime `q ≠ p`. -/]
def Group.IsPrimeToPDivisible (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ p → ∀ g : G, ∃ x : G, x ^ q = g

/-- Definitional formula for `Group.IsPrimeToPDivisible`. -/
@[to_additive /-- Definitional formula for `AddGroup.IsPrimeToPDivisible`. -/]
lemma Group.isPrimeToPDivisible_def (p : ℕ) (G : Type*) [Group G] :
    Group.IsPrimeToPDivisible p G =
      (∀ q : ℕ, q.Prime → q ≠ p → ∀ g : G, ∃ x : G, x ^ q = g) := rfl

/-- Characterization of `Group.IsPrimeToPDivisible p G`. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `AddGroup.IsPrimeToPDivisible p G`. -/]
lemma Group.isPrimeToPDivisible_iff {p : ℕ} {G : Type*} [Group G] :
    Group.IsPrimeToPDivisible p G ↔ ∀ q : ℕ, q.Prime → q ≠ p → ∀ g : G, ∃ x : G, x ^ q = g :=
  Iff.rfl

/-- `Multiplicative A` is $p'$-divisible if and only if `A` is additively $p'$-divisible. -/
theorem Group.isPrimeToPDivisible_multiplicative_iff {p : ℕ} {A : Type*} [AddGroup A] :
    Group.IsPrimeToPDivisible p (Multiplicative A) ↔ AddGroup.IsPrimeToPDivisible p A := by
  simp only [Group.isPrimeToPDivisible_iff, AddGroup.isPrimeToPDivisible_iff]
  refine ⟨fun h q hq hqp a ↦ ?_, fun h q hq hqp g ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h q hq hqp (Multiplicative.ofAdd a)
    exact ⟨Multiplicative.toAdd x, Multiplicative.ofAdd.injective hx⟩
  · obtain ⟨x, hx⟩ := h q hq hqp (Multiplicative.toAdd g)
    exact ⟨Multiplicative.ofAdd x, Multiplicative.toAdd.injective hx⟩

/-- `Additive G` is additively $p'$-divisible if and only if `G` is $p'$-divisible. -/
theorem AddGroup.isPrimeToPDivisible_additive_iff {p : ℕ} {G : Type*} [Group G] :
    AddGroup.IsPrimeToPDivisible p (Additive G) ↔ Group.IsPrimeToPDivisible p G := by
  simp only [AddGroup.isPrimeToPDivisible_iff, Group.isPrimeToPDivisible_iff]
  refine ⟨fun h q hq hqp g ↦ ?_, fun h q hq hqp a ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h q hq hqp (Additive.ofMul g)
    exact ⟨Additive.toMul x, Additive.ofMul.injective hx⟩
  · obtain ⟨x, hx⟩ := h q hq hqp (Additive.toMul a)
    exact ⟨Additive.ofMul x, Additive.toMul.injective hx⟩

/-- Every subsingleton group is $p'$-divisible. -/
@[to_additive /-- Every subsingleton additive group is $p'$-divisible. -/]
theorem Group.IsPrimeToPDivisible.of_subsingleton (p : ℕ) (G : Type*) [Group G] [Subsingleton G] :
    Group.IsPrimeToPDivisible p G := fun _ _ _ g ↦ ⟨1, Subsingleton.elim _ g⟩

/-- Prime-to-$p$ divisibility passes forward along surjective group homomorphisms. -/
@[to_additive
  /-- Additive prime-to-$p$ divisibility passes forward along surjective additive
  homomorphisms. -/]
theorem Group.IsPrimeToPDivisible.of_surjective {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : Group.IsPrimeToPDivisible p G) {f : G →* H} (hf : Function.Surjective f) :
    Group.IsPrimeToPDivisible p H := fun q hq hqp h ↦ by
  obtain ⟨g, rfl⟩ := hf h
  obtain ⟨x, rfl⟩ := hG q hq hqp g
  exact ⟨f x, (map_pow f x q).symm⟩

/-- Every quotient of a $p'$-divisible group is $p'$-divisible. -/
@[to_additive /-- Every quotient of a $p'$-divisible additive group is $p'$-divisible. -/]
theorem Group.IsPrimeToPDivisible.quotient {p : ℕ} {G : Type*} [Group G]
    (hG : Group.IsPrimeToPDivisible p G) (N : Subgroup G) [N.Normal] :
    Group.IsPrimeToPDivisible p (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk'_surjective N)

/-- Multiplicative isomorphisms preserve and reflect $p'$-divisibility. -/
@[to_additive /-- Additive isomorphisms preserve and reflect $p'$-divisibility. -/]
theorem MulEquiv.isPrimeToPDivisible_iff {p : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsPrimeToPDivisible p G ↔ Group.IsPrimeToPDivisible p H :=
  ⟨fun hG ↦ hG.of_surjective (f := e.toMonoidHom) e.surjective,
    fun hH ↦ hH.of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

/-- Every divisible group (`CommGroup.IsDivisible`) is $p'$-divisible for every `p : ℕ`. -/
theorem CommGroup.IsDivisible.isPrimeToPDivisible (p : ℕ) {G : Type*} [Group G]
    [CommGroup.IsDivisible G] : Group.IsPrimeToPDivisible p G := fun q hq _ g ↦
  CommGroup.IsDivisible.exists_pow_eq g q hq.pos

/-- Every divisible additive commutative group is additively $p'$-divisible for every `p : ℕ`. -/
theorem PaperLib.AddCommGroup.IsDivisible.isPrimeToPDivisible (p : ℕ) {A : Type*} [AddCommGroup A]
    [PaperLib.AddCommGroup.IsDivisible A] : AddGroup.IsPrimeToPDivisible p A := fun q hq _ a ↦
  PaperLib.AddCommGroup.IsDivisible.exists_nsmul_eq a q hq.pos

/-- For prime `p`, every `p`-group is $p'$-divisible via Bézout's identity. -/
@[to_additive
  /-- For prime `p`, every additive `p`-group is $p'$-divisible via Bézout's identity. -/]
theorem IsPGroup.isPrimeToPDivisible {p : ℕ} {G : Type*} [Group G] (hp : p.Prime)
    (hG : IsPGroup p G) : Group.IsPrimeToPDivisible p G := fun q hq hqp g ↦ by
  obtain ⟨k, hk⟩ := hG g
  have hcop : Nat.Coprime q (p ^ k) := ((Nat.coprime_primes hq hp).mpr hqp).pow_right k
  have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q (p ^ k) + (p ^ k : ℕ) * Nat.gcdB q (p ^ k) := by
    have h := Nat.gcd_eq_gcd_ab q (p ^ k); rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  refine ⟨g ^ Nat.gcdA q (p ^ k), ?_⟩
  calc (g ^ Nat.gcdA q (p ^ k)) ^ q
      = (g ^ Nat.gcdA q (p ^ k)) ^ (q : ℤ) := (zpow_natCast _ q).symm
    _ = g ^ ((q : ℤ) * Nat.gcdA q (p ^ k)) := by rw [← zpow_mul, mul_comm]
    _ = g ^ ((1 : ℤ) - (p ^ k : ℕ) * Nat.gcdB q (p ^ k)) := by
        congr 1; exact eq_sub_of_add_eq hbez.symm
    _ = g ^ (1 : ℤ) * (g ^ (p ^ k : ℕ)) ^ (-Nat.gcdB q (p ^ k)) := by
        rw [sub_eq_add_neg, zpow_add, ← mul_neg, zpow_mul, zpow_natCast]
    _ = g := by rw [zpow_one, hk, one_zpow, mul_one]

/-- In a $p'$-divisible group, every element has a `d`-th root for any positive `d` not divisible
by `p`. -/
@[to_additive /-- In an additively $p'$-divisible group, every element is `d`-divisible for any
positive `d` not divisible by `p`. -/]
theorem Group.IsPrimeToPDivisible.exists_pow_eq_of_not_dvd {p : ℕ} {G : Type*} [Group G]
    (hG : Group.IsPrimeToPDivisible p G) {d : ℕ} (hd : 0 < d) (hnd : ¬ p ∣ d) (g : G) :
    ∃ x : G, x ^ d = g := by
  induction d using Nat.strong_induction_on generalizing g with
  | ind d ih =>
    by_cases hd1 : d = 1
    · exact ⟨g, by rw [hd1, pow_one]⟩
    · obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd hd1
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd
      have hqp : q ≠ p := fun h ↦ hnd (h ▸ dvd_mul_right q m)
      have hnd_m : ¬ p ∣ m := fun h ↦ hnd (dvd_mul_of_dvd_right h q)
      obtain ⟨z, hz⟩ := hG q hq hqp g
      obtain ⟨x, hx⟩ := ih m (lt_mul_of_one_lt_left hm_pos hq.one_lt) hm_pos hnd_m z
      exact ⟨x, by rw [mul_comm, pow_mul, hx, hz]⟩

/-- In a $p'$-torsion-free group, any element whose `d`-th power is `1` for positive `d` not
divisible by `p` must equal `1`. -/
@[to_additive /-- In an additively $p'$-torsion-free group, any element annihilated by positive `d`
not divisible by `p` must equal `0`. -/]
theorem Group.IsPrimeToPTorsionFree.eq_one_of_pow_eq_one_of_not_dvd {p : ℕ} {G : Type*} [Group G]
    (hG : Group.IsPrimeToPTorsionFree p G) {d : ℕ} (hd : 0 < d) (hnd : ¬ p ∣ d) {x : G}
    (hx : x ^ d = 1) : x = 1 := by
  by_contra hx1
  have hdvd : orderOf x ∣ d := orderOf_dvd_of_pow_eq_one hx
  rcases hG x hx1 with h0 | ⟨k, hk⟩
  · rw [h0, zero_dvd_iff] at hdvd; exact hd.ne' hdvd
  · rcases eq_or_ne k 0 with rfl | hk0
    · exact hx1 (orderOf_eq_one_iff.mp (by simpa using hk))
    · exact hnd ((dvd_pow_self p hk0).trans (hk ▸ hdvd))

end PrimeToPDivisible

/-! ### 2. Normalizer-Condition Center and Quotient Permanence in Nilpotent Groups -/

section NilpotentQuotientCenter

/-- In a nilpotent group, if `∀ x : G, x ^ q = 1 → x = 1` and `y ^ q ∈ Subgroup.center G`, then
`y ∈ Subgroup.center G`. -/
@[to_additive /-- In a nilpotent additive group, if `∀ x : G, q • x = 0 → x = 0` and
`q • y ∈ AddSubgroup.center G`, then `y ∈ AddSubgroup.center G`. -/]
theorem Group.IsNilpotent.mem_center_of_pow_mem_center {G : Type*} [Group G] [Group.IsNilpotent G]
    {q : ℕ} (hq : ∀ x : G, x ^ q = 1 → x = 1) {y : G} (hy : y ^ q ∈ Subgroup.center G) :
    y ∈ Subgroup.center G := by
  by_contra hyc
  let C : Subgroup G := Subgroup.centralizer ({y} : Set G)
  have hC_ne : C ≠ ⊤ := fun htop ↦ hyc (Subgroup.mem_center_iff.mpr fun g ↦
    (Subgroup.mem_centralizer_iff.mp (htop ▸ Subgroup.mem_top g) y rfl).symm)
  obtain ⟨h, hhN, hhC⟩ := IsConcreteLE.exists_of_lt
    (Group.normalizerCondition_of_isNilpotent C (lt_top_iff_ne_top.mpr hC_ne))
  have hconjC : h * y * h⁻¹ ∈ C := ((Subgroup.mem_normalizer_iff.mp hhN) y).mp
    (Subgroup.mem_centralizer_iff.mpr fun _ h1 ↦ h1 ▸ rfl)
  have hcomm : Commute y⁻¹ (h * y * h⁻¹) :=
    (show Commute y (h * y * h⁻¹) from Subgroup.mem_centralizer_iff.mp hconjC y rfl).inv_left
  have hpow : (y⁻¹ * (h * y * h⁻¹)) ^ q = 1 := by
    rw [hcomm.mul_pow, inv_pow, conj_pow, Subgroup.mem_center_iff.mp hy h, mul_inv_cancel_right,
      inv_mul_cancel]
  have heq : y = h * y * h⁻¹ := inv_mul_eq_one.mp (hq _ hpow)
  have hyh : h * y = y * h := by
    calc h * y = (h * y * h⁻¹) * h := by rw [inv_mul_cancel_right]
      _ = y * h := by rw [← heq]
  exact hhC (Subgroup.mem_centralizer_iff.mpr fun _ hz ↦ hz ▸ hyh.symm)

/-- The quotient of a torsion-free nilpotent group by its center is torsion-free. -/
@[to_additive /-- The quotient of a torsion-free nilpotent additive group by its center is
additively torsion-free. -/]
theorem Group.IsNilpotent.isMulTorsionFree_quotient_center {G : Type*} [Group G]
    [Group.IsNilpotent G] [IsMulTorsionFree G] :
    IsMulTorsionFree (G ⧸ Subgroup.center G) := by
  refine IsMulTorsionFree.of_not_isOfFinOrder fun a ha ha_fin ↦ ha ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨q, hq_pos, hq_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp ha_fin
  have hyq : y ^ q ∈ Subgroup.center G := by
    rwa [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow (Subgroup.center G)]
  have hq_inj : ∀ x : G, x ^ q = 1 → x = 1 := fun x hx ↦
    eq_of_pow_eq_pow_of_commute hq_pos.ne' (Commute.one_right x) (by simpa using hx)
  exact (QuotientGroup.eq_one_iff y).mpr (Group.IsNilpotent.mem_center_of_pow_mem_center hq_inj hyq)

/-- For prime `p`, the quotient of a $p'$-torsion-free nilpotent group by its center is
$p'$-torsion-free. -/
@[to_additive /-- For prime `p`, the quotient of a $p'$-torsion-free nilpotent additive group
by its center is $p'$-torsion-free. -/]
theorem Group.IsNilpotent.isPrimeToPTorsionFree_quotient_center {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Group.IsNilpotent G] (hG : Group.IsPrimeToPTorsionFree p G) :
    Group.IsPrimeToPTorsionFree p (G ⧸ Subgroup.center G) := by
  rw [Group.isPrimeToPTorsionFree_iff_forall_orderOf_ne_prime hp]
  intro q hq hqp a ha
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
  have haq : (QuotientGroup.mk y : G ⧸ Subgroup.center G) ^ q = 1 := ha ▸ pow_orderOf_eq_one _
  have hyq : y ^ q ∈ Subgroup.center G := by
    rwa [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow (Subgroup.center G)]
  have hnd : ¬ p ∣ q := fun hdvd ↦
    hqp (((Nat.dvd_prime hq).mp hdvd).resolve_left hp.ne_one).symm
  have hyc := Group.IsNilpotent.mem_center_of_pow_mem_center
    (fun _ hx ↦ hG.eq_one_of_pow_eq_one_of_not_dvd hq.pos hnd hx) hyq
  have ha1 : (QuotientGroup.mk y : G ⧸ Subgroup.center G) = 1 :=
    (QuotientGroup.eq_one_iff y).mpr hyc
  rw [ha1, orderOf_one] at ha; exact hq.ne_one ha.symm

/-- Any quotient of a divisible group (`CommGroup.IsDivisible`) is divisible. -/
theorem CommGroup.IsDivisible.quotient {G : Type*} [Group G] [CommGroup.IsDivisible G]
    (N : Subgroup G) [N.Normal] : CommGroup.IsDivisible (G ⧸ N) where
  exists_pow_eq q n hn := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := CommGroup.IsDivisible.exists_pow_eq g n hn
    exact ⟨QuotientGroup.mk x, (QuotientGroup.mk_pow N x n).symm⟩

/-- The center of a divisible torsion-free nilpotent group is divisible. -/
theorem CommGroup.IsDivisible.center_of_isMulTorsionFree {G : Type*} [Group G]
    [Group.IsNilpotent G] [CommGroup.IsDivisible G] [IsMulTorsionFree G] :
    CommGroup.IsDivisible (Subgroup.center G) where
  exists_pow_eq z n hn := by
    obtain ⟨x, hxn⟩ := CommGroup.IsDivisible.exists_pow_eq z.1 n hn
    have hxc : x ∈ Subgroup.center G := Group.IsNilpotent.mem_center_of_pow_mem_center
      (fun a ha ↦ eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right a) (by simpa using ha))
      (hxn.symm ▸ z.2)
    exact ⟨⟨x, hxc⟩, Subtype.ext hxn⟩

/-- The center of a $p'$-divisible $p'$-torsion-free nilpotent group is $p'$-divisible. -/
@[to_additive /-- The center of a $p'$-divisible $p'$-torsion-free nilpotent additive group is
$p'$-divisible. -/]
theorem Group.IsPrimeToPDivisible.center_of_isPrimeToPTorsionFree {p : ℕ} {G : Type*} [Group G]
    [Group.IsNilpotent G] (hdiv : Group.IsPrimeToPDivisible p G)
    (htf : Group.IsPrimeToPTorsionFree p G) :
    Group.IsPrimeToPDivisible p (Subgroup.center G) := fun q hq hqp z ↦ by
  obtain ⟨x, hxq⟩ := hdiv q hq hqp z.1
  have h_inj : ∀ a : G, a ^ q = 1 → a = 1 := fun a ha ↦ by
    by_contra ha1
    have hdvd : orderOf a ∣ q := orderOf_dvd_of_pow_eq_one ha
    rcases htf a ha1 with h0 | ⟨k, hk⟩
    · rw [h0, zero_dvd_iff] at hdvd; exact hq.ne_zero hdvd
    · have hk0 : k ≠ 0 := fun h0 ↦ ha1 (orderOf_eq_one_iff.mp (by simpa [h0] using hk))
      have hord : orderOf a = q :=
        ((Nat.dvd_prime hq).mp hdvd).resolve_left (fun h1 ↦ ha1 (orderOf_eq_one_iff.mp h1))
      have hpk_q : p ^ k = q := hk.symm.trans hord
      have hpq : p = q :=
        ((Nat.dvd_prime hq).mp ((dvd_pow_self p hk0).trans hpk_q.dvd)).resolve_left
          fun hp1 ↦ by simp [hp1] at hpk_q; exact hq.ne_one hpk_q.symm
      exact hqp hpq.symm
  exact ⟨⟨x, Group.IsNilpotent.mem_center_of_pow_mem_center h_inj (hxq.symm ▸ z.2)⟩,
    Subtype.ext hxq⟩

end NilpotentQuotientCenter

/-! ### 3. Finite Integer Matrix Inversion via Cokernel Order -/

namespace Matrix

private theorem exists_right_mul_eq_one_of_field {F J I : Type*} [Field F] [Finite J]
    [Fintype I] [DecidableEq J] (M : Matrix J I F) (hM : LinearIndependent F M.row) :
    ∃ B : Matrix I J F, M * B = 1 := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  have hinj : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro c₁ c₂ hc; rw [← sub_eq_zero, ← map_sub] at hc; ext j
    have hrow : ∑ k : J, (c₁ - c₂) k • M.row k = 0 := by
      ext i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row_apply, mulVecLin_apply,
        mulVec, dotProduct, transpose_apply, mul_comm, Pi.zero_apply] using congrFun hc i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hM (c₁ - c₂) hrow j)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective Mᵀ.mulVecLin hinj
  refine ⟨Matrix.of fun i j ↦ L (Pi.single i 1) j, ?_⟩
  ext j₁ j₂
  have hj₁ : (∑ i : I, M j₁ i • Pi.single i (1 : F)) = Mᵀ *ᵥ Pi.single j₁ (1 : F) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mulVec, dotProduct, transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq]
  have hL_apply : L (Mᵀ *ᵥ Pi.single j₁ (1 : F)) = Pi.single j₁ (1 : F) :=
    LinearMap.congr_fun hL (Pi.single j₁ (1 : F))
  have hsum : (∑ i : I, M j₁ i * L (Pi.single i 1) j₂) =
      (L (∑ i : I, M j₁ i • Pi.single i (1 : F))) j₂ := by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  change (∑ i : I, M j₁ i * L (Pi.single i 1) j₂) = (1 : Matrix J J F) j₁ j₂
  rw [hsum, hj₁, hL_apply, Pi.single_apply, Matrix.one_apply]
  simp only [eq_comm]

private theorem linearIndependent_rat_of_linearIndependent_zmod {J I : Type*} [Finite J]
    [Finite I] {p : ℕ} (hp : p.Prime) (M : Matrix J I ℤ)
    (hM : LinearIndependent (ZMod p) (fun j ↦ (M.map (Int.cast : ℤ → ZMod p)).row j)) :
    LinearIndependent ℚ (fun j ↦ (M.map (Int.cast : ℤ → ℚ)).row j) := by
  let _ : Fintype J := Fintype.ofFinite J
  let _ : Fintype I := Fintype.ofFinite I
  have _ : Fact p.Prime := ⟨hp⟩
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne; push Not at hne
  obtain ⟨j₀, hcj₀⟩ := hne
  let D : ℕ := ∏ j : J, (c j).den
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (c j).den_pos).ne'
  let a : J → ℤ := fun j ↦ (c j).num * ↑(D / (c j).den)
  have ha_rat : ∀ j : J, (a j : ℚ) = (D : ℚ) * c j := fun j ↦ by
    have hD : (D : ℚ) = ((c j).den : ℚ) * ((D / (c j).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))).symm
    simp only [a, Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num, mul_assoc, ← hD]; ring
  have ha_sum : ∀ i : I, ∑ j : J, a j * M j i = 0 := fun i ↦ Int.cast_injective (α := ℚ) (by
    have hci : ∑ j : J, c j * (M j i : ℚ) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row_apply, map_apply,
        Pi.zero_apply] using congrFun hc i
    push_cast
    calc ∑ j : J, (a j : ℚ) * (M j i : ℚ)
        = (D : ℚ) * ∑ j : J, c j * (M j i : ℚ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [ha_rat j]; ring
      _ = 0 := by rw [hci, mul_zero])
  have haj₀ : a j₀ ≠ 0 := fun h0 ↦
    hcj₀ ((mul_eq_zero.mp (by rw [← ha_rat j₀, h0, Int.cast_zero])).resolve_left hD_ne)
  have hdescent : ∀ N : ℕ, ∀ b : J → ℤ, (∑ j : J, (b j).natAbs = N) → (∃ j : J, b j ≠ 0) →
      (∀ i : I, ∑ j : J, b j * M j i = 0) → False := fun N ↦ by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro b hN ⟨k, hbk⟩ hbsum
      by_cases hall : ∀ j : J, (p : ℤ) ∣ b j
      · let b' : J → ℤ := fun j ↦ b j / (p : ℤ)
        have hb_eq : ∀ j : J, b j = (p : ℤ) * b' j := fun j ↦ (Int.mul_ediv_cancel' (hall j)).symm
        have hlt : ∑ j : J, (b' j).natAbs < N := by
          rw [← hN]; refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
          · conv_rhs => rw [hb_eq j, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.le_mul_of_pos_left _ hp.pos
          · have hbk' : b' k ≠ 0 := fun h0 ↦ hbk (by rw [hb_eq k, h0, mul_zero])
            conv_rhs => rw [hb_eq k, Int.natAbs_mul, Int.natAbs_natCast]
            exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hbk') hp.one_lt
        have hb'_sum : ∀ i : I, ∑ j : J, b' j * M j i = 0 := fun i ↦ by
          have hmul0 : (p : ℤ) * ∑ j : J, b' j * M j i = 0 := by
            rw [Finset.mul_sum, ← hbsum i]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← hb_eq j]
          exact (mul_eq_zero.mp hmul0).resolve_left (Int.natCast_ne_zero.mpr hp.ne_zero)
        exact ih _ hlt b' rfl ⟨k, fun h0 ↦ hbk (by rw [hb_eq k, h0, mul_zero])⟩ hb'_sum
      · push Not at hall; obtain ⟨k₀, hnd⟩ := hall
        have hzero : ∑ j : J, (b j : ZMod p) • (M.map (Int.cast : ℤ → ZMod p)).row j = 0 := by
          ext i; have hcst := congrArg (Int.castRingHom (ZMod p)) (hbsum i)
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row_apply, map_apply,
            Pi.zero_apply, map_sum, map_mul, eq_intCast, map_zero] using hcst
        exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd (b k₀) p).mp
          (Fintype.linearIndependent_iff.mp hM (fun j ↦ (b j : ZMod p)) hzero k₀))
  exact hdescent (∑ j : J, (a j).natAbs) a rfl ⟨j₀, haj₀⟩ ha_sum

section CokernelInversion

variable {J I : Type*} [Fintype I]

/-- If the `ℚ`-rows of `M : Matrix J I ℤ` are linearly independent over `ℚ`, then the cokernel
`(J → ℤ) ⧸ LinearMap.range M.mulVecLin` is finite. -/
theorem finite_quotient_range_mulVecLin [Finite J] (M : Matrix J I ℤ)
    (hM : LinearIndependent ℚ (fun j ↦ (M.map (Int.cast : ℤ → ℚ)).row j)) :
    Finite ((J → ℤ) ⧸ LinearMap.range M.mulVecLin) := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨B, hB⟩ := exists_right_mul_eq_one_of_field (M.map (Int.cast : ℤ → ℚ)) hM
  let m : ℕ := B.den
  have hm_pos : 0 < m := Nat.pos_of_ne_zero B.den_ne_zero
  let N : Matrix I J ℤ := B.num
  have hMN : M * N = (m : ℤ) • (1 : Matrix J J ℤ) := by
    have hBN : N.map (Int.cast : ℤ → ℚ) = (m : ℚ) • B := by
      ext i j
      simp only [N, m, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← Matrix.num_div_den B i j, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr B.den_ne_zero)]
    have hmap : ((M * N).map (Int.castRingHom ℚ)) =
        (((m : ℤ) • (1 : Matrix J J ℤ)).map (Int.castRingHom ℚ)) := by
      rw [Matrix.map_mul,
        show M.map (Int.castRingHom ℚ) = M.map (Int.cast : ℤ → ℚ) from rfl,
        show N.map (Int.castRingHom ℚ) = N.map (Int.cast : ℤ → ℚ) from rfl,
        hBN, Matrix.mul_smul, hB]
      ext j₁ j₂; rw [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
      split_ifs with hjj <;> simp [hjj]
    ext j₁ j₂; exact Int.cast_injective (congrFun (congrFun hmap j₁) j₂)
  refine Finite.of_surjective
    (fun (r : J → Fin m) ↦ (Submodule.Quotient.mk (fun j ↦ (r j : ℤ)) :
      (J → ℤ) ⧸ LinearMap.range M.mulVecLin)) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range M.mulVecLin) q
  have hm_int : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
  have hlt : ∀ j, (x j % (m : ℤ)).toNat < m := fun j ↦ by
    have := Int.emod_lt_of_pos (x j) hm_int; have := Int.emod_nonneg (x j) hm_int.ne'; omega
  refine ⟨fun j ↦ ⟨(x j % (m : ℤ)).toNat, hlt j⟩, ?_⟩
  rw [eq_comm, Submodule.Quotient.eq]
  have hdiff : (x - fun j ↦ ((x j % (m : ℤ)).toNat : ℤ)) = (m : ℤ) • fun j ↦ x j / (m : ℤ) := by
    ext j; have hnn := Int.emod_nonneg (x j) hm_int.ne'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg hnn]
    have := Int.mul_ediv_add_emod (x j) (m : ℤ); omega
  refine ⟨N *ᵥ (fun j ↦ x j / (m : ℤ)), ?_⟩
  rw [mulVecLin_apply, mulVec_mulVec, hMN, smul_mulVec, one_mulVec, ← hdiff]

/-- For `Q := (J → ℤ) ⧸ LinearMap.range M.mulVecLin`, there exists an integer matrix
`A : Matrix I J ℤ` satisfying `M * A = (Nat.card Q : ℤ) • 1`. -/
theorem exists_mul_eq_natCard_smul_one [DecidableEq J] (M : Matrix J I ℤ) :
    ∃ A : Matrix I J ℤ,
      M * A = (Nat.card ((J → ℤ) ⧸ LinearMap.range M.mulVecLin) : ℤ) • (1 : Matrix J J ℤ) := by
  classical
  set d := Nat.card ((J → ℤ) ⧸ LinearMap.range M.mulVecLin)
  have hcol : ∀ j' : J, ∃ a : I → ℤ, M *ᵥ a = (d : ℤ) • Pi.single j' (1 : ℤ) := fun j' ↦ by
    have h0 : d • (Submodule.Quotient.mk (Pi.single j' (1 : ℤ)) :
        (J → ℤ) ⧸ LinearMap.range M.mulVecLin) = 0 := card_nsmul_eq_zero'
    rwa [← natCast_zsmul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
  choose a ha using hcol
  refine ⟨Matrix.of fun i j' ↦ a j' i, ?_⟩
  ext j j'
  simpa only [Matrix.mul_apply, Matrix.of_apply, mulVec, dotProduct, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.smul_apply,
    Matrix.one_apply, eq_comm] using congrFun (ha j') j

/-- If `p` is prime and the `(ZMod p)`-rows of `M : Matrix J I ℤ` are linearly independent over
`ZMod p`, then `p` does not divide `Nat.card ((J → ℤ) ⧸ LinearMap.range M.mulVecLin)`. -/
theorem not_dvd_natCard_quotient_range_mulVecLin [Finite J] {p : ℕ} (hp : p.Prime)
    (M : Matrix J I ℤ)
    (hM : LinearIndependent (ZMod p) (fun j ↦ (M.map (Int.cast : ℤ → ZMod p)).row j)) :
    ¬ p ∣ Nat.card ((J → ℤ) ⧸ LinearMap.range M.mulVecLin) := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Finite ((J → ℤ) ⧸ LinearMap.range M.mulVecLin) :=
    finite_quotient_range_mulVecLin M (linearIndependent_rat_of_linearIndependent_zmod hp M hM)
  let _ : Fintype ((J → ℤ) ⧸ LinearMap.range M.mulVecLin) := Fintype.ofFinite _
  obtain ⟨B₀, hB₀⟩ := exists_right_mul_eq_one_of_field (M.map (Int.cast : ℤ → ZMod p)) hM
  let B : Matrix I J ℤ := Matrix.of fun i j ↦ (B₀ i j).val
  have hMB_mod : ∀ j₁ j₂ : J, (((M * B - (1 : Matrix J J ℤ)) j₁ j₂ : ℤ) : ZMod p) = 0 := by
    intro j₁ j₂
    have hB_cast : B.map (Int.castRingHom (ZMod p)) = B₀ := by ext i j; simp [B]
    have hmul' :
        ((M * B).map (Int.castRingHom (ZMod p))) j₁ j₂ = (1 : Matrix J J (ZMod p)) j₁ j₂ := by
      rw [Matrix.map_mul, hB_cast]; exact congrFun (congrFun hB₀ j₁) j₂
    simp only [Matrix.map_apply, eq_intCast] at hmul'
    simp only [Matrix.sub_apply, Int.cast_sub, hmul', Matrix.one_apply, Int.cast_ite,
      Int.cast_one, Int.cast_zero, sub_self]
  let C : Matrix J J ℤ := Matrix.of fun j₁ j₂ ↦ (M * B - (1 : Matrix J J ℤ)) j₁ j₂ / (p : ℤ)
  have hMBC : M * B = (1 : Matrix J J ℤ) + (p : ℤ) • C := by
    ext j₁ j₂
    have hmul := Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hMB_mod j₁ j₂))
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.of_apply, C] at hmul ⊢
    omega
  have hsurj : Function.Surjective
      (fun q : (J → ℤ) ⧸ LinearMap.range M.mulVecLin ↦ p • q) := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range M.mulVecLin) q
    refine ⟨-Submodule.Quotient.mk (C *ᵥ x), ?_⟩
    dsimp only
    rw [smul_neg, neg_eq_iff_add_eq_zero, add_comm, ← natCast_zsmul,
      ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    refine ⟨B *ᵥ x, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, hMBC, add_mulVec, one_mulVec, smul_mulVec]
  intro hdvd; rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  exact (fun h0 ↦ hp.ne_one (by rw [← hq, h0, addOrderOf_zero]))
    ((Finite.injective_iff_surjective.mpr hsurj) ((hq ▸ addOrderOf_nsmul_eq_zero q).trans
      (nsmul_zero p).symm))

/-- Rational non-singularity matrix inversion: if the `ℚ`-rows of `M : Matrix J I ℤ` are
linearly independent over `ℚ`, then `M * A = (d : ℤ) • 1` for some `d > 0` and
`A : Matrix I J ℤ`. -/
theorem exists_mul_eq_smul_one_of_linearIndependent_rat [Finite J] [DecidableEq J]
    (M : Matrix J I ℤ)
    (hM : LinearIndependent ℚ (fun j ↦ (M.map (Int.cast : ℤ → ℚ)).row j)) :
    ∃ (d : ℕ) (A : Matrix I J ℤ), 0 < d ∧ M * A = (d : ℤ) • (1 : Matrix J J ℤ) := by
  have _ : Finite ((J → ℤ) ⧸ LinearMap.range M.mulVecLin) := finite_quotient_range_mulVecLin M hM
  obtain ⟨A, hA⟩ := exists_mul_eq_natCard_smul_one M
  exact ⟨Nat.card ((J → ℤ) ⧸ LinearMap.range M.mulVecLin), A, Nat.card_pos, hA⟩

/-- `p`-nonsingular matrix inversion: if `p` is prime and the `(ZMod p)`-rows of
`M : Matrix J I ℤ` are linearly independent over `ZMod p`, then `M * A = (d : ℤ) • 1` for some
`d > 0` with `¬ p ∣ d` and `A : Matrix I J ℤ`. -/
theorem exists_mul_eq_smul_one_of_linearIndependent_zmod [Finite J] [DecidableEq J] {p : ℕ}
    (hp : p.Prime) (M : Matrix J I ℤ)
    (hM : LinearIndependent (ZMod p) (fun j ↦ (M.map (Int.cast : ℤ → ZMod p)).row j)) :
    ∃ (d : ℕ) (A : Matrix I J ℤ), 0 < d ∧ ¬ p ∣ d ∧ M * A = (d : ℤ) • (1 : Matrix J J ℤ) := by
  have _ : Finite ((J → ℤ) ⧸ LinearMap.range M.mulVecLin) :=
    finite_quotient_range_mulVecLin M (linearIndependent_rat_of_linearIndependent_zmod hp M hM)
  obtain ⟨A, hA⟩ := exists_mul_eq_natCard_smul_one M
  exact ⟨Nat.card ((J → ℤ) ⧸ LinearMap.range M.mulVecLin), A, Nat.card_pos,
    not_dvd_natCard_quotient_range_mulVecLin hp M hM, hA⟩

/-- Unimodular matrix inversion: if the `(ZMod p)`-rows of `M : Matrix J I ℤ` are linearly
independent over `ZMod p` for every prime `p`, then `M * A = 1` for some `A : Matrix I J ℤ`. -/
theorem exists_mul_eq_one_of_forall_linearIndependent_zmod [Finite J] [DecidableEq J]
    (M : Matrix J I ℤ) (hM : ∀ p : ℕ, p.Prime →
      LinearIndependent (ZMod p) (fun j ↦ (M.map (Int.cast : ℤ → ZMod p)).row j)) :
    ∃ A : Matrix I J ℤ, M * A = (1 : Matrix J J ℤ) := by
  have _ : Finite ((J → ℤ) ⧸ LinearMap.range M.mulVecLin) :=
    finite_quotient_range_mulVecLin M
      (linearIndependent_rat_of_linearIndependent_zmod Nat.prime_two M (hM 2 Nat.prime_two))
  obtain ⟨A, hA⟩ := exists_mul_eq_natCard_smul_one M
  have hd1 : Nat.card ((J → ℤ) ⧸ LinearMap.range M.mulVecLin) = 1 := by
    by_contra hne
    let q := (Nat.card ((J → ℤ) ⧸ LinearMap.range M.mulVecLin)).minFac
    have hq : q.Prime := Nat.minFac_prime hne
    exact not_dvd_natCard_quotient_range_mulVecLin hq M (hM q hq) (Nat.minFac_dvd _)
  rw [hd1, Nat.cast_one, one_smul] at hA; exact ⟨A, hA⟩

end CokernelInversion

/-- Square converse for integer matrix inversion: if `Fintype.card J = Fintype.card I`, `d ≠ 0`,
and `M * A = d • 1`, then `A * M = d • 1`. -/
theorem mul_eq_smul_one_comm_of_card_eq {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J]
    [DecidableEq I] (M : Matrix J I ℤ) (A : Matrix I J ℤ) {d : ℤ} (hd : d ≠ 0)
    (hcard : Fintype.card J = Fintype.card I) (h : M * A = d • (1 : Matrix J J ℤ)) :
    A * M = d • (1 : Matrix I I ℤ) := by
  let Mq : Matrix J I ℚ := M.map (Int.castRingHom ℚ)
  let Aq : Matrix I J ℚ := A.map (Int.castRingHom ℚ)
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hleft : Mq * ((d : ℚ)⁻¹ • Aq) = (1 : Matrix J J ℚ) := by
    have hmap : Mq * Aq = (d : ℚ) • (1 : Matrix J J ℚ) := by
      have hm := congrArg (fun X : Matrix J J ℤ ↦ X.map (Int.castRingHom ℚ)) h
      rw [Matrix.map_mul] at hm; change Mq * Aq = _ at hm; rw [hm]
      ext j₁ j₂; rw [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
      split_ifs with hjj <;> simp [hjj]
    rw [Matrix.mul_smul, hmap, smul_smul, inv_mul_cancel₀ hdq, one_smul]
  have hright : ((d : ℚ)⁻¹ • Aq) * Mq = (1 : Matrix I I ℚ) :=
    (Matrix.mul_eq_one_comm_of_card_eq J I ℚ hcard).mp hleft
  rw [Matrix.smul_mul, inv_smul_eq_iff₀ hdq] at hright
  have hAMq : (A * M).map (Int.castRingHom ℚ) =
      (d • (1 : Matrix I I ℤ)).map (Int.castRingHom ℚ) := by
    rw [Matrix.map_mul]; change Aq * Mq = _; rw [hright]
    ext i₁ i₂; rw [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs with hii <;> simp [hii]
  ext i₁ i₂; exact Int.cast_injective (congrFun (congrFun hAMq i₁) i₂)

end Matrix

/-! ### 4. Central Perturbation Formula on `GX G I` -/

namespace TauCeti.GroupAlgGeom

private noncomputable def centerExponentHom {G I : Type*} [Group G] (z : I → Subgroup.center G) :
    GX G I →* Subgroup.center G :=
  ({ toFun := fun u ↦ (Multiplicative.toAdd u).prod fun i k ↦ z i ^ k
     map_one' := by simp
     map_mul' := fun x y ↦ by
       simp only [toAdd_mul]
       exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _) } :
      Multiplicative (I →₀ ℤ) →* Subgroup.center G).comp exponentSumHom

/-- **Central perturbation formula on `GX G I`**: shifting an assignment `a : I → G` by central
elements `z : I → Subgroup.center G` multiplies `eval (.id G) a w` on the right by the central
exponent-sum product `((∏ i ∈ (exponentSum w).support, z i ^ expSum i w : Subgroup.center G) : G)`.
-/
theorem eval_mul_center {G I : Type*} [Group G] (a : I → G) (z : I → Subgroup.center G)
    (w : GX G I) :
    eval (.id G) (fun i ↦ a i * (z i : G)) w =
      eval (.id G) a w *
        ((∏ i ∈ (exponentSum w).support, z i ^ expSum i w : Subgroup.center G) : G) := by
  let φ : GX G I →* G :=
    { toFun := fun u ↦ eval (.id G) a u * (centerExponentHom z u : G)
      map_one' := by simp
      map_mul' := fun u v ↦ by
        simp only [map_mul, Subgroup.coe_mul]
        have hcomm : eval (.id G) a v * (centerExponentHom z u : G) =
            (centerExponentHom z u : G) * eval (.id G) a v :=
          Subgroup.mem_center_iff.mp (centerExponentHom z u).2 (eval (.id G) a v)
        calc eval (.id G) a u * eval (.id G) a v *
              ((centerExponentHom z u : G) * (centerExponentHom z v : G))
            = eval (.id G) a u * (eval (.id G) a v * (centerExponentHom z u : G)) *
                (centerExponentHom z v : G) := by simp only [mul_assoc]
          _ = eval (.id G) a u * ((centerExponentHom z u : G) * eval (.id G) a v) *
                (centerExponentHom z v : G) := by rw [hcomm]
          _ = eval (.id G) a u * (centerExponentHom z u : G) *
                (eval (.id G) a v * (centerExponentHom z v : G)) := by simp only [mul_assoc] }
  have hφ_inl : φ.comp inl = .id G := by ext g; simp [φ, centerExponentHom]
  have hφ_eq : φ = eval (.id G) (fun i ↦ a i * (z i : G)) := by
    have hvar : (fun i ↦ φ (inr (FreeGroup.of i))) = fun i ↦ a i * (z i : G) := by
      funext i
      have hsub : centerExponentHom z (inr (FreeGroup.of i)) = z i := by
        change ((Multiplicative.toAdd (exponentSumHom (inr (FreeGroup.of i) : GX G I))).prod
          fun j k ↦ z j ^ k) = z i
        rw [exponentSumHom_inr_of, toAdd_ofAdd, Finsupp.prod_single_index (zpow_zero _), zpow_one]
      change eval (.id G) a (inr (FreeGroup.of i)) *
        (centerExponentHom z (inr (FreeGroup.of i)) : G) = a i * (z i : G)
      rw [eval_inr_of, hsub]
    rw [← hvar]; exact (eval_eq_of_comp_inl hφ_inl).symm
  have hprod : centerExponentHom z w = ∏ i ∈ (exponentSum w).support, z i ^ expSum i w := rfl
  rw [← hprod]; exact (DFunLike.congr_fun hφ_eq w).symm

/-! ### 5. Shmel'kin's Theorem: Core Nilpotent Induction and Main Statements -/

section ShmelkinCore

universe u

private theorem exists_finset_vars_gx_mul_aux {G I : Type*} [Group G] {x y : GX G I}
    (hx : ∃ s : Finset I, ∃ u : GX G s,
      Monoid.Coprod.map (.id G) (FreeGroup.map Subtype.val) u = x)
    (hy : ∃ s : Finset I, ∃ u : GX G s,
      Monoid.Coprod.map (.id G) (FreeGroup.map Subtype.val) u = y) :
    ∃ s : Finset I, ∃ u : GX G s,
      Monoid.Coprod.map (.id G) (FreeGroup.map Subtype.val) u = x * y := by
  classical
  obtain ⟨s₁, u₁, hu₁⟩ := hx; obtain ⟨s₂, u₂, hu₂⟩ := hy
  let i₁ : s₁ → ↥(s₁ ∪ s₂) := fun a ↦ ⟨a.1, Finset.mem_union_left _ a.2⟩
  let i₂ : s₂ → ↥(s₁ ∪ s₂) := fun a ↦ ⟨a.1, Finset.mem_union_right _ a.2⟩
  have hcomp₁ :
      (Monoid.Coprod.map (.id G) (FreeGroup.map (Subtype.val : ↥(s₁ ∪ s₂) → I))).comp
        (Monoid.Coprod.map (.id G) (FreeGroup.map i₁)) =
      Monoid.Coprod.map (.id G) (FreeGroup.map (Subtype.val : s₁ → I)) :=
    Monoid.Coprod.hom_ext (by ext g; simp) (FreeGroup.ext_hom _ _ fun _ ↦ by simp [i₁])
  have hcomp₂ :
      (Monoid.Coprod.map (.id G) (FreeGroup.map (Subtype.val : ↥(s₁ ∪ s₂) → I))).comp
        (Monoid.Coprod.map (.id G) (FreeGroup.map i₂)) =
      Monoid.Coprod.map (.id G) (FreeGroup.map (Subtype.val : s₂ → I)) :=
    Monoid.Coprod.hom_ext (by ext g; simp) (FreeGroup.ext_hom _ _ fun _ ↦ by simp [i₂])
  refine ⟨s₁ ∪ s₂, Monoid.Coprod.map (.id G) (FreeGroup.map i₁) u₁ *
    Monoid.Coprod.map (.id G) (FreeGroup.map i₂) u₂, ?_⟩
  rw [map_mul, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hcomp₁, hcomp₂]
  exact congrArg₂ (· * ·) hu₁ hu₂

private theorem exists_finset_vars_gx_aux {G I : Type*} [Group G] (w : GX G I) :
    ∃ s : Finset I, ∃ u : GX G s,
      Monoid.Coprod.map (.id G) (FreeGroup.map Subtype.val) u = w := by
  classical
  induction w using Monoid.Coprod.induction_on with
  | inl g => exact ⟨∅, inl g, by simp⟩
  | inr fw =>
    induction fw using FreeGroup.induction_on with
    | one => exact ⟨∅, 1, by simp⟩
    | of i => exact ⟨{i}, inr (FreeGroup.of ⟨i, Finset.mem_singleton_self i⟩), by simp⟩
    | inv_of i => exact ⟨{i}, (inr (FreeGroup.of ⟨i, Finset.mem_singleton_self i⟩))⁻¹, by simp⟩
    | mul _ _ ih₁ ih₂ => rw [map_mul]; exact exists_finset_vars_gx_mul_aux ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact exists_finset_vars_gx_mul_aux ih₁ ih₂

private theorem exists_finset_vars_family {G I J : Type*} [Group G] [Finite J]
    (w : J → GX G I) :
    ∃ (I₀ : Finset I) (u : J → GX G I₀),
      ∀ j : J, Monoid.Coprod.map (.id G) (FreeGroup.map (Subtype.val : I₀ → I)) (u j) = w j := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  let s : J → Finset I := fun j ↦ (exists_finset_vars_gx_aux (w j)).choose
  let I₀ : Finset I := Finset.univ.biUnion s
  let inc : ∀ j : J, s j → I₀ := fun j x ↦
    ⟨x.1, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, x.2⟩⟩
  refine ⟨I₀, fun j ↦ Monoid.Coprod.map (.id G) (FreeGroup.map (inc j))
    (exists_finset_vars_gx_aux (w j)).choose_spec.choose, fun j ↦ ?_⟩
  have hcomp :
      (Monoid.Coprod.map (.id G) (FreeGroup.map (Subtype.val : I₀ → I))).comp
        (Monoid.Coprod.map (.id G) (FreeGroup.map (inc j))) =
      Monoid.Coprod.map (.id G) (FreeGroup.map (Subtype.val : s j → I)) :=
    Monoid.Coprod.hom_ext (by ext g; simp) (FreeGroup.ext_hom _ _ fun _ ↦ by simp [inc])
  rw [← MonoidHom.comp_apply, hcomp]
  exact (exists_finset_vars_gx_aux (w j)).choose_spec.choose_spec

private theorem linearIndependent_matrix_rows_of_expSumRow {G I J R : Type*} [Group G] [Ring R]
    [Finite I] {w : J → GX G I} (hw : LinearIndependent R (fun j ↦ expSumRow R (w j))) :
    LinearIndependent R
      (fun j ↦ ((Matrix.of fun j i ↦ expSum i (w j)).map (Int.cast : ℤ → R)).row j) := by
  let e : (I →₀ R) ≃ₗ[R] (I → R) := Finsupp.linearEquivFunOnFinite R R I
  have hcomp :
      (fun j ↦ ((Matrix.of fun j i ↦ expSum i (w j)).map (Int.cast : ℤ → R)).row j) =
        e ∘ (fun j ↦ expSumRow R (w j)) := by funext j i; rfl
  rw [hcomp]
  exact (LinearMap.linearIndependent_iff (e : (I →₀ R) →ₗ[R] (I → R)) (LinearEquiv.ker e)).mpr hw

private theorem prod_support_eq_prod_univ {G I : Type*} [Group G] [Fintype I]
    (z : I → Subgroup.center G) (w : GX G I) :
    (∏ i ∈ (exponentSum w).support, z i ^ expSum i w) = ∏ i : I, z i ^ expSum i w :=
  Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
    have h0 : expSum i w = 0 := Finsupp.notMem_support_iff.mp hi; simp [h0]

private theorem prod_zpow_eq_zpow_sum {G ι : Type*} [CommGroup G] (s : Finset ι)
    (f : ι → ℤ) (a : G) : ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]

private theorem exists_solution_of_matrix_right_inv {G : Type u} {I J : Type*} [Group G]
    [Group.IsNilpotent G] [Fintype I] [Finite J] [DecidableEq J]
    (P : ∀ (H : Type u) [Group H], Prop) (hPG : P G)
    (hPquot : ∀ (H : Type u) [Group H] [Group.IsNilpotent H], P H → P (H ⧸ Subgroup.center H))
    (d : ℕ)
    (hPcent : ∀ (H : Type u) [Group H] [Group.IsNilpotent H], P H →
      ∀ c : Subgroup.center H, ∃ u : Subgroup.center H, u ^ d = c)
    (M : Matrix J I ℤ) (A : Matrix I J ℤ) (hMA : M * A = (d : ℤ) • (1 : Matrix J J ℤ)) :
    ∀ w : J → GX G I, (∀ j i, expSum i (w j) = M j i) →
      ∃ v : I → G, ∀ j : J, eval (.id G) v (w j) = 1 := by
  let _ : Fintype J := Fintype.ofFinite J
  let Q : ∀ (H : Type u) [Group H] [Group.IsNilpotent H], Prop := fun H _ _ ↦
    P H → ∀ w : J → GX H I, (∀ j i, expSum i (w j) = M j i) →
      ∃ v : I → H, ∀ j : J, eval (.id H) v (w j) = 1
  suffices hQ : Q G from fun w hw ↦ hQ hPG w hw
  refine Group.nilpotent_center_quotient_ind (P := Q) G
    (fun H _ _ _ _ _ ↦ ⟨fun _ ↦ 1, fun _ ↦ Subsingleton.elim _ 1⟩)
    fun H _ _ ih hPH w hwM ↦ ?_
  let π : H →* H ⧸ Subgroup.center H := QuotientGroup.mk' (Subgroup.center H)
  let w' : J → GX (H ⧸ Subgroup.center H) I := fun j ↦ Monoid.Coprod.map π (FreeGroup.map id) (w j)
  have hw'M : ∀ j i, expSum i (w' j) = M j i := fun j i ↦ by
    rw [expSum_def, exponentSum_map, Finsupp.mapDomain_id, ← expSum_def]; exact hwM j i
  obtain ⟨v', hv'⟩ := ih (hPquot H hPH) w' hw'M
  choose a ha using fun i ↦ QuotientGroup.mk'_surjective (Subgroup.center H) (v' i)
  have hcenter : ∀ j : J, eval (.id H) a (w j) ∈ Subgroup.center H := fun j ↦ by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
    have hcomp : π.comp (.id H) = (MonoidHom.id (H ⧸ Subgroup.center H)).comp π := rfl
    have hev : π (eval (.id H) a (w j)) = eval (.id (H ⧸ Subgroup.center H)) v' (w' j) := by
      rw [← MonoidHom.comp_apply, π.comp_eval, hcomp, show π ∘ a = v' ∘ id from funext ha,
        ← eval_map]
    change π (eval (.id H) a (w j)) = 1; rw [hev, hv' j]
  let c : J → Subgroup.center H := fun j ↦ ⟨eval (.id H) a (w j), hcenter j⟩
  choose u hu using fun j ↦ hPcent H hPH (c j)⁻¹
  let z : I → Subgroup.center H := fun i ↦ ∏ j' : J, u j' ^ A i j'
  refine ⟨fun i ↦ a i * (z i : H), fun j ↦ ?_⟩
  rw [eval_mul_center, prod_support_eq_prod_univ]
  have hc_prod : (∏ i : I, z i ^ expSum i (w j)) = (c j)⁻¹ := by
    calc (∏ i : I, z i ^ expSum i (w j))
        = ∏ i : I, (∏ j' : J, u j' ^ (A i j' * M j i)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [hwM j i, show z i = ∏ j' : J, u j' ^ A i j' from rfl, ← Finset.prod_zpow]
            exact Finset.prod_congr rfl fun j' _ ↦ by rw [← zpow_mul]
      _ = ∏ j' : J, ∏ i : I, u j' ^ (M j i * A i j') := by
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by rw [mul_comm]
      _ = ∏ j' : J, u j' ^ ((M * A) j j') :=
            Finset.prod_congr rfl fun _ _ ↦ by rw [prod_zpow_eq_zpow_sum]; rfl
      _ = ∏ j' : J, if j = j' then u j ^ (d : ℤ) else 1 := by
            refine Finset.prod_congr rfl fun j' _ ↦ ?_
            rw [hMA, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            split_ifs with hjj
            · subst hjj; simp
            · simp
      _ = (c j)⁻¹ := by simp [zpow_natCast, hu j]
  change (c j : H) * ((∏ i : I, z i ^ expSum i (w j) : Subgroup.center H) : H) = 1
  rw [hc_prod, Subgroup.coe_inv, mul_inv_cancel]

private theorem eq_of_matrix_left_inv {G : Type u} {I J : Type*} [Group G]
    [Group.IsNilpotent G] [Finite I] [Fintype J] [DecidableEq I]
    (P : ∀ (H : Type u) [Group H], Prop) (hPG : P G)
    (hPquot : ∀ (H : Type u) [Group H] [Group.IsNilpotent H], P H → P (H ⧸ Subgroup.center H))
    (d : ℕ)
    (hPcent : ∀ (H : Type u) [Group H] [Group.IsNilpotent H], P H →
      ∀ z : Subgroup.center H, z ^ d = 1 → z = 1)
    (M : Matrix J I ℤ) (A : Matrix I J ℤ) (hAM : A * M = (d : ℤ) • (1 : Matrix I I ℤ)) :
    ∀ w : J → GX G I, (∀ j i, expSum i (w j) = M j i) →
      ∀ v₁ v₂ : I → G, (∀ j : J, eval (.id G) v₁ (w j) = 1) →
        (∀ j : J, eval (.id G) v₂ (w j) = 1) → v₁ = v₂ := by
  let _ : Fintype I := Fintype.ofFinite I
  let Q : ∀ (H : Type u) [Group H] [Group.IsNilpotent H], Prop := fun H _ _ ↦
    P H → ∀ w : J → GX H I, (∀ j i, expSum i (w j) = M j i) →
      ∀ v₁ v₂ : I → H, (∀ j : J, eval (.id H) v₁ (w j) = 1) →
        (∀ j : J, eval (.id H) v₂ (w j) = 1) → v₁ = v₂
  suffices hQ : Q G from fun w hw v₁ v₂ hv₁ hv₂ ↦ hQ hPG w hw v₁ v₂ hv₁ hv₂
  refine Group.nilpotent_center_quotient_ind (P := Q) G
    (fun _ _ _ _ _ _ v₁ v₂ _ _ ↦ funext fun i ↦ Subsingleton.elim (v₁ i) (v₂ i))
    fun H _ _ ih hPH w hwM v₁ v₂ hv₁ hv₂ ↦ ?_
  let π : H →* H ⧸ Subgroup.center H := QuotientGroup.mk' (Subgroup.center H)
  let w' : J → GX (H ⧸ Subgroup.center H) I := fun j ↦ Monoid.Coprod.map π (FreeGroup.map id) (w j)
  have hw'M : ∀ j i, expSum i (w' j) = M j i := fun j i ↦ by
    rw [expSum_def, exponentSum_map, Finsupp.mapDomain_id, ← expSum_def]; exact hwM j i
  have hproj : ∀ v : I → H, (∀ j, eval (.id H) v (w j) = 1) →
      ∀ j, eval (.id (H ⧸ Subgroup.center H)) (π ∘ v) (w' j) = 1 := fun v hv j ↦ by
    have hcomp : π.comp (.id H) = (MonoidHom.id (H ⧸ Subgroup.center H)).comp π := rfl
    have hev : eval (.id (H ⧸ Subgroup.center H)) (π ∘ v) (w' j) = π (eval (.id H) v (w j)) := by
      calc eval (.id (H ⧸ Subgroup.center H)) (π ∘ v) (w' j)
          = eval ((MonoidHom.id (H ⧸ Subgroup.center H)).comp π) ((π ∘ v) ∘ id) (w j) :=
            eval_map _ _ _
        _ = (π.comp (eval (.id H) v)) (w j) := by rw [← hcomp, π.comp_eval]; rfl
        _ = π (eval (.id H) v (w j)) := rfl
    rw [hev, hv j, map_one]
  have hπeq := ih (hPquot H hPH) w' hw'M (π ∘ v₁) (π ∘ v₂) (hproj v₁ hv₁) (hproj v₂ hv₂)
  have hmem : ∀ i : I, (v₁ i)⁻¹ * v₂ i ∈ Subgroup.center H := fun i ↦ by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv]
    change (π (v₁ i))⁻¹ * π (v₂ i) = 1
    rw [show π (v₁ i) = π (v₂ i) from congrFun hπeq i, inv_mul_cancel]
  let z : I → Subgroup.center H := fun i ↦ ⟨(v₁ i)⁻¹ * v₂ i, hmem i⟩
  have hprod_one : ∀ j : J, (∏ i : I, z i ^ M j i) = 1 := fun j ↦ by
    have h2 := hv₂ j
    rw [show v₂ = fun i ↦ v₁ i * (z i : H) from funext fun i ↦ by simp [z],
      eval_mul_center, hv₁ j, one_mul, prod_support_eq_prod_univ] at h2
    exact Subtype.ext (by simpa only [hwM j, Subgroup.coe_one] using h2)
  have hz_one : ∀ i₀ : I, z i₀ = 1 := fun i₀ ↦ hPcent H hPH (z i₀) (by
    rw [← zpow_natCast]
    calc (z i₀) ^ (d : ℤ)
        = ∏ i : I, if i₀ = i then z i₀ ^ (d : ℤ) else 1 := by simp
      _ = ∏ i : I, z i ^ ((A * M) i₀ i) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [hAM, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            split_ifs with hii
            · subst hii; simp
            · simp
      _ = ∏ i : I, ∏ j : J, z i ^ (A i₀ j * M j i) :=
            Finset.prod_congr rfl fun _ _ ↦ by rw [Matrix.mul_apply, prod_zpow_eq_zpow_sum]
      _ = ∏ j : J, (∏ i : I, z i ^ M j i) ^ A i₀ j := by
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← Finset.prod_zpow]
            exact Finset.prod_congr rfl fun i _ ↦ by rw [← zpow_mul, mul_comm]
      _ = 1 := by simp [hprod_one])
  funext i; exact inv_mul_eq_one.mp (congrArg Subtype.val (hz_one i))

private theorem eq_of_square_right_inv {G : Type u} {I J : Type*} [Group G] [Group.IsNilpotent G]
    [Fintype I] [Finite J] [DecidableEq J] (hcard : Nat.card J = Nat.card I)
    (P : ∀ (H : Type u) [Group H], Prop) (hPG : P G)
    (hPquot : ∀ (H : Type u) [Group H] [Group.IsNilpotent H], P H → P (H ⧸ Subgroup.center H))
    (d : ℕ) (hd : d ≠ 0)
    (hPcent : ∀ (H : Type u) [Group H] [Group.IsNilpotent H], P H →
      ∀ z : Subgroup.center H, z ^ d = 1 → z = 1)
    {w : J → GX G I} (A : Matrix I J ℤ)
    (hMA : (Matrix.of fun j i ↦ expSum i (w j)) * A = (d : ℤ) • (1 : Matrix J J ℤ))
    {v₁ v₂ : I → G} (hv₁ : v₁ ∈ V (.id G) (Set.range w)) (hv₂ : v₂ ∈ V (.id G) (Set.range w)) :
    v₁ = v₂ := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  have hfcard : Fintype.card J = Fintype.card I := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  let M : Matrix J I ℤ := Matrix.of fun j i ↦ expSum i (w j)
  have hAM := Matrix.mul_eq_smul_one_comm_of_card_eq M A (Int.natCast_ne_zero.mpr hd) hfcard hMA
  exact eq_of_matrix_left_inv P hPG hPquot d hPcent M A hAM w (fun _ _ ↦ rfl) v₁ v₂
    (fun j ↦ mem_V.mp hv₁ _ ⟨j, rfl⟩) (fun j ↦ mem_V.mp hv₂ _ ⟨j, rfl⟩)

end ShmelkinCore

section ShmelkinTheorem

private theorem isSolvableIn_of_finset_vars {G I J : Type*} [Group G] [Finite J]
    {w : J → GX G I}
    (hsol : ∀ {I₀ : Finset I} (u : J → GX G I₀),
      (∀ j, Monoid.Coprod.map (.id G) (FreeGroup.map (Subtype.val : I₀ → I)) (u j) = w j) →
        ∃ v₀ : I₀ → G, ∀ j : J, eval (.id G) v₀ (u j) = 1) :
    IsSolvableIn G (Set.range w) := by
  classical
  obtain ⟨I₀, u, hu⟩ := exists_finset_vars_family w
  obtain ⟨v₀, hv₀⟩ := hsol u hu
  let v : I → G := fun i ↦ if h : i ∈ I₀ then v₀ ⟨i, h⟩ else 1
  have hv_comp : v ∘ (Subtype.val : I₀ → I) = v₀ := funext fun ⟨i, hi⟩ ↦ by simp [v, hi]
  refine ⟨v, mem_V.mpr ?_⟩
  rintro _ ⟨j, rfl⟩; rw [← hu j, eval_map, MonoidHom.comp_id, hv_comp, hv₀ j]

/-- **Shmel'kin's theorem (existence, non-singular case)**: every finite non-singular family
`w : J → GX G I` over a divisible, torsion-free, nilpotent group `G` is solvable in `G`. -/
theorem IsNonsingular.isSolvableIn_of_isNilpotent_isDivisible_isMulTorsionFree
    {G I J : Type*} [Group G] [Group.IsNilpotent G] [CommGroup.IsDivisible G] [IsMulTorsionFree G]
    [Finite J] {w : J → GX G I} (hw : IsNonsingular w) :
    IsSolvableIn G (Set.range w) := by
  classical
  refine isSolvableIn_of_finset_vars fun {I₀} u hu ↦ ?_
  let e : I₀ ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hu_ns : IsNonsingular u :=
    (isNonsingular_map_iff (.id G) e u).mp ((funext hu : _ = w) ▸ hw)
  let M : Matrix J I₀ ℤ := Matrix.of fun j i ↦ expSum i (u j)
  obtain ⟨d, A, hd, hMA⟩ := Matrix.exists_mul_eq_smul_one_of_linearIndependent_rat M
    (linearIndependent_matrix_rows_of_expSumRow hu_ns)
  refine exists_solution_of_matrix_right_inv
    (fun H _ ↦ CommGroup.IsDivisible H ∧ IsMulTorsionFree H) ⟨‹_›, ‹_›⟩
    (fun H _ _ ⟨hdiv, htf⟩ ↦
      ⟨CommGroup.IsDivisible.quotient (Subgroup.center H),
       Group.IsNilpotent.isMulTorsionFree_quotient_center⟩)
    d
    (fun H _ _ ⟨hdiv, htf⟩ c ↦ by
      have _ := CommGroup.IsDivisible.center_of_isMulTorsionFree (G := H)
      exact CommGroup.IsDivisible.exists_pow_eq c d hd)
    M A hMA u (fun _ _ ↦ rfl)

/-- **Shmel'kin's theorem (existence, non-singular `Set` form)**: every finite non-singular system
`S ⊆ GX G I` over a divisible, torsion-free, nilpotent group `G` is solvable in `G`. -/
theorem IsNonsingularSystem.isSolvableIn_of_isNilpotent_isDivisible_isMulTorsionFree
    {G I : Type*} [Group G] [Group.IsNilpotent G] [CommGroup.IsDivisible G] [IsMulTorsionFree G]
    {S : Set (GX G I)} (hS_fin : S.Finite) (hS : IsNonsingularSystem S) :
    IsSolvableIn G S := by
  have _ : Finite S := hS_fin.to_subtype
  obtain ⟨v, hv⟩ := IsNonsingular.isSolvableIn_of_isNilpotent_isDivisible_isMulTorsionFree
    (w := (Subtype.val : S → GX G I)) hS
  exact ⟨v, mem_V.mpr fun s hs ↦ mem_V.mp hv s ⟨⟨s, hs⟩, rfl⟩⟩

/-- **Shmel'kin's theorem (existence, unimodular case)**: every finite unimodular family
`w : J → GX G I` over a nilpotent group `G` is solvable in `G`. -/
theorem IsUnimodular.isSolvableIn_of_isNilpotent
    {G I J : Type*} [Group G] [Group.IsNilpotent G] [Finite J]
    {w : J → GX G I} (hw : IsUnimodular w) :
    IsSolvableIn G (Set.range w) := by
  classical
  refine isSolvableIn_of_finset_vars fun {I₀} u hu ↦ ?_
  let e : I₀ ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hu_unim : IsUnimodular u :=
    (isUnimodular_map_iff (.id G) e u).mp ((funext hu : _ = w) ▸ hw)
  let M : Matrix J I₀ ℤ := Matrix.of fun j i ↦ expSum i (u j)
  obtain ⟨A, hMA⟩ := Matrix.exists_mul_eq_one_of_forall_linearIndependent_zmod M
    (fun p hp ↦ linearIndependent_matrix_rows_of_expSumRow (hu_unim p hp))
  refine exists_solution_of_matrix_right_inv (fun _ _ ↦ True) trivial (fun _ _ _ _ ↦ trivial) 1
    (fun _ _ _ _ c ↦ ⟨c, pow_one c⟩) M A (by simpa using hMA) u (fun _ _ ↦ rfl)

/-- **Shmel'kin's theorem (existence, unimodular `Set` form)**: every finite unimodular system
`S ⊆ GX G I` over a nilpotent group `G` is solvable in `G`. -/
theorem IsUnimodularSystem.isSolvableIn_of_isNilpotent
    {G I : Type*} [Group G] [Group.IsNilpotent G]
    {S : Set (GX G I)} (hS_fin : S.Finite) (hS : IsUnimodularSystem S) :
    IsSolvableIn G S := by
  have _ : Finite S := hS_fin.to_subtype
  obtain ⟨v, hv⟩ :=
    IsUnimodular.isSolvableIn_of_isNilpotent (w := (Subtype.val : S → GX G I)) hS
  exact ⟨v, mem_V.mpr fun s hs ↦ mem_V.mp hv s ⟨⟨s, hs⟩, rfl⟩⟩

/-- **Shmel'kin's theorem (existence, `p`-nonsingular case)**: for prime `p`, every finite
`p`-nonsingular family `w : J → GX G I` over a `p'`-torsion-free, `p'`-divisible, nilpotent
group `G` is solvable in `G`. -/
theorem IsPNonsingular.isSolvableIn_of_isNilpotent_isPrimeToP
    {p : ℕ} (hp : p.Prime) {G I J : Type*} [Group G] [Group.IsNilpotent G]
    (htf : Group.IsPrimeToPTorsionFree p G) (hdiv : Group.IsPrimeToPDivisible p G)
    [Finite J] {w : J → GX G I} (hw : IsPNonsingular p w) :
    IsSolvableIn G (Set.range w) := by
  classical
  refine isSolvableIn_of_finset_vars fun {I₀} u hu ↦ ?_
  let e : I₀ ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hu_p : IsPNonsingular p u :=
    (isPNonsingular_map_iff p (.id G) e u).mp ((funext hu : _ = w) ▸ hw)
  let M : Matrix J I₀ ℤ := Matrix.of fun j i ↦ expSum i (u j)
  obtain ⟨d, A, hd, hnd, hMA⟩ := Matrix.exists_mul_eq_smul_one_of_linearIndependent_zmod hp M
    (linearIndependent_matrix_rows_of_expSumRow hu_p)
  refine exists_solution_of_matrix_right_inv
    (fun H _ ↦ Group.IsPrimeToPTorsionFree p H ∧ Group.IsPrimeToPDivisible p H) ⟨htf, hdiv⟩
    (fun H _ _ ⟨htfH, hdivH⟩ ↦
      ⟨Group.IsNilpotent.isPrimeToPTorsionFree_quotient_center hp htfH,
       hdivH.quotient (Subgroup.center H)⟩)
    d
    (fun H _ _ ⟨htfH, hdivH⟩ c ↦
      (hdivH.center_of_isPrimeToPTorsionFree htfH).exists_pow_eq_of_not_dvd hd hnd c)
    M A hMA u (fun _ _ ↦ rfl)

/-- **Shmel'kin's theorem (existence, `p`-nonsingular `Set` form)**: for prime `p`, every finite
`p`-nonsingular system `S ⊆ GX G I` over a `p'`-torsion-free, `p'`-divisible, nilpotent group `G`
is solvable in `G`. -/
theorem IsPNonsingularSystem.isSolvableIn_of_isNilpotent_isPrimeToP
    {p : ℕ} (hp : p.Prime) {G I : Type*} [Group G] [Group.IsNilpotent G]
    (htf : Group.IsPrimeToPTorsionFree p G) (hdiv : Group.IsPrimeToPDivisible p G)
    {S : Set (GX G I)} (hS_fin : S.Finite) (hS : IsPNonsingularSystem p S) :
    IsSolvableIn G S := by
  have _ : Finite S := hS_fin.to_subtype
  obtain ⟨v, hv⟩ := IsPNonsingular.isSolvableIn_of_isNilpotent_isPrimeToP hp htf hdiv
    (w := (Subtype.val : S → GX G I)) hS
  exact ⟨v, mem_V.mpr fun s hs ↦ mem_V.mp hv s ⟨⟨s, hs⟩, rfl⟩⟩

/-- **Shmel'kin's theorem (square uniqueness, non-singular case)**: a square non-singular family
(`Nat.card J = Nat.card I`) over a torsion-free nilpotent group `G` has at most one solution in
`G`. -/
theorem IsNonsingular.eq_of_mem_V_of_isNilpotent_isMulTorsionFree
    {G I J : Type*} [Group G] [Group.IsNilpotent G] [IsMulTorsionFree G]
    [Finite I] [Finite J] (hcard : Nat.card J = Nat.card I)
    {w : J → GX G I} (hw : IsNonsingular w)
    {v₁ v₂ : I → G} (hv₁ : v₁ ∈ V (.id G) (Set.range w)) (hv₂ : v₂ ∈ V (.id G) (Set.range w)) :
    v₁ = v₂ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨d, A, hd, hMA⟩ := Matrix.exists_mul_eq_smul_one_of_linearIndependent_rat
    (Matrix.of fun j i ↦ expSum i (w j)) (linearIndependent_matrix_rows_of_expSumRow hw)
  exact eq_of_square_right_inv hcard (fun H _ ↦ IsMulTorsionFree H) ‹_›
    (fun H _ _ _ ↦ Group.IsNilpotent.isMulTorsionFree_quotient_center) d hd.ne'
    (fun H _ _ htf z hz ↦ by
      have _ := htf
      exact eq_of_pow_eq_pow_of_commute hd.ne' (Commute.one_right z) (by simpa using hz))
    A hMA hv₁ hv₂

/-- **Shmel'kin's theorem (square uniqueness, non-singular `Set` form)**: a square finite
non-singular system (`S.ncard = Nat.card I`) over a torsion-free nilpotent group `G` has at most
one solution in `G`. -/
theorem IsNonsingularSystem.eq_of_mem_V_of_isNilpotent_isMulTorsionFree
    {G I : Type*} [Group G] [Group.IsNilpotent G] [IsMulTorsionFree G]
    [Finite I] {S : Set (GX G I)} (hS_fin : S.Finite) (hcard : S.ncard = Nat.card I)
    (hS : IsNonsingularSystem S)
    {v₁ v₂ : I → G} (hv₁ : v₁ ∈ V (.id G) S) (hv₂ : v₂ ∈ V (.id G) S) :
    v₁ = v₂ := by
  have _ : Finite S := hS_fin.to_subtype
  have hcard' : Nat.card S = Nat.card I := by simpa only [Nat.card_coe_set_eq] using hcard
  exact IsNonsingular.eq_of_mem_V_of_isNilpotent_isMulTorsionFree hcard' hS
    (mem_V.mpr (by rintro _ ⟨s, rfl⟩; exact mem_V.mp hv₁ s.1 s.2))
    (mem_V.mpr (by rintro _ ⟨s, rfl⟩; exact mem_V.mp hv₂ s.1 s.2))

/-- **Shmel'kin's theorem (square `∃!`, non-singular case)**: a square non-singular family
(`Nat.card J = Nat.card I`) over a divisible torsion-free nilpotent group `G` has a unique
solution in `G`. -/
theorem IsNonsingular.existsUnique_of_isNilpotent_isDivisible_isMulTorsionFree
    {G I J : Type*} [Group G] [Group.IsNilpotent G] [CommGroup.IsDivisible G] [IsMulTorsionFree G]
    [Finite I] [Finite J] (hcard : Nat.card J = Nat.card I)
    {w : J → GX G I} (hw : IsNonsingular w) :
    ∃! v : I → G, v ∈ V (.id G) (Set.range w) := by
  obtain ⟨v, hv⟩ := hw.isSolvableIn_of_isNilpotent_isDivisible_isMulTorsionFree
  exact ⟨v, hv, fun v' hv' ↦ hw.eq_of_mem_V_of_isNilpotent_isMulTorsionFree hcard hv' hv⟩

/-- **Shmel'kin's theorem (square `∃!`, non-singular `Set` form)**: a square finite non-singular
system (`S.ncard = Nat.card I`) over a divisible torsion-free nilpotent group `G` has a unique
solution in `G`. -/
theorem IsNonsingularSystem.existsUnique_of_isNilpotent_isDivisible_isMulTorsionFree
    {G I : Type*} [Group G] [Group.IsNilpotent G] [CommGroup.IsDivisible G] [IsMulTorsionFree G]
    [Finite I] {S : Set (GX G I)} (hS_fin : S.Finite) (hcard : S.ncard = Nat.card I)
    (hS : IsNonsingularSystem S) :
    ∃! v : I → G, v ∈ V (.id G) S := by
  obtain ⟨v, hv⟩ := hS.isSolvableIn_of_isNilpotent_isDivisible_isMulTorsionFree hS_fin
  exact ⟨v, hv, fun v' hv' ↦
    hS.eq_of_mem_V_of_isNilpotent_isMulTorsionFree hS_fin hcard hv' hv⟩

/-- **Shmel'kin's theorem (square uniqueness, unimodular case)**: a square unimodular family
(`Nat.card J = Nat.card I`) over a nilpotent group `G` has at most one solution in `G`. -/
theorem IsUnimodular.eq_of_mem_V_of_isNilpotent
    {G I J : Type*} [Group G] [Group.IsNilpotent G]
    [Finite I] [Finite J] (hcard : Nat.card J = Nat.card I)
    {w : J → GX G I} (hw : IsUnimodular w)
    {v₁ v₂ : I → G} (hv₁ : v₁ ∈ V (.id G) (Set.range w)) (hv₂ : v₂ ∈ V (.id G) (Set.range w)) :
    v₁ = v₂ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨A, hMA⟩ := Matrix.exists_mul_eq_one_of_forall_linearIndependent_zmod
    (Matrix.of fun j i ↦ expSum i (w j))
    (fun p hp ↦ linearIndependent_matrix_rows_of_expSumRow (hw p hp))
  exact eq_of_square_right_inv hcard (fun _ _ ↦ True) trivial (fun _ _ _ _ ↦ trivial) 1
    one_ne_zero (fun _ _ _ _ z hz ↦ pow_one z ▸ hz) A (by simp [hMA]) hv₁ hv₂

/-- **Shmel'kin's theorem (square uniqueness, unimodular `Set` form)**: a square finite unimodular
system (`S.ncard = Nat.card I`) over a nilpotent group `G` has at most one solution in `G`. -/
theorem IsUnimodularSystem.eq_of_mem_V_of_isNilpotent
    {G I : Type*} [Group G] [Group.IsNilpotent G]
    [Finite I] {S : Set (GX G I)} (hS_fin : S.Finite) (hcard : S.ncard = Nat.card I)
    (hS : IsUnimodularSystem S)
    {v₁ v₂ : I → G} (hv₁ : v₁ ∈ V (.id G) S) (hv₂ : v₂ ∈ V (.id G) S) :
    v₁ = v₂ := by
  have _ : Finite S := hS_fin.to_subtype
  have hcard' : Nat.card S = Nat.card I := by simpa only [Nat.card_coe_set_eq] using hcard
  exact IsUnimodular.eq_of_mem_V_of_isNilpotent hcard' hS
    (mem_V.mpr (by rintro _ ⟨s, rfl⟩; exact mem_V.mp hv₁ s.1 s.2))
    (mem_V.mpr (by rintro _ ⟨s, rfl⟩; exact mem_V.mp hv₂ s.1 s.2))

/-- **Shmel'kin's theorem (square `∃!`, unimodular case)**: a square unimodular family
(`Nat.card J = Nat.card I`) over a nilpotent group `G` has a unique solution in `G`. -/
theorem IsUnimodular.existsUnique_of_isNilpotent
    {G I J : Type*} [Group G] [Group.IsNilpotent G]
    [Finite I] [Finite J] (hcard : Nat.card J = Nat.card I)
    {w : J → GX G I} (hw : IsUnimodular w) :
    ∃! v : I → G, v ∈ V (.id G) (Set.range w) := by
  obtain ⟨v, hv⟩ := hw.isSolvableIn_of_isNilpotent
  exact ⟨v, hv, fun v' hv' ↦ hw.eq_of_mem_V_of_isNilpotent hcard hv' hv⟩

/-- **Shmel'kin's theorem (square `∃!`, unimodular `Set` form)**: a square finite unimodular system
(`S.ncard = Nat.card I`) over a nilpotent group `G` has a unique solution in `G`. -/
theorem IsUnimodularSystem.existsUnique_of_isNilpotent
    {G I : Type*} [Group G] [Group.IsNilpotent G]
    [Finite I] {S : Set (GX G I)} (hS_fin : S.Finite) (hcard : S.ncard = Nat.card I)
    (hS : IsUnimodularSystem S) :
    ∃! v : I → G, v ∈ V (.id G) S := by
  obtain ⟨v, hv⟩ := hS.isSolvableIn_of_isNilpotent hS_fin
  exact ⟨v, hv, fun v' hv' ↦ hS.eq_of_mem_V_of_isNilpotent hS_fin hcard hv' hv⟩

/-- **Shmel'kin's theorem (square uniqueness, `p`-nonsingular case)**: for prime `p`, a square
`p`-nonsingular family (`Nat.card J = Nat.card I`) over a `p'`-torsion-free nilpotent group `G`
has at most one solution in `G`. -/
theorem IsPNonsingular.eq_of_mem_V_of_isNilpotent_isPrimeToP
    {p : ℕ} (hp : p.Prime) {G I J : Type*} [Group G] [Group.IsNilpotent G]
    (htf : Group.IsPrimeToPTorsionFree p G)
    [Finite I] [Finite J] (hcard : Nat.card J = Nat.card I)
    {w : J → GX G I} (hw : IsPNonsingular p w)
    {v₁ v₂ : I → G} (hv₁ : v₁ ∈ V (.id G) (Set.range w)) (hv₂ : v₂ ∈ V (.id G) (Set.range w)) :
    v₁ = v₂ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨d, A, hd, hnd, hMA⟩ := Matrix.exists_mul_eq_smul_one_of_linearIndependent_zmod hp
    (Matrix.of fun j i ↦ expSum i (w j)) (linearIndependent_matrix_rows_of_expSumRow hw)
  exact eq_of_square_right_inv hcard (fun H _ ↦ Group.IsPrimeToPTorsionFree p H) htf
    (fun H _ _ htfH ↦ Group.IsNilpotent.isPrimeToPTorsionFree_quotient_center hp htfH) d hd.ne'
    (fun H _ _ htfH z hz ↦
      (htfH.subgroup (Subgroup.center H)).eq_one_of_pow_eq_one_of_not_dvd hd hnd hz)
    A hMA hv₁ hv₂

/-- **Shmel'kin's theorem (square uniqueness, `p`-nonsingular `Set` form)**: for prime `p`, a
square finite `p`-nonsingular system (`S.ncard = Nat.card I`) over a `p'`-torsion-free nilpotent
group `G` has at most one solution in `G`. -/
theorem IsPNonsingularSystem.eq_of_mem_V_of_isNilpotent_isPrimeToP
    {p : ℕ} (hp : p.Prime) {G I : Type*} [Group G] [Group.IsNilpotent G]
    (htf : Group.IsPrimeToPTorsionFree p G)
    [Finite I] {S : Set (GX G I)} (hS_fin : S.Finite) (hcard : S.ncard = Nat.card I)
    (hS : IsPNonsingularSystem p S)
    {v₁ v₂ : I → G} (hv₁ : v₁ ∈ V (.id G) S) (hv₂ : v₂ ∈ V (.id G) S) :
    v₁ = v₂ := by
  have _ : Finite S := hS_fin.to_subtype
  have hcard' : Nat.card S = Nat.card I := by simpa only [Nat.card_coe_set_eq] using hcard
  exact IsPNonsingular.eq_of_mem_V_of_isNilpotent_isPrimeToP hp htf hcard' hS
    (mem_V.mpr (by rintro _ ⟨s, rfl⟩; exact mem_V.mp hv₁ s.1 s.2))
    (mem_V.mpr (by rintro _ ⟨s, rfl⟩; exact mem_V.mp hv₂ s.1 s.2))

/-- **Shmel'kin's theorem (square `∃!`, `p`-nonsingular case)**: for prime `p`, a square
`p`-nonsingular family (`Nat.card J = Nat.card I`) over a `p'`-torsion-free, `p'`-divisible,
nilpotent group `G` has a unique solution in `G`. -/
theorem IsPNonsingular.existsUnique_of_isNilpotent_isPrimeToP
    {p : ℕ} (hp : p.Prime) {G I J : Type*} [Group G] [Group.IsNilpotent G]
    (htf : Group.IsPrimeToPTorsionFree p G) (hdiv : Group.IsPrimeToPDivisible p G)
    [Finite I] [Finite J] (hcard : Nat.card J = Nat.card I)
    {w : J → GX G I} (hw : IsPNonsingular p w) :
    ∃! v : I → G, v ∈ V (.id G) (Set.range w) := by
  obtain ⟨v, hv⟩ := hw.isSolvableIn_of_isNilpotent_isPrimeToP hp htf hdiv
  exact ⟨v, hv, fun v' hv' ↦ hw.eq_of_mem_V_of_isNilpotent_isPrimeToP hp htf hcard hv' hv⟩

/-- **Shmel'kin's theorem (square `∃!`, `p`-nonsingular `Set` form)**: for prime `p`, a square
finite `p`-nonsingular system (`S.ncard = Nat.card I`) over a `p'`-torsion-free, `p'`-divisible,
nilpotent group `G` has a unique solution in `G`. -/
theorem IsPNonsingularSystem.existsUnique_of_isNilpotent_isPrimeToP
    {p : ℕ} (hp : p.Prime) {G I : Type*} [Group G] [Group.IsNilpotent G]
    (htf : Group.IsPrimeToPTorsionFree p G) (hdiv : Group.IsPrimeToPDivisible p G)
    [Finite I] {S : Set (GX G I)} (hS_fin : S.Finite) (hcard : S.ncard = Nat.card I)
    (hS : IsPNonsingularSystem p S) :
    ∃! v : I → G, v ∈ V (.id G) S := by
  obtain ⟨v, hv⟩ := hS.isSolvableIn_of_isNilpotent_isPrimeToP hp htf hdiv hS_fin
  exact ⟨v, hv, fun v' hv' ↦
    hS.eq_of_mem_V_of_isNilpotent_isPrimeToP hp htf hS_fin hcard hv' hv⟩

end ShmelkinTheorem

end TauCeti.GroupAlgGeom

/-! ### 6. Nonabelian Nilpotent Intended-Domain Witnesses and Non-Square Counterexample -/

namespace TauCeti.HeisenbergGroup

/-- For any ring `R`, `TauCeti.HeisenbergGroup R` is nilpotent (of class at most `2`). -/
theorem isNilpotent (R : Type*) [Ring R] : Group.IsNilpotent (HeisenbergGroup R) := by
  refine ⟨2, eq_top_iff.mpr fun a _ ↦ ?_⟩
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  exact fun b ↦ Subgroup.upperCentralSeries_one (HeisenbergGroup R) ▸
    zAxis_le_center (commutatorElement_mem_zAxis a b)

/-- Over any nontrivial ring `R`, `TauCeti.HeisenbergGroup R` is nonabelian. -/
theorem not_isMulCommutative_of_nontrivial (R : Type*) [Ring R] [Nontrivial R] :
    ¬ IsMulCommutative (HeisenbergGroup R) := by
  intro hcomm
  have hz := congrArg HeisenbergGroup.z
    (commutatorElement_eq_one_iff_mul_comm.mpr
      (mul_comm' (⟨1, 0, 0⟩ : HeisenbergGroup R) ⟨0, 1, 0⟩))
  rw [commutatorElement_eq] at hz
  simp only [mul_one, mul_zero, sub_zero, one_z] at hz; exact one_ne_zero hz

/-- Over any torsion-free additive ring `R`, `TauCeti.HeisenbergGroup R` is torsion-free. -/
theorem isMulTorsionFree (R : Type*) [Ring R] [IsAddTorsionFree R] :
    IsMulTorsionFree (HeisenbergGroup R) := by
  refine IsMulTorsionFree.of_not_isOfFinOrder fun a ha hfin ↦ ha ?_
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hx := congrArg HeisenbergGroup.x hpow; have hy := congrArg HeisenbergGroup.y hpow
  rw [pow_eq, one_x] at hx; rw [pow_eq, one_y] at hy
  have hax : a.x = 0 :=
    eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all _ _) (by simpa using hx)
  have hay : a.y = 0 :=
    eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all _ _) (by simpa using hy)
  have hz := congrArg HeisenbergGroup.z hpow
  simp only [pow_eq, hax, zero_mul, smul_zero, add_zero, one_z] at hz
  have haz : a.z = 0 :=
    eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all _ _) (by simpa using hz)
  ext <;> assumption

/-- `TauCeti.HeisenbergGroup ℚ` is divisible (`CommGroup.IsDivisible`). -/
instance instIsDivisibleRat : CommGroup.IsDivisible (HeisenbergGroup ℚ) where
  exists_pow_eq g n hn := by
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let x : ℚ := g.x / n; let y : ℚ := g.y / n
    let z : ℚ := (g.z - (n.choose 2 : ℚ) * (x * y)) / n
    refine ⟨⟨x, y, z⟩, ?_⟩; rw [pow_eq]; ext
    · simp only [nsmul_eq_mul, x]; field_simp
    · simp only [nsmul_eq_mul, y]; field_simp
    · simp only [nsmul_eq_mul, x, y, z]; field_simp; ring

end TauCeti.HeisenbergGroup

namespace TauCeti.GroupAlgGeom

section Witnesses

/-- **Bullet 1 intended-domain witness**: over the nonabelian, divisible, torsion-free, nilpotent
group `TauCeti.HeisenbergGroup ℚ`, Mikheenko's non-unimodular `3 × 3` commutator system
(`det = -5`) has a unique solution inside `TauCeti.HeisenbergGroup ℚ`. -/
theorem shmelkin_heisenbergRat_mikheenkoWords :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup ℚ) ∧
      ¬ IsUnimodular
        (mikheenkoWords (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℚ) ⟨0, 1, 0⟩ ⟨0, 0, 1⟩) ∧
      ∃! v : Fin 3 → TauCeti.HeisenbergGroup ℚ,
        v ∈ V (.id _) (Set.range
          (mikheenkoWords (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℚ) ⟨0, 1, 0⟩ ⟨0, 0, 1⟩)) := by
  have _ := TauCeti.HeisenbergGroup.isNilpotent ℚ
  have _ := TauCeti.HeisenbergGroup.isMulTorsionFree ℚ
  let g₁ : TauCeti.HeisenbergGroup ℚ := ⟨1, 0, 0⟩
  let g₂ : TauCeti.HeisenbergGroup ℚ := ⟨0, 1, 0⟩
  let g₃ : TauCeti.HeisenbergGroup ℚ := ⟨0, 0, 1⟩
  have hns := isNonsingular_mikheenkoWords g₁ g₂ g₃
  exact ⟨TauCeti.HeisenbergGroup.not_isMulCommutative_of_nontrivial ℚ,
    not_isUnimodular_mikheenkoWords g₁ g₂ g₃,
    hns.existsUnique_of_isNilpotent_isDivisible_isMulTorsionFree rfl⟩

/-- **Bullet 2 intended-domain witness and Bullet 1 sharpness**: over the nonabelian, non-divisible,
nilpotent group `TauCeti.HeisenbergGroup ℤ`, the square unimodular commutator system
`{[x, y] x g₁⁻¹ = 1, y g₂⁻¹ = 1}` has a unique solution inside `TauCeti.HeisenbergGroup ℤ`,
whereas the non-singular (non-unimodular) equation `x ^ 2 = ⟨0, 0, 1⟩` has no solution in
`TauCeti.HeisenbergGroup ℤ`. -/
theorem shmelkin_heisenbergInt_unimodular :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup ℤ) ∧
      (∃! v : Fin 2 → TauCeti.HeisenbergGroup ℤ,
        v ∈ V (.id _) (Set.range (fun j : Fin 2 ↦
          let x : GX (TauCeti.HeisenbergGroup ℤ) (Fin 2) := inr (FreeGroup.of 0)
          let y : GX (TauCeti.HeisenbergGroup ℤ) (Fin 2) := inr (FreeGroup.of 1)
          match j with
          | 0 => x⁻¹ * y⁻¹ * x * y * x * (inl ⟨1, 0, 0⟩)⁻¹
          | 1 => y * (inl ⟨0, 1, 0⟩)⁻¹))) ∧
      (let u : Fin 1 → GX (TauCeti.HeisenbergGroup ℤ) (Fin 1) :=
        fun _ ↦ (inr (FreeGroup.of 0)) ^ 2 * (inl ⟨0, 0, 1⟩)⁻¹
       IsNonsingular u ∧ ¬ IsSolvableIn (TauCeti.HeisenbergGroup ℤ) (Set.range u)) := by
  have _ := TauCeti.HeisenbergGroup.isNilpotent ℤ
  let w : Fin 2 → GX (TauCeti.HeisenbergGroup ℤ) (Fin 2) := fun j ↦
    let x : GX (TauCeti.HeisenbergGroup ℤ) (Fin 2) := inr (FreeGroup.of 0)
    let y : GX (TauCeti.HeisenbergGroup ℤ) (Fin 2) := inr (FreeGroup.of 1)
    match j with
    | 0 => x⁻¹ * y⁻¹ * x * y * x * (inl ⟨1, 0, 0⟩)⁻¹
    | 1 => y * (inl ⟨0, 1, 0⟩)⁻¹
  have hw_exp : ∀ j i : Fin 2, expSum i (w j) = if j = i then 1 else 0 := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> simp [w]
  have hw_unim : IsUnimodular w := fun p hp ↦ by
    have _ : Fact p.Prime := ⟨hp⟩
    rw [isPNonsingular_iff, Fintype.linearIndependent_iff]; intro c hc j
    have h := congrArg (fun f : Fin 2 →₀ ZMod p ↦ f j) hc
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, expSumRow_apply, hw_exp, Finsupp.coe_zero, Pi.zero_apply] at h
    simpa using h
  let u : Fin 1 → GX (TauCeti.HeisenbergGroup ℤ) (Fin 1) :=
    fun _ ↦ (inr (FreeGroup.of 0)) ^ 2 * (inl ⟨0, 0, 1⟩)⁻¹
  have hu_ns : IsNonsingular u := by
    rw [isNonsingular_iff, Fintype.linearIndependent_iff]; intro c hc j
    have h := congrArg (fun f : Fin 1 →₀ ℚ ↦ f 0) hc
    simp only [Fintype.sum_unique, Fin.default_eq_zero, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, expSumRow_apply, u, expSum_mul, expSum_pow, expSum_inr_of,
      Finsupp.single_eq_same, expSum_inv, expSum_inl, neg_zero, add_zero, mul_one,
      Finsupp.coe_zero, Pi.zero_apply] at h
    fin_cases j; exact (mul_eq_zero.mp h).resolve_right (by norm_num)
  have hu_unsolv : ¬ IsSolvableIn (TauCeti.HeisenbergGroup ℤ) (Set.range u) := by
    rintro ⟨v, hv⟩; have hv0 := mem_V.mp hv (u 0) ⟨0, rfl⟩
    simp only [u, map_mul, map_pow, map_inv, eval_inr_of, eval_inl, MonoidHom.id_apply,
      mul_inv_eq_one] at hv0
    exact TauCeti.HeisenbergGroup.not_isProperPower_mk_zero_zero_one
      (Group.isProperPower_iff.mpr ⟨v 0, 2, le_rfl, hv0.symm⟩)
  exact ⟨TauCeti.HeisenbergGroup.not_isMulCommutative_of_nontrivial ℤ,
    hw_unim.existsUnique_of_isNilpotent rfl, ⟨hu_ns, hu_unsolv⟩⟩

/-- **Bullet 3 intended-domain witness**: over the nonabelian `2`-group
`TauCeti.HeisenbergGroup (ZMod 2)` (which is `2'`-torsion-free and `2'`-divisible, yet neither
torsion-free nor divisible), Mikheenko's `2`-nonsingular `3 × 3` system has a unique solution,
whereas the non-`2`-nonsingular equation `x ^ 2 = 1` has multiple solutions. -/
theorem shmelkin_heisenbergZModTwo_mikheenkoWords :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod 2)) ∧
      ¬ IsMulTorsionFree (TauCeti.HeisenbergGroup (ZMod 2)) ∧
      (∃! v : Fin 3 → TauCeti.HeisenbergGroup (ZMod 2),
        v ∈ V (.id _) (Set.range
          (mikheenkoWords (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 2))
            ⟨0, 1, 0⟩ ⟨0, 0, 1⟩))) ∧
      (let u : Fin 1 → GX (TauCeti.HeisenbergGroup (ZMod 2)) (Fin 1) :=
        fun _ ↦ (inr (FreeGroup.of 0)) ^ 2
       IsNonsingular u ∧ ¬ IsPNonsingular 2 u ∧
         ∃ v₁ v₂ : Fin 1 → TauCeti.HeisenbergGroup (ZMod 2),
           v₁ ∈ V (.id _) (Set.range u) ∧ v₂ ∈ V (.id _) (Set.range u) ∧ v₁ ≠ v₂) := by
  have hp2 := TauCeti.HeisenbergGroup.isPGroup_zmod 2
  have _ := hp2.isNilpotent
  have htf2 := hp2.isPrimeToPTorsionFree Nat.prime_two
  have hdiv2 := hp2.isPrimeToPDivisible Nat.prime_two
  have hnot_tf : ¬ IsMulTorsionFree (TauCeti.HeisenbergGroup (ZMod 2)) := by
    intro htf
    have hsq : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup (ZMod 2)) ^ 2 = 1 := by
      rw [TauCeti.HeisenbergGroup.pow_eq]; ext <;> decide
    have h1 : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup (ZMod 2)) = 1 :=
      eq_of_pow_eq_pow_of_commute (by decide : 2 ≠ 0) (Commute.one_right _) (by simpa using hsq)
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg TauCeti.HeisenbergGroup.z h1)
  let u : Fin 1 → GX (TauCeti.HeisenbergGroup (ZMod 2)) (Fin 1) :=
    fun _ ↦ (inr (FreeGroup.of 0)) ^ 2
  have hu_ns : IsNonsingular u := by
    rw [isNonsingular_iff, Fintype.linearIndependent_iff]; intro c hc j
    have h := congrArg (fun f : Fin 1 →₀ ℚ ↦ f 0) hc
    simp only [Fintype.sum_unique, Fin.default_eq_zero, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, expSumRow_apply, u, expSum_pow, expSum_inr_of, Finsupp.single_eq_same, mul_one,
      Finsupp.coe_zero, Pi.zero_apply] at h
    fin_cases j; exact (mul_eq_zero.mp h).resolve_right (by norm_num)
  have hu_not2 : ¬ IsPNonsingular 2 u := by
    intro h2
    have hzero : ∑ j : Fin 1, (1 : ZMod 2) • expSumRow (ZMod 2) (u j) = 0 := by
      refine Finsupp.ext fun i ↦ ?_; fin_cases i; dsimp only [u]
      rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul,
        expSumRow_apply, expSum_pow, expSum_inr_of, Fin.zero_eta, Finsupp.single_eq_same,
        mul_one, Finsupp.coe_zero, Pi.zero_apply, show ((((2 : ℕ) : ℤ) : ZMod 2)) = 0 from rfl]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp h2 (fun _ ↦ 1) hzero 0)
  let v₁ : Fin 1 → TauCeti.HeisenbergGroup (ZMod 2) := fun _ ↦ 1
  let v₂ : Fin 1 → TauCeti.HeisenbergGroup (ZMod 2) := fun _ ↦ ⟨0, 0, 1⟩
  have hv₂ : v₂ ∈ V (.id _) (Set.range u) := by
    rw [mem_V]; rintro _ ⟨j, rfl⟩; simp only [u, map_pow, eval_inr_of, v₂]
    rw [TauCeti.HeisenbergGroup.pow_eq]; ext <;> decide
  have hv_ne : v₁ ≠ v₂ := fun h ↦
    (by decide : (0 : ZMod 2) ≠ 1) (congrArg TauCeti.HeisenbergGroup.z (congrFun h 0))
  exact ⟨TauCeti.HeisenbergGroup.not_isMulCommutative_of_nontrivial (ZMod 2), hnot_tf,
    (isPNonsingular_two_mikheenkoWords _ _ _).existsUnique_of_isNilpotent_isPrimeToP
      Nat.prime_two htf2 hdiv2 rfl,
    ⟨hu_ns, hu_not2, v₁, v₂, by rw [mem_V]; rintro _ ⟨j, rfl⟩; simp [v₁], hv₂, hv_ne⟩⟩

/-- **Non-square uniqueness counterexample**: when `Nat.card J < Nat.card I`, uniqueness fails even
for a unimodular system over a divisible, torsion-free, abelian (hence nilpotent) group:
`w : Fin 1 → GX (Multiplicative ℚ) (Fin 2)` with `w 0 = inr (FreeGroup.of 0)` has two distinct
solutions in `Multiplicative ℚ`. -/
theorem not_unique_nonSquare_multiplicativeRat :
    let w : Fin 1 → GX (Multiplicative ℚ) (Fin 2) := fun _ ↦ inr (FreeGroup.of 0)
    IsUnimodular w ∧
      (∃ v₁ v₂ : Fin 2 → Multiplicative ℚ,
        v₁ ∈ V (.id _) (Set.range w) ∧ v₂ ∈ V (.id _) (Set.range w) ∧ v₁ ≠ v₂) := by
  let w : Fin 1 → GX (Multiplicative ℚ) (Fin 2) := fun _ ↦ inr (FreeGroup.of 0)
  have hw_unim : IsUnimodular w := fun p hp ↦ by
    have _ : Fact p.Prime := ⟨hp⟩
    rw [isPNonsingular_iff, Fintype.linearIndependent_iff]; intro c hc j
    have h := congrArg (fun f : Fin 2 →₀ ZMod p ↦ f 0) hc
    simp only [Fintype.sum_unique, Fin.default_eq_zero, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, expSumRow_apply, w, expSum_inr_of, Finsupp.single_eq_same, Int.cast_one,
      mul_one, Finsupp.coe_zero, Pi.zero_apply] at h
    fin_cases j; exact h
  let v₁ : Fin 2 → Multiplicative ℚ := fun _ ↦ 1
  let v₂ : Fin 2 → Multiplicative ℚ := fun i ↦ if i = 0 then 1 else Multiplicative.ofAdd (1 : ℚ)
  have hv_ne : v₁ ≠ v₂ := fun h ↦ by
    have h1 := congrFun h 1
    simp only [v₁, v₂, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h1
    exact one_ne_zero (Multiplicative.ofAdd.injective h1.symm)
  exact ⟨hw_unim, v₁, v₂, by rw [mem_V]; rintro _ ⟨j, rfl⟩; simp [v₁],
    by rw [mem_V]; rintro _ ⟨j, rfl⟩; simp [v₂], hv_ne⟩

end Witnesses

end TauCeti.GroupAlgGeom
