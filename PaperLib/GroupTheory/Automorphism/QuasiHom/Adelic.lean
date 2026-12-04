module

public import PaperLib.GroupTheory.Automorphism.QuasiHom.Basic
public import PaperLib.GroupTheory.Automorphism.QuasiHom.Category
public import PaperLib.GroupTheory.Automorphism.QuasiHom.Eudoxus
public import PaperLib.GroupTheory.Automorphism.QuasiHom.Prufer
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import TauCeti.Data.Nat.Prime.Basic

import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Floor
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Adelic Quasi-Endomorphism Ring Isomorphisms

Prime-localized quotient splitting (`PaperLib.Rat.LocalizedQuotient.prodAddEquivUnion`,
`PaperLib.Rat.LocalizedQuotient.splitPrimeAddEquiv`,
`PaperLib.Rat.LocalizedQuotient.directSumAddEquiv`,
`PaperLib.Rat.LocalizedQuotient.ratModIntEquiv`), the restricted $p$-adic product ring isomorphism
$\mathrm{QEnd}(T_P) \simeq \prod'_{p \in P} (\mathbb{Q}_p, \mathbb{Z}_p)$ for arbitrary prime sets
$P$ and its finite-prime specialization, and Hermans's adelic quasi-endomorphism ring isomorphisms
$\mathrm{QEnd}(\mathbb{Q}/\mathbb{Z}) \simeq \mathbb{A}_{\mathbb{Q}, f}$ and
$\mathrm{QEnd}(\mathbb{Q}) \simeq \mathbb{R} \times \mathbb{A}_{\mathbb{Q}, f} \simeq
\mathbb{A}_{\mathbb{Q}}$, proved under standard Lean axioms.

## Main definitions

- `PaperLib.Rat.LocalizedQuotient.incl`, `PaperLib.Rat.LocalizedQuotient.ofPrufer`,
  `PaperLib.Rat.LocalizedQuotient.congrSet`, `PaperLib.Rat.LocalizedQuotient.prodAddEquivUnion`,
  `PaperLib.Rat.LocalizedQuotient.splitPrimeAddEquiv`,
  `PaperLib.Rat.LocalizedQuotient.directSumAddEquiv`,
  `PaperLib.Rat.LocalizedQuotient.ratModIntEquiv`
- `PaperLib.QuasiEnd.RestrictedPadicProd`, `PaperLib.QuasiEnd.localizedQuotientProj`,
  `PaperLib.QuasiEnd.localizedQuotientRingEquivRestrictedPadic`,
  `PaperLib.QuasiEnd.restrictedPadicProdEquivPi`, `PaperLib.QuasiEnd.localizedQuotientRingEquivPi`
- `PaperLib.QuasiEnd.restrictedPadicProdUnivEquivFiniteAdele`,
  `PaperLib.QuasiEnd.ratModIntRingEquivFiniteAdele`, `PaperLib.QuasiHom.ratEquivIntProdRatModInt`,
  `PaperLib.QuasiEnd.ratRingEquivRealProdFiniteAdele`,
  `PaperLib.QuasiEnd.ratRingEquivRealProdRestrictedPadic`, `PaperLib.QuasiEnd.ratRingEquivAdele`

## Main results

- `PaperLib.QuasiHom.subsingleton_ratModInt_int`, `PaperLib.QuasiHom.subsingleton_int_ratModInt`
- `PaperLib.QuasiEnd.ratRingEquivAdele_mulLeft`, `PaperLib.QuasiEnd.nontrivial_ratModInt`,
  `PaperLib.QuasiEnd.nontrivial_rat`, `PaperLib.QuasiEnd.not_mem_range_coe_inv_prime`

-:
  - `\label{prop:gt-quasihom-adelic-splitting}`:
    `PaperLib.Rat.LocalizedQuotient.prodAddEquivUnion`,
    `PaperLib.Rat.LocalizedQuotient.splitPrimeAddEquiv`,
    `PaperLib.Rat.LocalizedQuotient.directSumAddEquiv`,
    `PaperLib.Rat.LocalizedQuotient.ratModIntEquiv`
  - `\label{thm:gt-quasihom-adelic-restricted-prod}`: `PaperLib.QuasiEnd.RestrictedPadicProd`,
    `PaperLib.QuasiEnd.localizedQuotientProj`,
    `PaperLib.QuasiEnd.localizedQuotientRingEquivRestrictedPadic`,
    `PaperLib.QuasiEnd.restrictedPadicProdEquivPi`, `PaperLib.QuasiEnd.localizedQuotientRingEquivPi`
  - `\label{thm:gt-quasihom-adelic-rat}`:
    `PaperLib.QuasiEnd.restrictedPadicProdUnivEquivFiniteAdele`,
    `PaperLib.QuasiEnd.ratModIntRingEquivFiniteAdele`,
    `PaperLib.QuasiHom.ratEquivIntProdRatModInt`, `PaperLib.QuasiHom.subsingleton_ratModInt_int`,
    `PaperLib.QuasiHom.subsingleton_int_ratModInt`,
    `PaperLib.QuasiEnd.ratRingEquivRealProdFiniteAdele`,
    `PaperLib.QuasiEnd.ratRingEquivRealProdRestrictedPadic`,
    `PaperLib.QuasiEnd.ratRingEquivAdele`, `PaperLib.QuasiEnd.ratRingEquivAdele_mulLeft`

## References

- L. Fuchs, *Infinite Abelian Groups*, Academic Press, New York, 1970.
- D. M. Arnold, *Finite Rank Torsion Free Abelian Groups and Rings*, Springer-Verlag, Berlin,
  1982, `doi:10.1007/bfb0094245`.
- S. Lang, *Algebra*, 3rd ed., Springer-Verlag, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
- N. A'Campo, *A natural construction for the real numbers*, `arXiv:math/0301015`, 2003.
- R. D. Arthan, *The Eudoxus real numbers*, `arXiv:math/0405454`, 2004.
-/

public section

namespace PaperLib

open scoped RestrictedProduct NumberField DirectSum

/-! ### Private arithmetic and torsion helpers -/

private lemma den_dvd_of_eq_div_natCast {q : ℚ} {a : ℤ} {d : ℕ} (hd : d ≠ 0)
    (hq : q = (a : ℚ) / (d : ℚ)) : q.den ∣ d := by
  have hmul : (q.num : ℚ) * (d : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    rw [← Rat.mul_den_eq_num q, hq]; field_simp [hdq]
  have hint : q.num * (d : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmul
  have hdvd_z : (q.den : ℤ) ∣ q.num * (d : ℤ) := ⟨a, by rw [hint, mul_comm]⟩
  have hdvd_n : q.den ∣ q.num.natAbs * d := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_z
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_n

private lemma div_natCast_mem_addSubgroupInvPrimes_of_prime_dvd {J : Set ℕ} {a : ℤ} {d : ℕ}
    (hd : d ≠ 0) (hdiv : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ J) :
    (a : ℚ) / (d : ℚ) ∈ Rat.addSubgroupInvPrimes J :=
  Rat.mem_addSubgroupInvPrimes.mpr fun p hp hpdvd ↦
    hdiv p hp (hpdvd.trans (den_dvd_of_eq_div_natCast hd rfl))

private lemma exists_mul_eq_of_prime_dvd_union {P Q : Set ℕ} {n : ℕ} (hn : n ≠ 0)
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ n → r ∈ P ∪ Q) :
    ∃ d₁ d₂ : ℕ, n = d₁ * d₂ ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧
      (∀ r : ℕ, r.Prime → r ∣ d₁ → r ∈ P) ∧ (∀ r : ℕ, r.Prime → r ∣ d₂ → r ∈ Q) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  by_cases hn1 : n = 1
  · exact ⟨1, 1, by omega, one_ne_zero, one_ne_zero,
      fun _ hr h1 ↦ (hr.not_dvd_one h1).elim, fun _ hr h1 ↦ (hr.not_dvd_one h1).elim⟩
  · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
    have hm0 : m ≠ 0 := fun hm ↦ hn (by rw [hm, mul_zero])
    obtain ⟨m₁, m₂, hm_eq, hm₁, hm₂, hP₁, hQ₂⟩ :=
      ih m (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt) hm0
        (fun r hr hrm ↦ hdiv r hr (dvd_mul_of_dvd_right hrm p))
    rcases hdiv p hp (dvd_mul_right p m) with hpP | hpQ
    · refine ⟨p * m₁, m₂, by rw [hm_eq, mul_assoc], mul_ne_zero hp.ne_zero hm₁, hm₂, ?_, hQ₂⟩
      intro r hr hrd; rcases hr.dvd_mul.mp hrd with hrp | hrm₁
      · rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp hrp]
      · exact hP₁ r hr hrm₁
    · refine ⟨m₁, p * m₂, by rw [hm_eq]; ring, hm₁, mul_ne_zero hp.ne_zero hm₂, hP₁, ?_⟩
      intro r hr hrd; rcases hr.dvd_mul.mp hrd with hrp | hrm₂
      · rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp hrp]
      · exact hQ₂ r hr hrm₂

private lemma coprime_of_disjoint_prime_divisors {P Q : Set ℕ} (hdisj : Disjoint P Q)
    {d₁ d₂ : ℕ} (h₁ : ∀ r : ℕ, r.Prime → r ∣ d₁ → r ∈ P)
    (h₂ : ∀ r : ℕ, r.Prime → r ∣ d₂ → r ∈ Q) : Nat.Coprime d₁ d₂ := by
  by_contra hnc; obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hnc
  exact hdisj.le_bot ⟨h₁ r hr (hrg.trans (Nat.gcd_dvd_left d₁ d₂)),
    h₂ r hr (hrg.trans (Nat.gcd_dvd_right d₁ d₂))⟩

private lemma exists_prime_pow_mul_coprime {n : ℕ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    ∃ p k m : ℕ, p.Prime ∧ p ∣ n ∧ n = p ^ k * m ∧ m < n ∧ m ≠ 0 ∧ Nat.Coprime (p ^ k) m := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
  suffices h : ∀ t : ℕ, t ≠ 0 → ∃ k m : ℕ, t = p ^ k * m ∧ m ≠ 0 ∧ ¬ p ∣ m by
    obtain ⟨k, m, hnm, hm0, hndvd⟩ := h n hn0
    have hk0 : k ≠ 0 := by rintro rfl; rw [pow_zero, one_mul] at hnm; exact hndvd (hnm ▸ hpn)
    have hmlt : m < n := hnm ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0)
      (one_lt_pow₀ hp.one_lt hk0)
    exact ⟨p, k, m, hp, hpn, hnm, hmlt, hm0, (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k⟩
  intro t; induction t using Nat.strong_induction_on with | ind t ih =>
  intro ht0; by_cases hpt : p ∣ t
  · obtain ⟨u, rfl⟩ := hpt
    have hu0 : u ≠ 0 := fun hu ↦ ht0 (by rw [hu, mul_zero])
    obtain ⟨k, m, rfl, hm0, hndvd⟩ :=
      ih u (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hu0) hp.one_lt) hu0
    exact ⟨k + 1, m, by rw [pow_succ', mul_assoc], hm0, hndvd⟩
  · exact ⟨0, t, by simp, ht0, hpt⟩

private lemma submonoid_closure_pos {J : Set ℕ} (hJ : ∀ p ∈ J, p.Prime)
    {L : ℕ} (hL : L ∈ Submonoid.closure J) : 0 < L :=
  Submonoid.closure_induction (fun p hp ↦ (hJ p hp).pos) Nat.one_pos
    (fun _ _ _ _ ha hb ↦ Nat.mul_pos ha hb) hL

private lemma exists_nsmul_eq_zero_of_finite {A : Type*} [AddCommGroup A]
    (P : Submonoid ℕ) (hA : ∀ x : A, ∃ n ∈ P, n • x = 0) {s : Set A} (hs : s.Finite) :
    ∃ N ∈ P, ∀ x ∈ s, N • x = 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, P.one_mem, fun _ h ↦ h.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨n₁, hn₁, ha⟩ := hA a; obtain ⟨n₂, hn₂, hs_kill⟩ := ih
    refine ⟨n₁ * n₂, P.mul_mem hn₁ hn₂, fun y hy ↦ ?_⟩
    rcases hy with rfl | hy
    · rw [mul_nsmul, ha, nsmul_zero]
    · rw [mul_comm, mul_nsmul, hs_kill y hy, nsmul_zero]

private def addMonoidHomOfAlmostHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (L : ℕ) (f : AlmostHom A B) (hL : ∀ d ∈ f.defectSet, L • d = 0) : A →+ B where
  toFun x := L • f x
  map_zero' := by
    have h0 : L • f 0 - L • f 0 - L • f 0 = 0 := by
      simpa only [add_zero, smul_sub] using hL _ (f.sub_sub_mem_defectSet 0 0)
    rwa [sub_self, zero_sub, neg_eq_zero] at h0
  map_add' x y := by
    have h0 := hL _ (f.sub_sub_mem_defectSet x y)
    rw [smul_sub, smul_sub, sub_eq_zero] at h0
    exact (eq_add_of_sub_eq h0).trans (add_comm _ _)

private lemma localizedQuotient_exists_closure_nsmul_eq_zero {J : Set ℕ}
    (x : Rat.LocalizedQuotient J) : ∃ L ∈ Submonoid.closure J, L • x = 0 := by
  induction x using Rat.LocalizedQuotient.induction_on with | _ q =>
  refine ⟨(q : ℚ).den, ?_, ?_⟩
  · have hden : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p ∈ J) →
        n ∈ Submonoid.closure J := by
      intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro hn0 hdiv; by_cases hn1 : n = 1
      · exact hn1 ▸ Submonoid.one_mem _
      · obtain ⟨p, hp, ⟨m, rfl⟩⟩ := Nat.exists_prime_and_dvd hn1
        have hm0 : m ≠ 0 := fun hm ↦ hn0 (by rw [hm, mul_zero])
        exact Submonoid.mul_mem _ (Submonoid.subset_closure (hdiv p hp (dvd_mul_right p m)))
          (ih m (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt) hm0
            fun r hr hrdvd ↦ hdiv r hr (dvd_mul_of_dvd_right hrdvd p))
    exact hden (q : ℚ).den (q : ℚ).den_nz (Rat.mem_addSubgroupInvPrimes.mp q.2)
  · rw [← map_nsmul, Rat.LocalizedQuotient.mk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨(q : ℚ).num, by
      rw [zsmul_one, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]⟩

private lemma localizedQuotient_torsion_finite {J : Set ℕ} {L : ℕ} (hL : 0 < L) :
    ({x : Rat.LocalizedQuotient J | L • x = 0} : Set (Rat.LocalizedQuotient J)).Finite := by
  have hL0 : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hex : ∀ x : {x : Rat.LocalizedQuotient J // L • x = 0},
      ∃ j : Fin L, (Rat.LocalizedQuotient.fracPart x.1 : ℚ) = (j.1 : ℚ) / (L : ℚ) := by
    rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp <| Rat.mem_intSubgroupInInvPrimes.mp <|
      Rat.LocalizedQuotient.mk_eq_zero_iff.mp
        (by rw [map_nsmul, Rat.LocalizedQuotient.mk_fracPart, hx] :
          Rat.LocalizedQuotient.mk J (L • Rat.LocalizedQuotient.fracPart x) = 0)
    have hkq : (k : ℚ) = (L : ℚ) * (Rat.LocalizedQuotient.fracPart x : ℚ) := by
      simpa [zsmul_one, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul] using hk
    have hk0 : 0 ≤ k := by
      exact_mod_cast (hkq.symm ▸
        mul_nonneg (Nat.cast_nonneg L) (Rat.LocalizedQuotient.fracPart_nonneg x))
    have hkL : k < (L : ℤ) := by
      exact_mod_cast (show (k : ℚ) < (L : ℚ) by
        rw [hkq]; simpa using mul_lt_mul_of_pos_left
          (Rat.LocalizedQuotient.fracPart_lt_one x) (Nat.cast_pos.mpr hL))
    refine ⟨⟨k.natAbs, by zify; rwa [abs_of_nonneg hk0]⟩, ?_⟩
    have hk_nat : (k.natAbs : ℚ) = (k : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hk0]
    change (Rat.LocalizedQuotient.fracPart x : ℚ) = (k.natAbs : ℚ) / (L : ℚ)
    rw [hk_nat, hkq, mul_div_cancel_left₀ _ hL0]
  choose φ hφ using hex
  exact Set.finite_coe_iff.mp <| Finite.of_injective φ fun x y hxy ↦ Subtype.ext <| by
    have hfrac : Rat.LocalizedQuotient.fracPart x.1 = Rat.LocalizedQuotient.fracPart y.1 := by
      ext; rw [hφ x, hφ y, hxy]
    rw [← Rat.LocalizedQuotient.mk_fracPart x.1, ← Rat.LocalizedQuotient.mk_fracPart y.1, hfrac]

/-! ### Section 1: Inclusions, Disjoint Splitting, Direct Sum, and $\mathbb{Q}/\mathbb{Z}$ -/

namespace Rat.LocalizedQuotient

open _root_.Rat

/-- Canonical inclusion homomorphism `LocalizedQuotient J₁ →+ LocalizedQuotient J₂` induced by
`J₁ ⊆ J₂`. -/
def incl {J₁ J₂ : Set ℕ} (h : J₁ ⊆ J₂) : LocalizedQuotient J₁ →+ LocalizedQuotient J₂ :=
  QuotientAddGroup.lift (intSubgroupInInvPrimes J₁)
    ((mk J₂).comp (AddSubgroup.inclusion (addSubgroupInvPrimes_mono h))) fun q hq ↦ by
      rw [_root_.AddMonoidHom.mem_ker, _root_.AddMonoidHom.comp_apply, mk_eq_zero_iff,
        mem_intSubgroupInInvPrimes]
      exact mem_intSubgroupInInvPrimes.mp hq

@[simp] theorem incl_mk {J₁ J₂ : Set ℕ} (h : J₁ ⊆ J₂) (q : addSubgroupInvPrimes J₁) :
    incl h (mk J₁ q) = mk J₂ ⟨q.1, addSubgroupInvPrimes_mono h q.2⟩ := by rfl

/-- `Rat.LocalizedQuotient.incl` is injective. -/
theorem incl_injective {J₁ J₂ : Set ℕ} (h : J₁ ⊆ J₂) : Function.Injective (incl h) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  induction x using induction_on with | _ q =>
  rw [incl_mk, mk_eq_zero_iff, mem_intSubgroupInInvPrimes] at hx
  exact mk_eq_zero_iff.mpr (mem_intSubgroupInInvPrimes.mpr hx)

@[simp] theorem incl_refl (J : Set ℕ) : incl (Set.Subset.refl J) = _root_.AddMonoidHom.id _ := by
  ext x; induction x using induction_on with | _ q => rfl

@[simp] theorem incl_comp {J₁ J₂ J₃ : Set ℕ} (h₁₂ : J₁ ⊆ J₂) (h₂₃ : J₂ ⊆ J₃) :
    (incl h₂₃).comp (incl h₁₂) = incl (h₁₂.trans h₂₃) := by
  ext x; induction x using induction_on with | _ q => rfl

/-- Canonical additive equivalence `LocalizedQuotient J₁ ≃+ LocalizedQuotient J₂` from `J₁ = J₂`. -/
def congrSet {J₁ J₂ : Set ℕ} (h : J₁ = J₂) : LocalizedQuotient J₁ ≃+ LocalizedQuotient J₂ where
  toFun := incl h.le
  invFun := incl h.symm.le
  left_inv x := by induction x using induction_on with | _ q => rfl
  right_inv x := by induction x using induction_on with | _ q => rfl
  map_add' := map_add (incl h.le)

/-- Definitional unfolding of `Rat.LocalizedQuotient.congrSet`. -/
theorem congrSet_def {J₁ J₂ : Set ℕ} (h : J₁ = J₂) :
    (congrSet h).toAddMonoidHom = incl h.le := by rfl

@[simp] theorem congrSet_apply {J₁ J₂ : Set ℕ} (h : J₁ = J₂) (x : LocalizedQuotient J₁) :
    congrSet h x = incl h.le x := by rfl

@[simp] theorem congrSet_symm {J₁ J₂ : Set ℕ} (h : J₁ = J₂) :
    (congrSet h).symm = congrSet h.symm := by rfl

/-- Canonical embedding of the Prüfer $p$-group into `LocalizedQuotient P` for $p \in P$. -/
def ofPrufer {P : Set ℕ} {p : ℕ} (hp : p ∈ P) : PruferGroup p →+ LocalizedQuotient P :=
  (incl (Set.singleton_subset_iff.mpr hp)).comp (pruferAddEquiv p).symm.toAddMonoidHom

/-- Definitional unfolding of `Rat.LocalizedQuotient.ofPrufer`. -/
theorem ofPrufer_def {P : Set ℕ} {p : ℕ} (hp : p ∈ P) :
    ofPrufer hp =
      (incl (Set.singleton_subset_iff.mpr hp)).comp (pruferAddEquiv p).symm.toAddMonoidHom := by
  rfl

@[simp] theorem ofPrufer_mk {P : Set ℕ} {p : ℕ} (hp : p ∈ P) (q : addSubgroupInvPrime p) :
    ofPrufer hp (pruferQuotientMk p q) =
      mk P ⟨q.1, addSubgroupInvPrimes_mono (Set.singleton_subset_iff.mpr hp) q.2⟩ := by rfl

@[simp] theorem incl_ofPrufer {J₁ J₂ : Set ℕ} (h : J₁ ⊆ J₂) {p : ℕ} (hp : p ∈ J₁)
    (x : PruferGroup p) : incl h (ofPrufer hp x) = ofPrufer (h hp) x := by
  simp only [ofPrufer_def, _root_.AddMonoidHom.comp_apply,
    ← _root_.AddMonoidHom.comp_apply (incl h), incl_comp]

/-- `Rat.LocalizedQuotient.ofPrufer` is injective. -/
theorem ofPrufer_injective {P : Set ℕ} {p : ℕ} (hp : p ∈ P) :
    Function.Injective (ofPrufer hp) := by
  rw [ofPrufer_def]
  exact (incl_injective (Set.singleton_subset_iff.mpr hp)).comp (pruferAddEquiv p).symm.injective

/-- For disjoint sets `P Q : Set ℕ`, the canonical map
`LocalizedQuotient P × LocalizedQuotient Q →+ LocalizedQuotient (P ∪ Q)` sending `(x, y)` to
`incl x + incl y` is an additive group isomorphism. -/
noncomputable def prodAddEquivUnion {P Q : Set ℕ} (hdisj : Disjoint P Q) :
    LocalizedQuotient P × LocalizedQuotient Q ≃+ LocalizedQuotient (P ∪ Q) :=
  _root_.AddEquiv.ofBijective
    ((incl Set.subset_union_left).comp (_root_.AddMonoidHom.fst _ _) +
      (incl Set.subset_union_right).comp (_root_.AddMonoidHom.snd _ _)) <| by
    constructor
    · rw [injective_iff_map_eq_zero]; rintro ⟨x, y⟩ hxy
      induction x using induction_on with | _ q₁ =>
      induction y using induction_on with | _ q₂ =>
      change incl Set.subset_union_left (mk P q₁) + incl Set.subset_union_right (mk Q q₂) = 0 at hxy
      rw [incl_mk, incl_mk, ← map_add, mk_eq_zero_iff, mem_intSubgroupInInvPrimes] at hxy
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hxy
      have hq₁_eq : (q₁ : ℚ) = (k : ℚ) - (q₂ : ℚ) := by
        have : (k : ℚ) = (q₁ : ℚ) + (q₂ : ℚ) := by simpa [zsmul_one] using hk
        linarith
      have hq₁_in_Q : (q₁ : ℚ) ∈ addSubgroupInvPrimes Q :=
        hq₁_eq ▸ (addSubgroupInvPrimes Q).sub_mem (intCast_mem_addSubgroupInvPrimes Q k) q₂.2
      have hden1 : (q₁ : ℚ).den = 1 := by
        by_contra hne; obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne
        exact hdisj.le_bot ⟨(mem_addSubgroupInvPrimes.mp q₁.2) r hr hrdvd,
          (mem_addSubgroupInvPrimes.mp hq₁_in_Q) r hr hrdvd⟩
      have hq₁_int : (q₁ : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ) :=
        AddSubgroup.mem_zmultiples_iff.mpr ⟨(q₁ : ℚ).num, by
          rw [zsmul_one, ← _root_.Rat.mul_den_eq_num (q₁ : ℚ), hden1, Nat.cast_one, mul_one]⟩
      have hq₂_int : (q₂ : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ) := by
        have hq₂_eq : (q₂ : ℚ) = (k : ℚ) - (q₁ : ℚ) := by linarith
        rw [hq₂_eq]
        exact (AddSubgroup.zmultiples (1 : ℚ)).sub_mem
          (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩) hq₁_int
      exact Prod.ext (mk_eq_zero_iff.mpr (mem_intSubgroupInInvPrimes.mpr hq₁_int))
        (mk_eq_zero_iff.mpr (mem_intSubgroupInInvPrimes.mpr hq₂_int))
    · intro z; induction z using induction_on with | _ q =>
      obtain ⟨d₁, d₂, hden, hd₁, hd₂, hP₁, hQ₂⟩ :=
        exists_mul_eq_of_prime_dvd_union (q : ℚ).den_nz (mem_addSubgroupInvPrimes.mp q.2)
      obtain ⟨a, b, hab⟩ := (coprime_of_disjoint_prime_divisors hdisj hP₁ hQ₂).isCoprime
      let q₁ : addSubgroupInvPrimes P := ⟨((q : ℚ).num * b : ℚ) / (d₁ : ℚ), by
        simpa only [Int.cast_mul] using
          div_natCast_mem_addSubgroupInvPrimes_of_prime_dvd (a := (q : ℚ).num * b) hd₁ hP₁⟩
      let q₂ : addSubgroupInvPrimes Q := ⟨((q : ℚ).num * a : ℚ) / (d₂ : ℚ), by
        simpa only [Int.cast_mul] using
          div_natCast_mem_addSubgroupInvPrimes_of_prime_dvd (a := (q : ℚ).num * a) hd₂ hQ₂⟩
      refine ⟨(mk P q₁, mk Q q₂), ?_⟩
      change incl Set.subset_union_left (mk P q₁) + incl Set.subset_union_right (mk Q q₂) =
        mk (P ∪ Q) q
      rw [incl_mk, incl_mk, ← map_add]; congr 1; apply Subtype.ext
      change (q₁ : ℚ) + (q₂ : ℚ) = (q : ℚ)
      have hd₁q : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁
      have hd₂q : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂
      have habq : (a : ℚ) * (d₁ : ℚ) + (b : ℚ) * (d₂ : ℚ) = 1 := by exact_mod_cast hab
      have hq_eq : (q : ℚ) = ((q : ℚ).num : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) := by
        rw [← Nat.cast_mul, ← hden, _root_.Rat.num_div_den]
      rw [hq_eq]; dsimp only [q₁, q₂]; field_simp; linear_combination ((q : ℚ).num : ℚ) * habq

/-- Definitional characterization of `Rat.LocalizedQuotient.prodAddEquivUnion`. -/
theorem prodAddEquivUnion_def {P Q : Set ℕ} (hdisj : Disjoint P Q) :
    (prodAddEquivUnion hdisj).toAddMonoidHom =
      (incl Set.subset_union_left).comp (_root_.AddMonoidHom.fst _ _) +
        (incl Set.subset_union_right).comp (_root_.AddMonoidHom.snd _ _) := by rfl

@[simp] theorem prodAddEquivUnion_apply {P Q : Set ℕ} (hdisj : Disjoint P Q)
    (x : LocalizedQuotient P) (y : LocalizedQuotient Q) :
    prodAddEquivUnion hdisj (x, y) =
      incl Set.subset_union_left x + incl Set.subset_union_right y := by rfl

/-- Splitting off a single prime $p \in P$ from `LocalizedQuotient P`:
$T_P \simeq \mathbb{Z}(p^\infty) \times T_{P \setminus \{p\}}$. -/
noncomputable def splitPrimeAddEquiv {P : Set ℕ} {p : ℕ} (hp : p ∈ P) :
    LocalizedQuotient P ≃+ PruferGroup p × LocalizedQuotient (P \ {p}) :=
  ((congrSet (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hp)).symm).trans
    (prodAddEquivUnion disjoint_sdiff_self_right).symm).trans
    (_root_.AddEquiv.prodCongr (pruferAddEquiv p) (_root_.AddEquiv.refl _))

/-- Definitional unfolding of `Rat.LocalizedQuotient.splitPrimeAddEquiv`. -/
theorem splitPrimeAddEquiv_def {P : Set ℕ} {p : ℕ} (hp : p ∈ P) :
    splitPrimeAddEquiv hp =
      ((congrSet (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hp)).symm).trans
        (prodAddEquivUnion disjoint_sdiff_self_right).symm).trans
        (_root_.AddEquiv.prodCongr (pruferAddEquiv p) (_root_.AddEquiv.refl _)) := by rfl

@[simp] theorem splitPrimeAddEquiv_symm_apply {P : Set ℕ} {p : ℕ} (hp : p ∈ P)
    (x : PruferGroup p) (y : LocalizedQuotient (P \ {p})) :
    (splitPrimeAddEquiv hp).symm (x, y) = ofPrufer hp x + incl Set.sdiff_subset y := by
  change incl (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hp)).le
    (prodAddEquivUnion disjoint_sdiff_self_right ((pruferAddEquiv p).symm x, y)) = _
  rw [prodAddEquivUnion_apply, map_add, ← _root_.AddMonoidHom.comp_apply, incl_comp,
    ← _root_.AddMonoidHom.comp_apply, incl_comp]
  rfl

@[simp] theorem splitPrimeAddEquiv_ofPrufer {P : Set ℕ} {p : ℕ} (hp : p ∈ P)
    (x : PruferGroup p) : splitPrimeAddEquiv hp (ofPrufer hp x) = (x, 0) := by
  apply (splitPrimeAddEquiv hp).symm.injective
  rw [_root_.AddEquiv.symm_apply_apply, splitPrimeAddEquiv_symm_apply, map_zero, add_zero]

@[simp] theorem splitPrimeAddEquiv_incl_diff {P : Set ℕ} {p : ℕ} (hp : p ∈ P)
    (y : LocalizedQuotient (P \ {p})) :
    splitPrimeAddEquiv hp (incl Set.sdiff_subset y) = (0, y) := by
  apply (splitPrimeAddEquiv hp).symm.injective
  rw [_root_.AddEquiv.symm_apply_apply, splitPrimeAddEquiv_symm_apply, map_zero, zero_add]

/-- Primary direct-sum decomposition of `LocalizedQuotient P`:
$\bigoplus_{p \in P} \mathbb{Z}(p^\infty) \simeq T_P$. -/
noncomputable def directSumAddEquiv (P : Set ℕ) :
    (⨁ p : P, PruferGroup p.1) ≃+ LocalizedQuotient P := by
  classical
  refine _root_.AddEquiv.ofBijective (DirectSum.toAddMonoid fun p : P ↦ ofPrufer p.2) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro x hx; ext p
    have hsplit : x = DirectSum.of (fun q : P ↦ PruferGroup q.1) p (x p) +
        ∑ q ∈ x.support.erase p, DirectSum.of (fun r : P ↦ PruferGroup r.1) q (x q) := by
      by_cases hp : p ∈ x.support
      · conv_lhs => rw [← DirectSum.sum_support_of x, ← Finset.add_sum_erase _ _ hp]
      · have hxp : x p = 0 := by simpa [DFinsupp.mem_support_toFun] using hp
        rw [hxp, map_zero, zero_add, Finset.erase_eq_of_notMem hp, DirectSum.sum_support_of x]
    let y : LocalizedQuotient (P \ {p.1}) :=
      ∑ q ∈ (x.support.erase p).attach,
        ofPrufer (Set.mem_sdiff_singleton.mpr
          ⟨q.1.2, fun hq ↦ Finset.ne_of_mem_erase q.2 (Subtype.ext hq)⟩) (x q.1)
    have hsum_eq : DirectSum.toAddMonoid (fun q : P ↦ ofPrufer q.2)
        (∑ q ∈ x.support.erase p, DirectSum.of (fun r : P ↦ PruferGroup r.1) q (x q)) =
        incl Set.sdiff_subset y := by
      rw [map_sum, map_sum, ← Finset.sum_attach (x.support.erase p)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [DirectSum.toAddMonoid_of, incl_ofPrufer]
    have h0 : ofPrufer p.2 (x p) + incl Set.sdiff_subset y = 0 := by
      rw [hsplit, map_add, DirectSum.toAddMonoid_of, hsum_eq] at hx; exact hx
    have hpair : splitPrimeAddEquiv p.2 (ofPrufer p.2 (x p) + incl Set.sdiff_subset y) =
        (x p, y) := by
      rw [map_add, splitPrimeAddEquiv_ofPrufer, splitPrimeAddEquiv_incl_diff, Prod.mk_add_mk,
        add_zero, zero_add]
    rw [h0, map_zero] at hpair
    exact (Prod.mk.inj hpair.symm).1
  · intro z; induction z using induction_on with | _ q =>
    suffices hgen : ∀ (n : ℕ) (hn0 : n ≠ 0) (hdiv : ∀ r : ℕ, r.Prime → r ∣ n → r ∈ P) (a : ℤ),
        ∃ x : ⨁ p : P, PruferGroup p.1,
          DirectSum.toAddMonoid (fun p : P ↦ ofPrufer p.2) x =
            mk P ⟨(a : ℚ) / (n : ℚ), div_natCast_mem_addSubgroupInvPrimes_of_prime_dvd hn0 hdiv⟩ by
      obtain ⟨x, hx⟩ :=
        hgen (q : ℚ).den (q : ℚ).den_nz (mem_addSubgroupInvPrimes.mp q.2) (q : ℚ).num
      exact ⟨x, hx.trans (by congr 1; apply Subtype.ext; exact _root_.Rat.num_div_den (q : ℚ))⟩
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro hn0 hdiv a; by_cases hn1 : n = 1
    · exact ⟨0, by
        rw [map_zero, Eq.comm, mk_eq_zero_iff, mem_intSubgroupInInvPrimes,
          AddSubgroup.mem_zmultiples_iff]
        exact ⟨a, by simp [hn1]⟩⟩
    · obtain ⟨p, k, m, hp, hpn, hnm, hmlt, hm0, hcop⟩ := exists_prime_pow_mul_coprime hn0 hn1
      obtain ⟨u, v, huv⟩ := hcop.isCoprime
      obtain ⟨xm, hxm⟩ := ih m hmlt hm0
        (fun r hr hrm ↦ hdiv r hr (hrm.trans (hnm ▸ dvd_mul_left m (p ^ k)))) (a * u)
      have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
      let qp : addSubgroupInvPrime p := ⟨((a * v : ℤ) : ℚ) / ((p ^ k : ℕ) : ℚ),
        div_natCast_mem_addSubgroupInvPrimes_of_prime_dvd hpk0 fun r hr hrpk ↦
          Set.mem_singleton_iff.mpr
            ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrpk))⟩
      refine ⟨DirectSum.of (fun r : P ↦ PruferGroup r.1) ⟨p, hdiv p hp hpn⟩
        (pruferQuotientMk p qp) + xm, ?_⟩
      rw [map_add, DirectSum.toAddMonoid_of, ofPrufer_mk, hxm, ← map_add]
      congr 1; apply Subtype.ext
      change (qp : ℚ) + ((a * u : ℤ) : ℚ) / (m : ℚ) = (a : ℚ) / (n : ℚ)
      have hpkq : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have huvq : (u : ℚ) * (p : ℚ) ^ k + (v : ℚ) * (m : ℚ) = 1 := by exact_mod_cast huv
      have hnq : (n : ℚ) = (p : ℚ) ^ k * (m : ℚ) := by exact_mod_cast hnm
      rw [hnq]; dsimp only [qp]; push_cast; field_simp; linear_combination (a : ℚ) * huvq

/-- Definitional characterization of `Rat.LocalizedQuotient.directSumAddEquiv`. -/
theorem directSumAddEquiv_def (P : Set ℕ) :
    (directSumAddEquiv P).toAddMonoidHom = DirectSum.toAddMonoid fun p : P ↦ ofPrufer p.2 := by
  ext x; rfl

@[simp] theorem directSumAddEquiv_of (P : Set ℕ) (p : P) (x : PruferGroup p.1) :
    directSumAddEquiv P (DirectSum.of (fun q : P ↦ PruferGroup q.1) p x) = ofPrufer p.2 x :=
  DirectSum.toAddMonoid_of (fun q : P ↦ ofPrufer q.2) p x

@[simp] theorem directSumAddEquiv_symm_ofPrufer (P : Set ℕ) (p : P) (x : PruferGroup p.1) :
    (directSumAddEquiv P).symm (ofPrufer p.2 x) =
      DirectSum.of (fun q : P ↦ PruferGroup q.1) p x := by
  apply (directSumAddEquiv P).injective
  rw [_root_.AddEquiv.apply_symm_apply, directSumAddEquiv_of]

/-- Canonical isomorphism $T_{\mathbb{P}} = \mathbb{Z}[\mathbb{P}^{-1}]/\mathbb{Z} \simeq
\mathbb{Q}/\mathbb{Z}$. -/
def ratModIntEquiv :
    LocalizedQuotient {p : ℕ | p.Prime} ≃+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) where
  toFun := QuotientAddGroup.lift (intSubgroupInInvPrimes {p : ℕ | p.Prime})
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
      (addSubgroupInvPrimes {p : ℕ | p.Prime}).subtype) fun q hq ↦ by
      rw [_root_.AddMonoidHom.mem_ker, _root_.AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact mem_intSubgroupInInvPrimes.mp hq
  invFun := QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((mk {p : ℕ | p.Prime}).comp
      { toFun := fun q ↦ ⟨q, mem_addSubgroupInvPrimes.mpr fun _ hp _ ↦ hp⟩
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }) fun q hq ↦ by
      rw [_root_.AddMonoidHom.mem_ker, _root_.AddMonoidHom.comp_apply, mk_eq_zero_iff,
        mem_intSubgroupInInvPrimes]
      exact hq
  left_inv x := by induction x using induction_on with | _ q => rfl
  right_inv x := by induction x using QuotientAddGroup.induction_on with | _ q => rfl
  map_add' := map_add _

@[simp] theorem ratModIntEquiv_mk (q : addSubgroupInvPrimes {p : ℕ | p.Prime}) :
    ratModIntEquiv (mk {p : ℕ | p.Prime} q) = QuotientAddGroup.mk (q : ℚ) := by rfl

@[simp] theorem ratModIntEquiv_symm_mk (q : ℚ) :
    ratModIntEquiv.symm (QuotientAddGroup.mk q) =
      mk {p : ℕ | p.Prime} ⟨q, mem_addSubgroupInvPrimes.mpr fun _ hp _ ↦ hp⟩ := by rfl

end Rat.LocalizedQuotient

/-! ### Section 2: Restricted Product of $p$-adic Fields and $\mathrm{QEnd}(T_P)$ -/

namespace QuasiHom

/-- Transporting `Subsingleton (QuasiHom A B)` along additive group equivalences. -/
theorem subsingleton_of_addEquiv {A A' B B' : Type*} [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] (eA : A ≃+ A') (eB : B ≃+ B')
    [Subsingleton (QuasiHom A B)] : Subsingleton (QuasiHom A' B') := by
  refine ⟨fun u v ↦ ?_⟩
  have h1 : comp (AddMonoidHom.toQuasiHom eB.symm.toAddMonoidHom)
      (comp u (AddMonoidHom.toQuasiHom eA.toAddMonoidHom)) =
      comp (AddMonoidHom.toQuasiHom eB.symm.toAddMonoidHom)
        (comp v (AddMonoidHom.toQuasiHom eA.toAddMonoidHom)) :=
    Subsingleton.elim _ _
  have hB : comp (AddMonoidHom.toQuasiHom eB.toAddMonoidHom)
      (AddMonoidHom.toQuasiHom eB.symm.toAddMonoidHom) = id B' := by
    rw [← AddMonoidHom.toQuasiHom_comp,
      show eB.toAddMonoidHom.comp eB.symm.toAddMonoidHom = _root_.AddMonoidHom.id B' by ext x; simp,
      AddMonoidHom.toQuasiHom_id]
  have hA : comp (AddMonoidHom.toQuasiHom eA.toAddMonoidHom)
      (AddMonoidHom.toQuasiHom eA.symm.toAddMonoidHom) = id A' := by
    rw [← AddMonoidHom.toQuasiHom_comp,
      show eA.toAddMonoidHom.comp eA.symm.toAddMonoidHom = _root_.AddMonoidHom.id A' by ext x; simp,
      AddMonoidHom.toQuasiHom_id]
  have h2 := congrArg (fun w ↦ comp (AddMonoidHom.toQuasiHom eB.toAddMonoidHom)
    (comp w (AddMonoidHom.toQuasiHom eA.symm.toAddMonoidHom))) h1
  rw [← comp_assoc, ← comp_assoc, hB, id_comp, comp_assoc, hA, comp_id,
    ← comp_assoc, ← comp_assoc, hB, id_comp, comp_assoc, hA, comp_id] at h2
  exact h2

end QuasiHom

namespace QuasiEnd

/-- The restricted product $\prod'_{p \in P} (\mathbb{Q}_p, \mathbb{Z}_p)$ of $p$-adic fields
relative to the $p$-adic integer subrings, over a set `P : Set Nat.Primes`. -/
abbrev RestrictedPadicProd (P : Set Nat.Primes) : Type :=
  Πʳ p : P, [ℚ_[(p.1 : ℕ)], PadicInt.subring (p.1 : ℕ)]

private lemma prime_of_mem_image_val {P : Set Nat.Primes} {q : ℕ}
    (hq : q ∈ (Subtype.val : Nat.Primes → ℕ) '' P) : q.Prime := by
  rcases hq with ⟨r, _, rfl⟩; exact r.2

private lemma subsingleton_prufer_diff_aux {J : Set ℕ} (hJ : ∀ q ∈ J, q.Prime) {p : ℕ}
    (hp : p ∈ J) :
    Subsingleton (QuasiHom (_root_.Rat.PruferGroup p) (Rat.LocalizedQuotient (J \ {p}))) := by
  have : Subsingleton (QuasiHom (Rat.LocalizedQuotient {p}) (Rat.LocalizedQuotient (J \ {p}))) :=
    QuasiHom.subsingleton_localizedQuotient_of_disjoint
      (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ hJ p hp) (fun _ h ↦ hJ _ h.1)
      disjoint_sdiff_self_right
  exact QuasiHom.subsingleton_of_addEquiv (Rat.LocalizedQuotient.pruferAddEquiv p)
    (_root_.AddEquiv.refl _)

private lemma subsingleton_diff_prufer_aux {J : Set ℕ} (hJ : ∀ q ∈ J, q.Prime) {p : ℕ}
    (hp : p ∈ J) :
    Subsingleton (QuasiHom (Rat.LocalizedQuotient (J \ {p})) (_root_.Rat.PruferGroup p)) := by
  have : Subsingleton (QuasiHom (Rat.LocalizedQuotient (J \ {p})) (Rat.LocalizedQuotient {p})) :=
    QuasiHom.subsingleton_localizedQuotient_of_disjoint
      (fun _ h ↦ hJ _ h.1) (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ hJ p hp)
      disjoint_sdiff_self_left
  exact QuasiHom.subsingleton_of_addEquiv (_root_.AddEquiv.refl _)
    (Rat.LocalizedQuotient.pruferAddEquiv p)

private noncomputable def localizedQuotientProjAux {J : Set ℕ} (hJ : ∀ q ∈ J, q.Prime) {p : ℕ}
    [Fact p.Prime] (hp : p ∈ J) : QuasiEnd (Rat.LocalizedQuotient J) →+* ℚ_[p] :=
  (Rat.PruferGroup.quasiEndRingEquivPadic (p := p)).toRingHom.comp <|
    (RingHom.fst _ _).comp <|
      (prodRingEquivOfSubsingleton
        (subsingleton_prufer_diff_aux hJ hp) (subsingleton_diff_prufer_aux hJ hp)).toRingHom.comp <|
        (AddEquiv.quasiEndRingEquiv (Rat.LocalizedQuotient.splitPrimeAddEquiv hp)).toRingHom

private noncomputable def restrictEndToPruferAux {J : Set ℕ} {p : ℕ} (hp : p ∈ J)
    (g : _root_.AddMonoid.End (Rat.LocalizedQuotient J)) :
    _root_.AddMonoid.End (_root_.Rat.PruferGroup p) :=
  (_root_.AddMonoidHom.fst _ _).comp
    ((Rat.LocalizedQuotient.splitPrimeAddEquiv hp).toAddMonoidHom.comp
      (g.comp (Rat.LocalizedQuotient.ofPrufer hp)))

private lemma ofPrufer_restrictEndToPruferAux {J : Set ℕ} (hJ : ∀ q ∈ J, q.Prime) {p : ℕ}
    (hp : p ∈ J) (g : _root_.AddMonoid.End (Rat.LocalizedQuotient J))
    (x : _root_.Rat.PruferGroup p) :
    Rat.LocalizedQuotient.ofPrufer hp (restrictEndToPruferAux hp g x) =
      g (Rat.LocalizedQuotient.ofPrufer hp x) := by
  let e := Rat.LocalizedQuotient.splitPrimeAddEquiv hp
  have hsnd : (e (g (Rat.LocalizedQuotient.ofPrufer hp x))).2 = 0 := by
    obtain ⟨k, hk⟩ := _root_.Rat.PruferGroup.exists_pow_smul_eq_zero (hJ p hp) x
    have hpk0 : (p ^ k) • e (g (Rat.LocalizedQuotient.ofPrufer hp x)) = 0 := by
      rw [← map_nsmul, ← map_nsmul, ← map_nsmul, hk, map_zero, map_zero, map_zero]
    have hpk : (p ^ k) • (e (g (Rat.LocalizedQuotient.ofPrufer hp x))).2 = 0 :=
      congrArg Prod.snd hpk0
    obtain ⟨m, hm, hmv⟩ :=
      localizedQuotient_exists_closure_nsmul_eq_zero (e (g (Rat.LocalizedQuotient.ofPrufer hp x))).2
    have hcop_m : Nat.Coprime p m :=
      Submonoid.closure_induction
        (fun q hq ↦ (Nat.coprime_primes (hJ p hp) (hJ q hq.1)).mpr
          fun heq ↦ hq.2 (Set.mem_singleton_iff.mpr heq.symm))
        (Nat.coprime_one_right _) (fun _ _ _ _ ha hb ↦ ha.mul_right hb) hm
    obtain ⟨a, b, hab⟩ := (hcop_m.pow_left k).isCoprime
    calc (e (g (Rat.LocalizedQuotient.ofPrufer hp x))).2
        = (a * ((p ^ k : ℕ) : ℤ) + b * (m : ℤ)) •
            (e (g (Rat.LocalizedQuotient.ofPrufer hp x))).2 := by rw [hab, one_zsmul]
      _ = a • ((p ^ k) • (e (g (Rat.LocalizedQuotient.ofPrufer hp x))).2) +
            b • (m • (e (g (Rat.LocalizedQuotient.ofPrufer hp x))).2) := by
          simp only [add_zsmul, mul_zsmul, natCast_zsmul]
      _ = 0 := by simp only [hpk, hmv, zsmul_zero, add_zero]
  have hpair : e (g (Rat.LocalizedQuotient.ofPrufer hp x)) =
      (restrictEndToPruferAux hp g x, 0) := Prod.ext rfl hsnd
  have := congrArg e.symm hpair
  rw [_root_.AddEquiv.symm_apply_apply, Rat.LocalizedQuotient.splitPrimeAddEquiv_symm_apply,
    map_zero, add_zero] at this
  exact this.symm

private lemma localizedQuotientProjAux_toQuasiEnd {J : Set ℕ} (hJ : ∀ q ∈ J, q.Prime) {p : ℕ}
    [Fact p.Prime] (hp : p ∈ J) (g : _root_.AddMonoid.End (Rat.LocalizedQuotient J)) :
    localizedQuotientProjAux hJ hp (AddMonoid.End.toQuasiEnd g) =
      ((Rat.PruferGroup.endRingEquivPadicInt (p := p)
        (restrictEndToPruferAux hp g) : ℤ_[p]) : ℚ_[p]) := by
  let g' : Rat.LocalizedQuotient J →+ Rat.LocalizedQuotient J := g
  change Rat.PruferGroup.quasiEndRingEquivPadic (p := p)
    ((prodRingEquivOfSubsingleton
      (subsingleton_prufer_diff_aux hJ hp) (subsingleton_diff_prufer_aux hJ hp))
      (AddEquiv.quasiEndRingEquiv (Rat.LocalizedQuotient.splitPrimeAddEquiv hp)
        (AddMonoidHom.toQuasiHom g'))).1 = _
  rw [prodRingEquivOfSubsingleton_apply_fst, AddEquiv.quasiEndRingEquiv_apply,
    ← AddMonoidHom.toQuasiHom_comp, ← AddMonoidHom.toQuasiHom_comp,
    ← AddMonoidHom.toQuasiHom_comp, ← AddMonoidHom.toQuasiHom_comp]
  have hcomp :
      (_root_.AddMonoidHom.fst _ _).comp
        (((Rat.LocalizedQuotient.splitPrimeAddEquiv hp).toAddMonoidHom.comp
          (g'.comp (Rat.LocalizedQuotient.splitPrimeAddEquiv hp).symm.toAddMonoidHom)).comp
          (_root_.AddMonoidHom.inl _ _)) = restrictEndToPruferAux hp g := by
    ext x
    change (Rat.LocalizedQuotient.splitPrimeAddEquiv hp
      (g ((Rat.LocalizedQuotient.splitPrimeAddEquiv hp).symm (x, 0)))).1 =
      (Rat.LocalizedQuotient.splitPrimeAddEquiv hp (g (Rat.LocalizedQuotient.ofPrufer hp x))).1
    rw [Rat.LocalizedQuotient.splitPrimeAddEquiv_symm_apply, map_zero, add_zero]
  rw [hcomp, ← AddMonoid.End.toQuasiEnd_def, Rat.PruferGroup.quasiEndRingEquivPadic_toQuasiEnd]

/-- For $p \in P$, the canonical projection ring homomorphism
$\mathrm{QEnd}(T_P) \to \mathbb{Q}_p$ obtained by splitting off the $p$-primary Prüfer summand. -/
noncomputable def localizedQuotientProj (P : Set Nat.Primes) (p : P) :
    QuasiEnd (Rat.LocalizedQuotient ((Subtype.val : Nat.Primes → ℕ) '' P)) →+* ℚ_[(p.1 : ℕ)] :=
  localizedQuotientProjAux (fun _ h ↦ prime_of_mem_image_val h) ⟨p.1, p.2, rfl⟩

/-- Honest endomorphisms of $T_P$ project into $\mathbb{Z}_p$ at every prime $p \in P$. -/
theorem localizedQuotientProj_toQuasiEnd_mem_subring (P : Set Nat.Primes) (p : P)
    (g : _root_.AddMonoid.End (Rat.LocalizedQuotient ((Subtype.val : Nat.Primes → ℕ) '' P))) :
    localizedQuotientProj P p (AddMonoid.End.toQuasiEnd g) ∈ PadicInt.subring (p.1 : ℕ) := by
  have h := localizedQuotientProjAux_toQuasiEnd (p := (p.1 : ℕ))
    (fun _ h ↦ prime_of_mem_image_val h)
    (⟨p.1, p.2, rfl⟩ : (p.1 : ℕ) ∈ (Subtype.val : Nat.Primes → ℕ) '' P) g
  change ‖localizedQuotientProjAux _ _ (AddMonoid.End.toQuasiEnd g)‖ ≤ 1
  exact (congrArg norm h).trans_le (PadicInt.norm_le_one _)

private lemma padic_norm_natCast_le_one {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖(n : ℚ_[p])‖ ≤ 1 := by
  have h : ((n : ℤ) : ℚ_[p]) = (n : ℚ_[p]) := Int.cast_natCast n
  rw [← h]; exact Padic.norm_int_le_one (p := p) (n : ℤ)

private lemma padic_norm_natCast_eq_one_of_not_dvd {p L : ℕ} [Fact p.Prime] (hndvd : ¬ p ∣ L) :
    ‖(L : ℚ_[p])‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hle : ‖(L : ℚ_[p])‖ ≤ 1 := padic_norm_natCast_le_one L
  obtain ⟨u, v, huv⟩ := (hp.coprime_iff_not_dvd.mpr hndvd).isCoprime
  have huvq : (u : ℚ_[p]) * (p : ℚ_[p]) + (v : ℚ_[p]) * (L : ℚ_[p]) = 1 := by exact_mod_cast huv
  have hlt : ‖(u : ℚ_[p]) * (p : ℚ_[p])‖ < 1 := by
    rw [norm_mul, Padic.norm_p]
    have hu : ‖(u : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one (p := p) u
    have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_lt (by simpa using hpinv)
  have h1 : (1 : ℝ) ≤ max ‖(u : ℚ_[p]) * (p : ℚ_[p])‖ ‖(v : ℚ_[p]) * (L : ℚ_[p])‖ := by
    have := Padic.nonarchimedean ((u : ℚ_[p]) * (p : ℚ_[p])) ((v : ℚ_[p]) * (L : ℚ_[p]))
    rwa [huvq, norm_one] at this
  have hge_vl : 1 ≤ ‖(v : ℚ_[p]) * (L : ℚ_[p])‖ :=
    (le_max_iff.mp h1).resolve_left (not_le.mpr hlt)
  have hge1 : 1 ≤ ‖(L : ℚ_[p])‖ := by
    rw [norm_mul] at hge_vl
    exact hge_vl.trans ((mul_le_mul_of_nonneg_right (Padic.norm_int_le_one (p := p) v)
      (norm_nonneg _)).trans_eq (one_mul _))
  exact le_antisymm hle hge1

/-- The canonical unital ring homomorphism
$\mathrm{QEnd}(T_P) \to \prod'_{p \in P} (\mathbb{Q}_p, \mathbb{Z}_p)$. -/
noncomputable def localizedQuotientToRestrictedPadic (P : Set Nat.Primes) :
    QuasiEnd (Rat.LocalizedQuotient ((Subtype.val : Nat.Primes → ℕ) '' P)) →+*
      RestrictedPadicProd P where
  toFun x :=
    ⟨fun p ↦ localizedQuotientProj P p x, by
      induction x using QuasiHom.induction_on with | _ f =>
      let P_nat : Set ℕ := (Subtype.val : Nat.Primes → ℕ) '' P
      obtain ⟨L, hL_mem, hL_kill⟩ := exists_nsmul_eq_zero_of_finite (Submonoid.closure P_nat)
        localizedQuotient_exists_closure_nsmul_eq_zero f.finite_defect
      have hL_pos : 0 < L := submonoid_closure_pos (fun _ h ↦ prime_of_mem_image_val h) hL_mem
      let g : _root_.AddMonoid.End (Rat.LocalizedQuotient P_nat) :=
        addMonoidHomOfAlmostHom L f hL_kill
      have hg_eq : (L : QuasiEnd (Rat.LocalizedQuotient P_nat)) * QuasiHom.mk f =
          AddMonoid.End.toQuasiEnd g := by
        rw [← nsmul_eq_mul, ← map_nsmul]; rfl
      rw [Filter.eventually_cofinite]
      have hfin : {p : P | (p.1 : ℕ) ∣ L}.Finite := by
        have hdiv_fin : {n : ℕ | n ∣ L}.Finite :=
          (Nat.divisors L).finite_toSet.subset fun n hn ↦ Nat.mem_divisors.mpr ⟨hn, hL_pos.ne'⟩
        exact hdiv_fin.preimage fun a _ b _ hab ↦ Subtype.ext (Subtype.ext hab)
      refine hfin.subset fun p hp ↦ ?_
      change ¬ localizedQuotientProj P p (QuasiHom.mk f) ∈ PadicInt.subring (p.1 : ℕ) at hp
      by_contra hndvd
      have hmul : (L : ℚ_[(p.1 : ℕ)]) * localizedQuotientProj P p (QuasiHom.mk f) =
          localizedQuotientProj P p (AddMonoid.End.toQuasiEnd g) := by
        rw [← map_natCast (localizedQuotientProj P p), ← map_mul, hg_eq]
      have hmem : ‖(L : ℚ_[(p.1 : ℕ)]) * localizedQuotientProj P p (QuasiHom.mk f)‖ ≤ 1 := by
        rw [hmul]; exact localizedQuotientProj_toQuasiEnd_mem_subring P p g
      rw [norm_mul, padic_norm_natCast_eq_one_of_not_dvd hndvd, one_mul] at hmem
      exact hp hmem⟩
  map_one' := by ext p; exact map_one (localizedQuotientProj P p)
  map_mul' x y := by ext p; exact map_mul (localizedQuotientProj P p) x y
  map_zero' := by ext p; exact map_zero (localizedQuotientProj P p)
  map_add' x y := by ext p; exact map_add (localizedQuotientProj P p) x y

@[simp] theorem localizedQuotientToRestrictedPadic_apply (P : Set Nat.Primes)
    (x : QuasiEnd (Rat.LocalizedQuotient ((Subtype.val : Nat.Primes → ℕ) '' P))) (p : P) :
    localizedQuotientToRestrictedPadic P x p = localizedQuotientProj P p x := by rfl

private lemma localizedQuotientToRestrictedPadic_injective (P : Set Nat.Primes) :
    Function.Injective (localizedQuotientToRestrictedPadic P) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  induction x using QuasiHom.induction_on with | _ f =>
  let P_nat : Set ℕ := (Subtype.val : Nat.Primes → ℕ) '' P
  have hP_nat : ∀ q ∈ P_nat, q.Prime := fun _ h ↦ prime_of_mem_image_val h
  obtain ⟨L, hL_mem, hL_kill⟩ := exists_nsmul_eq_zero_of_finite (Submonoid.closure P_nat)
    localizedQuotient_exists_closure_nsmul_eq_zero f.finite_defect
  have hL_pos : 0 < L := submonoid_closure_pos hP_nat hL_mem
  let g : _root_.AddMonoid.End (Rat.LocalizedQuotient P_nat) := addMonoidHomOfAlmostHom L f hL_kill
  have hg_eq : (L : QuasiEnd (Rat.LocalizedQuotient P_nat)) * QuasiHom.mk f =
      AddMonoid.End.toQuasiEnd g := by
    rw [← nsmul_eq_mul, ← map_nsmul]; rfl
  have hg_zero : g = 0 := by
    let g' : Rat.LocalizedQuotient P_nat →+ Rat.LocalizedQuotient P_nat := g
    have hcomp : g'.comp (Rat.LocalizedQuotient.directSumAddEquiv P_nat).toAddMonoidHom = 0 := by
      rw [Rat.LocalizedQuotient.directSumAddEquiv_def]
      apply DirectSum.addHom_ext; rintro ⟨q, hq⟩ u
      rcases hq with ⟨r, hrP, rfl⟩
      have : Fact (r : ℕ).Prime := ⟨r.2⟩
      let p : P := ⟨r, hrP⟩
      have hp_mem : (r : ℕ) ∈ P_nat := ⟨r, hrP, rfl⟩
      have hproj0 : localizedQuotientProjAux hP_nat hp_mem (AddMonoid.End.toQuasiEnd g) = 0 := by
        have hpx : localizedQuotientProj P p (QuasiHom.mk f) = 0 := by
          simpa using DFunLike.congr_fun hx p
        change localizedQuotientProj P p (AddMonoid.End.toQuasiEnd g) = 0
        rw [← hg_eq, map_mul, hpx, mul_zero]
      rw [localizedQuotientProjAux_toQuasiEnd, PadicInt.coe_eq_zero,
        map_eq_zero_iff _ (Rat.PruferGroup.endRingEquivPadicInt (p := (r : ℕ))).injective]
        at hproj0
      simp only [_root_.AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of,
        _root_.AddMonoidHom.zero_apply]
      change g (Rat.LocalizedQuotient.ofPrufer hp_mem u) = 0
      rw [← ofPrufer_restrictEndToPruferAux hP_nat hp_mem g u, hproj0]
      exact map_zero _
    ext y
    obtain ⟨w, rfl⟩ := (Rat.LocalizedQuotient.directSumAddEquiv P_nat).surjective y
    exact DFunLike.congr_fun hcomp w
  rw [QuasiHom.mk_eq_zero_iff, AlmostZero.mem_iff]
  exact (localizedQuotient_torsion_finite (J := P_nat) hL_pos).subset
    fun _ ⟨y, hy⟩ ↦ hy ▸ DFunLike.congr_fun hg_zero y

private lemma localizedQuotientToRestrictedPadic_surjective (P : Set Nat.Primes) :
    Function.Surjective (localizedQuotientToRestrictedPadic P) := by
  classical
  intro a
  let P_nat : Set ℕ := (Subtype.val : Nat.Primes → ℕ) '' P
  have hP_nat : ∀ q ∈ P_nat, q.Prime := fun _ h ↦ prime_of_mem_image_val h
  let S : Set P := {p : P | a p ∉ PadicInt.subring (p.1 : ℕ)}
  have hS_fin : S.Finite := a.2
  let F : Finset P := hS_fin.toFinset
  let k : P → ℕ := fun p ↦ Rat.PruferGroup.padicDenExp (p := (p.1 : ℕ)) (a p)
  let L : ℕ := ∏ p ∈ F, (p.1 : ℕ) ^ k p
  have hmemP : ∀ p : P, (p.1 : ℕ) ∈ P_nat := fun p ↦ ⟨p.1, p.2, rfl⟩
  have hL_mem : L ∈ Submonoid.closure P_nat :=
    Submonoid.prod_mem _ fun p _ ↦
      Submonoid.pow_mem _ (Submonoid.subset_closure (hmemP p)) (k p)
  have hL_pos : 0 < L := submonoid_closure_pos hP_nat hL_mem
  have hLa_mem : ∀ p : P, ‖(L : ℚ_[(p.1 : ℕ)]) * a p‖ ≤ 1 := fun p ↦ by
    by_cases hpF : p ∈ F
    · have hL_split : L = (p.1 : ℕ) ^ k p * ∏ q ∈ F.erase p, (q.1 : ℕ) ^ k q :=
        (Finset.mul_prod_erase F (fun q : P ↦ (q.1 : ℕ) ^ k q) hpF).symm
      set M : ℕ := ∏ q ∈ F.erase p, (q.1 : ℕ) ^ k q
      have hcalc : (L : ℚ_[(p.1 : ℕ)]) * a p =
          (M : ℚ_[(p.1 : ℕ)]) * (a p * ((p.1 : ℕ) : ℚ_[(p.1 : ℕ)]) ^ k p) := by
        rw [hL_split, Nat.cast_mul, Nat.cast_pow]; ring
      rw [hcalc, norm_mul]
      exact (mul_le_mul (padic_norm_natCast_le_one M)
        (Rat.PruferGroup.padicDenExp_spec (p := (p.1 : ℕ)) (a p))
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    · have ha_mem : ‖a p‖ ≤ 1 := by
        by_contra hnot; exact hpF (hS_fin.mem_toFinset.mpr hnot)
      rw [norm_mul]
      exact (mul_le_mul (padic_norm_natCast_le_one L) ha_mem (norm_nonneg _) zero_le_one).trans_eq
        (mul_one 1)
  let y : ∀ p : P, ℤ_[(p.1 : ℕ)] := fun p ↦ ⟨(L : ℚ_[(p.1 : ℕ)]) * a p, hLa_mem p⟩
  let φ : ∀ p : P, _root_.AddMonoid.End (_root_.Rat.PruferGroup (p.1 : ℕ)) :=
    fun p ↦ (Rat.PruferGroup.endRingEquivPadicInt (p := (p.1 : ℕ))).symm (y p)
  have hexP : ∀ q : P_nat, ∃ p : P, (p.1 : ℕ) = q.1 := fun ⟨_, r, hrP, hreq⟩ ↦ ⟨⟨r, hrP⟩, hreq⟩
  let g_sum : (⨁ q : P_nat, _root_.Rat.PruferGroup q.1) →+ Rat.LocalizedQuotient P_nat :=
    DirectSum.toAddMonoid fun q : P_nat ↦
      (Rat.LocalizedQuotient.ofPrufer q.2).comp
        ((hexP q).choose_spec ▸ φ (hexP q).choose :
          _root_.AddMonoid.End (_root_.Rat.PruferGroup q.1))
  let g : _root_.AddMonoid.End (Rat.LocalizedQuotient P_nat) :=
    g_sum.comp (Rat.LocalizedQuotient.directSumAddEquiv P_nat).symm.toAddMonoidHom
  have hrestrict : ∀ p : P, restrictEndToPruferAux (hmemP p) g = φ p := fun p ↦ by
    ext u
    let q : P_nat := ⟨(p.1 : ℕ), hmemP p⟩
    apply Rat.LocalizedQuotient.ofPrufer_injective q.2
    rw [ofPrufer_restrictEndToPruferAux hP_nat q.2]
    change g_sum ((Rat.LocalizedQuotient.directSumAddEquiv P_nat).symm
      (Rat.LocalizedQuotient.ofPrufer q.2 u)) = Rat.LocalizedQuotient.ofPrufer q.2 (φ p u)
    rw [Rat.LocalizedQuotient.directSumAddEquiv_symm_ofPrufer]
    dsimp only [g_sum]; rw [DirectSum.toAddMonoid_of]
    change Rat.LocalizedQuotient.ofPrufer q.2 (((hexP q).choose_spec ▸ φ (hexP q).choose) u) = _
    congr 1
    have htr : ∀ (p' : P) (hp' : (p'.1 : ℕ) = (p.1 : ℕ)),
        (hp' ▸ φ p' : _root_.AddMonoid.End (_root_.Rat.PruferGroup (p.1 : ℕ))) u = φ p u := by
      intro p' hp'; have : p' = p := Subtype.ext (Subtype.ext hp'); subst this; rfl
    exact htr (hexP q).choose (hexP q).choose_spec
  refine ⟨QuasiHom.mk (Rat.LocalizedQuotient.divSection hP_nat hL_mem) *
    AddMonoid.End.toQuasiEnd g, ?_⟩
  ext p
  rw [localizedQuotientToRestrictedPadic_apply]
  have hLx : (L : QuasiEnd (Rat.LocalizedQuotient P_nat)) *
      (QuasiHom.mk (Rat.LocalizedQuotient.divSection hP_nat hL_mem) *
        AddMonoid.End.toQuasiEnd g) = AddMonoid.End.toQuasiEnd g := by
    rw [← mul_assoc, Rat.LocalizedQuotient.nsmul_mul_mk_divSection hP_nat hL_mem, one_mul]
  have hproj : (L : ℚ_[(p.1 : ℕ)]) * localizedQuotientProj P p
      (QuasiHom.mk (Rat.LocalizedQuotient.divSection hP_nat hL_mem) *
        AddMonoid.End.toQuasiEnd g) =
      localizedQuotientProjAux hP_nat (hmemP p) (AddMonoid.End.toQuasiEnd g) := by
    have h := congrArg (localizedQuotientProj P p) hLx
    rwa [map_mul, map_natCast] at h
  have haux := localizedQuotientProjAux_toQuasiEnd (p := (p.1 : ℕ)) hP_nat (hmemP p) g
  have hphi : ((Rat.PruferGroup.endRingEquivPadicInt (p := (p.1 : ℕ))
      (restrictEndToPruferAux (hmemP p) g) : ℤ_[(p.1 : ℕ)]) : ℚ_[(p.1 : ℕ)]) =
      (L : ℚ_[(p.1 : ℕ)]) * a p := by
    have h1 := congrArg (fun f ↦ ((Rat.PruferGroup.endRingEquivPadicInt (p := (p.1 : ℕ)) f :
      ℤ_[(p.1 : ℕ)]) : ℚ_[(p.1 : ℕ)])) (hrestrict p)
    refine h1.trans ?_
    exact congrArg (Subtype.val : ℤ_[(p.1 : ℕ)] → ℚ_[(p.1 : ℕ)])
      (RingEquiv.apply_symm_apply (Rat.PruferGroup.endRingEquivPadicInt (p := (p.1 : ℕ))) (y p))
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hL_pos.ne') (hproj.trans (haux.trans hphi))

/-- **Restricted-product quasi-endomorphism isomorphism**: for any set `P : Set Nat.Primes`,
$\mathrm{QEnd}(T_P) \simeq \prod'_{p \in P} (\mathbb{Q}_p, \mathbb{Z}_p)$. -/
noncomputable def localizedQuotientRingEquivRestrictedPadic (P : Set Nat.Primes) :
    QuasiEnd (Rat.LocalizedQuotient ((Subtype.val : Nat.Primes → ℕ) '' P)) ≃+*
      RestrictedPadicProd P :=
  RingEquiv.ofBijective (localizedQuotientToRestrictedPadic P)
    ⟨localizedQuotientToRestrictedPadic_injective P,
      localizedQuotientToRestrictedPadic_surjective P⟩

/-- Definitional characterization of `QuasiEnd.localizedQuotientRingEquivRestrictedPadic`. -/
theorem localizedQuotientRingEquivRestrictedPadic_def (P : Set Nat.Primes) :
    (localizedQuotientRingEquivRestrictedPadic P).toRingHom =
      localizedQuotientToRestrictedPadic P := by rfl

@[simp] theorem localizedQuotientRingEquivRestrictedPadic_apply (P : Set Nat.Primes)
    (x : QuasiEnd (Rat.LocalizedQuotient ((Subtype.val : Nat.Primes → ℕ) '' P))) (p : P) :
    localizedQuotientRingEquivRestrictedPadic P x p = localizedQuotientProj P p x := by rfl

/-- When `P : Set Nat.Primes` is finite, the restricted product coincides with the full
Cartesian product $\prod_{p \in P} \mathbb{Q}_p$. -/
def restrictedPadicProdEquivPi (P : Set Nat.Primes) [Finite P] :
    RestrictedPadicProd P ≃+* ∀ p : P, ℚ_[(p.1 : ℕ)] where
  toFun x p := x p
  invFun f := ⟨f, by simp [Filter.cofinite_eq_bot]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `QuasiEnd.restrictedPadicProdEquivPi`. -/
theorem restrictedPadicProdEquivPi_def (P : Set Nat.Primes) [Finite P]
    (x : RestrictedPadicProd P) : restrictedPadicProdEquivPi P x = fun p ↦ x p := by rfl

@[simp] theorem restrictedPadicProdEquivPi_apply (P : Set Nat.Primes) [Finite P]
    (x : RestrictedPadicProd P) (p : P) : restrictedPadicProdEquivPi P x p = x p := by rfl

@[simp] theorem restrictedPadicProdEquivPi_symm_apply (P : Set Nat.Primes) [Finite P]
    (f : ∀ p : P, ℚ_[(p.1 : ℕ)]) (p : P) : (restrictedPadicProdEquivPi P).symm f p = f p := by
  rfl

/-- **Finite-prime specialization**: when `P : Set Nat.Primes` is finite,
$\mathrm{QEnd}(T_P) \simeq \prod_{p \in P} \mathbb{Q}_p$. -/
noncomputable def localizedQuotientRingEquivPi (P : Set Nat.Primes) [Finite P] :
    QuasiEnd (Rat.LocalizedQuotient ((Subtype.val : Nat.Primes → ℕ) '' P)) ≃+*
      ∀ p : P, ℚ_[(p.1 : ℕ)] :=
  (localizedQuotientRingEquivRestrictedPadic P).trans (restrictedPadicProdEquivPi P)

/-- Definitional unfolding of `QuasiEnd.localizedQuotientRingEquivPi`. -/
theorem localizedQuotientRingEquivPi_def (P : Set Nat.Primes) [Finite P] :
    localizedQuotientRingEquivPi P =
      (localizedQuotientRingEquivRestrictedPadic P).trans (restrictedPadicProdEquivPi P) := by rfl

@[simp] theorem localizedQuotientRingEquivPi_apply (P : Set Nat.Primes) [Finite P]
    (x : QuasiEnd (Rat.LocalizedQuotient ((Subtype.val : Nat.Primes → ℕ) '' P))) (p : P) :
    localizedQuotientRingEquivPi P x p = localizedQuotientProj P p x := by rfl

/-! ### Section 3: Hermans's Finite Adele and Full Adele Ring Isomorphisms -/

private noncomputable def padicRingEquivOfPrimeEq {p q : Nat.Primes} (h : p = q) :
    ℚ_[(p : ℕ)] ≃+* ℚ_[(q : ℕ)] := by
  subst h; exact RingEquiv.refl _

private lemma padicRingEquivOfPrimeEq_mem_subring {p q : Nat.Primes} (h : p = q)
    {x : ℚ_[(p : ℕ)]} (hx : x ∈ PadicInt.subring (p : ℕ)) :
    padicRingEquivOfPrimeEq h x ∈ PadicInt.subring (q : ℕ) := by
  subst h; exact hx

private lemma padicEquiv_symm_mapsTo_integers {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] [IsIntegralClosure R ℤ ℚ]
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    Set.MapsTo (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
      (PadicInt.subring (Rat.HeightOneSpectrum.primesEquiv v : ℕ) :
        Set ℚ_[(Rat.HeightOneSpectrum.primesEquiv v : ℕ)])
      (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v).surjOn hx
  simpa using hy

/-- For any integral closure `R` of `ℤ` in `ℚ` (such as `ℤ` or `𝓞 ℚ`), the universal restricted
$p$-adic product is canonically isomorphic as a ring to `IsDedekindDomain.FiniteAdeleRing R ℚ`. -/
noncomputable def restrictedPadicProdUnivEquivFiniteAdeleOf (R : Type*) [CommRing R]
    [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ] [IsIntegralClosure R ℤ ℚ] :
    RestrictedPadicProd (Set.univ : Set Nat.Primes) ≃+*
      IsDedekindDomain.FiniteAdeleRing R ℚ := by
  let U := ↥(Set.univ : Set Nat.Primes)
  let f : IsDedekindDomain.HeightOneSpectrum R → U :=
    fun v ↦ ⟨Rat.HeightOneSpectrum.primesEquiv v, trivial⟩
  have hf_inj : Function.Injective f := fun v₁ v₂ h ↦
    Rat.HeightOneSpectrum.primesEquiv.injective (congrArg Subtype.val h)
  let φ : RestrictedPadicProd (Set.univ : Set Nat.Primes) →+*
      IsDedekindDomain.FiniteAdeleRing R ℚ :=
    RestrictedProduct.mapAlongRingHom
      (fun p : U ↦ ℚ_[(p.1 : ℕ)])
      (fun v : IsDedekindDomain.HeightOneSpectrum R ↦ v.adicCompletion ℚ)
      f hf_inj.tendsto_cofinite
      (fun v ↦ (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toRingEquiv.toRingHom)
      (Filter.Eventually.of_forall fun v ↦ padicEquiv_symm_mapsTo_integers v)
  refine RingEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y hxy; ext ⟨p, _⟩
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := R)).symm p
    have hv : Rat.HeightOneSpectrum.primesEquiv v = p :=
      Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p
    have hcomp := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.injective
      (DFunLike.congr_fun hxy v)
    have hcast : ∀ (p₁ p₂ : U), p₁ = p₂ → x p₁ = y p₁ → x p₂ = y p₂ := by
      rintro p₁ _ rfl h; exact h
    exact hcast ⟨Rat.HeightOneSpectrum.primesEquiv v, trivial⟩ ⟨p, trivial⟩ (Subtype.ext hv) hcomp
  · intro b
    let g : U → IsDedekindDomain.HeightOneSpectrum R :=
      fun p ↦ (Rat.HeightOneSpectrum.primesEquiv (R := R)).symm p.1
    have hg_inj : Function.Injective g := fun p₁ p₂ h ↦
      Subtype.ext (Rat.HeightOneSpectrum.primesEquiv.symm.injective h)
    let a : RestrictedPadicProd (Set.univ : Set Nat.Primes) :=
      ⟨fun p ↦ padicRingEquivOfPrimeEq
        (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p.1)
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv (g p) (b (g p))), by
          filter_upwards [hg_inj.tendsto_cofinite.eventually b.2] with p hp
          exact padicRingEquivOfPrimeEq_mem_subring _
            ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn (g p)).mapsTo hp)⟩
    refine ⟨a, Subtype.ext (funext fun v ↦ ?_)⟩
    change (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
      (padicRingEquivOfPrimeEq
        (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv v))
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv (g (f v)) (b (g (f v))))) = b v
    have hgf : g (f v) = v := Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply v
    have hstep : ∀ (w : IsDedekindDomain.HeightOneSpectrum R), w = v →
        ∀ (hpeq : Rat.HeightOneSpectrum.primesEquiv w = Rat.HeightOneSpectrum.primesEquiv v),
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
          (padicRingEquivOfPrimeEq hpeq
            (Rat.HeightOneSpectrum.adicCompletion.padicEquiv w (b w))) = b v := by
      rintro w rfl hpeq
      change (Rat.HeightOneSpectrum.adicCompletion.padicEquiv w).symm
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv w (b w)) = b w
      exact ContinuousAlgEquiv.symm_apply_apply _ _
    exact hstep (g (f v)) hgf _

@[simp] theorem restrictedPadicProdUnivEquivFiniteAdeleOf_apply (R : Type*) [CommRing R]
    [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ] [IsIntegralClosure R ℤ ℚ]
    (x : RestrictedPadicProd (Set.univ : Set Nat.Primes))
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    restrictedPadicProdUnivEquivFiniteAdeleOf R x v =
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
        (x ⟨Rat.HeightOneSpectrum.primesEquiv v, trivial⟩) := by rfl

/-- Canonical ring isomorphism identifying the restricted $p$-adic product over all primes with
Mathlib's finite adele ring `IsDedekindDomain.FiniteAdeleRing ℤ ℚ`. -/
noncomputable def restrictedPadicProdUnivEquivFiniteAdele :
    RestrictedPadicProd (Set.univ : Set Nat.Primes) ≃+*
      IsDedekindDomain.FiniteAdeleRing ℤ ℚ :=
  restrictedPadicProdUnivEquivFiniteAdeleOf ℤ

/-- Definitional unfolding of `QuasiEnd.restrictedPadicProdUnivEquivFiniteAdele`. -/
theorem restrictedPadicProdUnivEquivFiniteAdele_def :
    restrictedPadicProdUnivEquivFiniteAdele = restrictedPadicProdUnivEquivFiniteAdeleOf ℤ := by rfl

@[simp] theorem restrictedPadicProdUnivEquivFiniteAdele_apply
    (x : RestrictedPadicProd (Set.univ : Set Nat.Primes))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    restrictedPadicProdUnivEquivFiniteAdele x v =
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
        (x ⟨Rat.HeightOneSpectrum.primesEquiv v, trivial⟩) := by rfl

/-- The image of `Set.univ : Set Nat.Primes` under `Subtype.val` is `{p : ℕ | p.Prime}`. -/
theorem image_val_univ_primes :
    (Subtype.val : Nat.Primes → ℕ) '' (Set.univ : Set Nat.Primes) = {p : ℕ | p.Prime} := by
  ext p
  exact ⟨fun ⟨r, _, hr⟩ ↦ hr ▸ r.2, fun hp ↦ ⟨⟨p, hp⟩, trivial, rfl⟩⟩

/-- **Hermans's Finite Adele Isomorphism**:
$\mathrm{QEnd}(\mathbb{Q}/\mathbb{Z}) \simeq \mathbb{A}_{\mathbb{Q}, f}$. -/
noncomputable def ratModIntRingEquivFiniteAdele :
    QuasiEnd (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≃+*
      IsDedekindDomain.FiniteAdeleRing ℤ ℚ :=
  ((AddEquiv.quasiEndRingEquiv
      (Rat.LocalizedQuotient.ratModIntEquiv.symm.trans
        (Rat.LocalizedQuotient.congrSet image_val_univ_primes.symm))).trans
    (localizedQuotientRingEquivRestrictedPadic Set.univ)).trans
    restrictedPadicProdUnivEquivFiniteAdele

/-- Definitional unfolding of `QuasiEnd.ratModIntRingEquivFiniteAdele`. -/
theorem ratModIntRingEquivFiniteAdele_def :
    ratModIntRingEquivFiniteAdele =
      ((AddEquiv.quasiEndRingEquiv
          (Rat.LocalizedQuotient.ratModIntEquiv.symm.trans
            (Rat.LocalizedQuotient.congrSet image_val_univ_primes.symm))).trans
        (localizedQuotientRingEquivRestrictedPadic Set.univ)).trans
        restrictedPadicProdUnivEquivFiniteAdele := by rfl

end QuasiEnd

namespace QuasiHom

/-- Canonical fractional-part representative $\{x\} \in [0, 1) \cap \mathbb{Q}$ of a class
$x \in \mathbb{Q}/\mathbb{Z}$. -/
def ratModIntFract (x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) : ℚ :=
  Quotient.liftOn' x Int.fract fun a b hab ↦ by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
    have hba : b = a + (k : ℚ) := by
      have : (k : ℚ) = -a + b := by simpa [zsmul_one] using hk
      linarith
    rw [hba, Int.fract_add_intCast]

@[simp] theorem ratModIntFract_mk (q : ℚ) :
    ratModIntFract (QuotientAddGroup.mk q) = Int.fract q := by rfl

theorem ratModIntFract_nonneg (x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    0 ≤ ratModIntFract x := by
  induction x using QuotientAddGroup.induction_on with | _ q => exact Int.fract_nonneg q

theorem ratModIntFract_lt_one (x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    ratModIntFract x < 1 := by
  induction x using QuotientAddGroup.induction_on with | _ q => exact Int.fract_lt_one q

@[simp] theorem mk_ratModIntFract (x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    (QuotientAddGroup.mk (ratModIntFract x) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = x := by
  induction x using QuotientAddGroup.induction_on with | _ q =>
  rw [ratModIntFract_mk, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨⌊q⌋, by rw [zsmul_one, Int.fract]; ring⟩

/-- The almost-homomorphism $\mathbb{Q} \to \mathbb{Z} \times (\mathbb{Q}/\mathbb{Z})$ given by
$q \mapsto (\lfloor q \rfloor, [q])$. -/
def ratToIntProdRatModInt :
    AlmostHom ℚ (ℤ × (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) where
  toFun q := (⌊q⌋, QuotientAddGroup.mk q)
  finite_defect' := by
    refine ((Set.finite_singleton ((0 : ℤ), (0 : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).insert
      ((1 : ℤ), (0 : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).subset ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    have h2 : QuotientAddGroup.mk (p + q) - QuotientAddGroup.mk p - QuotientAddGroup.mk q =
        (0 : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
      rw [QuotientAddGroup.mk_add, add_sub_cancel_left, sub_self]
    have h1 : ⌊p + q⌋ - ⌊p⌋ - ⌊q⌋ = 0 ∨ ⌊p + q⌋ - ⌊p⌋ - ⌊q⌋ = 1 := by
      have hfp0 := Int.fract_nonneg p; have hfq0 := Int.fract_nonneg q
      have hfp1 := Int.fract_lt_one p; have hfq1 := Int.fract_lt_one q
      have hsum : p + q = (⌊p⌋ + ⌊q⌋ : ℤ) + (Int.fract p + Int.fract q) := by
        push_cast; linarith [Int.floor_add_fract p, Int.floor_add_fract q]
      have hfl : ⌊p + q⌋ = ⌊p⌋ + ⌊q⌋ + ⌊Int.fract p + Int.fract q⌋ := by
        rw [hsum, add_comm ((⌊p⌋ + ⌊q⌋ : ℤ) : ℚ), Int.floor_add_intCast]; ring
      have hlo : 0 ≤ ⌊Int.fract p + Int.fract q⌋ := Int.floor_nonneg.mpr (by linarith)
      have hhi : ⌊Int.fract p + Int.fract q⌋ < 2 := Int.floor_lt.mpr (by norm_num; linarith)
      omega
    rcases h1 with h0 | h1
    · right; exact Set.mem_singleton_iff.mpr (Prod.ext h0 h2)
    · left; exact Prod.ext h1 h2

@[simp] theorem ratToIntProdRatModInt_apply (q : ℚ) :
    ratToIntProdRatModInt q = (⌊q⌋, QuotientAddGroup.mk q) := by rfl

/-- The almost-homomorphism $\mathbb{Z} \times (\mathbb{Q}/\mathbb{Z}) \to \mathbb{Q}$ given by
$(n, x) \mapsto n + \{x\}$. -/
def intProdRatModIntToRat :
    AlmostHom (ℤ × (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) ℚ where
  toFun p := (p.1 : ℚ) + ratModIntFract p.2
  finite_defect' := by
    refine ((Set.finite_singleton (0 : ℚ)).insert (-1 : ℚ)).subset ?_
    rintro _ ⟨⟨⟨n₁, x₁⟩, ⟨n₂, x₂⟩⟩, rfl⟩
    change ((n₁ + n₂ : ℤ) : ℚ) + ratModIntFract (x₁ + x₂) -
      ((n₁ : ℚ) + ratModIntFract x₁) - ((n₂ : ℚ) + ratModIntFract x₂) ∈ ({-1, 0} : Set ℚ)
    have hcancel : ((n₁ + n₂ : ℤ) : ℚ) + ratModIntFract (x₁ + x₂) -
        ((n₁ : ℚ) + ratModIntFract x₁) - ((n₂ : ℚ) + ratModIntFract x₂) =
        ratModIntFract (x₁ + x₂) - ratModIntFract x₁ - ratModIntFract x₂ := by
      push_cast; ring
    rw [hcancel]
    have hx₁0 := ratModIntFract_nonneg x₁; have hx₂0 := ratModIntFract_nonneg x₂
    have hx₁1 := ratModIntFract_lt_one x₁; have hx₂1 := ratModIntFract_lt_one x₂
    have hmk : ratModIntFract (x₁ + x₂) = Int.fract (ratModIntFract x₁ + ratModIntFract x₂) := by
      conv_lhs => rw [← mk_ratModIntFract x₁, ← mk_ratModIntFract x₂, ← QuotientAddGroup.mk_add]
      exact ratModIntFract_mk _
    rw [hmk]
    by_cases hlt : ratModIntFract x₁ + ratModIntFract x₂ < 1
    · right; rw [Set.mem_singleton_iff, Int.fract_eq_self.mpr ⟨by linarith, hlt⟩]; ring
    · left
      have hfl : ⌊ratModIntFract x₁ + ratModIntFract x₂⌋ = 1 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [not_lt.mp hlt], by norm_num; linarith⟩
      rw [Int.fract, hfl]; norm_num; ring

@[simp] theorem intProdRatModIntToRat_apply
    (p : ℤ × (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) :
    intProdRatModIntToRat p = (p.1 : ℚ) + ratModIntFract p.2 := by rfl

/-- Canonical isomorphism $\mathbb{Q} \cong \mathbb{Z} \times (\mathbb{Q}/\mathbb{Z})$ in the
quasi-homomorphism category `QAb`, given by $q \mapsto (\lfloor q \rfloor, [q])$ and
$(n, x) \mapsto n + \{x\}$. -/
def ratEquivIntProdRatModInt :
    QAb.of ℚ ≅ QAb.of (ℤ × (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) where
  hom := QuasiHom.mk ratToIntProdRatModInt
  inv := QuasiHom.mk intProdRatModIntToRat
  hom_inv_id := by
    rw [QAb.comp_def, QAb.id_def, QuasiHom.comp_mk, QuasiHom.id_def]
    congr 1; refine AlmostHom.ext fun q ↦ ?_
    simp only [AlmostHom.comp_apply, AlmostHom.id_apply, ratToIntProdRatModInt_apply,
      intProdRatModIntToRat_apply, ratModIntFract_mk]
    exact Int.floor_add_fract q
  inv_hom_id := by
    rw [QAb.comp_def, QAb.id_def, QuasiHom.comp_mk, QuasiHom.id_def]
    congr 1; refine AlmostHom.ext fun ⟨n, x⟩ ↦ ?_
    simp only [AlmostHom.comp_apply, AlmostHom.id_apply, intProdRatModIntToRat_apply,
      ratToIntProdRatModInt_apply]
    refine Prod.ext ?_ ?_
    · rw [add_comm, Int.floor_add_intCast,
        Int.floor_eq_zero_iff.mpr ⟨ratModIntFract_nonneg x, ratModIntFract_lt_one x⟩, zero_add]
    · rw [QuotientAddGroup.mk_add, mk_ratModIntFract]
      have hn : (QuotientAddGroup.mk (n : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 :=
        (QuotientAddGroup.eq_zero_iff (n : ℚ)).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩)
      rw [hn, zero_add]

/-- Definitional characterization of `QuasiHom.ratEquivIntProdRatModInt.hom`. -/
theorem ratEquivIntProdRatModInt_hom_def :
    ratEquivIntProdRatModInt.hom = QuasiHom.mk ratToIntProdRatModInt := by rfl

/-- Definitional characterization of `QuasiHom.ratEquivIntProdRatModInt.inv`. -/
theorem ratEquivIntProdRatModInt_inv_def :
    ratEquivIntProdRatModInt.inv = QuasiHom.mk intProdRatModIntToRat := by rfl

/-- Every quasi-homomorphism from $\mathbb{Q}/\mathbb{Z}$ to $\mathbb{Z}$ vanishes:
$\mathrm{QHom}(\mathbb{Q}/\mathbb{Z}, \mathbb{Z}) = 0$. -/
theorem subsingleton_ratModInt_int :
    Subsingleton (QuasiHom (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ℤ) := by
  refine ⟨fun u v ↦ ?_⟩
  suffices h0 : ∀ w : QuasiHom (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ℤ, w = 0 by
    exact (h0 u).trans (h0 v).symm
  intro w; induction w using QuasiHom.induction_on with | _ f =>
  rw [QuasiHom.mk_eq_zero_iff, AlmostZero.mem_iff]
  obtain ⟨B, hB⟩ := (f.finite_defect.image (abs : ℤ → ℤ)).bddAbove
  set C : ℤ := max 0 B
  have hC0 : 0 ≤ C := le_max_left _ _
  have hC : ∀ x y, |f (x + y) - f x - f y| ≤ C := fun x y ↦
    (hB ⟨_, f.sub_sub_mem_defectSet x y, rfl⟩).trans (le_max_right _ _)
  have hmul : ∀ (n : ℕ) (x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)), 1 ≤ n →
      |f (n • x) - (n : ℤ) * f x| ≤ ((n : ℤ) - 1) * C := by
    intro n x hn; induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have heq : f ((n + 1) • x) - ((n + 1 : ℕ) : ℤ) * f x =
            (f (n • x + x) - f (n • x) - f x) + (f (n • x) - (n : ℤ) * f x) := by
          rw [add_nsmul, one_nsmul]; push_cast; ring
        rw [heq]
        calc |(f (n • x + x) - f (n • x) - f x) + (f (n • x) - (n : ℤ) * f x)|
            ≤ |f (n • x + x) - f (n • x) - f x| + |f (n • x) - (n : ℤ) * f x| := abs_add_le _ _
          _ ≤ C + ((n : ℤ) - 1) * C := add_le_add (hC (n • x) x) (ih (Nat.pos_of_ne_zero hn0))
          _ = (((n + 1 : ℕ) : ℤ) - 1) * C := by push_cast; ring
  refine (Set.finite_Icc (-C) C).subset ?_
  rintro _ ⟨x, rfl⟩; refine abs_le.mp ?_
  obtain ⟨d, hd1, hdx⟩ : ∃ d : ℕ, 1 ≤ d ∧ d • x = 0 := by
    induction x using QuotientAddGroup.induction_on with | _ q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨q.num, by rw [zsmul_one, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]⟩
  let k : ℕ := (f 0).natAbs + 1; let m : ℕ := k * d
  have hm1 : 1 ≤ m := Nat.mul_pos (Nat.succ_pos _) hd1
  have hbound := hmul m x hm1
  have hmx : m • x = 0 := by
    change (k * d) • x = 0; rw [mul_comm k d, mul_nsmul, hdx, nsmul_zero]
  rw [hmx] at hbound
  have h1 : (m : ℤ) * |f x| ≤ |f 0| + (m : ℤ) * C := by
    have htri : |(m : ℤ) * f x| ≤ |f 0| + |f 0 - (m : ℤ) * f x| := by
      calc |(m : ℤ) * f x| = |f 0 - (f 0 - (m : ℤ) * f x)| := by ring_nf
        _ ≤ |f 0| + |f 0 - (m : ℤ) * f x| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at htri
    linarith
  have hmk : |f 0| < (m : ℤ) := by
    have hlt_k : |f 0| < (k : ℤ) := by
      change |f 0| < ((f 0).natAbs + 1 : ℕ)
      rw [Nat.cast_add, Nat.cast_one, ← Int.abs_eq_natAbs]; linarith
    exact hlt_k.trans_le (Int.ofNat_le.mpr (Nat.le_mul_of_pos_right k hd1))
  by_contra hgt
  have h2 : (m : ℤ) * (C + 1) ≤ (m : ℤ) * |f x| :=
    mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg m)
  linarith

/-- Every quasi-homomorphism from $\mathbb{Z}$ to $\mathbb{Q}/\mathbb{Z}$ vanishes:
$\mathrm{QHom}(\mathbb{Z}, \mathbb{Q}/\mathbb{Z}) = 0$. -/
theorem subsingleton_int_ratModInt :
    Subsingleton (QuasiHom ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) := by
  refine ⟨fun u v ↦ ?_⟩
  suffices h0 : ∀ w : QuasiHom ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)), w = 0 by
    exact (h0 u).trans (h0 v).symm
  intro w; induction w using QuasiHom.induction_on with | _ f =>
  rw [QuasiHom.mk_eq_zero_iff, AlmostZero.mem_iff]
  have htor : ∀ x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), ∃ n : ℕ, 0 < n ∧ n • x = 0 := fun x ↦ by
    induction x using QuotientAddGroup.induction_on with | _ q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨q.num, by rw [zsmul_one, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]⟩
  let posSub : Submonoid ℕ :=
    { carrier := {n : ℕ | 0 < n}
      mul_mem' := fun ha hb ↦ Nat.mul_pos ha hb
      one_mem' := Nat.one_pos }
  obtain ⟨L, hL_pos, hL_kill⟩ := exists_nsmul_eq_zero_of_finite posSub htor f.finite_defect
  let g : ℤ →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := addMonoidHomOfAlmostHom L f hL_kill
  obtain ⟨M, hM_pos, hMg1⟩ := htor (g 1)
  have hML_pos : 0 < M * L := Nat.mul_pos hM_pos hL_pos
  have hML_kill : ∀ n : ℤ, (M * L) • f n = 0 := fun n ↦ by
    have hgn : g n = n • g 1 := by
      simpa only [smul_eq_mul, mul_one] using map_zsmul g n (1 : ℤ)
    calc (M * L) • f n = M • g n := by rw [mul_comm M L, mul_nsmul]; rfl
      _ = M • (n • g 1) := by rw [hgn]
      _ = n • (M • g 1) := smul_comm M n (g 1)
      _ = 0 := by rw [hMg1, zsmul_zero]
  have hfin : ({x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) | (M * L) • x = 0}).Finite := by
    refine ((localizedQuotient_torsion_finite (J := {p : ℕ | p.Prime}) hML_pos).image
      Rat.LocalizedQuotient.ratModIntEquiv).subset fun x hx ↦ ?_
    refine ⟨Rat.LocalizedQuotient.ratModIntEquiv.symm x, ?_,
      Rat.LocalizedQuotient.ratModIntEquiv.apply_symm_apply x⟩
    change (M * L) • Rat.LocalizedQuotient.ratModIntEquiv.symm x = 0
    rw [← map_nsmul, hx, map_zero]
  exact hfin.subset fun _ ⟨n, hn⟩ ↦ hn ▸ hML_kill n

end QuasiHom

namespace QuasiEnd

/-- Canonical ring isomorphism identifying the infinite adele ring `NumberField.InfiniteAdeleRing ℚ`
with `ℝ` via the unique real infinite place of `ℚ`. -/
noncomputable def infiniteAdeleRingRatEquivReal :
    NumberField.InfiniteAdeleRing ℚ ≃+* ℝ :=
  (RingEquiv.piUnique (fun v : NumberField.InfinitePlace ℚ ↦ v.Completion)).trans
    (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)

/-- Definitional unfolding of `QuasiEnd.infiniteAdeleRingRatEquivReal`. -/
theorem infiniteAdeleRingRatEquivReal_def :
    infiniteAdeleRingRatEquivReal =
      (RingEquiv.piUnique (fun v : NumberField.InfinitePlace ℚ ↦ v.Completion)).trans
        (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace) := by rfl

/-- Canonical ring isomorphism between `IsDedekindDomain.FiniteAdeleRing ℤ ℚ` and
`IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ`. -/
noncomputable def finiteAdeleRingIntEquivRingOfIntegers :
    IsDedekindDomain.FiniteAdeleRing ℤ ℚ ≃+*
      IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers ℚ) ℚ :=
  (restrictedPadicProdUnivEquivFiniteAdeleOf ℤ).symm.trans
    (restrictedPadicProdUnivEquivFiniteAdeleOf (NumberField.RingOfIntegers ℚ))

/-- Definitional unfolding of `QuasiEnd.finiteAdeleRingIntEquivRingOfIntegers`. -/
theorem finiteAdeleRingIntEquivRingOfIntegers_def :
    finiteAdeleRingIntEquivRingOfIntegers =
      (restrictedPadicProdUnivEquivFiniteAdeleOf ℤ).symm.trans
        (restrictedPadicProdUnivEquivFiniteAdeleOf (NumberField.RingOfIntegers ℚ)) := by rfl

/-- **Hermans's Rational Splitting Isomorphism**:
$\mathrm{QEnd}(\mathbb{Q}) \simeq \mathbb{R} \times \mathbb{A}_{\mathbb{Q}, f}$. -/
noncomputable def ratRingEquivRealProdFiniteAdele :
    QuasiEnd ℚ ≃+* ℝ × IsDedekindDomain.FiniteAdeleRing ℤ ℚ :=
  ((congrIso QuasiHom.ratEquivIntProdRatModInt).trans
    (prodRingEquivOfSubsingleton
      QuasiHom.subsingleton_int_ratModInt QuasiHom.subsingleton_ratModInt_int)).trans
    (RingEquiv.prodCongr slopeOrderRingIso.toRingEquiv ratModIntRingEquivFiniteAdele)

/-- Definitional unfolding of `QuasiEnd.ratRingEquivRealProdFiniteAdele`. -/
theorem ratRingEquivRealProdFiniteAdele_def :
    ratRingEquivRealProdFiniteAdele =
      ((congrIso QuasiHom.ratEquivIntProdRatModInt).trans
        (prodRingEquivOfSubsingleton
          QuasiHom.subsingleton_int_ratModInt QuasiHom.subsingleton_ratModInt_int)).trans
        (RingEquiv.prodCongr slopeOrderRingIso.toRingEquiv ratModIntRingEquivFiniteAdele) := by
  rfl

/-- **Hermans's Restricted-Product Rational Isomorphism**:
$\mathrm{QEnd}(\mathbb{Q}) \simeq \mathbb{R} \times \prod'_{p} (\mathbb{Q}_p, \mathbb{Z}_p)$. -/
noncomputable def ratRingEquivRealProdRestrictedPadic :
    QuasiEnd ℚ ≃+* ℝ × RestrictedPadicProd (Set.univ : Set Nat.Primes) :=
  ratRingEquivRealProdFiniteAdele.trans
    (RingEquiv.prodCongr (RingEquiv.refl ℝ) restrictedPadicProdUnivEquivFiniteAdele.symm)

/-- Definitional unfolding of `QuasiEnd.ratRingEquivRealProdRestrictedPadic`. -/
theorem ratRingEquivRealProdRestrictedPadic_def :
    ratRingEquivRealProdRestrictedPadic =
      ratRingEquivRealProdFiniteAdele.trans
        (RingEquiv.prodCongr (RingEquiv.refl ℝ)
          restrictedPadicProdUnivEquivFiniteAdele.symm) := by
  rfl

/-- **Hermans's Full Adele Isomorphism**:
$\mathrm{QEnd}(\mathbb{Q}) \simeq \mathbb{A}_{\mathbb{Q}} =
\mathbb{A}_{\mathbb{Q}}(\mathcal{O}_{\mathbb{Q}})$. -/
noncomputable def ratRingEquivAdele :
    QuasiEnd ℚ ≃+* NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ :=
  ratRingEquivRealProdFiniteAdele.trans
    (RingEquiv.prodCongr infiniteAdeleRingRatEquivReal.symm finiteAdeleRingIntEquivRingOfIntegers)

/-- Definitional unfolding of `QuasiEnd.ratRingEquivAdele`. -/
theorem ratRingEquivAdele_def :
    ratRingEquivAdele =
      ratRingEquivRealProdFiniteAdele.trans
        (RingEquiv.prodCongr infiniteAdeleRingRatEquivReal.symm
          finiteAdeleRingIntEquivRingOfIntegers) := by
  rfl

/-- Compatibility with principal adeles: multiplication by `q : ℚ` on `ℚ` maps under
`QuasiEnd.ratRingEquivAdele` to the principal adele `algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) q`. -/
theorem ratRingEquivAdele_mulLeft (q : ℚ) :
    ratRingEquivAdele (AddMonoidHom.toQuasiHom (_root_.AddMonoidHom.mulLeft q)) =
      algebraMap ℚ (NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ) q := by
  let mulHom : ℚ →+* _root_.AddMonoid.End ℚ :=
    { toFun := fun a ↦ _root_.AddMonoidHom.mulLeft a
      map_one' := by ext x; change (1 : ℚ) * x = x; ring
      map_mul' := fun a b ↦ by ext x; change (a * b) * x = a * (b * x); ring
      map_zero' := by ext x; change (0 : ℚ) * x = 0; ring
      map_add' := fun a b ↦ by ext x; change (a + b) * x = a * x + b * x; ring }
  let φ : ℚ →+* NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ :=
    ratRingEquivAdele.toRingHom.comp (AddMonoid.End.toQuasiEnd.comp mulHom)
  let ψ : ℚ →+* NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ :=
    algebraMap ℚ (NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ)
  change φ q = ψ q
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm, _root_.Rat.mul_den_eq_num]
  have hphi_den : φ (q.den : ℚ) = ((q.den : ℤ) :
      NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ) := by
    rw [← Int.cast_natCast q.den, map_intCast]
  have hpsi_den : ψ (q.den : ℚ) = ((q.den : ℤ) :
      NumberField.AdeleRing (NumberField.RingOfIntegers ℚ) ℚ) := by
    rw [← Int.cast_natCast q.den, map_intCast]
  have hinv : ψ ((q.den : ℚ)⁻¹) * ψ (q.den : ℚ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hden_ne, map_one]
  calc φ q = (ψ ((q.den : ℚ)⁻¹) * ψ (q.den : ℚ)) * φ q := by rw [hinv, one_mul]
    _ = ψ ((q.den : ℚ)⁻¹) * (φ (q.den : ℚ) * φ q) := by
        rw [mul_assoc, hpsi_den, ← hphi_den]
    _ = ψ ((q.den : ℚ)⁻¹) * (ψ (q.den : ℚ) * ψ q) := by
        rw [← map_mul, ← map_mul, hmul, map_intCast, map_intCast]
    _ = ψ q := by rw [← mul_assoc, hinv, one_mul]

/-- Non-vacuity witness: `QuasiEnd (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))` is nontrivial. -/
theorem nontrivial_ratModInt :
    Nontrivial (QuasiEnd (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) := by
  have : Nontrivial (RestrictedPadicProd (Set.univ : Set Nat.Primes)) := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    let p2 : ↥(Set.univ : Set Nat.Primes) := ⟨⟨2, Nat.prime_two⟩, trivial⟩
    have h2 : (0 : ℚ_[2]) = 1 := DFunLike.congr_fun h01 p2
    exact zero_ne_one h2
  have : Nontrivial (IsDedekindDomain.FiniteAdeleRing ℤ ℚ) :=
    restrictedPadicProdUnivEquivFiniteAdele.symm.toEquiv.nontrivial
  exact ratModIntRingEquivFiniteAdele.toEquiv.nontrivial

/-- Non-vacuity witness: `QuasiEnd ℚ` is nontrivial. -/
theorem nontrivial_rat : Nontrivial (QuasiEnd ℚ) := by
  have : Nontrivial (ℝ × IsDedekindDomain.FiniteAdeleRing ℤ ℚ) :=
    ⟨⟨(0, 0), (1, 0), fun h ↦ zero_ne_one (congrArg Prod.fst h)⟩⟩
  exact ratRingEquivRealProdFiniteAdele.symm.injective.nontrivial

/-- Sharpness witness: the restricted product `RestrictedPadicProd Set.univ` is strictly smaller
than the full Cartesian product `∀ p : Set.univ, ℚ_[(p.1 : ℕ)]`, as `(1 / p)_p` fails cofinite
integrality. -/
theorem not_mem_range_coe_inv_prime :
    (fun p : ↥(Set.univ : Set Nat.Primes) ↦ (((p.1 : ℕ) : ℚ_[(p.1 : ℕ)])⁻¹)) ∉
      Set.range ((↑) : RestrictedPadicProd (Set.univ : Set Nat.Primes) →
        ∀ p : ↥(Set.univ : Set Nat.Primes), ℚ_[(p.1 : ℕ)]) := by
  rintro ⟨x, hx⟩
  have hfin : {p : ↥(Set.univ : Set Nat.Primes) | x p ∉ PadicInt.subring (p.1 : ℕ)}.Finite := x.2
  have hall : ∀ p : ↥(Set.univ : Set Nat.Primes), x p ∉ PadicInt.subring (p.1 : ℕ) := fun p ↦ by
    have hxp : x p = ((p.1 : ℕ) : ℚ_[(p.1 : ℕ)])⁻¹ := congrFun hx p
    change ¬ ‖x p‖ ≤ 1
    rw [hxp, norm_inv, Padic.norm_p, inv_inv]
    exact not_le.mpr (by exact_mod_cast p.1.2.one_lt)
  have huniv : (Set.univ : Set ↥(Set.univ : Set Nat.Primes)).Finite :=
    hfin.subset fun p _ ↦ hall p
  have hinf : Infinite ↥(Set.univ : Set Nat.Primes) := by
    have hinf_primes : Infinite Nat.Primes :=
      Set.infinite_coe_iff.mpr Nat.infinite_setOfPred_prime
    exact (Equiv.Set.univ Nat.Primes).symm.infinite_iff.mp hinf_primes
  exact Set.infinite_univ huniv

end QuasiEnd

end PaperLib
