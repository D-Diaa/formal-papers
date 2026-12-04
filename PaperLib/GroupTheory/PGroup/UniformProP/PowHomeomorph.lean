module

public import PaperLib.GroupTheory.PGroup.UniformProP.Basic

import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

/-!
# Torsion-Freeness, `p`-Power Homeomorphisms, and Examples for Uniform Pro-`p` Groups

This module proves torsion-freeness and the $p$-power homeomorphisms along the lower $p$-series of
a profinite uniform pro-$p$ group, together with concrete examples and non-examples:

- Right-perturbation $p$-th power congruence
  `PaperLib.IsUniformProP.mk_mul_pow_eq_of_mem_pLowerCentralSeries`
  ($(x z)^p \equiv x^p z^p \pmod{\lambda_{m+2}(G)}$) and the uniform $p$-power congruence
  cancellation `PaperLib.IsUniformProP.mk_pow_eq_iff_mk_eq`.
- Torsion-freeness `PaperLib.IsUniformProP.isMulTorsionFree` (via
  `PaperLib.IsUniformProP.pow_ne_one_of_ne_one`, `PaperLib.IsUniformProP.pow_eq_one_iff`, and
  `PaperLib.IsUniformProP.not_isOfFinOrder`).
- The $p$-power homeomorphisms
  `PaperLib.IsUniformProP.powHomeomorph`
  ($\lambda_k(G) \simeq_{\mathrm{top}} \lambda_{k+1}(G)$) along the lower $p$-series.
- Concrete examples (`Multiplicative (Fin d → ℤ_[p])` of dimension $d$) and non-examples
  (`Multiplicative (ZMod (p ^ 2))`, including $\mathbb{Z}/4\mathbb{Z}$ at $p = 2$, which are
  nontrivial topologically finitely generated powerful pro-$p$ groups with nontrivial torsion).

## Main declarations

- `PaperLib.IsUniformProP.mk_mul_pow_eq_of_mem_pLowerCentralSeries`,
  `PaperLib.IsUniformProP.mk_pow_eq_iff_mk_eq`: right-perturbation $p$-power congruence and
  cancellation modulo $\lambda_{k+d+1}(G)$.
- `PaperLib.IsUniformProP.pow_ne_one_of_ne_one`, `PaperLib.IsUniformProP.pow_eq_one_iff`,
  `PaperLib.IsUniformProP.not_isOfFinOrder`, `PaperLib.IsUniformProP.isMulTorsionFree`:
  torsion-freeness of profinite uniform pro-$p$ groups.
- `PaperLib.IsUniformProP.bijective_pow_pLowerCentralSeries`,
  `PaperLib.IsUniformProP.powHomeomorph`, `PaperLib.IsUniformProP.coe_powHomeomorph_apply`:
  $p$-power homeomorphisms $\lambda_k(G) \simeq_{\mathrm{top}} \lambda_{k+1}(G)$.
- `PaperLib.IsUniformProP.isUniformProP_multiplicative_pi_padicInt`,
  `PaperLib.IsUniformProP.uniformDimension_multiplicative_pi_padicInt`,
  `PaperLib.IsUniformProP.exists_nontrivial_isUniformProP`,
  `PaperLib.IsUniformProP.isTopologicallyFinitelyGenerated_multiplicative_zmod_pow`,
  `PaperLib.IsUniformProP.not_isUniformProP_multiplicative_zmod_sq`,
  `PaperLib.IsUniformProP.not_isUniformProP_two_multiplicative_zmod_four`,
  `PaperLib.IsUniformProP.exists_nontrivial_isPowerfulProP_not_isUniformProP`: examples and
  non-examples of uniform pro-$p$ groups.

## References

- J. D. Dixon, M. P. F. du Sautoy, A. Mann, and D. Segal, *Analytic Pro-p Groups*, 2nd ed.,
  Cambridge University Press, 1999.
- M. Lazard, *Groupes analytiques p-adiques*, Publ. Math. IHÉS 26 (1965), 389–603.
- A. Lubotzky and A. Mann, *Powerful p-groups. II. p-adic analytic groups*, J. Algebra 105
  (1987), 506–515.
-/

public section

namespace PaperLib.IsUniformProP

open Subgroup TauCeti
open scoped commutatorElement

/-! ### Torsion-freeness and `p`-power homeomorphisms -/

section TorsionFreeAndPowHomeo

variable {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Right-perturbation $p$-th power congruence.** In a topological group $G$ with $p$ prime and
$[G, G] \le \lambda_{\varepsilon_p}(G)$, for every $m \in \mathbb{N}$, every $x \in G$, and every
$z \in \lambda_m(G)$, we have $(x z)^p \equiv x^p z^p \pmod{\lambda_{m+2}(G)}$. -/
theorem mk_mul_pow_eq_of_mem_pLowerCentralSeries (hp : p.Prime)
    (hcomm : commutator G ≤ pLowerCentralSeries p G (powerfulExponent p)) {m : ℕ} (x : G)
    {z : G} (hz : z ∈ pLowerCentralSeries p G m) :
    (((x * z) ^ p : G) : G ⧸ pLowerCentralSeries p G (m + 2)) =
      ((x ^ p : G) : G ⧸ _) * ((z ^ p : G) : G ⧸ _) := by
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · rw [powerfulExponent_two] at hcomm
    have hzx : ⁅z, x⁆ ∈ pLowerCentralSeries 2 G (m + 2) :=
      commutator_pLowerCentralSeries_top_le_add_two hcomm m
        (Subgroup.commutator_mem_commutator hz (Subgroup.mem_top x))
    have hxz : ⁅x, z⁆ ∈ pLowerCentralSeries 2 G (m + 2) := by
      rw [← commutatorElement_inv]
      exact (pLowerCentralSeries 2 G (m + 2)).inv_mem hzx
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul]
    exact (QuotientGroup.commute_mk_iff.mpr hxz).mul_pow 2
  · have hc : ⁅z, x⁆ ∈ pLowerCentralSeries p G (m + 1) :=
      commutator_mem_pLowerCentralSeries_succ hz x
    have hbin : (((x * z) ^ p : G) : G ⧸ pLowerCentralSeries p G (m + 2)) =
        ((x ^ p : G) : G ⧸ _) * ((z ^ p : G) : G ⧸ _) *
          ((⁅z, x⁆ : G) : G ⧸ _) ^ p.choose 2 := by
      simp only [← QuotientGroup.mk'_apply, map_mul, map_pow, map_commutatorElement]
      exact Commute.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two
        (commute_mk_of_mem_pLowerCentralSeries hc x)
        (commute_mk_of_mem_pLowerCentralSeries hc z) p
    have hdvd : p ∣ p.choose 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_assoc _ (Nat.Odd.sub_odd hp_odd odd_one).two_dvd]
      exact dvd_mul_right p _
    obtain ⟨q, hq⟩ := hdvd
    have hkill : ((⁅z, x⁆ : G) : G ⧸ pLowerCentralSeries p G (m + 2)) ^ p.choose 2 = 1 := by
      rw [hq, pow_mul, ← QuotientGroup.mk_pow,
        (QuotientGroup.eq_one_iff _).mpr (pow_mem_pLowerCentralSeries hc), one_pow]
    rw [hbin, hkill, mul_one]

/-- In a uniform pro-$p$ topological group with $p$ prime, for all $k, d \in \mathbb{N}$ and all
$x, y \in \lambda_k(G)$, we have $x^p \equiv y^p \pmod{\lambda_{k+d+1}(G)}$ if and only if
$x \equiv y \pmod{\lambda_{k+d}(G)}$. -/
theorem mk_pow_eq_iff_mk_eq (hG : IsUniformProP p G) (hp : p.Prime) {k : ℕ}
    (d : ℕ) {x y : G} (hx : x ∈ pLowerCentralSeries p G k)
    (hy : y ∈ pLowerCentralSeries p G k) :
    (((x ^ p : G) : G ⧸ pLowerCentralSeries p G (k + d + 1)) = ((y ^ p : G) : G ⧸ _)) ↔
      ((x : G ⧸ pLowerCentralSeries p G (k + d)) = (y : G ⧸ _)) := by
  induction d with
  | zero =>
    have hx1 : ((x ^ p : G) : G ⧸ pLowerCentralSeries p G (k + 0 + 1)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (pow_mem_pLowerCentralSeries hx)
    have hy1 : ((y ^ p : G) : G ⧸ pLowerCentralSeries p G (k + 0 + 1)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (pow_mem_pLowerCentralSeries hy)
    have hx0 : (x : G ⧸ pLowerCentralSeries p G (k + 0)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hx
    have hy0 : (y : G ⧸ pLowerCentralSeries p G (k + 0)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hy
    simp only [hx1, hy1, hx0, hy0]
  | succ d ih =>
    constructor
    · intro hpow
      have hcoarse : ((x ^ p : G) : G ⧸ pLowerCentralSeries p G (k + d + 1)) =
          ((y ^ p : G) : G ⧸ _) := by
        simpa only [QuotientGroup.mapOfLE_mk] using
          congrArg (QuotientGroup.mapOfLE (pLowerCentralSeries_succ_le (k + d + 1))) hpow
      have hxy := ih.mp hcoarse
      have hz : x⁻¹ * y ∈ pLowerCentralSeries p G (k + d) := QuotientGroup.eq.mp hxy
      have hy_eq : y = x * (x⁻¹ * y) := by group
      have hmul := mk_mul_pow_eq_of_mem_pLowerCentralSeries hp
        hG.isPowerfulProP.commutator_le_pLowerCentralSeries x hz
      rw [← hy_eq] at hmul
      have hzp_one : (((x⁻¹ * y) ^ p : G) : G ⧸ pLowerCentralSeries p G (k + d + 2)) = 1 :=
        mul_left_cancel (hmul.symm.trans (hpow.symm.trans (mul_one _).symm))
      have hgr : gradedPow p G (k + d) (gradedMk p G (k + d) ⟨x⁻¹ * y, hz⟩) = 0 := by
        rw [gradedPow_gradedMk, gradedMk_eq_zero_iff]
        exact (QuotientGroup.eq_one_iff _).mp hzp_one
      have hzero : gradedMk p G (k + d) ⟨x⁻¹ * y, hz⟩ = 0 :=
        hG.injective_gradedPow (k + d) (hgr.trans (gradedPow_zero (k + d)).symm)
      exact QuotientGroup.eq.mpr (gradedMk_eq_zero_iff.mp hzero)
    · intro hxy
      have hz : x⁻¹ * y ∈ pLowerCentralSeries p G (k + d + 1) := QuotientGroup.eq.mp hxy
      have hy_eq : y = x * (x⁻¹ * y) := by group
      have hmul := mk_eq_mk_mul_mk_of_pLowerCentralSeries_of_le (k + (d + 1) + 1) (by omega)
        (mk_mul_pow_eq_of_mem_pLowerCentralSeries hp
          hG.isPowerfulProP.commutator_le_pLowerCentralSeries x hz)
      have hzp1 :
          (((x⁻¹ * y) ^ p : G) : G ⧸ pLowerCentralSeries p G (k + (d + 1) + 1)) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (pow_mem_pLowerCentralSeries hz)
      rw [← hy_eq, hzp1, mul_one] at hmul
      exact hmul.symm

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- In a profinite uniform pro-$p$ group with $p$ prime, $g^n \neq 1$ for every $g \neq 1$ and
every $n \neq 0$. -/
theorem pow_ne_one_of_ne_one (hG : IsUniformProP p G) (hp : p.Prime) {g : G}
    (hg : g ≠ 1) {n : ℕ} (hn : n ≠ 0) : g ^ n ≠ 1 := by
  have hnot_all : ¬ ∀ k : ℕ, g ∈ pLowerCentralSeries p G k := by
    intro hall
    exact hg ((Subgroup.mem_bot.mp
      ((hG.iInf_pLowerCentralSeries_eq_bot hp) ▸ Subgroup.mem_iInf.mpr hall)))
  have hex_step : ∃ k : ℕ, g ∈ pLowerCentralSeries p G k ∧
      g ∉ pLowerCentralSeries p G (k + 1) := by
    by_contra hstep
    push Not at hstep
    refine hnot_all fun k ↦ ?_
    induction k with
    | zero => exact mem_pLowerCentralSeries_zero p g
    | succ k ih => exact hstep k ih
  obtain ⟨k, hgk, hgk1⟩ := hex_step
  obtain ⟨m, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have : Fact p.Prime := ⟨hp⟩
  have hgc_mem : g ^ c ∈ pLowerCentralSeries p G k :=
    (pLowerCentralSeries p G k).pow_mem hgk c
  have hgc_ne : gradedMk p G k ⟨g ^ c, hgc_mem⟩ ≠ 0 := by
    have hx_ne : gradedMk p G k ⟨g, hgk⟩ ≠ 0 := by
      rwa [ne_eq, gradedMk_eq_zero_iff]
    have hc_ne : (c : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.natCast_eq_zero_iff]
    have hsmul : gradedMk p G k ⟨g ^ c, hgc_mem⟩ = (c : ZMod p) • gradedMk p G k ⟨g, hgk⟩ := by
      rw [Nat.cast_smul_eq_nsmul]
      exact gradedMk_pow ⟨g, hgk⟩ c
    rw [hsmul]
    exact smul_ne_zero hc_ne hx_ne
  have hpow_ne (j : ℕ) :
      gradedMk p G (k + j) ⟨(g ^ c) ^ p ^ j, pow_pow_mem_pLowerCentralSeries hgc_mem j⟩ ≠ 0 := by
    induction j with
    | zero =>
      simpa using hgc_ne
    | succ j ih =>
      intro hzero
      apply ih
      apply hG.injective_gradedPow (k + j)
      rw [gradedPow_zero, gradedPow_gradedMk]
      apply (gradedCast p G (Nat.add_assoc k j 1)).injective
      rw [map_zero, gradedCast_gradedMk]
      refine Eq.trans ?_ hzero
      congr 1
      exact Subtype.ext (by simp only [pow_succ, pow_mul])
  have hnot_mem : g ^ (p ^ m * c) ∉ pLowerCentralSeries p G (k + m + 1) := by
    have h1 := hpow_ne m
    rw [ne_eq, gradedMk_eq_zero_iff] at h1
    simpa only [Subgroup.coe_mk, ← pow_mul, mul_comm c (p ^ m)] using h1
  intro heq
  exact hnot_mem (heq ▸ (pLowerCentralSeries p G (k + m + 1)).one_mem)

/-- In a profinite uniform pro-$p$ group with $p$ prime, for $n \neq 0$ we have $g^n = 1$ if and
only if $g = 1$. -/
theorem pow_eq_one_iff (hG : IsUniformProP p G) (hp : p.Prime) {g : G} {n : ℕ}
    (hn : n ≠ 0) : g ^ n = 1 ↔ g = 1 :=
  ⟨fun h ↦ by_contra fun hg ↦ pow_ne_one_of_ne_one hG hp hg hn h,
    fun h ↦ by rw [h, one_pow]⟩

/-- No non-identity element of a profinite uniform pro-$p$ group ($p$ prime) has finite order. -/
theorem not_isOfFinOrder (hG : IsUniformProP p G) (hp : p.Prime) {g : G}
    (hg : g ≠ 1) : ¬ IsOfFinOrder g := by
  intro hfin
  obtain ⟨n, hn, hgn⟩ := hfin.exists_pow_eq_one
  exact pow_ne_one_of_ne_one hG hp hg hn.ne' hgn

/-- **Every profinite uniform pro-$p$ group ($p$ prime) is torsion-free.** -/
theorem isMulTorsionFree (hG : IsUniformProP p G) (hp : p.Prime) :
    IsMulTorsionFree G :=
  IsMulTorsionFree.of_not_isOfFinOrder fun _ hg ↦ not_isOfFinOrder hG hp hg

/-- In a profinite uniform pro-$p$ group ($p$ prime), the $p$-th power map
$\lambda_k(G) \to \lambda_{k+1}(G)$, $x \mapsto x^p$, is bijective for every $k \in \mathbb{N}$. -/
theorem bijective_pow_pLowerCentralSeries (hG : IsUniformProP p G) (hp : p.Prime)
    (k : ℕ) :
    Function.Bijective (fun x : pLowerCentralSeries p G k ↦
      (⟨(x : G) ^ p, pow_mem_pLowerCentralSeries x.2⟩ :
        pLowerCentralSeries p G (k + 1))) := by
  refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
  · have hpow : (x : G) ^ p = (y : G) ^ p := congrArg Subtype.val hxy
    refine Subtype.ext (eq_of_forall_mk_eq_of_iInf_eq_bot (hG.iInf_pLowerCentralSeries_eq_bot hp)
      fun n ↦ ?_)
    by_cases hnk : n ≤ k
    · rw [(QuotientGroup.eq_one_iff _).mpr (pLowerCentralSeries_antitone hnk x.2),
        (QuotientGroup.eq_one_iff _).mpr (pLowerCentralSeries_antitone hnk y.2)]
    · have hkn : k ≤ n := by omega
      have hkd : k + (n - k) = n := Nat.add_sub_of_le hkn
      rw [← hkd]
      exact (mk_pow_eq_iff_mk_eq hG hp (n - k) x.2 y.2).mp (congrArg QuotientGroup.mk hpow)
  · have hsurj_level (d : ℕ) :
        ∃ x : pLowerCentralSeries p G k,
          (((x : G) ^ p : G) : G ⧸ pLowerCentralSeries p G (k + d + 1)) =
            ((w : G) : G ⧸ pLowerCentralSeries p G (k + d + 1)) := by
      let Q₁ := pLowerCentralSeries p G k ⧸
        (pLowerCentralSeries p G (k + d)).subgroupOf (pLowerCentralSeries p G k)
      let Q₂ := pLowerCentralSeries p G (k + 1) ⧸
        (pLowerCentralSeries p G (k + d + 1)).subgroupOf (pLowerCentralSeries p G (k + 1))
      have : Finite (G ⧸ pLowerCentralSeries p G (k + d)) :=
        hG.isTopologicallyFinitelyGenerated.finite_quotient_pLowerCentralSeries hp (k + d)
      have : Finite (G ⧸ pLowerCentralSeries p G (k + d + 1)) :=
        hG.isTopologicallyFinitelyGenerated.finite_quotient_pLowerCentralSeries hp (k + d + 1)
      have hQ₁_inj : Function.Injective
          (QuotientGroup.map _ (pLowerCentralSeries p G (k + d))
            (pLowerCentralSeries p G k).subtype
            fun _ hx ↦ Subgroup.mem_comap.mpr (Subgroup.mem_subgroupOf.mp hx)) :=
        (QuotientGroup.map_injective_iff _ _ _ _).mpr (Subgroup.comap_subtype _ _).ge
      have hQ₂_inj : Function.Injective
          (QuotientGroup.map _ (pLowerCentralSeries p G (k + d + 1))
            (pLowerCentralSeries p G (k + 1)).subtype
            fun _ hx ↦ Subgroup.mem_comap.mpr (Subgroup.mem_subgroupOf.mp hx)) :=
        (QuotientGroup.map_injective_iff _ _ _ _).mpr (Subgroup.comap_subtype _ _).ge
      have : Finite Q₁ := Finite.of_injective _ hQ₁_inj
      have : Finite Q₂ := Finite.of_injective _ hQ₂_inj
      let barF : Q₁ → Q₂ := Quotient.map'
        (fun x : pLowerCentralSeries p G k ↦
          (⟨(x : G) ^ p, pow_mem_pLowerCentralSeries x.2⟩ : pLowerCentralSeries p G (k + 1)))
        (fun x y hrel ↦ by
          have hrel' : (QuotientGroup.mk x : Q₁) = QuotientGroup.mk y := Quotient.sound' hrel
          rw [QuotientGroup.eq_subgroupOf] at hrel'
          have hpow_eq := (mk_pow_eq_iff_mk_eq hG hp d x.2 y.2).mpr hrel'
          exact Quotient.exact' (QuotientGroup.eq_subgroupOf.mpr hpow_eq))
      have hbarF_inj : Function.Injective barF := by
        refine Quotient.ind' fun x ↦ Quotient.ind' fun y hbar ↦ ?_
        have hbar' : QuotientGroup.mk
            (⟨(x : G) ^ p, pow_mem_pLowerCentralSeries x.2⟩ : pLowerCentralSeries p G (k + 1)) =
          QuotientGroup.mk
            (⟨(y : G) ^ p, pow_mem_pLowerCentralSeries y.2⟩ : pLowerCentralSeries p G (k + 1)) :=
          hbar
        rw [QuotientGroup.eq_subgroupOf] at hbar'
        exact (QuotientGroup.eq_subgroupOf.mpr ((mk_pow_eq_iff_mk_eq hG hp d x.2 y.2).mp hbar'))
      have hcard : Nat.card Q₁ = Nat.card Q₂ := by
        rw [hG.natCard_quotient_pLowerCentralSeries_subquotient hp (Nat.le_add_right k d),
          hG.natCard_quotient_pLowerCentralSeries_subquotient hp
            (show k + 1 ≤ k + d + 1 by omega),
          Nat.add_sub_cancel_left]
        congr 2
        omega
      let _ : Fintype (pLowerCentralSeries p G k ⧸
          (pLowerCentralSeries p G (k + d)).subgroupOf (pLowerCentralSeries p G k)) :=
        Fintype.ofFinite _
      let _ : Fintype (pLowerCentralSeries p G (k + 1) ⧸
          (pLowerCentralSeries p G (k + d + 1)).subgroupOf (pLowerCentralSeries p G (k + 1))) :=
        Fintype.ofFinite _
      have hbarF_surj : Function.Surjective barF :=
        ((Fintype.bijective_iff_injective_and_card barF).mpr
          ⟨hbarF_inj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩).2
      obtain ⟨q, hq⟩ := hbarF_surj (QuotientGroup.mk w)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨x, QuotientGroup.eq_subgroupOf.mp hq⟩
    let T : ℕ → Set (pLowerCentralSeries p G k) := fun d ↦
      {x | (((x : G) ^ p : G) : G ⧸ pLowerCentralSeries p G (k + d + 1)) = ((w : G) : G ⧸ _)}
    have hTclosed (d : ℕ) : IsClosed (T d) :=
      isClosed_singleton.preimage
        (QuotientGroup.continuous_mk.comp ((continuous_pow p).comp continuous_subtype_val))
    have hTanti (d : ℕ) : T (d + 1) ⊆ T d := fun x hx ↦
      show (((x : G) ^ p : G) : G ⧸ pLowerCentralSeries p G (k + d + 1)) = ((w : G) : G ⧸ _) from by
        simpa only [QuotientGroup.mapOfLE_mk] using
          congrArg (QuotientGroup.mapOfLE (pLowerCentralSeries_succ_le (k + d + 1))) hx
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
      hTanti hsurj_level (hTclosed 0).isCompact hTclosed
    refine ⟨x, Subtype.ext (eq_of_forall_mk_eq_of_iInf_eq_bot
      (hG.iInf_pLowerCentralSeries_eq_bot hp) fun n ↦ ?_)⟩
    by_cases hnk : n ≤ k + 1
    · rw [(QuotientGroup.eq_one_iff _).mpr
          (pLowerCentralSeries_antitone hnk (pow_mem_pLowerCentralSeries x.2)),
        (QuotientGroup.eq_one_iff _).mpr (pLowerCentralSeries_antitone hnk w.2)]
    · have hd_eq : k + (n - (k + 1)) + 1 = n := by omega
      rw [← hd_eq]
      exact Set.mem_iInter.mp hx (n - (k + 1))

/-- **The $p$-power homeomorphism $\lambda_k(G) \xrightarrow{\sim} \lambda_{k+1}(G)$.** In a
profinite uniform pro-$p$ group ($p$ prime), raising to the $p$-th power restricts to a
homeomorphism from $\lambda_k(G)$ onto $\lambda_{k+1}(G)$ for every $k \in \mathbb{N}$ (in
particular whenever $k + 1 \ge \varepsilon_p$). -/
noncomputable def powHomeomorph (hG : IsUniformProP p G) (hp : p.Prime) (k : ℕ) :
    pLowerCentralSeries p G k ≃ₜ pLowerCentralSeries p G (k + 1) :=
  let f : pLowerCentralSeries p G k → pLowerCentralSeries p G (k + 1) := fun x ↦
    ⟨(x : G) ^ p, pow_mem_pLowerCentralSeries x.2⟩
  let hf : Continuous f := ((continuous_pow p).comp continuous_subtype_val).subtype_mk _
  let e : pLowerCentralSeries p G k ≃ pLowerCentralSeries p G (k + 1) :=
    Equiv.ofBijective f (bijective_pow_pLowerCentralSeries hG hp k)
  { e with
    continuous_toFun := hf
    continuous_invFun := hf.continuous_symm_of_equiv_compact_to_t2 (f := e) }

/-- Evaluation of `PaperLib.IsUniformProP.powHomeomorph` coerces to the $p$-th power in $G$. -/
@[simp, grind =]
theorem coe_powHomeomorph_apply (hG : IsUniformProP p G) (hp : p.Prime) (k : ℕ)
    (x : pLowerCentralSeries p G k) :
    ((powHomeomorph hG hp k x : pLowerCentralSeries p G (k + 1)) : G) = (x : G) ^ p := by
  rfl

end TorsionFreeAndPowHomeo

/-! ### Examples and non-examples -/

section Examples

/-- In a compact Hausdorff commutative topological group $A$, one step of the lower $p$-series on
any closed subgroup $H$ is simply the image $H^p = H.\mathrm{map}(\mathrm{powMonoidHom}\, p)$
(with no extra closure needed, as $H^p$ is compact and hence closed). -/
private lemma pLowerCentralStep_eq_map_powMonoidHom_of_commGroup {p : ℕ} {A : Type*}
    [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    (H : Subgroup A) [IsClosed (H : Set A)] :
    pLowerCentralStep p H = H.map (powMonoidHom p) := by
  have hclosed : IsClosed ((H.map (powMonoidHom p) : Subgroup A) : Set A) :=
    Subgroup.isClosed_map (IsClosed.isCompact ‹_›) (powMonoidHom p) (continuous_pow p)
  refine le_antisymm ?_ ?_
  · refine (pLowerCentralStep_le_iff hclosed).mpr ⟨fun x hx ↦ ⟨x, hx, rfl⟩, ?_⟩
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm a b)]
    exact one_mem _
  · rintro _ ⟨x, hx, rfl⟩
    exact pow_mem_pLowerCentralStep hx

/-- In a compact Hausdorff commutative topological group $A$, the lower $p$-series satisfies
$\lambda_{k+1}(A) = \lambda_k(A).\mathrm{map}(\mathrm{powMonoidHom}\, p)$ for every
$k \in \mathbb{N}$. -/
private lemma pLowerCentralSeries_succ_eq_map_powMonoidHom_of_commGroup (p : ℕ) {A : Type*}
    [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    (k : ℕ) :
    pLowerCentralSeries p A (k + 1) = (pLowerCentralSeries p A k).map (powMonoidHom p) := by
  rw [pLowerCentralSeries_succ]
  exact pLowerCentralStep_eq_map_powMonoidHom_of_commGroup (pLowerCentralSeries p A k)

/-- Coordinate evaluation of natural powers in `Multiplicative (Fin d → ℤ_[p])`. -/
private lemma toAdd_pow_pi_apply {p d : ℕ} [Fact p.Prime]
    (x : Multiplicative (Fin d → ℤ_[p])) (n : ℕ) (i : Fin d) :
    (x ^ n).toAdd i = (n : ℤ_[p]) * x.toAdd i := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    have hmul : (x ^ (n + 1)).toAdd i = (x ^ n).toAdd i + x.toAdd i := by
      rw [pow_succ]
      rfl
    rw [hmul, ih]
    push_cast
    ring

/-- The free abelian pro-$p$ group $\mathbb{Z}_p^d$, written multiplicatively as
`Multiplicative (Fin d → ℤ_[p])`, is a uniform pro-$p$ group for every prime $p$ and every
$d \in \mathbb{N}$. -/
theorem isUniformProP_multiplicative_pi_padicInt (p d : ℕ) [Fact p.Prime] :
    IsUniformProP p (Multiplicative (Fin d → ℤ_[p])) := by
  let P := Multiplicative (Fin d → ℤ_[p])
  have hp : p.Prime := Fact.out
  have hinj : Function.Injective (powMonoidHom p : P →* P) := by
    intro x y hxy
    apply Multiplicative.toAdd.injective
    funext i
    have hmul : (p : ℤ_[p]) * x.toAdd i = (p : ℤ_[p]) * y.toAdd i := by
      have hi := congrFun (congrArg Multiplicative.toAdd hxy) i
      rwa [powMonoidHom_apply, powMonoidHom_apply, toAdd_pow_pi_apply, toAdd_pow_pi_apply] at hi
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hmul
  refine isUniformProP_iff.mpr
    ⟨isTopologicallyFinitelyGenerated_multiplicative_pi_padicInt p (Fin d),
      IsProP.isPowerfulProP_of_isMulCommutative (isProP_multiplicative_pi_padicInt p (Fin d)),
      fun k ↦ ⟨?_, ?_⟩⟩
  · intro u v huv
    obtain ⟨x, rfl⟩ := gradedMk_surjective k u
    obtain ⟨y, rfl⟩ := gradedMk_surjective k v
    rw [gradedPow_gradedMk, gradedPow_gradedMk, gradedMk_eq_gradedMk_iff] at huv
    have hmem : ((x : P) ^ p)⁻¹ * (y : P) ^ p ∈ pLowerCentralSeries p P (k + 2) :=
      QuotientGroup.eq.mp huv
    rw [pLowerCentralSeries_succ_eq_map_powMonoidHom_of_commGroup p (k + 1)] at hmem
    obtain ⟨z, hz, hzp⟩ := hmem
    have hpow_eq : powMonoidHom p ((x : P)⁻¹ * (y : P)) = powMonoidHom p z := by
      simpa only [powMonoidHom_apply, mul_pow, inv_pow] using hzp.symm
    have hxy_mem : (x : P)⁻¹ * (y : P) ∈ pLowerCentralSeries p P (k + 1) :=
      hinj hpow_eq ▸ hz
    exact gradedMk_eq_gradedMk_iff.mpr (QuotientGroup.eq.mpr hxy_mem)
  · intro w
    obtain ⟨y, rfl⟩ := gradedMk_surjective (k + 1) w
    have hy : (y : P) ∈ (pLowerCentralSeries p P k).map (powMonoidHom p) := by
      rw [← pLowerCentralSeries_succ_eq_map_powMonoidHom_of_commGroup p k]
      exact y.2
    obtain ⟨x, hx, hxp⟩ := hy
    refine ⟨gradedMk p P k ⟨x, hx⟩, ?_⟩
    rw [gradedPow_gradedMk]
    exact congrArg (gradedMk p P (k + 1)) (Subtype.ext hxp)

/-- The uniform pro-$p$ group `Multiplicative (Fin d → ℤ_[p])` has `PaperLib.uniformDimension`
equal to $d$. -/
@[simp]
theorem uniformDimension_multiplicative_pi_padicInt (p d : ℕ) [Fact p.Prime] :
    uniformDimension p (Multiplicative (Fin d → ℤ_[p])) = d := by
  let P := Multiplicative (Fin d → ℤ_[p])
  have hp : p.Prime := Fact.out
  have hU := isUniformProP_multiplicative_pi_padicInt p d
  let red : P →* Multiplicative (Fin d → ZMod p) :=
    { toFun := fun x ↦ Multiplicative.ofAdd fun i ↦ PadicInt.toZMod (x.toAdd i)
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext i
        exact map_zero PadicInt.toZMod
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        funext i
        exact map_add PadicInt.toZMod (x.toAdd i) (y.toAdd i) }
  have hred_surj : Function.Surjective red := by
    intro y
    choose v hv using fun i ↦ ZMod.ringHom_surjective PadicInt.toZMod (y.toAdd i)
    refine ⟨Multiplicative.ofAdd v, ?_⟩
    apply Multiplicative.toAdd.injective
    funext i
    exact hv i
  have hker : red.ker = pLowerCentralSeries p P 1 := by
    ext x
    rw [MonoidHom.mem_ker, pLowerCentralSeries_succ_eq_map_powMonoidHom_of_commGroup p 0,
      pLowerCentralSeries_zero]
    constructor
    · intro hx
      have hdvd : ∀ i : Fin d, (p : ℤ_[p]) ∣ x.toAdd i := fun i ↦
        (PadicInt.toZMod_eq_zero_iff_dvd _).mp (congrFun (congrArg Multiplicative.toAdd hx) i)
      choose c hc using hdvd
      refine ⟨Multiplicative.ofAdd c, Subgroup.mem_top _, ?_⟩
      apply Multiplicative.toAdd.injective
      funext i
      rw [powMonoidHom_apply, toAdd_pow_pi_apply]
      exact (hc i).symm
    · rintro ⟨y, -, rfl⟩
      apply Multiplicative.toAdd.injective
      funext i
      rw [toAdd_one, Pi.zero_apply]
      change PadicInt.toZMod ((powMonoidHom p y).toAdd i) = 0
      rw [PadicInt.toZMod_eq_zero_iff_dvd]
      exact ⟨y.toAdd i, by rw [powMonoidHom_apply, toAdd_pow_pi_apply]⟩
  have hcard_quot : Nat.card (P ⧸ pLowerCentralSeries p P 1) = p ^ d := by
    rw [← hker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective red hred_surj).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.card_zmod]
  have hcard_unif := hU.natCard_quotient_pLowerCentralSeries hp 1
  rw [one_mul, hcard_quot] at hcard_unif
  exact (Nat.pow_right_injective hp.two_le hcard_unif).symm

/-- For every prime $p$, there exists a nontrivial profinite group that is a uniform pro-$p$
group (for example, $\mathbb{Z}_p^1$). -/
theorem exists_nontrivial_isUniformProP (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G),
      CompactSpace G ∧ TotallyDisconnectedSpace G ∧ Nontrivial G ∧ IsUniformProP p G :=
  ⟨Multiplicative (Fin 1 → ℤ_[p]), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, isUniformProP_multiplicative_pi_padicInt p 1⟩

/-- Every finite cyclic group `Multiplicative (ZMod (p ^ n))` with $p \neq 0$ is topologically
finitely generated. -/
theorem isTopologicallyFinitelyGenerated_multiplicative_zmod_pow {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    IsTopologicallyFinitelyGenerated (Multiplicative (ZMod (p ^ n))) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp⟩
  refine Set.finite_univ.isTopologicallyFinitelyGenerated ?_
  rw [Subgroup.closure_univ]
  exact top_unique (Subgroup.le_topologicalClosure ⊤)

/-- For every prime $p$, the finite discrete cyclic group $\mathbb{Z}/p^2\mathbb{Z}$, written
multiplicatively as `Multiplicative (ZMod (p ^ 2))`, is **not** a uniform pro-$p$ group (even
though it is a nontrivial topologically finitely generated powerful pro-$p$ group). -/
theorem not_isUniformProP_multiplicative_zmod_sq (p : ℕ) [Fact p.Prime] :
    ¬ IsUniformProP p (Multiplicative (ZMod (p ^ 2))) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp.one_lt⟩
  intro hU
  have hpow : (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ (p ^ 2) = 1 := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
  have h1 : Multiplicative.ofAdd (1 : ZMod (p ^ 2)) = 1 :=
    (pow_eq_one_iff hU hp (pow_ne_zero 2 hp.ne_zero)).mp hpow
  exact one_ne_zero (Multiplicative.ofAdd.injective h1)

/-- Specialization at $p = 2$: `Multiplicative (ZMod 4)` is not a uniform pro-$2$ group. -/
theorem not_isUniformProP_two_multiplicative_zmod_four :
    ¬ IsUniformProP 2 (Multiplicative (ZMod 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_isUniformProP_multiplicative_zmod_sq 2

/-- For every prime $p$, there exists a nontrivial profinite topologically finitely generated
powerful pro-$p$ group that is not uniform (for example, $\mathbb{Z}/p^2\mathbb{Z}$). -/
theorem exists_nontrivial_isPowerfulProP_not_isUniformProP (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G),
      CompactSpace G ∧ TotallyDisconnectedSpace G ∧ Nontrivial G ∧
        IsTopologicallyFinitelyGenerated G ∧ IsPowerfulProP p G ∧ ¬ IsUniformProP p G := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp.one_lt⟩
  exact ⟨Multiplicative (ZMod (p ^ 2)), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    isTopologicallyFinitelyGenerated_multiplicative_zmod_pow hp.ne_zero 2,
    isPowerfulProP_multiplicative_zmod_pow p 2,
    not_isUniformProP_multiplicative_zmod_sq p⟩

end Examples

end PaperLib.IsUniformProP
