module

public import PaperLib.GroupTheory.CP1Group.Frobenius
public import PaperLib.GroupTheory.Subgroup.ChiefSeries
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Chief Series Refinement for Frobenius $\mathrm{CP}_1$-Groups

This module develops the chief-factor structure and principal-series refinement of finite Frobenius
$\mathrm{CP}_1$-groups $G = P \rtimes Q$ whose normal Frobenius kernel $P \trianglelefteq G$ has
prime exponent $p$ and whose Frobenius complement $Q \le G$ has prime order $q$:

1. **Canonical conjugation action and irreducible factor actions**
   (`Subgroup.quotientConjAut`, `Subgroup.ActsIrreduciblyOnFactor`): conjugation homomorphism
   $G \to \mathrm{Aut}(N / (M \cap N))$ for normal subgroups $M, N \trianglelefteq G$, and
   irreducibility of the restriction to a subgroup $Q \le G$.
2. **Chief-step structure below the Frobenius kernel**
   (`Group.le_center_of_isChiefStep_of_pow_prime_eq_one`,
   `Group.actsIrreduciblyOnFactor_of_isChiefStep_of_isComplement'`,
   `Group.card_chiefFactor_of_isChiefStep_of_isFrobeniusComplement_prime`): for every chief step
   $M \lessdot N$ in `PaperLib.NormalSubgroup G` with $N \le P$, the image of $N / M$ in $P / M$ is
   central, $Q$ acts irreducibly on $N / M$, and $|N / M| = p^b$ where
   $b = \mathrm{orderOf}(p : \mathrm{ZMod}\ q)$ is the multiplicative order of $p$ modulo $q$.
3. **Refined chief series through $P$**
   (`Group.exists_isChiefSeries_of_isFrobeniusComplement_prime`,
   `Group.exists_chiefSeries_chain_of_isFrobeniusComplement_prime`): existence of a chief series
   refining $\bot < P < \top$ in both ascending `CompositionSeries` and decreasing chain indexing
   $G = G_0 > P = G_1 > \dots > G_k > G_{k+1} = \bot$, with every factor $G_i / G_{i+1}$ below $P$
   central in $P / G_{i+1}$, $Q$-irreducible, and of order $p^b$.
4. **Domain witnesses**
   (`Group.actsIrreduciblyOnFactor_stabilizer_perm_fin_three`,
   `Group.not_actsIrreduciblyOnFactor_bot_multiplicative_zmod_four`): positive witness on
   $\mathrm{Sym}(3)$ ($p = 3, q = 2, b = 1$, chief factor $A_3 / \bot$ of order $3$) and negative
   witness on $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ showing that a non-minimal normal
   factor fails `Subgroup.ActsIrreduciblyOnFactor`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Subgroup.quotientConjAut`, `Subgroup.quotientConjAut_mk`, `Subgroup.quotientConjAut_apply_mk`
- `Subgroup.ActsIrreduciblyOnFactor`, `Subgroup.actsIrreduciblyOnFactor_def`,
  `Subgroup.actsIrreduciblyOnFactor_iff`, `Subgroup.ActsIrreduciblyOnFactor.nontrivial`,
  `Subgroup.ActsIrreduciblyOnFactor.eq_bot_or_eq_top`
- `Group.le_center_of_isChiefStep_of_pow_prime_eq_one`
- `Group.actsIrreduciblyOnFactor_of_isChiefStep_of_isComplement'`
- `Group.card_chiefFactor_of_isChiefStep_of_isFrobeniusComplement_prime`
- `Group.exists_isChiefSeries_of_isFrobeniusComplement_prime`
- `Group.exists_chiefSeries_chain_of_isFrobeniusComplement_prime`
- `Group.actsIrreduciblyOnFactor_stabilizer_perm_fin_three`
- `Group.not_actsIrreduciblyOnFactor_bot_multiplicative_zmod_four`

## References

- G. Higman, *Finite groups in which every element has prime power order*, J. London Math. Soc.
  **32** (1957), 335–342.
- D. Gorenstein, *Finite Groups*, 2nd ed., Chelsea Publishing Co., New York, 1980.
- B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften **134**,
  Springer-Verlag, Berlin, 1967.
-/

public section

namespace Subgroup

section QuotientConjAction

variable {G : Type*} [Group G]

private def conjNormalEquiv (N : Subgroup G) [hN : N.Normal] (g : G) : N ≃* N where
  toFun x := ⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩
  invFun x := ⟨g⁻¹ * x.1 * g, by simpa using hN.conj_mem x.1 x.2 g⁻¹⟩
  left_inv x := Subtype.ext (by group)
  right_inv x := Subtype.ext (by group)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

private lemma map_subgroupOf_conjNormalEquiv (M N : Subgroup G) [hM : M.Normal] [hN : N.Normal]
    (g : G) :
    (M.subgroupOf N).map (conjNormalEquiv N g : N →* N) = M.subgroupOf N := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
  refine ⟨fun ⟨x, hxM, hxy⟩ ↦ hxy ▸ hM.conj_mem x.1 hxM g, fun hyM ↦ ?_⟩
  refine ⟨⟨g⁻¹ * y.1 * g, by simpa using hN.conj_mem y.1 y.2 g⁻¹⟩,
    by simpa using hM.conj_mem y.1 hyM g⁻¹, ?_⟩
  exact Subtype.ext (by dsimp [conjNormalEquiv]; group)

/-- Canonical conjugation action $G \to \mathrm{Aut}(N / (M \cap N))$ on the normal subquotient
`↥N ⧸ M.subgroupOf N` induced by $g \mapsto (\bar{x} \mapsto \overline{g x g^{-1}})$. -/
def quotientConjAut (M N : Subgroup G) [hM : M.Normal] [hN : N.Normal] :
    G →* MulAut (↥N ⧸ M.subgroupOf N) where
  toFun g := QuotientGroup.congr (M.subgroupOf N) (M.subgroupOf N)
    (conjNormalEquiv N g) (map_subgroupOf_conjNormalEquiv M N g)
  map_one' := MulEquiv.ext fun u ↦ QuotientGroup.induction_on u fun x ↦ by
    change QuotientGroup.mk (s := M.subgroupOf N) (conjNormalEquiv N 1 x) =
      QuotientGroup.mk (s := M.subgroupOf N) x
    congr 1
    exact Subtype.ext (by dsimp [conjNormalEquiv]; group)
  map_mul' g₁ g₂ := MulEquiv.ext fun u ↦ QuotientGroup.induction_on u fun x ↦ by
    change QuotientGroup.mk (s := M.subgroupOf N) (conjNormalEquiv N (g₁ * g₂) x) =
      QuotientGroup.mk (s := M.subgroupOf N) (conjNormalEquiv N g₁ (conjNormalEquiv N g₂ x))
    congr 1
    exact Subtype.ext (by dsimp [conjNormalEquiv]; group)

/-- `Subgroup.quotientConjAut` acts on cosets `(x : ↥N ⧸ M.subgroupOf N)` by ambient conjugation. -/
@[simp, grind =]
theorem quotientConjAut_mk (M N : Subgroup G) [hM : M.Normal] [hN : N.Normal] (g : G) (x : N) :
    quotientConjAut M N g (x : ↥N ⧸ M.subgroupOf N) =
      (⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩ : N) := by
  rfl

/-- `Subgroup.quotientConjAut` acts on `QuotientGroup.mk'` cosets by ambient conjugation. -/
@[grind =]
theorem quotientConjAut_apply_mk (M N : Subgroup G) [hM : M.Normal] [hN : N.Normal]
    (g : G) (x : N) :
    quotientConjAut M N g (QuotientGroup.mk' (M.subgroupOf N) x) =
      QuotientGroup.mk' (M.subgroupOf N) ⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩ := by
  rfl

/-- A subgroup $Q \le G$ *acts irreducibly* on the normal subquotient `↥N ⧸ M.subgroupOf N` if the
subquotient is nontrivial and admits no $Q$-conjugation-invariant subgroups other than $\bot$ and
$\top$. -/
def ActsIrreduciblyOnFactor (Q M N : Subgroup G) [M.Normal] [N.Normal] : Prop :=
  Nontrivial (↥N ⧸ M.subgroupOf N) ∧
    ∀ H : Subgroup (↥N ⧸ M.subgroupOf N),
      (∀ q ∈ Q, ∀ u ∈ H, quotientConjAut M N q u ∈ H) → H = ⊥ ∨ H = ⊤

/-- Explicit equational unfolding of `Subgroup.ActsIrreduciblyOnFactor`. -/
theorem actsIrreduciblyOnFactor_def (Q M N : Subgroup G) [M.Normal] [N.Normal] :
    Q.ActsIrreduciblyOnFactor M N =
      (Nontrivial (↥N ⧸ M.subgroupOf N) ∧
        ∀ H : Subgroup (↥N ⧸ M.subgroupOf N),
          (∀ q ∈ Q, ∀ u ∈ H, quotientConjAut M N q u ∈ H) → H = ⊥ ∨ H = ⊤) := by
  rfl

/-- Characterization of `Subgroup.ActsIrreduciblyOnFactor`. -/
@[simp, grind =]
theorem actsIrreduciblyOnFactor_iff {Q M N : Subgroup G} [M.Normal] [N.Normal] :
    Q.ActsIrreduciblyOnFactor M N ↔
      Nontrivial (↥N ⧸ M.subgroupOf N) ∧
        ∀ H : Subgroup (↥N ⧸ M.subgroupOf N),
          (∀ q ∈ Q, ∀ u ∈ H, quotientConjAut M N q u ∈ H) → H = ⊥ ∨ H = ⊤ := by
  rfl

/-- If $Q$ acts irreducibly on `↥N ⧸ M.subgroupOf N`, then `↥N ⧸ M.subgroupOf N` is nontrivial. -/
theorem ActsIrreduciblyOnFactor.nontrivial {Q M N : Subgroup G} [M.Normal] [N.Normal]
    (h : Q.ActsIrreduciblyOnFactor M N) :
    Nontrivial (↥N ⧸ M.subgroupOf N) := by
  exact h.1

/-- Any $Q$-invariant subgroup of an irreducible factor equals $\bot$ or $\top$. -/
theorem ActsIrreduciblyOnFactor.eq_bot_or_eq_top {Q M N : Subgroup G} [M.Normal] [N.Normal]
    (h : Q.ActsIrreduciblyOnFactor M N) {H : Subgroup (↥N ⧸ M.subgroupOf N)}
    (hH : ∀ q ∈ Q, ∀ u ∈ H, quotientConjAut M N q u ∈ H) :
    H = ⊥ ∨ H = ⊤ := by
  exact h.2 H hH

end QuotientConjAction

end Subgroup

namespace Group

section ChiefStepHelpers

private lemma normal_map_subtype_center {G : Type*} [Group G] (P : Subgroup G) [hP : P.Normal] :
    ((Subgroup.center P).map P.subtype).Normal := by
  refine ⟨fun z hz g ↦ ?_⟩
  rcases Subgroup.mem_map.mp hz with ⟨z₀, hz₀, rfl⟩
  refine Subgroup.mem_map.mpr ⟨⟨g * z₀.1 * g⁻¹, hP.conj_mem z₀.1 z₀.2 g⟩, ?_, rfl⟩
  rw [Subgroup.mem_center_iff] at hz₀ ⊢
  intro x
  have hy := congrArg Subtype.val (hz₀ ⟨g⁻¹ * x.1 * g, by simpa using hP.conj_mem x.1 x.2 g⁻¹⟩)
  simp only [Subgroup.coe_mul] at hy
  apply Subtype.ext
  calc x.1 * (g * z₀.1 * g⁻¹)
      = g * ((g⁻¹ * x.1 * g) * z₀.1) * g⁻¹ := by group
    _ = g * (z₀.1 * (g⁻¹ * x.1 * g)) * g⁻¹ := by rw [hy]
    _ = (g * z₀.1 * g⁻¹) * x.1 := by group

private lemma subquotient_mk_eq_iff {G : Type*} [Group G] (M A : Subgroup G) (x y : A) :
    (x : ↥A ⧸ M.subgroupOf A) = (y : ↥A ⧸ M.subgroupOf A) ↔
      (x.1 : G ⧸ M) = (y.1 : G ⧸ M) := by
  rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  rfl

private noncomputable def subquotientMapEquiv {G : Type*} [Group G] (M A : Subgroup G)
    [M.Normal] :
    (↥A ⧸ M.subgroupOf A) ≃* ↥(A.map (QuotientGroup.mk' M)) :=
  let φ : A →* ↥(A.map (QuotientGroup.mk' M)) :=
    ((QuotientGroup.mk' M).comp A.subtype).codRestrict (A.map (QuotientGroup.mk' M))
      fun x ↦ ⟨x.1, x.2, rfl⟩
  have hsurj : Function.Surjective φ := fun ⟨_, a, ha, ha_eq⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext ha_eq⟩
  have hker : M.subgroupOf A = φ.ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff x.1).symm
  QuotientGroup.liftEquiv (M.subgroupOf A) hsurj hker

private lemma subquotientMapEquiv_mk_coe {G : Type*} [Group G] (M A : Subgroup G) [M.Normal]
    (x : A) :
    ((subquotientMapEquiv M A (x : ↥A ⧸ M.subgroupOf A)) : G ⧸ M) =
      QuotientGroup.mk' M x.1 :=
  rfl

private lemma comm_quotient_of_isChiefStep_le_pgroup {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {P : Subgroup G} [hP_norm : P.Normal] (hexp : ∀ x ∈ P, x ^ p = 1)
    {M N : PaperLib.NormalSubgroup G} (hstep : PaperLib.NormalSubgroup.IsChiefStep M N)
    (hNP : N ≤ PaperLib.NormalSubgroup.ofSubgroup P) :
    ∀ n ∈ N.toSubgroup, ∀ x ∈ P,
      QuotientGroup.mk' M.toSubgroup x * QuotientGroup.mk' M.toSubgroup n =
        QuotientGroup.mk' M.toSubgroup n * QuotientGroup.mk' M.toSubgroup x := by
  have : Fact p.Prime := ⟨hp⟩
  let π := QuotientGroup.mk' M.toSubgroup
  let Nbar : Subgroup (G ⧸ M.toSubgroup) := N.toSubgroup.map π
  let Pbar : Subgroup (G ⧸ M.toSubgroup) := P.map π
  have _ : Pbar.Normal := hP_norm.map π (QuotientGroup.mk'_surjective M.toSubgroup)
  have hNbar_min : PaperLib.Subgroup.IsMinimalNormal Nbar :=
    (PaperLib.NormalSubgroup.isChiefStep_iff_isMinimalNormal_map hstep.le).mp hstep
  have _ : Nbar.Normal := hNbar_min.normal
  have hNbar_le : Nbar ≤ Pbar := Subgroup.map_mono hNP
  have hPbar_pgroup : IsPGroup p Pbar := fun ⟨_, g, hg, hg_eq⟩ ↦
    ⟨1, Subtype.ext (by dsimp; rw [← hg_eq, pow_one, ← map_pow, hexp g hg, map_one])⟩
  have _ : IsNilpotent Pbar := hPbar_pgroup.isNilpotent
  have hsub_ne_bot : Nbar.subgroupOf Pbar ≠ ⊥ := fun hbot ↦ hNbar_min.ne_bot <| by
    rw [eq_bot_iff]
    intro y hy
    have hmem : (⟨y, hNbar_le hy⟩ : Pbar) ∈ (⊥ : Subgroup Pbar) :=
      hbot ▸ Subgroup.mem_subgroupOf.mpr hy
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hmem))
  have hinf_ne : Nbar.subgroupOf Pbar ⊓ Subgroup.center Pbar ≠ ⊥ :=
    IsNilpotent.inf_center_ne_bot_of_normal hsub_ne_bot
  let Z : Subgroup (G ⧸ M.toSubgroup) := (Subgroup.center Pbar).map Pbar.subtype
  have hZ_norm : Z.Normal := normal_map_subtype_center Pbar
  have hNZ_ne : Nbar ⊓ Z ≠ ⊥ := fun hbot ↦ hinf_ne <| by
    rw [eq_bot_iff]
    intro u ⟨huN, huZ⟩
    have hmem : u.1 ∈ Nbar ⊓ Z :=
      ⟨Subgroup.mem_subgroupOf.mp huN, Subgroup.mem_map.mpr ⟨u, huZ, rfl⟩⟩
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ hmem)))
  have hNbar_le_Z : Nbar ≤ Z := inf_eq_left.mp <|
    (hNbar_min.eq_bot_or_eq_self (Subgroup.normal_inf_normal Nbar Z) inf_le_left).resolve_left
      hNZ_ne
  intro n hn x hx
  rcases Subgroup.mem_map.mp (hNbar_le_Z ⟨n, hn, rfl⟩) with ⟨z₀, hz₀, hz_eq⟩
  have hcomm := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz₀ ⟨π x, x, hx, rfl⟩)
  simp only [Subgroup.coe_mul] at hcomm
  change (z₀ : G ⧸ M.toSubgroup) = π n at hz_eq
  rwa [hz_eq] at hcomm

private lemma zmod_pow_card_pow {p : ℕ} [Fact p.Prime] (k : ℕ) (c : ZMod p) :
    c ^ (p ^ k) = c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private lemma finrank_eq_orderOf_of_quotient_field {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (hpq : p ≠ q) {K : Type*} [Field K] [Finite K] [Algebra (ZMod p) K]
    (ζ : K) (hζ_pow : ζ ^ q = 1) (hζ_ne : ζ ≠ 1)
    (hgen : ∀ x : K, ∃ f : Polynomial (ZMod p), Polynomial.aeval ζ f = x) :
    Module.finrank (ZMod p) K = orderOf (p : ZMod q) := by
  have hp : p.Prime := Fact.out
  have : Fact q.Prime := ⟨hq⟩
  let _ := Fintype.ofFinite K
  let d := Module.finrank (ZMod p) K
  have hcardK : Nat.card K = p ^ d := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card]
  have hd_pos : 0 < d := by
    by_contra hd0
    have h1lt : 1 < Nat.card K := Finite.one_lt_card
    rw [hcardK, Nat.eq_zero_of_not_pos hd0, pow_zero] at h1lt
    omega
  have hζ0 : ζ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow hq.ne_zero] at hζ_pow)
  let uζ : Kˣ := Units.mk0 ζ hζ0
  have huζ_ord : orderOf uζ = q := orderOf_eq_prime
    (Units.ext (by simp [uζ, hζ_pow])) (fun h1 ↦ hζ_ne (congrArg Units.val h1))
  have hq_dvd_sub : q ∣ p ^ d - 1 := by
    have hdvd : orderOf uζ ∣ Nat.card Kˣ := orderOf_dvd_natCard uζ
    rwa [huζ_ord, Nat.card_units, hcardK] at hdvd
  have hpd_ge1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.pos
  have hp_pow_d : (p : ZMod q) ^ d = 1 := by
    have hcast0 : ((p ^ d - 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (p ^ d - 1) q).mpr hq_dvd_sub
    rw [Nat.cast_sub hpd_ge1, Nat.cast_pow, Nat.cast_one] at hcast0
    exact sub_eq_zero.mp hcast0
  let b := orderOf (p : ZMod q)
  have hb_dvd_d : b ∣ d := orderOf_dvd_of_pow_eq_one hp_pow_d
  have hp_zmod_ne0 : (p : ZMod q) ≠ 0 := fun h0 ↦ by
    rcases (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p q).mp h0) with hq1 | hqp_eq
    · exact hq.ne_one hq1
    · exact hpq hqp_eq.symm
  let up : (ZMod q)ˣ := Units.mk0 (p : ZMod q) hp_zmod_ne0
  have hb_eq_up : b = orderOf up := @orderOf_units _ _ up
  have hb_pos : 0 < b := hb_eq_up ▸ orderOf_pos up
  have hpb_ge1 : 1 ≤ p ^ b := Nat.one_le_pow b p hp.pos
  have hq_dvd_pb : q ∣ p ^ b - 1 := by
    apply (ZMod.natCast_eq_zero_iff (p ^ b - 1) q).mp
    rw [Nat.cast_sub hpb_ge1, Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one, sub_self]
  obtain ⟨m, hm⟩ := hq_dvd_pb
  have hζ_pb : ζ ^ (p ^ b) = ζ := by
    have hsub1 : ζ ^ (p ^ b - 1) = 1 := by rw [hm, pow_mul, hζ_pow, one_pow]
    calc ζ ^ (p ^ b) = ζ ^ (p ^ b - 1 + 1) := by rw [Nat.sub_add_cancel hpb_ge1]
      _ = ζ ^ (p ^ b - 1) * ζ := by rw [pow_succ]
      _ = ζ := by rw [hsub1, one_mul]
  have _ : CharP K p := (RingHom.charP_iff_charP (algebraMap (ZMod p) K) p).mp (ZMod.charP p)
  have hall_fixed : ∀ x : K, x ^ (p ^ b) = x := by
    intro x
    obtain ⟨f, rfl⟩ := hgen x
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add]
      obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp
        (Polynomial.aeval ζ f₁) (Polynomial.aeval ζ f₂) b
      simp [hr, ih₁, ih₂]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, mul_pow, ← map_pow, zmod_pow_card_pow,
        pow_right_comm, hζ_pb]
  have h1lt_pb : 1 < p ^ b :=
    lt_of_lt_of_le (by simpa using hp.one_lt : 1 < p ^ 1) (Nat.pow_le_pow_right hp.pos hb_pos)
  classical
  let g : Polynomial K := Polynomial.X ^ (p ^ b) - Polynomial.X
  have hg_ne0 : g ≠ 0 := fun hg0 ↦ by
    have hc : g.coeff (p ^ b) = 0 := by rw [hg0, Polynomial.coeff_zero]
    have hne : (1 : ℕ) ≠ p ^ b := h1lt_pb.ne
    simp [g, Polynomial.coeff_X_pow, Polynomial.coeff_X, hne] at hc
  have hle_roots : Finset.univ.val ≤ g.roots := by
    rw [Multiset.le_iff_count]
    intro x
    rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x)]
    refine Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hg_ne0).mpr ?_)
    simp [g, Polynomial.IsRoot, hall_fixed x]
  have hcard_le : Fintype.card K ≤ p ^ b := by
    calc Fintype.card K = Finset.univ.val.card := rfl
      _ ≤ g.roots.card := Multiset.card_le_card hle_roots
      _ ≤ g.natDegree := Polynomial.card_roots' g
      _ ≤ max (Polynomial.X ^ (p ^ b) : Polynomial K).natDegree
            (Polynomial.X : Polynomial K).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ max (p ^ b) 1 := by
          gcongr
          · rw [Polynomial.natDegree_X_pow]
          · exact Polynomial.natDegree_X_le
      _ = p ^ b := max_eq_left h1lt_pb.le
  rw [← Nat.card_eq_fintype_card, hcardK] at hcard_le
  exact le_antisymm ((Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le)
    (Nat.le_of_dvd hd_pos hb_dvd_d)

private lemma card_eq_prime_pow_orderOf_of_zmod_module {V : Type*} [AddCommGroup V] [Finite V]
    [Nontrivial V] {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) [Module (ZMod p) V]
    (T : Module.End (ZMod p) V) (hTq : T ^ q = 1) (hfpf : ∀ v : V, T v = v → v = 0)
    (hirr : ∀ S : Submodule (ZMod p) V, (∀ v ∈ S, T v ∈ S) → S = ⊥ ∨ S = ⊤) :
    Nat.card V = p ^ orderOf (p : ZMod q) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let Φ : Polynomial (ZMod p) →ₗ[ZMod p] V :=
    { toFun := fun f ↦ (Polynomial.aeval T f) v₀
      map_add' := fun f₁ f₂ ↦ by simp [map_add]
      map_smul' := fun c f ↦ by simp [map_smul] }
  have hΦ_one : Φ 1 = v₀ := by simp [Φ]
  have hΦ_mul : ∀ g f : Polynomial (ZMod p), Φ (g * f) = (Polynomial.aeval T g) (Φ f) := by
    intro g f
    simp [Φ, map_mul]
  have hΦ_X_mul : ∀ f : Polynomial (ZMod p), Φ (Polynomial.X * f) = T (Φ f) := fun f ↦ by
    simpa using hΦ_mul Polynomial.X f
  have hrange_top : LinearMap.range Φ = ⊤ := by
    refine (hirr (LinearMap.range Φ) (fun _ ⟨f, hf⟩ ↦ ⟨Polynomial.X * f, hf ▸ hΦ_X_mul f⟩)
      |>.resolve_left) fun hbot ↦ hv₀ ?_
    have hv₀_mem : v₀ ∈ (⊥ : Submodule (ZMod p) V) := hbot ▸ ⟨1, hΦ_one⟩
    simpa using hv₀_mem
  have hΦ_surj : Function.Surjective Φ := LinearMap.range_eq_top.mp hrange_top
  let I : Ideal (Polynomial (ZMod p)) :=
    { carrier := {f | Φ f = 0}
      add_mem' := fun {a b} ha hb ↦ by change Φ (a + b) = 0; rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero Φ
      smul_mem' := fun g {f} hf ↦ by change Φ (g * f) = 0; rw [hΦ_mul, hf, map_zero] }
  have hmemI : ∀ f : Polynomial (ZMod p), f ∈ I ↔ Φ f = 0 := fun _ ↦ Iff.rfl
  have hI_max : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hv₀ (hΦ_one ▸ (hmemI 1).mp h1), fun J x hIJ hxI hxJ ↦ ?_⟩
    let S : Submodule (ZMod p) V := Submodule.map Φ (J.restrictScalars (ZMod p))
    have hS_inv : ∀ v ∈ S, T v ∈ S := fun _ ⟨g, hgJ, hg_eq⟩ ↦
      ⟨Polynomial.X * g, J.mul_mem_left Polynomial.X hgJ, hg_eq ▸ hΦ_X_mul g⟩
    have hS_ne_bot : S ≠ ⊥ := fun hbot ↦ hxI <| (hmemI x).mpr <| by
      have hx0 : Φ x ∈ (⊥ : Submodule (ZMod p) V) := hbot ▸ ⟨x, hxJ, rfl⟩
      simpa using hx0
    have hS_top : S = ⊤ := (hirr S hS_inv).resolve_left hS_ne_bot
    obtain ⟨g, hgJ, hg_eq⟩ : ∃ g ∈ J, Φ g = v₀ := by
      simpa [S] using (hS_top.symm ▸ Submodule.mem_top : v₀ ∈ S)
    have hsub_J : 1 - g ∈ J := hIJ ((hmemI (1 - g)).mpr (by rw [map_sub, hΦ_one, hg_eq, sub_self]))
    simpa using J.add_mem hsub_J hgJ
  let ψ : (Polynomial (ZMod p) ⧸ I) →ₗ[ZMod p] V :=
    { toFun := Quotient.lift (fun f ↦ Φ f) fun a b hab ↦ sub_eq_zero.mp (by
        rw [← map_sub]
        exact (hmemI (a - b)).mp ((Submodule.quotientRel_def I).mp hab))
      map_add' := fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦ map_add Φ a b
      map_smul' := fun c x ↦ Quotient.inductionOn' x fun a ↦ map_smul Φ c a }
  have hψ_inj : Function.Injective ψ := fun x y ↦
    Quotient.inductionOn₂' x y fun a b (hab : Φ a = Φ b) ↦
      Ideal.Quotient.eq.mpr ((hmemI (a - b)).mpr (by rw [map_sub, hab, sub_self]))
  let eKV : (Polynomial (ZMod p) ⧸ I) ≃ₗ[ZMod p] V :=
    LinearEquiv.ofBijective ψ ⟨hψ_inj, fun v ↦
      let ⟨f, hf⟩ := hΦ_surj v; ⟨Ideal.Quotient.mk I f, hf⟩⟩
  have hfinK : Finite (Polynomial (ZMod p) ⧸ I) := Finite.of_equiv V eKV.symm.toEquiv
  let ζ : Polynomial (ZMod p) ⧸ I := Ideal.Quotient.mk I Polynomial.X
  have hζ_pow : ζ ^ q = 1 := by
    rw [← sub_eq_zero]
    change Ideal.Quotient.mk I (Polynomial.X ^ q - 1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hmemI, map_sub, hΦ_one]
    change (Polynomial.aeval T (Polynomial.X ^ q)) v₀ - v₀ = 0
    rw [map_pow, Polynomial.aeval_X, hTq]
    exact sub_self v₀
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    have hmem : Polynomial.X - 1 ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [ζ] using sub_eq_zero.mpr h1)
    rw [hmemI, map_sub, hΦ_one] at hmem
    exact hv₀ (hfpf v₀ (sub_eq_zero.mp (by simpa [Φ] using hmem)))
  have hgen : ∀ x : Polynomial (ZMod p) ⧸ I,
      ∃ f : Polynomial (ZMod p), Polynomial.aeval ζ f = x := fun x ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have halg : Polynomial.aeval ζ = Ideal.Quotient.mkₐ (ZMod p) I :=
      Polynomial.algHom_ext (by simp [ζ])
    exact ⟨f, DFunLike.congr_fun halg f⟩
  have hfinrank : Module.finrank (ZMod p) (Polynomial (ZMod p) ⧸ I) = orderOf (p : ZMod q) :=
    @finrank_eq_orderOf_of_quotient_field p q ‹_› hq hpq (Polynomial (ZMod p) ⧸ I)
      (@Ideal.Quotient.field _ _ I hI_max) hfinK _ ζ hζ_pow hζ_ne hgen
  let _ := Fintype.ofFinite V
  let _ := @Fintype.ofFinite (Polynomial (ZMod p) ⧸ I) hfinK
  have hcardK : Nat.card (Polynomial (ZMod p) ⧸ I) =
      p ^ Module.finrank (ZMod p) (Polynomial (ZMod p) ⧸ I) := by
    let _ : Field (Polynomial (ZMod p) ⧸ I) := @Ideal.Quotient.field _ _ I hI_max
    rw [Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod p) (V := Polynomial (ZMod p) ⧸ I), ZMod.card]
  rw [← Nat.card_congr eKV.toEquiv, hcardK, hfinrank]

private lemma card_eq_prime_pow_orderOf_of_irreducible_cyclic_action
    {W : Type*} [CommGroup W] [Finite W] [Nontrivial W]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hexpW : ∀ u : W, u ^ p = 1) (α : MulAut W) (hα_pow : α ^ q = 1)
    (hfpf : ∀ u : W, α u = u → u = 1)
    (hirr : ∀ H : Subgroup W, (∀ k : ℤ, ∀ u ∈ H, (α ^ k) u ∈ H) → H = ⊥ ∨ H = ⊤) :
    Nat.card W = p ^ orderOf (p : ZMod q) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnsmul : ∀ v : Additive W, p • v = 0 := fun v ↦ by
    change Additive.ofMul ((Additive.toMul v) ^ p) = 0
    rw [hexpW, ofMul_one]
  suffices ∀ [Module (ZMod p) (Additive W)], Nat.card W = p ^ orderOf (p : ZMod q) from
    @this (AddCommGroup.zmodModule hnsmul)
  intro _
  let αAdd : Additive W →+ Additive W :=
    { toFun := fun v ↦ Additive.ofMul (α (Additive.toMul v))
      map_zero' := by simp
      map_add' := fun v₁ v₂ ↦ by simp [map_mul] }
  let T : Module.End (ZMod p) (Additive W) := αAdd.toZModLinearMap p
  have hT_pow : ∀ n : ℕ, ∀ v : Additive W,
      (T ^ n) v = Additive.ofMul ((α ^ n) (Additive.toMul v)) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro v
      rw [pow_succ', pow_succ']
      change T ((T ^ n) v) = _
      rw [ih v]
      rfl
  have hTq : T ^ q = 1 := LinearMap.ext fun v ↦ by
    rw [hT_pow q v, hα_pow]
    rfl
  have hfpfV : ∀ v : Additive W, T v = v → v = 0 := fun v hv ↦
    Additive.toMul.injective (hfpf (Additive.toMul v) (Additive.ofMul.injective hv))
  have hirrV : ∀ S : Submodule (ZMod p) (Additive W),
      (∀ v ∈ S, T v ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro S hS
    let H : Subgroup W := AddSubgroup.toSubgroup S.toAddSubgroup
    have hH_nat : ∀ n : ℕ, ∀ u ∈ H, (α ^ n) u ∈ H := by
      intro n
      induction n with
      | zero => intro u hu; simpa using hu
      | succ n ih => intro u hu; rw [pow_succ']; exact hS _ (ih u hu)
    have hq_pos : 0 < q := hq.pos
    have hH_int : ∀ k : ℤ, ∀ u ∈ H, (α ^ k) u ∈ H := fun k u hu ↦ by
      let r : ℕ := (k % (q : ℤ)).toNat
      have hr_eq : (r : ℤ) = k % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
      have hk : k = (q : ℤ) * (k / (q : ℤ)) + (r : ℤ) := by
        rw [hr_eq, Int.mul_ediv_add_emod]
      have hdiv : (α ^ k) u = (α ^ r) u := by
        conv_lhs => rw [hk, zpow_add, zpow_mul, zpow_natCast, hα_pow, one_zpow, one_mul,
          zpow_natCast]
      rw [hdiv]
      exact hH_nat r u hu
    rcases hirr H hH_int with hbot | htop
    · left
      rw [eq_bot_iff]
      intro v hv
      have hu : Additive.toMul v ∈ (⊥ : Subgroup W) := hbot ▸ hv
      have hv0 : v = 0 := Additive.toMul.injective (Subgroup.mem_bot.mp hu)
      simpa using hv0
    · right
      rw [eq_top_iff]
      intro v _
      have hu : Additive.toMul v ∈ H := htop.symm ▸ Subgroup.mem_top (Additive.toMul v)
      exact hu
  exact (Nat.card_congr Additive.ofMul).trans
    (card_eq_prime_pow_orderOf_of_zmod_module hq hpq T hTq hfpfV hirrV)

end ChiefStepHelpers

section ChiefStepStructure

/-- **Centrality of chief factors inside $P / M$**: in a finite group $G$ with normal subgroup
$P \trianglelefteq G$ of exponent dividing a prime $p$, every chief step $M \lessdot N$ in
`PaperLib.NormalSubgroup G` with $N \le P$ maps into the center of $P / M$. -/
theorem le_center_of_isChiefStep_of_pow_prime_eq_one
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {P : Subgroup G} [P.Normal] (hexp : ∀ x ∈ P, x ^ p = 1)
    {M N : PaperLib.NormalSubgroup G} (hstep : PaperLib.NormalSubgroup.IsChiefStep M N)
    (hNP : N ≤ PaperLib.NormalSubgroup.ofSubgroup P) :
    (N.toSubgroup.subgroupOf P).map (QuotientGroup.mk' (M.toSubgroup.subgroupOf P)) ≤
      Subgroup.center (↥P ⧸ M.toSubgroup.subgroupOf P) := by
  have hcomm := comm_quotient_of_isChiefStep_le_pgroup hp hexp hstep hNP
  rintro _ ⟨⟨n, hnP⟩, hnN, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro w
  refine QuotientGroup.induction_on w fun ⟨x, hxP⟩ ↦ ?_
  change QuotientGroup.mk (s := M.toSubgroup.subgroupOf P) ⟨x * n, P.mul_mem hxP hnP⟩ =
    QuotientGroup.mk (s := M.toSubgroup.subgroupOf P) ⟨n * x, P.mul_mem hnP hxP⟩
  rw [subquotient_mk_eq_iff]
  simpa [map_mul] using hcomm n (Subgroup.mem_subgroupOf.mp hnN) x hxP

/-- **Irreducibility of a complement action on chief factors**: in a finite group $G$ with normal
subgroup $P \trianglelefteq G$ of exponent dividing a prime $p$ and complement $Q \le G$
(`P.IsComplement' Q`), $Q$ acts irreducibly by conjugation on every chief factor $N / M$ below
$P$. -/
theorem actsIrreduciblyOnFactor_of_isChiefStep_of_isComplement'
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {P : Subgroup G} [P.Normal] {Q : Subgroup G} (hPQ : P.IsComplement' Q)
    (hexp : ∀ x ∈ P, x ^ p = 1) {M N : PaperLib.NormalSubgroup G}
    (hstep : PaperLib.NormalSubgroup.IsChiefStep M N)
    (hNP : N ≤ PaperLib.NormalSubgroup.ofSubgroup P) :
    Q.ActsIrreduciblyOnFactor M.toSubgroup N.toSubgroup := by
  have hcomm := comm_quotient_of_isChiefStep_le_pgroup hp hexp hstep hNP
  let π := QuotientGroup.mk' M.toSubgroup
  let Nbar : Subgroup (G ⧸ M.toSubgroup) := N.toSubgroup.map π
  have hNbar_min : PaperLib.Subgroup.IsMinimalNormal Nbar :=
    (PaperLib.NormalSubgroup.isChiefStep_iff_isMinimalNormal_map hstep.le).mp hstep
  have hnt : Nontrivial (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) := by
    obtain ⟨n, hnN, hnM⟩ :=
      IsConcreteLE.exists_of_lt (PaperLib.NormalSubgroup.toSubgroup_lt.mpr hstep.lt)
    refine ⟨(⟨n, hnN⟩ : N.toSubgroup), 1, fun h1 ↦ hnM ?_⟩
    exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h1)
  refine ⟨hnt, fun H hHQ ↦ ?_⟩
  let e := subquotientMapEquiv M.toSubgroup N.toSubgroup
  let K : Subgroup (G ⧸ M.toSubgroup) := (H.map e.toMonoidHom).map Nbar.subtype
  have hKN : K ≤ Nbar := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
  have hK_conj_P : ∀ p₀ ∈ P, ∀ k ∈ K, π p₀ * k * (π p₀)⁻¹ = k := by
    intro p₀ hp₀ k hk
    obtain ⟨n, hn, rfl⟩ := hKN hk
    calc π p₀ * π n * (π p₀)⁻¹ = (π n * π p₀) * (π p₀)⁻¹ := by rw [hcomm n hn p₀ hp₀]
      _ = π n := by group
  have hK_conj_Q : ∀ q₀ ∈ Q, ∀ k ∈ K, π q₀ * k * (π q₀)⁻¹ ∈ K := by
    rintro q₀ hq₀ _ ⟨_, ⟨u, huH, rfl⟩, rfl⟩
    refine ⟨e (Subgroup.quotientConjAut M.toSubgroup N.toSubgroup q₀ u),
      ⟨Subgroup.quotientConjAut M.toSubgroup N.toSubgroup q₀ u, hHQ q₀ hq₀ u huH, rfl⟩, ?_⟩
    refine QuotientGroup.induction_on u fun x ↦ ?_
    simp [e, subquotientMapEquiv_mk_coe, π, map_mul, map_inv]
  have hK_norm : K.Normal := by
    refine ⟨fun k hk gbar ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M.toSubgroup gbar
    obtain ⟨⟨p₀, q₀⟩, hpq_eq⟩ := hPQ.surjective g
    change π g * k * (π g)⁻¹ ∈ K
    rw [← hpq_eq]
    have hrew : π (p₀.1 * q₀.1) * k * (π (p₀.1 * q₀.1))⁻¹ =
        π p₀.1 * (π q₀.1 * k * (π q₀.1)⁻¹) * (π p₀.1)⁻¹ := by
      simp only [map_mul]
      group
    change π (p₀.1 * q₀.1) * k * (π (p₀.1 * q₀.1))⁻¹ ∈ K
    rw [hrew]
    have hqK : π q₀.1 * k * (π q₀.1)⁻¹ ∈ K := hK_conj_Q q₀.1 q₀.2 k hk
    rwa [hK_conj_P p₀.1 p₀.2 _ hqK]
  rcases hNbar_min.eq_bot_or_eq_self hK_norm hKN with hK_bot | hK_eq
  · left
    rw [eq_bot_iff]
    intro u huH
    have hmem : (e u : G ⧸ M.toSubgroup) ∈ K := ⟨e u, ⟨u, huH, rfl⟩, rfl⟩
    have he1 : e u = 1 := Subtype.ext (Subgroup.mem_bot.mp (hK_bot ▸ hmem))
    exact Subgroup.mem_bot.mpr (e.injective (he1.trans (map_one e).symm))
  · right
    rw [eq_top_iff]
    intro u _
    rcases (hK_eq ▸ (e u).2 : (e u : G ⧸ M.toSubgroup) ∈ K) with ⟨_, ⟨v, hvH, rfl⟩, hve⟩
    exact (e.injective (Subtype.ext hve)) ▸ hvH

/-- **Exact chief-factor order $p^b$**: in a finite group $G$ with normal subgroup
$P \trianglelefteq G$ of exponent dividing a prime $p$ and Frobenius complement $Q \le G$
(`P.IsComplement' Q`) of prime order $q$, every chief step $M \lessdot N$ below $P$ has chief
factor of order $p^b$, where $b = \mathrm{orderOf}(p : \mathrm{ZMod}\ q)$. -/
theorem card_chiefFactor_of_isChiefStep_of_isFrobeniusComplement_prime
    {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {P : Subgroup G} [P.Normal] {Q : Subgroup G} (hQ : TauCeti.IsFrobeniusComplement Q)
    (hPQ : P.IsComplement' Q) (hexp : ∀ x ∈ P, x ^ p = 1) (hcardQ : Nat.card Q = q)
    {M N : PaperLib.NormalSubgroup G} (hstep : PaperLib.NormalSubgroup.IsChiefStep M N)
    (hNP : N ≤ PaperLib.NormalSubgroup.ofSubgroup P) :
    Nat.card (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) =
      p ^ orderOf (p : ZMod q) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hG, _, _, hpq, _, _⟩ :=
    isCP1_of_isFrobeniusComplement_sylow_prime hp hq hQ hPQ hexp hcardQ
  have hcomm_quot := comm_quotient_of_isChiefStep_le_pgroup hp hexp hstep hNP
  have hirr := actsIrreduciblyOnFactor_of_isChiefStep_of_isComplement'
    hp hPQ hexp hstep hNP
  let W := ↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup
  have hntW : Nontrivial W := hirr.nontrivial
  have hcommW : ∀ a b : W, a * b = b * a := fun a b ↦
    QuotientGroup.induction_on a fun x ↦
      QuotientGroup.induction_on b fun y ↦ by
        change QuotientGroup.mk (s := M.toSubgroup.subgroupOf N.toSubgroup)
            ⟨x.1 * y.1, N.toSubgroup.mul_mem x.2 y.2⟩ =
          QuotientGroup.mk (s := M.toSubgroup.subgroupOf N.toSubgroup)
            ⟨y.1 * x.1, N.toSubgroup.mul_mem y.2 x.2⟩
        rw [subquotient_mk_eq_iff]
        simpa [map_mul] using (hcomm_quot x.1 x.2 y.1 (hNP y.2)).symm
  have hexpW : ∀ u : W, u ^ p = 1 := fun u ↦
    QuotientGroup.induction_on u fun x ↦ by
      rw [← QuotientGroup.mk_pow]
      have hxp : x ^ p = 1 := Subtype.ext (hexp x.1 (hNP x.2))
      rw [hxp, QuotientGroup.mk_one]
  have hntQ : Nontrivial Q := Q.bot_or_nontrivial.resolve_left hQ.ne_bot
  obtain ⟨y₀, hy₀_ne⟩ := exists_ne (1 : Q)
  have hy₀_ord : orderOf y₀ = q :=
    (Nat.dvd_prime hq).mp (hcardQ ▸ orderOf_dvd_natCard y₀) |>.resolve_left
      (orderOf_eq_one_iff.not.mpr hy₀_ne)
  have hy₀_ordG : orderOf (y₀ : G) = q := (Subgroup.orderOf_coe y₀).trans hy₀_ord
  have hy₀_notP : (y₀ : G) ∉ P := fun hyP ↦ hy₀_ne <| by
    have hinj : ((⟨y₀.1, hyP⟩, (1 : Q)) : P × Q) = (1, y₀) := hPQ.injective (by simp)
    exact (Prod.ext_iff.mp hinj).2.symm
  have hzp_eq_Q : Subgroup.zpowers (y₀ : G) = Q := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr y₀.2)
    rw [Nat.card_zpowers, hy₀_ordG, hcardQ]
  let α : MulAut W := Subgroup.quotientConjAut M.toSubgroup N.toSubgroup y₀.1
  have hα_pow : α ^ q = 1 := by
    change (Subgroup.quotientConjAut M.toSubgroup N.toSubgroup y₀.1) ^ q = 1
    rw [← map_pow, ← hy₀_ordG, pow_orderOf_eq_one, map_one]
  let π := QuotientGroup.mk' M.toSubgroup
  have hfpf : ∀ u : W, α u = u → u = 1 := by
    intro u hu
    by_contra hu_ne
    refine QuotientGroup.induction_on u (fun x hu_eq hu_ne' ↦ ?_) hu hu_ne
    have hx_notM : x.1 ∉ M.toSubgroup := fun hxM ↦
      hu_ne' ((QuotientGroup.eq_one_iff _).mpr hxM)
    have hπx_ne : π x.1 ≠ 1 := fun h1 ↦ hx_notM ((QuotientGroup.eq_one_iff _).mp h1)
    have hπx_pow : (π x.1) ^ p = 1 := by rw [← map_pow, hexp x.1 (hNP x.2), map_one]
    have hπx_ord : orderOf (π x.1) = p := orderOf_eq_prime hπx_pow hπx_ne
    have hy₀_notM : (y₀ : G) ∉ M.toSubgroup := fun hyM ↦ hy₀_notP (hNP (hstep.le hyM))
    have hπy_ne : π y₀.1 ≠ 1 := fun h1 ↦ hy₀_notM ((QuotientGroup.eq_one_iff _).mp h1)
    have hπy_pow : (π y₀.1) ^ q = 1 := by
      rw [← map_pow, ← hy₀_ordG, pow_orderOf_eq_one, map_one]
    have hπy_ord : orderOf (π y₀.1) = q := orderOf_eq_prime hπy_pow hπy_ne
    have hconj_eq : π (y₀.1 * x.1 * y₀.1⁻¹) = π x.1 :=
      (subquotient_mk_eq_iff M.toSubgroup N.toSubgroup _ x).mp hu_eq
    have hcomm_xy : Commute (π x.1) (π y₀.1) := by
      rw [Commute, SemiconjBy]
      have hmul : π y₀.1 * π x.1 * (π y₀.1)⁻¹ = π x.1 := by
        simpa [π, map_mul, map_inv, mul_assoc] using hconj_eq
      calc π x.1 * π y₀.1 = (π y₀.1 * π x.1 * (π y₀.1)⁻¹) * π y₀.1 := by rw [hmul]
        _ = π y₀.1 * π x.1 := by group
    exact (hG.quotient M.toSubgroup).not_commute_of_prime_orderOf_ne
      hp hq hpq hπx_ord hπy_ord hcomm_xy
  have hirr_cyc : ∀ H : Subgroup W, (∀ k : ℤ, ∀ u ∈ H, (α ^ k) u ∈ H) → H = ⊥ ∨ H = ⊤ := by
    intro H hH
    refine hirr.eq_bot_or_eq_top fun g hgQ u huH ↦ ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hzp_eq_Q ▸ hgQ)
    rw [map_zpow]
    exact hH k u huH
  let cgW : CommGroup W := { (inferInstance : Group W) with mul_comm := hcommW }
  exact @card_eq_prime_pow_orderOf_of_irreducible_cyclic_action W cgW inferInstance hntW
    p q hp hq hpq hexpW α hα_pow hfpf hirr_cyc

end ChiefStepStructure

section ChiefSeriesRefinement

private lemma relSeries_covBy_mono {α : Type*} [PartialOrder α]
    (t : RelSeries {(a, b) : α × α | a ⋖ b}) {i j : Fin (t.length + 1)} (hij : i ≤ j) :
    t i ≤ t j := by
  obtain ⟨iv, hi⟩ := i
  obtain ⟨jv, hj⟩ := j
  change iv ≤ jv at hij
  induction jv, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact (ih (Nat.lt_of_succ_lt hj)).trans (t.step ⟨m, by omega⟩).le

/-- **Refined chief series of a Frobenius $\mathrm{CP}_1$-group (`CompositionSeries` form)**:
if $G$ is a finite group with normal subgroup $P \trianglelefteq G$ of exponent dividing a prime $p$
and Frobenius complement $Q \le G$ (`P.IsComplement' Q`) of prime order $q$, then $G$ admits a
chief series $s$ of length $k + 1$ ($k \ge 1$) passing through $P$ at step $k$ such that every
chief factor $s_{j+1} / s_j$ below $P$ ($0 \le j < k$) is central in $P / s_j$, $Q$-irreducible,
and of order $p^{\mathrm{orderOf}(p : \mathrm{ZMod}\ q)}$. -/
theorem exists_isChiefSeries_of_isFrobeniusComplement_prime
    {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {P : Subgroup G} [P.Normal] {Q : Subgroup G} (hQ : TauCeti.IsFrobeniusComplement Q)
    (hPQ : P.IsComplement' Q) (hexp : ∀ x ∈ P, x ^ p = 1) (hcardQ : Nat.card Q = q) :
    ∃ (s : CompositionSeries (PaperLib.NormalSubgroup G)) (k : ℕ) (hk : 1 ≤ k)
      (hlen : s.length = k + 1),
      PaperLib.NormalSubgroup.IsChiefSeries s ∧
      s ⟨k, by omega⟩ = PaperLib.NormalSubgroup.ofSubgroup P ∧
      ∀ j : Fin k,
        let M := s ⟨j.1, by omega⟩
        let N := s ⟨j.1 + 1, by omega⟩
        (N.toSubgroup.subgroupOf P).map (QuotientGroup.mk' (M.toSubgroup.subgroupOf P)) ≤
          Subgroup.center (↥P ⧸ M.toSubgroup.subgroupOf P) ∧
        Q.ActsIrreduciblyOnFactor M.toSubgroup N.toSubgroup ∧
        Nat.card (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) =
          p ^ orderOf (p : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨_, _, _, _, hntP, _⟩ :=
    isCP1_of_isFrobeniusComplement_sylow_prime hp hq hQ hPQ hexp hcardQ
  have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ not_nontrivial_iff_subsingleton.mpr
    (hbot ▸ inferInstance) hntP
  have hbot_lt_P : (⊥ : PaperLib.NormalSubgroup G) < PaperLib.NormalSubgroup.ofSubgroup P :=
    bot_lt_iff_ne_bot.mpr fun h ↦ hP_ne_bot (congrArg PaperLib.NormalSubgroup.toSubgroup h)
  have hcard_quot : Nat.card (G ⧸ P) = q := by
    have hmulG : Nat.card G = Nat.card (G ⧸ P) * Nat.card P :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup P
    have hmulPQ : Nat.card P * Nat.card Q = Nat.card G :=
      Nat.card_prod P Q ▸ Nat.card_congr (Equiv.ofBijective _ hPQ)
    have hPpos : 0 < Nat.card P := Nat.card_pos
    rw [hcardQ] at hmulPQ
    nlinarith
  have hcov_top :
      PaperLib.NormalSubgroup.ofSubgroup P ⋖ (⊤ : PaperLib.NormalSubgroup G) := by
    rw [covBy_top_iff, PaperLib.NormalSubgroup.isCoatom_iff_isSimpleGroup_quotient]
    exact isSimpleGroup_of_prime_card hcard_quot
  let sP : LTSeries (PaperLib.NormalSubgroup G) :=
    { length := 1
      toFun := ![⊥, PaperLib.NormalSubgroup.ofSubgroup P]
      step := fun i ↦ by fin_cases i; exact hbot_lt_P }
  obtain ⟨t, emb, hemb_eq, hemb0, hemb_last⟩ := sP.exists_relSeries_covBy
  have ht_head : t.head = ⊥ := by
    have h0 := congr_fun hemb_eq 0
    simpa [Function.comp, RelSeries.head, hemb0, sP] using h0
  have ht_last : t.last = PaperLib.NormalSubgroup.ofSubgroup P := by
    have h1 := congr_fun hemb_eq (.last 1)
    dsimp only [Function.comp_apply] at h1
    rw [hemb_last] at h1
    exact h1
  have hk_ge1 : 1 ≤ t.length := by
    by_contra hk0
    have hlen0 : t.length = 0 := by omega
    have h0last : (0 : Fin (t.length + 1)) = Fin.last t.length := Fin.ext (by simp [hlen0])
    have heq : t.head = t.last := congrArg t h0last
    rw [ht_head, ht_last] at heq
    exact hbot_lt_P.ne heq
  let s : CompositionSeries (PaperLib.NormalSubgroup G) := t.snoc ⊤ (ht_last ▸ hcov_top)
  have hslen : s.length = t.length + 1 := rfl
  refine ⟨s, t.length, hk_ge1, hslen, ⟨by simp [s, ht_head], by simp [s]⟩, ?_, ?_⟩
  · change t.snoc ⊤ (ht_last ▸ hcov_top) (Fin.castSucc (Fin.last t.length)) =
      PaperLib.NormalSubgroup.ofSubgroup P
    rw [RelSeries.snoc_castSucc]
    exact ht_last
  · intro j
    have hj_lt : j.1 < t.length := j.2
    have hstep_j : PaperLib.NormalSubgroup.IsChiefStep
        (s ⟨j.1, by omega⟩) (s ⟨j.1 + 1, by omega⟩) :=
      s.step ⟨j.1, by omega⟩
    have hs_N : s ⟨j.1 + 1, by omega⟩ = t ⟨j.1 + 1, by omega⟩ :=
      RelSeries.snoc_castSucc t ⊤ _ ⟨j.1 + 1, by omega⟩
    have hNP : s ⟨j.1 + 1, by omega⟩ ≤ PaperLib.NormalSubgroup.ofSubgroup P := by
      rw [hs_N, ← ht_last]
      exact relSeries_covBy_mono t (Fin.le_last _)
    exact ⟨le_center_of_isChiefStep_of_pow_prime_eq_one hp hexp hstep_j hNP,
      actsIrreduciblyOnFactor_of_isChiefStep_of_isComplement'
        hp hPQ hexp hstep_j hNP,
      card_chiefFactor_of_isChiefStep_of_isFrobeniusComplement_prime
        hp hq hQ hPQ hexp hcardQ hstep_j hNP⟩

/-- **Refined chief series of a Frobenius $\mathrm{CP}_1$-group (decreasing chain form)**:
there exist $k \ge 1$ and a decreasing normal chain
$G = G_0 > P = G_1 > \dots > G_k > G_{k+1} = \bot$ of chief steps such that for every
$1 \le i \le k$, $G_i / G_{i+1}$ is central in $P / G_{i+1}$, $Q$ acts irreducibly on
$G_i / G_{i+1}$, and $|G_i / G_{i+1}| = p^{\mathrm{orderOf}(p : \mathrm{ZMod}\ q)}$. -/
theorem exists_chiefSeries_chain_of_isFrobeniusComplement_prime
    {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {P : Subgroup G} [P.Normal] {Q : Subgroup G} (hQ : TauCeti.IsFrobeniusComplement Q)
    (hPQ : P.IsComplement' Q) (hexp : ∀ x ∈ P, x ^ p = 1) (hcardQ : Nat.card Q = q) :
    ∃ (k : ℕ) (hk : 1 ≤ k) (chain : Fin (k + 2) → PaperLib.NormalSubgroup G),
      chain 0 = ⊤ ∧
      chain ⟨1, by omega⟩ = PaperLib.NormalSubgroup.ofSubgroup P ∧
      chain ⟨k + 1, by omega⟩ = ⊥ ∧
      (∀ j : Fin (k + 1),
        PaperLib.NormalSubgroup.IsChiefStep (chain j.succ) (chain j.castSucc)) ∧
      ∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k),
        let Gi := (chain ⟨i, by omega⟩).toSubgroup
        let Gi1 := (chain ⟨i + 1, by omega⟩).toSubgroup
        (Gi.subgroupOf P).map (QuotientGroup.mk' (Gi1.subgroupOf P)) ≤
          Subgroup.center (↥P ⧸ Gi1.subgroupOf P) ∧
        Q.ActsIrreduciblyOnFactor Gi1 Gi ∧
        Nat.card (↥Gi ⧸ Gi1.subgroupOf Gi) = p ^ orderOf (p : ZMod q) := by
  obtain ⟨s, k, hk, hlen, ⟨hhead, hlast⟩, hsP, hsteps⟩ :=
    exists_isChiefSeries_of_isFrobeniusComplement_prime hp hq hQ hPQ hexp hcardQ
  let chain : Fin (k + 2) → PaperLib.NormalSubgroup G := fun m ↦ s ⟨k + 1 - m.1, by omega⟩
  have hchain_eq : ∀ (m : Fin (k + 2)) (r : Fin (s.length + 1)),
      k + 1 - m.1 = r.1 → chain m = s r := fun m r hmr ↦ congrArg s (Fin.ext hmr)
  refine ⟨k, hk, chain, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hchain_eq 0 (Fin.last s.length) (by simp [hlen])]
    exact hlast
  · rw [hchain_eq _ ⟨k, by omega⟩ (by simp)]
    exact hsP
  · rw [hchain_eq ⟨k + 1, by omega⟩ 0 (by simp)]
    exact hhead
  · intro j
    let r : Fin s.length := ⟨k - j.1, by omega⟩
    rw [hchain_eq j.succ r.castSucc (by dsimp [r]; omega),
      hchain_eq j.castSucc r.succ (by dsimp [r]; omega)]
    exact s.step r
  · intro i hi1 hik
    let StepProp (M N : PaperLib.NormalSubgroup G) : Prop :=
      (N.toSubgroup.subgroupOf P).map (QuotientGroup.mk' (M.toSubgroup.subgroupOf P)) ≤
        Subgroup.center (↥P ⧸ M.toSubgroup.subgroupOf P) ∧
      Q.ActsIrreduciblyOnFactor M.toSubgroup N.toSubgroup ∧
      Nat.card (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) =
        p ^ orderOf (p : ZMod q)
    let j : Fin k := ⟨k - i, by omega⟩
    change StepProp (chain ⟨i + 1, by omega⟩) (chain ⟨i, by omega⟩)
    rw [hchain_eq ⟨i + 1, by omega⟩ ⟨j.1, by omega⟩ (by dsimp [j]; omega),
      hchain_eq ⟨i, by omega⟩ ⟨j.1 + 1, by omega⟩ (by dsimp [j]; omega)]
    exact hsteps j

end ChiefSeriesRefinement

section Witnesses

/-- Concrete positive witness on $\mathrm{Sym}(3)$ ($p = 3, q = 2$): the stabilizer
$Q = \mathrm{Stab}_{\mathrm{Sym}(3)}(0)$ of order $2$ acts irreducibly on the chief factor
$A_3 / \bot$, whose cardinality equals $3^{\mathrm{orderOf}(3 : \mathrm{ZMod}\ 2)} = 3$. -/
theorem actsIrreduciblyOnFactor_stabilizer_perm_fin_three :
    let P : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
    let Q : Subgroup (Equiv.Perm (Fin 3)) :=
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
    Q.ActsIrreduciblyOnFactor ⊥ P ∧
      Nat.card (↥P ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 3))).subgroupOf P) = 3 ∧
      3 ^ orderOf (3 : ZMod 2) = 3 := by
  dsimp only
  obtain ⟨hFrob, hPQ, hcardP, hcardQ, _, _⟩ := isFrobeniusComplement_stabilizer_perm_fin_three
  have hexpP : ∀ x ∈ alternatingGroup (Fin 3), x ^ 3 = 1 := by
    intro x hx
    let y : alternatingGroup (Fin 3) := ⟨x, hx⟩
    have hpow : y ^ 3 = 1 := by
      calc y ^ 3 = y ^ Nat.card (alternatingGroup (Fin 3)) := by rw [hcardP]
        _ = 1 := pow_card_eq_one'
    exact congrArg Subtype.val hpow
  have hstep : PaperLib.NormalSubgroup.IsChiefStep
      (⊥ : PaperLib.NormalSubgroup (Equiv.Perm (Fin 3)))
      (PaperLib.NormalSubgroup.ofSubgroup (alternatingGroup (Fin 3))) :=
    PaperLib.NormalSubgroup.isChiefStep_bot_alternatingGroup_fin_three
  have hirr := actsIrreduciblyOnFactor_of_isChiefStep_of_isComplement'
    Nat.prime_three hPQ hexpP hstep le_rfl
  have hcard := card_chiefFactor_of_isChiefStep_of_isFrobeniusComplement_prime
    Nat.prime_three Nat.prime_two hFrob hPQ hexpP hcardQ hstep le_rfl
  have hord1 : orderOf (3 : ZMod 2) = 1 := by
    have h3eq1 : (3 : ZMod 2) = 1 := rfl
    rw [h3eq1, orderOf_one]
  have hpow3 : 3 ^ orderOf (3 : ZMod 2) = 3 := by rw [hord1, pow_one]
  exact ⟨hirr, hcard.trans hpow3, hpow3⟩

/-- Negative witness on $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$: a non-minimal normal
factor $\top / \bot$ fails `Subgroup.ActsIrreduciblyOnFactor` under the trivial subgroup action,
since its unique subgroup of order $2$ is invariant and neither $\bot$ nor $\top$. -/
theorem not_actsIrreduciblyOnFactor_bot_multiplicative_zmod_four :
    ¬ (⊥ : Subgroup (Multiplicative (ZMod 4))).ActsIrreduciblyOnFactor ⊥ ⊤ := by
  intro hirr
  let G := Multiplicative (ZMod 4)
  let B : Subgroup (↥(⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf ⊤) :=
    Subgroup.zpowers (QuotientGroup.mk ⟨Multiplicative.ofAdd (2 : ZMod 4), Subgroup.mem_top _⟩)
  have hinv : ∀ q ∈ (⊥ : Subgroup G), ∀ u ∈ B,
      Subgroup.quotientConjAut (⊥ : Subgroup G) ⊤ q u ∈ B := by
    intro q hq u hu
    rw [Subgroup.mem_bot.mp hq, map_one, MulAut.one_apply]
    exact hu
  rcases hirr.eq_bot_or_eq_top hinv with hbot | htop
  · have hmem : QuotientGroup.mk (s := (⊥ : Subgroup G).subgroupOf ⊤)
        ⟨Multiplicative.ofAdd (2 : ZMod 4), Subgroup.mem_top _⟩ ∈ B :=
      Subgroup.mem_zpowers _
    have h1 := (QuotientGroup.eq_one_iff _).mp (Subgroup.mem_bot.mp (hbot ▸ hmem))
    have h2 : (2 : ZMod 4) = 0 :=
      Multiplicative.ofAdd.injective (Subgroup.mem_bot.mp (Subgroup.mem_subgroupOf.mp h1))
    revert h2
    decide
  · have hmem : QuotientGroup.mk (s := (⊥ : Subgroup G).subgroupOf ⊤)
        ⟨Multiplicative.ofAdd (1 : ZMod 4), Subgroup.mem_top _⟩ ∈ B :=
      htop.symm ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [← QuotientGroup.mk_zpow] at hk
    have hrel := (subquotient_mk_eq_iff (⊥ : Subgroup G) ⊤ _ _).mp hk
    have heq : (Multiplicative.ofAdd (2 : ZMod 4)) ^ k = Multiplicative.ofAdd (1 : ZMod 4) := by
      have hdiv := (QuotientGroup.eq_one_iff _).mp (div_eq_one.mpr hrel)
      exact div_eq_one.mp (Subgroup.mem_bot.mp hdiv)
    have hmod : k * (2 : ZMod 4) = 1 := by
      simpa [zsmul_eq_mul] using Multiplicative.toAdd.congr_arg heq
    have hval : ((k * 2 : ZMod 4)).val = (1 : ZMod 4).val := congrArg ZMod.val hmod
    rw [ZMod.val_mul] at hval
    change ((k : ZMod 4).val * 2) % 4 = 1 at hval
    omega

end Witnesses

end Group
