module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic

import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.GroupTheory.Solvable

/-!
# Characteristic Abelian Series, Involution Parity, and Elementary Abelian Factors

Under standard Lean axioms, structural foundations for
`PaperLib.GroupTheory.FiniteSimpleGroup.OddOrderCorollaries`:

- `Group.HasCharAbelianSeries` and `Group.isSolvable_iff_hasCharAbelianSeries`: a group is solvable
  if and only if it admits a finite ascending series of characteristic subgroups from $\bot$ to
  $\top$ with commutative successive quotients.
- `Group.even_natCard_iff_exists_involution`: a finite group has even order if and only if it
  contains an involution $g \ne 1$ with $g \cdot g = 1$.
- `Group.isMulCommutative_of_natCard_le_five`, `Group.IsNonabelianSimple.six_le_natCard`,
  `Group.IsNonabelianSimple.four_le_natCard`, and `Group.IsNonabelianSimple.sixty_le_natCard`:
  every finite nonabelian simple group has order $\ge 60$ unconditionally in Lean with standard
  axioms via Sylow
  theory and element counting.
- `Group.exists_mulEquiv_fin_zmod_of_pow_eq_one`,
  `Subgroup.exists_elementaryAbelian_of_isMinimalNormal_of_isSolvable`,
  `PaperLib.NormalSubgroup.IsChiefStep.exists_elementaryAbelian_of_isSolvable`, and
  `Group.odd_natCard_abelianization_of_odd_natCard`: elementary abelian $p$-group structure of
  minimal normal subgroups and chief factors of finite solvable groups.

## Main declarations

- `Group.HasCharAbelianSeries`, `Group.hasCharAbelianSeries_def`,
  `Group.hasCharAbelianSeries_iff`, `Group.HasCharAbelianSeries.of_mulEquiv`,
  `MulEquiv.hasCharAbelianSeries_iff`, `Group.isSolvable_iff_hasCharAbelianSeries`.
- `Group.even_natCard_iff_exists_involution`, `Group.isMulCommutative_of_natCard_le_five`,
  `Group.IsNonabelianSimple.six_le_natCard`, `Group.IsNonabelianSimple.four_le_natCard`,
  `Group.IsNonabelianSimple.sixty_le_natCard`.
- `Group.exists_mulEquiv_fin_zmod_of_pow_eq_one`,
  `Subgroup.exists_elementaryAbelian_of_isMinimalNormal_of_isSolvable`,
  `PaperLib.NormalSubgroup.IsChiefStep.exists_elementaryAbelian_of_isSolvable`,
  `Group.odd_natCard_abelianization_of_odd_natCard`.
-/

@[expose] public section

open scoped commutatorElement Pointwise IsMulCommutative

universe u

/-! ### 1. Characteristic abelian series, involution parity, and elementary abelian factors -/

section StandardAxiomsFoundations

/-- A group $G$ *admits a characteristic abelian series* if there exists a finite ascending chain
$\bot = G_0 \le G_1 \le \dots \le G_n = \top$ of characteristic subgroups of $G$ whose successive
quotients $G_{i+1} / G_i$ are commutative. -/
def Group.HasCharAbelianSeries (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (S : Fin (n + 1) → Subgroup G) (hS : ∀ i : Fin (n + 1), (S i).Characteristic),
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧ Monotone S ∧
      ∀ i : Fin n,
        have := hS i.castSucc
        IsMulCommutative (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))

/-- Definitional equality unfolding `Group.HasCharAbelianSeries`. -/
theorem Group.hasCharAbelianSeries_def (G : Type*) [Group G] :
    Group.HasCharAbelianSeries G =
      ∃ (n : ℕ) (S : Fin (n + 1) → Subgroup G) (hS : ∀ i : Fin (n + 1), (S i).Characteristic),
        S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧ Monotone S ∧
          ∀ i : Fin n,
            have := hS i.castSucc
            IsMulCommutative (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) := rfl

/-- Characterization of `Group.HasCharAbelianSeries G` as the existence of an ascending series
of characteristic subgroups with commutative successive quotients. -/
@[grind =]
theorem Group.hasCharAbelianSeries_iff {G : Type*} [Group G] :
    Group.HasCharAbelianSeries G ↔
      ∃ (n : ℕ) (S : Fin (n + 1) → Subgroup G) (hS : ∀ i : Fin (n + 1), (S i).Characteristic),
        S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧ Monotone S ∧
          ∀ i : Fin n,
            have := hS i.castSucc
            IsMulCommutative (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) := Iff.rfl

/-- Group isomorphisms preserve `Group.HasCharAbelianSeries`. -/
theorem Group.HasCharAbelianSeries.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h : Group.HasCharAbelianSeries G₁) (e : G₁ ≃* G₂) : Group.HasCharAbelianSeries G₂ := by
  obtain ⟨n, S, hchar, h0, hlast, hmono, hab⟩ := h
  let S' : Fin (n + 1) → Subgroup G₂ := fun i ↦ (S i).map e.toMonoidHom
  have hchar' : ∀ i : Fin (n + 1), (S' i).Characteristic := fun i ↦
    Subgroup.characteristic_iff_comap_le.mpr fun φ y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp hy
      let ψ : MulAut G₁ := (e.trans φ.symm).trans e.symm
      have hmem : ψ x ∈ S i := by
        have := Subgroup.characteristic_iff_map_eq.mp (hchar i) ψ
        rw [← this]
        exact Subgroup.mem_map_of_mem _ hx
      refine Subgroup.mem_map.mpr ⟨ψ x, hmem, ?_⟩
      change e (e.symm (φ.symm (e x))) = y
      rw [e.apply_symm_apply]
      exact (congrArg φ.symm hxy).trans (φ.symm_apply_apply y)
  refine ⟨n, S', hchar', by simp [S', h0],
    by rw [show S' (Fin.last n) = (S (Fin.last n)).map e.toMonoidHom from rfl, hlast,
        Subgroup.map_top_of_surjective _ e.surjective],
    fun i j hij ↦ Subgroup.map_mono (hmono hij), fun i ↦ ?_⟩
  have := hchar i.castSucc
  have := hchar' i.castSucc
  let eSub : ↥(S i.succ) ≃* ↥(S' i.succ) := e.subgroupMap (S i.succ)
  have hmap_sub : ((S i.castSucc).subgroupOf (S i.succ)).map eSub.toMonoidHom =
      (S' i.castSucc).subgroupOf (S' i.succ) := by
    ext ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · obtain ⟨⟨z, _⟩, hz, hzx⟩ := Subgroup.mem_map.mp hmem
      exact Subgroup.mem_subgroupOf.mpr ⟨z, hz, congrArg Subtype.val hzx⟩
    · obtain ⟨z, hz, hzx⟩ := Subgroup.mem_subgroupOf.mp hmem
      exact Subgroup.mem_map.mpr ⟨⟨x, hx⟩, e.injective hzx ▸ hz, rfl⟩
  let eQ := QuotientGroup.congr ((S i.castSucc).subgroupOf (S i.succ))
    ((S' i.castSucc).subgroupOf (S' i.succ)) eSub hmap_sub
  have := hab i
  exact .of_comm fun a b ↦ eQ.symm.injective (by rw [map_mul, map_mul, mul_comm'])

/-- Two isomorphic groups simultaneously admit characteristic abelian series. -/
theorem MulEquiv.hasCharAbelianSeries_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.HasCharAbelianSeries G₁ ↔ Group.HasCharAbelianSeries G₂ :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- A group $G$ is solvable if and only if $G$ admits a characteristic abelian series. -/
theorem Group.isSolvable_iff_hasCharAbelianSeries (G : Type*) [Group G] :
    Group.IsSolvable G ↔ Group.HasCharAbelianSeries G := by
  refine ⟨fun hSolv ↦ ?_, fun ⟨n, S, hchar, h0, hlast, _, hab⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (Group.isSolvable_def G).mp hSolv
    let S : Fin (n + 1) → Subgroup G := fun i ↦ Subgroup.derivedSeries G (n - i.1)
    have hchar : ∀ i : Fin (n + 1), (S i).Characteristic :=
      fun i ↦ Subgroup.derivedSeries_characteristic G (n - i.1)
    refine ⟨n, S, hchar, by simp [S, hn], by simp [S],
      fun i j hij ↦ Subgroup.derivedSeries_antitone G (Nat.sub_le_sub_left hij n), fun i ↦ ?_⟩
    have := hchar i.castSucc
    have hsub : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
    refine .of_comm fun q₁ q₂ ↦ ?_
    induction q₁ using QuotientGroup.induction_on with | H x =>
    induction q₂ using QuotientGroup.induction_on with | H y =>
    rw [← commutatorElement_eq_one_iff_mul_comm]
    refine (QuotientGroup.eq_one_iff ⁅x, y⁆).mpr ?_
    change ⁅(x : G), (y : G)⁆ ∈ Subgroup.derivedSeries G (n - i.1)
    rw [hsub, Subgroup.derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator x.2 y.2
  · suffices hstep : ∀ k : ℕ, (hk : k ≤ n) → Subgroup.derivedSeries G k ≤ S ⟨n - k, by omega⟩ by
      refine (Group.isSolvable_def G).mpr ⟨n, le_bot_iff.mp ?_⟩
      simpa only [Nat.sub_self, Fin.mk_zero, h0] using hstep n le_rfl
    intro k hk
    induction k with
    | zero =>
      have hfin : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (Nat.sub_zero n)
      rw [Subgroup.derivedSeries_zero, hfin, hlast]
    | succ k ih =>
      let idx : Fin n := ⟨n - (k + 1), by omega⟩
      have hsucc : idx.succ = ⟨n - k, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
      have ihk : Subgroup.derivedSeries G k ≤ S idx.succ := hsucc ▸ ih (Nat.le_of_succ_le hk)
      have := hchar idx.castSucc
      have hquot := hab idx
      rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
      intro g₁ hg₁ g₂ hg₂
      let qMap := QuotientGroup.mk' ((S idx.castSucc).subgroupOf (S idx.succ))
      have hq : qMap ⁅(⟨g₁, ihk hg₁⟩ : ↥(S idx.succ)), ⟨g₂, ihk hg₂⟩⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact hquot.is_comm.comm _ _
      exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hq)

/-- **Involution parity criterion**: a finite group $G$ has even cardinality if and only if it
contains an involution ($g \ne 1$ with $g \cdot g = 1$). -/
theorem Group.even_natCard_iff_exists_involution (G : Type*) [Group G] [Finite G] :
    Even (Nat.card G) ↔ ∃ g : G, g ≠ 1 ∧ g * g = 1 := by
  refine ⟨fun hEven ↦ ?_, fun ⟨g, hg1, hgg⟩ ↦ ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (even_iff_two_dvd.mp hEven)
    refine ⟨g, fun h1 ↦ by simp [h1] at hg, ?_⟩
    simpa [pow_two, hg] using pow_orderOf_eq_one g
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hord : orderOf g = 2 := orderOf_eq_prime (by simpa [pow_two] using hgg) hg1
    exact even_iff_two_dvd.mpr (hord ▸ orderOf_dvd_natCard g)

/-- Every finite group of cardinality at most $5$ is commutative. -/
theorem Group.isMulCommutative_of_natCard_le_five {G : Type*} [Group G] [Finite G]
    (hle : Nat.card G ≤ 5) : IsMulCommutative G := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  interval_cases hcard : Nat.card G
  · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact .of_comm fun _ _ ↦ Subsingleton.elim _ _
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := isCyclic_of_prime_card hcard
    exact IsCyclic.isMulCommutative
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have := isCyclic_of_prime_card hcard
    exact IsCyclic.isMulCommutative
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by simpa using hcard)
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have := isCyclic_of_prime_card hcard
    exact IsCyclic.isMulCommutative

/-- Unconditionally under standard Lean axioms, every finite nonabelian simple group has
cardinality at least
$6$. -/
theorem Group.IsNonabelianSimple.six_le_natCard (T : Type*) [Group T] [Finite T]
    [Group.IsNonabelianSimple T] : 6 ≤ Nat.card T := by
  by_contra hlt
  exact Group.IsNonabelianSimple.not_isMulCommutative (G := T)
    (Group.isMulCommutative_of_natCard_le_five (G := T) (by omega))

/-- Unconditionally under standard Lean axioms, every finite nonabelian simple group has
cardinality at least
$4$. -/
theorem Group.IsNonabelianSimple.four_le_natCard (T : Type*) [Group T] [Finite T]
    [Group.IsNonabelianSimple T] : 4 ≤ Nat.card T :=
  (by omega : 4 ≤ 6).trans (Group.IsNonabelianSimple.six_le_natCard T)

private lemma nat_factorization_eq_of_mul_coprime {p a m : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ m) (hm0 : m ≠ 0) : (p ^ a * m).factorization p = a := by
  rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hm0, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

private lemma sylow_not_subsingleton_of_isNonabelianSimple {T : Type*} [Group T] [Finite T]
    [Group.IsNonabelianSimple T] {p : ℕ} [Fact p.Prime] (hp : p ∣ Nat.card T)
    (hnp : ¬ IsPGroup p T) : 1 < Nat.card (Sylow p T) := by
  have hpos : 0 < Nat.card (Sylow p T) := Nat.card_pos
  by_contra hle
  have h1 : Nat.card (Sylow p T) = 1 := by omega
  have : Subsingleton (Sylow p T) := (Nat.card_eq_one_iff_unique.mp h1).1
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p T))
  have hnorm : (P : Subgroup T).Normal := P.normal_of_subsingleton
  rcases Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup T) with hbot | htop
  · have hPcard := P.card_eq_multiplicity
    rw [hbot, Subgroup.card_bot] at hPcard
    have hfac : 0 < (Nat.card T).factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization (Fact.out : p.Prime) Nat.card_pos.ne').mp hp
    have : 1 < p ^ (Nat.card T).factorization p :=
      one_lt_pow₀ (Fact.out : p.Prime).one_lt hfac.ne'
    omega
  · exact hnp (P.isPGroup.of_equiv ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv))

private lemma dvd_factorial_card_sylow_of_isNonabelianSimple {T : Type*} [Group T] [Finite T]
    [Group.IsNonabelianSimple T] {p : ℕ} [Fact p.Prime] (hp : p ∣ Nat.card T)
    (hnp : ¬ IsPGroup p T) :
    Nat.card T ∣ (Nat.card (Sylow p T)).factorial := by
  classical
  let φ : T →* Equiv.Perm (Sylow p T) := MulAction.toPermHom T (Sylow p T)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    have hgt := sylow_not_subsingleton_of_isNonabelianSimple (T := T) hp hnp
    obtain ⟨P, Q, hPQ⟩ := Finite.one_lt_card_iff_nontrivial.mp hgt
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq T P Q
    have hg : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    have hfix : g • P = P := Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hg) P
    exact hPQ hfix.symm
  have hker_bot : φ.ker = ⊥ := (Subgroup.Normal.eq_bot_or_eq_top φ.ker).resolve_right hker_ne_top
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  let _ : Fintype (Sylow p T) := Fintype.ofFinite _
  have hdvd : Nat.card T ∣ Nat.card (Equiv.Perm (Sylow p T)) := by
    rw [Nat.card_congr (Equiv.ofInjective φ hinj)]
    exact Subgroup.card_subgroup_dvd_card φ.range
  simpa only [Nat.card_eq_fintype_card, Fintype.card_perm] using hdvd

private lemma card_sylow_dvd_div_of_card_eq {T : Type*} [Group T] [Finite T]
    {p a m : ℕ} [Fact p.Prime] (P : Sylow p T) (hndvd : ¬ p ∣ m) (hm0 : m ≠ 0)
    (hcard : Nat.card T = p ^ a * m) :
    Nat.card (Sylow p T) ∣ m := by
  have hfac : (Nat.card T).factorization p = a :=
    hcard ▸ nat_factorization_eq_of_mul_coprime (Fact.out : p.Prime) hndvd hm0
  have hP : Nat.card ↥(P : Subgroup T) = p ^ a := by rw [P.card_eq_multiplicity, hfac]
  have hidx : (P : Subgroup T).index = m := by
    have hmul := (P : Subgroup T).card_mul_index
    rw [hP, hcard] at hmul
    exact mul_left_cancel₀ (pow_ne_zero a (Fact.out : p.Prime).ne_zero) hmul
  simpa [hidx] using P.card_dvd_index

private lemma card_union_prime_sylow_ge {T : Type*} [Group T] [Finite T]
    {p : ℕ} [Fact p.Prime] (hPcard : ∀ P : Sylow p T, Nat.card ↥(P : Subgroup T) = p) :
    Nat.card (Sylow p T) * (p - 1) ≤ Nat.card {x : T // orderOf x = p} := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype (Sylow p T) := Fintype.ofFinite _
  let f : Sylow p T → Finset T := fun P ↦
    Finset.univ.filter fun x ↦ x ∈ (P : Subgroup T) ∧ x ≠ 1
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow p T)) f := by
    intro P _ Q _ hPQ
    change Disjoint (f P) (f Q)
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxQ
    have hle : Subgroup.zpowers x ≤ (P : Subgroup T) ⊓ (Q : Subgroup T) :=
      le_inf (Subgroup.zpowers_le.mpr hxP.1) (Subgroup.zpowers_le.mpr hxQ.1)
    have hord_dvd : orderOf x ∣ p := by
      have h1 : orderOf (⟨x, hxP.1⟩ : ↥(P : Subgroup T)) ∣ Nat.card ↥(P : Subgroup T) :=
        orderOf_dvd_natCard _
      rw [hPcard P, ← orderOf_submonoid (⟨x, hxP.1⟩ : ↥(P : Subgroup T))] at h1; exact h1
    have hord_eq : orderOf x = p :=
      ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hord_dvd).resolve_left
        (fun h1 ↦ hxP.2 (orderOf_eq_one_iff.mp h1))
    have hzp_card : Nat.card ↥(Subgroup.zpowers x) = p := by
      rw [Nat.card_zpowers, hord_eq]
    have hPQ_eq : (P : Subgroup T) = (Q : Subgroup T) := by
      have hP_eq : Subgroup.zpowers x = (P : Subgroup T) :=
        Subgroup.eq_of_le_of_card_ge (hle.trans inf_le_left) (by rw [hzp_card, hPcard P])
      have hQ_eq : Subgroup.zpowers x = (Q : Subgroup T) :=
        Subgroup.eq_of_le_of_card_ge (hle.trans inf_le_right) (by rw [hzp_card, hPcard Q])
      exact hP_eq.symm.trans hQ_eq
    exact hPQ (Sylow.ext hPQ_eq)
  have hf_card : ∀ P : Sylow p T, (f P).card = p - 1 := fun P ↦ by
    have hset : f P = (Finset.univ.filter fun x : T ↦ x ∈ (P : Subgroup T)).erase 1 := by
      ext x; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
    rw [hset, Finset.card_erase_of_mem (by simp),
      show (Finset.univ.filter fun x : T ↦ x ∈ (P : Subgroup T)).card = p by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hPcard P]
  have hsub :
      (Finset.univ.biUnion f).card ≤ (Finset.univ.filter fun x : T ↦ orderOf x = p).card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨P, _, hxP⟩ := Finset.mem_biUnion.mp hx
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hxP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : orderOf (⟨x, hxP.1⟩ : ↥(P : Subgroup T)) ∣ Nat.card ↥(P : Subgroup T) :=
      orderOf_dvd_natCard _
    rw [hPcard P, ← orderOf_submonoid (⟨x, hxP.1⟩ : ↥(P : Subgroup T))] at h1
    exact ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ h1).resolve_left
      (fun h ↦ hxP.2 (orderOf_eq_one_iff.mp h))
  rw [Finset.card_biUnion hdisj] at hsub
  simp only [hf_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsub
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hsub

private lemma not_natCard_eq_thirty_of_isNonabelianSimple {T : Type*} [Group T] [Finite T]
    [Group.IsNonabelianSimple T] (hcard : Nat.card T = 30) : False := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hnot3 : ¬ IsPGroup 3 T := fun h ↦
    Group.IsNonabelianSimple.not_isSolvable (T := T) (by have := h.isNilpotent; infer_instance)
  have hnot5 : ¬ IsPGroup 5 T := fun h ↦
    Group.IsNonabelianSimple.not_isSolvable (T := T) (by have := h.isNilpotent; infer_instance)
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 T))
  obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 T))
  have hf3 : (Nat.card T).factorization 3 = 1 :=
    (show Nat.card T = 3 ^ 1 * 10 by omega) ▸
      nat_factorization_eq_of_mul_coprime Nat.prime_three (by decide) (by decide)
  have hf5 : (Nat.card T).factorization 5 = 1 :=
    (show Nat.card T = 5 ^ 1 * 6 by omega) ▸
      nat_factorization_eq_of_mul_coprime Nat.prime_five (by decide) (by decide)
  have hdvd3 : Nat.card (Sylow 3 T) ∣ 10 :=
    card_sylow_dvd_div_of_card_eq P3 (a := 1) (by decide) (by decide) (by omega)
  have hdvd5 : Nat.card (Sylow 5 T) ∣ 6 :=
    card_sylow_dvd_div_of_card_eq P5 (a := 1) (by decide) (by decide) (by omega)
  have hgt3 : 1 < Nat.card (Sylow 3 T) :=
    sylow_not_subsingleton_of_isNonabelianSimple (p := 3) (by omega) hnot3
  have hgt5 : 1 < Nat.card (Sylow 5 T) :=
    sylow_not_subsingleton_of_isNonabelianSimple (p := 5) (by omega) hnot5
  have hmod3 : Nat.card (Sylow 3 T) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 T
  have hmod5 : Nat.card (Sylow 5 T) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 T
  have hle3 : Nat.card (Sylow 3 T) ≤ 10 := Nat.le_of_dvd (by decide) hdvd3
  have hle5 : Nat.card (Sylow 5 T) ≤ 6 := Nat.le_of_dvd (by decide) hdvd5
  have h3eq : Nat.card (Sylow 3 T) = 10 := by
    interval_cases h : Nat.card (Sylow 3 T) <;> simp_all [Nat.ModEq]
  have h5eq : Nat.card (Sylow 5 T) = 6 := by
    interval_cases h : Nat.card (Sylow 5 T) <;> simp_all [Nat.ModEq]
  have hc3 := card_union_prime_sylow_ge (T := T) (p := 3) fun P ↦ by
    rw [P.card_eq_multiplicity, hf3, pow_one]
  have hc5 := card_union_prime_sylow_ge (T := T) (p := 5) fun P ↦ by
    rw [P.card_eq_multiplicity, hf5, pow_one]
  rw [h3eq] at hc3; rw [h5eq] at hc5
  let S3 := Finset.univ.filter fun x : T ↦ orderOf x = 3
  let S5 := Finset.univ.filter fun x : T ↦ orderOf x = 5
  have hdisj : Disjoint S3 S5 := Finset.disjoint_left.mpr fun x hx3 hx5 ↦ by
    simp only [S3, S5, Finset.mem_filter, Finset.mem_univ, true_and] at hx3 hx5; omega
  have hle_all : (S3 ∪ S5).card ≤ Fintype.card T := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj] at hle_all
  have hs3 : 20 ≤ S3.card := by
    simpa [S3, Nat.card_eq_fintype_card, Fintype.card_subtype] using hc3
  have hs5 : 24 ≤ S5.card := by
    simpa [S5, Nat.card_eq_fintype_card, Fintype.card_subtype] using hc5
  rw [← Nat.card_eq_fintype_card, hcard] at hle_all; omega

private lemma not_natCard_eq_fiftySix_of_isNonabelianSimple {T : Type*} [Group T] [Finite T]
    [Group.IsNonabelianSimple T] (hcard : Nat.card T = 56) : False := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot7 : ¬ IsPGroup 7 T := fun h ↦
    Group.IsNonabelianSimple.not_isSolvable (T := T) (by have := h.isNilpotent; infer_instance)
  have hnot2 : ¬ IsPGroup 2 T := fun h ↦
    Group.IsNonabelianSimple.not_isSolvable (T := T) (by have := h.isNilpotent; infer_instance)
  obtain ⟨P7⟩ := (inferInstance : Nonempty (Sylow 7 T))
  obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 T))
  have hf7 : (Nat.card T).factorization 7 = 1 :=
    (show Nat.card T = 7 ^ 1 * 8 by omega) ▸
      nat_factorization_eq_of_mul_coprime (by decide) (by decide) (by decide)
  have hf2 : (Nat.card T).factorization 2 = 3 :=
    (show Nat.card T = 2 ^ 3 * 7 by omega) ▸
      nat_factorization_eq_of_mul_coprime Nat.prime_two (by decide) (by decide)
  have hdvd7 : Nat.card (Sylow 7 T) ∣ 8 :=
    card_sylow_dvd_div_of_card_eq P7 (a := 1) (by decide) (by decide) (by omega)
  have hgt7 : 1 < Nat.card (Sylow 7 T) :=
    sylow_not_subsingleton_of_isNonabelianSimple (p := 7) (by omega) hnot7
  have hmod7 : Nat.card (Sylow 7 T) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 T
  have hle7 : Nat.card (Sylow 7 T) ≤ 8 := Nat.le_of_dvd (by decide) hdvd7
  have h7eq : Nat.card (Sylow 7 T) = 8 := by
    interval_cases h : Nat.card (Sylow 7 T) <;> simp_all [Nat.ModEq]
  have hc7 := card_union_prime_sylow_ge (T := T) (p := 7) fun P ↦ by
    rw [P.card_eq_multiplicity, hf7, pow_one]
  rw [h7eq] at hc7
  have hgt2 : 1 < Nat.card (Sylow 2 T) :=
    sylow_not_subsingleton_of_isNonabelianSimple (p := 2) (by omega) hnot2
  have : Nontrivial (Sylow 2 T) := Finite.one_lt_card_iff_nontrivial.mp hgt2
  obtain ⟨Q2, hQ2_ne⟩ := exists_ne P2
  have hQ2_not_sub : ¬ (Q2 : Subgroup T) ≤ (P2 : Subgroup T) := fun hle ↦ hQ2_ne <| Sylow.ext <|
    Subgroup.eq_of_le_of_card_ge hle <| by
      rw [P2.card_eq_multiplicity, Q2.card_eq_multiplicity]
  obtain ⟨y, hyQ2, hyP2⟩ := IsConcreteLE.not_le_iff_exists.mp hQ2_not_sub
  let S7 := Finset.univ.filter fun x : T ↦ orderOf x = 7
  let SP2 := Finset.univ.filter fun x : T ↦ x ∈ (P2 : Subgroup T)
  have hdisj : Disjoint S7 (insert y SP2) := Finset.disjoint_left.mpr fun x hx7 hx2 ↦ by
    simp only [S7, Finset.mem_filter, Finset.mem_univ, true_and] at hx7
    have h2 : orderOf x ∣ 8 := by
      rcases Finset.mem_insert.mp hx2 with hxy | hxP2
      · rw [hxy]
        have h1 := orderOf_dvd_natCard (⟨y, hyQ2⟩ : ↥(Q2 : Subgroup T))
        rw [Q2.card_eq_multiplicity, hf2, ← orderOf_submonoid (⟨y, hyQ2⟩ : ↥(Q2 : Subgroup T))]
          at h1
        exact h1
      · simp only [SP2, Finset.mem_filter, Finset.mem_univ, true_and] at hxP2
        have h1 := orderOf_dvd_natCard (⟨x, hxP2⟩ : ↥(P2 : Subgroup T))
        rw [P2.card_eq_multiplicity, hf2, ← orderOf_submonoid (⟨x, hxP2⟩ : ↥(P2 : Subgroup T))]
          at h1
        exact h1
    rw [hx7] at h2; exact absurd h2 (by decide)
  have hle_all : (S7 ∪ insert y SP2).card ≤ Fintype.card T := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_insert_of_notMem (by simp [SP2, hyP2])] at hle_all
  have hs7 : 48 ≤ S7.card := by
    simpa [S7, Nat.card_eq_fintype_card, Fintype.card_subtype] using hc7
  have hsp2 : SP2.card = 8 := by
    rw [show SP2.card = Nat.card ↥(P2 : Subgroup T) by
      simp [SP2, Nat.card_eq_fintype_card, Fintype.card_subtype], P2.card_eq_multiplicity, hf2]
    decide
  rw [← Nat.card_eq_fintype_card, hcard, hsp2] at hle_all; omega

private lemma not_isNonabelianSimple_of_sylow_exclusion {T : Type*} [Group T] [Finite T]
    [Group.IsNonabelianSimple T] {p a n m : ℕ} [Fact p.Prime] (hcard : Nat.card T = n)
    (hp_dvd : p ∣ n) (hndvd : ¬ p ∣ m) (hm_pos : 0 < m) (hmul : n = p ^ a * m)
    (hno : ∀ d : ℕ, 1 < d → d ≤ m → d ∣ m → d % p = 1 → ¬ n ∣ d.factorial) : False := by
  have hnotP : ¬ IsPGroup p T := fun h ↦
    Group.IsNonabelianSimple.not_isSolvable (T := T) (by have := h.isNilpotent; infer_instance)
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p T))
  have hdvd_m : Nat.card (Sylow p T) ∣ m :=
    card_sylow_dvd_div_of_card_eq P (a := a) hndvd hm_pos.ne' (hcard.trans hmul)
  have hgt1 : 1 < Nat.card (Sylow p T) :=
    sylow_not_subsingleton_of_isNonabelianSimple (p := p) (hcard ▸ hp_dvd) hnotP
  have hle_m : Nat.card (Sylow p T) ≤ m := Nat.le_of_dvd hm_pos hdvd_m
  have hmod : Nat.card (Sylow p T) % p = 1 := by
    have h := card_sylow_modEq_one p T
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at h
  have hfac_dvd : n ∣ (Nat.card (Sylow p T)).factorial :=
    hcard ▸ dvd_factorial_card_sylow_of_isNonabelianSimple (p := p) (hcard ▸ hp_dvd) hnotP
  exact hno (Nat.card (Sylow p T)) hgt1 hle_m hdvd_m hmod hfac_dvd

/-- Unconditionally under standard Lean axioms, every finite nonabelian simple group has
cardinality at least
$60$ (sharp at $|A_5| = 60$). -/
theorem Group.IsNonabelianSimple.sixty_le_natCard (T : Type*) [Group T] [Finite T]
    [Group.IsNonabelianSimple T] : 60 ≤ Nat.card T := by
  by_contra hlt
  have hnsolv : ¬ Group.IsSolvable T := Group.IsNonabelianSimple.not_isSolvable
  have heven : 2 ∣ Nat.card T := by
    by_contra hndvd
    exact hnsolv (Group.isSolvable_of_not_two_dvd_natCard_lt_sixty hndvd (by omega))
  have h6 : 6 ≤ Nat.card T := Group.IsNonabelianSimple.six_le_natCard T
  have hlt' : Nat.card T < 60 := by omega
  have h_pq : ∀ {p q : ℕ}, p.Prime → q.Prime → Nat.card T = p * q → False :=
    fun hp hq h ↦ hnsolv (Group.isSolvable_of_natCard_eq_prime_mul_prime hp hq h)
  have h_p2q : ∀ {p q : ℕ}, p.Prime → q.Prime → Nat.card T = p ^ 2 * q → False :=
    fun hp hq h ↦ hnsolv (Group.isSolvable_of_natCard_eq_prime_sq_mul_prime hp hq h)
  have h_pk : ∀ {p k : ℕ}, p.Prime → Nat.card T = p ^ k → False :=
    fun hp h ↦ hnsolv (Group.isSolvable_of_natCard_eq_prime_pow hp h)
  interval_cases hcard : Nat.card T
  · exact h_pq Nat.prime_two Nat.prime_three rfl
  · exact absurd (by decide : ¬ 2 ∣ 7) (by omega)
  · exact h_pk (k := 3) Nat.prime_two rfl
  · exact absurd (by decide : ¬ 2 ∣ 9) (by omega)
  · exact h_pq Nat.prime_two Nat.prime_five rfl
  · exact absurd (by decide : ¬ 2 ∣ 11) (by omega)
  · exact h_p2q Nat.prime_two Nat.prime_three rfl
  · exact absurd (by decide : ¬ 2 ∣ 13) (by omega)
  · exact h_pq Nat.prime_two (by decide : Nat.Prime 7) rfl
  · exact absurd (by decide : ¬ 2 ∣ 15) (by omega)
  · exact h_pk (k := 4) Nat.prime_two rfl
  · exact absurd (by decide : ¬ 2 ∣ 17) (by omega)
  · exact h_p2q Nat.prime_three Nat.prime_two rfl
  · exact absurd (by decide : ¬ 2 ∣ 19) (by omega)
  · exact h_p2q Nat.prime_two Nat.prime_five rfl
  · exact absurd (by decide : ¬ 2 ∣ 21) (by omega)
  · exact h_pq Nat.prime_two (by decide : Nat.Prime 11) rfl
  · exact absurd (by decide : ¬ 2 ∣ 23) (by omega)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact not_isNonabelianSimple_of_sylow_exclusion (T := T) (p := 2) (a := 3) (m := 3) hcard
      (by decide) (by decide) (by decide) (by decide)
      (fun d hd1 hdm _ _ ↦ by interval_cases d <;> decide)
  · exact absurd (by decide : ¬ 2 ∣ 25) (by omega)
  · exact h_pq Nat.prime_two (by decide : Nat.Prime 13) rfl
  · exact absurd (by decide : ¬ 2 ∣ 27) (by omega)
  · exact h_p2q Nat.prime_two (by decide : Nat.Prime 7) rfl
  · exact absurd (by decide : ¬ 2 ∣ 29) (by omega)
  · exact not_natCard_eq_thirty_of_isNonabelianSimple hcard
  · exact absurd (by decide : ¬ 2 ∣ 31) (by omega)
  · exact h_pk (k := 5) Nat.prime_two rfl
  · exact absurd (by decide : ¬ 2 ∣ 33) (by omega)
  · exact h_pq Nat.prime_two (by decide : Nat.Prime 17) rfl
  · exact absurd (by decide : ¬ 2 ∣ 35) (by omega)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact not_isNonabelianSimple_of_sylow_exclusion (T := T) (p := 3) (a := 2) (m := 4) hcard
      (by decide) (by decide) (by decide) (by decide)
      (fun d hd1 hdm _ _ ↦ by interval_cases d <;> decide)
  · exact absurd (by decide : ¬ 2 ∣ 37) (by omega)
  · exact h_pq Nat.prime_two (by decide : Nat.Prime 19) rfl
  · exact absurd (by decide : ¬ 2 ∣ 39) (by omega)
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact not_isNonabelianSimple_of_sylow_exclusion (T := T) (p := 5) (a := 1) (m := 8) hcard
      (by decide) (by decide) (by decide) (by decide)
      (fun d hd1 hdm h1 h2 ↦ by interval_cases d <;> simp_all)
  · exact absurd (by decide : ¬ 2 ∣ 41) (by omega)
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact not_isNonabelianSimple_of_sylow_exclusion (T := T) (p := 7) (a := 1) (m := 6) hcard
      (by decide) (by decide) (by decide) (by decide)
      (fun d hd1 hdm h1 h2 ↦ by interval_cases d <;> simp_all)
  · exact absurd (by decide : ¬ 2 ∣ 43) (by omega)
  · exact h_p2q Nat.prime_two (by decide : Nat.Prime 11) rfl
  · exact absurd (by decide : ¬ 2 ∣ 45) (by omega)
  · exact h_pq Nat.prime_two (by decide : Nat.Prime 23) rfl
  · exact absurd (by decide : ¬ 2 ∣ 47) (by omega)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact not_isNonabelianSimple_of_sylow_exclusion (T := T) (p := 2) (a := 4) (m := 3) hcard
      (by decide) (by decide) (by decide) (by decide)
      (fun d hd1 hdm _ _ ↦ by interval_cases d <;> decide)
  · exact absurd (by decide : ¬ 2 ∣ 49) (by omega)
  · exact h_p2q Nat.prime_five Nat.prime_two rfl
  · exact absurd (by decide : ¬ 2 ∣ 51) (by omega)
  · exact h_p2q Nat.prime_two (by decide : Nat.Prime 13) rfl
  · exact absurd (by decide : ¬ 2 ∣ 53) (by omega)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact not_isNonabelianSimple_of_sylow_exclusion (T := T) (p := 3) (a := 3) (m := 2) hcard
      (by decide) (by decide) (by decide) (by decide)
      (fun d hd1 hdm _ _ ↦ by interval_cases d; decide)
  · exact absurd (by decide : ¬ 2 ∣ 55) (by omega)
  · exact not_natCard_eq_fiftySix_of_isNonabelianSimple hcard
  · exact absurd (by decide : ¬ 2 ∣ 57) (by omega)
  · exact h_pq Nat.prime_two (by decide : Nat.Prime 29) rfl
  · exact absurd (by decide : ¬ 2 ∣ 59) (by omega)

/-- Every finite commutative group $M$ of prime exponent $p$ ($x^p = 1$ for all $x \in M$) is
isomorphic to $(\mathbb{Z}/p\mathbb{Z})^d$ (`Fin d → Multiplicative (ZMod p)`) with
$|M| = p^d$. -/
theorem Group.exists_mulEquiv_fin_zmod_of_pow_eq_one {M : Type*} [Group M] [Finite M]
    [hcomm : IsMulCommutative M] {p : ℕ} (hp : p.Prime) (hexp : ∀ x : M, x ^ p = 1) :
    ∃ d : ℕ, Nat.card M = p ^ d ∧ Nonempty (M ≃* (Fin d → Multiplicative (ZMod p))) := by
  classical
  let _ : CommGroup M := { (inferInstance : Group M) with mul_comm := hcomm.is_comm.comm }
  have : Fact p.Prime := ⟨hp⟩
  let mod : Module (ZMod p) (Additive M) :=
    AddCommGroup.zmodModule fun x ↦ Additive.toMul.injective <| by
      rw [toMul_nsmul, toMul_zero, hexp]
  let b := @Module.Basis.ofVectorSpace (ZMod p) (Additive M) _ _ mod
  let idx := @Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive M) _ _ mod
  have hFinIdx : Finite ↑idx := Subtype.finite
  let d := Nat.card ↑idx
  let eIdx : ↑idx ≃ Fin d := Finite.equivFin ↑idx
  let eAdd : Additive M ≃+ (↑idx → ZMod p) :=
    (@Module.Basis.equivFun ↑idx (ZMod p) (Additive M) _ _ mod hFinIdx b).toAddEquiv
  let eMul : M ≃* (Fin d → Multiplicative (ZMod p)) :=
    { toFun := fun m i ↦ Multiplicative.ofAdd (eAdd (Additive.ofMul m) (eIdx.symm i))
      invFun := fun f ↦ Additive.toMul (eAdd.symm fun j ↦ Multiplicative.toAdd (f (eIdx j)))
      left_inv := fun m ↦ by
        simp only [Equiv.symm_apply_apply, toAdd_ofAdd, AddEquiv.symm_apply_apply, toMul_ofMul]
      right_inv := fun f ↦ by
        ext i
        simp only [ofMul_toMul, AddEquiv.apply_symm_apply, Equiv.apply_symm_apply, ofAdd_toAdd]
      map_mul' := fun m₁ m₂ ↦ by
        ext i
        simp only [ofMul_mul, map_add, Pi.add_apply, ofAdd_add, Pi.mul_apply] }
  refine ⟨d, ?_, ⟨eMul⟩⟩
  rw [Nat.card_congr eMul.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_multiplicative, ZMod.card]

/-- Every minimal normal subgroup $N$ of a finite solvable group $G$ is isomorphic to an
elementary abelian $p$-group `Fin d → Multiplicative (ZMod p)` for a prime $p$ and $d \ge 1$, with
$|N| = p^d$. -/
theorem Subgroup.exists_elementaryAbelian_of_isMinimalNormal_of_isSolvable
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    ∃ p d : ℕ, p.Prime ∧ 1 ≤ d ∧ Nat.card ↥N = p ^ d ∧
      Nonempty (↥N ≃* (Fin d → Multiplicative (ZMod p))) := by
  obtain ⟨hcomm, p, hp, _, hexp⟩ := hN.exists_prime_isPGroup_exponent_of_isSolvable
  obtain ⟨d, hcard, heqv⟩ := Group.exists_mulEquiv_fin_zmod_of_pow_eq_one hp
    fun x : ↥N ↦ Subtype.ext (hexp x.1 x.2)
  have hgt1 : 1 < Nat.card ↥N := N.one_lt_card_iff_ne_bot.mpr hN.ne_bot
  have hd : 1 ≤ d := by
    by_contra hd0
    obtain rfl : d = 0 := by omega
    rw [pow_zero] at hcard
    omega
  exact ⟨p, d, hp, hd, hcard, heqv⟩

private noncomputable def quotientSubgroupOfEquivMapQuotient {G : Type*} [Group G]
    (M N : Subgroup G) [M.Normal] :
    (↥N ⧸ M.subgroupOf N) ≃* ↥(N.map (QuotientGroup.mk' M)) := by
  let φ : ↥N →* G ⧸ M := (QuotientGroup.mk' M).comp N.subtype
  have hker : φ.ker = M.subgroupOf N := by
    ext x
    simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hran : φ.range = N.map (QuotientGroup.mk' M) := by
    ext q
    simp only [φ, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.mem_map, Subtype.exists, exists_prop]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hran))

/-- In a finite solvable group $G$, the chief factor $N / M$ of any chief step
`PaperLib.NormalSubgroup.IsChiefStep M N` is isomorphic to an elementary abelian $p$-group
`Fin d → Multiplicative (ZMod p)` for a prime $p$ and $d \ge 1$, with $|N / M| = p^d$. -/
theorem PaperLib.NormalSubgroup.IsChiefStep.exists_elementaryAbelian_of_isSolvable
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {M N : PaperLib.NormalSubgroup G}
    (h : PaperLib.NormalSubgroup.IsChiefStep M N) :
    ∃ p d : ℕ, p.Prime ∧ 1 ≤ d ∧
      Nat.card (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) = p ^ d ∧
      Nonempty ((↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) ≃*
        (Fin d → Multiplicative (ZMod p))) := by
  have hmin :
      PaperLib.Subgroup.IsMinimalNormal (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)) :=
    (PaperLib.NormalSubgroup.isChiefStep_iff_isMinimalNormal_map h.le).mp h
  obtain ⟨p, d, hp, hd, hcard, ⟨e⟩⟩ :=
    Subgroup.exists_elementaryAbelian_of_isMinimalNormal_of_isSolvable hmin
  let eQ := quotientSubgroupOfEquivMapQuotient M.toSubgroup N.toSubgroup
  exact ⟨p, d, hp, hd, (Nat.card_congr eQ.toEquiv).trans hcard, ⟨eQ.trans e⟩⟩

/-- Every finite group of odd cardinality has an abelianization of odd cardinality. -/
theorem Group.odd_natCard_abelianization_of_odd_natCard {G : Type*} [Group G]
    (hodd : Odd (Nat.card G)) : Odd (Nat.card (Group.Abelianization G)) :=
  hodd.of_dvd_nat ⟨Nat.card ↥(commutator G),
    Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator G)⟩

end StandardAxiomsFoundations
