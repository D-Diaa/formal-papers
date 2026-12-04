module

public import PaperLib.GroupTheory.Finite.GeneratingGraph
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import TauCeti.GroupTheory.Perm.SylowFive

/-!
# Socle Coset Lifting, Relative Coset Generation Probability, and Relative Rank Predicates

Under standard Lean axioms, group-theoretic coset-lifting and relative-generation predicates
modulo the group socle
$\mathrm{Soc}(G)$ (`Subgroup.socle`), together with isomorphism invariance, Gaschütz modulo-socle
lifting extensions, conditional generation probability bounds, unconditional positive witnesses,
and hypothesis-sharpness counterexamples.

Building on `PaperLib.GroupTheory.Finite.GeneratingGraph` and
`PaperLib.GroupTheory.FiniteSimpleGroup.Basic`, this module establishes:
1. **Costantini–Lucchini–Nemmi commuting socle coset lifts** (`Group.HasCommutingSocleCosetLifts`):
   commuting coset lifts modulo $\mathrm{Soc}(G)$, quotient-commutativity and left-coset
   characterizations, isomorphism invariance, unconditional witnesses on commutative groups
   (including $\mathbb{Z}$ with trivial socle), $A_5$, and $S_3$ (with proper socle $A_3 < S_3$),
   and sharpness of non-abelian socle on $Q_8$ (`QuaternionGroup 2`).
2. **Detomi–Lucchini relative coset generation probability bound**
   (`Group.SatisfiesDetomiLucchiniProbBound`): the $53 / 90$ relative coset generation bound for
   $d \ge \max\{2, d_l(L)\}$, isomorphism invariance, Gaschütz extension from generating tuples to
   modulo-socle generating tuples (`SatisfiesDetomiLucchiniProbBound.card_ge_of_sup_socle_eq_top`),
   left-coset symmetry and lower bound on `Group.conditionalGenProb`, unconditional witness on
   $C_2$, sharpness at $d = 1$ on $C_2$, and failure on the non-almost-simple group $C_2^3$.
3. **Lucchini–Menegazzo relative rank bound** (`Group.SatisfiesLucchiniMenegazzoRelRank`): relative
   generator bound $d_{b_i}(L) \le t - 1$ for $t \ge 3$ and tuples generating $L$ modulo
   $\mathrm{Soc}(L)$, isomorphism invariance, coordinate-permutation elimination to arbitrary
   indices $i : \mathrm{Fin}\,t$, unconditional verification for all $2$-generated groups
   (witnessed on $S_3$ and $A_5$), and failure on $C_2^3$.

## Main declarations

- `Group.HasCommutingSocleCosetLifts`, `Group.hasCommutingSocleCosetLifts_def`,
  `Group.hasCommutingSocleCosetLifts_iff`, `MulEquiv.hasCommutingSocleCosetLifts_iff`,
  `Group.hasCommutingSocleCosetLifts_iff_left`,
  `Group.HasCommutingSocleCosetLifts.exists_commute_of_commute_quotient`,
  `Group.hasCommutingSocleCosetLifts_iff_commute_quotient`,
  `Group.hasCommutingSocleCosetLifts_of_socle_eq_top`,
  `Group.hasCommutingSocleCosetLifts_of_isMulCommutative`,
  `Group.hasCommutingSocleCosetLifts_multiplicative_int`,
  `Group.hasCommutingSocleCosetLifts_alternatingGroup_fin_five`,
  `Group.hasCommutingSocleCosetLifts_perm_fin_three`,
  `Group.not_hasCommutingSocleCosetLifts_quaternionGroup_two`.
- `Group.SatisfiesDetomiLucchiniProbBound`, `Group.satisfiesDetomiLucchiniProbBound_def`,
  `Group.satisfiesDetomiLucchiniProbBound_iff`, `MulEquiv.satisfiesDetomiLucchiniProbBound_iff`,
  `Group.SatisfiesDetomiLucchiniProbBound.card_ge_of_sup_socle_eq_top`,
  `Group.natCard_socleCosetGen_left_eq_right`,
  `Group.SatisfiesDetomiLucchiniProbBound.card_left_ge_of_sup_socle_eq_top`,
  `Group.SatisfiesDetomiLucchiniProbBound.normalCosetGenFiberCount_ge`,
  `Group.SatisfiesDetomiLucchiniProbBound.conditionalGenProb_ge`,
  `Group.satisfiesDetomiLucchiniProbBound_multiplicative_zmod_two`,
  `Group.detomiLucchini_sharpness_d_eq_one_multiplicative_zmod_two`,
  `Group.not_satisfiesDetomiLucchiniProbBound_fin_three_pi_zmod_two`.
- `Group.SatisfiesLucchiniMenegazzoRelRank`, `Group.satisfiesLucchiniMenegazzoRelRank_def`,
  `Group.satisfiesLucchiniMenegazzoRelRank_iff`, `MulEquiv.satisfiesLucchiniMenegazzoRelRank_iff`,
  `Group.SatisfiesLucchiniMenegazzoRelRank.minRelGenerators_le`,
  `Group.satisfiesLucchiniMenegazzoRelRank_of_isDGenerated_two`,
  `Group.satisfiesLucchiniMenegazzoRelRank_perm_fin_three`,
  `Group.satisfiesLucchiniMenegazzoRelRank_alternatingGroup_fin_five`,
  `Group.not_satisfiesLucchiniMenegazzoRelRank_fin_three_pi_zmod_two`.
-/

@[expose] public section

open scoped commutatorElement

namespace Group

/-! ### 1. Costantini–Lucchini–Nemmi commuting socle coset lifts -/

/-- **Costantini–Lucchini–Nemmi commuting socle coset lift property**: every pair $a, b \in G$
whose commutator $[a, b]$ lies in $\mathrm{Soc}(G)$ admits coset modifications
$n, m \in \mathrm{Soc}(G)$ such that $a n$ and $b m$ commute in $G$. -/
def HasCommutingSocleCosetLifts (G : Type*) [Group G] : Prop :=
  ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.socle G →
    ∃ n m : Subgroup.socle G, Commute (a * (n : G)) (b * (m : G))

/-- Definitional equality unfolding `Group.HasCommutingSocleCosetLifts`. -/
theorem hasCommutingSocleCosetLifts_def (G : Type*) [Group G] :
    HasCommutingSocleCosetLifts G = ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.socle G →
      ∃ n m : Subgroup.socle G, Commute (a * (n : G)) (b * (m : G)) := rfl

@[simp, grind =]
theorem hasCommutingSocleCosetLifts_iff {G : Type*} [Group G] :
    HasCommutingSocleCosetLifts G ↔ ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.socle G →
      ∃ n m : Subgroup.socle G, Commute (a * (n : G)) (b * (m : G)) := Iff.rfl

private theorem HasCommutingSocleCosetLifts.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : HasCommutingSocleCosetLifts G) : HasCommutingSocleCosetLifts H := by
  intro a b hab
  have hab' : ⁅e.symm a, e.symm b⁆ ∈ Subgroup.socle G := by
    have hm : e ⁅e.symm a, e.symm b⁆ ∈ (Subgroup.socle G).map (e : G →* H) := by
      rw [e.map_socle]; simpa [commutatorElement_def] using hab
    obtain ⟨x, hx, hex⟩ := hm
    rwa [e.injective hex] at hx
  obtain ⟨n, m, hcomm⟩ := hG (e.symm a) (e.symm b) hab'
  have hn' : e n.1 ∈ Subgroup.socle H := by
    rw [← e.map_socle]; exact Subgroup.mem_map_of_mem _ n.2
  have hm' : e m.1 ∈ Subgroup.socle H := by
    rw [← e.map_socle]; exact Subgroup.mem_map_of_mem _ m.2
  refine ⟨⟨e n.1, hn'⟩, ⟨e m.1, hm'⟩, ?_⟩
  rw [Commute, SemiconjBy]
  simpa only [map_mul, e.apply_symm_apply] using congrArg e hcomm.eq

/-- `Group.HasCommutingSocleCosetLifts` is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.hasCommutingSocleCosetLifts_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : HasCommutingSocleCosetLifts G ↔ HasCommutingSocleCosetLifts H :=
  ⟨HasCommutingSocleCosetLifts.of_mulEquiv e, HasCommutingSocleCosetLifts.of_mulEquiv e.symm⟩

/-- Because $\mathrm{Soc}(G)$ is normal in $G$, `Group.HasCommutingSocleCosetLifts` is equivalent
to the left-coset lift formulation $\exists n, m \in \mathrm{Soc}(G),\, (n a)(m b) = (m b)(n a)$. -/
theorem hasCommutingSocleCosetLifts_iff_left {G : Type*} [Group G] :
    HasCommutingSocleCosetLifts G ↔ ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.socle G →
      ∃ n m : Subgroup.socle G, Commute ((n : G) * a) ((m : G) * b) := by
  have hnorm : (Subgroup.socle G).Normal := inferInstance
  refine ⟨fun hG a b hab ↦ ?_, fun hL a b hab ↦ ?_⟩
  · obtain ⟨n, m, hcomm⟩ := hG a b hab
    refine ⟨⟨a * n.1 * a⁻¹, hnorm.conj_mem n.1 n.2 a⟩,
      ⟨b * m.1 * b⁻¹, hnorm.conj_mem m.1 m.2 b⟩, ?_⟩
    have ha : a * n.1 * a⁻¹ * a = a * n.1 := by group
    have hb : b * m.1 * b⁻¹ * b = b * m.1 := by group
    simpa only [ha, hb] using hcomm
  · obtain ⟨n, m, hcomm⟩ := hL a b hab
    have hn : a⁻¹ * n.1 * a ∈ Subgroup.socle G := by
      simpa only [inv_inv] using hnorm.conj_mem n.1 n.2 a⁻¹
    have hm : b⁻¹ * m.1 * b ∈ Subgroup.socle G := by
      simpa only [inv_inv] using hnorm.conj_mem m.1 m.2 b⁻¹
    refine ⟨⟨a⁻¹ * n.1 * a, hn⟩, ⟨b⁻¹ * m.1 * b, hm⟩, ?_⟩
    have ha : a * (a⁻¹ * n.1 * a) = n.1 * a := by group
    have hb : b * (b⁻¹ * m.1 * b) = m.1 * b := by group
    simpa only [ha, hb] using hcomm

private lemma commute_quotient_mk'_iff_commutator_mem {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (a b : G) :
    Commute (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) ↔ ⁅a, b⁆ ∈ N := by
  have hker : ⁅a, b⁆ ∈ N ↔ QuotientGroup.mk' N ⁅a, b⁆ = 1 :=
    (SetLike.ext_iff.mp (QuotientGroup.ker_mk' N) ⁅a, b⁆).symm.trans MonoidHom.mem_ker
  have hmap : QuotientGroup.mk' N ⁅a, b⁆ = ⁅QuotientGroup.mk' N a, QuotientGroup.mk' N b⁆ := by
    simp only [commutatorElement_def, map_mul, map_inv]
  rw [hker, hmap]
  refine ⟨fun h ↦ by rw [commutatorElement_def, h.eq]; group, fun h ↦ ?_⟩
  rw [Commute, SemiconjBy]
  calc QuotientGroup.mk' N a * QuotientGroup.mk' N b
      = ⁅QuotientGroup.mk' N a, QuotientGroup.mk' N b⁆ *
          (QuotientGroup.mk' N b * QuotientGroup.mk' N a) := by
        rw [commutatorElement_def]; group
    _ = QuotientGroup.mk' N b * QuotientGroup.mk' N a := by rw [h, one_mul]

/-- Under `Group.HasCommutingSocleCosetLifts G`, any two elements $a, b \in G$ whose images commute
in $G / \mathrm{Soc}(G)$ admit commuting coset lifts $a n$ and $b m$ with
$n, m \in \mathrm{Soc}(G)$. -/
theorem HasCommutingSocleCosetLifts.exists_commute_of_commute_quotient {G : Type*} [Group G]
    (hG : HasCommutingSocleCosetLifts G) {a b : G}
    (hab : Commute (QuotientGroup.mk' (Subgroup.socle G) a)
      (QuotientGroup.mk' (Subgroup.socle G) b)) :
    ∃ n m : Subgroup.socle G, Commute (a * (n : G)) (b * (m : G)) :=
  hG a b ((commute_quotient_mk'_iff_commutator_mem (Subgroup.socle G) a b).mp hab)

/-- Quotient-commutativity characterization of `Group.HasCommutingSocleCosetLifts`. -/
theorem hasCommutingSocleCosetLifts_iff_commute_quotient {G : Type*} [Group G] :
    HasCommutingSocleCosetLifts G ↔
      ∀ a b : G, Commute (QuotientGroup.mk' (Subgroup.socle G) a)
          (QuotientGroup.mk' (Subgroup.socle G) b) →
        ∃ n m : Subgroup.socle G, Commute (a * (n : G)) (b * (m : G)) := by
  simp only [hasCommutingSocleCosetLifts_iff,
    commute_quotient_mk'_iff_commutator_mem (Subgroup.socle G)]

/-- Every group $G$ with $\mathrm{Soc}(G) = \top$ unconditionally satisfies
`Group.HasCommutingSocleCosetLifts` (via $n = a^{-1}$ and $m = b^{-1}$). -/
theorem hasCommutingSocleCosetLifts_of_socle_eq_top {G : Type*} [Group G]
    (hsoc : Subgroup.socle G = ⊤) : HasCommutingSocleCosetLifts G := fun a b _ ↦ by
  have ha : a⁻¹ ∈ Subgroup.socle G := by rw [hsoc]; exact Subgroup.mem_top _
  have hb : b⁻¹ ∈ Subgroup.socle G := by rw [hsoc]; exact Subgroup.mem_top _
  exact ⟨⟨a⁻¹, ha⟩, ⟨b⁻¹, hb⟩, by simp [Commute, SemiconjBy]⟩

/-- Every commutative group $G$ unconditionally satisfies `Group.HasCommutingSocleCosetLifts`
(via $n = 1$ and $m = 1$). -/
theorem hasCommutingSocleCosetLifts_of_isMulCommutative (G : Type*) [Group G]
    [IsMulCommutative G] : HasCommutingSocleCosetLifts G := fun a b _ ↦
  ⟨1, 1, by simp [Commute, SemiconjBy, mul_comm']⟩

/-- Positive witness with trivial socle: the infinite cyclic group `Multiplicative ℤ` has
$\mathrm{Soc}(\mathbb{Z}) = \bot$ yet satisfies `Group.HasCommutingSocleCosetLifts`. -/
theorem hasCommutingSocleCosetLifts_multiplicative_int :
    Subgroup.socle (Multiplicative ℤ) = ⊥ ∧
      HasCommutingSocleCosetLifts (Multiplicative ℤ) :=
  ⟨Subgroup.socle_multiplicative_int,
    hasCommutingSocleCosetLifts_of_isMulCommutative (Multiplicative ℤ)⟩

/-- Positive witness: $A_5$ unconditionally satisfies `Group.HasCommutingSocleCosetLifts`. -/
theorem hasCommutingSocleCosetLifts_alternatingGroup_fin_five :
    HasCommutingSocleCosetLifts (alternatingGroup (Fin 5)) :=
  hasCommutingSocleCosetLifts_of_socle_eq_top Subgroup.socle_alternatingGroup_fin_five

/-- Positive witness with proper socle ($\mathrm{Soc}(S_3) = A_3 < \top$): the symmetric group
`Equiv.Perm (Fin 3)` unconditionally satisfies `Group.HasCommutingSocleCosetLifts`. -/
theorem hasCommutingSocleCosetLifts_perm_fin_three :
    Subgroup.socle (Equiv.Perm (Fin 3)) < ⊤ ∧
      HasCommutingSocleCosetLifts (Equiv.Perm (Fin 3)) := by
  have hlt : Subgroup.socle (Equiv.Perm (Fin 3)) < ⊤ := by
    rw [Subgroup.socle_perm_fin_three, lt_top_iff_ne_top]
    intro htop
    have hidx := congrArg Subgroup.index htop
    rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx
    omega
  refine ⟨hlt, fun a b _ ↦ ?_⟩
  let A₃ := alternatingGroup (Fin 3)
  by_cases ha : a ∈ A₃
  · have ha_soc : a⁻¹ ∈ Subgroup.socle (Equiv.Perm (Fin 3)) := by
      rw [Subgroup.socle_perm_fin_three]; exact A₃.inv_mem ha
    exact ⟨⟨a⁻¹, ha_soc⟩, ⟨1, Subgroup.one_mem _⟩, by simp [Commute, SemiconjBy]⟩
  · by_cases hb : b ∈ A₃
    · have hb_soc : b⁻¹ ∈ Subgroup.socle (Equiv.Perm (Fin 3)) := by
        rw [Subgroup.socle_perm_fin_three]; exact A₃.inv_mem hb
      exact ⟨⟨1, Subgroup.one_mem _⟩, ⟨b⁻¹, hb_soc⟩, by simp [Commute, SemiconjBy]⟩
    · have hsa : Equiv.Perm.sign a = -1 := (Int.units_eq_one_or _).resolve_left fun h1 ↦
        ha (Equiv.Perm.mem_alternatingGroup.mpr h1)
      have hsb : Equiv.Perm.sign b = -1 := (Int.units_eq_one_or _).resolve_left fun h1 ↦
        hb (Equiv.Perm.mem_alternatingGroup.mpr h1)
      have hmem : b⁻¹ * a ∈ Subgroup.socle (Equiv.Perm (Fin 3)) := by
        rw [Subgroup.socle_perm_fin_three, Equiv.Perm.mem_alternatingGroup, map_mul, map_inv,
          hsa, hsb]
        decide
      exact ⟨⟨1, Subgroup.one_mem _⟩, ⟨b⁻¹ * a, hmem⟩, by simp [Commute, SemiconjBy]⟩

/-- **Hypothesis sharpness (non-abelian socle in Costantini–Lucchini–Nemmi)**: the quaternion
group `QuaternionGroup 2` ($Q_8$) is finite and monolithic with abelian socle
$\mathrm{Soc}(Q_8) = Z(Q_8)$ of order $2$, and fails `Group.HasCommutingSocleCosetLifts` at
$a = \mathrm{a}(1)$ and $b = \mathrm{xa}(0)$. -/
theorem not_hasCommutingSocleCosetLifts_quaternionGroup_two :
    Subgroup.socle (QuaternionGroup 2) = Subgroup.center (QuaternionGroup 2) ∧
      IsMulCommutative ↥(Subgroup.socle (QuaternionGroup 2)) ∧
      ¬ HasCommutingSocleCosetLifts (QuaternionGroup 2) := by
  have ha2_mem : QuaternionGroup.a (2 : ℕ) ∈ Subgroup.center (QuaternionGroup 2) :=
    Subgroup.mem_center_iff.mpr (by decide)
  have hcenter_eq : Subgroup.center (QuaternionGroup 2) =
      Subgroup.zpowers (QuaternionGroup.a (2 : ℕ)) := by
    refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr ha2_mem)
    have hcomm := Subgroup.mem_center_iff.mp hx
    have h1 := hcomm (QuaternionGroup.a 1)
    have h2 := hcomm (QuaternionGroup.xa 0)
    have hcases : x = 1 ∨ x = QuaternionGroup.a (2 : ℕ) :=
      (by decide : ∀ y : QuaternionGroup 2,
        y * QuaternionGroup.a 1 = QuaternionGroup.a 1 * y →
        y * QuaternionGroup.xa 0 = QuaternionGroup.xa 0 * y →
        y = 1 ∨ y = QuaternionGroup.a (2 : ℕ)) x h1.symm h2.symm
    rcases hcases with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  have hcenter_le : ∀ {K : Subgroup (QuaternionGroup 2)}, K ≠ ⊥ →
      Subgroup.center (QuaternionGroup 2) ≤ K := by
    intro K hK
    obtain ⟨⟨x, hxK⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK
    have hx1' : x ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
    have ha2_or : x = QuaternionGroup.a (2 : ℕ) ∨ x * x = QuaternionGroup.a (2 : ℕ) :=
      (by decide : ∀ y : QuaternionGroup 2,
        y ≠ 1 → y = QuaternionGroup.a (2 : ℕ) ∨ y * y = QuaternionGroup.a (2 : ℕ)) x hx1'
    have ha2K : QuaternionGroup.a (2 : ℕ) ∈ K := by
      rcases ha2_or with rfl | hsq
      · exact hxK
      · exact hsq ▸ K.mul_mem hxK hxK
    rw [hcenter_eq]
    exact Subgroup.zpowers_le.mpr ha2K
  have hmin : PaperLib.Subgroup.IsMinimalNormal (Subgroup.center (QuaternionGroup 2)) := by
    refine ⟨inferInstance, ?_, fun K _ hKZ ↦ (eq_or_ne K ⊥).imp_right fun hK ↦
      le_antisymm hKZ (hcenter_le hK)⟩
    intro hbot
    have hmem : (QuaternionGroup.a 2 : QuaternionGroup 2) ∈
        (⊥ : Subgroup (QuaternionGroup 2)) := hbot ▸ ha2_mem
    rw [Subgroup.mem_bot] at hmem
    revert hmem; decide
  have hsoc : Subgroup.socle (QuaternionGroup 2) = Subgroup.center (QuaternionGroup 2) :=
    le_antisymm (Subgroup.socle_le_iff.mpr fun M hM ↦
      ((hM.eq_bot_or_eq_self inferInstance (hcenter_le hM.ne_bot)).resolve_left
        hmin.ne_bot).symm.le) (Subgroup.le_socle_of_isMinimalNormal hmin)
  have hcomm_soc : IsMulCommutative ↥(Subgroup.socle (QuaternionGroup 2)) :=
    let e := MulEquiv.subgroupCongr hsoc
    .of_comm fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])
  refine ⟨hsoc, hcomm_soc, fun hcln ↦ ?_⟩
  let a : QuaternionGroup 2 := QuaternionGroup.a 1
  let b : QuaternionGroup 2 := QuaternionGroup.xa 0
  have hab : ⁅a, b⁆ ∈ Subgroup.socle (QuaternionGroup 2) := by
    rw [hsoc, hcenter_eq]
    have hab_eq : ⁅a, b⁆ = QuaternionGroup.a (2 : ℕ) := by decide
    rw [hab_eq]
    exact Subgroup.mem_zpowers _
  obtain ⟨⟨n, hn⟩, ⟨m, hm⟩, hcomm⟩ := hcln a b hab
  rw [hsoc] at hn hm
  have h2 : b * n = n * b := Subgroup.mem_center_iff.mp hn b
  have h3 : m * a = a * m := (Subgroup.mem_center_iff.mp hm a).symm
  have h4 : m * n = n * m := (Subgroup.mem_center_iff.mp hm n).symm
  have hab_comm : a * b = b * a := mul_right_cancel (b := n * m) <| by
    calc (a * b) * (n * m) = a * (b * n) * m := by group
      _ = (a * n) * (b * m) := by rw [h2]; group
      _ = b * (m * a) * n := by rw [hcomm.eq]; group
      _ = (b * a) * (m * n) := by rw [h3]; group
      _ = (b * a) * (n * m) := by rw [h4]
  revert hab_comm; decide

/-! ### 2. Detomi–Lucchini relative coset generation probability bound -/

private lemma isRelativelyDGenerated_map_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (X : Set G) (k : ℕ) :
    IsRelativelyDGenerated H (e '' X) k ↔ IsRelativelyDGenerated G X k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_surjective e.toMonoidHom e.surjective⟩
  have h' := h.of_surjective e.symm.toMonoidHom e.symm.surjective
  rwa [show (e.symm.toMonoidHom : H → G) '' ((e : G → H) '' X) = X by ext; simp] at h'

private lemma minRelGenerators_map {G H : Type*} [Group G] [Group H] (e : G ≃* H) (X : Set G) :
    minRelGenerators H (e '' X) = minRelGenerators G X := by
  rw [minRelGenerators_def, minRelGenerators_def]
  congr 1; ext k
  exact isRelativelyDGenerated_map_iff e X k

private lemma closure_insert_range_map_eq_top_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (l : G) {d : ℕ} (b : Fin d → G) :
    Subgroup.closure (insert (e l) (Set.range (e ∘ b))) = ⊤ ↔
      Subgroup.closure (insert l (Set.range b)) = ⊤ := by
  have heq : Subgroup.closure (insert (e l) (Set.range (e ∘ b))) =
      (Subgroup.closure (insert l (Set.range b))).map e.toMonoidHom := by
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.range_comp]; rfl
  rw [heq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Subgroup.map_top_of_surjective _ e.surjective]⟩
  have hc := congrArg (Subgroup.comap e.toMonoidHom) h
  rwa [Subgroup.comap_map_eq_self_of_injective e.injective, Subgroup.comap_top] at hc

/-- **Detomi–Lucchini relative coset generation probability bound**: for every $l \in L$ and
integer $d \ge \max\{2, d_l(L)\}$, if $L = \langle l, b_1, \dots, b_d \rangle$, then
$53 \cdot |\mathrm{Soc}(L)|^d \le 90 \cdot |\mathcal{G}(l, b)|$, where $\mathcal{G}(l, b)$ is the
subtype of tuples $(n_1, \dots, n_d) \in \mathrm{Soc}(L)^d$ satisfying
$L = \langle l, b_1 n_1, \dots, b_d n_d \rangle$. -/
def SatisfiesDetomiLucchiniProbBound (L : Type*) [Group L] : Prop :=
  ∀ (l : L) (d : ℕ), 2 ≤ d → minRelGenerators L {l} ≤ d →
    ∀ b : Fin d → L, Subgroup.closure (insert l (Set.range b)) = ⊤ →
      53 * (Nat.card (Subgroup.socle L)) ^ d ≤
        90 * Nat.card {n : Fin d → Subgroup.socle L //
          Subgroup.closure (insert l (Set.range fun i ↦ b i * (n i : L))) = ⊤}

/-- Definitional equality unfolding `Group.SatisfiesDetomiLucchiniProbBound`. -/
theorem satisfiesDetomiLucchiniProbBound_def (L : Type*) [Group L] :
    SatisfiesDetomiLucchiniProbBound L = ∀ (l : L) (d : ℕ), 2 ≤ d → minRelGenerators L {l} ≤ d →
      ∀ b : Fin d → L, Subgroup.closure (insert l (Set.range b)) = ⊤ →
        53 * (Nat.card (Subgroup.socle L)) ^ d ≤ 90 * Nat.card {n : Fin d → Subgroup.socle L //
          Subgroup.closure (insert l (Set.range fun i ↦ b i * (n i : L))) = ⊤} := rfl

@[simp, grind =]
theorem satisfiesDetomiLucchiniProbBound_iff {L : Type*} [Group L] :
    SatisfiesDetomiLucchiniProbBound L ↔ ∀ (l : L) (d : ℕ), 2 ≤ d → minRelGenerators L {l} ≤ d →
      ∀ b : Fin d → L, Subgroup.closure (insert l (Set.range b)) = ⊤ →
        53 * (Nat.card (Subgroup.socle L)) ^ d ≤ 90 * Nat.card {n : Fin d → Subgroup.socle L //
          Subgroup.closure (insert l (Set.range fun i ↦ b i * (n i : L))) = ⊤} := Iff.rfl

private theorem SatisfiesDetomiLucchiniProbBound.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : SatisfiesDetomiLucchiniProbBound G) :
    SatisfiesDetomiLucchiniProbBound H := by
  intro l d hd hrel b hcl
  have hrel' : minRelGenerators G {e.symm l} ≤ d := by
    have hm := minRelGenerators_map e.symm {l}
    rw [Set.image_singleton] at hm
    rwa [hm]
  have hbound := hG (e.symm l) d hd hrel' (e.symm ∘ b)
    ((closure_insert_range_map_eq_top_iff e.symm l b).mpr hcl)
  let eSoc : Subgroup.socle G ≃* Subgroup.socle H :=
    (e.subgroupMap (Subgroup.socle G)).trans (MulEquiv.subgroupCongr e.map_socle)
  let eSub : {n : Fin d → Subgroup.socle G //
      Subgroup.closure (insert (e.symm l) (Set.range fun i ↦ e.symm (b i) * (n i : G))) = ⊤} ≃
      {m : Fin d → Subgroup.socle H //
        Subgroup.closure (insert l (Set.range fun i ↦ b i * (m i : H))) = ⊤} :=
    { toFun := fun ⟨n, hn⟩ ↦ ⟨fun i ↦ eSoc (n i), by
        have h := (closure_insert_range_map_eq_top_iff e (e.symm l)
          (fun i ↦ e.symm (b i) * (n i : G))).mpr hn
        have hfun : (e ∘ fun i ↦ e.symm (b i) * (n i : G)) = fun i ↦ b i * (eSoc (n i) : H) := by
          ext i; simp [eSoc]
        rwa [e.apply_symm_apply, hfun] at h⟩
      invFun := fun ⟨m, hm⟩ ↦ ⟨fun i ↦ eSoc.symm (m i), by
        have h := (closure_insert_range_map_eq_top_iff e.symm l
          (fun i ↦ b i * (m i : H))).mpr hm
        have hfun : (e.symm ∘ fun i ↦ b i * (m i : H)) =
            fun i ↦ e.symm (b i) * (eSoc.symm (m i) : G) := by
          ext i
          change e.symm (b i * (m i : H)) = e.symm (b i) * (eSoc.symm (m i) : G)
          rw [map_mul]; congr 1
        rwa [hfun] at h⟩
      left_inv := fun ⟨n, _⟩ ↦ Subtype.ext <| funext fun i ↦ eSoc.symm_apply_apply (n i)
      right_inv := fun ⟨m, _⟩ ↦ Subtype.ext <| funext fun i ↦ eSoc.apply_symm_apply (m i) }
  have hcard_sub : Nat.card {n : Fin d → Subgroup.socle G //
      Subgroup.closure (insert (e.symm l) (Set.range fun i ↦ (e.symm ∘ b) i * (n i : G))) = ⊤} =
      Nat.card {m : Fin d → Subgroup.socle H //
        Subgroup.closure (insert l (Set.range fun i ↦ b i * (m i : H))) = ⊤} := Nat.card_congr eSub
  rwa [Nat.card_congr eSoc.toEquiv, hcard_sub] at hbound

/-- `Group.SatisfiesDetomiLucchiniProbBound` is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.satisfiesDetomiLucchiniProbBound_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : SatisfiesDetomiLucchiniProbBound G ↔ SatisfiesDetomiLucchiniProbBound H :=
  ⟨SatisfiesDetomiLucchiniProbBound.of_mulEquiv e,
    SatisfiesDetomiLucchiniProbBound.of_mulEquiv e.symm⟩

/-- **Gaschütz modulo-socle extension of `Group.SatisfiesDetomiLucchiniProbBound`**: in a finite
group $L$ satisfying `SatisfiesDetomiLucchiniProbBound L`, if $2 \le d$, $d_l(L) \le d$, and
$b : \mathrm{Fin}\,d \to L$ generates $L$ modulo $\mathrm{Soc}(L)$ relative to $l$, then Gaschütz
relative lifting (`Group.exists_lift_generators_of_minRelGenerators_le`) furnishes a generating
coset lift $b'_i = b_i n_{0,i}$, and translation in $\mathrm{Soc}(L)^d$ preserves the $53 / 90$
lower bound for $b$ itself. -/
theorem SatisfiesDetomiLucchiniProbBound.card_ge_of_sup_socle_eq_top
    {L : Type*} [Group L] [Finite L] (hDL : SatisfiesDetomiLucchiniProbBound L)
    {l : L} {d : ℕ} (hd : 2 ≤ d) (hrel : minRelGenerators L {l} ≤ d)
    {b : Fin d → L}
    (hsup : Subgroup.closure (insert l (Set.range b)) ⊔ Subgroup.socle L = ⊤) :
    53 * (Nat.card (Subgroup.socle L)) ^ d ≤
      90 * Nat.card {n : Fin d → Subgroup.socle L //
        Subgroup.closure (insert l (Set.range fun i ↦ b i * (n i : L))) = ⊤} := by
  obtain ⟨n₀, hn₀⟩ := exists_lift_generators_of_minRelGenerators_le (Subgroup.socle L) {l} hrel
    (g := b) (by rwa [Set.singleton_union])
  rw [Set.singleton_union] at hn₀
  let b' : Fin d → L := fun i ↦ b i * (n₀ i : L)
  have hbound := hDL l d hd hrel b' hn₀
  let eShift : {m : Fin d → Subgroup.socle L //
      Subgroup.closure (insert l (Set.range fun i ↦ b' i * (m i : L))) = ⊤} ≃
      {n : Fin d → Subgroup.socle L //
        Subgroup.closure (insert l (Set.range fun i ↦ b i * (n i : L))) = ⊤} :=
    { toFun := fun ⟨m, hm⟩ ↦ ⟨fun i ↦ n₀ i * m i, by
        have hfun : (fun i ↦ b i * ((n₀ i * m i : Subgroup.socle L) : L)) =
            fun i ↦ b' i * (m i : L) := by
          ext i; simp [b', mul_assoc]
        rwa [hfun]⟩
      invFun := fun ⟨n, hn⟩ ↦ ⟨fun i ↦ (n₀ i)⁻¹ * n i, by
        have hfun : (fun i ↦ b' i * (((n₀ i)⁻¹ * n i : Subgroup.socle L) : L)) =
            fun i ↦ b i * (n i : L) := by
          ext i; simp [b', mul_assoc]
        rwa [hfun]⟩
      left_inv := fun ⟨m, _⟩ ↦ Subtype.ext <| funext fun i ↦ inv_mul_cancel_left (n₀ i) (m i)
      right_inv := fun ⟨n, _⟩ ↦ Subtype.ext <| funext fun i ↦ mul_inv_cancel_left (n₀ i) (n i) }
  rwa [Nat.card_congr eShift] at hbound

/-- Because $\mathrm{Soc}(L)$ is normal in $L$, left-coset and right-coset generating tuples over
$\mathrm{Soc}(L)^d$ have identical cardinalities for any subset $X \subseteq L$ and tuple
$b : \mathrm{Fin}\,d \to L$. -/
theorem natCard_socleCosetGen_left_eq_right {L : Type*} [Group L] (X : Set L) {d : ℕ}
    (b : Fin d → L) :
    Nat.card {n : Fin d → Subgroup.socle L //
        Subgroup.closure (X ∪ Set.range fun i ↦ (n i : L) * b i) = ⊤} =
      Nat.card {n : Fin d → Subgroup.socle L //
        Subgroup.closure (X ∪ Set.range fun i ↦ b i * (n i : L)) = ⊤} := by
  have hnorm : (Subgroup.socle L).Normal := inferInstance
  refine Nat.card_congr
    { toFun := fun ⟨n, hn⟩ ↦ ⟨fun i ↦ ⟨(b i)⁻¹ * (n i : L) * b i, by
          simpa only [inv_inv] using hnorm.conj_mem (n i).1 (n i).2 (b i)⁻¹⟩, by
        have hfun : (fun i ↦ b i * ((b i)⁻¹ * (n i : L) * b i)) = fun i ↦ (n i : L) * b i := by
          ext i; group
        rwa [hfun]⟩
      invFun := fun ⟨m, hm⟩ ↦ ⟨fun i ↦ ⟨b i * (m i : L) * (b i)⁻¹,
          hnorm.conj_mem (m i).1 (m i).2 (b i)⟩, by
        have hfun : (fun i ↦ b i * (m i : L) * (b i)⁻¹ * b i) = fun i ↦ b i * (m i : L) := by
          ext i; group
        rwa [hfun]⟩
      left_inv := fun ⟨n, _⟩ ↦ Subtype.ext <| funext fun i ↦ Subtype.ext (by dsimp only; group)
      right_inv := fun ⟨m, _⟩ ↦ Subtype.ext <| funext fun i ↦ Subtype.ext (by dsimp only; group) }

/-- Left-coset form of `SatisfiesDetomiLucchiniProbBound.card_ge_of_sup_socle_eq_top`. -/
theorem SatisfiesDetomiLucchiniProbBound.card_left_ge_of_sup_socle_eq_top
    {L : Type*} [Group L] [Finite L] (hDL : SatisfiesDetomiLucchiniProbBound L)
    {l : L} {d : ℕ} (hd : 2 ≤ d) (hrel : minRelGenerators L {l} ≤ d)
    {b : Fin d → L}
    (hsup : Subgroup.closure (insert l (Set.range b)) ⊔ Subgroup.socle L = ⊤) :
    53 * (Nat.card (Subgroup.socle L)) ^ d ≤
      90 * Nat.card {n : Fin d → Subgroup.socle L //
        Subgroup.closure (insert l (Set.range fun i ↦ (n i : L) * b i)) = ⊤} := by
  have heq := natCard_socleCosetGen_left_eq_right {l} b
  simp only [Set.singleton_union] at heq
  rw [heq]
  exact hDL.card_ge_of_sup_socle_eq_top hd hrel hsup

/-- Reformulation of `SatisfiesDetomiLucchiniProbBound.card_ge_of_sup_socle_eq_top` in terms of
`Group.normalCosetGenFiberCount`. -/
theorem SatisfiesDetomiLucchiniProbBound.normalCosetGenFiberCount_ge
    {L : Type*} [Group L] [Finite L] (hDL : SatisfiesDetomiLucchiniProbBound L)
    {l : L} {d : ℕ} (hd : 2 ≤ d) (hrel : minRelGenerators L {l} ≤ d)
    {b : Fin d → L}
    (hsup : Subgroup.closure ({l} ∪ Set.range b) ⊔ Subgroup.socle L = ⊤) :
    53 * (Nat.card (Subgroup.socle L)) ^ d ≤
      90 * normalCosetGenFiberCount L (Subgroup.socle L) {l} b := by
  rw [normalCosetGenFiberCount_def]
  simp only [Set.singleton_union] at hsup ⊢
  exact hDL.card_ge_of_sup_socle_eq_top hd hrel hsup

/-- For a finite group $L$ satisfying `Group.SatisfiesDetomiLucchiniProbBound`, whenever $2 \le d$
and $d_l(L) \le d$, the conditional generating probability
`Group.conditionalGenProb L (Subgroup.socle L) {l} d` is at least $53 / 90$. -/
theorem SatisfiesDetomiLucchiniProbBound.conditionalGenProb_ge
    {L : Type*} [Group L] [Finite L] (hDL : SatisfiesDetomiLucchiniProbBound L)
    {l : L} {d : ℕ} (hd : 2 ≤ d) (hrel : minRelGenerators L {l} ≤ d) :
    (53 : ℚ) / 90 ≤ conditionalGenProb L (Subgroup.socle L) {l} d := by
  have hFG : FG L := fg_iff_monoid_fg.mpr Monoid.fg_of_finite
  obtain ⟨b, hb⟩ := (minRelGenerators_le_iff {l} d).mp hrel
  have hsup : Subgroup.closure ({l} ∪ Set.range b) ⊔ Subgroup.socle L = ⊤ := by
    rw [hb, top_sup_eq]
  have hfib := hDL.normalCosetGenFiberCount_ge hd hrel hsup
  rw [normalCosetGenFiberCount_eq_invariantCosetGenCount (Subgroup.socle L) {l} hsup] at hfib
  have hfibQ : (53 : ℚ) * (Nat.card (Subgroup.socle L) : ℚ) ^ d ≤
      90 * (invariantCosetGenCount L (Subgroup.socle L) {l} d : ℚ) := by
    exact_mod_cast hfib
  rw [invariantCosetGenCount_eq_card_pow_mul_conditionalGenProb (Subgroup.socle L) {l} d] at hfibQ
  have hpos : (0 : ℚ) < (Nat.card (Subgroup.socle L) : ℚ) ^ d :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) d
  have hle : (53 : ℚ) ≤ 90 * conditionalGenProb L (Subgroup.socle L) {l} d :=
    le_of_mul_le_mul_right (by linarith) hpos
  linarith

private lemma socle_multiplicative_zmod_two : Subgroup.socle (Multiplicative (ZMod 2)) = ⊤ := by
  have hsimple : IsSimpleGroup (Multiplicative (ZMod 2)) :=
    isPrimeCyclicSimple_multiplicative_zmod_two.isSimpleGroup
  exact top_unique <| Subgroup.le_socle_of_isMinimalNormal
    ⟨Subgroup.normal_top, top_ne_bot, fun _ hK _ ↦ hK.eq_bot_or_eq_top⟩

/-- Positive witness: `Multiplicative (ZMod 2)` unconditionally satisfies
`Group.SatisfiesDetomiLucchiniProbBound` (at $l = 1$ there are $2^d - 1 \ge \frac{3}{4} \cdot 2^d >
\frac{53}{90} \cdot 2^d$ generating tuples for $d \ge 2$, and at $l \ne 1$ all $2^d$ tuples
generate). -/
theorem satisfiesDetomiLucchiniProbBound_multiplicative_zmod_two :
    SatisfiesDetomiLucchiniProbBound (Multiplicative (ZMod 2)) := by
  classical
  let C₂ := Multiplicative (ZMod 2)
  have hcardC₂ : Nat.card C₂ = 2 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcardSoc : Nat.card (Subgroup.socle C₂) = 2 := by
    rw [socle_multiplicative_zmod_two, Subgroup.card_top, hcardC₂]
  have hall : ∀ x : C₂, x = 1 ∨ x = Multiplicative.ofAdd 1 := fun x ↦ by revert x; decide
  have hgen : ∀ S : Set C₂, Multiplicative.ofAdd 1 ∈ S → Subgroup.closure S = ⊤ := fun S hm ↦ by
    rw [eq_top_iff]; intro x _; rcases hall x with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure hm
  intro l d hd _ b _; rw [hcardSoc]
  let eVal : (Fin d → Subgroup.socle C₂) ≃ (Fin d → C₂) :=
    { toFun := fun n i ↦ b i * (n i : C₂)
      invFun := fun c i ↦ ⟨(b i)⁻¹ * c i, by
        rw [socle_multiplicative_zmod_two]; exact Subgroup.mem_top _⟩
      left_inv := fun n ↦ funext fun i ↦ Subtype.ext (inv_mul_cancel_left (b i) (n i : C₂))
      right_inv := fun c ↦ funext fun i ↦ mul_inv_cancel_left (b i) (c i) }
  rcases hall l with rfl | hl
  · have hgood : ∀ c : Fin d → C₂,
        Subgroup.closure (insert (1 : C₂) (Set.range c)) = ⊤ ↔ c ≠ 1 :=
      fun c ↦ ⟨fun htop hc1 ↦ by
        subst hc1
        have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
        rw [show (1 : Fin d → C₂) = fun _ ↦ (1 : C₂) from rfl, Set.range_const,
          Set.insert_eq_of_mem (Set.mem_singleton 1), Subgroup.closure_singleton_one] at htop
        have hnt : Nontrivial C₂ := ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩
        exact bot_ne_top htop, fun hc_ne ↦ by
        have ⟨i, hi⟩ : ∃ i : Fin d, c i ≠ 1 := by by_contra! h; exact hc_ne (funext h)
        exact hgen _ (Set.mem_insert_of_mem _ ⟨i, (hall (c i)).resolve_left hi⟩)⟩
    let eSub : {n : Fin d → Subgroup.socle C₂ //
        Subgroup.closure (insert (1 : C₂) (Set.range fun i ↦ b i * (n i : C₂))) = ⊤} ≃
        {c : Fin d → C₂ // c ≠ 1} :=
      { toFun := fun ⟨n, hn⟩ ↦ ⟨eVal n, (hgood (eVal n)).mp hn⟩
        invFun := fun ⟨c, hc⟩ ↦ ⟨eVal.symm c, by
          rw [show (fun i ↦ b i * ((eVal.symm c i) : C₂)) = c from eVal.apply_symm_apply c]
          exact (hgood c).mpr hc⟩
        left_inv := fun ⟨n, _⟩ ↦ Subtype.ext (eVal.left_inv n)
        right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (eVal.right_inv c) }
    have hcard_ne1 : Nat.card {c : Fin d → C₂ // c ≠ 1} = 2 ^ d - 1 := by
      rw [Nat.card_eq_fintype_card]; change Fintype.card {c : Fin d → C₂ // ¬ c = 1} = 2 ^ d - 1
      rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, hcardC₂, Fintype.card_unique]
    rw [Nat.card_congr eSub, hcard_ne1]
    have hpow4 : 4 ≤ 2 ^ d := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hd)
    omega
  · subst hl
    let eAll : {n : Fin d → Subgroup.socle C₂ //
        Subgroup.closure (insert (Multiplicative.ofAdd (1 : ZMod 2))
          (Set.range fun i ↦ b i * (n i : C₂))) = ⊤} ≃ (Fin d → Subgroup.socle C₂) :=
      Equiv.subtypeUnivEquiv fun _ ↦ hgen _ (Set.mem_insert _ _)
    rw [Nat.card_congr eAll, Nat.card_fun, Nat.card_fin, hcardSoc]; omega

/-- **Hypothesis sharpness (`2 ≤ d` vs `d = 1` in Detomi–Lucchini)**: on `Multiplicative (ZMod 2)`
at $d = 1$, $l = 1$, and $b_0 = \mathrm{ofAdd}(1)$, one has $d_l(C_2) = 1 \le d$ and
$\langle l, b_0 \rangle = C_2$, yet only $1$ of the $2$ coset lifts generates $C_2$, giving
$90 \cdot 1 = 90 < 106 = 53 \cdot 2^1$. -/
theorem detomiLucchini_sharpness_d_eq_one_multiplicative_zmod_two :
    let L := Multiplicative (ZMod 2)
    let l : L := 1
    let b : Fin 1 → L := fun _ ↦ Multiplicative.ofAdd 1
    minRelGenerators L {l} ≤ 1 ∧ Subgroup.closure (insert l (Set.range b)) = ⊤ ∧
      ¬ (53 * (Nat.card (Subgroup.socle L)) ^ 1 ≤ 90 * Nat.card {n : Fin 1 → Subgroup.socle L //
          Subgroup.closure (insert l (Set.range fun i ↦ b i * (n i : L))) = ⊤}) := by
  intro L l b
  have hall : ∀ y : L, y = 1 ∨ y = Multiplicative.ofAdd 1 := by decide
  have hcl : Subgroup.closure (insert l (Set.range b)) = ⊤ := by
    rw [eq_top_iff]; intro x _; rcases hall x with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hrel : minRelGenerators L {l} ≤ 1 :=
    (minRelGenerators_le_iff {l} 1).mpr ⟨b, by rwa [Set.singleton_union]⟩
  have hcardSoc : Nat.card (Subgroup.socle L) = 2 := by
    rw [socle_multiplicative_zmod_two, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have huniq : Nat.card {n : Fin 1 → Subgroup.socle L //
      Subgroup.closure (insert l (Set.range fun i ↦ b i * (n i : L))) = ⊤} = 1 := by
    have hn1 : ∀ n : Fin 1 → Subgroup.socle L,
        Subgroup.closure (insert l (Set.range fun j ↦ b j * (n j : L))) = ⊤ → (n 0 : L) = 1 := by
      intro n hn; rcases hall (n 0 : L) with h1 | h2
      · exact h1
      · have hrng : (Set.range fun j : Fin 1 ↦ b j * (n j : L)) = {1} := by
          have hprod : b 0 * (n 0 : L) = 1 := by rw [h2]; decide
          ext y; simp [Fin.exists_fin_one, hprod, eq_comm]
        rw [hrng, Set.insert_eq_of_mem (Set.mem_singleton 1), Subgroup.closure_singleton_one] at hn
        have hnt : Nontrivial L := ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩
        exact (bot_ne_top hn).elim
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ ↦ Subtype.ext <| funext fun i ↦
      by fin_cases i; exact Subtype.ext ((hn1 n₁ hn₁).trans (hn1 n₂ hn₂).symm)⟩,
      ⟨⟨fun _ ↦ 1, by simpa using hcl⟩⟩⟩
  exact ⟨hrel, hcl, by rw [hcardSoc, huniq]; omega⟩

private lemma elemAbelianRankThree_mul_self (x : Fin 3 → Multiplicative (ZMod 2)) : x * x = 1 := by
  have hall : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1 := by decide
  ext i
  rcases hall (x i) with h0 | h1
  · change x i * x i = 1; rw [h0, mul_one]
  · change x i * x i = 1; rw [h1]; decide

private lemma elemAbelianRankThree_eq_mulSingle_prod (v : Fin 3 → Multiplicative (ZMod 2)) :
    v = (Pi.mulSingle (0 : Fin 3) (v 0) : Fin 3 → Multiplicative (ZMod 2)) *
      Pi.mulSingle (1 : Fin 3) (v 1) * Pi.mulSingle (2 : Fin 3) (v 2) := by
  let s0 : Fin 3 → Multiplicative (ZMod 2) := Pi.mulSingle (0 : Fin 3) (v 0)
  let s1 : Fin 3 → Multiplicative (ZMod 2) := Pi.mulSingle (1 : Fin 3) (v 1)
  let s2 : Fin 3 → Multiplicative (ZMod 2) := Pi.mulSingle (2 : Fin 3) (v 2)
  change v = s0 * s1 * s2
  ext j
  fin_cases j <;> (change v _ = s0 _ * s1 _ * s2 _; simp [s0, s1, s2])

private lemma socle_elemAbelianRankThree :
    Subgroup.socle (Fin 3 → Multiplicative (ZMod 2)) = ⊤ := by
  let V := Fin 3 → Multiplicative (ZMod 2)
  have hallC₂ : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  rw [eq_top_iff]; intro v _
  have hmin : ∀ i : Fin 3,
      PaperLib.Subgroup.IsMinimalNormal
        (Subgroup.zpowers (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)) : V)) :=
    fun i ↦ by
      let g : V := Pi.mulSingle i (Multiplicative.ofAdd 1)
      have hne1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
      have hfact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hcard_g : Nat.card (Subgroup.zpowers g) = 2 := (Nat.card_zpowers g).trans <|
        orderOf_eq_prime (by simpa [sq] using elemAbelianRankThree_mul_self g) fun h1 ↦ by
          have hi : g i = 1 := congrFun h1 i
          simp only [g, Pi.mulSingle_eq_same] at hi
          exact hne1 hi
      refine ⟨Subgroup.normal_of_isMulCommutative _,
        fun hbot ↦ by rw [hbot, Subgroup.card_bot] at hcard_g; omega, fun K _ hK ↦ ?_⟩
      have hdvd := Subgroup.card_dvd_of_le hK
      rw [hcard_g] at hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact Or.inl (Subgroup.eq_bot_of_card_eq K h1)
      · exact Or.inr (Subgroup.eq_of_le_of_card_ge hK (by rw [hcard_g, h2]))
  have hm : ∀ i : Fin 3, (Pi.mulSingle i (v i) : V) ∈ Subgroup.socle V := fun i ↦ by
    rcases hallC₂ (v i) with h0 | h1
    · rw [h0, Pi.mulSingle_one]; exact Subgroup.one_mem _
    · rw [h1]; exact Subgroup.le_socle_of_isMinimalNormal (hmin i) (Subgroup.mem_zpowers _)
  rw [elemAbelianRankThree_eq_mulSingle_prod v]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hm 0) (hm 1)) (hm 2)

private lemma natCard_closure_pair_le_four_elemAbelianRankThree
    (u w : Fin 3 → Multiplicative (ZMod 2)) :
    Nat.card (Subgroup.closure ({u, w} : Set (Fin 3 → Multiplicative (ZMod 2)))) ≤ 4 := by
  let V := Fin 3 → Multiplicative (ZMod 2)
  have hu := elemAbelianRankThree_mul_self u
  have hw := elemAbelianRankThree_mul_self w
  let ψ : Bool × Bool → V := fun p ↦ (if p.1 then u else 1) * (if p.2 then w else 1)
  let K : Subgroup V :=
    { carrier := Set.range ψ
      one_mem' := ⟨(false, false), by simp [ψ]⟩
      mul_mem' := by
        rintro _ _ ⟨⟨b₁, b₂⟩, rfl⟩ ⟨⟨c₁, c₂⟩, rfl⟩; refine ⟨(xor b₁ c₁, xor b₂ c₂), ?_⟩
        dsimp only [ψ]; rw [mul_mul_mul_comm]; congr 1
        · cases b₁ <;> cases c₁ <;> simp [hu]
        · cases b₂ <;> cases c₂ <;> simp [hw]
      inv_mem' := by
        rintro _ ⟨⟨b₁, b₂⟩, rfl⟩; refine ⟨(b₁, b₂), ?_⟩
        have hui := inv_eq_of_mul_eq_one_right hu
        have hwi := inv_eq_of_mul_eq_one_right hw
        cases b₁ <;> cases b₂ <;> simp [ψ, mul_inv_rev, hui, hwi, mul_comm] }
  have hleK : Subgroup.closure ({u, w} : Set V) ≤ K := by
    rw [Subgroup.closure_le]; rintro x (rfl | rfl)
    · exact ⟨(true, false), by simp [ψ]⟩
    · exact ⟨(false, true), by simp [ψ]⟩
  have hsurj : Function.Surjective (fun p : Bool × Bool ↦ (⟨ψ p, ⟨p, rfl⟩⟩ : K)) :=
    fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩
  have h4 : Nat.card (Bool × Bool) = 4 := by rw [Nat.card_eq_fintype_card]; decide
  exact (Subgroup.card_le_of_le hleK).trans ((Nat.card_le_card_of_surjective _ hsurj).trans_eq h4)

/-- **Non-almost-simple counterexample for `Group.SatisfiesDetomiLucchiniProbBound`**: the
elementary abelian $2$-group `Fin 3 → Multiplicative (ZMod 2)` of order $8$ has
$\mathrm{Soc}(V) = \top$ and $d_1(V) = 3$, yet at $l = 1$ and $d = 3$ at most
$7 \cdot 6 \cdot 7 = 294$ (in fact $|\mathrm{GL}_3(2)| = 168$) of the $8^3 = 512$ triples generate
$V$, so $90 \cdot |\mathcal{G}| \le 26460 < 27136 = 53 \cdot 8^3$. -/
theorem not_satisfiesDetomiLucchiniProbBound_fin_three_pi_zmod_two :
    ¬ SatisfiesDetomiLucchiniProbBound (Fin 3 → Multiplicative (ZMod 2)) := by
  classical
  let C₂ := Multiplicative (ZMod 2)
  let V := Fin 3 → C₂
  have hallC₂ : ∀ x : C₂, x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  have hcardV : Nat.card V = 8 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num
  let b : Fin 3 → V := fun i ↦ Pi.mulSingle i (Multiplicative.ofAdd 1)
  have hcl_b : Subgroup.closure (insert (1 : V) (Set.range b)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hmem : ∀ i : Fin 3, (Pi.mulSingle i (v i) : V) ∈
        Subgroup.closure (insert (1 : V) (Set.range b)) := fun i ↦ by
      rcases hallC₂ (v i) with h0 | h1
      · rw [h0, Pi.mulSingle_one]; exact Subgroup.one_mem _
      · rw [h1]; exact Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rw [elemAbelianRankThree_eq_mulSingle_prod v]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hmem 0) (hmem 1)) (hmem 2)
  have hrel_b : minRelGenerators V {(1 : V)} ≤ 3 :=
    (minRelGenerators_le_iff {(1 : V)} 3).mpr ⟨b, by rwa [Set.singleton_union]⟩
  intro hDL
  have hbound : 53 * (Nat.card (Subgroup.socle V)) ^ 3 ≤
      90 * Nat.card {n : Fin 3 → Subgroup.socle V //
        Subgroup.closure (insert (1 : V) (Set.range fun i ↦ b i * (n i : V))) = ⊤} :=
    hDL 1 3 (by decide) hrel_b b hcl_b
  have hcardSoc : Nat.card (Subgroup.socle V) = 8 := by
    rw [socle_elemAbelianRankThree, Subgroup.card_top, hcardV]
  rw [hcardSoc] at hbound
  have hbad : ∀ c : Fin 3 → V, Subgroup.closure (insert (1 : V) (Set.range c)) = ⊤ →
      c 0 ≠ 1 ∧ (c 1 ≠ 1 ∧ c 1 ≠ c 0) ∧ c 2 ≠ 1 := by
    intro c htop
    have hnot2 : ∀ u w : V, ¬ (insert (1 : V) (Set.range c) ⊆
        (Subgroup.closure ({u, w} : Set V) : Set V)) := fun u w hsub ↦ by
      have hle_top : (⊤ : Subgroup V) ≤ Subgroup.closure ({u, w} : Set V) := by
        rw [← htop]; exact (Subgroup.closure_le _).mpr hsub
      have hc := Subgroup.card_le_of_le hle_top
      rw [Subgroup.card_top, hcardV] at hc
      exact absurd (hc.trans (natCard_closure_pair_le_four_elemAbelianRankThree u w)) (by decide)
    have hsub : ∀ u w : V, c 0 ∈ ({1, u, w} : Set V) → c 1 ∈ ({1, u, w} : Set V) →
        c 2 ∈ ({1, u, w} : Set V) →
        insert (1 : V) (Set.range c) ⊆ (Subgroup.closure ({u, w} : Set V) : Set V) := by
      intro u w h0 h1 h2 x hx
      have hm : ∀ y : V, y ∈ ({1, u, w} : Set V) → y ∈ Subgroup.closure ({u, w} : Set V) := by
        rintro y (rfl | rfl | rfl)
        · exact Subgroup.one_mem _
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
      rcases hx with rfl | ⟨i, rfl⟩
      · exact Subgroup.one_mem _
      · fin_cases i <;> [exact hm _ h0; exact hm _ h1; exact hm _ h2]
    exact ⟨fun h0 ↦ hnot2 (c 1) (c 2) (hsub _ _ (by simp [h0]) (by simp) (by simp)),
      ⟨fun h1 ↦ hnot2 (c 0) (c 2) (hsub _ _ (by simp) (by simp [h1]) (by simp)),
       fun h10 ↦ hnot2 (c 0) (c 2) (hsub _ _ (by simp) (by simp [h10]) (by simp))⟩,
      fun h2 ↦ hnot2 (c 0) (c 1) (hsub _ _ (by simp) (by simp) (by simp [h2]))⟩
  let T := Σ x : {v : V // v ≠ 1}, {v : V // v ≠ 1 ∧ v ≠ x.1} × {v : V // v ≠ 1}
  let inj : {n : Fin 3 → Subgroup.socle V //
      Subgroup.closure (insert (1 : V) (Set.range fun i ↦ b i * (n i : V))) = ⊤} → T :=
    fun ⟨n, hn⟩ ↦ let h := hbad (fun i ↦ b i * (n i : V)) hn
      ⟨⟨b 0 * (n 0 : V), h.1⟩, ⟨b 1 * (n 1 : V), h.2.1⟩, ⟨b 2 * (n 2 : V), h.2.2⟩⟩
  have hinj : Function.Injective inj := fun ⟨n₁, _⟩ ⟨n₂, _⟩ heq ↦ Subtype.ext <| funext fun i ↦ by
    fin_cases i
    · exact Subtype.ext (mul_left_cancel (congrArg (fun t : T ↦ t.1.1) heq))
    · exact Subtype.ext (mul_left_cancel (congrArg (fun t : T ↦ t.2.1.1) heq))
    · exact Subtype.ext (mul_left_cancel (congrArg (fun t : T ↦ t.2.2.1) heq))
  have hV8 : Fintype.card V = 8 := by rwa [← Nat.card_eq_fintype_card]
  have hcard_ne1 : Fintype.card {v : V // v ≠ 1} = 7 := by
    change Fintype.card {v : V // ¬ v = 1} = 7
    rw [Fintype.card_subtype_compl, hV8, Fintype.card_unique]
  have hcard_ne2 : ∀ u : {v : V // v ≠ 1}, Fintype.card {v : V // v ≠ 1 ∧ v ≠ u.1} = 6 :=
    fun u ↦ by
      let S : Finset V := {1, u.1}
      have hor : Fintype.card {v : V // v = 1 ∨ v = u.1} = 2 :=
        (Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp [S])).trans
          ((Fintype.card_coe S).trans (Finset.card_pair u.2.symm))
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ not_or.symm),
        Fintype.card_subtype_compl, hV8, hor]
  have hcardT : Nat.card T = 294 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [Fintype.card_prod, hcard_ne2, hcard_ne1]
  have hle294 := (Nat.card_le_card_of_injective inj hinj).trans_eq hcardT
  omega

/-! ### 3. Lucchini–Menegazzo relative rank bound -/

/-- **Lucchini–Menegazzo relative rank property**: for every $t \ge 3$ and every $t$-tuple
$b : \mathrm{Fin}\,t \to L$ generating $L$ modulo $\mathrm{Soc}(L)$, the relative generator count
$d_{b_{t-1}}(L)$ (`minRelGenerators L {b ⟨t - 1, _⟩}`) is at most $t - 1$. -/
def SatisfiesLucchiniMenegazzoRelRank (L : Type*) [Group L] : Prop :=
  ∀ (t : ℕ) (ht : 3 ≤ t) (b : Fin t → L),
    Subgroup.closure (Set.range b) ⊔ Subgroup.socle L = ⊤ →
    minRelGenerators L {b ⟨t - 1, by omega⟩} ≤ t - 1

/-- Definitional equality unfolding `Group.SatisfiesLucchiniMenegazzoRelRank`. -/
theorem satisfiesLucchiniMenegazzoRelRank_def (L : Type*) [Group L] :
    SatisfiesLucchiniMenegazzoRelRank L = ∀ (t : ℕ) (ht : 3 ≤ t) (b : Fin t → L),
      Subgroup.closure (Set.range b) ⊔ Subgroup.socle L = ⊤ →
      minRelGenerators L {b ⟨t - 1, by omega⟩} ≤ t - 1 := rfl

@[simp, grind =]
theorem satisfiesLucchiniMenegazzoRelRank_iff {L : Type*} [Group L] :
    SatisfiesLucchiniMenegazzoRelRank L ↔ ∀ (t : ℕ) (ht : 3 ≤ t) (b : Fin t → L),
      Subgroup.closure (Set.range b) ⊔ Subgroup.socle L = ⊤ →
      minRelGenerators L {b ⟨t - 1, by omega⟩} ≤ t - 1 := Iff.rfl

private theorem SatisfiesLucchiniMenegazzoRelRank.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : SatisfiesLucchiniMenegazzoRelRank G) :
    SatisfiesLucchiniMenegazzoRelRank H := by
  intro t ht b hsup
  have hsup' : Subgroup.closure (Set.range (e.symm ∘ b)) ⊔ Subgroup.socle G = ⊤ := by
    have hm := congrArg (Subgroup.map e.symm.toMonoidHom) hsup
    rw [Subgroup.map_sup, MonoidHom.map_closure,
      Subgroup.map_top_of_surjective _ e.symm.surjective] at hm
    have hrng : (e.symm.toMonoidHom : H → G) '' Set.range b = Set.range (e.symm ∘ b) := by
      rw [← Set.range_comp]; rfl
    rwa [hrng, show (Subgroup.socle H).map e.symm.toMonoidHom = Subgroup.socle G from
      e.symm.map_socle] at hm
  have hrel := hG t ht (e.symm ∘ b) hsup'
  have heq := minRelGenerators_map e {e.symm (b ⟨t - 1, by omega⟩)}
  rw [Set.image_singleton, e.apply_symm_apply] at heq
  rwa [heq]

/-- `Group.SatisfiesLucchiniMenegazzoRelRank` is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.satisfiesLucchiniMenegazzoRelRank_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : SatisfiesLucchiniMenegazzoRelRank G ↔ SatisfiesLucchiniMenegazzoRelRank H :=
  ⟨SatisfiesLucchiniMenegazzoRelRank.of_mulEquiv e,
    SatisfiesLucchiniMenegazzoRelRank.of_mulEquiv e.symm⟩

/-- Coordinate-permutation elimination for `Group.SatisfiesLucchiniMenegazzoRelRank`: if $3 \le t$
and $b : \mathrm{Fin}\,t \to L$ generates $L$ modulo $\mathrm{Soc}(L)$, then
$d_{b_i}(L) \le t - 1$ holds at **every** coordinate $i : \mathrm{Fin}\,t$. -/
theorem SatisfiesLucchiniMenegazzoRelRank.minRelGenerators_le {L : Type*} [Group L]
    (hLM : SatisfiesLucchiniMenegazzoRelRank L) {t : ℕ} (ht : 3 ≤ t) {b : Fin t → L}
    (hsup : Subgroup.closure (Set.range b) ⊔ Subgroup.socle L = ⊤) (i : Fin t) :
    minRelGenerators L {b i} ≤ t - 1 := by
  classical
  let j : Fin t := ⟨t - 1, by omega⟩
  let σ : Equiv.Perm (Fin t) := Equiv.swap i j
  have hrng : Set.range (b ∘ σ) = Set.range b := σ.surjective.range_comp b
  have hrel := hLM t ht (b ∘ σ) (by rwa [hrng])
  simpa only [Function.comp_apply, σ, j, Equiv.swap_apply_right] using hrel

/-- Every $2$-generated group $L$ (`IsDGenerated L 2`) unconditionally satisfies
`Group.SatisfiesLucchiniMenegazzoRelRank`, since $d_x(L) \le d_\emptyset(L) \le 2 \le t - 1$ for
all $t \ge 3$. -/
theorem satisfiesLucchiniMenegazzoRelRank_of_isDGenerated_two {L : Type*} [Group L]
    (h2 : IsDGenerated L 2) : SatisfiesLucchiniMenegazzoRelRank L := by
  have hFG : FG L := exists_isDGenerated_iff_fg.mp ⟨2, h2⟩
  intro t ht b _
  rw [minRelGenerators_le_iff]
  exact (((isRelativelyDGenerated_empty_iff_isDGenerated L 2).mpr h2).mono_set
    (Set.empty_subset _)).mono (by omega)

/-- Positive witness: `Equiv.Perm (Fin 3)` is $2$-generated and therefore unconditionally satisfies
`Group.SatisfiesLucchiniMenegazzoRelRank`. -/
theorem satisfiesLucchiniMenegazzoRelRank_perm_fin_three :
    SatisfiesLucchiniMenegazzoRelRank (Equiv.Perm (Fin 3)) := by
  refine satisfiesLucchiniMenegazzoRelRank_of_isDGenerated_two <|
    isDGenerated_two_of_closure_pair (a := Equiv.swap 0 1) (b := Equiv.swap 0 2) ?_
  rw [eq_top_iff]; intro σ _
  have hmem : ∀ τ : Equiv.Perm (Fin 3),
      τ = 1 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 0 2 ∨ τ = Equiv.swap 0 1 * Equiv.swap 0 2 ∨
        τ = Equiv.swap 0 2 * Equiv.swap 0 1 ∨
        τ = Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 1 := by decide
  have ha : Equiv.swap (0 : Fin 3) 1 ∈
      Subgroup.closure ({Equiv.swap 0 1, Equiv.swap 0 2} : Set _) :=
    Subgroup.subset_closure (by simp)
  have hb : Equiv.swap (0 : Fin 3) 2 ∈
      Subgroup.closure ({Equiv.swap 0 1, Equiv.swap 0 2} : Set _) :=
    Subgroup.subset_closure (by simp)
  rcases hmem σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact ha
  · exact hb
  · exact Subgroup.mul_mem _ ha hb
  · exact Subgroup.mul_mem _ hb ha
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) ha

/-- Positive witness: the nonabelian simple group $A_5$ (`alternatingGroup (Fin 5)`) is
$2$-generated and therefore unconditionally satisfies `Group.SatisfiesLucchiniMenegazzoRelRank`. -/
theorem satisfiesLucchiniMenegazzoRelRank_alternatingGroup_fin_five :
    SatisfiesLucchiniMenegazzoRelRank (alternatingGroup (Fin 5)) := by
  refine satisfiesLucchiniMenegazzoRelRank_of_isDGenerated_two ?_
  let σ : alternatingGroup (Fin 5) :=
    ⟨finRotate 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let τ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 0 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  refine isDGenerated_two_of_closure_pair (a := σ) (b := τ) ?_
  let H := Subgroup.closure ({σ, τ} : Set (alternatingGroup (Fin 5)))
  have h5_dvd : 5 ∣ Nat.card H := by
    have hfact5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hσ : σ ∈ H := Subgroup.subset_closure (by simp)
    have hord : orderOf (⟨σ, hσ⟩ : H) = 5 :=
      (Subgroup.orderOf_mk σ hσ).trans <| (Subgroup.orderOf_mk _ _).trans <|
        orderOf_eq_prime (by ext i; fin_cases i <;> decide)
          fun h ↦ absurd (congrArg (fun f : Equiv.Perm (Fin 5) ↦ f 0) h) (by decide)
    have hdvd := orderOf_dvd_natCard (⟨σ, hσ⟩ : H)
    rwa [hord] at hdvd
  have h3_dvd : 3 ∣ Nat.card H := by
    have hfact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hτ : τ ∈ H := Subgroup.subset_closure (by simp)
    have hord : orderOf (⟨τ, hτ⟩ : H) = 3 :=
      (Subgroup.orderOf_mk τ hτ).trans <| (Subgroup.orderOf_mk _ _).trans <|
        orderOf_eq_prime (by ext i; fin_cases i <;> decide)
          fun h ↦ absurd (congrArg (fun f : Equiv.Perm (Fin 5) ↦ f 0) h) (by decide)
    have hdvd := orderOf_dvd_natCard (⟨τ, hτ⟩ : H)
    rwa [hord] at hdvd
  let Hperm : Subgroup (Equiv.Perm (Fin 5)) := H.map (alternatingGroup (Fin 5)).subtype
  have hcard_eq : Nat.card Hperm = Nat.card H :=
    Subgroup.card_map_of_injective (alternatingGroup (Fin 5)).subtype_injective
  have h5_perm : 5 ∣ Nat.card Hperm := by rwa [hcard_eq]
  have hmem := TauCeti.natCard_mem_of_five_dvd_natCard (Nat.card_fin 5) Hperm h5_perm
  have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hdvd60 : Nat.card H ∣ 60 := by rw [← hcardA5]; exact H.card_subgroup_dvd_card
  rw [hcard_eq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hcardH_60 : Nat.card H = 60 := by
    rcases hmem with h | h | h | h | h
    · rw [h] at h3_dvd; norm_num at h3_dvd
    · rw [h] at h3_dvd; norm_num at h3_dvd
    · rw [h] at h3_dvd; norm_num at h3_dvd
    · exact h
    · rw [h] at hdvd60; norm_num at hdvd60
  exact Subgroup.eq_top_of_card_eq H (hcardH_60.trans hcardA5.symm)

/-- **Non-monolithic counterexample for `Group.SatisfiesLucchiniMenegazzoRelRank`**: the
elementary abelian $2$-group `Fin 3 → Multiplicative (ZMod 2)` of rank $3$ has
$\mathrm{Soc}(V) = \top$, yet taking $b_i = 1$ at $t = 3$ gives
$\langle 1 \rangle \sqcup \mathrm{Soc}(V) = \top$ while $d_1(V) = 3 > 2 = t - 1$. -/
theorem not_satisfiesLucchiniMenegazzoRelRank_fin_three_pi_zmod_two :
    ¬ SatisfiesLucchiniMenegazzoRelRank (Fin 3 → Multiplicative (ZMod 2)) := by
  let V := Fin 3 → Multiplicative (ZMod 2)
  intro hLM
  obtain ⟨g, hg⟩ := (minRelGenerators_le_iff {(1 : V)} 2).mp
    (hLM 3 le_rfl (fun _ ↦ 1) (by rw [socle_elemAbelianRankThree, sup_top_eq]))
  have hsub : ({(1 : V)} ∪ Set.range g) ⊆ (Subgroup.closure ({g 0, g 1} : Set V) : Set V) := by
    rintro x (hx | ⟨i, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hx]; exact Subgroup.one_mem _
    · fin_cases i <;> exact Subgroup.subset_closure (by simp)
  have hle_top : (⊤ : Subgroup V) ≤ Subgroup.closure ({g 0, g 1} : Set V) := by
    rw [← hg]; exact (Subgroup.closure_le _).mpr hsub
  have hc := Subgroup.card_le_of_le hle_top
  have hcardV : Nat.card V = 8 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num
  rw [Subgroup.card_top, hcardV] at hc
  exact absurd (hc.trans (natCard_closure_pair_le_four_elemAbelianRankThree (g 0) (g 1)))
    (by decide)

end Group
