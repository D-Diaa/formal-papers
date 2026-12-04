module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
public import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
public import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrderCorollaries.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.QuasisimpleCover

import PaperLib.Meta.Megatheorem

/-!
# Semisimple-Socle Direct Products and Odd-Order / CFSG / Schreier Corollaries

Builds on `PaperLib.GroupTheory.FiniteSimpleGroup.OddOrderCorollaries.Basic`, `Classification`,
`OddOrder`, and `QuasisimpleCover` to establish:

1. **Semisimple socle direct-product decomposition (under standard Lean axioms)**:
   `PaperLib.Subgroup.IsMinimalNormal.exists_fin_pow_simple_of_solvableRadical_eq_bot` and
   `Subgroup.exists_socle_mulEquiv_pi_simple_of_solvableRadical_eq_bot`.
2. **Unconditional Feit–Thompson Odd Order `@[megatheorem_corollary]` consequences**:
   characteristic abelian series, involutions in finite nonabelian simple groups, non-perfectness
   and $|G^{\mathrm{ab}}| \ge 3$, odd-prime elementary abelian minimal normal subgroups and chief
   factors, odd-prime cyclic composition factors, and Hall subgroups (`Subgroup.IsHallSubgroup`,
   $p'$-Hall subgroups, and conjugacy of Hall subgroups of equal order).
3. **Unconditional CFSG + Schreier almost-simple and semisimple-socle `@[megatheorem_corollary]`
   consequences**: CFSG identification and even order for finite almost simple groups and their
   socles, CFSG identification of the unique nonabelian composition factor of a finite almost
   simple group, direct-power and direct-product CFSG decompositions of minimal normal subgroups
   and `Subgroup.socle G` when $\mathrm{Sol}(G) = \bot$, and faithful conjugation embedding of
   $G / \mathrm{Sol}(G)$ into $\mathrm{Aut}(\prod_i c_i.\mathrm{Group})$ for every non-solvable
   finite group $G$.
4. **Under standard Lean axioms, concrete witnesses**: active positive and negative witnesses on
   $\mathrm{Multiplicative}(\mathbb{Z}/15\mathbb{Z})$, $\mathrm{DihedralGroup}(3)$, $A_5$, and
   $\mathrm{Sym}(5)$.

## Main declarations

- `PaperLib.Subgroup.IsMinimalNormal.exists_fin_pow_simple_of_solvableRadical_eq_bot`,
  `Subgroup.exists_socle_mulEquiv_pi_simple_of_solvableRadical_eq_bot`.
- `Group.hasCharAbelianSeries_of_odd_natCard`,
  `Group.IsNonabelianSimple.exists_ne_one_mul_self_eq_one`,
  `Group.commutator_ne_top_of_odd_natCard`, `Group.not_isPerfect_of_odd_natCard`,
  `Group.three_le_natCard_abelianization_of_odd_natCard`,
  `PaperLib.Subgroup.IsMinimalNormal.exists_elementaryAbelian_odd_prime_of_odd_natCard`,
  `PaperLib.NormalSubgroup.IsChiefStep.exists_elementaryAbelian_odd_prime_of_odd_natCard`,
  `CompositionSeries.isPrimeCyclicSimple_stepFactor_of_odd_natCard`,
  `Group.exists_isHallSubgroup_of_odd_natCard`,
  `Group.exists_isHallSubgroup_compl_prime_of_odd_natCard`,
  `Group.exists_conj_smul_eq_of_isHallSubgroup_of_odd_natCard`.
- `Group.IsAlmostSimple.exists_cfsgIndex_socle`, `Group.IsAlmostSimple.even_natCard`,
  `Group.IsAlmostSimple.sixty_le_natCard`, `Group.IsAlmostSimple.exists_ne_one_mul_self_eq_one`,
  `Group.IsAlmostSimple.exists_cfsgIndex_unique_nonabelian_compositionFactor`,
  `PaperLib.Subgroup.IsMinimalNormal.exists_cfsgIndex_fin_pow_of_solvableRadical_eq_bot`,
  `Subgroup.exists_socle_mulEquiv_pi_cfsgIndex_of_solvableRadical_eq_bot`,
  `Subgroup.exists_semisimple_socle_cfsgIndex_of_not_isSolvable`.
- `Group.hasCharAbelianSeries_multiplicative_zmod_fifteen`,
  `DihedralGroup.hasCharAbelianSeries_and_exists_involution_three`,
  `alternatingGroup.not_hasCharAbelianSeries_and_six_le_natCard_fin_five`,
  `Equiv.Perm.not_hasCharAbelianSeries_and_even_natCard_fin_five`.
-/

@[expose] public section

open scoped commutatorElement Pointwise IsMulCommutative

universe u

/-! ### 2. Under standard Lean axioms, direct-product decomposition of semisimple socles -/

section SemisimpleSocleDirectProduct

private lemma comm_of_normal_of_inf_eq_bot {G : Type*} [Group G] {K M : Subgroup G}
    [hK : K.Normal] [hM : M.Normal] (hinf : K ⊓ M = ⊥) {x y : G} (hx : x ∈ K) (hy : y ∈ M) :
    x * y = y * x := by
  have hcomm : ⁅K, M⁆ = ⊥ :=
    le_bot_iff.mp (hinf ▸ le_inf (Subgroup.commutator_le_left K M)
      (Subgroup.commutator_le_right K M))
  exact (Subgroup.mem_centralizer_iff.mp
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm hx) y hy).symm

private noncomputable def mulEquivSupOfNormalInfEqBot {G : Type*} [Group G] {K M : Subgroup G}
    [K.Normal] [M.Normal] (hinf : K ⊓ M = ⊥) : (↥K × ↥M) ≃* ↥(K ⊔ M) :=
  MulEquiv.ofBijective
    ({ toFun := fun p ↦ ⟨p.1.1 * p.2.1,
         mul_mem (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
       map_one' := Subtype.ext (mul_one 1)
       map_mul' := fun p q ↦ Subtype.ext <| by
         have hc := comm_of_normal_of_inf_eq_bot hinf q.1.2 p.2.2
         change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
         calc (p.1.1 * q.1.1) * (p.2.1 * q.2.1)
             = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
           _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [hc]
           _ = (p.1.1 * p.2.1) * (q.1.1 * q.2.1) := by group } : (↥K × ↥M) →* ↥(K ⊔ M))
    ⟨by
      rintro ⟨x, y⟩ ⟨x', y'⟩ hEq
      have hval : x.1 * y.1 = x'.1 * y'.1 := congrArg Subtype.val hEq
      have hkm : x'.1⁻¹ * x.1 = y'.1 * y.1⁻¹ := by
        calc x'.1⁻¹ * x.1 = x'.1⁻¹ * (x.1 * y.1) * y.1⁻¹ := by group
          _ = x'.1⁻¹ * (x'.1 * y'.1) * y'.1⁻¹ * (y'.1 * y.1⁻¹) := by rw [hval]; group
          _ = y'.1 * y.1⁻¹ := by group
      have h1 : x'.1⁻¹ * x.1 = 1 :=
        Subgroup.mem_bot.mp (hinf ▸ ⟨K.mul_mem (K.inv_mem x'.2) x.2,
          hkm.symm ▸ M.mul_mem y'.2 (M.inv_mem y.2)⟩)
      exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp h1).symm)
        (Subtype.ext (mul_inv_eq_one.mp (hkm.symm.trans h1)).symm),
     by
      rintro ⟨z, hz⟩
      obtain ⟨k, hk, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hz
      exact ⟨(⟨k, hk⟩, ⟨m, hm⟩), rfl⟩⟩

private def consConstPiEquiv (A : Type*) [Group A] (s : ℕ) :
    (A × (Fin s → A)) ≃* (Fin (s + 1) → A) where
  toFun p := Fin.cons p.1 p.2
  invFun g := (g 0, fun i ↦ g i.succ)
  left_inv p := by ext <;> rfl
  right_inv g := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
  map_mul' p q := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j

private def consSubgroupPiEquiv {G : Type*} [Group G] {m : ℕ} (K : Subgroup G)
    (L : Fin m → Subgroup G) :
    (↥K × ∀ i : Fin m, ↥(L i)) ≃*
      ∀ j : Fin (m + 1), ↥(Fin.cons (α := fun _ ↦ Subgroup G) K L j) where
  toFun p := Fin.cons p.1 p.2
  invFun g := (g 0, fun i ↦ g i.succ)
  left_inv p := by ext <;> rfl
  right_inv g := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
  map_mul' p q := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j

private def unconsSubgroupPiEquiv {G : Type*} [Group G] {m : ℕ} (L : Fin (m + 1) → Subgroup G) :
    (∀ j : Fin (m + 1), ↥(L j)) ≃* (↥(L 0) × ∀ i : Fin m, ↥(L i.succ)) where
  toFun g := (g 0, fun i ↦ g i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv g := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
  right_inv p := by ext <;> rfl
  map_mul' p q := by ext <;> rfl

private lemma prodSubgroupPiDecomposition {G : Type*} [Group G] :
    ∀ (a b : ℕ) (L₁ : Fin a → Subgroup G) (L₂ : Fin b → Subgroup G),
      (∀ i, Group.IsNonabelianSimple ↥(L₁ i)) →
      (∀ j, Group.IsNonabelianSimple ↥(L₂ j)) →
      ∃ (m : ℕ) (L : Fin m → Subgroup G),
        (∀ k, Group.IsNonabelianSimple ↥(L k)) ∧
          Nonempty (((∀ i : Fin a, ↥(L₁ i)) × (∀ j : Fin b, ↥(L₂ j))) ≃*
            ∀ k : Fin m, ↥(L k))
  | 0, b, L₁, L₂, _, h₂ =>
      ⟨b, L₂, h₂, ⟨{
        toFun := fun p ↦ p.2
        invFun := fun g ↦ (fun i ↦ i.elim0, g)
        left_inv := fun p ↦ Prod.ext (funext fun i ↦ i.elim0) rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }⟩⟩
  | a + 1, b, L₁, L₂, h₁, h₂ => by
      obtain ⟨m', L', hL', ⟨e'⟩⟩ :=
        prodSubgroupPiDecomposition a b (fun i ↦ L₁ i.succ) L₂ (fun i ↦ h₁ i.succ) h₂
      let eSplit : ((∀ i : Fin (a + 1), ↥(L₁ i)) × (∀ j : Fin b, ↥(L₂ j))) ≃*
          (↥(L₁ 0) × ((∀ i : Fin a, ↥(L₁ i.succ)) × (∀ j : Fin b, ↥(L₂ j)))) :=
        (MulEquiv.prodCongr (unconsSubgroupPiEquiv L₁) (MulEquiv.refl _)).trans MulEquiv.prodAssoc
      let eTot := eSplit.trans ((MulEquiv.prodCongr (MulEquiv.refl _) e').trans
        (consSubgroupPiEquiv (L₁ 0) L'))
      exact ⟨m' + 1, Fin.cons (α := fun _ ↦ Subgroup G) (L₁ 0) L',
        fun k ↦ Fin.cases (h₁ 0) (fun i ↦ hL' i) k, ⟨eTot⟩⟩

private lemma iSup_conjNormal_eq_top {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hN : PaperLib.Subgroup.IsMinimalNormal N) {T : Subgroup ↥N}
    (hT : PaperLib.Subgroup.IsMinimalNormal T) :
    (⨆ g : G, T.map (MulAut.conjNormal (H := N) g).toMonoidHom) = ⊤ := by
  let Q : Subgroup ↥N := ⨆ g : G, T.map (MulAut.conjNormal (H := N) g).toMonoidHom
  let Q' : Subgroup G := Q.map N.subtype
  have hTleQ : T ≤ Q := by
    have h1 : T.map (MulAut.conjNormal (H := N) (1 : G)).toMonoidHom = T := by
      rw [map_one]
      exact Subgroup.map_id T
    exact h1 ▸ le_iSup (fun g : G ↦ T.map (MulAut.conjNormal (H := N) g).toMonoidHom) 1
  have hQ'ne : Q' ≠ ⊥ := fun hbot ↦ hT.ne_bot (eq_bot_iff.mpr fun t ht ↦ by
    have ht1 : (t : G) = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨t, hTleQ ht, rfl⟩)
    exact Subgroup.mem_bot.mpr (Subtype.ext ht1))
  have hQ'norm : Q'.Normal := by
    have hInv : ∀ h : G, Q.map (MulAut.conjNormal (H := N) h).toMonoidHom ≤ Q := by
      intro h
      rw [Subgroup.map_iSup, iSup_le_iff]
      intro g
      have hcomp :
          (T.map (MulAut.conjNormal (H := N) g).toMonoidHom).map
            (MulAut.conjNormal (H := N) h).toMonoidHom =
          T.map (MulAut.conjNormal (H := N) (h * g)).toMonoidHom := by
        rw [Subgroup.map_map]
        congr 1
        ext x
        simp [map_mul]
      exact hcomp ▸ le_iSup (fun k : G ↦ T.map (MulAut.conjNormal (H := N) k).toMonoidHom) (h * g)
    refine ⟨fun x hx h ↦ ?_⟩
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨MulAut.conjNormal h q, hInv h ⟨q, hq, rfl⟩, rfl⟩
  have hQ'eq : Q' = N :=
    (hN.eq_bot_or_eq_self hQ'norm (Subgroup.map_subtype_le Q)).resolve_left hQ'ne
  exact top_unique fun x _ ↦ by
    have hxMem : (x : G) ∈ Q' := hQ'eq.symm ▸ x.2
    obtain ⟨q, hq, hqx⟩ := Subgroup.mem_map.mp hxMem
    exact Subtype.ext hqx ▸ hq

private lemma natCard_subgroup_lt_of_lt {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (h : A < B) : Nat.card ↥A < Nat.card ↥B := by
  have : Nontrivial (↥B ⧸ A.subgroupOf B) :=
    QuotientGroup.nontrivial_iff.mpr
      (by rw [Ne, Subgroup.subgroupOf_eq_top]; exact not_le_of_gt h)
  have hmul := Subgroup.card_mul_index (A.subgroupOf B)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.le).toEquiv] at hmul
  exact (lt_mul_of_one_lt_right Nat.card_pos
    (Subgroup.index_eq_card (A.subgroupOf B) ▸ Finite.one_lt_card)).trans_eq hmul

private lemma minimalNormal_finPow_step {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) {T : Subgroup ↥N}
    (hT : PaperLib.Subgroup.IsMinimalNormal T) :
    ∀ (d : ℕ) (P : Subgroup ↥N) [P.Normal] (s : ℕ),
      1 ≤ s → Nonempty (↥P ≃* (Fin s → ↥(T.map N.subtype))) →
      Nat.card ↥N - Nat.card ↥P ≤ d →
      ∃ s' : ℕ, 1 ≤ s' ∧ Nonempty (↥N ≃* (Fin s' → ↥(T.map N.subtype)))
  | d, P, hPn, s, hs, ⟨eP⟩, hd => by
      have : N.Normal := hN.normal
      by_cases hAll : ∀ g : G, T.map (MulAut.conjNormal (H := N) g).toMonoidHom ≤ P
      · have hTop : P = ⊤ :=
          top_unique ((iSup_conjNormal_eq_top hN hT).symm ▸ iSup_le hAll)
        exact ⟨s, hs, ⟨Subgroup.topEquiv.symm.trans ((MulEquiv.subgroupCongr hTop.symm).trans eP)⟩⟩
      · push Not at hAll
        obtain ⟨g, hgNot⟩ := hAll
        let Tg : Subgroup ↥N := T.map (MulAut.conjNormal (H := N) g).toMonoidHom
        have hTg : PaperLib.Subgroup.IsMinimalNormal Tg :=
          hT.map_mulEquiv (MulAut.conjNormal (H := N) g)
        have : Tg.Normal := hTg.normal
        have hInfBot : P ⊓ Tg = ⊥ :=
          (hTg.eq_bot_or_eq_self (Subgroup.normal_inf_normal P Tg) inf_le_right).resolve_right
            fun heq ↦ hgNot (inf_eq_right.mp heq)
        have hCardLt : Nat.card ↥P < Nat.card ↥(P ⊔ Tg) :=
          natCard_subgroup_lt_of_lt
            (lt_of_le_of_ne le_sup_left fun heq ↦ hgNot (le_sup_right.trans heq.symm.le))
        have hCardLe : Nat.card ↥(P ⊔ Tg) ≤ Nat.card ↥N :=
          Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card (P ⊔ Tg))
        cases d with
        | zero => omega
        | succ d' =>
            have hTgEquiv : ↥Tg ≃* ↥(T.map N.subtype) :=
              (T.equivMapOfInjective (MulAut.conjNormal (H := N) g).toMonoidHom
                (MulAut.conjNormal (H := N) g).injective).symm.trans
                (T.equivMapOfInjective N.subtype N.subtype_injective)
            let eP' : ↥(P ⊔ Tg) ≃* (Fin (s + 1) → ↥(T.map N.subtype)) :=
              (mulEquivSupOfNormalInfEqBot hInfBot).symm.trans
                ((MulEquiv.prodCongr eP hTgEquiv).trans
                  (MulEquiv.prodComm.trans (consConstPiEquiv _ s)))
            exact @minimalNormal_finPow_step G _ _ N hN T hT d' (P ⊔ Tg)
              (Subgroup.sup_normal P Tg) (s + 1) (by omega) ⟨eP'⟩ (by omega)

/-- **Under standard Lean axioms, direct-power decomposition of semisimple minimal normal
subgroups**: in any finite
group $G$ with $\mathrm{Sol}(G) = \bot$, every minimal normal subgroup $N$ is isomorphic to a
finite direct power `Fin s → ↥T` ($s \ge 1$) of a nonabelian simple subgroup $T \le G$. -/
theorem PaperLib.Subgroup.IsMinimalNormal.exists_fin_pow_simple_of_solvableRadical_eq_bot
    {G : Type*} [Group G] [Finite G] (hsol : Subgroup.solvableRadical G = ⊥) {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    ∃ (s : ℕ) (T : Subgroup G), 1 ≤ s ∧ Group.IsNonabelianSimple ↥T ∧
      Nonempty (↥N ≃* (Fin s → ↥T)) := by
  have : Group.IsCharacteristicallySimple ↥N := hN.isCharacteristicallySimple
  have : Nontrivial ↥N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.ne_bot
  obtain ⟨T, hT, _⟩ :=
    Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (G := ↥N) (K := ⊤) top_ne_bot
  have hTsimp : IsSimpleGroup ↥T :=
    Group.IsCharacteristicallySimple.isSimpleGroup_of_isMinimalNormal hT
  have : T.Normal := hT.normal
  let T' : Subgroup G := T.map N.subtype
  have eT : ↥T ≃* ↥T' := T.equivMapOfInjective N.subtype N.subtype_injective
  let e1 : ↥T ≃* (Fin 1 → ↥T') := eT.trans
    { toFun := fun x _ ↦ x, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl,
      right_inv := fun f ↦ funext fun i ↦ Subsingleton.elim 0 i ▸ rfl,
      map_mul' := fun _ _ ↦ rfl }
  obtain ⟨s, hs, ⟨eN⟩⟩ :=
    minimalNormal_finPow_step hN hT (Nat.card ↥N) T 1 le_rfl ⟨e1⟩ (by omega)
  have : IsSimpleGroup ↥T' := eT.symm.isSimpleGroup
  have hNotComm : ¬ IsMulCommutative ↥T' := fun hcomm ↦ by
    have hNcomm : IsMulCommutative ↥N := .of_comm fun x y ↦ eN.injective <| by
      rw [map_mul, map_mul]
      funext i
      exact hcomm.is_comm.comm _ _
    exact hN.not_isSolvable_of_solvableRadical_eq_bot hsol
      (Group.isSolvable_of_comm hNcomm.is_comm.comm)
  exact ⟨s, T', hs, ⟨hNotComm⟩, ⟨eN⟩⟩

private lemma socle_finPi_step {G : Type*} [Group G] [Finite G]
    (hsol : Subgroup.solvableRadical G = ⊥) :
    ∀ (d : ℕ) (P : Subgroup G) [P.Normal] (m : ℕ) (L : Fin m → Subgroup G),
      P ≤ Subgroup.socle G → (∀ i, Group.IsNonabelianSimple ↥(L i)) →
      Nonempty (↥P ≃* ∀ i : Fin m, ↥(L i)) →
      Nat.card ↥(Subgroup.socle G) - Nat.card ↥P ≤ d →
      ∃ (m' : ℕ) (L' : Fin m' → Subgroup G),
        (∀ i, Group.IsNonabelianSimple ↥(L' i)) ∧
          Nonempty (↥(Subgroup.socle G) ≃* ∀ i : Fin m', ↥(L' i))
  | d, P, hPn, m, L, hPle, hL, ⟨eP⟩, hd => by
      by_cases hAll : ∀ N : Subgroup G, PaperLib.Subgroup.IsMinimalNormal N → N ≤ P
      · have hEq : P = Subgroup.socle G := le_antisymm hPle (Subgroup.socle_le_iff.mpr hAll)
        exact ⟨m, L, hL, ⟨(MulEquiv.subgroupCongr hEq.symm).trans eP⟩⟩
      · push Not at hAll
        obtain ⟨N, hN, hNnot⟩ := hAll
        have : N.Normal := hN.normal
        have hInfBot : P ⊓ N = ⊥ :=
          (hN.eq_bot_or_eq_self (Subgroup.normal_inf_normal P N) inf_le_right).resolve_right
            fun heq ↦ hNnot (inf_eq_right.mp heq)
        have hP'le : P ⊔ N ≤ Subgroup.socle G :=
          sup_le hPle (Subgroup.le_socle_of_isMinimalNormal hN)
        have hCardLt : Nat.card ↥P < Nat.card ↥(P ⊔ N) :=
          natCard_subgroup_lt_of_lt
            (lt_of_le_of_ne le_sup_left fun heq ↦ hNnot (le_sup_right.trans heq.symm.le))
        have hCardLe : Nat.card ↥(P ⊔ N) ≤ Nat.card ↥(Subgroup.socle G) :=
          Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hP'le)
        cases d with
        | zero => omega
        | succ d' =>
            obtain ⟨s, T, _, hT, ⟨eN⟩⟩ :=
              hN.exists_fin_pow_simple_of_solvableRadical_eq_bot hsol
            obtain ⟨m₁, L₁, hL₁, ⟨eProd⟩⟩ :=
              prodSubgroupPiDecomposition m s L (fun _ ↦ T) hL (fun _ ↦ hT)
            let eP' : ↥(P ⊔ N) ≃* ∀ k : Fin m₁, ↥(L₁ k) :=
              (mulEquivSupOfNormalInfEqBot hInfBot).symm.trans
                ((MulEquiv.prodCongr eP eN).trans eProd)
            exact @socle_finPi_step G _ _ hsol d' (P ⊔ N) (Subgroup.sup_normal P N) m₁ L₁
              hP'le hL₁ ⟨eP'⟩ (by omega)

/-- **Under standard Lean axioms, direct-product decomposition of semisimple socles**: in any
finite group $G$ with
$\mathrm{Sol}(G) = \bot$, the socle $\mathrm{Soc}(G)$ is isomorphic to a finite direct product
`∀ i : Fin m, ↥(T i)` of nonabelian simple subgroups $T_i \le G$. -/
theorem Subgroup.exists_socle_mulEquiv_pi_simple_of_solvableRadical_eq_bot
    {G : Type*} [Group G] [Finite G] (hsol : Subgroup.solvableRadical G = ⊥) :
    ∃ (m : ℕ) (T : Fin m → Subgroup G),
      (∀ i, Group.IsNonabelianSimple ↥(T i)) ∧
        Nonempty (↥(Subgroup.socle G) ≃* ∀ i : Fin m, ↥(T i)) :=
  socle_finPi_step hsol (Nat.card ↥(Subgroup.socle G)) ⊥ 0 (fun i ↦ i.elim0) bot_le
    (fun i ↦ i.elim0)
    ⟨{ toFun := fun _ i ↦ i.elim0
       invFun := fun _ ↦ 1
       left_inv := fun x ↦ Subsingleton.elim _ x
       right_inv := fun _ ↦ funext fun i ↦ i.elim0
       map_mul' := fun _ _ ↦ funext fun i ↦ i.elim0 }⟩ (by omega)

end SemisimpleSocleDirectProduct

/-! ### 3. Unconditional Feit–Thompson Odd Order `@[megatheorem_corollary]` consequences -/

section OddOrderMegatheoremCorollaries

/-- Every finite group of odd cardinality admits a characteristic abelian series. -/
@[megatheorem_corollary]
theorem Group.hasCharAbelianSeries_of_odd_natCard {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) : Group.HasCharAbelianSeries G :=
  (Group.isSolvable_iff_hasCharAbelianSeries G).mp (Group.isSolvable_of_odd_natCard hodd)

/-- Every finite nonabelian simple group contains an involution ($g \ne 1$ with $g \cdot g = 1$). -/
@[megatheorem_corollary]
theorem Group.IsNonabelianSimple.exists_ne_one_mul_self_eq_one (T : Type u) [Group T] [Finite T]
    [Group.IsNonabelianSimple T] : ∃ g : T, g ≠ 1 ∧ g * g = 1 :=
  (Group.even_natCard_iff_exists_involution T).mp (Group.IsNonabelianSimple.even_natCard T)

/-- Every nontrivial finite group of odd cardinality has proper commutator subgroup
`commutator G ≠ ⊤`. -/
@[megatheorem_corollary]
theorem Group.commutator_ne_top_of_odd_natCard {G : Type u} [Group G] [Finite G] [Nontrivial G]
    (hodd : Odd (Nat.card G)) : commutator G ≠ ⊤ :=
  (Group.commutator_lt_top_and_three_le_natCard_quotient_of_odd_natCard hodd).1.ne

/-- No nontrivial finite group of odd cardinality is perfect. -/
@[megatheorem_corollary]
theorem Group.not_isPerfect_of_odd_natCard {G : Type u} [Group G] [Finite G] [Nontrivial G]
    (hodd : Odd (Nat.card G)) : ¬ Group.IsPerfect G :=
  fun hperf ↦ Group.commutator_ne_top_of_odd_natCard hodd hperf.commutator_eq_top

/-- Every nontrivial finite group of odd cardinality has abelianization of order at least $3$. -/
@[megatheorem_corollary]
theorem Group.three_le_natCard_abelianization_of_odd_natCard {G : Type u} [Group G] [Finite G]
    [Nontrivial G] (hodd : Odd (Nat.card G)) : 3 ≤ Nat.card (Group.Abelianization G) :=
  (Group.commutator_lt_top_and_three_le_natCard_quotient_of_odd_natCard hodd).2.1

/-- Every minimal normal subgroup $N$ of a finite group $G$ of odd cardinality is isomorphic to an
elementary abelian $p$-group `Fin d → Multiplicative (ZMod p)` for an odd prime $p$ and $d \ge 1$,
with $|N| = p^d$. -/
@[megatheorem_corollary]
theorem PaperLib.Subgroup.IsMinimalNormal.exists_elementaryAbelian_odd_prime_of_odd_natCard
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G)) {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    ∃ p d : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ d ∧ Nat.card ↥N = p ^ d ∧
      Nonempty (↥N ≃* (Fin d → Multiplicative (ZMod p))) := by
  have : Group.IsSolvable G := Group.isSolvable_of_odd_natCard hodd
  obtain ⟨p, d, hp, hd, hcard, heqv⟩ :=
    Subgroup.exists_elementaryAbelian_of_isMinimalNormal_of_isSolvable hN
  have hp_dvd_G : p ∣ Nat.card G :=
    (hcard ▸ dvd_pow_self p (by omega)).trans (Subgroup.card_subgroup_dvd_card N)
  exact ⟨p, d, hp, hodd.of_dvd_nat hp_dvd_G, hd, hcard, heqv⟩

/-- Every chief factor $N / M$ of a finite group $G$ of odd cardinality is isomorphic to an
elementary abelian $p$-group `Fin d → Multiplicative (ZMod p)` for an odd prime $p$ and $d \ge 1$,
with $|N / M| = p^d$. -/
@[megatheorem_corollary]
theorem PaperLib.NormalSubgroup.IsChiefStep.exists_elementaryAbelian_odd_prime_of_odd_natCard
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G)) {M N : PaperLib.NormalSubgroup G}
    (h : PaperLib.NormalSubgroup.IsChiefStep M N) :
    ∃ p d : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ d ∧
      Nat.card (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) = p ^ d ∧
      Nonempty ((↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) ≃*
        (Fin d → Multiplicative (ZMod p))) := by
  have : Group.IsSolvable G := Group.isSolvable_of_odd_natCard hodd
  obtain ⟨p, d, hp, hd, hcard, heqv⟩ := h.exists_elementaryAbelian_of_isSolvable
  have hQ_dvd_N :
      Nat.card (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) ∣ Nat.card ↥N.toSubgroup :=
    ⟨Nat.card ↥(M.toSubgroup.subgroupOf N.toSubgroup),
      Subgroup.card_eq_card_quotient_mul_card_subgroup _⟩
  have hp_dvd_G : p ∣ Nat.card G :=
    ((hcard ▸ dvd_pow_self p (by omega)).trans hQ_dvd_N).trans
      (Subgroup.card_subgroup_dvd_card N.toSubgroup)
  exact ⟨p, d, hp, hodd.of_dvd_nat hp_dvd_G, hd, hcard, heqv⟩

/-- Every composition factor `s.StepFactor i` of a finite group $G$ of odd cardinality is a
prime-order cyclic simple group of odd prime order. -/
@[megatheorem_corollary]
theorem CompositionSeries.isPrimeCyclicSimple_stepFactor_of_odd_natCard {G : Type u} [Group G]
    [Finite G] (hodd : Odd (Nat.card G)) (s : CompositionSeries (Subgroup G)) (i : Fin s.length) :
    Group.IsPrimeCyclicSimple (s.StepFactor i) ∧
      (Nat.card (s.StepFactor i)).Prime ∧ Odd (Nat.card (s.StepFactor i)) := by
  have : Group.IsSolvable G := Group.isSolvable_of_odd_natCard hodd
  have hcomm : IsMulCommutative (s.StepFactor i) := s.isMulCommutative_stepFactor_of_isSolvable i
  have hcyc : Group.IsPrimeCyclicSimple (s.StepFactor i) :=
    Group.isPrimeCyclicSimple_iff_isSimpleGroup_and_isMulCommutative.mpr ⟨inferInstance, hcomm⟩
  have hdvd_succ : Nat.card (s.StepFactor i) ∣ Nat.card ↥(s i.succ) :=
    ⟨Nat.card ↥((s i.castSucc).subgroupOf (s i.succ)),
      Subgroup.card_eq_card_quotient_mul_card_subgroup _⟩
  have hdvd_G : Nat.card (s.StepFactor i) ∣ Nat.card G :=
    hdvd_succ.trans (Subgroup.card_subgroup_dvd_card (s i.succ))
  exact ⟨hcyc, hcyc.prime_natCard, hodd.of_dvd_nat hdvd_G⟩

/-- Every finite group $G$ of odd cardinality admits a Hall subgroup (`Subgroup.IsHallSubgroup`)
that is a Hall $\pi$-subgroup for any set of natural numbers $\pi$. -/
@[megatheorem_corollary]
theorem Group.exists_isHallSubgroup_of_odd_natCard {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (π : Set ℕ) :
    ∃ H : Subgroup G, H.IsHallSubgroup ∧ H.IsHallPiSubgroup π := by
  obtain ⟨H, hH⟩ := Group.exists_isHallPiSubgroup_of_odd_natCard hodd π
  exact ⟨H, hH.isHallSubgroup, hH⟩

/-- Every finite group $G$ of odd cardinality admits a $p'$-Hall subgroup for every
$p \in \mathbb{N}$ (a Hall subgroup whose order is coprime to $p$ whenever $p$ is prime). -/
@[megatheorem_corollary]
theorem Group.exists_isHallSubgroup_compl_prime_of_odd_natCard {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (p : ℕ) :
    ∃ H : Subgroup G, H.IsHallSubgroup ∧ H.IsHallPiSubgroup {q : ℕ | q ≠ p} :=
  Group.exists_isHallSubgroup_of_odd_natCard hodd {q : ℕ | q ≠ p}

/-- Any two Hall subgroups of equal cardinality in a finite group $G$ of odd cardinality are
conjugate in $G$. -/
@[megatheorem_corollary]
theorem Group.exists_conj_smul_eq_of_isHallSubgroup_of_odd_natCard {G : Type u} [Group G]
    [Finite G] (hodd : Odd (Nat.card G)) {H₁ H₂ : Subgroup G}
    (h₁ : H₁.IsHallSubgroup) (h₂ : H₂.IsHallSubgroup) (hcard : Nat.card ↥H₁ = Nat.card ↥H₂) :
    ∃ g : G, MulAut.conj g • H₁ = H₂ := by
  have hpi₁ : H₁.IsHallPiSubgroup {p : ℕ | p ∣ Nat.card ↥H₁} := h₁.isHallPiSubgroup_setOf_dvd
  have hpi₂ : H₂.IsHallPiSubgroup {p : ℕ | p ∣ Nat.card ↥H₁} :=
    hcard ▸ h₂.isHallPiSubgroup_setOf_dvd
  exact Group.exists_conj_smul_eq_of_isHallPiSubgroup_of_odd_natCard hodd hpi₁ hpi₂

end OddOrderMegatheoremCorollaries

/-! ### 4. Unconditional CFSG and Schreier almost-simple and semisimple-socle corollaries -/

section CFSGAlmostSimpleAndSocleCorollaries

namespace Group.IsAlmostSimple

/-- For every finite almost simple group $A$, its socle $\mathrm{Soc}(A)$ is isomorphic to a
non-cyclic carrier `c.Group` on `TauCeti.CFSGIndex`, with even order $|\mathrm{Soc}(A)| \ge 60$. -/
@[megatheorem_corollary]
theorem exists_cfsgIndex_socle (A : Type u) [Group A] [Finite A] [Group.IsAlmostSimple A] :
    ∃ c : TauCeti.CFSGIndex,
      ¬ c.IsCyclicFamily ∧
        Nonempty (↥(Subgroup.socle A) ≃* c.Group) ∧
        60 ≤ Nat.card ↥(Subgroup.socle A) ∧
        Even (Nat.card ↥(Subgroup.socle A)) := by
  obtain ⟨c, hc, heqv⟩ :=
    TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple ↥(Subgroup.socle A)
  exact ⟨c, hc, heqv,
    TauCeti.sixty_le_natCard_of_isNonabelianSimple ↥(Subgroup.socle A),
    TauCeti.even_natCard_of_isNonabelianSimple ↥(Subgroup.socle A)⟩

/-- Every finite almost simple group has even cardinality. -/
@[megatheorem_corollary]
theorem even_natCard (A : Type u) [Group A] [Finite A] [Group.IsAlmostSimple A] :
    Even (Nat.card A) := by
  have hEvenS : Even (Nat.card ↥(Subgroup.socle A)) :=
    Group.IsNonabelianSimple.even_natCard ↥(Subgroup.socle A)
  exact even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp hEvenS).trans (Group.IsAlmostSimple.natCard_socle_dvd (G := A)))

/-- Unconditionally under standard Lean axioms, every finite almost simple group has cardinality
at least $60$. -/
theorem sixty_le_natCard (A : Type u) [Group A] [Finite A] [Group.IsAlmostSimple A] :
    60 ≤ Nat.card A :=
  (Group.IsNonabelianSimple.sixty_le_natCard ↥(Subgroup.socle A)).trans
    (Nat.le_of_dvd Nat.card_pos (Group.IsAlmostSimple.natCard_socle_dvd (G := A)))

/-- Every finite almost simple group contains an involution ($g \ne 1$ with $g \cdot g = 1$). -/
@[megatheorem_corollary]
theorem exists_ne_one_mul_self_eq_one (A : Type u) [Group A] [Finite A] [Group.IsAlmostSimple A] :
    ∃ g : A, g ≠ 1 ∧ g * g = 1 :=
  (Group.even_natCard_iff_exists_involution A).mp (Group.IsAlmostSimple.even_natCard A)

/-- In any composition series of a finite almost simple group $A$, there is a unique index whose
step factor is nonabelian, and this step factor is isomorphic to a non-cyclic carrier `c.Group` on
`TauCeti.CFSGIndex`. -/
@[megatheorem_corollary]
theorem exists_cfsgIndex_unique_nonabelian_compositionFactor {A : Type u} [Group A] [Finite A]
    [Group.IsAlmostSimple A] {s : CompositionSeries (Subgroup A)}
    (hs : Subgroup.IsCompositionSeries s) :
    ∃! i : Fin s.length,
      ¬ IsMulCommutative (s.StepFactor i) ∧
        ∃ c : TauCeti.CFSGIndex, ¬ c.IsCyclicFamily ∧ Nonempty (s.StepFactor i ≃* c.Group) := by
  obtain ⟨i₀, hi₀, huniq⟩ := Group.IsAlmostSimple.existsUnique_not_isMulCommutative_stepFactor hs
  obtain ⟨eSoc⟩ := Group.IsAlmostSimple.nonempty_stepFactor_mulEquiv_socle hs hi₀
  obtain ⟨c, hc, ⟨eC⟩, _, _⟩ := Group.IsAlmostSimple.exists_cfsgIndex_socle A
  exact ⟨i₀, ⟨hi₀, c, hc, ⟨eSoc.trans eC⟩⟩, fun j hj ↦ huniq j hj.1⟩

end Group.IsAlmostSimple

/-- **CFSG direct-power decomposition of semisimple minimal normal subgroups**: in any finite group
$G$ with $\mathrm{Sol}(G) = \bot$, every minimal normal subgroup $N$ is isomorphic to a finite
direct power `Fin s → c.Group` ($s \ge 1$) of a non-cyclic carrier on `TauCeti.CFSGIndex`. -/
@[megatheorem_corollary]
theorem PaperLib.Subgroup.IsMinimalNormal.exists_cfsgIndex_fin_pow_of_solvableRadical_eq_bot
    {G : Type u} [Group G] [Finite G] (hsol : Subgroup.solvableRadical G = ⊥) {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    ∃ (s : ℕ) (c : TauCeti.CFSGIndex),
      1 ≤ s ∧ ¬ c.IsCyclicFamily ∧ Nonempty (↥N ≃* (Fin s → c.Group)) := by
  obtain ⟨s, T, hs, hT, ⟨eN⟩⟩ := hN.exists_fin_pow_simple_of_solvableRadical_eq_bot hsol
  obtain ⟨c, hc, ⟨eT⟩⟩ := TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple ↥T
  exact ⟨s, c, hs, hc, ⟨eN.trans (MulEquiv.piCongrRight fun _ ↦ eT)⟩⟩

/-- **CFSG direct-product decomposition of semisimple socles**: in any finite group $G$ with
$\mathrm{Sol}(G) = \bot$, the socle $\mathrm{Soc}(G)$ is isomorphic to a finite direct product
`∀ i : Fin m, (cs i).Group` of non-cyclic carriers on `TauCeti.CFSGIndex`. -/
@[megatheorem_corollary]
theorem Subgroup.exists_socle_mulEquiv_pi_cfsgIndex_of_solvableRadical_eq_bot
    {G : Type u} [Group G] [Finite G] (hsol : Subgroup.solvableRadical G = ⊥) :
    ∃ (m : ℕ) (cs : Fin m → TauCeti.CFSGIndex),
      (∀ i, ¬ (cs i).IsCyclicFamily) ∧
        Nonempty (↥(Subgroup.socle G) ≃* ∀ i : Fin m, (cs i).Group) := by
  obtain ⟨m, T, hT, ⟨eSoc⟩⟩ :=
    Subgroup.exists_socle_mulEquiv_pi_simple_of_solvableRadical_eq_bot hsol
  have hcfsg : ∀ i : Fin m,
      ∃ c : TauCeti.CFSGIndex, ¬ c.IsCyclicFamily ∧ Nonempty (↥(T i) ≃* c.Group) :=
    fun i ↦
      have := hT i
      TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple ↥(T i)
  choose cs hcs heT using hcfsg
  exact ⟨m, cs, hcs, ⟨eSoc.trans (MulEquiv.piCongrRight fun i ↦ Classical.choice (heT i))⟩⟩

/-- **Faithful semisimple socle CFSG decomposition modulo the solvable radical**: for every
non-solvable finite group $G$, the socle of $\overline{G} = G / \mathrm{Sol}(G)$ is isomorphic via
$e$ to a nontrivial finite direct product `∀ i : Fin m, (cs i).Group` ($m \ge 1$) of non-cyclic
`TauCeti.CFSGIndex` carriers, and conjugation embeds $\overline{G}$ injectively into
$\mathrm{Aut}(\prod_i (cs\, i).\mathrm{Group})$. -/
@[megatheorem_corollary]
theorem Subgroup.exists_semisimple_socle_cfsgIndex_of_not_isSolvable
    {G : Type u} [Group G] [Finite G] (hnsolv : ¬ Group.IsSolvable G) :
    ∃ (m : ℕ) (cs : Fin m → TauCeti.CFSGIndex),
      1 ≤ m ∧ (∀ i, ¬ (cs i).IsCyclicFamily) ∧
        ∃ e : ↥(Subgroup.socle (G ⧸ Subgroup.solvableRadical G)) ≃*
            ∀ i : Fin m, (cs i).Group,
          Function.Injective
            ((MulAut.congr e).toMonoidHom.comp
              (Subgroup.socleConjHom (G ⧸ Subgroup.solvableRadical G))) := by
  have : Nontrivial (G ⧸ Subgroup.solvableRadical G) :=
    Subgroup.nontrivial_quotient_solvableRadical_of_not_isSolvable hnsolv
  obtain ⟨m, cs, hcs, ⟨e⟩⟩ :=
    Subgroup.exists_socle_mulEquiv_pi_cfsgIndex_of_solvableRadical_eq_bot
      (Subgroup.solvableRadical_quotient_solvableRadical_eq_bot (G := G))
  have hm : 1 ≤ m := by
    by_contra hm0
    obtain rfl : m = 0 := by omega
    obtain ⟨x, y, hxy⟩ := (Subgroup.nontrivial_iff_ne_bot _).mpr
      (Subgroup.socle_ne_bot_of_finite (G := G ⧸ Subgroup.solvableRadical G))
    exact hxy (e.injective (funext fun i ↦ i.elim0))
  exact ⟨m, cs, hm, hcs, e,
    (MulAut.congr e).injective.comp Subgroup.socleConjHom_quotient_solvableRadical_injective⟩

end CFSGAlmostSimpleAndSocleCorollaries

/-! ### 5. Under standard Lean axioms, concrete witnesses -/

section ConcreteWitnesses

/-- Under standard Lean axioms, odd-order witness:
$\mathrm{Multiplicative}(\mathbb{Z}/15\mathbb{Z})$ is nontrivial,
has odd cardinality $15$, admits a characteristic abelian series, and contains no involutions. -/
theorem Group.hasCharAbelianSeries_multiplicative_zmod_fifteen :
    Nontrivial (Multiplicative (ZMod 15)) ∧
      Odd (Nat.card (Multiplicative (ZMod 15))) ∧
      Group.HasCharAbelianSeries (Multiplicative (ZMod 15)) ∧
      ¬ ∃ g : Multiplicative (ZMod 15), g ≠ 1 ∧ g * g = 1 := by
  obtain ⟨hnt, hodd, hsolv⟩ := Group.odd_natCard_and_isSolvable_multiplicative_zmod_fifteen
  refine ⟨hnt, hodd, (Group.isSolvable_iff_hasCharAbelianSeries _).mp hsolv, fun hinv ↦ ?_⟩
  exact Nat.not_even_iff_odd.mpr hodd ((Group.even_natCard_iff_exists_involution _).mpr hinv)

/-- Under standard Lean axioms, nonabelian solvable witness: $\mathrm{DihedralGroup}(3)$ is
nontrivial, nonabelian,
admits a characteristic abelian series, has even cardinality $6$, and contains an involution. -/
theorem DihedralGroup.hasCharAbelianSeries_and_exists_involution_three :
    Nontrivial (DihedralGroup 3) ∧
      ¬ IsMulCommutative (DihedralGroup 3) ∧
      Group.HasCharAbelianSeries (DihedralGroup 3) ∧
      Even (Nat.card (DihedralGroup 3)) ∧
      ∃ g : DihedralGroup 3, g ≠ 1 ∧ g * g = 1 := by
  obtain ⟨hnt, hnc, hcard, hsolv⟩ := DihedralGroup.not_isMulCommutative_and_isSolvable_three
  have heven : Even (Nat.card (DihedralGroup 3)) := by rw [hcard]; exact ⟨3, rfl⟩
  exact ⟨hnt, hnc, (Group.isSolvable_iff_hasCharAbelianSeries _).mp hsolv, heven,
    (Group.even_natCard_iff_exists_involution _).mp heven⟩

/-- Under standard Lean axioms, nonabelian simple witness: $A_5$ admits no characteristic abelian
series, has
cardinality $\ge 6$, and contains an involution. -/
theorem alternatingGroup.not_hasCharAbelianSeries_and_six_le_natCard_fin_five :
    ¬ Group.HasCharAbelianSeries (alternatingGroup (Fin 5)) ∧
      6 ≤ Nat.card (alternatingGroup (Fin 5)) ∧
      ∃ g : alternatingGroup (Fin 5), g ≠ 1 ∧ g * g = 1 := by
  have heven : Even (Nat.card (alternatingGroup (Fin 5))) :=
    alternatingGroup.even_natCard_and_not_isSolvable_fin_five.2.1
  exact ⟨fun h ↦ alternatingGroup.not_isSolvable_fin_five
      ((Group.isSolvable_iff_hasCharAbelianSeries _).mpr h),
    Group.IsNonabelianSimple.six_le_natCard (alternatingGroup (Fin 5)),
    (Group.even_natCard_iff_exists_involution _).mp heven⟩

/-- Under standard Lean axioms, non-simple almost-simple witness: $\mathrm{Sym}(5)$ is almost
simple, admits no
characteristic abelian series, and has even cardinality $\ge 60$. -/
theorem Equiv.Perm.not_hasCharAbelianSeries_and_even_natCard_fin_five :
    Group.IsAlmostSimple (Equiv.Perm (Fin 5)) ∧
      ¬ Group.HasCharAbelianSeries (Equiv.Perm (Fin 5)) ∧
      Even (Nat.card (Equiv.Perm (Fin 5))) ∧
      60 ≤ Nat.card (Equiv.Perm (Fin 5)) := by
  have hcard : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  exact ⟨inferInstance,
    fun h ↦ Group.IsAlmostSimple.not_isSolvable (G := Equiv.Perm (Fin 5))
      ((Group.isSolvable_iff_hasCharAbelianSeries _).mpr h),
    by rw [hcard]; exact ⟨60, rfl⟩,
    by omega⟩

end ConcreteWitnesses
