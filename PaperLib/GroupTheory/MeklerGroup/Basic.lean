module

public import PaperLib.GroupTheory.MeklerGroup.Defs
public import PaperLib.GroupTheory.MeklerGroup.NiceGraph
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.Algebra.Field.ZMod

/-!
# Commutators, Center, Nilpotency, and Word Decomposition in Mekler Groups

This module establishes the fundamental algebraic structure of Mekler's group $H_p(\Gamma)$
associated to a simple graph $\Gamma = (V, E)$: the commutator formula over an odd prime $p$ and
the encoding of graph adjacency via commutation of canonical vertex generators; nilpotency of class
at most $2$ for arbitrary modulus $p$ and exact identification of the derived subgroup and center
under the distinct non-neighbor (or Mekler-nice) condition; canonical multiplicative group
isomorphisms identifying $\mathrm{Abelianization}(H_p(\Gamma))$, $Z(H_p(\Gamma))$, and
$H_p(\Gamma) / Z(H_p(\Gamma))$ with elementary abelian $p$-groups of finitely supported functions;
and the normal-form word decomposition of group elements in terms of vertex generators, implying
that $\{x_v \mid v \in V\}$ generates $H_p(\Gamma)$ for odd primes $p$.

## Main declarations

- `SimpleGraph.MeklerGroup.commutatorElement_eq`, `SimpleGraph.MeklerGroup.commute_iff`,
  `SimpleGraph.MeklerGroup.commute_tfae`, `SimpleGraph.MeklerGroup.commute_gen_gen_iff`:
  Exact cocycle commutator formula, general commutation criteria, and vertex-generator adjacency
  encoding in $H_p(\Gamma)$ for odd prime $p$.
- `SimpleGraph.MeklerGroup.commutator_eq_ker_abelianizationHom`,
  `SimpleGraph.MeklerGroup.instIsNilpotent`, `SimpleGraph.MeklerGroup.nilpotencyClass_le_two`,
  `SimpleGraph.MeklerGroup.nilpotencyClass_eq_two`, `SimpleGraph.MeklerGroup.center_eq_commutator`:
  Nilpotency of class at most $2$ (and exact class $2$ when $\Gamma$ has distinct non-adjacent
  vertices) and equality $Z(H_p(\Gamma)) = [H_p(\Gamma), H_p(\Gamma)] = \ker(\pi_{\mathrm{ab}})$.
- `SimpleGraph.MeklerGroup.abelianizationMulEquiv`, `SimpleGraph.MeklerGroup.centerMulEquiv`,
  `SimpleGraph.MeklerGroup.quotientCenterMulEquiv`: Canonical multiplicative group isomorphisms
  identifying $\mathrm{Abelianization}(H_p(\Gamma))$, $Z(H_p(\Gamma))$, and
  $H_p(\Gamma) / Z(H_p(\Gamma))$ with elementary abelian $p$-groups of finitely supported
  functions on $V$ and $\mathrm{NonEdgePair}(\Gamma)$.
- `SimpleGraph.MeklerGroup.exists_eq_ofFn_gen_pow_prod_mul_center`,
  `SimpleGraph.MeklerGroup.closure_range_gen`: Normal-form word decomposition over canonical
  residue exponents $0 < c_i < p$ and generation of $H_p(\Gamma)$ by $\{x_v \mid v \in V\}$.
-/

@[expose] public section

namespace SimpleGraph.MeklerGroup

open scoped commutatorElement

section CommutatorFormula

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

/-- For an odd prime $p$, the group commutator $\llbracket g, h \rrbracket = g h g^{-1} h^{-1}$ in
$H_p(\Gamma)$ equals $(0, \omega_\Gamma(g.\mathrm{ab}, h.\mathrm{ab}))$. -/
theorem commutatorElement_eq [Fact p.Prime] (hp : p ≠ 2) (g h : MeklerGroup p Γ) :
    ⁅g, h⁆ = ⟨0, nonEdgeCocycle Γ g.ab h.ab⟩ := by
  have hinv : g⁻¹ * h⁻¹ = (h * g)⁻¹ := (mul_inv_rev h g).symm
  have hcomm : ⁅g, h⁆ = (g * h) * (h * g)⁻¹ := by
    rw [commutatorElement_def, mul_assoc, hinv]
  rw [hcomm]
  refine MeklerGroup.ext ?_ ?_
  · ext u
    simp only [mul_ab, inv_ab, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.zero_apply]
    ring
  · have hcov : nonEdgeCocycle Γ (g.ab + h.ab) (-(h.ab + g.ab)) = 0 := by
      rw [add_comm h.ab g.ab, nonEdgeCocycle_neg_right, nonEdgeCocycle_self, neg_zero]
    simp only [mul_central, mul_ab, inv_central, inv_ab, hcov, smul_zero, add_zero]
    rw [nonEdgeCocycle_swap Γ g.ab h.ab, smul_neg]
    calc
      g.central + h.central + Ring.inverse (2 : ZMod p) • nonEdgeCocycle Γ g.ab h.ab +
          -(h.central + g.central + -(Ring.inverse (2 : ZMod p) • nonEdgeCocycle Γ g.ab h.ab))
        = (Ring.inverse (2 : ZMod p) + Ring.inverse (2 : ZMod p)) •
            nonEdgeCocycle Γ g.ab h.ab := by
          ext e
          simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]
          ring
      _ = nonEdgeCocycle Γ g.ab h.ab := by
          have h2 : (2 : ZMod p) ≠ 0 := by
            rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two]
            exact not_or.mpr ⟨(Fact.out : p.Prime).ne_one, hp⟩
          rw [Ring.inverse_eq_inv, ← two_mul, mul_inv_cancel₀ h2, one_smul]

/-- For an odd prime $p$, the group commutator $\llbracket g, h \rrbracket$ in $H_p(\Gamma)$
equals $\iota_Z(\omega_\Gamma(g.\mathrm{ab}, h.\mathrm{ab}))$. -/
lemma commutatorElement_eq_centerInclusionHom [Fact p.Prime] (hp : p ≠ 2)
    (g h : MeklerGroup p Γ) :
    ⁅g, h⁆ = centerInclusionHom p Γ (Multiplicative.ofAdd (nonEdgeCocycle Γ g.ab h.ab)) := by
  rw [commutatorElement_eq hp, centerInclusionHom_def, toAdd_ofAdd]

/-- For an odd prime $p$, the commutator $\llbracket g, h \rrbracket$ in $H_p(\Gamma)$ is trivial
if and only if the non-edge cocycle $\omega_\Gamma(g.\mathrm{ab}, h.\mathrm{ab})$ vanishes. -/
lemma commutatorElement_eq_one_iff [Fact p.Prime] (hp : p ≠ 2) (g h : MeklerGroup p Γ) :
    ⁅g, h⁆ = 1 ↔ nonEdgeCocycle Γ g.ab h.ab = 0 := by
  rw [commutatorElement_eq hp, MeklerGroup.ext_iff]
  simp

/-- For an odd prime $p$, two elements $g, h \in H_p(\Gamma)$ commute if and only if for every
pair of distinct non-adjacent vertices $u \ne v$ in $\Gamma$,
$g.\mathrm{ab}(u)\,h.\mathrm{ab}(v) = g.\mathrm{ab}(v)\,h.\mathrm{ab}(u)$. -/
theorem commute_iff [Fact p.Prime] (hp : p ≠ 2) (g h : MeklerGroup p Γ) :
    Commute g h ↔
      ∀ ⦃u v : V⦄, u ≠ v → ¬ Γ.Adj u v → g.ab u * h.ab v = g.ab v * h.ab u := by
  rw [← commutatorElement_eq_one_iff_commute, commutatorElement_eq_one_iff hp,
    nonEdgeCocycle_eq_zero_iff]

/-- For an odd prime $p$ and $g, h \in H_p(\Gamma)$, the four commutation conditions
$\llbracket g, h \rrbracket = 1$, $\mathrm{Commute}\,g\,h$,
$\omega_\Gamma(g.\mathrm{ab}, h.\mathrm{ab}) = 0$, and pointwise cross-product vanishing on
distinct non-adjacent vertices are equivalent. -/
theorem commute_tfae [Fact p.Prime] (hp : p ≠ 2) (g h : MeklerGroup p Γ) :
    List.TFAE
      [ ⁅g, h⁆ = 1,
        Commute g h,
        nonEdgeCocycle Γ g.ab h.ab = 0,
        ∀ ⦃u v : V⦄, u ≠ v → ¬ Γ.Adj u v → g.ab u * h.ab v = g.ab v * h.ab u ] := by
  tfae_have 1 ↔ 2 := commutatorElement_eq_one_iff_commute
  tfae_have 1 ↔ 3 := commutatorElement_eq_one_iff hp g h
  tfae_have 3 ↔ 4 := nonEdgeCocycle_eq_zero_iff Γ g.ab h.ab
  tfae_finish

/-- For distinct non-adjacent vertices $u \prec v$ under `WellOrderingRel` in $\Gamma$ and scalars
$c, d \in \mathbb{Z}/p\mathbb{Z}$, the non-edge cocycle $\omega_\Gamma(c\,e_u, d\,e_v)$ equals
$(c\,d)\,e_{\{u, v\}}$. -/
lemma nonEdgeCocycle_single_single_of_wellOrderingRel {u v : V} (c d : ZMod p)
    (huv : WellOrderingRel u v) (hnadj : ¬ Γ.Adj u v) :
    nonEdgeCocycle Γ (Finsupp.single u c) (Finsupp.single v d) =
      Finsupp.single (mkNonEdgePair (by rintro rfl; exact irrefl u huv) hnadj) (c * d) := by
  classical
  have hne : u ≠ v := fun h ↦ irrefl v (h ▸ huv)
  ext ⟨e, hdiag, hnedge⟩
  induction e using Sym2.ind with | _ a b =>
  simp only [nonEdgeCocycle_apply]
  by_cases heq : (s(a, b) : Sym2 V) = s(u, v)
  · have hsub : (⟨s(a, b), hdiag, hnedge⟩ : NonEdgePair Γ) = mkNonEdgePair hne hnadj := by
      ext1
      simpa using heq
    rw [hsub, Finsupp.single_eq_same]
    rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huv, hne, hne.symm]
  · have hsub : (⟨s(a, b), hdiag, hnedge⟩ : NonEdgePair Γ) ≠ mkNonEdgePair hne hnadj :=
      fun h ↦ heq (by simpa using congrArg Subtype.val h)
    rw [Finsupp.single_eq_of_ne hsub]
    have h1 : ¬ (a = u ∧ b = v) := fun ⟨rfl, rfl⟩ ↦ heq rfl
    have h2 : ¬ (b = u ∧ a = v) := fun ⟨rfl, rfl⟩ ↦ heq Sym2.eq_swap
    have hterm1 : (Finsupp.single u c a : ZMod p) * Finsupp.single v d b = 0 := by
      by_cases hau : a = u
      · have hbv : b ≠ v := fun hbv ↦ h1 ⟨hau, hbv⟩
        simp [hbv]
      · simp [hau]
    have hterm2 : (Finsupp.single u c b : ZMod p) * Finsupp.single v d a = 0 := by
      by_cases hbu : b = u
      · have hav : a ≠ v := fun hav ↦ h2 ⟨hbu, hav⟩
        simp [hav]
      · simp [hbu]
    by_cases hab : a = b
    · subst hab
      simp
    · rw [orientedCross_eq_zero_iff _ _ hab, hterm1, hterm2]

/-- For an odd prime $p$ and distinct non-adjacent vertices $u \prec v$ under `WellOrderingRel` in
$\Gamma$, the commutator $\llbracket x_u, x_v \rrbracket$ equals the central basis generator
$c_{\{u, v\}}$. -/
theorem commutatorElement_gen_of_wellOrderingRel [Fact p.Prime] (hp : p ≠ 2)
    {u v : V} (huv : WellOrderingRel u v) (hnadj : ¬ Γ.Adj u v) :
    ⁅gen p Γ u, gen p Γ v⁆ =
      commGen p Γ (mkNonEdgePair (by rintro rfl; exact irrefl u huv) hnadj) := by
  rw [commutatorElement_eq hp, gen_ab, gen_ab,
    nonEdgeCocycle_single_single_of_wellOrderingRel 1 1 huv hnadj, mul_one, ← commGen_def]

/-- For an odd prime $p$, two canonical vertex generators $x_u, x_v \in H_p(\Gamma)$ have trivial
commutator if and only if $u = v$ or $\Gamma.\mathrm{Adj}\,u\,v$. -/
theorem commutatorElement_gen_eq_one_iff [Fact p.Prime] (hp : p ≠ 2) (u v : V) :
    ⁅gen p Γ u, gen p Γ v⁆ = 1 ↔ u = v ∨ Γ.Adj u v := by
  rw [commutatorElement_eq_one_iff_commute, commute_iff hp]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨huv, hnadj⟩
    have heq := h huv hnadj
    classical
    simp only [gen_ab, Finsupp.single_eq_same, mul_one,
      Finsupp.single_eq_of_ne huv.symm, zero_mul] at heq
    exact one_ne_zero heq
  · rintro (rfl | hadj) a b hab hnadj
    · ring
    · classical
      by_cases hua : a = u
      · subst hua
        have hba : b ≠ a := hab.symm
        have hbv : b ≠ v := fun h ↦ hnadj (h ▸ hadj)
        simp [hba, hbv]
      · by_cases hub : b = u
        · subst hub
          have hva : a ≠ v := fun h ↦ hnadj (h ▸ hadj.symm)
          simp [hua, hva]
        · simp [hua, hub]

/-- For an odd prime $p$, two canonical vertex generators $x_u, x_v \in H_p(\Gamma)$ commute if
and only if $u = v$ or $\Gamma.\mathrm{Adj}\,u\,v$. -/
theorem commute_gen_gen_iff [Fact p.Prime] (hp : p ≠ 2) (u v : V) :
    Commute (gen p Γ u) (gen p Γ v) ↔ u = v ∨ Γ.Adj u v := by
  rw [← commutatorElement_eq_one_iff_commute, commutatorElement_gen_eq_one_iff hp]

end CommutatorFormula

section CenterAndNilpotency

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

/-- Any element $g \in H_p(\Gamma)$ with $g.\mathrm{ab} = 0$ lies in the center
$Z(H_p(\Gamma))$. -/
lemma mem_center_of_ab_eq_zero {g : MeklerGroup p Γ} (hg : g.ab = 0) :
    g ∈ Subgroup.center (MeklerGroup p Γ) := by
  rw [Subgroup.mem_center_iff]
  intro h
  ext
  · simp [hg]
  · simp [hg, add_comm]

/-- The kernel of `SimpleGraph.MeklerGroup.abelianizationHom` is contained in the center
$Z(H_p(\Gamma))$. -/
lemma ker_abelianizationHom_le_center :
    (abelianizationHom p Γ).ker ≤ Subgroup.center (MeklerGroup p Γ) :=
  fun _ hg ↦ mem_center_of_ab_eq_zero (mem_ker_abelianizationHom_iff.mp hg)

/-- The commutator subgroup $[H_p(\Gamma), H_p(\Gamma)]$ is contained in the kernel of
`SimpleGraph.MeklerGroup.abelianizationHom`. -/
lemma commutator_le_ker_abelianizationHom :
    commutator (MeklerGroup p Γ) ≤ (abelianizationHom p Γ).ker := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ h _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact Commute.all _ _

/-- For an odd prime $p$, every central non-edge generator `SimpleGraph.MeklerGroup.commGen`
equals the group commutator of two canonical vertex generators `SimpleGraph.MeklerGroup.gen`. -/
lemma exists_gen_commutatorElement_eq_commGen [Fact p.Prime] (hp : p ≠ 2) (e : NonEdgePair Γ) :
    ∃ u v : V, ⁅gen p Γ u, gen p Γ v⁆ = commGen p Γ e := by
  rcases e with ⟨e, hdiag, hnedge⟩
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet] at hdiag hnedge
  rcases trichotomous_of WellOrderingRel u v with huv | rfl | hvu
  · have hsub : (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hdiag,
        Γ.mem_edgeSet.not.mpr hnedge⟩ : NonEdgePair Γ) = mkNonEdgePair hdiag hnedge := by
      ext1
      simp
    exact ⟨u, v, (commutatorElement_gen_of_wellOrderingRel hp huv hnedge).trans
      (congrArg (commGen p Γ) hsub.symm)⟩
  · exact False.elim (hdiag rfl)
  · have hnadj' : ¬ Γ.Adj v u := fun h ↦ hnedge h.symm
    have heq : (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hdiag,
        Γ.mem_edgeSet.not.mpr hnedge⟩ : NonEdgePair Γ) =
        mkNonEdgePair (Ne.symm hdiag) hnadj' := by
      ext1
      simp [Sym2.eq_swap]
    exact ⟨v, u, (commutatorElement_gen_of_wellOrderingRel hp hvu hnadj').trans
      (congrArg (commGen p Γ) heq.symm)⟩

/-- For an odd prime $p$, every central non-edge generator `SimpleGraph.MeklerGroup.commGen` lies
in the commutator subgroup $[H_p(\Gamma), H_p(\Gamma)]$. -/
lemma commGen_mem_commutator [Fact p.Prime] (hp : p ≠ 2) (e : NonEdgePair Γ) :
    commGen p Γ e ∈ commutator (MeklerGroup p Γ) := by
  obtain ⟨u, v, huv⟩ := exists_gen_commutatorElement_eq_commGen hp e
  exact huv ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- For nonzero modulus $p$, any subgroup $K \le H_p(\Gamma)$ containing all central non-edge
generators `SimpleGraph.MeklerGroup.commGen` contains the kernel of
`SimpleGraph.MeklerGroup.abelianizationHom`. -/
lemma ker_abelianizationHom_le_of_commGen_mem [NeZero p] {K : Subgroup (MeklerGroup p Γ)}
    (hK : ∀ e : NonEdgePair Γ, commGen p Γ e ∈ K) :
    (abelianizationHom p Γ).ker ≤ K := by
  intro g hg
  have hab : g.ab = 0 := mem_ker_abelianizationHom_iff.mp hg
  have hgev : g = centerInclusionHom p Γ (Multiplicative.ofAdd g.central) := by
    ext <;> simp [hab]
  rw [hgev]
  classical
  induction g.central using Finsupp.induction with
  | zero => simp [K.one_mem]
  | single_add e c z _ _ ih =>
    rw [ofAdd_add, map_mul]
    refine K.mul_mem ?_ ih
    have hpow : centerInclusionHom p Γ (Multiplicative.ofAdd (Finsupp.single e c)) =
        (commGen p Γ e) ^ c.val := by
      rw [npow_eq]
      ext d <;> simp [Finsupp.smul_single]
    exact hpow ▸ K.pow_mem (hK e) c.val

/-- For an odd prime $p$, the commutator subgroup $[H_p(\Gamma), H_p(\Gamma)]$ equals the kernel
of the abelianization homomorphism $\pi_{\mathrm{ab}}$. -/
theorem commutator_eq_ker_abelianizationHom [Fact p.Prime] (hp : p ≠ 2) :
    commutator (MeklerGroup p Γ) = (abelianizationHom p Γ).ker := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact le_antisymm commutator_le_ker_abelianizationHom
    (ker_abelianizationHom_le_of_commGen_mem (commGen_mem_commutator hp))

/-- In `SimpleGraph.MeklerGroup`, the commutator subgroup $[H_p(\Gamma), H_p(\Gamma)]$ is
contained in the center $Z(H_p(\Gamma))$ for every modulus $p$. -/
theorem commutator_le_center :
    commutator (MeklerGroup p Γ) ≤ Subgroup.center (MeklerGroup p Γ) :=
  commutator_le_ker_abelianizationHom.trans ker_abelianizationHom_le_center

/-- The second term of the upper central series of $H_p(\Gamma)$ is the whole group. -/
theorem upperCentralSeries_two_eq_top :
    Subgroup.upperCentralSeries (MeklerGroup p Γ) 2 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
  intro y
  exact commutator_le_center
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

/-- Every Mekler group $H_p(\Gamma)$ is nilpotent. -/
instance instIsNilpotent : Group.IsNilpotent (MeklerGroup p Γ) :=
  ⟨2, upperCentralSeries_two_eq_top⟩

/-- Every Mekler group $H_p(\Gamma)$ has nilpotency class at most $2$. -/
theorem nilpotencyClass_le_two :
    Group.nilpotencyClass (MeklerGroup p Γ) ≤ 2 :=
  Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp upperCentralSeries_two_eq_top

/-- For an odd prime $p$, whenever $\Gamma$ contains at least one pair of distinct non-adjacent
vertices $u \ne v$, the Mekler group $H_p(\Gamma)$ has exact nilpotency class $2$. -/
theorem nilpotencyClass_eq_two [Fact p.Prime] (hp : p ≠ 2)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ Γ.Adj u v) :
    Group.nilpotencyClass (MeklerGroup p Γ) = 2 := by
  have hle : Group.nilpotencyClass (MeklerGroup p Γ) ≤ 2 := nilpotencyClass_le_two
  have hnle1 : ¬ Group.nilpotencyClass (MeklerGroup p Γ) ≤ 1 := by
    intro h1
    have htop : Subgroup.center (MeklerGroup p Γ) = ⊤ := by
      rw [← Subgroup.upperCentralSeries_one]
      exact Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr h1
    have hmem : gen p Γ u ∈ Subgroup.center (MeklerGroup p Γ) := by
      rw [htop]
      exact Subgroup.mem_top _
    have hcomm : Commute (gen p Γ u) (gen p Γ v) :=
      (Subgroup.mem_center_iff.mp hmem (gen p Γ v)).symm
    exact (not_or.mpr ⟨huv, hnadj⟩) ((commute_gen_gen_iff hp u v).mp hcomm)
  omega

/-- If every vertex of $\Gamma$ has at least one distinct non-neighbor and $p$ is an odd prime,
the center $Z(H_p(\Gamma))$ equals the kernel of the abelianization homomorphism
$\pi_{\mathrm{ab}}$. -/
theorem center_eq_ker_abelianizationHom_of_forall_exists_ne_not_adj [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) :
    Subgroup.center (MeklerGroup p Γ) = (abelianizationHom p Γ).ker := by
  refine le_antisymm ?_ ker_abelianizationHom_le_center
  intro g hg
  exact mem_ker_abelianizationHom_iff.mpr (ab_eq_zero_of_mem_center hp hΓ hg)

/-- If every vertex of $\Gamma$ has at least one distinct non-neighbor and $p$ is an odd prime,
the center of $H_p(\Gamma)$ coincides with its commutator subgroup:
$Z(H_p(\Gamma)) = [H_p(\Gamma), H_p(\Gamma)]$. -/
theorem center_eq_commutator_of_forall_exists_ne_not_adj [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) :
    Subgroup.center (MeklerGroup p Γ) = commutator (MeklerGroup p Γ) := by
  rw [center_eq_ker_abelianizationHom_of_forall_exists_ne_not_adj hp hΓ,
    commutator_eq_ker_abelianizationHom hp]

/-- If $\Gamma$ is a Mekler-nice graph and $p$ is an odd prime, the center $Z(H_p(\Gamma))$ equals
the kernel of the abelianization homomorphism $\pi_{\mathrm{ab}}$. -/
theorem center_eq_ker_abelianizationHom [Fact p.Prime] (hp : p ≠ 2) (hΓ : Γ.IsMeklerNice) :
    Subgroup.center (MeklerGroup p Γ) = (abelianizationHom p Γ).ker :=
  center_eq_ker_abelianizationHom_of_forall_exists_ne_not_adj hp hΓ.exists_ne_not_adj

/-- If $\Gamma$ is a Mekler-nice graph and $p$ is an odd prime, the center of $H_p(\Gamma)$
coincides with its commutator subgroup: $Z(H_p(\Gamma)) = [H_p(\Gamma), H_p(\Gamma)]$. -/
theorem center_eq_commutator [Fact p.Prime] (hp : p ≠ 2) (hΓ : Γ.IsMeklerNice) :
    Subgroup.center (MeklerGroup p Γ) = commutator (MeklerGroup p Γ) :=
  center_eq_commutator_of_forall_exists_ne_not_adj hp hΓ.exists_ne_not_adj

/-- Over a graph $\Gamma$ in which every vertex has a distinct non-neighbor and an odd prime $p$,
an element $g \in H_p(\Gamma)$ lies in $Z(H_p(\Gamma))$ if and only if $g.\mathrm{ab} = 0$. -/
theorem mem_center_iff_ab_eq_zero [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) {g : MeklerGroup p Γ} :
    g ∈ Subgroup.center (MeklerGroup p Γ) ↔ g.ab = 0 := by
  rw [center_eq_ker_abelianizationHom_of_forall_exists_ne_not_adj hp hnoUniv,
    mem_ker_abelianizationHom_iff]

/-- Over a graph $\Gamma$ in which every vertex has a distinct non-neighbor and an odd prime $p$,
an element $g \in H_p(\Gamma)$ lies in $Z(H_p(\Gamma))$ if and only if
$\mathrm{supp}(g) = \emptyset$. -/
theorem mem_center_iff_support_eq_empty [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) {g : MeklerGroup p Γ} :
    g ∈ Subgroup.center (MeklerGroup p Γ) ↔ g.support = ∅ := by
  rw [mem_center_iff_ab_eq_zero hp hnoUniv, support_eq_empty_iff]

/-- Over a graph $\Gamma$ in which every vertex has a distinct non-neighbor and an odd prime $p$,
an element $g \in H_p(\Gamma)$ lies in $Z(H_p(\Gamma))$ if and only if $\ell(g) = 0$. -/
lemma mem_center_iff_supportLength_eq_zero [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) {g : MeklerGroup p Γ} :
    g ∈ Subgroup.center (MeklerGroup p Γ) ↔ g.supportLength = 0 := by
  rw [mem_center_iff_ab_eq_zero hp hnoUniv, supportLength_eq_zero_iff]

end CenterAndNilpotency

section CanonicalEquivs

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

/-- Canonical multiplicative group isomorphism identifying the abelianization
$\mathrm{Abelianization}(H_p(\Gamma)) = H_p(\Gamma) / [H_p(\Gamma), H_p(\Gamma)]$ over an odd prime
$p$ with $\mathrm{Multiplicative}(V \to_0 \mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def abelianizationMulEquiv [Fact p.Prime] (hp : p ≠ 2) :
    Group.Abelianization (MeklerGroup p Γ) ≃* Multiplicative (V →₀ ZMod p) where
  toFun := Group.Abelianization.lift (abelianizationHom p Γ)
  invFun x := Group.Abelianization.of ⟨Multiplicative.toAdd x, 0⟩
  left_inv y := by
    induction y using QuotientGroup.induction_on with | _ g =>
    change Group.Abelianization.of
        ⟨Multiplicative.toAdd
          (Group.Abelianization.lift (abelianizationHom p Γ) (Group.Abelianization.of g)),
          0⟩ = Group.Abelianization.of g
    rw [Group.Abelianization.lift_apply_of, toAdd_abelianizationHom]
    apply QuotientGroup.eq.mpr
    rw [commutator_eq_ker_abelianizationHom hp, mem_ker_abelianizationHom_iff]
    simp
  right_inv x := by
    dsimp only
    rw [Group.Abelianization.lift_apply_of, abelianizationHom_def, ofAdd_toAdd]
  map_mul' := map_mul (Group.Abelianization.lift (abelianizationHom p Γ))

/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.abelianizationMulEquiv`. -/
lemma abelianizationMulEquiv_def [Fact p.Prime] (hp : p ≠ 2)
    (y : Group.Abelianization (MeklerGroup p Γ)) :
    abelianizationMulEquiv hp y = Group.Abelianization.lift (abelianizationHom p Γ) y := rfl

/-- Evaluating `SimpleGraph.MeklerGroup.abelianizationMulEquiv` on `Group.Abelianization.of g`
yields $\mathrm{ofAdd}(g.\mathrm{ab})$. -/
lemma abelianizationMulEquiv_of [Fact p.Prime] (hp : p ≠ 2) (g : MeklerGroup p Γ) :
    abelianizationMulEquiv hp (Group.Abelianization.of g) = Multiplicative.ofAdd g.ab := by
  rw [abelianizationMulEquiv_def, Group.Abelianization.lift_apply_of, abelianizationHom_def]

/-- Under `SimpleGraph.MeklerGroup.abelianizationMulEquiv`, the abelianization image of
$g \in H_p(\Gamma)$ maps to its abelianization coordinate $g.\mathrm{ab}$. -/
@[simp]
lemma toAdd_abelianizationMulEquiv_of [Fact p.Prime] (hp : p ≠ 2) (g : MeklerGroup p Γ) :
    Multiplicative.toAdd (abelianizationMulEquiv hp (Group.Abelianization.of g)) = g.ab := by
  rw [abelianizationMulEquiv_of, toAdd_ofAdd]

/-- The inverse of `SimpleGraph.MeklerGroup.abelianizationMulEquiv` sends $x$ to the class of
$(\mathrm{toAdd}(x), 0)$ in $\mathrm{Abelianization}(H_p(\Gamma))$. -/
@[simp]
lemma abelianizationMulEquiv_symm_apply [Fact p.Prime] (hp : p ≠ 2)
    (x : Multiplicative (V →₀ ZMod p)) :
    (abelianizationMulEquiv (Γ := Γ) hp).symm x =
      Group.Abelianization.of (⟨Multiplicative.toAdd x, 0⟩ : MeklerGroup p Γ) := rfl

/-- Canonical multiplicative group isomorphism identifying the center $Z(H_p(\Gamma))$ over an odd
prime $p$ and a graph $\Gamma$ in which every vertex has a distinct non-neighbor with
$\mathrm{Multiplicative}(\mathrm{NonEdgePair}(\Gamma) \to_0 \mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def centerMulEquiv [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) :
    Subgroup.center (MeklerGroup p Γ) ≃* Multiplicative (NonEdgePair Γ →₀ ZMod p) where
  toFun g := Multiplicative.ofAdd g.1.central
  invFun z := ⟨centerInclusionHom p Γ z, mem_center_of_ab_eq_zero (centerInclusionHom_ab z)⟩
  left_inv g := by
    ext : 1
    have hab : g.1.ab = 0 := (mem_center_iff_ab_eq_zero hp hnoUniv).mp g.2
    ext <;> simp [hab]
  right_inv z := by
    dsimp only
    rw [centerInclusionHom_central, ofAdd_toAdd]
  map_mul' g _ := by
    have hab : g.1.ab = 0 := (mem_center_iff_ab_eq_zero hp hnoUniv).mp g.2
    rw [← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (by simp [hab])

/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.centerMulEquiv`. -/
lemma centerMulEquiv_def [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w)
    (g : Subgroup.center (MeklerGroup p Γ)) :
    centerMulEquiv hp hnoUniv g = Multiplicative.ofAdd g.1.central := rfl

/-- Under `SimpleGraph.MeklerGroup.centerMulEquiv`, a central element $g \in Z(H_p(\Gamma))$ maps
to its central coordinate $g.\mathrm{central}$. -/
@[simp]
lemma toAdd_centerMulEquiv_apply [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w)
    (g : Subgroup.center (MeklerGroup p Γ)) :
    Multiplicative.toAdd (centerMulEquiv hp hnoUniv g) = g.1.central := rfl

/-- The inverse of `SimpleGraph.MeklerGroup.centerMulEquiv` embeds $z$ into $H_p(\Gamma)$ via
`SimpleGraph.MeklerGroup.centerInclusionHom`. -/
@[simp]
lemma centerMulEquiv_symm_coe [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w)
    (z : Multiplicative (NonEdgePair Γ →₀ ZMod p)) :
    ((centerMulEquiv hp hnoUniv).symm z : MeklerGroup p Γ) = centerInclusionHom p Γ z := rfl

/-- Canonical multiplicative group isomorphism identifying the central quotient
$H_p(\Gamma) / Z(H_p(\Gamma))$ over an odd prime $p$ and a graph $\Gamma$ in which every vertex
has a distinct non-neighbor with $\mathrm{Multiplicative}(V \to_0 \mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def quotientCenterMulEquiv [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) :
    MeklerGroup p Γ ⧸ Subgroup.center (MeklerGroup p Γ) ≃*
      Multiplicative (V →₀ ZMod p) where
  toFun := QuotientGroup.lift (Subgroup.center (MeklerGroup p Γ)) (abelianizationHom p Γ)
    fun _ hg ↦ mem_ker_abelianizationHom_iff.mpr ((mem_center_iff_ab_eq_zero hp hnoUniv).mp hg)
  invFun x := QuotientGroup.mk ⟨Multiplicative.toAdd x, 0⟩
  left_inv q := by
    induction q using QuotientGroup.induction_on with | _ g =>
    apply QuotientGroup.eq.mpr
    exact mem_center_of_ab_eq_zero (by simp)
  right_inv x := by
    rw [QuotientGroup.lift_mk, abelianizationHom_def, ofAdd_toAdd]
  map_mul' := map_mul _

/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.quotientCenterMulEquiv`. -/
lemma quotientCenterMulEquiv_def [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w)
    (q : MeklerGroup p Γ ⧸ Subgroup.center (MeklerGroup p Γ)) :
    quotientCenterMulEquiv hp hnoUniv q =
      QuotientGroup.lift (Subgroup.center (MeklerGroup p Γ)) (abelianizationHom p Γ)
        (fun _ hg ↦
          mem_ker_abelianizationHom_iff.mpr ((mem_center_iff_ab_eq_zero hp hnoUniv).mp hg))
        q := rfl

/-- Evaluating `SimpleGraph.MeklerGroup.quotientCenterMulEquiv` on the coset of $g \in H_p(\Gamma)$
yields $\mathrm{ofAdd}(g.\mathrm{ab})$. -/
lemma quotientCenterMulEquiv_mk [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) (g : MeklerGroup p Γ) :
    quotientCenterMulEquiv hp hnoUniv (QuotientGroup.mk g) = Multiplicative.ofAdd g.ab := by
  rw [quotientCenterMulEquiv_def, QuotientGroup.lift_mk, abelianizationHom_def]

/-- Under `SimpleGraph.MeklerGroup.quotientCenterMulEquiv`, the coset of $g \in H_p(\Gamma)$ maps
to its abelianization coordinate $g.\mathrm{ab}$. -/
@[simp]
lemma toAdd_quotientCenterMulEquiv_mk [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) (g : MeklerGroup p Γ) :
    Multiplicative.toAdd (quotientCenterMulEquiv hp hnoUniv (QuotientGroup.mk g)) = g.ab := by
  rw [quotientCenterMulEquiv_mk, toAdd_ofAdd]

/-- The inverse of `SimpleGraph.MeklerGroup.quotientCenterMulEquiv` sends $x$ to the coset of
$(\mathrm{toAdd}(x), 0)$ modulo $Z(H_p(\Gamma))$. -/
@[simp]
lemma quotientCenterMulEquiv_symm_apply [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w)
    (x : Multiplicative (V →₀ ZMod p)) :
    (quotientCenterMulEquiv hp hnoUniv).symm x =
      QuotientGroup.mk ⟨Multiplicative.toAdd x, 0⟩ := rfl

/-- Under `SimpleGraph.MeklerGroup.quotientCenterMulEquiv`, the standard basis vector
$\mathrm{single}(v, 1)$ corresponds to the central coset of the vertex generator $x_v$. -/
theorem quotientCenterMulEquiv_symm_ofAdd_single [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) (v : V) :
    (quotientCenterMulEquiv hp hnoUniv).symm (Multiplicative.ofAdd (Finsupp.single v 1)) =
      QuotientGroup.mk (gen p Γ v) := by
  rw [quotientCenterMulEquiv_symm_apply, toAdd_ofAdd, ← gen_def]

end CanonicalEquivs

section WordDecomposition

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

/-- **Normal-form word decomposition in a Mekler group**: for nonzero modulus $p$, every element
$g \in H_p(\Gamma)$ decomposes as $\bigl(\prod_{i < k} x_{v_i}^{c_i}\bigr) z$, where
$k = \ell(g)$, $v : \mathrm{Fin}\,k \hookrightarrow V$ enumerates $\mathrm{supp}(g)$, each natural
exponent $c_i \in \mathbb{N}$ satisfies $0 < c_i < p$ and $(c_i : \mathbb{Z}/p\mathbb{Z}) =
g.\mathrm{ab}(v_i)$, and $z \in Z(H_p(\Gamma))$ satisfies $z.\mathrm{ab} = 0$. -/
theorem exists_eq_ofFn_gen_pow_prod_mul_center [NeZero p] (g : MeklerGroup p Γ) :
    ∃ (v : Fin g.supportLength ↪ V) (c : Fin g.supportLength → ℕ) (z : MeklerGroup p Γ),
      Finset.map v Finset.univ = g.support ∧
      (∀ i : Fin g.supportLength, 0 < c i ∧ c i < p) ∧
      (∀ i : Fin g.supportLength, (c i : ZMod p) = g.ab (v i)) ∧
      z.ab = 0 ∧
      z ∈ Subgroup.center (MeklerGroup p Γ) ∧
      g = (List.ofFn fun i : Fin g.supportLength ↦ (gen p Γ (v i)) ^ c i).prod * z := by
  classical
  let e : Fin g.supportLength ≃ ↥g.support :=
    (finCongr (supportLength_def g)).trans g.support.equivFin.symm
  let v : Fin g.supportLength ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let c : Fin g.supportLength → ℕ := fun i ↦ (g.ab (v i)).val
  let w : MeklerGroup p Γ :=
    (List.ofFn fun i : Fin g.supportLength ↦ (gen p Γ (v i)) ^ c i).prod
  have hmap : Finset.map v Finset.univ = g.support := by
    ext u
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype, v]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hu ↦ ⟨e.symm ⟨u, hu⟩, by simp⟩⟩
  have hc_bounds : ∀ i : Fin g.supportLength, 0 < c i ∧ c i < p := fun i ↦ by
    have hne : g.ab (v i) ≠ 0 := mem_support_iff.mp (e i).2
    exact ⟨Nat.pos_of_ne_zero fun h0 ↦ hne ((ZMod.val_eq_zero (g.ab (v i))).mp h0),
      (g.ab (v i)).val_lt⟩
  have hc_cast : ∀ i : Fin g.supportLength, (c i : ZMod p) = g.ab (v i) :=
    fun i ↦ ZMod.natCast_zmod_val (g.ab (v i))
  have hw_ab : w.ab = g.ab := by
    dsimp only [w]
    rw [prod_ofFn_pow_ab]
    ext u
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, gen_ab, smul_eq_mul, hc_cast]
    by_cases hu : u ∈ g.support
    · rw [Finset.sum_eq_single (e.symm ⟨u, hu⟩)]
      · have hvu : v (e.symm ⟨u, hu⟩) = u := by simp [v]
        simp [hvu]
      · intro i _ hi
        have hvi : v i ≠ u := fun hvu ↦ hi (v.injective (by simpa [v] using hvu))
        simp [Finsupp.single_eq_of_ne hvi.symm]
      · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · simpa [mem_support_iff, eq_comm] using hu
      · intro i _
        have hvi : v i ≠ u := fun hvu ↦ hu (hvu ▸ (e i).2)
        simp [Finsupp.single_eq_of_ne hvi.symm]
  have hz_ab : (w⁻¹ * g).ab = 0 := by simp [hw_ab]
  exact ⟨v, c, w⁻¹ * g, hmap, hc_bounds, hc_cast, hz_ab,
    mem_center_of_ab_eq_zero hz_ab, (mul_inv_cancel_left w g).symm⟩

/-- For an odd prime $p$, the Mekler group $H_p(\Gamma)$ is generated by the canonical vertex
generators $\{x_v \mid v \in V\}$. -/
theorem closure_range_gen [Fact p.Prime] (hp : p ≠ 2) :
    Subgroup.closure (Set.range (gen p Γ)) = ⊤ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [eq_top_iff]
  intro g _
  let K : Subgroup (MeklerGroup p Γ) := Subgroup.closure (Set.range (gen p Γ))
  have hgen : ∀ v : V, gen p Γ v ∈ K :=
    fun v ↦ Subgroup.subset_closure (Set.mem_range_self v)
  have hcommGen : ∀ e : NonEdgePair Γ, commGen p Γ e ∈ K := fun e ↦ by
    obtain ⟨u, v, huv⟩ := exists_gen_commutatorElement_eq_commGen hp e
    rw [← huv, commutatorElement_def]
    exact K.mul_mem (K.mul_mem (K.mul_mem (hgen u) (hgen v)) (K.inv_mem (hgen u)))
      (K.inv_mem (hgen v))
  obtain ⟨v, c, z, _, _, _, hzab, _, hg⟩ := exists_eq_ofFn_gen_pow_prod_mul_center g
  rw [hg]
  refine K.mul_mem (K.list_prod_mem ?_)
    (ker_abelianizationHom_le_of_commGen_mem hcommGen (mem_ker_abelianizationHom_iff.mpr hzab))
  intro x hx
  rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
  exact K.pow_mem (hgen (v i)) (c i)

end WordDecomposition

section Witnesses

/-- Concrete positive commutation witness in $H_3(C_5)$: the adjacent vertex generators $x_0$ and
$x_1$ over `SimpleGraph.cycleGraph` on $5$ vertices commute. -/
theorem cycleGraph_five_commute_gen :
    Commute (gen 3 (SimpleGraph.cycleGraph 5) 0) (gen 3 (SimpleGraph.cycleGraph 5) 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (commute_gen_gen_iff (by decide : (3 : ℕ) ≠ 2) 0 1).mpr (Or.inr (by decide))

/-- Concrete negative commutation witness in $H_3(C_5)$: the distinct non-adjacent vertex
generators $x_0$ and $x_2$ over `SimpleGraph.cycleGraph` on $5$ vertices do not commute. -/
theorem cycleGraph_five_not_commute_gen :
    ¬ Commute (gen 3 (SimpleGraph.cycleGraph 5) 0) (gen 3 (SimpleGraph.cycleGraph 5) 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [commute_gen_gen_iff (by decide : (3 : ℕ) ≠ 2) 0 2]
  decide

/-- Concrete nilpotency-class sharpness witness: the Mekler group $H_3(C_5)$ over the $5$-cycle
graph has exact nilpotency class $2$. -/
theorem cycleGraph_five_nilpotencyClass :
    Group.nilpotencyClass (MeklerGroup 3 (SimpleGraph.cycleGraph 5)) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact nilpotencyClass_eq_two (by decide : (3 : ℕ) ≠ 2)
    (by decide : (0 : Fin 5) ≠ 2) (by decide : ¬ (SimpleGraph.cycleGraph 5).Adj 0 2)

end Witnesses

end SimpleGraph.MeklerGroup
